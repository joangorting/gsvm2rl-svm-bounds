// Standalone zero-solver exact-Q verifier (Verifier A) for gsvm2rl-svm-bounds.
// Dependencies: C++20 standard library, GMP (gmp.h / -lgmp), zlib (zlib.h / -lz).
// Zero MIP/LP solver linkage; zero floating-point arithmetic in any bound or cut check.

#include <gmp.h>
#include <zlib.h>

#include <algorithm>
#include <array>
#include <cctype>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {

[[noreturn]] void fail(const std::string& msg) {
    std::cerr << "VERIFY_GMP_FAIL: " << msg << "\n";
    std::exit(1);
}

void need(bool cond, const std::string& msg) {
    if (!cond) fail(msg);
}

constexpr size_t MAX_NUM_TOKEN_LEN = 256;
constexpr int MAX_TREE_DEPTH = 10000;

void check_num_token_len(const std::string& tok) {
    need(!tok.empty() && tok.size() <= MAX_NUM_TOKEN_LEN,
         "Numeric token length out of bounds (" + std::to_string(tok.size()) + " > 256)");
}

std::string fmt_str_bounded(const std::string& s, size_t limit = 48) {
    if (s.size() <= limit) return s;
    return s.substr(0, 20) + "...(" + std::to_string(s.size()) + "d)..." + s.substr(s.size() - 12);
}

bool is_strict_dec_int(const std::string& s, bool allow_neg) {
    if (s.empty() || s.size() > MAX_NUM_TOKEN_LEN) return false;
    size_t i = 0;
    if (s[0] == '-') {
        if (!allow_neg || s.size() == 1) return false;
        i = 1;
    }
    for (; i < s.size(); ++i) {
        if (s[i] < '0' || s[i] > '9') return false;
    }
    return true;
}

long parse_strict_long(const std::string& s) {
    need(is_strict_dec_int(s, true), "Bad strict base-10 integer: " + s);
    bool neg = (s[0] == '-');
    size_t i = neg ? 1 : 0;
    unsigned long long acc = 0;
    unsigned long long lim = neg
        ? (static_cast<unsigned long long>(std::numeric_limits<long>::max()) + 1ULL)
        : static_cast<unsigned long long>(std::numeric_limits<long>::max());
    for (; i < s.size(); ++i) {
        unsigned d = static_cast<unsigned>(s[i] - '0');
        need(acc <= (lim - d) / 10ULL, "Integer overflow: " + s);
        acc = acc * 10ULL + d;
    }
    if (neg) {
        if (acc == static_cast<unsigned long long>(std::numeric_limits<long>::max()) + 1ULL) {
            return std::numeric_limits<long>::min();
        }
        return -static_cast<long>(acc);
    }
    return static_cast<long>(acc);
}

int parse_strict_int(const std::string& s) {
    long v = parse_strict_long(s);
    need(v >= std::numeric_limits<int>::min() && v <= std::numeric_limits<int>::max(),
         "32-bit integer overflow: " + s);
    return static_cast<int>(v);
}

struct Sha256 {
    uint32_t h[8];
    uint64_t total_len;
    uint8_t buf[64];
    size_t buf_len;

    Sha256() { reset(); }
    void reset() {
        h[0] = 0x6a09e667u; h[1] = 0xbb67ae85u; h[2] = 0x3c6ef372u; h[3] = 0xa54ff53au;
        h[4] = 0x510e527fu; h[5] = 0x9b05688cu; h[6] = 0x1f83d9abu; h[7] = 0x5be0cd19u;
        total_len = 0; buf_len = 0;
    }
    static inline uint32_t rotr(uint32_t x, unsigned n) { return (x >> n) | (x << (32 - n)); }
    void compress(const uint8_t block[64]) {
        static constexpr uint32_t K[64] = {
            0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
            0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
            0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
            0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
            0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
            0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
            0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
            0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
        };
        uint32_t w[64];
        for (int i = 0; i < 16; ++i) {
            w[i] = (uint32_t(block[4*i]) << 24) | (uint32_t(block[4*i+1]) << 16) |
                   (uint32_t(block[4*i+2]) << 8) | uint32_t(block[4*i+3]);
        }
        for (int i = 16; i < 64; ++i) {
            uint32_t s0 = rotr(w[i-15], 7) ^ rotr(w[i-15], 18) ^ (w[i-15] >> 3);
            uint32_t s1 = rotr(w[i-2], 17) ^ rotr(w[i-2], 19) ^ (w[i-2] >> 10);
            w[i] = w[i-16] + s0 + w[i-7] + s1;
        }
        uint32_t a=h[0], b=h[1], c=h[2], d=h[3], e=h[4], f=h[5], g=h[6], hh=h[7];
        for (int i = 0; i < 64; ++i) {
            uint32_t S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
            uint32_t ch = (e & f) ^ ((~e) & g);
            uint32_t t1 = hh + S1 + ch + K[i] + w[i];
            uint32_t S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
            uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
            uint32_t t2 = S0 + maj;
            hh = g; g = f; f = e; e = d + t1;
            d = c; c = b; b = a; a = t1 + t2;
        }
        h[0]+=a; h[1]+=b; h[2]+=c; h[3]+=d; h[4]+=e; h[5]+=f; h[6]+=g; h[7]+=hh;
    }
    void update(const uint8_t* data, size_t len) {
        total_len += len;
        size_t pos = 0;
        if (buf_len > 0) {
            size_t take = std::min(len, 64 - buf_len);
            std::memcpy(buf + buf_len, data, take);
            buf_len += take; pos += take;
            if (buf_len == 64) { compress(buf); buf_len = 0; }
        }
        while (pos + 64 <= len) { compress(data + pos); pos += 64; }
        if (pos < len) {
            buf_len = len - pos;
            std::memcpy(buf, data + pos, buf_len);
        }
    }
    std::string hex() {
        uint64_t bit_len = total_len * 8;
        uint8_t pad = 0x80;
        update(&pad, 1);
        uint8_t zero = 0x00;
        while (buf_len != 56) update(&zero, 1);
        uint8_t len_bytes[8];
        for (int i = 0; i < 8; ++i) len_bytes[7 - i] = uint8_t((bit_len >> (8 * i)) & 0xffu);
        update(len_bytes, 8);
        static const char* digits = "0123456789abcdef";
        std::string out(64, '0');
        for (int i = 0; i < 8; ++i) {
            for (int j = 0; j < 8; ++j) {
                out[8*i + j] = digits[(h[i] >> (28 - 4*j)) & 0xfu];
            }
        }
        return out;
    }
};

std::string sha256_file(const std::string& path) {
    std::ifstream ifs(path, std::ios::binary);
    need(bool(ifs), "Cannot open file for SHA-256: " + path);
    Sha256 ctx;
    std::array<uint8_t, 65536> buf{};
    while (ifs) {
        ifs.read(reinterpret_cast<char*>(buf.data()), buf.size());
        std::streamsize n = ifs.gcount();
        if (n > 0) ctx.update(buf.data(), static_cast<size_t>(n));
    }
    return ctx.hex();
}

struct Rat {
    mpq_t q;
    Rat() { mpq_init(q); }
    explicit Rat(long num, unsigned long den = 1) {
        mpq_init(q);
        need(den > 0, "Zero denominator in Rat");
        mpq_set_si(q, num, den);
        mpq_canonicalize(q);
    }
    Rat(const Rat& o) { mpq_init(q); mpq_set(q, o.q); }
    Rat(Rat&& o) noexcept { mpq_init(q); mpq_swap(q, o.q); }
    Rat& operator=(const Rat& o) { if (this != &o) mpq_set(q, o.q); return *this; }
    Rat& operator=(Rat&& o) noexcept { if (this != &o) mpq_swap(q, o.q); return *this; }
    ~Rat() { mpq_clear(q); }

    std::string num_str() const {
        char* s = mpz_get_str(nullptr, 10, mpq_numref(q));
        std::string r(s); std::free(s); return r;
    }
    std::string den_str() const {
        char* s = mpz_get_str(nullptr, 10, mpq_denref(q));
        std::string r(s); std::free(s); return r;
    }
    double to_double() const { return mpq_get_d(q); }
};

Rat parse_exact_rat(const std::string& raw) {
    check_num_token_len(raw);
    std::string s = raw;
    size_t slash = s.find('/');
    if (slash != std::string::npos) {
        std::string sn = s.substr(0, slash);
        std::string sd = s.substr(slash + 1);
        need(is_strict_dec_int(sn, true), "Bad numerator: " + s);
        need(is_strict_dec_int(sd, false), "Bad denominator: " + s);
        mpz_t zn, zd;
        mpz_init(zn); mpz_init(zd);
        need(mpz_set_str(zn, sn.c_str(), 10) == 0, "Bad numerator: " + s);
        need(mpz_set_str(zd, sd.c_str(), 10) == 0, "Bad denominator: " + s);
        need(mpz_sgn(zd) > 0, "Non-positive denominator: " + s);
        Rat r;
        mpz_set(mpq_numref(r.q), zn);
        mpz_set(mpq_denref(r.q), zd);
        mpq_canonicalize(r.q);
        mpz_clear(zn); mpz_clear(zd);
        return r;
    }
    bool neg = false;
    size_t i = 0;
    if (s[i] == '-') { neg = true; ++i; }
    else if (s[i] == '+') { ++i; }
    std::string digits;
    long exp10 = 0;
    bool seen_dot = false;
    while (i < s.size() && s[i] != 'e' && s[i] != 'E') {
        if (s[i] == '.') {
            need(!seen_dot, "Multiple decimal points: " + raw);
            seen_dot = true;
        } else {
            need(s[i] >= '0' && s[i] <= '9', "Bad digit in decimal: " + raw);
            digits.push_back(s[i]);
            if (seen_dot) --exp10;
        }
        ++i;
    }
    need(!digits.empty(), "No digits in decimal: " + raw);
    if (i < s.size()) {
        ++i;
        need(i < s.size(), "Empty exponent: " + raw);
        long e_sign = 1;
        if (s[i] == '-') { e_sign = -1; ++i; }
        else if (s[i] == '+') { ++i; }
        need(i < s.size(), "Missing exponent digits: " + raw);
        long e_val = 0;
        while (i < s.size()) {
            need(s[i] >= '0' && s[i] <= '9', "Bad exponent char: " + raw);
            e_val = e_val * 10 + (s[i] - '0');
            need(e_val <= 100000, "Exponent out of range: " + raw);
            ++i;
        }
        exp10 += e_sign * e_val;
    }
    Rat r;
    mpz_t zn, zd, p10;
    mpz_init(zn); mpz_init(zd); mpz_init(p10);
    need(mpz_set_str(zn, digits.c_str(), 10) == 0, "Bad mantissa: " + raw);
    if (neg) mpz_neg(zn, zn);
    mpz_set_ui(zd, 1);
    if (exp10 > 0) {
        mpz_ui_pow_ui(p10, 10, static_cast<unsigned long>(exp10));
        mpz_mul(zn, zn, p10);
    } else if (exp10 < 0) {
        mpz_ui_pow_ui(p10, 10, static_cast<unsigned long>(-exp10));
        mpz_mul(zd, zd, p10);
    }
    mpz_set(mpq_numref(r.q), zn);
    mpz_set(mpq_denref(r.q), zd);
    mpq_canonicalize(r.q);
    mpz_clear(zn); mpz_clear(zd); mpz_clear(p10);
    return r;
}

Rat parse_int_rat(const std::string& num_s, const std::string& den_s) {
    need(is_strict_dec_int(num_s, true), "Bad int num: " + num_s);
    need(is_strict_dec_int(den_s, false), "Bad int den: " + den_s);
    mpz_t zn, zd;
    mpz_init(zn); mpz_init(zd);
    need(mpz_set_str(zn, num_s.c_str(), 10) == 0, "Bad int num: " + num_s);
    need(mpz_set_str(zd, den_s.c_str(), 10) == 0, "Bad int den: " + den_s);
    need(mpz_sgn(zd) > 0, "Non-positive int den: " + den_s);
    Rat r;
    mpz_set(mpq_numref(r.q), zn);
    mpz_set(mpq_denref(r.q), zd);
    mpq_canonicalize(r.q);
    mpz_clear(zn); mpz_clear(zd);
    return r;
}

std::vector<std::string> split_ws(const std::string& line) {
    std::vector<std::string> out;
    size_t i = 0, n = line.size();
    while (i < n) {
        while (i < n && std::isspace(static_cast<unsigned char>(line[i]))) ++i;
        if (i >= n) break;
        size_t j = i;
        while (j < n && !std::isspace(static_cast<unsigned char>(line[j]))) ++j;
        out.push_back(line.substr(i, j - i));
        i = j;
    }
    return out;
}

std::vector<std::string> read_gz_lines(const std::string& path) {
    std::ifstream ifs(path, std::ios::binary);
    need(bool(ifs), "Cannot open gzip file: " + path);
    std::vector<uint8_t> raw((std::istreambuf_iterator<char>(ifs)), std::istreambuf_iterator<char>());
    need(raw.size() >= 18 && raw[0] == 0x1f && raw[1] == 0x8b, "Invalid gzip header: " + path);

    z_stream zs{};
    need(inflateInit2(&zs, 16 + MAX_WBITS) == Z_OK, "zlib inflateInit2 failed");
    zs.next_in = raw.data();
    zs.avail_in = static_cast<uInt>(raw.size());
    need(static_cast<size_t>(zs.avail_in) == raw.size(), "Input file exceeds uInt limit");

    std::vector<std::string> lines;
    std::string cur;
    std::array<uint8_t, 65536> out_buf{};
    int ret = Z_OK;
    while (ret == Z_OK) {
        zs.next_out = out_buf.data();
        zs.avail_out = static_cast<uInt>(out_buf.size());
        ret = inflate(&zs, Z_NO_FLUSH);
        need(ret == Z_OK || ret == Z_STREAM_END, "gzip inflate error in " + path);
        size_t produced = out_buf.size() - zs.avail_out;
        for (size_t i = 0; i < produced; ++i) {
            unsigned char ub = out_buf[i];
            if (ub == 0x0a) {
                if (!cur.empty() && cur.back() == '\r') cur.pop_back();
                for (unsigned char b : cur) {
                    need(b == 0x09 || (b >= 0x20 && b <= 0x7e),
                         "Forbidden control or non-ASCII byte in " + path);
                }
                lines.push_back(std::move(cur));
                cur.clear();
            } else {
                cur.push_back(static_cast<char>(ub));
            }
        }
    }
    uInt trailing = zs.avail_in;
    inflateEnd(&zs);
    need(ret == Z_STREAM_END, "Truncated gzip stream: " + path);
    need(trailing == 0, "Trailing bytes after gzip stream: " + path);
    if (!cur.empty()) {
        if (cur.back() == '\r') cur.pop_back();
        for (unsigned char b : cur) {
            need(b == 0x09 || (b >= 0x20 && b <= 0x7e),
                 "Forbidden control or non-ASCII byte in " + path);
        }
        lines.push_back(std::move(cur));
    }
    return lines;
}


struct BigInt {
    mpz_t z;
    BigInt() { mpz_init(z); }
    explicit BigInt(long v) { mpz_init_set_si(z, v); }
    BigInt(const BigInt& o) { mpz_init_set(z, o.z); }
    BigInt(BigInt&& o) noexcept { mpz_init(z); mpz_swap(z, o.z); }
    BigInt& operator=(const BigInt& o) { if (this != &o) mpz_set(z, o.z); return *this; }
    BigInt& operator=(BigInt&& o) noexcept { if (this != &o) mpz_swap(z, o.z); return *this; }
    ~BigInt() { mpz_clear(z); }
    std::string str() const {
        char* s = mpz_get_str(nullptr, 10, z);
        std::string r(s); std::free(s); return r;
    }
};

BigInt parse_bigint(const std::string& s, bool allow_neg = true) {
    need(is_strict_dec_int(s, allow_neg), "Bad strict base-10 integer: " + fmt_str_bounded(s, 64));
    BigInt r;
    need(mpz_set_str(r.z, s.c_str(), 10) == 0, "Bad strict base-10 integer: " + fmt_str_bounded(s, 64));
    return r;
}

std::string fmt_rat_bounded(const Rat& r) {
    return fmt_str_bounded(r.num_str()) + "/" + fmt_str_bounded(r.den_str());
}

struct MpsModel {
    int n = 0;
    std::vector<int> y;
    std::vector<std::vector<std::pair<int, Rat>>> AR;
    std::vector<Rat> cx, cz, cs;
};

MpsModel load_raw_mps(const std::string& mps_path) {
    auto lines = read_gz_lines(mps_path);
    std::map<std::string, std::string> rows;
    std::map<std::string, std::map<std::string, Rat>> cols;
    std::map<std::string, Rat> rhs;
    std::map<std::string, std::vector<std::pair<std::string, Rat>>> bnds;
    std::set<std::string> ints;
    std::set<std::string> seen_secs;
    const std::set<std::string> allowed_secs = {"NAME", "ROWS", "COLUMNS", "RHS", "BOUNDS", "ENDATA"};
    const std::vector<std::string> section_order = {"NAME", "ROWS", "COLUMNS", "RHS", "BOUNDS", "ENDATA"};
    size_t sec_idx = 0;
    std::string sec;
    std::string prev_col;
    std::string rhs_name;
    std::string bnd_name;
    bool is_int = false;
    bool saw_endata = false;

    for (const auto& line : lines) {
        if (saw_endata) {
            need(split_ws(line).empty(), "Trailing non-whitespace data after ENDATA");
            continue;
        }
        if (line.empty() || line[0] == '*') continue;
        if (!std::isspace(static_cast<unsigned char>(line[0]))) {
            auto t = split_ws(line);
            need(!t.empty(), "Empty section header");
            if (sec == "COLUMNS") {
                need(!is_int, "Unterminated INTORG marker region in COLUMNS");
            }
            sec = t[0];
            need(allowed_secs.count(sec) == 1, "Unsupported or unknown MPS section: " + sec);
            need(seen_secs.insert(sec).second, "Duplicate MPS section: " + sec);
            need(sec_idx < section_order.size() && sec == section_order[sec_idx],
                 "Out-of-order or missing MPS section before: " + sec);
            ++sec_idx;
            if (sec == "NAME") {
                need(t.size() == 1 || t.size() == 2, "Unexpected tokens on NAME line");
            } else {
                need(t.size() == 1, "Unexpected tokens on section header: " + sec);
            }
            if (sec == "ENDATA") {
                saw_endata = true;
            }
            continue;
        }
        auto t = split_ws(line);
        if (t.empty()) continue;
        if (sec == "ROWS") {
            need(t.size() == 2, "Bad ROWS line");
            need(t[0] == "N" || t[0] == "G" || t[0] == "L" || t[0] == "E", "Bad row sense: " + t[0]);
            need(rows.count(t[1]) == 0, "Duplicate row name: " + t[1]);
            rows[t[1]] = t[0];
        } else if (sec == "COLUMNS") {
            if (t.size() == 3 && t[1] == "'MARKER'" && (t[2] == "'INTORG'" || t[2] == "'INTEND'")) {
                if (t[2] == "'INTORG'") {
                    need(!is_int, "Nested INTORG marker in COLUMNS");
                    is_int = true;
                } else {
                    need(is_int, "Unmatched INTEND marker in COLUMNS");
                    is_int = false;
                }
                continue;
            }
            need(t.size() >= 3 && (t.size() % 2 == 1), "Bad COLUMNS line");
            const std::string& cname = t[0];
            if (cname != prev_col) {
                need(cols.count(cname) == 0, "Non-contiguous duplicate column declaration: " + cname);
                prev_col = cname;
            }
            auto& cmap = cols[cname];
            if (is_int) ints.insert(cname);
            for (size_t i = 1; i + 1 < t.size(); i += 2) {
                need(rows.count(t[i]) == 1, "Undefined row in COLUMNS: " + t[i]);
                need(cmap.count(t[i]) == 0, "Duplicate (col, row) coefficient: " + cname + "," + t[i]);
                cmap[t[i]] = parse_exact_rat(t[i + 1]);
            }
        } else if (sec == "RHS") {
            need(t.size() >= 3 && (t.size() % 2 == 1), "Bad RHS line");
            if (rhs_name.empty()) rhs_name = t[0];
            else need(t[0] == rhs_name, "Multiple RHS vectors forbidden");
            for (size_t i = 1; i + 1 < t.size(); i += 2) {
                need(rows.count(t[i]) == 1, "Undefined row in RHS: " + t[i]);
                need(rows[t[i]] != "N" && t[i] != "obj", "RHS objective constant forbidden: " + t[i]);
                need(rhs.count(t[i]) == 0, "Duplicate RHS entry for row: " + t[i]);
                rhs[t[i]] = parse_exact_rat(t[i + 1]);
            }
        } else if (sec == "BOUNDS") {
            need(t.size() >= 3, "Bad BOUNDS line");
            const std::string& btype = t[0];
            Rat bv(0);
            if (btype == "FR" || btype == "BV" || btype == "MI" || btype == "PL") {
                need(t.size() == 3, "Bound type " + btype + " requires exactly 3 tokens");
            } else if (btype == "UP" || btype == "LO" || btype == "FX" || btype == "LI" || btype == "UI") {
                need(t.size() == 4, "Bound type " + btype + " requires exactly 4 tokens");
                bv = parse_exact_rat(t[3]);
            } else {
                fail("Unsupported BOUNDS type: " + btype);
            }
            if (bnd_name.empty()) bnd_name = t[1];
            else need(t[1] == bnd_name, "Multiple BOUNDS vectors forbidden");
            need(cols.count(t[2]) == 1, "Undefined column in BOUNDS: " + t[2]);
            bnds[t[2]].push_back({btype, std::move(bv)});
        } else {
            fail("Unexpected data line in section: " + sec);
        }
    }
    need(saw_endata && sec_idx == section_order.size(), "MPS missing required section or ENDATA");
    need(!is_int, "Unterminated INTORG marker region in COLUMNS");
    int n = static_cast<int>(ints.size());
    need(n > 0, "No integer variables found in MPS");
    need(static_cast<int>(rows.size()) == 3 * n + 1, "Unexpected total row count");
    need(rows.count("obj") && rows["obj"] == "N", "Missing N obj row");
    need(static_cast<int>(cols.size()) == 4 * n + 1, "Unexpected total column count");

    Rat one(1), neg_one(-1), two(2), hundred(100);
    MpsModel m;
    m.n = n;
    m.y.resize(n);
    m.AR.resize(n);
    m.cx.resize(n);
    m.cz.resize(n);
    m.cs.resize(n);

    need(cols.count("b") == 1, "Missing column b");
    need(bnds.count("b") == 1 && bnds["b"].size() == 1 && bnds["b"][0].first == "FR", "Column b not FR");
    need(cols["b"].count("obj") == 0, "Column b has nonzero objective");

    for (int i = 0; i < n; ++i) {
        std::string ri = "R" + std::to_string(i);
        std::string rni = "R" + std::to_string(n + i);
        std::string r2ni = "R" + std::to_string(2 * n + i);
        std::string xi_s = "xi_" + std::to_string(i + 1);
        std::string z_s = "z_" + std::to_string(i + 1);
        std::string s_s = "s_" + std::to_string(i + 1);
        std::string u_s = "u_" + std::to_string(i + 1);

        need(rows.count(ri) && rows[ri] == "G", "Bad row type " + ri);
        need(rhs.count(ri) && mpq_equal(rhs[ri].q, one.q), "Bad rhs " + ri);
        need(rows.count(rni) && rows[rni] == "G" && !rhs.count(rni), "Bad row " + rni);
        need(rows.count(r2ni) && rows[r2ni] == "L" && !rhs.count(r2ni), "Bad row " + r2ni);

        need(ints.count(z_s) == 1, "z_i not marked integer");
        need(cols[z_s].size() == 2 && cols[z_s].count("obj") && cols[z_s].count(ri), "Unexpected rows in " + z_s);
        need(mpq_equal(cols[z_s][ri].q, hundred.q), "z_i coeff != 100");
        need(bnds.count(z_s) == 1 && bnds[z_s].size() == 1 && (bnds[z_s][0].first == "BV" || (bnds[z_s][0].first == "UP" && mpq_equal(bnds[z_s][0].second.q, one.q))), "z_i not binary [0,1]");
        need(mpq_sgn(cols[z_s]["obj"].q) > 0, "Non-positive c^z");
        m.cz[i] = cols[z_s]["obj"];

        need(ints.count(xi_s) == 0, "xi_i unexpectedly integer");
        need(cols[xi_s].size() == 2 && cols[xi_s].count("obj") && cols[xi_s].count(ri), "Unexpected rows in " + xi_s);
        need(mpq_equal(cols[xi_s][ri].q, one.q), "xi_i coeff != 1");
        need(bnds.count(xi_s) == 1 && bnds[xi_s].size() == 1 && bnds[xi_s][0].first == "UP" &&
             mpq_equal(bnds[xi_s][0].second.q, two.q), "xi_i bound not [0,2]");
        need(mpq_sgn(cols[xi_s]["obj"].q) > 0, "Non-positive c^xi");
        m.cx[i] = cols[xi_s]["obj"];

        need(ints.count(s_s) == 0, "s_i unexpectedly integer");
        need(cols[s_s].size() == 3 && cols[s_s].count("obj") && cols[s_s].count(rni) && cols[s_s].count(r2ni), "Bad s_i rows");
        need(mpq_equal(cols[s_s]["obj"].q, one.q), "s_i obj != 1");
        need(mpq_equal(cols[s_s][rni].q, one.q) && mpq_equal(cols[s_s][r2ni].q, neg_one.q), "Bad s_i abs rows");
        need(!bnds.count(s_s), "Unexpected bounds on s_i");
        m.cs[i] = cols[s_s]["obj"];

        need(ints.count(u_s) == 0, "u_i unexpectedly integer");
        need(cols[u_s].count("obj") == 0, "u_i has nonzero obj");
        need(cols[u_s].count(rni) && mpq_equal(cols[u_s][rni].q, one.q), "Bad u_i rni");
        need(cols[u_s].count(r2ni) && mpq_equal(cols[u_s][r2ni].q, one.q), "Bad u_i r2ni");
        need(bnds.count(u_s) == 1 && bnds[u_s].size() == 1 && bnds[u_s][0].first == "FR", "u_i not FR");

        need(cols["b"].count(ri) == 1, "Missing b coeff in " + ri);
        if (mpq_equal(cols["b"][ri].q, one.q)) m.y[i] = 1;
        else if (mpq_equal(cols["b"][ri].q, neg_one.q)) m.y[i] = -1;
        else fail("b coeff not in {-1, +1} for " + ri);
    }
    need(static_cast<int>(cols["b"].size()) == n, "Extra rows in column b");

    for (int j = 0; j < n; ++j) {
        std::string u_s = "u_" + std::to_string(j + 1);
        for (const auto& [rname, val] : cols[u_s]) {
            need(rname.size() >= 2 && rname[0] == 'R', "Bad row name in u_j");
            int ridx = parse_strict_int(rname.substr(1));
            if (ridx < n) {
                m.AR[ridx].push_back({j, val});
            } else {
                need(ridx == n + j || ridx == 2 * n + j, "Unexpected linking row in u_j");
            }
        }
    }
    return m;
}

struct SolAudit {
    std::string filename;
    std::vector<Rat> s, xi, z_snap;
    Rat raw_obj_q;
    Rat max_row_viol_q;
    Rat max_bnd_viol_q;
    Rat max_int_viol_q;
    double raw_obj = 0.0;
    double max_row_viol = 0.0;
    double max_bnd_viol = 0.0;
    double max_int_viol = 0.0;
    bool exact_repaired_feas = false;
    Rat exact_repaired_obj_q;
    double exact_repaired_obj = 0.0;
};

SolAudit load_and_audit_solution(const std::string& sol_path, const MpsModel& m) {
    std::set<std::string> valid_vars;
    valid_vars.insert("b");
    for (int j = 1; j <= m.n; ++j) {
        std::string js = std::to_string(j);
        valid_vars.insert("s_" + js);
        valid_vars.insert("u_" + js);
        valid_vars.insert("xi_" + js);
        valid_vars.insert("z_" + js);
    }

    auto lines = read_gz_lines(sol_path);
    std::map<std::string, Rat> raw;
    bool seen_obj = false;
    for (const auto& line : lines) {
        auto t = split_ws(line);
        if (t.empty()) continue;
        need(t.size() == 2, "Malformed solution line in " + sol_path + ": " + line);
        if (t[0] == "=obj=") {
            need(!seen_obj, "Duplicate =obj= header in " + sol_path);
            seen_obj = true;
            (void)parse_exact_rat(t[1]);
            continue;
        }
        need(valid_vars.count(t[0]) == 1, "Unknown variable in solution " + sol_path + ": " + t[0]);
        need(raw.count(t[0]) == 0, "Duplicate variable in solution " + sol_path + ": " + t[0]);
        raw[t[0]] = parse_exact_rat(t[1]);
    }
    SolAudit sa;
    size_t pos = sol_path.find_last_of('/');
    sa.filename = (pos == std::string::npos) ? sol_path : sol_path.substr(pos + 1);
    sa.s.assign(m.n, Rat(0));
    sa.xi.assign(m.n, Rat(0));
    sa.z_snap.assign(m.n, Rat(0));

    Rat b_v = raw.count("b") ? raw["b"] : Rat(0);
    std::vector<Rat> u_v(m.n), s_v(m.n), xi_v(m.n), z_v(m.n);
    Rat zero(0), one(1), two(2), hundred(100), half(1, 2), tol(1, 100000), raw_obj(0), ex_obj(0);
    Rat max_rv(0), max_bv(0), max_iv(0), abs_u, diff, prod, tmp;
    bool ex_feas = true;

    for (int j = 0; j < m.n; ++j) {
        std::string ss = "s_" + std::to_string(j + 1);
        std::string us = "u_" + std::to_string(j + 1);
        std::string xs = "xi_" + std::to_string(j + 1);
        std::string zs = "z_" + std::to_string(j + 1);
        if (raw.count(ss)) s_v[j] = raw[ss];
        if (raw.count(us)) u_v[j] = raw[us];
        if (raw.count(xs)) xi_v[j] = raw[xs];
        if (raw.count(zs)) z_v[j] = raw[zs];

        int zi = (mpq_cmp(z_v[j].q, half.q) >= 0) ? 1 : 0;
        Rat zr(zi);
        mpq_sub(diff.q, z_v[j].q, zr.q);
        mpq_abs(diff.q, diff.q);
        need(mpq_cmp(diff.q, tol.q) < 0, "Official solution z_i far from binary");
        if (mpq_cmp(diff.q, max_iv.q) > 0) max_iv = diff;
        sa.z_snap[j] = zr;

        // Linking rows R_{n+j}: s_j + u_j >= 0, and R_{2n+j}: -s_j + u_j <= 0
        mpq_add(tmp.q, s_v[j].q, u_v[j].q);
        mpq_neg(tmp.q, tmp.q);
        if (mpq_cmp(tmp.q, max_rv.q) > 0) max_rv = tmp;
        mpq_sub(tmp.q, u_v[j].q, s_v[j].q);
        if (mpq_cmp(tmp.q, max_rv.q) > 0) max_rv = tmp;

        // Variable bounds: s_j >= 0, 0 <= xi_j <= 2, 0 <= z_j <= 1
        mpq_neg(tmp.q, s_v[j].q);
        if (mpq_cmp(tmp.q, max_bv.q) > 0) max_bv = tmp;
        mpq_neg(tmp.q, xi_v[j].q);
        if (mpq_cmp(tmp.q, max_bv.q) > 0) max_bv = tmp;
        mpq_sub(tmp.q, xi_v[j].q, two.q);
        if (mpq_cmp(tmp.q, max_bv.q) > 0) max_bv = tmp;
        mpq_neg(tmp.q, z_v[j].q);
        if (mpq_cmp(tmp.q, max_bv.q) > 0) max_bv = tmp;
        mpq_sub(tmp.q, z_v[j].q, one.q);
        if (mpq_cmp(tmp.q, max_bv.q) > 0) max_bv = tmp;

        sa.s[j] = (mpq_sgn(s_v[j].q) < 0) ? Rat(0) : s_v[j];
        sa.xi[j] = xi_v[j];

        mpq_mul(prod.q, m.cs[j].q, s_v[j].q); mpq_add(raw_obj.q, raw_obj.q, prod.q);
        mpq_mul(prod.q, m.cx[j].q, xi_v[j].q); mpq_add(raw_obj.q, raw_obj.q, prod.q);
        mpq_mul(prod.q, m.cz[j].q, z_v[j].q); mpq_add(raw_obj.q, raw_obj.q, prod.q);

        mpq_abs(abs_u.q, u_v[j].q);
        mpq_mul(prod.q, m.cs[j].q, abs_u.q); mpq_add(ex_obj.q, ex_obj.q, prod.q);
        mpq_mul(prod.q, m.cz[j].q, zr.q); mpq_add(ex_obj.q, ex_obj.q, prod.q);
    }

    for (int i = 0; i < m.n; ++i) {
        Rat au(0);
        for (const auto& [j, aij] : m.AR[i]) {
            mpq_mul(prod.q, aij.q, u_v[j].q);
            mpq_add(au.q, au.q, prod.q);
        }
        Rat yb = b_v;
        if (m.y[i] < 0) mpq_neg(yb.q, yb.q);

        Rat lhs = xi_v[i];
        mpq_mul(prod.q, hundred.q, z_v[i].q); mpq_add(lhs.q, lhs.q, prod.q);
        mpq_add(lhs.q, lhs.q, au.q);
        mpq_add(lhs.q, lhs.q, yb.q);
        mpq_sub(diff.q, one.q, lhs.q);
        if (mpq_cmp(diff.q, max_rv.q) > 0) max_rv = diff;

        Rat need_xi = one;
        mpq_mul(prod.q, hundred.q, sa.z_snap[i].q); mpq_sub(need_xi.q, need_xi.q, prod.q);
        mpq_sub(need_xi.q, need_xi.q, au.q);
        mpq_sub(need_xi.q, need_xi.q, yb.q);
        if (mpq_sgn(need_xi.q) < 0) need_xi = zero;
        if (mpq_cmp(need_xi.q, two.q) > 0) ex_feas = false;
        mpq_mul(prod.q, m.cx[i].q, need_xi.q); mpq_add(ex_obj.q, ex_obj.q, prod.q);
    }
    sa.raw_obj_q = raw_obj;
    sa.max_row_viol_q = max_rv;
    sa.max_bnd_viol_q = max_bv;
    sa.max_int_viol_q = max_iv;
    sa.raw_obj = raw_obj.to_double();
    sa.max_row_viol = max_rv.to_double();
    sa.max_bnd_viol = max_bv.to_double();
    sa.max_int_viol = max_iv.to_double();
    sa.exact_repaired_feas = ex_feas;
    sa.exact_repaired_obj_q = ex_obj;
    sa.exact_repaired_obj = ex_obj.to_double();
    return sa;
}

struct CutData {
    std::vector<std::pair<int, Rat>> lam;
    std::vector<std::pair<int, Rat>> rz;
    std::vector<Rat> abs_g;
};

struct SplitNode {
    std::string kind;
    int lid = -1, rid = -1;
    int var_idx = -1;
    long kval = 0;
    std::vector<int> S;
};

struct LeafData {
    Rat claimed_lb;
    std::vector<std::pair<int, Rat>> act_c;
    std::vector<std::pair<int, Rat>> act_b;
};

struct BranchRow {
    std::vector<int> S;
    int sgn;
    long rhs;
};

} // namespace


void print_solutions_json(const std::vector<SolAudit>& sols) {
    std::cout << ",\"solutions\":[";
    for (size_t i = 0; i < sols.size(); ++i) {
        if (i) std::cout << ",";
        std::cout << "{\"file\":\"" << sols[i].filename << "\",\"raw_obj\":";
        std::printf("%.9f", sols[i].raw_obj);
        std::cout << ",\"max_row_viol\":";
        std::printf("%.3e", sols[i].max_row_viol);
        std::cout << ",\"max_bnd_viol\":";
        std::printf("%.3e", sols[i].max_bnd_viol);
        std::cout << ",\"max_int_viol\":";
        std::printf("%.3e", sols[i].max_int_viol);
        std::cout << ",\"exact_repaired_feas\":" << (sols[i].exact_repaired_feas ? "true" : "false")
                  << ",\"exact_repaired_obj\":";
        std::printf("%.9f", sols[i].exact_repaired_obj);
        std::cout << ",\"exact_repaired_obj_num\":\"" << sols[i].exact_repaired_obj_q.num_str() << "\""
                  << ",\"exact_repaired_obj_den\":\"" << sols[i].exact_repaired_obj_q.den_str() << "\""
                  << ",\"raw_obj_num\":\"" << sols[i].raw_obj_q.num_str() << "\""
                  << ",\"raw_obj_den\":\"" << sols[i].raw_obj_q.den_str() << "\""
                  << ",\"max_row_viol_num\":\"" << sols[i].max_row_viol_q.num_str() << "\""
                  << ",\"max_row_viol_den\":\"" << sols[i].max_row_viol_q.den_str() << "\""
                  << ",\"max_bnd_viol_num\":\"" << sols[i].max_bnd_viol_q.num_str() << "\""
                  << ",\"max_bnd_viol_den\":\"" << sols[i].max_bnd_viol_q.den_str() << "\""
                  << ",\"max_int_viol_num\":\"" << sols[i].max_int_viol_q.num_str() << "\""
                  << ",\"max_int_viol_den\":\"" << sols[i].max_int_viol_q.den_str() << "\""
                  << "}";
    }
    std::cout << "]}\n";
}

void verify_v1_cert(const std::vector<std::string>& clines, const std::string& mps_base,
                    const std::string& mps_sha, const MpsModel& m, const std::vector<SolAudit>& sols) {
    size_t li = 1;
    auto next_tokens = [&]() -> std::vector<std::string> {
        while (li < clines.size() && clines[li].empty()) ++li;
        need(li < clines.size(), "Unexpected EOF in certificate");
        return split_ws(clines[li++]);
    };
auto t_inst = next_tokens();
    need(t_inst.size() == 3 && t_inst[0] == "INSTANCE", "Bad INSTANCE line");
    int cert_k = parse_strict_int(t_inst[1]);
    int cert_n = parse_strict_int(t_inst[2]);
    need(cert_n == m.n, "Certificate n != raw MPS n");
    need(mps_base == ("gsvm2rl" + std::to_string(cert_k) + ".mps.gz"), "Certificate k != MPS filename");

    auto t_glb = next_tokens();
    need(t_glb.size() == 3 && t_glb[0] == "GLOBAL_LB", "Bad GLOBAL_LB line");
    Rat claimed_global = parse_int_rat(t_glb[1], t_glb[2]);

    auto t_cuts = next_tokens();
    need(t_cuts.size() == 2 && t_cuts[0] == "CUTS", "Bad CUTS line");
    int num_cuts = parse_strict_int(t_cuts[1]);
    need(num_cuts > 0, "Zero cuts in certificate");

    std::vector<CutData> cuts(num_cuts);
    Rat one(1), zero(0), hundred(100), two(2);
    Rat min_sol_lhs(1000000);
    bool have_sol_lhs = false;

    for (int ci = 0; ci < num_cuts; ++ci) {
        auto tc = next_tokens();
        need(tc.size() >= 3 && tc[0] == "C", "Bad C line");
        need(parse_strict_int(tc[1]) == ci, "Cut ID out of order");
        int ksup = parse_strict_int(tc[2]);
        need(ksup >= 2 && tc.size() == static_cast<size_t>(3 + 3 * ksup), "Bad cut support length");

        CutData cd;
        cd.abs_g.assign(m.n, Rat(0));
        std::vector<Rat> gvec(m.n);
        std::set<int> seen_p;
        Rat sum_l(0), y_dot_l(0), prod, scaled;
        for (int s = 0; s < ksup; ++s) {
            int p = parse_strict_int(tc[3 + 3*s]);
            need(0 <= p && p < m.n, "Cut index out of range");
            need(seen_p.insert(p).second, "Duplicate cut index");
            Rat lp = parse_int_rat(tc[4 + 3*s], tc[5 + 3*s]);
            need(mpq_sgn(lp.q) > 0, "Non-positive cut lambda");
            mpq_add(sum_l.q, sum_l.q, lp.q);
            if (m.y[p] > 0) mpq_add(y_dot_l.q, y_dot_l.q, lp.q);
            else mpq_sub(y_dot_l.q, y_dot_l.q, lp.q);

            mpq_mul(scaled.q, hundred.q, lp.q);
            Rat rzp = (mpq_cmp(scaled.q, one.q) < 0) ? scaled : one;
            for (const auto& [j, aij] : m.AR[p]) {
                mpq_mul(prod.q, lp.q, aij.q);
                mpq_add(gvec[j].q, gvec[j].q, prod.q);
            }
            cd.lam.push_back({p, std::move(lp)});
            cd.rz.push_back({p, std::move(rzp)});
        }
        need(mpq_equal(sum_l.q, one.q), "Cut sum(lambda) != 1");
        need(mpq_sgn(y_dot_l.q) == 0, "Cut y.lambda != 0");
        for (int j = 0; j < m.n; ++j) mpq_abs(cd.abs_g[j].q, gvec[j].q);

        for (const auto& sa : sols) {
            Rat lhs(0);
            for (size_t s = 0; s < cd.lam.size(); ++s) {
                int p = cd.lam[s].first;
                if (mpq_sgn(sa.xi[p].q) != 0) {
                    mpq_mul(prod.q, cd.lam[s].second.q, sa.xi[p].q);
                    mpq_add(lhs.q, lhs.q, prod.q);
                }
                if (mpq_sgn(sa.z_snap[p].q) != 0) {
                    mpq_mul(prod.q, cd.rz[s].second.q, sa.z_snap[p].q);
                    mpq_add(lhs.q, lhs.q, prod.q);
                }
            }
            for (int j = 0; j < m.n; ++j) {
                if (mpq_sgn(sa.s[j].q) != 0 && mpq_sgn(cd.abs_g[j].q) != 0) {
                    mpq_mul(prod.q, cd.abs_g[j].q, sa.s[j].q);
                    mpq_add(lhs.q, lhs.q, prod.q);
                }
            }
            need(mpq_cmp(lhs.q, one.q) >= 0, "Cut violated official solution " + sa.filename);
            if (!have_sol_lhs || mpq_cmp(lhs.q, min_sol_lhs.q) < 0) {
                min_sol_lhs = lhs; have_sol_lhs = true;
            }
        }
        cuts[ci] = std::move(cd);
    }

    auto t_splits = next_tokens();
    need(t_splits.size() == 2 && t_splits[0] == "SPLITS", "Bad SPLITS line");
    int num_splits = parse_strict_int(t_splits[1]);
    need(num_splits >= 0, "Negative split count");
    std::map<int, SplitNode> splits;
    for (int si = 0; si < num_splits; ++si) {
        auto ts = next_tokens();
        need(ts.size() >= 6 && ts[0] == "S", "Bad S line");
        int nid = parse_strict_int(ts[1]);
        need(splits.count(nid) == 0, "Duplicate split node ID");
        SplitNode sn;
        sn.kind = ts[2];
        sn.lid = parse_strict_int(ts[3]);
        sn.rid = parse_strict_int(ts[4]);
        if (sn.kind == "var") {
            need(ts.size() == 6, "Bad var split");
            sn.var_idx = parse_strict_int(ts[5]);
            need(0 <= sn.var_idx && sn.var_idx < m.n, "var index out of range");
        } else if (sn.kind == "set0" || sn.kind == "set1") {
            int lenS = parse_strict_int(ts[5]);
            need(lenS >= 2 && ts.size() == static_cast<size_t>(6 + lenS), "Bad set0/set1 split");
            std::set<int> seen_s;
            for (int k = 0; k < lenS; ++k) {
                int v = parse_strict_int(ts[6 + k]);
                need(0 <= v && v < m.n && seen_s.insert(v).second, "Bad S index in set0/set1");
                sn.S.push_back(v);
            }
        } else if (sn.kind == "setk") {
            need(ts.size() >= 8, "Bad setk split");
            sn.kval = parse_strict_long(ts[5]);
            int lenS = parse_strict_int(ts[6]);
            need(lenS >= 2 && sn.kval >= 0 && ts.size() == static_cast<size_t>(7 + lenS), "Bad setk length");
            std::set<int> seen_s;
            for (int k = 0; k < lenS; ++k) {
                int v = parse_strict_int(ts[7 + k]);
                need(0 <= v && v < m.n && seen_s.insert(v).second, "Bad S index in setk");
                sn.S.push_back(v);
            }
        } else {
            fail("Unknown split kind: " + sn.kind);
        }
        splits[nid] = std::move(sn);
    }

    auto t_leaves = next_tokens();
    need(t_leaves.size() == 2 && t_leaves[0] == "LEAVES", "Bad LEAVES line");
    int num_leaves = parse_strict_int(t_leaves[1]);
    need(num_leaves == num_splits + 1, "Binary tree invariant violated: leaves != splits + 1");
    std::map<int, LeafData> leaves;
    for (int lidx = 0; lidx < num_leaves; ++lidx) {
        auto tl = next_tokens();
        need(tl.size() >= 6 && tl[0] == "L", "Bad L line");
        int nid = parse_strict_int(tl[1]);
        need(leaves.count(nid) == 0 && splits.count(nid) == 0, "Duplicate or colliding leaf ID");
        LeafData ld;
        ld.claimed_lb = parse_int_rat(tl[2], tl[3]);
        int n_ac = parse_strict_int(tl[4]);
        need(n_ac >= 0, "Negative act_c count");
        size_t pos = 5;
        need(pos + static_cast<size_t>(3 * n_ac) + 2 <= tl.size(), "Truncated L line");
        for (int j = 0; j < n_ac; ++j) {
            int ci = parse_strict_int(tl[pos]);
            need(0 <= ci && ci < num_cuts, "act_c cut ID out of range");
            Rat mv = parse_int_rat(tl[pos + 1], tl[pos + 2]);
            need(mpq_sgn(mv.q) >= 0, "Negative dual multiplier in act_c");
            ld.act_c.push_back({ci, std::move(mv)});
            pos += 3;
        }
        need(tl[pos] == "|", "Missing | separator in L line");
        ++pos;
        int n_ab = parse_strict_int(tl[pos++]);
        need(n_ab >= 0 && pos + static_cast<size_t>(3 * n_ab) == tl.size(), "Bad act_b in L line");
        for (int j = 0; j < n_ab; ++j) {
            int bi = parse_strict_int(tl[pos]);
            Rat mv = parse_int_rat(tl[pos + 1], tl[pos + 2]);
            need(mpq_sgn(mv.q) >= 0, "Negative dual multiplier in act_b");
            ld.act_b.push_back({bi, std::move(mv)});
            pos += 3;
        }
        leaves[nid] = std::move(ld);
    }
    auto t_end = next_tokens();
    need(t_end.size() == 1 && t_end[0] == "END", "Missing END marker");
    while (li < clines.size()) {
        need(split_ws(clines[li]).empty(), "Trailing data after END");
        ++li;
    }

    std::set<int> visited_nodes, visited_leaves;
    Rat weight_sum(0);
    bool have_global_min = false;
    Rat global_min(0);

    std::vector<Rat> rs(m.n), rx(m.n), rz(m.n);
    std::vector<uint8_t> F0(m.n, 0), F1(m.n, 0);
    std::vector<BranchRow> br_rows;

    auto verify_leaf = [&](int nid, int depth) {
        const auto& ld = leaves.at(nid);
        Rat w;
        mpz_set_ui(mpq_numref(w.q), 1);
        mpz_ui_pow_ui(mpq_denref(w.q), 2, static_cast<unsigned long>(depth));
        mpq_canonicalize(w.q);
        mpq_add(weight_sum.q, weight_sum.q, w.q);

        for (int j = 0; j < m.n; ++j) {
            mpq_set_ui(rs[j].q, 0, 1);
            mpq_set_ui(rx[j].q, 0, 1);
            mpq_set_ui(rz[j].q, 0, 1);
        }
        Rat tot(0), prod, ratio, sc(1), inv_sc, scaled, dx, dz, lb;
        for (const auto& [ci, mv] : ld.act_c) {
            const auto& cd = cuts[ci];
            mpq_add(tot.q, tot.q, mv.q);
            for (size_t s = 0; s < cd.lam.size(); ++s) {
                int p = cd.lam[s].first;
                mpq_mul(prod.q, mv.q, cd.lam[s].second.q);
                mpq_add(rx[p].q, rx[p].q, prod.q);
                mpq_mul(prod.q, mv.q, cd.rz[s].second.q);
                mpq_add(rz[p].q, rz[p].q, prod.q);
            }
            for (int j = 0; j < m.n; ++j) {
                if (mpq_sgn(cd.abs_g[j].q) != 0) {
                    mpq_mul(prod.q, mv.q, cd.abs_g[j].q);
                    mpq_add(rs[j].q, rs[j].q, prod.q);
                }
            }
        }
        for (const auto& [bi, mv] : ld.act_b) {
            need(0 <= bi && bi < static_cast<int>(br_rows.size()), "act_b index out of range");
            const auto& br = br_rows[bi];
            Rat rhs_q(br.rhs);
            mpq_mul(prod.q, mv.q, rhs_q.q);
            mpq_add(tot.q, tot.q, prod.q);
            if (br.sgn > 0) {
                for (int p : br.S) mpq_add(rz[p].q, rz[p].q, mv.q);
            } else {
                for (int p : br.S) mpq_sub(rz[p].q, rz[p].q, mv.q);
            }
        }
        for (int j = 0; j < m.n; ++j) {
            mpq_div(ratio.q, rs[j].q, m.cs[j].q);
            if (mpq_cmp(ratio.q, sc.q) > 0) mpq_set(sc.q, ratio.q);
        }
        mpq_inv(inv_sc.q, sc.q);
        mpq_mul(lb.q, tot.q, inv_sc.q);
        for (int p = 0; p < m.n; ++p) {
            mpq_mul(scaled.q, rx[p].q, inv_sc.q);
            mpq_sub(dx.q, m.cx[p].q, scaled.q);
            if (mpq_sgn(dx.q) < 0) {
                mpq_mul(prod.q, two.q, dx.q);
                mpq_add(lb.q, lb.q, prod.q);
            }
            mpq_mul(scaled.q, rz[p].q, inv_sc.q);
            mpq_sub(dz.q, m.cz[p].q, scaled.q);
            if (F1[p]) {
                mpq_add(lb.q, lb.q, dz.q);
            } else if (!F0[p] && mpq_sgn(dz.q) < 0) {
                mpq_add(lb.q, lb.q, dz.q);
            }
        }
        need(mpq_equal(lb.q, ld.claimed_lb.q), "Leaf " + std::to_string(nid) + " exact-Q bound mismatch");
        if (!have_global_min || mpq_cmp(lb.q, global_min.q) < 0) {
            global_min = lb; have_global_min = true;
        }
    };

    auto dfs = [&](auto&& self, int nid, int depth) -> void {
        need(depth <= 10000, "Tree depth overflow");
        need(visited_nodes.insert(nid).second, "Cycle or shared node in tree: " + std::to_string(nid));
        if (leaves.count(nid)) {
            need(visited_leaves.insert(nid).second, "Duplicate leaf visit");
            verify_leaf(nid, depth);
            return;
        }
        need(splits.count(nid) == 1, "Missing node in tree: " + std::to_string(nid));
        const auto& sn = splits.at(nid);
        if (sn.kind == "var") {
            int v = sn.var_idx;
            need(!F0[v] && !F1[v], "Re-branching already fixed variable");
            F0[v] = 1; self(self, sn.lid, depth + 1); F0[v] = 0;
            F1[v] = 1; self(self, sn.rid, depth + 1); F1[v] = 0;
        } else if (sn.kind == "set0") {
            std::vector<int> newly_f0;
            for (int v : sn.S) {
                need(!F1[v], "set0 conflicts with F1");
                if (!F0[v]) { F0[v] = 1; newly_f0.push_back(v); }
            }
            self(self, sn.lid, depth + 1);
            for (int v : newly_f0) F0[v] = 0;
            br_rows.push_back({sn.S, 1, 1});
            self(self, sn.rid, depth + 1);
            br_rows.pop_back();
        } else if (sn.kind == "set1") {
            br_rows.push_back({sn.S, -1, -(static_cast<long>(sn.S.size()) - 1)});
            self(self, sn.lid, depth + 1);
            br_rows.pop_back();
            std::vector<int> newly_f1;
            for (int v : sn.S) {
                need(!F0[v], "set1 conflicts with F0");
                if (!F1[v]) { F1[v] = 1; newly_f1.push_back(v); }
            }
            self(self, sn.rid, depth + 1);
            for (int v : newly_f1) F1[v] = 0;
        } else if (sn.kind == "setk") {
            br_rows.push_back({sn.S, -1, -sn.kval});
            self(self, sn.lid, depth + 1);
            br_rows.pop_back();
            br_rows.push_back({sn.S, 1, sn.kval + 1});
            self(self, sn.rid, depth + 1);
            br_rows.pop_back();
        }
    };

    dfs(dfs, 0, 0);
    need(static_cast<int>(visited_leaves.size()) == num_leaves, "Unreached leaves in certificate");
    need(static_cast<int>(visited_nodes.size()) == num_leaves + num_splits, "Unreached split nodes");
    need(mpq_equal(weight_sum.q, one.q), "Partition weight sum != 1");
    need(have_global_min && mpq_equal(global_min.q, claimed_global.q), "Global bound mismatch");

    std::cout << "{\"verifier\":\"A_cpp_gmp\",\"cert_format\":\"v1_onefold\""
              << ",\"instance\":\"gsvm2rl" << cert_k << "\""
              << ",\"n\":" << m.n
              << ",\"mps_sha256\":\"" << mps_sha << "\""
              << ",\"cuts\":" << num_cuts
              << ",\"splits\":" << num_splits
              << ",\"leaves\":" << num_leaves
              << ",\"global_lb_num\":\"" << global_min.num_str() << "\""
              << ",\"global_lb_den\":\"" << global_min.den_str() << "\""
              << ",\"global_lb_float\":";
    std::printf("%.9f", global_min.to_double());
    std::cout << ",\"min_sol_lhs_num\":\"" << (have_sol_lhs ? min_sol_lhs.num_str() : "0") << "\""
              << ",\"min_sol_lhs_den\":\"" << (have_sol_lhs ? min_sol_lhs.den_str() : "1") << "\""
              << ",\"solutions\":[";
    for (size_t i = 0; i < sols.size(); ++i) {
        if (i) std::cout << ",";
        std::cout << "{\"file\":\"" << sols[i].filename << "\",\"raw_obj\":";
        std::printf("%.9f", sols[i].raw_obj);
        std::cout << ",\"max_row_viol\":";
        std::printf("%.3e", sols[i].max_row_viol);
        std::cout << ",\"max_bnd_viol\":";
        std::printf("%.3e", sols[i].max_bnd_viol);
        std::cout << ",\"max_int_viol\":";
        std::printf("%.3e", sols[i].max_int_viol);
        std::cout << ",\"exact_repaired_feas\":" << (sols[i].exact_repaired_feas ? "true" : "false")
                  << ",\"exact_repaired_obj\":";
        std::printf("%.9f", sols[i].exact_repaired_obj);
        std::cout << ",\"exact_repaired_obj_num\":\"" << sols[i].exact_repaired_obj_q.num_str() << "\""
                  << ",\"exact_repaired_obj_den\":\"" << sols[i].exact_repaired_obj_q.den_str() << "\""
                  << ",\"raw_obj_num\":\"" << sols[i].raw_obj_q.num_str() << "\""
                  << ",\"raw_obj_den\":\"" << sols[i].raw_obj_q.den_str() << "\""
                  << ",\"max_row_viol_num\":\"" << sols[i].max_row_viol_q.num_str() << "\""
                  << ",\"max_row_viol_den\":\"" << sols[i].max_row_viol_q.den_str() << "\""
                  << ",\"max_bnd_viol_num\":\"" << sols[i].max_bnd_viol_q.num_str() << "\""
                  << ",\"max_bnd_viol_den\":\"" << sols[i].max_bnd_viol_q.den_str() << "\""
                  << ",\"max_int_viol_num\":\"" << sols[i].max_int_viol_q.num_str() << "\""
                  << ",\"max_int_viol_den\":\"" << sols[i].max_int_viol_q.den_str() << "\""
                  << "}";
    }
    std::cout << "]}\n";
}



void verify_v2_box_cert(const std::vector<std::string>& clines, const std::string& mps_base,
                        const std::string& mps_sha, const MpsModel& m, const std::vector<SolAudit>& sols) {
    size_t li = 1;
    auto next_tokens = [&]() -> std::vector<std::string> {
        while (li < clines.size() && clines[li].empty()) ++li;
        need(li < clines.size(), "Unexpected EOF in v2 certificate");
        return split_ws(clines[li++]);
    };

    auto ti = next_tokens();
    need(ti.size() == 4 && ti[0] == "INSTANCE", "Bad v2 INSTANCE line");
    int cert_k = parse_strict_int(ti[1]);
    int cert_n = parse_strict_int(ti[2]);
    int r = parse_strict_int(ti[3]);
    need(cert_n == m.n && r >= 1 && r <= 32, "Bad v2 instance dimensions");
    int d = r + 1;
    need(mps_base == ("gsvm2rl" + std::to_string(cert_k) + ".mps.gz"), "Certificate k != MPS filename");

    auto tsha = next_tokens();
    need(tsha.size() == 2 && tsha[0] == "MPS_SHA256", "Bad MPS_SHA256 line");
    need(tsha[1].size() == 64 && tsha[1] == mps_sha, "Certificate MPS_SHA256 mismatch");

    auto tglb = next_tokens();
    need(tglb.size() == 3 && tglb[0] == "GLOBAL_LB", "Bad GLOBAL_LB line");
    Rat global_lb = parse_int_rat(tglb[1], tglb[2]);
    need(mpq_sgn(global_lb.q) >= 0, "Negative GLOBAL_LB");

    auto tpub = next_tokens();
    need(tpub.size() == 3 && tpub[0] == "PRIMAL_UB", "Bad PRIMAL_UB line");
    Rat primal_ub = parse_int_rat(tpub[1], tpub[2]);
    need(mpq_cmp(global_lb.q, primal_ub.q) <= 0, "GLOBAL_LB > PRIMAL_UB");

    // 1. Exact primal witness verification directly against raw MPS
    auto tu = next_tokens();
    need(tu.size() >= 2 && tu[0] == "PRIMAL_U", "Bad PRIMAL_U line");
    int nnz_u = parse_strict_int(tu[1]);
    need(nnz_u >= 0 && nnz_u <= m.n && tu.size() == static_cast<size_t>(2 + 3 * nnz_u), "Bad PRIMAL_U length");
    std::vector<Rat> u_vec(m.n, Rat(0));
    std::set<int> seen_u;
    for (int p_i = 0; p_i < nnz_u; ++p_i) {
        int j = parse_strict_int(tu[2 + 3 * p_i]);
        need(j >= 0 && j < m.n && seen_u.insert(j).second, "Bad/duplicate PRIMAL_U index");
        u_vec[j] = parse_int_rat(tu[3 + 3 * p_i], tu[4 + 3 * p_i]);
    }

    auto tb = next_tokens();
    need(tb.size() == 3 && tb[0] == "PRIMAL_B", "Bad PRIMAL_B line");
    Rat b_val = parse_int_rat(tb[1], tb[2]);

    auto tz1 = next_tokens();
    need(tz1.size() >= 2 && tz1[0] == "PRIMAL_Z1", "Bad PRIMAL_Z1 line");
    int n_pz1 = parse_strict_int(tz1[1]);
    need(n_pz1 >= 0 && n_pz1 <= m.n && tz1.size() == static_cast<size_t>(2 + n_pz1), "Bad PRIMAL_Z1 length");
    std::vector<uint8_t> pz1(m.n, 0);
    std::set<int> seen_pz1;
    for (int p_i = 0; p_i < n_pz1; ++p_i) {
        int ri = parse_strict_int(tz1[2 + p_i]);
        need(ri >= 0 && ri < m.n && seen_pz1.insert(ri).second, "Bad/duplicate PRIMAL_Z1 index");
        pz1[ri] = 1;
    }

    Rat primal_obj(0), one(1), two(2), hundred(100), prod, abs_u, need_xi, au;
    for (int j = 0; j < m.n; ++j) {
        mpq_abs(abs_u.q, u_vec[j].q);
        mpq_mul(prod.q, m.cs[j].q, abs_u.q);
        mpq_add(primal_obj.q, primal_obj.q, prod.q);
    }
    for (int i = 0; i < m.n; ++i) {
        mpq_set_si(au.q, 0, 1);
        for (const auto& [j, aij] : m.AR[i]) {
            if (mpq_sgn(u_vec[j].q) != 0) {
                mpq_mul(prod.q, aij.q, u_vec[j].q);
                mpq_add(au.q, au.q, prod.q);
            }
        }
        if (m.y[i] > 0) mpq_add(au.q, au.q, b_val.q);
        else mpq_sub(au.q, au.q, b_val.q);
        mpq_set(need_xi.q, one.q);
        if (pz1[i]) mpq_sub(need_xi.q, need_xi.q, hundred.q);
        mpq_sub(need_xi.q, need_xi.q, au.q);
        if (mpq_sgn(need_xi.q) < 0) mpq_set_si(need_xi.q, 0, 1);
        need(mpq_cmp(need_xi.q, two.q) <= 0, "Primal witness infeasible: xi > 2");
        mpq_mul(prod.q, m.cx[i].q, need_xi.q);
        mpq_add(primal_obj.q, primal_obj.q, prod.q);
        if (pz1[i]) mpq_add(primal_obj.q, primal_obj.q, m.cz[i].q);
    }
    need(mpq_equal(primal_obj.q, primal_ub.q),
         "Primal witness objective mismatch: " + fmt_rat_bounded(primal_obj) + " vs " + fmt_rat_bounded(primal_ub));

    // 2. Factor scale + P_ROW + Q_ROW
    auto tfs = next_tokens();
    need(tfs.size() == 5 && tfs[0] == "FACTOR_SCALE", "Bad FACTOR_SCALE line");
    BigInt D = parse_bigint(tfs[1], false);
    BigInt SV = parse_bigint(tfs[2], false);
    BigInt delta_num = parse_bigint(tfs[3], false);
    BigInt delta_den = parse_bigint(tfs[4], false);
    need(mpz_sgn(D.z) > 0 && mpz_sgn(SV.z) > 0 && mpz_sgn(delta_num.z) >= 0 && mpz_sgn(delta_den.z) > 0,
         "Bad FACTOR_SCALE parameters");
    BigInt delta_num_D, DELTA_D, rem_d;
    mpz_mul(delta_num_D.z, delta_num.z, D.z);
    mpz_tdiv_qr(DELTA_D.z, rem_d.z, delta_num_D.z, delta_den.z);
    need(mpz_sgn(rem_d.z) == 0, "delta must be an integer multiple of 1/D");
    Rat delta_q;
    mpz_set(mpq_numref(delta_q.q), delta_num.z);
    mpz_set(mpq_denref(delta_q.q), delta_den.z);
    mpq_canonicalize(delta_q.q);

    std::vector<std::vector<BigInt>> P_int(m.n, std::vector<BigInt>(r));
    for (int i = 0; i < m.n; ++i) {
        auto tp = next_tokens();
        need(tp.size() == static_cast<size_t>(2 + r) && tp[0] == "P_ROW", "Bad P_ROW line");
        int ri = parse_strict_int(tp[1]);
        need(ri == i, "Out-of-order P_ROW");
        for (int k = 0; k < r; ++k) P_int[i][k] = parse_bigint(tp[2 + k], true);
    }

    std::vector<std::vector<BigInt>> Q_int(r, std::vector<BigInt>(m.n));
    for (int k = 0; k < r; ++k) {
        auto tq = next_tokens();
        need(tq.size() == static_cast<size_t>(2 + m.n) && tq[0] == "Q_ROW", "Bad Q_ROW line");
        int rk = parse_strict_int(tq[1]);
        need(rk == k, "Out-of-order Q_ROW");
        for (int j = 0; j < m.n; ++j) Q_int[k][j] = parse_bigint(tq[2 + j], true);
    }

    // 3. Exact raw-MPS rank-residual check: eps = max_{i,j} |A_{i,j} - (PQ)_{i,j}|, eps * GLOBAL_LB <= delta
    BigInt A_scale(1);
    for (int i = 0; i < m.n; ++i) {
        for (const auto& [j, aij] : m.AR[i]) {
            (void)j;
            mpz_lcm(A_scale.z, A_scale.z, mpq_denref(aij.q));
        }
    }
    BigInt D2, M_den, mul_A, mul_PQ, max_e_num(0), pq, e_num, tmp1, tmp2;
    mpz_mul(D2.z, D.z, D.z);
    mpz_lcm(M_den.z, A_scale.z, D2.z);
    mpz_divexact(mul_A.z, M_den.z, A_scale.z);
    mpz_divexact(mul_PQ.z, M_den.z, D2.z);

    std::vector<BigInt> row_map(m.n);
    for (int i = 0; i < m.n; ++i) {
        for (int j = 0; j < m.n; ++j) mpz_set_ui(row_map[j].z, 0);
        for (const auto& [j, aij] : m.AR[i]) {
            mpz_divexact(tmp1.z, A_scale.z, mpq_denref(aij.q));
            mpz_mul(row_map[j].z, mpq_numref(aij.q), tmp1.z);
        }
        for (int j = 0; j < m.n; ++j) {
            mpz_set_ui(pq.z, 0);
            for (int k = 0; k < r; ++k) {
                mpz_addmul(pq.z, P_int[i][k].z, Q_int[k][j].z);
            }
            mpz_mul(tmp1.z, row_map[j].z, mul_A.z);
            mpz_mul(tmp2.z, pq.z, mul_PQ.z);
            mpz_sub(e_num.z, tmp1.z, tmp2.z);
            mpz_abs(e_num.z, e_num.z);
            if (mpz_cmp(e_num.z, max_e_num.z) > 0) mpz_set(max_e_num.z, e_num.z);
        }
    }
    Rat eps_q;
    mpz_set(mpq_numref(eps_q.q), max_e_num.z);
    mpz_set(mpq_denref(eps_q.q), M_den.z);
    mpq_canonicalize(eps_q.q);
    Rat eps_lb;
    mpq_mul(eps_lb.q, eps_q.q, global_lb.q);
    need(mpq_cmp(eps_lb.q, delta_q.q) <= 0,
         "Rank residual not absorbed: eps*LB=" + fmt_rat_bounded(eps_lb) + " > delta=" + fmt_rat_bounded(delta_q));

    // Build K_int[i][0..r-1] = P_int[i], K_int[i][r] = y[i] * D
    std::vector<std::vector<BigInt>> K_int(m.n, std::vector<BigInt>(d));
    for (int i = 0; i < m.n; ++i) {
        for (int k = 0; k < r; ++k) K_int[i][k] = P_int[i][k];
        mpz_mul_si(K_int[i][r].z, D.z, static_cast<long>(m.y[i]));
    }

    // 4. Exact Root Box & 2*d Root Dual certifications
    auto trb = next_tokens();
    need(trb.size() == static_cast<size_t>(2 * d + 2) && trb[0] == "ROOT_BOX" && trb[1 + d] == "|",
         "Bad ROOT_BOX line");
    std::vector<BigInt> root_lo(d), root_hi(d);
    for (int j = 0; j < d; ++j) {
        root_lo[j] = parse_bigint(trb[1 + j], true);
        root_hi[j] = parse_bigint(trb[2 + d + j], true);
        need(mpz_cmp(root_lo[j].z, root_hi[j].z) < 0, "Empty or inverted ROOT_BOX");
    }

    Rat m101_delta(-101);
    mpq_sub(m101_delta.q, m101_delta.q, delta_q.q);
    std::set<std::pair<int, int>> seen_rduals;
    for (int rd_i = 0; rd_i < 2 * d; ++rd_i) {
        auto trd = next_tokens();
        need(trd.size() >= 4 && trd[0] == "ROOT_DUAL", "Bad ROOT_DUAL line");
        int coord = parse_strict_int(trd[1]);
        int sgn = parse_strict_int(trd[2]);
        int k_act = parse_strict_int(trd[3]);
        need(coord >= 0 && coord < d && (sgn == 1 || sgn == -1), "Bad ROOT_DUAL coord/sign");
        need(seen_rduals.insert({coord, sgn}).second, "Duplicate ROOT_DUAL");
        need(k_act >= 1 && trd.size() == static_cast<size_t>(4 + 3 * k_act), "Bad ROOT_DUAL length");

        std::set<int> seen_r;
        Rat nu_sum(0);
        std::vector<Rat> acc_k(d, Rat(0));
        Rat K_rk;
        for (int t_i = 0; t_i < k_act; ++t_i) {
            int ri = parse_strict_int(trd[4 + 3 * t_i]);
            need(ri >= 0 && ri < m.n && seen_r.insert(ri).second, "Bad/duplicate row in ROOT_DUAL");
            Rat nu = parse_int_rat(trd[5 + 3 * t_i], trd[6 + 3 * t_i]);
            need(mpq_sgn(nu.q) >= 0, "Negative multiplier in ROOT_DUAL");
            mpq_add(nu_sum.q, nu_sum.q, nu.q);
            for (int k = 0; k < d; ++k) {
                mpz_set(mpq_numref(K_rk.q), K_int[ri][k].z);
                mpz_set(mpq_denref(K_rk.q), D.z);
                mpq_canonicalize(K_rk.q);
                mpq_mul(prod.q, nu.q, K_rk.q);
                mpq_add(acc_k[k].q, acc_k[k].q, prod.q);
            }
        }
        for (int k = 0; k < d; ++k) {
            Rat target_k(k == coord ? sgn : 0);
            need(mpq_equal(acc_k[k].q, target_k.q), "ROOT_DUAL stationarity failed");
        }
        Rat bound_q, box_q;
        mpq_mul(bound_q.q, m101_delta.q, nu_sum.q);
        if (sgn == 1) {
            mpz_set(mpq_numref(box_q.q), root_lo[coord].z);
            mpz_set(mpq_denref(box_q.q), SV.z);
            mpq_canonicalize(box_q.q);
            need(mpq_cmp(box_q.q, bound_q.q) <= 0, "ROOT_BOX lo too tight");
        } else {
            mpq_neg(bound_q.q, bound_q.q);
            mpz_set(mpq_numref(box_q.q), root_hi[coord].z);
            mpz_set(mpq_denref(box_q.q), SV.z);
            mpq_canonicalize(box_q.q);
            need(mpq_cmp(box_q.q, bound_q.q) >= 0, "ROOT_BOX hi too tight");
        }
    }
    need(static_cast<int>(seen_rduals.size()) == 2 * d, "Incomplete ROOT_DUAL set");

    // 5. Exact Gauge vector check
    auto tgau = next_tokens();
    need(tgau.size() == static_cast<size_t>(2 + r) && tgau[0] == "GAUGE", "Bad GAUGE line");
    BigInt G_den = parse_bigint(tgau[1], false);
    need(mpz_sgn(G_den.z) > 0, "Non-positive GAUGE denominator");
    std::vector<BigInt> G_num(r);
    for (int k = 0; k < r; ++k) G_num[k] = parse_bigint(tgau[2 + k], true);
    BigInt GD;
    mpz_mul(GD.z, G_den.z, D.z);
    for (int j = 0; j < m.n; ++j) {
        BigInt gq_num(0);
        for (int k = 0; k < r; ++k) mpz_addmul(gq_num.z, G_num[k].z, Q_int[k][j].z);
        mpz_abs(gq_num.z, gq_num.z);
        Rat gq_r;
        mpz_set(mpq_numref(gq_r.q), gq_num.z);
        mpz_set(mpq_denref(gq_r.q), GD.z);
        mpq_canonicalize(gq_r.q);
        need(mpq_cmp(gq_r.q, m.cs[j].q) <= 0, "GAUGE dual violated");
    }

    // 6. Exact Raw-MPS Incumbent Dual check
    auto tinc = next_tokens();
    need(tinc.size() >= 4 && tinc[0] == "INCUMBENT_DUAL", "Bad INCUMBENT_DUAL line");
    int n_iz1 = parse_strict_int(tinc[1]);
    need(n_iz1 >= 0 && n_iz1 <= m.n && static_cast<size_t>(2 + n_iz1) < tinc.size() && tinc[2 + n_iz1] == "|",
         "Bad INCUMBENT_DUAL Z1");
    std::vector<uint8_t> inc_z1(m.n, 0);
    std::set<int> seen_iz1;
    for (int t_i = 0; t_i < n_iz1; ++t_i) {
        int ri = parse_strict_int(tinc[2 + t_i]);
        need(ri >= 0 && ri < m.n && seen_iz1.insert(ri).second, "Bad/duplicate INCUMBENT_DUAL Z1 index");
        inc_z1[ri] = 1;
    }
    size_t pos_inc = static_cast<size_t>(3 + n_iz1);
    need(pos_inc < tinc.size(), "Truncated INCUMBENT_DUAL");
    int n_ialpha = parse_strict_int(tinc[pos_inc++]);
    need(n_ialpha >= 0 && n_ialpha <= m.n && tinc.size() == pos_inc + static_cast<size_t>(3 * n_ialpha),
         "Bad INCUMBENT_DUAL alpha length");
    std::vector<Rat> inc_alpha(m.n, Rat(0));
    std::set<int> seen_ia;
    for (int t_i = 0; t_i < n_ialpha; ++t_i) {
        int ri = parse_strict_int(tinc[pos_inc + 3 * t_i]);
        need(ri >= 0 && ri < m.n && seen_ia.insert(ri).second, "Bad/duplicate INCUMBENT_DUAL alpha index");
        Rat av = parse_int_rat(tinc[pos_inc + 3 * t_i + 1], tinc[pos_inc + 3 * t_i + 2]);
        need(mpq_sgn(av.q) >= 0 && mpq_cmp(av.q, m.cx[ri].q) <= 0, "INCUMBENT_DUAL alpha out of [0, cx]");
        inc_alpha[ri] = av;
    }

    Rat ay_sum(0), inc_dual_val(0), ninety_nine(99);
    std::vector<Rat> aA_col(m.n, Rat(0));
    for (int i = 0; i < m.n; ++i) {
        if (mpq_sgn(inc_alpha[i].q) != 0) {
            if (m.y[i] > 0) mpq_add(ay_sum.q, ay_sum.q, inc_alpha[i].q);
            else mpq_sub(ay_sum.q, ay_sum.q, inc_alpha[i].q);
            for (const auto& [j, aij] : m.AR[i]) {
                mpq_mul(prod.q, inc_alpha[i].q, aij.q);
                mpq_add(aA_col[j].q, aA_col[j].q, prod.q);
            }
        }
        if (inc_z1[i]) {
            mpq_add(inc_dual_val.q, inc_dual_val.q, m.cz[i].q);
            mpq_mul(prod.q, ninety_nine.q, inc_alpha[i].q);
            mpq_sub(inc_dual_val.q, inc_dual_val.q, prod.q);
        } else {
            mpq_add(inc_dual_val.q, inc_dual_val.q, inc_alpha[i].q);
        }
    }
    need(mpq_sgn(ay_sum.q) == 0, "INCUMBENT_DUAL fails alpha^T y == 0");
    for (int j = 0; j < m.n; ++j) {
        mpq_abs(abs_u.q, aA_col[j].q);
        need(mpq_cmp(abs_u.q, m.cs[j].q) <= 0, "INCUMBENT_DUAL fails |alpha^T A_j| <= cs_j");
    }
    need(mpq_cmp(inc_dual_val.q, global_lb.q) >= 0, "INCUMBENT_DUAL value < GLOBAL_LB");

    // 7. Precompute exact GMP integer scales for zero-division tree verification
    BigInt C_SCALE(1);
    for (int i = 0; i < m.n; ++i) {
        mpz_lcm(C_SCALE.z, C_SCALE.z, mpq_denref(m.cx[i].q));
        mpz_lcm(C_SCALE.z, C_SCALE.z, mpq_denref(m.cz[i].q));
    }
    std::vector<BigInt> cx_int(m.n), cz_int(m.n), cz_DS(m.n);
    BigInt DS, DELTA_DS, M101_DS, M99_DS, M1_DS, P1_DS, A_ONE_DS, A_M99_DS, A_M101_DS;
    mpz_mul(DS.z, D.z, SV.z);
    mpz_mul(DELTA_DS.z, DELTA_D.z, SV.z);
    mpz_mul_si(M101_DS.z, DS.z, -101);
    mpz_mul_si(M99_DS.z, DS.z, -99);
    mpz_neg(M1_DS.z, DS.z);
    mpz_set(P1_DS.z, DS.z);
    mpz_sub(A_ONE_DS.z, P1_DS.z, DELTA_DS.z);
    mpz_sub(A_M99_DS.z, M99_DS.z, DELTA_DS.z);
    mpz_sub(A_M101_DS.z, M101_DS.z, DELTA_DS.z);

    for (int i = 0; i < m.n; ++i) {
        mpz_divexact(tmp1.z, C_SCALE.z, mpq_denref(m.cx[i].q));
        mpz_mul(cx_int[i].z, mpq_numref(m.cx[i].q), tmp1.z);
        mpz_divexact(tmp1.z, C_SCALE.z, mpq_denref(m.cz[i].q));
        mpz_mul(cz_int[i].z, mpq_numref(m.cz[i].q), tmp1.z);
        mpz_mul(cz_DS[i].z, cz_int[i].z, DS.z);
    }
    std::vector<BigInt> G_num_D(r);
    for (int k = 0; k < r; ++k) mpz_mul(G_num_D[k].z, G_num[k].z, D.z);

    // Precompute C_SCALE * DS * G_den * OPT_NUM (part of RHS)
    BigInt OPT_RHS_BASE;
    mpz_mul(OPT_RHS_BASE.z, mpq_numref(global_lb.q), C_SCALE.z);
    mpz_mul(OPT_RHS_BASE.z, OPT_RHS_BASE.z, DS.z);
    mpz_mul(OPT_RHS_BASE.z, OPT_RHS_BASE.z, G_den.z);

    BigInt C_SCALE_G_DEN;
    mpz_mul(C_SCALE_G_DEN.z, C_SCALE.z, G_den.z);

    // Root active rows
    struct StackFrame {
        std::vector<BigInt> lo, hi;
        std::vector<int> act;
        std::vector<BigInt> Lt, Ut;
        BigInt fbase;
        int depth;
    };

    StackFrame root_f;
    root_f.lo = root_lo;
    root_f.hi = root_hi;
    root_f.fbase = BigInt(0);
    root_f.depth = 0;

    BigInt lt_v, ut_v, l_raw, u_raw, lhs_u, lhs_l;
    for (int i = 0; i < m.n; ++i) {
        mpz_set_ui(lt_v.z, 0);
        mpz_set_ui(ut_v.z, 0);
        for (int j = 0; j < d; ++j) {
            int s = mpz_sgn(K_int[i][j].z);
            if (s > 0) {
                mpz_addmul(lt_v.z, K_int[i][j].z, root_lo[j].z);
                mpz_addmul(ut_v.z, K_int[i][j].z, root_hi[j].z);
            } else if (s < 0) {
                mpz_addmul(lt_v.z, K_int[i][j].z, root_hi[j].z);
                mpz_addmul(ut_v.z, K_int[i][j].z, root_lo[j].z);
            }
        }
        mpz_sub(l_raw.z, lt_v.z, DELTA_DS.z);
        mpz_add(u_raw.z, ut_v.z, DELTA_DS.z);
        if (mpz_cmp(l_raw.z, P1_DS.z) >= 0) continue;
        mpz_sub(tmp1.z, P1_DS.z, u_raw.z);
        mpz_mul(lhs_u.z, cx_int[i].z, tmp1.z);
        if (mpz_cmp(lhs_u.z, cz_DS[i].z) >= 0 && mpz_cmp(l_raw.z, M99_DS.z) >= 0) {
            mpz_add(root_f.fbase.z, root_f.fbase.z, cz_DS[i].z);
            continue;
        }
        root_f.act.push_back(i);
        root_f.Lt.push_back(lt_v);
        root_f.Ut.push_back(ut_v);
    }

    // 8. Exact preorder binary box-partition tree verification
    auto tth = next_tokens();
    need(tth.size() == 4 && tth[0] == "TREE_NODES" && tth[2] == "LEAVES", "Bad TREE_NODES header");
    long num_nodes = parse_strict_long(tth[1]);
    long num_leaves = parse_strict_long(tth[3]);
    need(num_leaves >= 1 && num_nodes == 2 * num_leaves - 1, "Invalid binary tree node/leaf counts");

    std::vector<StackFrame> stack;
    stack.push_back(std::move(root_f));
    long visited_nodes = 0, visited_leaves = 0, n_env = 0, n_inc = 0, n_inf = 0;
    Rat weight_sum(0), wterm;

    // Scratch vectors for E leaves (avoid per-leaf allocations)
    std::vector<uint8_t> has_env(m.n, 0), has_ex(m.n, 0), has_dom(m.n, 0);
    std::vector<BigInt> env_v(m.n), ex_v(m.n), dom_v(m.n);
    std::vector<int> touched_env, touched_ex, touched_dom;
    std::vector<BigInt> q_k(d);
    BigInt base_int, dual_a, lsum, l_cl, qj, box_pen, lhs_val, rhs_val, chk_l, chk_r;

    while (!stack.empty()) {
        StackFrame cur = std::move(stack.back());
        stack.pop_back();
        need(cur.depth <= MAX_TREE_DEPTH, "Tree depth overflow");
        auto toks = next_tokens();
        ++visited_nodes;
        const std::string& kind = toks[0];

        if (kind == "S") {
            need(toks.size() == 4, "Bad S node line");
            int c = parse_strict_int(toks[1]);
            BigInt sp_n = parse_bigint(toks[2], true);
            BigInt sp_d = parse_bigint(toks[3], false);
            need(c >= 0 && c < d && mpz_sgn(sp_d.z) > 0, "Bad S split coordinate or denominator");
            BigInt q_sv, r_sv, sp_int, dlo, dhi;
            mpz_tdiv_qr(q_sv.z, r_sv.z, SV.z, sp_d.z);
            need(mpz_sgn(r_sv.z) == 0, "Split denominator does not divide SV");
            mpz_mul(sp_int.z, sp_n.z, q_sv.z);
            need(mpz_cmp(cur.lo[c].z, sp_int.z) < 0 && mpz_cmp(sp_int.z, cur.hi[c].z) < 0,
                 "Split point outside open box interval (lo, hi)");
            mpz_sub(dlo.z, sp_int.z, cur.lo[c].z);
            mpz_sub(dhi.z, sp_int.z, cur.hi[c].z);

            StackFrame lf, rf;
            lf.lo = cur.lo; lf.hi = cur.hi; lf.hi[c] = sp_int; lf.fbase = cur.fbase; lf.depth = cur.depth + 1;
            rf.lo = cur.lo; rf.lo[c] = sp_int; rf.hi = cur.hi; rf.fbase = cur.fbase; rf.depth = cur.depth + 1;
            lf.act.reserve(cur.act.size()); lf.Lt.reserve(cur.act.size()); lf.Ut.reserve(cur.act.size());
            rf.act.reserve(cur.act.size()); rf.Lt.reserve(cur.act.size()); rf.Ut.reserve(cur.act.size());

            BigInt llt, lut, rlt, rut;
            for (size_t k_idx = 0; k_idx < cur.act.size(); ++k_idx) {
                int i = cur.act[k_idx];
                const BigInt& kc = K_int[i][c];
                int ks = mpz_sgn(kc.z);
                if (ks > 0) {
                    mpz_set(llt.z, cur.Lt[k_idx].z);
                    mpz_set(lut.z, cur.Ut[k_idx].z); mpz_addmul(lut.z, kc.z, dhi.z);
                    mpz_set(rlt.z, cur.Lt[k_idx].z); mpz_addmul(rlt.z, kc.z, dlo.z);
                    mpz_set(rut.z, cur.Ut[k_idx].z);
                } else if (ks < 0) {
                    mpz_set(llt.z, cur.Lt[k_idx].z); mpz_addmul(llt.z, kc.z, dhi.z);
                    mpz_set(lut.z, cur.Ut[k_idx].z);
                    mpz_set(rlt.z, cur.Lt[k_idx].z);
                    mpz_set(rut.z, cur.Ut[k_idx].z); mpz_addmul(rut.z, kc.z, dlo.z);
                } else {
                    mpz_set(llt.z, cur.Lt[k_idx].z); mpz_set(lut.z, cur.Ut[k_idx].z);
                    mpz_set(rlt.z, cur.Lt[k_idx].z); mpz_set(rut.z, cur.Ut[k_idx].z);
                }
                // Classify left
                mpz_sub(l_raw.z, llt.z, DELTA_DS.z);
                mpz_add(u_raw.z, lut.z, DELTA_DS.z);
                if (mpz_cmp(l_raw.z, P1_DS.z) < 0) {
                    mpz_sub(tmp1.z, P1_DS.z, u_raw.z);
                    mpz_mul(lhs_u.z, cx_int[i].z, tmp1.z);
                    if (mpz_cmp(lhs_u.z, cz_DS[i].z) >= 0 && mpz_cmp(l_raw.z, M99_DS.z) >= 0) {
                        mpz_add(lf.fbase.z, lf.fbase.z, cz_DS[i].z);
                    } else {
                        lf.act.push_back(i); lf.Lt.push_back(llt); lf.Ut.push_back(lut);
                    }
                }
                // Classify right
                mpz_sub(l_raw.z, rlt.z, DELTA_DS.z);
                mpz_add(u_raw.z, rut.z, DELTA_DS.z);
                if (mpz_cmp(l_raw.z, P1_DS.z) < 0) {
                    mpz_sub(tmp1.z, P1_DS.z, u_raw.z);
                    mpz_mul(lhs_u.z, cx_int[i].z, tmp1.z);
                    if (mpz_cmp(lhs_u.z, cz_DS[i].z) >= 0 && mpz_cmp(l_raw.z, M99_DS.z) >= 0) {
                        mpz_add(rf.fbase.z, rf.fbase.z, cz_DS[i].z);
                    } else {
                        rf.act.push_back(i); rf.Lt.push_back(rlt); rf.Ut.push_back(rut);
                    }
                }
            }
            stack.push_back(std::move(rf));
            stack.push_back(std::move(lf));

        } else if (kind == "I") {
            need(toks.size() == 2, "Bad I leaf line");
            ++visited_leaves; ++n_inf;
            mpz_set_ui(mpq_numref(wterm.q), 1);
            mpz_set_ui(mpq_denref(wterm.q), 1);
            mpz_mul_2exp(mpq_denref(wterm.q), mpq_denref(wterm.q), static_cast<mp_bitcnt_t>(cur.depth));
            mpq_add(weight_sum.q, weight_sum.q, wterm.q);

            int ri = parse_strict_int(toks[1]);
            need(ri >= 0 && ri < m.n, "I leaf row out of range");
            mpz_set_ui(ut_v.z, 0);
            for (int j = 0; j < d; ++j) {
                int s = mpz_sgn(K_int[ri][j].z);
                if (s > 0) mpz_addmul(ut_v.z, K_int[ri][j].z, cur.hi[j].z);
                else if (s < 0) mpz_addmul(ut_v.z, K_int[ri][j].z, cur.lo[j].z);
            }
            mpz_add(u_raw.z, ut_v.z, DELTA_DS.z);
            need(mpz_cmp(u_raw.z, M101_DS.z) < 0, "I leaf row not strictly infeasible (U >= -101)");

        } else if (kind == "C") {
            need(toks.size() == 2, "Bad C leaf line");
            ++visited_leaves; ++n_inc;
            mpz_set_ui(mpq_numref(wterm.q), 1);
            mpz_set_ui(mpq_denref(wterm.q), 1);
            mpz_mul_2exp(mpq_denref(wterm.q), mpq_denref(wterm.q), static_cast<mp_bitcnt_t>(cur.depth));
            mpq_add(weight_sum.q, weight_sum.q, wterm.q);

            int inc_id = parse_strict_int(toks[1]);
            need(inc_id == 0, "Unknown incumbent dual ID");
            for (int i = 0; i < m.n; ++i) {
                mpz_set_ui(lt_v.z, 0);
                mpz_set_ui(ut_v.z, 0);
                for (int j = 0; j < d; ++j) {
                    int s = mpz_sgn(K_int[i][j].z);
                    if (s > 0) {
                        mpz_addmul(lt_v.z, K_int[i][j].z, cur.lo[j].z);
                        mpz_addmul(ut_v.z, K_int[i][j].z, cur.hi[j].z);
                    } else if (s < 0) {
                        mpz_addmul(lt_v.z, K_int[i][j].z, cur.hi[j].z);
                        mpz_addmul(ut_v.z, K_int[i][j].z, cur.lo[j].z);
                    }
                }
                if (inc_z1[i]) {
                    mpz_add(u_raw.z, ut_v.z, DELTA_DS.z);
                    need(mpz_cmp(u_raw.z, M1_DS.z) < 0, "C leaf fails forced z=1 (U >= -1)");
                } else if (mpq_sgn(inc_alpha[i].q) > 0) {
                    mpz_sub(l_raw.z, lt_v.z, DELTA_DS.z);
                    mpz_sub(tmp1.z, P1_DS.z, l_raw.z);
                    mpz_mul(chk_l.z, mpq_numref(inc_alpha[i].q), tmp1.z);
                    mpz_mul(chk_l.z, chk_l.z, C_SCALE.z);
                    mpz_mul(chk_r.z, cz_DS[i].z, mpq_denref(inc_alpha[i].q));
                    need(mpz_cmp(chk_l.z, chk_r.z) <= 0, "C leaf fails alpha_i*(1-L_i) <= cz_i");
                }
            }

        } else if (kind == "E") {
            need(toks.size() >= 8, "Bad E leaf line");
            ++visited_leaves; ++n_env;
            mpz_set_ui(mpq_numref(wterm.q), 1);
            mpz_set_ui(mpq_denref(wterm.q), 1);
            mpz_mul_2exp(mpq_denref(wterm.q), mpq_denref(wterm.q), static_cast<mp_bitcnt_t>(cur.depth));
            mpq_add(weight_sum.q, weight_sum.q, wterm.q);

            BigInt qden = parse_bigint(toks[1], false);
            BigInt gn = parse_bigint(toks[2], false);
            need(mpz_sgn(qden.z) > 0 && mpz_sgn(gn.z) >= 0 && mpz_cmp(gn.z, qden.z) <= 0,
                 "Bad E leaf qden or gamma");

            int n_el = parse_strict_int(toks[3]);
            need(n_el >= 0, "Negative env count in E leaf");
            size_t pos = 4;
            need(pos + static_cast<size_t>(2 * n_el) < toks.size(), "Truncated E leaf env list");
            touched_env.clear(); touched_ex.clear(); touched_dom.clear();
            for (int t_i = 0; t_i < n_el; ++t_i) {
                int ri = parse_strict_int(toks[pos]);
                BigInt rv = parse_bigint(toks[pos + 1], false);
                need(ri >= 0 && ri < m.n && !has_env[ri] && mpz_sgn(rv.z) >= 0, "Bad/duplicate env term in E leaf");
                has_env[ri] = 1; env_v[ri] = std::move(rv); touched_env.push_back(ri);
                pos += 2;
            }
            need(toks[pos] == "|", "Missing first | in E leaf");
            ++pos;

            need(pos < toks.size(), "Truncated E leaf ex count");
            int n_exl = parse_strict_int(toks[pos++]);
            need(n_exl >= 0 && pos + static_cast<size_t>(2 * n_exl) < toks.size(), "Truncated E leaf ex list");
            for (int t_i = 0; t_i < n_exl; ++t_i) {
                int ri = parse_strict_int(toks[pos]);
                BigInt rv = parse_bigint(toks[pos + 1], false);
                need(ri >= 0 && ri < m.n && !has_ex[ri] && mpz_sgn(rv.z) >= 0, "Bad/duplicate ex term in E leaf");
                has_ex[ri] = 1; ex_v[ri] = std::move(rv); touched_ex.push_back(ri);
                pos += 2;
            }
            need(toks[pos] == "|", "Missing second | in E leaf");
            ++pos;

            need(pos < toks.size(), "Truncated E leaf dom count");
            int n_doml = parse_strict_int(toks[pos++]);
            need(n_doml >= 0 && pos + static_cast<size_t>(2 * n_doml) == toks.size(), "Bad E leaf dom list length");
            for (int t_i = 0; t_i < n_doml; ++t_i) {
                int ri = parse_strict_int(toks[pos]);
                BigInt rv = parse_bigint(toks[pos + 1], false);
                need(ri >= 0 && ri < m.n && !has_dom[ri] && mpz_sgn(rv.z) >= 0, "Bad/duplicate dom term in E leaf");
                has_dom[ri] = 1; dom_v[ri] = std::move(rv); touched_dom.push_back(ri);
                pos += 2;
            }

            mpz_set(base_int.z, cur.fbase.z);
            mpz_set_ui(dual_a.z, 0);
            for (int j = 0; j < d; ++j) mpz_set_ui(q_k[j].z, 0);
            int used_env = 0, used_ex = 0, used_dom = 0;

            for (size_t k_idx = 0; k_idx < cur.act.size(); ++k_idx) {
                int i = cur.act[k_idx];
                mpz_sub(l_raw.z, cur.Lt[k_idx].z, DELTA_DS.z);
                mpz_add(u_raw.z, cur.Ut[k_idx].z, DELTA_DS.z);
                if (mpz_cmp(l_raw.z, M101_DS.z) < 0) mpz_set(l_cl.z, M101_DS.z);
                else mpz_set(l_cl.z, l_raw.z);
                mpz_set_ui(lsum.z, 0);

                if (has_dom[i]) {
                    ++used_dom;
                    mpz_addmul(dual_a.z, dom_v[i].z, A_M101_DS.z);
                    mpz_add(lsum.z, lsum.z, dom_v[i].z);
                }
                if (has_ex[i]) {
                    ++used_ex;
                    mpz_mul(chk_l.z, ex_v[i].z, C_SCALE.z);
                    mpz_mul(chk_r.z, cx_int[i].z, qden.z);
                    need(mpz_cmp(chk_l.z, chk_r.z) <= 0, "E leaf excess cap violated");
                    mpz_addmul(dual_a.z, ex_v[i].z, A_M99_DS.z);
                    mpz_add(lsum.z, lsum.z, ex_v[i].z);
                }
                mpz_sub(tmp1.z, P1_DS.z, u_raw.z);
                mpz_mul(lhs_u.z, cx_int[i].z, tmp1.z);
                if (mpz_cmp(lhs_u.z, cz_DS[i].z) >= 0) {
                    need(!has_env[i], "E leaf env multiplier forbidden on full row");
                    mpz_add(base_int.z, base_int.z, cz_DS[i].z);
                } else {
                    mpz_sub(tmp1.z, P1_DS.z, l_cl.z);
                    mpz_mul(lhs_l.z, cx_int[i].z, tmp1.z);
                    if (mpz_cmp(lhs_l.z, cz_DS[i].z) <= 0) {
                        if (has_env[i]) {
                            ++used_env;
                            mpz_mul(chk_l.z, env_v[i].z, C_SCALE.z);
                            mpz_mul(chk_r.z, cx_int[i].z, qden.z);
                            need(mpz_cmp(chk_l.z, chk_r.z) <= 0, "E leaf hinge cap violated");
                            mpz_addmul(dual_a.z, env_v[i].z, A_ONE_DS.z);
                            mpz_add(lsum.z, lsum.z, env_v[i].z);
                        }
                    } else if (mpz_cmp(u_raw.z, P1_DS.z) >= 0) {
                        if (has_env[i]) {
                            ++used_env;
                            mpz_mul(chk_l.z, env_v[i].z, C_SCALE.z);
                            mpz_mul(chk_l.z, chk_l.z, tmp1.z);
                            mpz_mul(chk_r.z, cz_DS[i].z, qden.z);
                            need(mpz_cmp(chk_l.z, chk_r.z) <= 0, "E leaf chord1 cap violated");
                            mpz_addmul(dual_a.z, env_v[i].z, A_ONE_DS.z);
                            mpz_add(lsum.z, lsum.z, env_v[i].z);
                        }
                    } else {
                        mpz_add(base_int.z, base_int.z, lhs_u.z);
                        if (has_env[i]) {
                            ++used_env;
                            mpz_sub(tmp2.z, u_raw.z, l_cl.z);
                            mpz_mul(chk_l.z, env_v[i].z, C_SCALE.z);
                            mpz_mul(chk_l.z, chk_l.z, tmp2.z);
                            mpz_sub(chk_r.z, cz_DS[i].z, lhs_u.z);
                            mpz_mul(chk_r.z, chk_r.z, qden.z);
                            need(mpz_cmp(chk_l.z, chk_r.z) <= 0, "E leaf chord2 cap violated");
                            mpz_sub(tmp2.z, u_raw.z, DELTA_DS.z);
                            mpz_addmul(dual_a.z, env_v[i].z, tmp2.z);
                            mpz_add(lsum.z, lsum.z, env_v[i].z);
                        }
                    }
                }
                if (mpz_sgn(lsum.z) != 0) {
                    for (int j = 0; j < d; ++j) mpz_addmul(q_k[j].z, lsum.z, K_int[i][j].z);
                }
            }

            for (int ri : touched_env) has_env[ri] = 0;
            for (int ri : touched_ex) has_ex[ri] = 0;
            for (int ri : touched_dom) has_dom[ri] = 0;
            need(used_env == n_el && used_ex == n_exl && used_dom == n_doml,
                 "E leaf cites inactive/fixed row multiplier");

            mpz_set_ui(box_pen.z, 0);
            for (int j = 0; j < d; ++j) {
                mpz_mul(qj.z, q_k[j].z, G_den.z);
                if (j < r && mpz_sgn(gn.z) != 0) {
                    mpz_submul(qj.z, gn.z, G_num_D[j].z);
                }
                int s = mpz_sgn(qj.z);
                if (s > 0) mpz_addmul(box_pen.z, qj.z, cur.hi[j].z);
                else if (s < 0) mpz_addmul(box_pen.z, qj.z, cur.lo[j].z);
            }

            // lhs_val = (base_int * qden * G_den + dual_a * C_SCALE * G_den - box_pen * C_SCALE) * OPT_DEN
            mpz_mul(lhs_val.z, base_int.z, qden.z);
            mpz_mul(lhs_val.z, lhs_val.z, G_den.z);
            mpz_addmul(lhs_val.z, dual_a.z, C_SCALE_G_DEN.z);
            mpz_submul(lhs_val.z, box_pen.z, C_SCALE.z);
            mpz_mul(lhs_val.z, lhs_val.z, mpq_denref(global_lb.q));

            mpz_mul(rhs_val.z, OPT_RHS_BASE.z, qden.z);
            need(mpz_cmp(lhs_val.z, rhs_val.z) >= 0,
                 "E leaf " + std::to_string(visited_leaves) + " exact-Q bound below GLOBAL_LB");
        } else {
            fail("Unknown tree node kind: " + kind);
        }
    }

    need(visited_nodes == num_nodes && visited_leaves == num_leaves, "Tree node/leaf count mismatch");
    need(mpq_equal(weight_sum.q, one.q), "Box partition weight sum != 1");

    auto te = next_tokens();
    need(te.size() == 1 && te[0] == "END", "Missing END marker");
    while (li < clines.size()) {
        need(clines[li].empty(), "Trailing lines after END");
        ++li;
    }

    Rat gap_q;
    mpq_sub(gap_q.q, primal_ub.q, global_lb.q);
    bool exact_opt = (mpq_sgn(gap_q.q) == 0);

    std::cout << "{\"verifier\":\"A_cpp_gmp\""
              << ",\"cert_format\":\"v2_box\""
              << ",\"instance\":\"gsvm2rl" << cert_k << "\""
              << ",\"n\":" << m.n
              << ",\"mps_sha256\":\"" << mps_sha << "\""
              << ",\"cuts\":0"
              << ",\"splits\":" << (num_leaves - 1)
              << ",\"leaves\":" << num_leaves
              << ",\"leaf_counts\":{\"env\":" << n_env << ",\"inc\":" << n_inc << ",\"infeas\":" << n_inf << "}"
              << ",\"global_lb_num\":\"" << global_lb.num_str() << "\""
              << ",\"global_lb_den\":\"" << global_lb.den_str() << "\""
              << ",\"global_lb_float\":";
    std::printf("%.9f", global_lb.to_double());
    std::cout << ",\"primal_ub_num\":\"" << primal_ub.num_str() << "\""
              << ",\"primal_ub_den\":\"" << primal_ub.den_str() << "\""
              << ",\"primal_ub_float\":";
    std::printf("%.9f", primal_ub.to_double());
    std::cout << ",\"exact_optimal\":" << (exact_opt ? "true" : "false")
              << ",\"gap_num\":\"" << gap_q.num_str() << "\""
              << ",\"gap_den\":\"" << gap_q.den_str() << "\""
              << ",\"eps_num\":\"" << eps_q.num_str() << "\""
              << ",\"eps_den\":\"" << eps_q.den_str() << "\""
              << ",\"delta_num\":\"" << delta_q.num_str() << "\""
              << ",\"delta_den\":\"" << delta_q.den_str() << "\""
              << ",\"min_sol_lhs_num\":\"1\""
              << ",\"min_sol_lhs_den\":\"1\"";
    print_solutions_json(sols);
}

int main(int argc, char** argv) {
    need(argc >= 4, "Usage: verify_gmp <mps.gz> <cert.gz> (<pins.tsv> | --pins <pins.tsv> | --allow-unpinned) [sol.gz ...]");
    std::string mps_path = argv[1];
    std::string cert_path = argv[2];
    std::string pins_path;
    bool has_pins = false;
    bool allow_unpinned = false;
    std::vector<std::string> sol_paths;

    int argi = 3;
    while (argi < argc) {
        std::string a = argv[argi];
        if (a == "--pins") {
            need(!has_pins, "Duplicate --pins argument");
            need(argi + 1 < argc, "Missing value after --pins");
            pins_path = argv[argi + 1];
            has_pins = true;
            argi += 2;
        } else if (a == "--allow-unpinned") {
            need(!allow_unpinned, "Duplicate --allow-unpinned argument");
            allow_unpinned = true;
            ++argi;
        } else if (a.size() >= 2 && a[0] == '-' && a[1] == '-') {
            fail("Unknown CLI flag: " + a);
        } else {
            if (argi == 3 && !has_pins && !allow_unpinned) {
                pins_path = a;
                has_pins = true;
            } else {
                sol_paths.push_back(a);
            }
            ++argi;
        }
    }
    need(!(has_pins && allow_unpinned), "Cannot combine --pins with --allow-unpinned");
    need(has_pins || allow_unpinned, "Must supply pins file or --allow-unpinned");

    auto base_name = [](const std::string& p) {
        size_t pos = p.find_last_of('/');
        return (pos == std::string::npos) ? p : p.substr(pos + 1);
    };
    std::string mps_base = base_name(mps_path);
    std::string mps_sha = sha256_file(mps_path);
    std::set<std::string> seen_sols;

    if (!allow_unpinned) {
        std::map<std::string, std::string> pins;
        std::ifstream pfs(pins_path, std::ios::binary);
        need(bool(pfs), "Cannot open pins file: " + pins_path);
        std::string line;
        while (std::getline(pfs, line, '\n')) {
            if (!line.empty() && line.back() == '\r') line.pop_back();
            for (unsigned char b : line) {
                need(b == 0x09 || (b >= 0x20 && b <= 0x7e),
                     "Forbidden control or non-ASCII byte in pins file: " + pins_path);
            }
            auto t = split_ws(line);
            if (t.empty() || t[0][0] == '#') continue;
            need(t.size() == 2 || t.size() == 3, "Bad pin line");
            need(t[1].size() == 64, "Bad SHA-256 length in pin line");
            for (char ch : t[1]) {
                need((ch >= '0' && ch <= '9') || (ch >= 'a' && ch <= 'f'), "Bad SHA-256 hex in pin line");
            }
            need(pins.count(t[0]) == 0, "Duplicate pin entry: " + t[0]);
            pins[t[0]] = t[1];
        }
        need(pins.count(mps_base) == 1, "MPS filename not in pins: " + mps_base);
        need(pins[mps_base] == mps_sha, "MPS SHA-256 mismatch for " + mps_base);
        for (const auto& sp : sol_paths) {
            std::string sb = base_name(sp);
            need(seen_sols.insert(sb).second, "Duplicate solution argument: " + sb);
            need(pins.count(sb) == 1, "Solution filename not in pins: " + sb);
            need(pins[sb] == sha256_file(sp), "Solution SHA-256 mismatch for " + sb);
        }
    } else {
        for (const auto& sp : sol_paths) {
            std::string sb = base_name(sp);
            need(seen_sols.insert(sb).second, "Duplicate solution argument: " + sb);
        }
    }

    MpsModel m = load_raw_mps(mps_path);
    std::vector<SolAudit> sols;
    for (const auto& sp : sol_paths) {
        sols.push_back(load_and_audit_solution(sp, m));
    }

    auto clines = read_gz_lines(cert_path);
    need(!clines.empty(), "Empty certificate");
    if (clines[0] == "GSVM2RL_CERT_V1") {
        verify_v1_cert(clines, mps_base, mps_sha, m, sols);
    } else if (clines[0] == "GSVM2RL_BOX_CERT_V2") {
        verify_v2_box_cert(clines, mps_base, mps_sha, m, sols);
    } else {
        fail("Bad certificate header: " + fmt_str_bounded(clines[0], 64));
    }
    return 0;
}
