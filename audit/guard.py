"""Audit the immutable file set, Lean kernel exports, generic hygiene, and public numbers."""

import ast
import hashlib
import os
import json
import re
import shutil
import subprocess
import sys
import tomllib
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
from types import CodeType


EXPECTED_INSTANCES = ("gsvm2rl9", "gsvm2rl11", "gsvm2rl12")
EXPECTED_N = {"gsvm2rl9": 200, "gsvm2rl11": 500, "gsvm2rl12": 500}
EXPECTED_SOLS = {
    "gsvm2rl9": ["gsvm2rl9_sol1.sol.gz"],
    "gsvm2rl11": ["gsvm2rl11_sol1.sol.gz", "gsvm2rl11_sol2.sol.gz"],
    "gsvm2rl12": ["gsvm2rl12_sol1.sol.gz", "gsvm2rl12_sol2.sol.gz"],
}
EXPECTED_LEAN_TOOLS = ("lean", "lake", "leanchecker", "leanexport", "nanoda_bin", "con-ron")

# Canonical external literature references (Huang et al. 2026, arXiv:2611.38194 & llm4mip.github.io)
CANONICAL_COPT_10H = {"gsvm2rl9": "2,889.26", "gsvm2rl11": "3,169.44", "gsvm2rl12": "3.1119"}
CANONICAL_LLM4MIP_NUM = {"gsvm2rl9": "2,289.66", "gsvm2rl11": "2,096.76", "gsvm2rl12": "12.0993"}
CANONICAL_LLM4MIP_EXACT = {"gsvm2rl9": "---", "gsvm2rl11": "---", "gsvm2rl12": "8.3333"}
CANONICAL_PUBLIC_REF = {
    "gsvm2rl9": (Fraction(57785109, 20000), "2,889.26"),
    "gsvm2rl11": (Fraction(158471769, 50000), "3,169.44"),
    "gsvm2rl12": (Fraction(12099305681214467, 1000000000000000), "12.0993"),
}
CANONICAL_PUBLIC_EXACT_REF = {
    "gsvm2rl9": (None, "---"),
    "gsvm2rl11": (None, "---"),
    "gsvm2rl12": (Fraction(41666666665380001, 5000000000000000), "8.3333"),
}
SHA_HEX_RE = re.compile(r"^[0-9a-f]{64}$")
EXPECTED_TAMPER_DISTINCT = 305
EXPECTED_TAMPER_EXEC = 601
CANONICAL_V2_LEAF_COUNTS = {"gsvm2rl11": {"env": 114264, "inc": 14, "infeas": 706}}
CANONICAL_V2_RESIDUAL = {
    "gsvm2rl11": ("3158459156426389", "10000000000000000000000000000", "3", "500000000"),
}
CANONICAL_V2_RESIDUAL_PROD_DISP = "5.72365"
CANONICAL_ZG_CUTS = {"gsvm2rl9": 3325, "gsvm2rl11": 4968, "gsvm2rl12": 5357}
CANONICAL_REPLAY_TIMES = {
    "gsvm2rl9": ("32.9s", "34.9s", "23.1s"),
    "gsvm2rl11": ("7.1s", "35.1s", "23.3s"),
    "gsvm2rl12": ("27.3s", "29.8s", "12.2s"),
}


def need(test, reason):
    if not test:
        raise ValueError(reason)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def floor_dec_comma(q, digits):
    scale = 10 ** digits
    v = (q.numerator * scale) // q.denominator
    whole, frac = divmod(v, scale)
    return f"{whole:,}.{frac:0{digits}d}"


def ceil_dec_comma(q, digits):
    scale = 10 ** digits
    v = (q.numerator * scale + q.denominator - 1) // q.denominator
    whole, frac = divmod(v, scale)
    return f"{whole:,}.{frac:0{digits}d}"


def ceil_dec_plain(q, digits):
    scale = 10 ** digits
    v = (q.numerator * scale + q.denominator - 1) // q.denominator
    whole, frac = divmod(v, scale)
    return f"{whole}.{frac:0{digits}d}"


def fmt_baseline_val(val_str, inst):
    v = float(val_str)
    if inst == "gsvm2rl12":
        return f"{v:.4f}"
    return f"{v:,.2f}"


def fmt_raw_ub_4(val_str):
    v = float(val_str)
    return f"{v:,.4f}"


def load_type_pins(root=None):
    if root is None:
        root = Path(__file__).resolve().parent.parent
    p = Path(root) / "lean" / "type_pins.json"
    need(p.is_file(), f"missing Lean type_pins.json: {p}")
    data = json.loads(p.read_text(encoding="utf-8"))
    for k in ("theorems", "declarations", "type_pins", "axioms_text", "compiled_constant_count", "all_axioms_sha256"):
        need(k in data, f"type_pins.json missing key {k}")
    return data


def lean_tokens(text):
    # Reject strings, char literals, quotations, and escaped identifiers so no
    # comment delimiter can hide active Lean syntax.
    tokens = []
    i = depth = 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif text.startswith("-/", i):
            need(depth > 0, "unmatched comment")
            depth -= 1
            i += 2
        elif depth or text[i].isspace():
            i += 1
        elif text.startswith("--", i):
            i = text.find("\n", i)
            if i < 0:
                break
        else:
            need(text[i] not in '"`«»', "unsupported Lean quotation")
            m = re.compile(r"[\w']+|.").match(text, i)
            tokens.append(m[0])
            i = m.end()
    need(depth == 0, "unclosed comment")
    return tokens


def source(text, expected_theorems=None, expected_decls=None):
    if expected_theorems is None or expected_decls is None:
        tp = load_type_pins()
        if expected_theorems is None:
            expected_theorems = tp["theorems"]
        if expected_decls is None:
            expected_decls = tp["declarations"]
    ts = lean_tokens(text)
    need(
        ts[:4] == ["import", "Init", "namespace", "Gsvm2rl"] and ts.count("import") == 1,
        "Lean import header",
    )
    banned = set(
        """prelude module elab command_elab term_elab elab_rules run_elab
        run_meta run_tac run_cmd initialize builtin_initialize simproc declare_syntax_cat
        default_instance implemented_by export axiom sorry admit unsafe partial syntax
        macro macro_rules notation infix infixl infixr set_option attribute native_decide
        extern opaque example postulate meta local scoped deriving mutual
        Classical noncomputable abbrev instance private protected class""".split()
    )
    need(not banned.intersection(ts), f"forbidden Lean token: {sorted(banned.intersection(ts))}")
    need("#" not in ts and "Lean" not in ts, "Lean metaprogram or #command (#eval/#reduce/#check)")
    for i, t in enumerate(ts):
        if t == "#" and i + 1 < len(ts) and ts[i + 1] in ("eval", "reduce", "check", "print"):
            raise ValueError(f"forbidden Lean #{ts[i + 1]}")
    found_thms = [ts[i + 1] for i, t in enumerate(ts) if t == "theorem"]
    need(found_thms == expected_theorems, "theorem list mismatch")
    top_decls = []
    for ln in text.splitlines():
        m = re.match(r"^(theorem|def|structure|inductive)\s+([^\s:(]+)", ln)
        if m:
            top_decls.append(m.group(2))
    need(top_decls == expected_decls, "top-level declaration list mismatch")


def check_lakefile(text):
    try:
        data = tomllib.loads(text)
    except Exception as exc:
        raise ValueError(f"invalid TOML in lakefile.toml: {exc}") from exc
    need(isinstance(data, dict), "lakefile.toml root must be a table")
    top_opts = data.get("leanOptions")
    need(
        isinstance(top_opts, dict) and top_opts.get("autoImplicit") is False,
        "lakefile.toml missing top-level [leanOptions] autoImplicit = false",
    )

    def walk(obj, path=""):
        if isinstance(obj, dict):
            if "name" in obj and isinstance(obj["name"], str) and "autoImplicit" in obj["name"]:
                need(
                    obj.get("value") is False and set(obj.keys()) == {"name", "value"},
                    f"lakefile.toml forbids non-false autoImplicit option entry at {path}: {obj!r}",
                )
            for k, v in obj.items():
                kp = f"{path}.{k}" if path else k
                if "autoImplicit" in k:
                    need(v is False, f"lakefile.toml forbids non-false autoImplicit at {kp}: {v!r}")
                if k in ("moreLeanArgs", "weakLeanArgs", "moreServerArgs", "moreLeanOptions"):
                    flat = json.dumps(v)
                    need("autoImplicit" not in flat, f"lakefile.toml forbids autoImplicit override in {kp}")
                if k == "leanOptions" and isinstance(v, list):
                    for idx, item in enumerate(v):
                        need(isinstance(item, dict), f"lakefile.toml forbids non-table leanOptions entry at {kp}[{idx}]: {item!r}")
                walk(v, kp)
        elif isinstance(obj, list):
            for idx, item in enumerate(obj):
                if isinstance(item, str):
                    need("autoImplicit" not in item, f"lakefile.toml forbids autoImplicit string entry at {path}[{idx}]: {item!r}")
                walk(item, f"{path}[{idx}]")

    walk(data)
    libs = data.get("lean_lib")
    if isinstance(libs, dict):
        libs = [libs]
    need(
        isinstance(libs, list) and any(isinstance(x, dict) and x.get("name") == "Gsvm2rl" for x in libs),
        "lakefile.toml missing lean_lib Gsvm2rl",
    )


def unique_pairs(items):
    obj = dict(items)
    need(len(items) == len(obj), "duplicate JSON field")
    return obj


def single(block):
    need(len(block) == 1, "ambiguous export record")
    return next(iter(block.items()))


def name_expr(parts):
    return "(" + " ".join(map(json.dumps, parts)) + ")"


def kernel_types(path, expected_theorems=None):
    if expected_theorems is None:
        expected_theorems = load_type_pins()["theorems"]
    names = {0: ()}
    levels = {0: "zero"}
    expr = {}
    axioms = set()
    targets = {("Gsvm2rl", n) for n in expected_theorems}
    declarations = {}
    bodies = []
    exports = set()

    def insert(table, i, value):
        need(type(i) is int and i >= 0 and i not in table, "duplicate or invalid export ID")
        table[i] = value

    with path.open() as stream:
        for line in stream:
            block = json.loads(line, object_pairs_hook=unique_pairs)
            if "in" in block:
                i = block.pop("in")
                kind, data = single(block)
                need(kind in ("str", "num"), "name kind")
                x = data["str" if kind == "str" else "i"]
                need(type(x) is (str if kind == "str" else int), "name component")
                insert(names, i, names[data["pre"]] + (x,))
            elif "il" in block:
                i = block.pop("il")
                kind, d = single(block)
                if kind == "succ":
                    value = "(succ " + levels[d] + ")"
                elif kind == "param":
                    value = "(param " + name_expr(names[d]) + ")"
                else:
                    need(kind in ("max", "imax") and len(d) == 2, "universe")
                    value = f"({kind} {levels[d[0]]} {levels[d[1]]})"
                insert(levels, i, value)
            elif "ie" in block:
                i = block.pop("ie")
                insert(expr, i, single(block))
            else:
                kind, d = single(block)
                if kind in ("def", "inductive", "opaque", "quot", "axiom"):
                    bodies.append((kind, d))
                else:
                    need(kind in ("meta", "thm"), "unknown declaration")
                if kind == "axiom":
                    name = names[d["name"]]
                    need(name not in axioms, "duplicate axiom")
                    axioms.add(name)
                elif kind == "thm":
                    name = names[d["name"]]
                    if name in targets:
                        need(name not in declarations, "duplicate target")
                        need(d["levelParams"] == [], "target level parameters")
                        declarations[name] = d["type"]
    need(axioms.issubset({("propext",), ("Quot", "sound")}), "export axioms")
    need(declarations.keys() == targets, "missing declarations")

    @lru_cache(None)
    def term(i):
        k, d = expr[i]
        if k == "const":
            name = names[d["name"]]
            args = [name_expr(name), "(" + " ".join(levels[u] for u in d["us"]) + ")"]
        elif k in ("forallE", "lam"):
            args = [d["binderInfo"], term(d["type"]), term(d["body"])]
        elif k == "app":
            args = [term(d["fn"]), term(d["arg"])]
        elif k == "proj":
            args = [name_expr(names[d["typeName"]]), str(d["idx"]), term(d["struct"])]
        elif k == "letE":
            args = [json.dumps(d["nondep"]), term(d["type"]), term(d["value"]), term(d["body"])]
        elif k == "sort":
            args = [levels[d]]
        elif k in ("bvar", "natVal", "strVal"):
            args = [json.dumps(d)]
        else:
            raise ValueError("unsupported kernel expression")
        return sha(json.dumps([k, args], ensure_ascii=True, separators=(",", ":")).encode())

    def canonical(decl):
        out = {}
        for key, value in decl.items():
            if key in ("name", "induct", "ctor"):
                out[key] = names[value]
            elif key in ("type", "value", "rhs"):
                out[key] = term(value)
            elif key in ("all", "levelParams", "ctors"):
                out[key] = [names[v] for v in value]
            elif key == "rules":
                out[key] = [canonical(rule) for rule in value]
            else:
                out[key] = value
        return out

    records = []
    for kind, d in bodies:
        if kind == "inductive":
            need(set(d) == {"types", "ctors", "recs"}, "inductive schema")
            obj = {k: [canonical(v) for v in group] for k, group in d.items()}
            key = obj["types"][0]["name"]
        else:
            obj = canonical(d)
            key = obj["name"]
        need(key not in exports, "duplicate declaration")
        exports.add(key)
        records.append(json.dumps([kind, obj], sort_keys=True, separators=(",", ":")))
    need(
        all(
            ("Gsvm2rl", name) in exports
            for name in (
                "Q", "SVMInstance", "SVMSolution", "Feasible", "OneFoldCut",
                "Disj", "BranchRow", "LeafCert", "ProofTree", "TreeValid",
                "CertTree", "CertTreeValid",
                "margin", "rowCost", "rampPsi", "projW", "projMargin", "incDualRowVal", "InBox", "BoxTree", "BoxTreeValid",
                "V2Factor", "V2FactorValid", "V2RootBoxCert", "V2RootBoxValid",
                "V2EnvKind", "V2EnvLeafCert", "V2EnvRowValid", "V2EnvLeafValid",
                "V2IncLeafCert", "V2IncLeafValid", "V2InfeasLeafCert", "V2InfeasLeafValid",
                "V2LeafCert", "V2LeafCertValid", "V2BoxCertTree", "V2BoxCertTreeValid",
            )
        ),
        "definition coverage",
    )
    pins = {".".join(name): term(declarations[name]) for name in sorted(targets)}
    pins["definitions"] = sha(("\n".join(sorted(records)) + "\n").encode())
    return pins


def code_constants(obj):
    if isinstance(obj, CodeType):
        yield from code_constants(obj.co_consts)
    elif isinstance(obj, (tuple, frozenset)):
        for value in obj:
            yield from code_constants(value)
    elif isinstance(obj, str):
        yield obj
    elif isinstance(obj, bytes):
        yield obj.decode("latin1")


def check_generic_hygiene(root):
    # Generic structural hygiene ONLY: reject absolute workstation home paths
    # inside distributed text, source, or compiled Python bytecode constants.
    path_pat = re.compile(r"(/Users/[A-Za-z0-9._-]+/|/home/[A-Za-z0-9._-]+/|C:\\Users\\[A-Za-z0-9._-]+\\)")
    text_exts = {".py", ".sh", ".cpp", ".h", ".lean", ".toml", ".json", ".tsv", ".md", ".tex", ".cff", ".txt"}
    for p in sorted(root.rglob("*")):
        rel_parts = p.relative_to(root).parts
        if rel_parts and rel_parts[0] == ".git":
            continue
        if not p.is_file():
            continue
        rel = p.relative_to(root).as_posix()
        if rel in ("audit/guard.py", "audit/tamper.py"):
            if p.suffix == ".py":
                tree = ast.parse(p.read_text(encoding="utf-8"), filename=rel)
                code = compile(tree, rel, "exec")
                for c in code_constants(code):
                    if "(/Users/" in c or "synthetic_home_fixture" in c:
                        continue
                    need(not path_pat.search(c), f"home path leak in bytecode constant of {rel}")
            continue
        if p.suffix in text_exts or p.name in ("LICENSE", "lean-toolchain"):
            txt = p.read_text(encoding="utf-8", errors="strict")
            need(not path_pat.search(txt), f"home path leak in {rel}")
            if p.suffix == ".py":
                code = compile(txt, rel, "exec")
                for c in code_constants(code):
                    need(not path_pat.search(c), f"home path leak in co_consts of {rel}")


def check_inventory(root):
    found = {}
    for p in sorted(root.rglob("*")):
        rel_parts = p.relative_to(root).parts
        if rel_parts and rel_parts[0] == ".git":
            if len(rel_parts) == 1:
                need(not p.is_symlink() and p.is_dir(), f"symlink/non-dir .git forbidden: {p}")
            continue
        need(not p.is_symlink(), f"symlink forbidden: {p}")
        if p.is_dir():
            need(p.name not in ("__pycache__", ".lake", ".git"), f"build artifact dir forbidden: {p}")
            continue
        rel = p.relative_to(root).as_posix()
        need(not rel.endswith(".pyc"), f"bytecode file forbidden: {rel}")
        found[rel] = sha(p.read_bytes())
    need("MANIFEST.sha256" in found, "missing MANIFEST.sha256")
    manifest_map = {}
    for line in (root / "MANIFEST.sha256").read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        parts = line.split("  ", 1)
        need(len(parts) == 2, f"malformed MANIFEST line: {line}")
        h, rel = parts
        need(rel not in manifest_map and rel != "MANIFEST.sha256", f"duplicate/self manifest entry: {rel}")
        manifest_map[rel] = h
    disk_no_manifest = {k: v for k, v in found.items() if k != "MANIFEST.sha256"}
    need(set(disk_no_manifest.keys()) == set(manifest_map.keys()), "MANIFEST file set mismatch")
    for rel, expected in manifest_map.items():
        need(disk_no_manifest[rel] == expected, f"SHA-256 mismatch for {rel}")
    if EXPECTED_FILES:
        need(set(manifest_map.keys()) == set(EXPECTED_FILES), "unexpected release file inventory")
    check_generic_hygiene(root)


def check_kernels(root):
    tp = load_type_pins(root)
    source(
        (root / "lean" / "Gsvm2rl.lean").read_text(encoding="utf-8"),
        expected_theorems=tp["theorems"],
        expected_decls=tp["declarations"],
    )
    check_lakefile((root / "lean" / "lakefile.toml").read_text(encoding="utf-8"))
    tsv = root / "lean" / "tools.tsv"
    need(tsv.is_file(), f"missing Lean tools.tsv: {tsv}")
    seen_tools = {}
    for line in tsv.read_text(encoding="utf-8").splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        parts = line.split("\t")
        need(len(parts) == 3, f"malformed tools.tsv line: {line}")
        tool, ver, expected_sha = parts
        need(tool not in seen_tools, f"duplicate tool in tools.tsv: {tool}")
        need(bool(SHA_HEX_RE.match(expected_sha)), f"bad SHA-256 in tools.tsv for {tool}")
        seen_tools[tool] = (ver, expected_sha)
    need(
        set(seen_tools.keys()) == set(EXPECTED_LEAN_TOOLS),
        f"tools.tsv tool set mismatch: got {sorted(seen_tools.keys())}, expected {sorted(EXPECTED_LEAN_TOOLS)}",
    )
    for tool in EXPECTED_LEAN_TOOLS:
        ver, expected_sha = seen_tools[tool]
        exe = shutil.which(tool)
        need(exe is not None, f"missing Lean tool on PATH: {tool}")
        actual_sha = sha(Path(exe).read_bytes())
        need(actual_sha == expected_sha, f"tool SHA-256 mismatch for {tool}: {actual_sha} != {expected_sha}")
        if tool in ("lean", "lake"):
            vout = subprocess.check_output([exe, "--version"], timeout=30, encoding="utf-8")
            need(ver in vout, f"{tool} --version '{vout.strip()}' does not contain pinned version '{ver}'")


def check_axioms_text(ax_text, expected_decls):
    allowed = {"propext", "Quot.sound"}
    lines = [ln.strip() for ln in ax_text.splitlines() if ln.strip()]
    need(len(lines) == len(expected_decls), f"axioms line count {len(lines)} != {len(expected_decls)}")
    for decl, ln in zip(expected_decls, lines):
        prefix = f"'Gsvm2rl.{decl}' "
        need(ln.startswith(prefix), f"unexpected axioms line for {decl}: {ln}")
        rest = ln[len(prefix):]
        if rest == "does not depend on any axioms":
            continue
        m = re.match(r"^depends on axioms: \[([^\]]*)\]$", rest)
        need(m is not None, f"unrecognized axioms line: {ln}")
        used = {x.strip() for x in m.group(1).split(",") if x.strip()}
        need(used.issubset(allowed), f"unpermitted axioms on {decl}: {used}")


def check_all_compiled_axioms(all_ax_path, tp):
    need(all_ax_path.is_file(), f"missing compiled-environment axiom table: {all_ax_path}")
    raw = all_ax_path.read_bytes()
    allowed = {"propext", "Quot.sound"}
    compiled = {}
    for ln in raw.decode("utf-8").splitlines():
        if not ln.strip():
            continue
        parts = ln.split("\t")
        need(len(parts) == 2, f"malformed all_axioms.tsv line: {ln}")
        cname, ax_csv = parts
        need(cname not in compiled, f"duplicate compiled constant: {cname}")
        used = {x.strip() for x in ax_csv.split(",") if x.strip()}
        need(used.issubset(allowed), f"unpermitted axioms on compiled constant {cname}: {used}")
        compiled[cname] = used
    for thm in tp["theorems"]:
        need(f"Gsvm2rl.{thm}" in compiled, f"compiled environment missing theorem Gsvm2rl.{thm}")
    for decl in tp["declarations"]:
        need(f"Gsvm2rl.{decl}" in compiled, f"compiled environment missing declaration Gsvm2rl.{decl}")
    need(
        len(compiled) == int(tp["compiled_constant_count"]),
        f"compiled constant count {len(compiled)} != pinned {tp['compiled_constant_count']}",
    )
    actual_sha = sha(raw)
    need(
        actual_sha == tp["all_axioms_sha256"],
        f"compiled all_axioms.tsv SHA-256 mismatch: {actual_sha} != {tp['all_axioms_sha256']}",
    )


def check_build_options(lean_dir):
    setup_p = lean_dir / ".lake" / "build" / "ir" / "Gsvm2rl.setup.json"
    need(setup_p.is_file(), f"missing Lake setup file: {setup_p}")
    setup = json.loads(setup_p.read_text(encoding="utf-8"))
    opts = setup.get("options", {})
    need(isinstance(opts, dict) and opts.get("autoImplicit") is False, f"effective setup autoImplicit != false: {opts}")
    trace_p = lean_dir / ".lake" / "build" / "lib" / "lean" / "Gsvm2rl.trace"
    need(trace_p.is_file(), f"missing Lake build trace: {trace_p}")
    trace_txt = trace_p.read_text(encoding="utf-8")
    need("-DautoImplicit=false" in trace_txt and "-DautoImplicit=true" not in trace_txt, "Lake trace autoImplicit mismatch")


def check_export(lean_dir, root=None):
    tp = load_type_pins(root)
    pins = kernel_types(lean_dir / "core.ndjson", expected_theorems=tp["theorems"])
    need(pins == tp["type_pins"], "Lean Merkle-AST pin mismatch")
    check_all_compiled_axioms(lean_dir / "all_axioms.tsv", tp)
    ax_text = (lean_dir / "axioms").read_text(encoding="utf-8")
    check_axioms_text(ax_text, tp["declarations"])
    need(ax_text == tp["axioms_text"], "Lean axioms output mismatch")
    check_build_options(lean_dir)


def pdf_text(file):
    tool_pref = os.environ.get("GSVM2RL_PDF_TOOL", "").strip().lower()
    use_pdfkit = (sys.platform == "darwin" and tool_pref != "poppler") or tool_pref == "pdfkit"
    if use_pdfkit:
        return subprocess.check_output(
            ["swift", str(Path(__file__).with_name("pdf.swift")), str(file.resolve())],
            timeout=60,
            encoding="utf-8",
        )
    return "\n".join(
        subprocess.check_output([tool, *args], timeout=60, encoding="utf-8")
        for tool, args in (
            ("pdftotext", ["-layout", "-enc", "UTF-8", str(file), "-"]),
            ("pdfinfo", [str(file)]),
            ("pdfinfo", ["-meta", str(file)]),
        )
    )


def load_tsv(path, key_col):
    rows = {}
    lines = path.read_text(encoding="utf-8").splitlines()
    need(len(lines) >= 2, f"empty TSV: {path.name}")
    hdr = lines[0].split("\t")
    for line in lines[1:]:
        if not line.strip():
            continue
        vals = line.split("\t")
        need(len(vals) == len(hdr), f"bad TSV row in {path.name}")
        d = dict(zip(hdr, vals))
        k = d[key_col]
        need(k not in rows, f"duplicate key {k} in {path.name}")
        rows[k] = d
    return rows


def strip_md_cell(s):
    s = s.strip()
    while (s.startswith("**") and s.endswith("**")) or (s.startswith("`") and s.endswith("`")):
        if s.startswith("**") and s.endswith("**"):
            s = s[2:-2].strip()
        elif s.startswith("`") and s.endswith("`"):
            s = s[1:-1].strip()
    return s


def strip_tex_cell(s):
    s = s.strip()
    for cmd in ("\\textbf", "\\texttt", "\\emph"):
        while s.startswith(cmd + "{") and s.endswith("}"):
            s = s[len(cmd) + 1 : -1].strip()
    s = s.replace("\\%", "%").replace("\\_", "_").replace("\\,", " ")
    return " ".join(s.split())


def parse_latex_table_rows(tex, label):
    idx = tex.find(f"\\label{{{label}}}")
    need(idx >= 0, f"missing LaTeX table label {label}")
    beg = tex.find("\\begin{tabular}", idx)
    end = tex.find("\\end{tabular}", beg)
    need(beg >= 0 and end > beg, f"malformed tabular for {label}")
    body = tex[beg:end]
    rows = []
    for raw in body.splitlines():
        ln = raw.strip()
        if "&" not in ln or ln.startswith("%"):
            continue
        ln = re.sub(r"\\\\.*$", "", ln).strip()
        cells = [c.strip() for c in ln.split("&")]
        rows.append(cells)
    return rows


def has_exact_num_token(text, token):
    pat = r"(?<![0-9.,])" + re.escape(token) + r"(?![0-9.])"
    return bool(re.search(pat, text))


def has_exact_bounded_phrase(text, phrase):
    pre = r"(?<![0-9.,])" if phrase and phrase[0].isdigit() else ""
    post = r"(?![0-9.])" if phrase and phrase[-1].isdigit() else ""
    return bool(re.search(pre + re.escape(phrase) + post, text))


def check_parity(root, out_dir, mode):
    summary = load_tsv(root / "data" / "summary.tsv", "instance")
    solutions_tsv = load_tsv(root / "data" / "solutions.tsv", "file")
    baselines = load_tsv(root / "data" / "baselines.tsv", "instance")
    tp = load_type_pins(root)
    n_theorems = len(tp["theorems"])
    n_decls = len(tp["declarations"])
    n_compiled = int(tp["compiled_constant_count"])

    need(set(summary.keys()) == set(EXPECTED_INSTANCES), f"summary.tsv instance set mismatch: {sorted(summary.keys())}")
    need(set(baselines.keys()) == set(EXPECTED_INSTANCES), f"baselines.tsv instance set mismatch: {sorted(baselines.keys())}")
    expected_all_sols = [sf for inst in EXPECTED_INSTANCES for sf in EXPECTED_SOLS[inst]]
    need(set(solutions_tsv.keys()) == set(expected_all_sols), f"solutions.tsv key set mismatch: {sorted(solutions_tsv.keys())}")

    # 0. CITATION.cff v2.0.0 metadata check
    cff_txt = (root / "CITATION.cff").read_text(encoding="utf-8")
    for req_line in (
        "cff-version: 1.2.0",
        'version: "2.0.0"',
        'date-released: "2026-12-31"',
        'license: "MIT"',
        "authors:",
        'family-names: "Houlberg"',
        'given-names: "Anders"',
        'orcid: "https://orcid.org/0009-0001-5943-3957"',
        "repository-code:",
        "url:",
    ):
        need(req_line in cff_txt, f"CITATION.cff missing required field: {req_line}")

    targets = ["gsvm2rl9"] if mode == "quick" else list(EXPECTED_INSTANCES)
    verifiers = ["A", "B"] if mode == "quick" else ["A", "SA", "B"]

    # 1. Exact agreement across verifiers + summary.tsv + complete solution inventory
    for inst in targets:
        srow = summary[inst]
        ref = None
        for v in verifiers:
            p = out_dir / f"replay_{v}_{inst}.json"
            need(p.is_file(), f"missing replay output {p.name}")
            data = json.loads(p.read_text(encoding="utf-8"))
            if ref is None:
                ref = data
            else:
                d_cmp = {k: val for k, val in data.items() if k != "verifier"}
                r_cmp = {k: val for k, val in ref.items() if k != "verifier"}
                need(d_cmp == r_cmp, f"verifier mismatch {v} vs A on {inst}")
        need(ref["instance"] == inst, f"verifier instance mismatch on {inst}")
        need(ref["n"] == EXPECTED_N[inst] == int(srow["n"]), f"n mismatch on {inst}")
        need(ref["mps_sha256"] == srow["mps_sha256"], f"mps_sha256 mismatch on {inst}")
        need(ref["leaves"] == int(srow["leaves"]), f"leaves mismatch on {inst}")
        need(ref["cuts"] == int(srow["cuts"]), f"cuts mismatch on {inst}")
        need(ref["global_lb_num"] == srow["exact_lb_num"], f"exact_lb_num mismatch on {inst}")
        need(ref["global_lb_den"] == srow["exact_lb_den"], f"exact_lb_den mismatch on {inst}")
        need(Fraction(int(ref["min_sol_lhs_num"]), int(ref["min_sol_lhs_den"])) >= 1, f"cut violated on {inst}")
        if ref.get("cert_format") == "v2_box":
            need(ref.get("exact_optimal") is True, f"v2_box not exact_optimal on {inst}")
            need(ref.get("gap_num") == "0" and ref.get("gap_den") == "1", f"v2_box gap != 0/1 on {inst}")
            need(ref.get("primal_ub_num") == srow["exact_primal_ub_num"], f"v2_box primal_ub_num mismatch on {inst}")
            need(ref.get("primal_ub_den") == srow["exact_primal_ub_den"], f"v2_box primal_ub_den mismatch on {inst}")
            need(sum(ref["leaf_counts"].values()) == ref["leaves"], f"v2_box leaf_counts sum mismatch on {inst}")
            need(ref["leaf_counts"] == CANONICAL_V2_LEAF_COUNTS[inst], f"v2_box leaf_counts mismatch on {inst}: {ref['leaf_counts']}")
            exp_eps_n, exp_eps_d, exp_del_n, exp_del_d = CANONICAL_V2_RESIDUAL[inst]
            need(
                (ref.get("eps_num"), ref.get("eps_den"), ref.get("delta_num"), ref.get("delta_den"))
                == (exp_eps_n, exp_eps_d, exp_del_n, exp_del_d),
                f"v2_box residual/delta mismatch on {inst}",
            )
            eps_q = Fraction(int(ref["eps_num"]), int(ref["eps_den"]))
            del_q = Fraction(int(ref["delta_num"]), int(ref["delta_den"]))
            lb_q_ref = Fraction(int(ref["global_lb_num"]), int(ref["global_lb_den"]))
            need(eps_q * lb_q_ref <= del_q, f"v2_box eps*OPT > delta on {inst}")

        # Enforce complete, exact ordered solution inventory (forbids dropping any solution!)
        got_files = [s["file"] for s in ref["solutions"]]
        need(got_files == EXPECTED_SOLS[inst], f"solution inventory mismatch on {inst}: got {got_files}, expected {EXPECTED_SOLS[inst]}")
        for sol in ref["solutions"]:
            sf = sol["file"]
            trow = solutions_tsv[sf]
            need(trow["instance"] == inst, f"solutions.tsv instance mismatch on {sf}")
            need(f"{sol['raw_obj']:.9f}" == trow["raw_obj"], f"raw_obj mismatch on {sf}: {sol['raw_obj']:.9f} vs {trow['raw_obj']}")
            need(f"{sol['max_row_viol']:.3e}" == trow["max_row_viol"], f"max_row_viol mismatch on {sf}")
            need(f"{sol['max_bnd_viol']:.3e}" == trow["max_bnd_viol"], f"max_bnd_viol mismatch on {sf}")
            need(f"{sol['max_int_viol']:.3e}" == trow["max_int_viol"], f"max_int_viol mismatch on {sf}")
            need(str(sol["exact_repaired_feas"]).lower() == trow["exact_repaired_feas"], f"feas mismatch on {sf}")
            need(sol["exact_repaired_obj_num"] == trow["exact_repaired_obj_num"], f"repaired_num mismatch on {sf}")
            need(sol["exact_repaired_obj_den"] == trow["exact_repaired_obj_den"], f"repaired_den mismatch on {sf}")

    # 2. Independently recompute ALL displayed summary, solution, and baseline values
    for sf in expected_all_sols:
        trow = solutions_tsv[sf]
        sq = Fraction(int(trow["exact_repaired_obj_num"]), int(trow["exact_repaired_obj_den"]))
        need(ceil_dec_plain(sq, 6) == trow["exact_repaired_obj_ceil6"], f"solutions.tsv ceil6 mismatch on {sf}")

    recomputed = {}
    for inst in EXPECTED_INSTANCES:
        srow = summary[inst]
        brow = baselines[inst]
        need(int(srow["n"]) == EXPECTED_N[inst], f"summary.tsv n mismatch on {inst}: {srow['n']}")
        lb_q = Fraction(int(srow["exact_lb_num"]), int(srow["exact_lb_den"]))
        ub_q = Fraction(int(srow["exact_primal_ub_num"]), int(srow["exact_primal_ub_den"]))
        feas_qs = []
        raw_objs = []
        for sf in EXPECTED_SOLS[inst]:
            trow = solutions_tsv[sf]
            if trow["exact_repaired_feas"] == "true":
                feas_qs.append(Fraction(int(trow["exact_repaired_obj_num"]), int(trow["exact_repaired_obj_den"])))
                raw_objs.append(float(trow["raw_obj"]))
        need(bool(feas_qs), f"no feasible solution recorded for {inst}")
        if inst == "gsvm2rl11":
            need(lb_q == ub_q, f"gsvm2rl11 LB != UB in v2 exact closure")
            need(ub_q <= min(feas_qs), f"gsvm2rl11 primal witness UB > MIPLIB feasible solution")
        else:
            need(lb_q < ub_q, f"LB >= UB on {inst}")
            need(ub_q == min(feas_qs), f"summary.tsv primal UB != best feasible solution on {inst}")
        raw_ub_disp = fmt_raw_ub_4(min(raw_objs))

        lb_disp = floor_dec_comma(lb_q, 4)
        ub_disp = ceil_dec_comma(ub_q, 4)
        ub_ceil6 = ceil_dec_plain(ub_q, 6)
        leaves_disp = f"{int(srow['leaves']):,}"
        cuts_disp = f"{int(srow['cuts']):,}"

        need(srow["exact_lb_display"] == lb_disp, f"summary.tsv exact_lb_display mismatch on {inst}")
        need(srow["exact_primal_ub_display"] == ub_disp, f"summary.tsv exact_primal_ub_display mismatch on {inst}")
        need(srow["exact_primal_ub_ceil6"] == ub_ceil6, f"summary.tsv exact_primal_ub_ceil6 mismatch on {inst}")
        need(srow["leaves_display"] == leaves_disp, f"summary.tsv leaves_display mismatch on {inst}")
        need(srow["cuts_display"] == cuts_disp, f"summary.tsv cuts_display mismatch on {inst}")

        exp_pub_q, exp_pub_disp = CANONICAL_PUBLIC_REF[inst]
        need(Fraction(srow["public_dual_ref"]) == exp_pub_q, f"summary.tsv public_dual_ref tampered on {inst}")
        need(srow["public_dual_display"] == exp_pub_disp, f"summary.tsv public_dual_display tampered on {inst}")
        exp_pub_ex_q, exp_pub_ex_disp = CANONICAL_PUBLIC_EXACT_REF[inst]
        if exp_pub_ex_q is None:
            need(srow["public_exact_ref"] == "---" and srow["public_exact_display"] == "---", f"summary.tsv public_exact mismatch on {inst}")
            gap_red_ex = "---"
        else:
            need(Fraction(srow["public_exact_ref"]) == exp_pub_ex_q, f"summary.tsv public_exact_ref tampered on {inst}")
            need(srow["public_exact_display"] == exp_pub_ex_disp, f"summary.tsv public_exact_display tampered on {inst}")
            gap_red_ex = f"{float((lb_q - exp_pub_ex_q) / (ub_q - exp_pub_ex_q) * 100):.2f}"

        gap_red = f"{float((lb_q - exp_pub_q) / (ub_q - exp_pub_q) * 100):.2f}"
        rem_gap = f"{float((ub_q - lb_q) / ub_q * 100):.2f}"
        need(srow["gap_red_pct"] == gap_red, f"summary.tsv gap_red_pct mismatch on {inst}: {srow['gap_red_pct']} vs {gap_red}")
        need(srow["gap_red_exact_pct"] == gap_red_ex, f"summary.tsv gap_red_exact_pct mismatch on {inst}")
        need(srow["rem_gap_pct"] == rem_gap, f"summary.tsv rem_gap_pct mismatch on {inst}")

        need(int(brow["zg_cuts"]) == CANONICAL_ZG_CUTS[inst], f"baselines.tsv zg_cuts mismatch on {inst}")
        need(int(brow["zg_mip_rows"]) == int(brow["zg_cuts"]), f"baselines.tsv zg_mip_rows != zg_cuts on {inst}")
        need(int(brow["zg_full_pool_viol"]) == 0, f"baselines.tsv zg_full_pool_viol != 0 on {inst}")
        raw_lp_disp = f"{float(brow['raw_lp']):.2f}"
        need(srow["raw_lp_display"] == raw_lp_disp, f"summary.tsv raw_lp_display != baselines.tsv on {inst}")
        zg_ceil_disp = fmt_baseline_val(brow["zg_mip_primal_ceiling"], inst)
        lb_floor6 = floor_dec_comma(lb_q, 6)

        recomputed[inst] = {
            "raw_ub_disp": raw_ub_disp,
            "lb_disp": lb_disp,
            "lb_floor6": lb_floor6,
            "ub_disp": ub_disp,
            "ub_ceil6": ub_ceil6,
            "leaves_disp": leaves_disp,
            "cuts_disp": cuts_disp,
            "gap_red": gap_red,
            "gap_red_ex": gap_red_ex,
            "rem_gap": rem_gap,
            "raw_lp_disp": raw_lp_disp,
            "raw_mip_disp": fmt_baseline_val(brow["raw_mip_dual"], inst),
            "zg_lp_disp": fmt_baseline_val(brow["zg_root_lp"], inst),
            "zg_mip_disp": fmt_baseline_val(brow["zg_mip_dual"], inst),
            "zg_ceil_disp": zg_ceil_disp,
            "copt_disp": CANONICAL_COPT_10H[inst],
            "llm_num_disp": CANONICAL_LLM4MIP_NUM[inst],
            "llm_ex_disp": CANONICAL_LLM4MIP_EXACT[inst],
            "mps_prefix": srow["mps_sha256"][:16],
        }

    # 3. Exact cell-by-cell structured parity on README.md
    readme = (root / "README.md").read_text(encoding="utf-8")
    need(f"**{n_theorems} theorems**" in readme, "README Lean theorem count mismatch")
    need(f"**{n_decls} top-level declarations**" in readme, "README Lean top-level declaration count mismatch")
    need(f"**{n_compiled} compiled constants**" in readme, "README Lean compiled constant count mismatch")
    need("AI-Assistance Disclosure" in readme, "README missing AI-Assistance Disclosure")

    expected_readme_pub = {
        "gsvm2rl9": f"{CANONICAL_COPT_10H['gsvm2rl9']} (COPT 10h, Huang et al. 2026)",
        "gsvm2rl11": f"{CANONICAL_COPT_10H['gsvm2rl11']} (COPT 10h, Huang et al. 2026)",
        "gsvm2rl12": f"{CANONICAL_LLM4MIP_NUM['gsvm2rl12']} (LLM4MIP num)<br>{CANONICAL_LLM4MIP_EXACT['gsvm2rl12']} (LLM4MIP exact replay)",
    }
    for inst in EXPECTED_INSTANCES:
        rc = recomputed[inst]
        row_matches = [ln for ln in readme.splitlines() if ln.strip().startswith(f"| `{inst}` |")]
        need(len(row_matches) == 1, f"README results table must contain exactly one row for {inst}")
        cells = [c.strip() for c in row_matches[0].strip().strip("|").split("|")]
        need(len(cells) == 8, f"README results row column count mismatch for {inst}")
        need(strip_md_cell(cells[0]) == inst, f"README cell 0 mismatch on {inst}")
        need(strip_md_cell(cells[1]) == rc["raw_ub_disp"], f"README {inst} raw UB mismatch: {cells[1]} != {rc['raw_ub_disp']}")
        need(strip_md_cell(cells[2]) == rc["ub_disp"], f"README {inst} primal UB mismatch: {cells[2]} != {rc['ub_disp']}")
        clean_pub = cells[3].replace("`", "")
        need(clean_pub == expected_readme_pub[inst], f"README {inst} public dual mismatch: {clean_pub} != {expected_readme_pub[inst]}")
        need(strip_md_cell(cells[4]) == rc["lb_disp"], f"README {inst} LB mismatch: {cells[4]} != {rc['lb_disp']}")
        clean_lc = cells[5].replace("`", "")
        need(clean_lc == f"{rc['leaves_disp']} / {rc['cuts_disp']}", f"README {inst} leaves/cuts mismatch: {clean_lc}")
        clean_gr = cells[6].replace("**", "")
        if rc["gap_red_ex"] == "---":
            need(clean_gr == f"{rc['gap_red']}%", f"README {inst} gap_red mismatch: {clean_gr}")
        else:
            need(clean_gr == f"{rc['gap_red']}% (num)<br>{rc['gap_red_ex']}% (exact)", f"README {inst} gap_red mismatch: {clean_gr}")
        need(strip_md_cell(cells[7]) == f"{rc['rem_gap']}%", f"README {inst} rem_gap mismatch: {cells[7]}")

    rd_lines = readme.splitlines()
    res_hdr_idx = next((idx for idx, ln in enumerate(rd_lines) if ln.startswith("| Instance | MIPLIB Best Raw UB |")), -1)
    need(res_hdr_idx >= 0, "README missing Certified Results Summary table header")
    res_data_rows = []
    for ln in rd_lines[res_hdr_idx + 2 :]:
        if not ln.strip().startswith("|"):
            break
        res_data_rows.append(ln)
    need(len(res_data_rows) == 3, f"README Certified Results Summary table expected 3 rows, got {len(res_data_rows)}")

    base_hdr_idx = next((idx for idx, ln in enumerate(rd_lines) if ln.startswith("| Method / Source | Grade |")), -1)
    need(base_hdr_idx >= 0, "README missing Reference Baselines table header")
    readme_base_rows = []
    for ln in rd_lines[base_hdr_idx + 2 :]:
        if not ln.strip().startswith("|"):
            break
        readme_base_rows.append(ln)
    need(len(readme_base_rows) == 5, f"README baseline table expected 5 data rows, got {len(readme_base_rows)}")

    def find_readme_row(substr):
        hits = [ln for ln in readme_base_rows if substr in ln]
        need(len(hits) == 1, f"README baseline table missing unique row for '{substr}'")
        return [c.strip() for c in hits[0].strip().strip("|").split("|")]

    for substr, key in (
        ("Raw LP relaxation", "raw_lp_disp"),
        ("Raw unmodified MPS", "raw_mip_disp"),
        ("Projected Near-Zero-Gradient Benders ($B_r^\\top \\lambda = 0$) Root LP", "zg_lp_disp"),
        ("Projected Near-Zero-Gradient Benders ($B_r^\\top \\lambda = 0$) Full-Pool Static MIP", "zg_mip_disp"),
        ("This Work: Certified Exact-", "lb_disp"),
    ):
        cells = find_readme_row(substr)
        need(len(cells) == 5, f"README baseline row '{substr}' malformed")
        for col_i, inst in enumerate(EXPECTED_INSTANCES, start=2):
            need(
                strip_md_cell(cells[col_i]) == recomputed[inst][key],
                f"README baseline '{substr}' {inst} mismatch: {cells[col_i]} != {recomputed[inst][key]}",
            )

    # README Trust-Boundary Table check
    trust_hdr_idx = next((idx for idx, ln in enumerate(rd_lines) if ln.startswith("| Layer | Formally / Numerically Checked |")), -1)
    need(trust_hdr_idx >= 0, "README missing Trust-Boundary Table header")
    trust_rows = []
    for ln in rd_lines[trust_hdr_idx + 2 :]:
        if not ln.strip().startswith("|"):
            break
        trust_rows.append(ln)
    need(len(trust_rows) == 3, f"README Trust-Boundary Table expected 3 rows, got {len(trust_rows)}")
    for layer_tok in ("Generic math theory", "Concrete instance certificates", "Published artifacts"):
        need(any(layer_tok in r for r in trust_rows), f"README Trust-Boundary Table missing layer '{layer_tok}'")

    lb12_q = Fraction(int(summary["gsvm2rl12"]["exact_lb_num"]), int(summary["gsvm2rl12"]["exact_lb_den"]))
    zg12_inc_q = Fraction(baselines["gsvm2rl12"]["zg_mip_primal_ceiling"])
    zg_delta_12 = f"+{float(lb12_q - zg12_inc_q):.2f}"

    for tok in (
        summary["gsvm2rl11"]["exact_lb_num"],
        summary["gsvm2rl11"]["exact_lb_den"],
        CANONICAL_V2_RESIDUAL["gsvm2rl11"][0],
        CANONICAL_V2_RESIDUAL_PROD_DISP,
        "twelve signed exact-",
        "0.95 s", "11.8 s", "1,286.6 s", "1,654.2 s",
        "`2,034 / 2,240` near-zero-gradient", "`206`", "`627` near-zero-gradient", "`2,687 / 3,314`",
        "`114,264`", "`14`", "`706`",
        f"`{recomputed['gsvm2rl9']['zg_mip_disp']}`", f"`{recomputed['gsvm2rl9']['zg_ceil_disp']}`",
        f"`{recomputed['gsvm2rl11']['zg_mip_disp']}`", f"`{recomputed['gsvm2rl11']['zg_ceil_disp']}`",
        f"`{recomputed['gsvm2rl12']['zg_ceil_disp']}`",
        f"`{zg_delta_12}`",
        f"`{solutions_tsv['gsvm2rl11_sol2.sol.gz']['max_row_viol']}`",
        f"**{EXPECTED_TAMPER_DISTINCT} distinct adversarial tamper cases** (**{EXPECTED_TAMPER_EXEC} total verifier-and-guard executions**",
    ):
        need(has_exact_bounded_phrase(readme, tok), f"README prose missing exact verified phrase: {tok}")

    # 4. Exact cell-by-cell structured parity on paper/main.tex
    tex = (root / "paper" / "main.tex").read_text(encoding="utf-8")

    # 4a. Abstract exact verification
    m_abs = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", tex, re.S)
    need(m_abs is not None, "paper/main.tex missing abstract")
    abs_txt = " ".join(m_abs.group(1).split())
    for abs_tok in (
        recomputed["gsvm2rl11"]["lb_disp"],
        recomputed["gsvm2rl11"]["ub_disp"],
        f"{recomputed['gsvm2rl11']['gap_red']}\\% gap reduction",
        f"{recomputed['gsvm2rl11']['rem_gap']}\\% remaining gap",
        recomputed["gsvm2rl11"]["leaves_disp"],
        f"{recomputed['gsvm2rl9']['lb_disp']} ({recomputed['gsvm2rl9']['gap_red']}\\% gap reduction",
        f"{recomputed['gsvm2rl12']['lb_disp']} ({recomputed['gsvm2rl12']['gap_red']}\\% against LLM4MIP numerical {recomputed['gsvm2rl12']['llm_num_disp']}; {recomputed['gsvm2rl12']['gap_red_ex']}\\% against LLM4MIP exact replay {recomputed['gsvm2rl12']['llm_ex_disp']}",
        f"({n_theorems} theorems, {n_decls} top-level declarations, {n_compiled} compiled constants,",
    ):
        need(abs_tok in abs_txt, f"paper/main.tex abstract missing exact verified token: {abs_tok}")

    # 4b. tab:main exact row count (header + 14 data rows) & cell-by-cell verification
    main_rows = parse_latex_table_rows(tex, "tab:main")
    need(len(main_rows) == 15, f"tab:main expected header + 14 rows, got {len(main_rows)}")

    def find_tex_row(rows, substr):
        hits = [r for r in rows if substr in r[0]]
        need(len(hits) == 1, f"LaTeX table missing unique row matching '{substr}'")
        return hits[0]

    for substr, key in (
        ("MIPLIB 2017 Best Primal UB (raw)", "raw_ub_disp"),
        ("Certified Exact-$\\Q$ Primal UB", "ub_disp"),
        ("Raw LP Relaxation", "raw_lp_disp"),
        ("Raw HiGHS 300s cap", "raw_mip_disp"),
        ("Projected Near-Zero-Grad Root LP", "zg_lp_disp"),
        ("Projected Near-Zero-Grad Full-Pool Static MIP", "zg_mip_disp"),
        ("COPT 10h Public", "copt_disp"),
        ("LLM4MIP Own Exact Replay", "llm_ex_disp"),
        ("LLM4MIP Best Reported Numerical", "llm_num_disp"),
        ("This Work: Certified Exact-$\\Q$ Bound", "lb_disp"),
        ("Remaining Gap", "rem_gap"),
    ):
        row = find_tex_row(main_rows, substr)
        need(len(row) == 4, f"tab:main row '{substr}' column count != 4")
        for col_i, inst in enumerate(EXPECTED_INSTANCES, start=1):
            expected_val = recomputed[inst][key] + ("%" if key == "rem_gap" else "")
            got_val = strip_tex_cell(row[col_i])
            need(got_val == expected_val, f"tab:main '{substr}' {inst} mismatch: '{got_val}' != '{expected_val}'")

    lc_row = find_tex_row(main_rows, "Certificate Leaves / Cuts Used")
    need(len(lc_row) == 4, "tab:main leaves/cuts row column count != 4")
    for col_i, inst in enumerate(EXPECTED_INSTANCES, start=1):
        exp_lc = f"{recomputed[inst]['leaves_disp']} / {recomputed[inst]['cuts_disp']}"
        need(strip_tex_cell(lc_row[col_i]) == exp_lc, f"tab:main leaves/cuts mismatch on {inst}: {lc_row[col_i]}")

    gr_row = find_tex_row(main_rows, "Gap Red.\\ vs.\\ Best Public")
    need(len(gr_row) == 4, "tab:main gap_red row column count != 4")
    for col_i, inst in enumerate(EXPECTED_INSTANCES, start=1):
        need(strip_tex_cell(gr_row[col_i]) == f"{recomputed[inst]['gap_red']}%", f"tab:main gap_red mismatch on {inst}")

    grex_row = find_tex_row(main_rows, "Gap Red.\\ vs.\\ Best Exact")
    need(len(grex_row) == 4, "tab:main exact gap_red row column count != 4")
    need(strip_tex_cell(grex_row[1]) == "---" and strip_tex_cell(grex_row[2]) == "---", "tab:main exact gap_red rl9/rl11 mismatch")
    need(strip_tex_cell(grex_row[3]) == f"{recomputed['gsvm2rl12']['gap_red_ex']}%", "tab:main exact gap_red mismatch on gsvm2rl12")

    # 4c. tab:solutions exact cell-by-cell verification
    sol_rows_tex = parse_latex_table_rows(tex, "tab:solutions")
    need(len(sol_rows_tex) == 6, f"tab:solutions expected header + 5 rows, got {len(sol_rows_tex)}")
    need(strip_tex_cell(sol_rows_tex[0][2]) == "Repaired Obj.", f"tab:solutions col 2 header mismatch: {sol_rows_tex[0][2]}")
    for sf in expected_all_sols:
        solrow = solutions_tsv[sf]
        hits = [r for r in sol_rows_tex[1:] if strip_tex_cell(r[0]) == sf]
        need(len(hits) == 1, f"tab:solutions missing unique row for {sf}")
        row = hits[0]
        need(len(row) == 6, f"tab:solutions column count != 6 for {sf}")
        need(strip_tex_cell(row[1]) == solrow["raw_obj"], f"tab:solutions raw_obj mismatch on {sf}: {row[1]} != {solrow['raw_obj']}")
        need(strip_tex_cell(row[2]) == solrow["exact_repaired_obj_ceil6"], f"tab:solutions ceil6 mismatch on {sf}")
        need(strip_tex_cell(row[3]) == solrow["max_row_viol"], f"tab:solutions max_row_viol mismatch on {sf}: {row[3]} != {solrow['max_row_viol']}")
        feas_word = "Yes" if solrow["exact_repaired_feas"] == "true" else "No"
        need(strip_tex_cell(row[4]) == feas_word, f"tab:solutions feas flag mismatch on {sf}")

    # 4d. tab:pins exact SHA-256 prefix & replay-timing verification
    pin_rows_tex = parse_latex_table_rows(tex, "tab:pins")
    need(len(pin_rows_tex) == 4, f"tab:pins expected header + 3 rows, got {len(pin_rows_tex)}")
    for inst in EXPECTED_INSTANCES:
        hits = [r for r in pin_rows_tex[1:] if strip_tex_cell(r[0]) == inst]
        need(len(hits) == 1, f"tab:pins missing unique row for {inst}")
        row = hits[0]
        need(len(row) == 5, f"tab:pins column count != 5 on {inst}")
        need(strip_tex_cell(row[1]) == recomputed[inst]["mps_prefix"], f"tab:pins SHA prefix mismatch for {inst}")
        exp_tA, exp_tSA, exp_tB = CANONICAL_REPLAY_TIMES[inst]
        need(strip_tex_cell(row[2]) == exp_tA, f"tab:pins Verifier A time mismatch on {inst}: {row[2]} != {exp_tA}")
        need(strip_tex_cell(row[3]) == exp_tSA, f"tab:pins Verifier SA time mismatch on {inst}: {row[3]} != {exp_tSA}")
        need(strip_tex_cell(row[4]) == exp_tB, f"tab:pins Verifier B time mismatch on {inst}: {row[4]} != {exp_tB}")

    # 4e. tab:trust exact 3-layer verification
    trust_rows_tex = parse_latex_table_rows(tex, "tab:trust")
    need(len(trust_rows_tex) == 4, f"tab:trust expected header + 3 rows, got {len(trust_rows_tex)}")
    for layer_tok in ("Generic math theory", "Concrete instance certificates", "Published artifacts"):
        need(any(layer_tok in r[0] for r in trust_rows_tex[1:]), f"tab:trust missing layer '{layer_tok}'")

    # 4f. Token-bounded prose checks across paper/main.tex
    for phrase in (
        summary["gsvm2rl11"]["exact_lb_num"],
        summary["gsvm2rl11"]["exact_lb_den"],
        CANONICAL_V2_RESIDUAL["gsvm2rl11"][0],
        CANONICAL_V2_RESIDUAL_PROD_DISP,
        "twelve signed exact-$\\Q$ root dual vectors",
        f"{n_theorems} theorems ({n_decls} top-level declarations; {n_compiled} compiled module constants)",
        f"exact-$\\Q$ floor is ${recomputed['gsvm2rl9']['lb_disp']}$",
        f"exact-$\\Q$ floor ${recomputed['gsvm2rl11']['lb_disp']}$",
        f"exact-$\\Q$ 6-decimal floor is ${recomputed['gsvm2rl12']['lb_floor6']}$",
        "0.95\\,\\text{s}", "11.8\\,\\text{s}", "1,286.6\\,s", "1,654.2\\,s",
        "217.6\\,s", "360.1\\,s", "360.4\\,s",
        "$2,034 / 2,240$ are near-zero-gradient cuts and $206$",
        "$627$ are near-zero-gradient cuts and $2,687 / 3,314$",
        "114,264 convex-envelope", "14 raw-MPS incumbent-closure", "706 domain-infeasibility",
        f"raw MPS LP optima are {recomputed['gsvm2rl9']['raw_lp_disp']} on \\texttt{{gsvm2rl9}}, {recomputed['gsvm2rl11']['raw_lp_disp']} on \\texttt{{gsvm2rl11}}, and {recomputed['gsvm2rl12']['raw_lp_disp']} on \\texttt{{gsvm2rl12}}",
        f"full-pool static MIP dual bound {recomputed['gsvm2rl12']['zg_mip_disp']} with incumbent {recomputed['gsvm2rl12']['zg_ceil_disp']}",
        f"executes {EXPECTED_TAMPER_DISTINCT} distinct adversarial tamper cases ({EXPECTED_TAMPER_EXEC} total verifier-and-guard executions per mode)",
    ):
        need(has_exact_bounded_phrase(tex, phrase), f"paper/main.tex prose missing exact verified phrase: {phrase}")

    # 5. Full-mode structured PDF text verification (works identically under PDFKit AND Poppler pdftotext -layout!)
    if mode == "full":
        pdf_txt = pdf_text(root / "paper" / "main.pdf")
        check_pdf_text_parity(pdf_txt, summary, solutions_tsv, recomputed, expected_all_sols, n_theorems, n_decls, n_compiled)


def check_pdf_text_parity(pdf_txt, summary, solutions_tsv, recomputed, expected_all_sols, n_theorems, n_decls, n_compiled):
        pdf_lines = [" ".join(ln.split()) for ln in pdf_txt.splitlines() if ln.strip()]
        pdf_flat = " ".join(pdf_lines)

        # 5.0 Exact OPT* fraction, residual, leaf counts, and author/ORCID in extracted PDF text
        need(has_exact_num_token(pdf_flat, summary["gsvm2rl11"]["exact_lb_num"]), "paper/main.pdf missing exact OPT* numerator")
        need(has_exact_num_token(pdf_flat, summary["gsvm2rl11"]["exact_lb_den"]), "paper/main.pdf missing exact OPT* denominator")
        need(has_exact_num_token(pdf_flat, CANONICAL_V2_RESIDUAL["gsvm2rl11"][0]), "paper/main.pdf missing exact residual numerator")
        need(has_exact_num_token(pdf_flat, CANONICAL_V2_RESIDUAL_PROD_DISP), "paper/main.pdf missing residual product 5.72365")
        for tok in ("114,264 convex-envelope", "14 raw-MPS incumbent-closure", "706 domain-", "Anders Houlberg", "0009-0001-5943-3957"):
            need(tok in pdf_flat, f"paper/main.pdf missing verified token: {tok}")

        # 5a. Abstract exact verification in PDF
        i_abs = pdf_flat.find("Abstract ")
        i_sec1 = pdf_flat.find("1 Introduction and Scope")
        need(0 <= i_abs < i_sec1, "paper/main.pdf missing Abstract..Section 1 span")
        pdf_abs = pdf_flat[i_abs:i_sec1]
        for tok in (
            recomputed["gsvm2rl11"]["lb_disp"],
            recomputed["gsvm2rl11"]["ub_disp"],
            f"{recomputed['gsvm2rl11']['gap_red']}% gap reduction",
            f"{recomputed['gsvm2rl11']['rem_gap']}% remaining gap",
            recomputed["gsvm2rl11"]["leaves_disp"],
            f"{recomputed['gsvm2rl9']['lb_disp']} ({recomputed['gsvm2rl9']['gap_red']}% gap reduction",
            f"{recomputed['gsvm2rl12']['lb_disp']} ({recomputed['gsvm2rl12']['gap_red']}% against LLM4MIP numerical {recomputed['gsvm2rl12']['llm_num_disp']}; {recomputed['gsvm2rl12']['gap_red_ex']}% against LLM4MIP exact replay {recomputed['gsvm2rl12']['llm_ex_disp']}",
            f"({n_theorems} theorems, {n_decls} top-level declarations, {n_compiled} compiled constants,",
        ):
            need(tok in pdf_abs, f"paper/main.pdf abstract missing exact verified token: {tok}")

        # 5b. Table 1 exact row-token verification in PDF
        def check_pdf_main_row(label_prefix, exp_vals):
            hits = [ln for ln in pdf_lines if ln.startswith(label_prefix)]
            need(len(hits) == 1, f"paper/main.pdf missing unique Table 1 row '{label_prefix}'")
            toks = [t.replace("\u2014", "---") for t in hits[0].split()]
            got = toks[-len(exp_vals):]
            need(got == list(exp_vals), f"paper/main.pdf Table 1 '{label_prefix}' mismatch: {got} != {list(exp_vals)}")

        check_pdf_main_row("MIPLIB 2017 Best Primal UB (raw)", [recomputed[i]["raw_ub_disp"] for i in EXPECTED_INSTANCES])
        check_pdf_main_row("Certified Exact-Q Primal UB (ceiled)", [recomputed[i]["ub_disp"] for i in EXPECTED_INSTANCES])
        for prefix, key in (
            ("Raw LP Relaxation (HiGHS, 4t, Float LP)", "raw_lp_disp"),
            ("Raw HiGHS 300s cap, 4t (Float MIP)", "raw_mip_disp"),
            ("Projected Near-Zero-Grad Root LP", "zg_lp_disp"),
            ("Projected Near-Zero-Grad Full-Pool Static MIP", "zg_mip_disp"),
            ("COPT 10h Public", "copt_disp"),
            ("LLM4MIP Own Exact Replay", "llm_ex_disp"),
            ("LLM4MIP Best Reported Numerical", "llm_num_disp"),
            ("This Work: Certified Exact-Q Bound", "lb_disp"),
        ):
            check_pdf_main_row(prefix, [recomputed[i][key] for i in EXPECTED_INSTANCES])

        check_pdf_main_row(
            "Certificate Leaves / Cuts Used",
            [
                recomputed["gsvm2rl9"]["leaves_disp"], "/", recomputed["gsvm2rl9"]["cuts_disp"],
                recomputed["gsvm2rl11"]["leaves_disp"], "/", recomputed["gsvm2rl11"]["cuts_disp"],
                recomputed["gsvm2rl12"]["leaves_disp"], "/", recomputed["gsvm2rl12"]["cuts_disp"],
            ],
        )
        check_pdf_main_row("Gap Red. vs. Best Public", [f"{recomputed[i]['gap_red']}%" for i in EXPECTED_INSTANCES])
        check_pdf_main_row("Gap Red. vs. Best Exact", ["---", "---", f"{recomputed['gsvm2rl12']['gap_red_ex']}%"])
        check_pdf_main_row("Remaining Gap (of Exact Primal UB)", [f"{recomputed[i]['rem_gap']}%" for i in EXPECTED_INSTANCES])

        # 5c. Table 2 exact row-token verification in PDF
        for sf in expected_all_sols:
            solrow = solutions_tsv[sf]
            feas_word = "Yes" if solrow["exact_repaired_feas"] == "true" else "No"
            hits = [ln for ln in pdf_lines if ln.startswith(sf + " ")]
            need(len(hits) == 1, f"paper/main.pdf missing unique Table 2 row for {sf}")
            toks = hits[0].split()
            exp_head = [sf, solrow["raw_obj"], solrow["exact_repaired_obj_ceil6"], solrow["max_row_viol"], feas_word]
            need(toks[:5] == exp_head, f"paper/main.pdf Table 2 mismatch on {sf}: {toks[:5]} != {exp_head}")

        # 5d. Table 3 exact SHA-256 prefix & replay-timing verification in PDF
        for inst in EXPECTED_INSTANCES:
            exp_tA, exp_tSA, exp_tB = CANONICAL_REPLAY_TIMES[inst]
            exp_row = f"{inst} {recomputed[inst]['mps_prefix']} {exp_tA} {exp_tSA} {exp_tB}"
            hits = [ln for ln in pdf_lines if ln == exp_row]
            need(len(hits) == 1, f"paper/main.pdf missing exact Table 3 row '{exp_row}'")

        # 5e. Table 4 Trust-Boundary presence in PDF
        for layer_tok in ("Generic math theory", "Concrete instance", "Published artifacts"):
            need(layer_tok in pdf_flat, f"paper/main.pdf missing Table 4 trust-boundary layer '{layer_tok}'")

EXPECTED_FILES = [
    "CITATION.cff",
    "LICENSE",
    "README.md",
    "audit/build.sh",
    "audit/guard.py",
    "audit/kernels.sh",
    "audit/pdf.swift",
    "audit/replay.py",
    "audit/tamper.py",
    "audit/typeset.sh",
    "certs/gsvm2rl11.cert.gz",
    "certs/gsvm2rl12.cert.gz",
    "certs/gsvm2rl9.cert.gz",
    "data/baselines.tsv",
    "data/miplib_pins.tsv",
    "data/solutions.tsv",
    "data/summary.tsv",
    "lean/Gsvm2rl.lean",
    "lean/lake-manifest.json",
    "lean/lakefile.toml",
    "lean/lean-toolchain",
    "lean/nanoda.json",
    "lean/tools.tsv",
    "lean/type_pins.json",
    "paper/main.pdf",
    "paper/main.tex",
    "scripts/fetch_miplib.sh",
    "scripts/run_baselines.py",
    "scripts/verify_all.sh",
    "verify/verify_gmp.cpp",
    "verify/verify_py.py",
    "verify_all.sh",
]


def main():
    if len(sys.argv) < 3:
        sys.stderr.write("Usage: guard.py <inventory|kernels|export|parity> ...\n")
        sys.exit(1)
    cmd = sys.argv[1]
    if cmd == "inventory":
        check_inventory(Path(sys.argv[2]))
    elif cmd == "kernels":
        check_kernels(Path(sys.argv[2]))
    elif cmd == "export":
        root = Path(sys.argv[3]) if len(sys.argv) >= 4 else None
        check_export(Path(sys.argv[2]), root)
    elif cmd == "parity":
        check_parity(Path(sys.argv[2]), Path(sys.argv[3]), sys.argv[4])
    else:
        raise ValueError(f"Unknown guard command: {cmd}")
    print(f"GUARD {cmd} OK", flush=True)


if __name__ == "__main__":
    main()
