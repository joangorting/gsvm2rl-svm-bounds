# `gsvm2rl-svm-bounds` v2.0.0

**Independently Certified Exact-Rational ($\mathbb{Q}$) Global Optimality Closure for `gsvm2rl11` and Dual Bounds for Open MIPLIB 2017 Ramp-Loss $\ell_1$-SVM Instances**

- **Author:** Anders Houlberg ([ORCID 0009-0001-5943-3957](https://orcid.org/0009-0001-5943-3957)), Ainders Math Lab, Copenhagen, Denmark
- **License:** MIT (`LICENSE`)
- **Claim Scope:** Independently certified exact-$\mathbb{Q}$ global optimality closure (`gap = 0/1`) for the open MIPLIB 2017 instance `gsvm2rl11`, together with preserved independently certified exact-$\mathbb{Q}$ dual lower bounds for the remaining two open family members (`gsvm2rl9` and `gsvm2rl12`) of the five-instance MIPLIB 2017 `gsvm2rl` family (which also includes the solved instances `gsvm2rl3` and `gsvm2rl5`). All certificates are locally verified directly from unmodified raw MIPLIB 2017 `.mps.gz` files; no external MIPLIB submission or acceptance is claimed.
- **AI-Assistance Disclosure:** Algorithm engineering, exact-$\mathbb{Q}$ verifier implementation, Lean 4 formalization, and documentation were produced with substantial AI assistance under direct human direction and verification responsibility.

## Certified Results Summary

| Instance | MIPLIB Best Raw UB | Certified Exact-$\mathbb{Q}$ Primal UB | Best Public Dual (Float / Exact) | **Certified Exact-$\mathbb{Q}$ Bound** | Leaves / Cuts | Gap Red. vs. Best Public | Rem. Gap |
|---|---:|---:|---:|---:|---:|---:|---:|
| `gsvm2rl9` | `7,438.1810` | `7,438.1812` | `2,889.26` (COPT 10h, Huang et al. 2026) | **`5,378.2329`** | `2,563` / `2,240` | **54.72%** | 27.69% |
| `gsvm2rl11` | `18,121.6376` | `18,121.6381` | `3,169.44` (COPT 10h, Huang et al. 2026) | **`18,121.6380`** | `114,984` / `0` | **100.00%** | **0.00%** |
| `gsvm2rl12` | `21.9039` | `21.9039` | `12.0993` (LLM4MIP num)<br>`8.3333` (LLM4MIP exact replay) | **`15.4937`** | `341` / `3,314` | **34.62%** (num)<br>**52.76%** (exact) | 29.26% |

- **Exact Global Optimum of `gsvm2rl11` (`gap = 0/1`):**
  $$\mathrm{OPT}^*(\texttt{gsvm2rl11}) = \frac{14863966873139339261656974114196616954416879777191}{820233075465784378846210901881225000000000000} \approx 18{,}121.63800478122.$$
  Our certified exact rational vertex witness (5 active $u_j$ columns, $|Z_1| = 95$, exact feasibility `0` violation) strictly improves MIPLIB 2017 `gsvm2rl11_sol1.sol.gz`'s exact-repaired value by `1.31e-12`, while both repaired MIPLIB solutions strictly exceed exact $\mathrm{OPT}^*$ (`sol1` by `1.31e-12`, `sol2` by `1.60e-9`). `gsvm2rl11_sol2.sol.gz`'s lower raw objective (`18,121.6376`) arises dominantly from its `8.094e-7` fractional binary violation on $z_{216}$ and $z_{225}$, with smaller additional contributions from linking-row (`3.638e-12`) and continuous-variable repair.

> *Outward-rounding convention:* Displayed certified exact-$\mathbb{Q}$ lower bounds are strictly floored to four decimal places ($\le$ exact rational). In the summary table above, `MIPLIB Best Raw UB` is rounded to nearest (four decimal places), whereas `Certified Exact-$\mathbb{Q}$ Primal UB` is strictly outward-ceiled ($\ge$ exact rational witness) to four decimal places in prose tables and six decimal places in `data/summary.tsv` and `data/solutions.tsv`. Because `gsvm2rl11`'s exact optimum is `18,121.63800478122...`, outward flooring displays `18,121.6380` and outward ceiling displays `18,121.6381` even though the exact rational primal-dual gap is identically `0/1` (`0.00%`). Full exact rational numerators and denominators are recorded in `data/summary.tsv`, `data/solutions.tsv`, and `certs/*.cert.gz`.

## Method Overview & Search Provenance (HiGHS 1.16.1 Baselines, `OMP_NUM_THREADS=4`, Not Time-Matched)

The discovery and box-search certificate-generator code is outside this self-contained verification archive; the generation timings below are search-provenance reports rather than reproduced by `./verify_all.sh`.

- **v2.0.0 Exact-$\mathbb{Q}$ Low-Rank Box-Partition Closure (`gsvm2rl11`):** Exploits the near-rank-5 structure of `gsvm2rl11`'s $500 \times 500$ kernel matrix $A = PQ + E$ with exact rational factors ($D = 10^{14}$, $SV = 2^{20}$, $\|E\|_{\max} = 3158459156426389 / 10^{28} \approx 3.16 \times 10^{-13}$). Any feasible solution with objective $\le T = \mathrm{OPT}^*$ satisfies $\|u\|_1 \le T$, so every margin perturbation $|(Eu)_i| \le \|E\|_{\max} \cdot T \approx 5.72365 \times 10^{-9} < \delta = 3/(5\times 10^8) = 6 \times 10^{-9}$ is absorbed strictly in exact $\mathbb{Q}$. Six coordinate pairs (twelve signed exact-$\mathbb{Q}$ `ROOT_DUAL` vectors) enclose all optimal projected points $(Qu, b) \in \mathbb{R}^6$ inside a root box $B_0$, which is recursively partitioned into **114,984** exact rational boxes (`114,264` zero-division convex-envelope leaves with exact affine intercept $C_B$ and gauge $\gamma g^\top w \le \sum_j s_j$, `14` raw-MPS incumbent-cell closure leaves proving exact primal-dual equality around $v^*$, and `706` domain-infeasibility leaves). Generation took **0.95 s** for exact factorization/root-box/vertex setup + **11.8 s** (4 threads, `0` retries) for full inline exact-GMP certification (`17.83 MiB` compressed certificate).
- **Preserved v1.0.0 Exact-$\mathbb{Q}$ 1-Fold Branch-and-Cut Certificates (`gsvm2rl9` & `gsvm2rl12`):** For the rank-10 instances, $\mathbb{R}^{11}$ box branching is subject to the curse of dimensionality, so v2.0.0 preserves v1.0.0's exact-$\mathbb{Q}$ 1-fold $\ell_1$-gradient aggregation cut certificates verbatim (using the gradient threshold $\|g\|_\infty < 10^{-6}$):
  - **`gsvm2rl9`:** Final fresh-tree run took **1,286.6 s** (4 workers; `2,563` leaves, `2,240` used cuts: `2,034 / 2,240` near-zero-gradient with $\|g\|_\infty < 10^{-6}$ and `206` with $\|g\|_\infty \ge 10^{-6}$; seeded from an earlier 1,173-leaf run).
  - **`gsvm2rl12`:** Final refinement run took **1,654.2 s** (4 workers; `341` leaves, `3,314` used cuts: `627` near-zero-gradient with $\|g\|_\infty < 10^{-6}$ and `2,687 / 3,314` with $\|g\|_\infty \ge 10^{-6}$; full-pool static MIP dual bound `11.3091` with verified full-pool feasible static incumbent `12.6792` in `360.4 s`, surpassed by our certified exact-$\mathbb{Q}$ bound `15.4937` by `+2.81`).

The reference baselines below were produced by `scripts/run_baselines.py` and recorded verbatim in `data/baselines.tsv` (optional solver dependency `highspy` + `numpy`, not used by `./verify_all.sh`; `zg_mip_rows == zg_cuts` and `zg_full_pool_viol == 0` at floating-point feasibility tolerance $10^{-6}$ verified across all `3,325` / `4,968` / `5,357` cuts):

| Method / Source | Grade | `gsvm2rl9` | `gsvm2rl11` | `gsvm2rl12` |
|---|---|---:|---:|---:|
| Raw LP relaxation (HiGHS 1.16.1, 4t) | Float LP | `342.65` | `916.37` | `1.00` |
| Raw unmodified MPS (HiGHS 1.16.1, 300s cap, 4t) | Float MIP | `1,709.18` | `4,366.95` | `1.5358` |
| Projected Near-Zero-Gradient Benders ($B_r^\top \lambda = 0$) Root LP | Float LP | `4,480.53` | `16,161.73` | `10.8461` |
| Projected Near-Zero-Gradient Benders ($B_r^\top \lambda = 0$) Full-Pool Static MIP | Float MIP | `4,944.96` | `16,634.85` | `11.3091` |
| **This Work: Certified Exact-$\mathbb{Q}$ Global Bound** | **Exact $\mathbb{Q}$** | **`5,378.2329`** | **`18,121.6380`** | **`15.4937`** |

Note: The static master already includes projected residual gradients ($|A^\top \lambda|$) on the $s$ variables, and full-pool cut feasibility is audited at floating-point tolerance $10^{-6}$. Because a finite cut pool is a relaxation of the original MILP, its incumbent can lie strictly below the true MILP optimum without requiring numerical drift. On `gsvm2rl9`, the time-limited full-pool static MIP reports dual bound `4,944.96` and incumbent `5,551.95` (`217.6 s`); on `gsvm2rl11`, dual bound `16,634.85` and incumbent `16,937.87` (`360.1 s`); on `gsvm2rl12`, dual bound `11.3091` and incumbent `12.6792` (`360.4 s`).

## Independent Verification, Lean 4 Formalization, and Trust Boundary

Run the zero-solver, cold end-to-end verification pipeline from the release root (caller thread-limit environment variables `OMP_NUM_THREADS`, `LEAN_NUM_THREADS`, `RAYON_NUM_THREADS`, and `TAMPER_WORKERS` are respected):

```bash
./verify_all.sh          # Full cold replay (~3–4 min on Apple M4 Max, 4 threads)
./verify_all.sh --quick  # Fast offline check: inventory, pins, A/B replay on gsvm2rl9, quick parity, manifest
```

- **Mode Coverage & Prerequisites:** `--quick` runs inventory/hygiene validation, offline input SHA-256 verification, Verifier A build, A/B exact replay on `gsvm2rl9`, quick parity validation, and final manifest verification; it does **not** run Lean kernel verification, Verifier SA (ASan/UBSan), the adversarial tamper suite, or deterministic PDF compilation. Both modes read the pinned MIPLIB 2017 inputs offline from `GSVM2RL_DATA_DIR` (default `~/.cache/gsvm2rl`; populate once via `scripts/fetch_miplib.sh` or supply a pre-populated offline directory). Quick mode requires a C++20 compiler (`clang++` or `CXX`), GMP, zlib, and Python 3.11+; full mode additionally requires Lean 4.36.0 (`lean`, `lake`, `leanchecker`, `leanexport`, `nanoda_bin`, `con-ron`), Tectonic 0.17.0, and macOS Swift PDFKit (or Poppler `pdftotext` and `pdfinfo`).

1. **Pinned Raw MIPLIB 2017 Inputs (`data/miplib_pins.tsv`):** Every raw `.mps.gz` (`62ffb54a381be8a7`, `cb0ac74efdefd93f`, `40c0da814fb860cf`) and all five official `.sol.gz` files are verified by exact SHA-256 hash prior to parsing.
2. **Dual Solver-Free Exact-$\mathbb{Q}$ Verifiers (`verify/verify_gmp.cpp` & `verify/verify_py.py`):**
   - **Verifier A:** Standalone C++20 + GMP + zlib compiled with `-O2 -Wall -Wextra -Werror -fno-fast-math -ftrapv`.
   - **Verifier SA:** Same C++20 source compiled with fatal `-fsanitize=address,undefined -fno-sanitize-recover=all`.
   - **Verifier B:** Standalone pure Python standard-library exact integer and `fractions.Fraction` verifier (zero third-party or solver imports).
   - Verifiers A/SA and B use separate languages, parsers, and exact-arithmetic engines while checking the same `GSVM2RL_CERT_V1` (`gsvm2rl9`, `gsvm2rl12`) and `GSVM2RL_BOX_CERT_V2` (`gsvm2rl11`) certificate formats and leaf rules (their agreement checks implementation and arithmetic fidelity rather than ruling out a shared format-level design error, which is instead addressed by the Lean 4 soundness proofs). Both enforce strict ASCII grammar, `MAX_NUM_TOKEN_LEN = 256`, bounded rational error formatting, and strict `--pins` (rejecting combined `--pins` + `--allow-unpinned`), and emit JSON receipts identical in all mathematical and audit fields (excluding the `verifier` implementation identifier; cold replay on Apple M4 Max: `gsvm2rl9` `32.9s / 34.9s / 23.1s`; `gsvm2rl11` `7.1s / 35.1s / 23.3s`; `gsvm2rl12` `27.3s / 29.8s / 12.2s`).
3. **Pure-`Init` Lean 4.36.0 Formalization (4 Passes / 3 Independent Kernels, `lean/Gsvm2rl.lean`):**
   - Contains **151 theorems** across **263 top-level declarations** and **867 compiled constants** using `import Init` only, `-DwarningAsError=true -DautoImplicit=false`, zero `sorry`, zero `Classical.choice`, and axioms strictly within `{propext, Quot.sound}`.
   - Formalizes both the v1 1-fold cut/disjunction/$\kappa$-scaling/certificate-tree soundness theory (`cert_tree_global_bound`) and the v2 end-to-end composed certificate-tree soundness theory (`v2_root_box_sound`, `v2_env_leaf_sound`, `v2_inc_leaf_sound`, `v2_infeas_leaf_sound`, `v2_leaf_cert_sound`, and `v2_box_cert_tree_global_bound`), composing ramp-loss decomposition, zero-division convex-envelope soundness, $\ell_1$-bounded rank-residual absorption, root-box and gauge duals, raw-MPS incumbent-cell closure, $\mathbb{R}^d$ box-partition induction, and exact primal-dual optimality closure, together with a concrete v2 toy optimality witness (`box_toy_optimal`) whose leaves are closed by the composed envelope, incumbent-cell, and domain-infeasibility leaf rules and a negative unabsorbed-residual counterexample.
   - Independently verified across `lake --wfail build`, `lake env leanchecker --fresh`, `nanoda_bin`, and `con-ron --verified`, with Merkle-AST pins in `lean/type_pins.json` and six-tool binary SHA-256 inventory in `lean/tools.tsv`.
4. **Adversarial Tamper Suite (`audit/tamper.py`):** Executes **305 distinct adversarial tamper cases** (**601 total verifier-and-guard executions** per mode) in both standard and `-O` Python modes (explicitly propagating `-O` to Verifier B), covering v1 and v2 box-certificate mutations (box-partition gaps/overlaps, rank-residual omission, convex-envelope slope caps, incumbent-cell violations, rounding shortfalls, CLI flag rejection, token-length overflow, picklability), Lean source/kernel/AST tampering, inventory hygiene, and structured parity falsifications.
5. **Deterministic Publication PDF (`audit/typeset.sh`) & Structured Parity Guard (`audit/guard.py`):** Compiles `paper/main.tex` twice in Tectonic 0.17.0 with `SOURCE_DATE_EPOCH=1798675200 TZ=UTC`, confirming byte-identical `paper/main.pdf` and zero LaTeX warnings/overfull boxes. `audit/guard.py parity` checks verifier-to-verifier agreement on all mathematical and audit fields, TSV/summary/solution/baseline consistency, `v2_box` leaf distributions and exact residual parameters, `CITATION.cff` author/ORCID/version metadata, all structured tables, and key prose numerical tokens across `README.md`, `paper/main.tex`, and extracted `paper/main.pdf` text (including the exact 50/45-digit $\mathrm{OPT}^*$ fraction, live-tested under both PDFKit and Poppler `pdftotext -layout`).

### Trust-Boundary Table

| Layer | Formally / Numerically Checked | Remaining Trusted Computing Base |
|---|---|---|
| Generic math theory (`lean/Gsvm2rl.lean`) | Machine-checked end-to-end generic v1 & v2 certificate soundness theorems and concrete toy witnesses in Lean 4.36.0 (`151` theorems, 4 passes / 3 independent kernels, axioms $\subseteq \{\texttt{propext}, \texttt{Quot.sound}\}$). | Lean 4 kernel, `nanoda_bin`, `con-ron`, and fidelity of Lean's `SVMInstance` spec to raw MPS equations. |
| Concrete instance certificates (`certs/*.cert.gz`) | Numerically replayed in exact $\mathbb{Q}$ directly from pinned raw `.mps.gz` by separate C++20/GMP (A, SA) and pure-Python (B) verifiers checking the same v1/v2 formats. | Correspondence between executable C++/Python verifier code and Lean theorems; C++ compiler, GMP, zlib, Python runtime, OS/hardware. |
| Published artifacts & tables | Checked by `audit/guard.py`, `audit/tamper.py` (`305` distinct cases), deterministic Tectonic build, and `MANIFEST.sha256`. | External literature figures cited from MIPLIB 2017 and Huang et al. (2026); external search-generator provenance timings. |

## Prior Art & Citations

- Í. Santana, B. Serrano, M. Schiffer, T. Vidal (2025), *Support Vector Machines with the Hard-Margin Loss: Optimal Training via Combinatorial Benders' Cuts*, Journal of Global Optimization 92(1):205–225 (`doi:10.1007/s10898-025-01483-8`).
- M. Baldomero-Naranjo, L. I. Martínez-Merino, A. M. Rodríguez-Chía (2020), *Tightening big Ms in integer programming formulations for support vector machines with ramp loss*, European Journal of Operational Research 286(1):84–100 (`doi:10.1016/j.ejor.2020.03.023`).
- J. P. Brooks (2011), *Support Vector Machines with the Ramp Loss and the Hard Margin Loss*, Operations Research 59(2):467–479 (`doi:10.1287/opre.1100.0854`).
- E. J. Hess, J. P. Brooks (2015), *The Support Vector Machine and Mixed Integer Linear Programming: Ramp Loss SVM with $\ell_1$-Norm Regularization*, 14th INFORMS Computing Society Conference, pp. 226–235 (`doi:10.1287/ics.2015.0017`).
- G. Codato, M. Fischetti (2006), *Combinatorial Benders' Cuts for Mixed-Integer Linear Programming*, Operations Research 54(4):756–766 (`doi:10.1287/opre.1060.0286`).
- P. Belotti et al. (2016), *On handling indicator constraints in mixed integer programming*, Computational Optimization and Applications 65:545–566 (`doi:10.1007/s10589-016-9847-8`).
- A. Gleixner et al. (2021), *MIPLIB 2017*, Mathematical Programming Computation 13(3):443–490 (`doi:10.1007/s12532-020-00194-3`).
- Y. Huang, W. Gao, D. Ge, M. Udell, Y. Ye (2026), *How Much Can Large Language Models Help Solve MIPs?*, arXiv:2611.38194 (and accompanying public benchmark catalogue at `llm4mip.github.io/instances/`).
