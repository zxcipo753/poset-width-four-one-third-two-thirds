# Delay-one reductions, period-two closure, and 3-semiorder cap theorems for the 1/3–2/3 conjecture in width four

**Authors:** Qian Peng (`qianpeng@student.unimelb.edu.au`, corresponding author) and Peiwei Wu

## Overview

This repository contains the 91-page mathematical preprint (`paper/main.pdf`, `paper/main.tex`, `paper/references.bib`) and the standalone exact-arithmetic verification suite (`verification/`) establishing structural reductions, exact delay-one exclusions, bounded-band period-two bulk closure, finite excess bounds, and weighted $3$-semiorder cap theorems for the $1/3$–$2/3$ conjecture in width at most four.

> **Honest Scope:** The unrestricted finite width-four $1/3$–$2/3$ conjecture remains **open**. The preprint proves unconditional structural closures and exclusions across five fronts while identifying the exact remaining open frontier (saturated larger-ideal singleton roots, additional residual minima, surviving nonsingleton exteriors, the three shared-maximum $3$-semiorder cap families, and general finite interiors at $E \ge 8$).

## Main Results

1. **Complete higher-delay elimination and universal bandwidth (Sections 2–3, Theorem 1.1):** Every three-maximal three-rival higher-delay beginning ($5 \le h \le 11$) of a reduced finite width-four counterexample is excluded unconditionally (`6,962` analytic exclusions + `166,135` exact-rational Farkas leaves), forcing both ends of any reduced counterexample to be one of the two delay-one roots `1/0,0,1,1` ($m=2$) or `1/0,0,1,1,1` ($m=3$). Pivot cut certificates give universal majority-order bandwidth $W = 2^{764}$ ($a(P) \le W$, $\max_x \pi(x) \le 2W$, $\max_x \operatorname{Var}(R_x) \le W^2$, plus unconditional $a(P) \le 2^{68} s^6$), exterior chain length $\ell < 2^{184}$ with $r_0 > 117/400$ and exponential deficit $1 - 3\delta(P) < 3^{-\ell}$ (for edge-maximal counterexamples), sharp delay-one TV stability ($< 4/27$ generally, $\le 0.0845285$ for singletons), and refined Felsner–Trotter gap $\mathbb{E}[R_y - R_x] \ge 2/3 + \frac{1}{30}\Pr(R_y - R_x \ge 3)$.
2. **Singleton delay-one and exterior exclusions (Section 5, Theorem 1.2):** Under singleton exterior $W_{\mathrm{bot}} = \{w\}$ and $\min(R) = \{u_1,\dots,u_m\}$, both delay-one roots are eliminated unconditionally when $I_w = \{u_1,\dots,u_m\}$ across arbitrary shared successors, depth, and branching; all five nonsaturated profiles `(2,0), (2,1), (2,2), (3,0), (3,1)` are eliminated for arbitrary ideals $I_w$; and at $\ell \ge 2$, Exterior Subcase A and Free Subcase B1 ($w_1 \parallel x$) are eliminated (`17,432` exact-rational Farkas leaves in `verification/certs_delayone/`), while Gated Subcase B1 is reduced to a single orientation $x \prec_{\mathrm{maj}} w_2 \prec_{\mathrm{maj}} u_2 \prec_{\mathrm{maj}} u_3$.
3. **Common-pair tilt theorem in width two and connected width-3/4 extensions (Section 4, Theorem 1.3):** Unconditional common balanced comparison under both uniform and single-bit marked-first tilt laws for every finite nonchain of width two across all $0 < r < 1$ (analytic for $n \ge 17$, exact integer Catalan-band verification of all `13,402,696` bands for $2 \le n \le 16$), disconnected extensions, and connected width-3/4 reverse-minimum regimes ($a \le 13/25$ for 3 reverse minima at $n \ge 707$, $a \le 1/3$ for 4 reverse minima at $n \ge 82$), together with sharp suffix-horizon and 403-point depth-1 fork obstructions.
4. **Period-two bulk closure, unbounded counterexample, Airy confinement, $E \ge 8$, and seven-label cores (Section 6, Theorem 1.4):** Complete unconditional closure of all naturally indexed bounded-band period-two width-four orders on $\mathbb{Z}$ (`3,027` finite tuples in `599` boxes, subsuming unit-translation width-four with $1673/5000 < \Pr(i+1 \prec i) \le 1 - e^{-1}$); a sharp unbounded-band period-two counterexample in fixed-pair limits ($1/(\varphi^2+1) \approx 0.2764 < 1/3$); universal fragmentation-pressure bound ($\sum H_i < 1.63653 N$), Airy-order free four-chain pressure loss $\Theta(\varepsilon^{2/3})$, finite entropy confinement $e(P) < (3.634)^n$, and large-threshold bulk closure in every fixed period $p \ge 1$; finite reduced excess $E \ge 8$ (`590` small-middle deadline tests + `179`-state closed graph); exhaustive certification of all `90,738` seven-label width-four defect cores (`45,369` in each of the $s=2,3$ semiorder backgrounds, minimum two-sided best-pair balance $\in [0.391852, 0.391853)$); and period-three closure through span seven (`4,317` cyclic classes / `12,935` labeled orders) with an explicit `1,226`-digit span frontier.
5. **Exact $3$-semiorder seam cone, closure of four width-four cap families, scan theorems, and wandering-vertex barrier (Section 7, Theorem 1.5):** Exact four-inequality seam cone (volume fraction `0.00034582500`, universal entry time `9`), exclusion of width-$\le 3$ and $\le 2$-maximal caps, unconditional closure of four of seven exhaustive width-four cap families (`XYTT`, `XYT`, `XXYT`, `XYYT`, `145` exact integer dual covers), sharp full-cap Cauchy–Schwarz scan constant $C_{\mathrm{lc}} = 1 + \frac{1}{3(\log 3 - 1)}$, adjacent barycenter gap bound $\Delta_k \le 2^{33}$, branching cover-release floor $h_u > 2^{-35}$, and explicit wandering-vertex constructions proving that local seam and distinguished-vertex comparisons cannot close the remaining three shared-maximum families (`1A`, `3A`, `3B-shared`).

## Repository Layout

- `paper/main.tex` — LaTeX source of the 91-page preprint (compiles cleanly with Tectonic to zero warnings and zero overfull/underfull boxes).
- `paper/main.pdf` — Compiled preprint PDF.
- `paper/references.bib` — Bibliography (30 entries).
- `verification/verify_all.py` — Master pure-standard-library exact-arithmetic verification harness (`0` `ast.Assert` nodes, `0` floating-point or complex literals/calls across all 16 Python scripts; byte-identical under `python3 -W error -I -B` and `python3 -W error -O -I -B`).
- `verification/certs_delayone/` — All 7 compressed exact-rational delay-one Farkas certificate trees (`17,432` leaves).
- `verification/README_HARNESS.md` — Complete verification manifest, SHA-256 checksums, and replay instructions (including the companion `382,523,534`-byte higher-delay archive `branch2-higher-delay-farkas-certs-h5-h11.tar` attached to the release and Zenodo deposit).
- `CITATION.cff`, `.zenodo.json`, `SHA256SUMS.txt`, `LICENSE` — Release metadata, checksums, and licensing.

## Reproducing the Verification and Manuscript

```bash
# 1. Fast exact verification (~1 minute; checks AST + 19 sub-verifiers)
OMP_NUM_THREADS=1 python3 -W error -I -B verification/verify_all.py --fast

# 2. Full exact verification (~8 minutes per mode; checks all 22 suites including
#    all 17,432 delay-one Farkas leaves, Period-2 closure, E >= 8, and 90,738 7-label cores)
OMP_NUM_THREADS=1 python3 -W error -I -B verification/verify_all.py
OMP_NUM_THREADS=1 python3 -W error -O -I -B verification/verify_all.py

# 3. Optional full higher-delay Farkas replay (unpack companion archive to $CERTDIR)
OMP_NUM_THREADS=1 python3 -W error -I -B verification/verify_all.py --branch2-certs-dir "$CERTDIR"

# 4. Compile the preprint
cd paper && tectonic -X compile main.tex
```

## Author Contributions and Use of AI

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, and take responsibility for the content of the paper. An AI assistant (Antigravity) contributed to proof exploration, verification scripting, and manuscript drafting.

## Authors

- **Qian Peng**, corresponding author ([qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)) · ORCID `0009-0009-2486-2485`
- **Peiwei Wu** · ORCID `0009-0008-3096-1669`

## License

- Manuscript (`paper/main.tex`, `paper/main.pdf`, and descriptive text): Creative Commons Attribution 4.0 International (CC BY 4.0).
- Verification scripts and certificate archives: MIT License.
