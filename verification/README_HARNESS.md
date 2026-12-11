# Exact Verification Suite Manifest

All computational claims, finite eliminations, exact-rational Farkas trees, lattice-path enumerations, integer dual covers, transfer-matrix bounds, and algebraic isolating-interval checks in `paper/main.pdf` are verified by standalone exact-arithmetic programs using only the Python standard library (zero `numpy`/`scipy`, zero floating-point or complex literals or calls, and zero `ast.Assert` statements across all 16 Python files) plus one exact integer Node.js verifier for the width-two Catalan-band base.

---

## 1. Master Replay Commands

Run from the repository root:

```bash
# Fast exact replay (~1 min; AST audit + 19 suites)
OMP_NUM_THREADS=1 python3 -W error -I -B verification/verify_all.py --fast

# Full exact replay (~8 min per mode; AST audit + all 22 suites, byte-identical in -I -B and -O -I -B)
OMP_NUM_THREADS=1 python3 -W error -I -B verification/verify_all.py
OMP_NUM_THREADS=1 python3 -W error -O -I -B verification/verify_all.py

# Optional full replay including all 166,135 higher-delay Farkas leaves (after unpacking
# branch2-higher-delay-farkas-certs-h5-h11.tar into $CERTDIR)
OMP_NUM_THREADS=1 python3 -W error -I -B verification/verify_all.py --branch2-certs-dir "$CERTDIR"
```

Full dual-mode replay (`-W error -I -B` vs. `-W error -O -I -B`) produces zero stderr bytes and byte-identical stdout (`SHA-256: b413d7b34ce6f720bb7bd9353f10af49b1415348b7ee9146b7bd8c5463d553a2`).

---

## 2. Standalone Verifier Scripts (All 16 Python Scripts + 1 Exact Integer JS Script)

| File | SHA-256 | Verified Scope |
|---|---|---|
| `verification/verify_all.py` | `d65281048ada7e07fced3403fb011215c400cba9a20a9e7c3b2a3f1fa88c12a7` | Master harness: AST audit across all 16 `.py` files (`0` `ast.Assert`, `0` float/complex) + orchestrated replay of all sub-verifiers. |
| `verification/verify_higher_delay_and_bandwidth.py` | `ccf415c1e5c4f09ee38713b15288f493762d19847b84b80b15f86b4e911e98be` | Exact-DP audits ($406$ posets $n \le 5$), marked obstructions, bandwidth lemmas, and optional replay of all $166{,}135$ higher-delay Farkas leaves ($5 \le h \le 11$). |
| `verification/verify_prefix_and_cone.py` | `a76e484977206079c1cb31c6770987721fceed6594ff82b233af7ef5e62abdec` | Three-head class slacks ($\mathbb{E}_R A < 101/53$), $12$ exterior-prefix boxes ($r_0 > 117/400$), and $3$-semiorder quartic tail ($X+Y < 14/15$). |
| `verification/verify_three_tail_cone.py` | `ccd51bf5d6d1edd26954b043558f58422062afdb8391b253d3512c921a464ec3` | Exact algebraic checker in $\mathbb{Q}[t]/(t^4+3t^3+t^2+t-1)$ for the four-inequality $3$-semiorder seam cone and finite caps. |
| `verification/verify_width2_catalan.js` | `8a7dccc33936f64fb32f067f50c91b7186af1ea8f4ddad8789e628aee76ca083` | Exact integer lattice-path base for Theorem 1.3 (all $13{,}402{,}696$ Catalan ordered bands $2 \le n \le 16$, $13{,}196$ full pair checks, `0` failures). |
| `verification/verify_semiorder_prelim_1.py` | `6ecdbf89235e710eef14aaedc94a8594bce5b1e3de9d9c889f2392e295c9993b` | Early $3$-semiorder seam cuts, outer halfspaces, and finite obstruction fixtures. |
| `verification/verify_semiorder_prelim_2.py` | `76e751f8f0d697455938485509decd3066c0a2613f53f79a3602750f47ebfe95` | Cap inequalities, mark deletion, unit-translation bounds, and radius-five obstructions. |
| `verification/verify_unit_bulk_and_ends.py` | `e1bc65e1aad3a698d92126908677426c38b70fa4ee78421ba485ece739c8110a` | Unit-translation pressure bounds, all $75$ remaining triples, signed cap releases, and initial finite end diagrams. |
| `verification/verify_unit_bulk_triples.py` | `0bf26192757af2fda74392c40da2dc36dde513632ae7ae09c945b91b8386f68d` | Independent exact Perron-Frobenius certifier across all $75$ unit-translation triples ($m < 15$). |
| `verification/verify_period2_and_excess.py` | `60dc3949e671d09273a82f6b0567efe28bc46fce2efed49772b34efb277f3e95` | Bounded-band Period-2 closure ($3{,}027$ tuples in $599$ boxes), $E \ge 8$ ($590$ deadline tests + $179$-state graph), Airy confinement, $90{,}738$ seven-label cores + $960$ larger samples, Period-3 span $7$ ($12{,}935$ orders) + $1{,}226$-digit frontier, and unbounded counterexample checks. |
| `verification/verify_semiorder_caps.py` | `2fe9ad73213d59bb4ebc4d2de5b4be90506470439d66547ea8b0045f56722ea2` | Real-simplex integer dual covers for `XYTT`, `XYT`, `XXYT`, `XYYT` ($145$ covers, $624$ nodes, $176$ leaves, $7$ finite fixtures), $C_{\mathrm{lc}}$ and gap bounds, wandering obstructions, and moving-predecessor sweep. |
| `verification/verify_delayone_analytic_1.py` | `d85f66c2b0128deafc890ad2ef44cd4a52629947a5c40282cec10656871cdb1b` | Delay-one analytic inequalities and the $403$-point depth-1 fork obstruction. |
| `verification/verify_delayone_analytic_2.py` | `5e5e277fe40228970d7e1ae5c3ff2127317d62909ec952534b1ad8a1f80fa5d1` | Analytic elimination of $(2,2)$, exterior tail bounds, and connected three-maxima caps. |
| `verification/verify_delayone_analytic_3.py` | `fa25f2cb0bb61146667c6295c5a99107a35b5ed4c8a71b5424697ad075034981` | Arbitrary-ideal $(2,2)$ gaps, three-reverse-minima through $13/25$, full-word audits across all $8$ ambient models, and Farkas negative controls. |
| `verification/verify_delayone_m3_k1.py` | `3b42f9fecf454a5de1e2a51ff319825cae8c732f3e5142fb25b2e0622e430a96` | Exact $\mathbb{Q}$ replay of `cert_m3_k1.json.gz` ($146$ leaves) plus analytic $p_1 < 4/5$ bound and negative control. |
| `verification/verify_delayone_boxes_base.py` | `9286b0e3b02024592613da3424ffeb12fde5427773a94cc72e95c6d6228d8ed0d` | Exact Farkas replay for head-only singleton profiles (`cert_m2_k3_arm0`, `cert_m2_k3_arm1`, `cert_m3_k2_arm0`) plus exact LP smoke and corruption checks. |
| `verification/verify_delayone_boxes_ext.py` | `93928270f094a04d8d705dbbb25fe7ed8173be4ea2d86bff281f25e9b4ef3600` | Exact Farkas replay for `(3,2)` continuation-present (`128/128` orientations), arbitrary-ideal `(3,1)`, and free Exterior B1. |

---

## 3. Delay-One Exact-Rational Farkas Certificates (`verification/certs_delayone/`, 17,432 Leaves)

| Compressed Certificate | Profile / Scope | Farkas Leaves | Gzip Bytes | Compressed SHA-256 |
|---|---|---:|---:|---|
| `cert_m2_k3_arm0.json.gz` | Head-only `(2, 3)`, arm $= 0$ | 275 | 29,462 | `995715ea4dc822abb26bbfafe9c15a6e407f55d1b462c0cb0f24bce83a620c82` |
| `cert_m2_k3_arm1.json.gz` | Head-only `(2, 3)`, arm $\ge 1$ | 3,241 | 398,004 | `67418c9a208d6572ca41f12b6ce1cbcc9dc8430cd391d28b50ecc70bb3744a62` |
| `cert_m3_k1.json.gz` | Head-only `(3, 1)` | 146 | 2,878 | `d9aeeb68510bc626a76ac90559d4469a6e430a15a8c154d1a6731536cdda6096` |
| `cert_m3_k2_arm0.json.gz` | Head-only `(3, 2)`, arm $= 0$ | 1,838 | 246,342 | `6118059d5c8963644769fb5e09326369dd83a5b8c05d874bd1aa64d0fb37cb67` |
| `cert_m3_k2_arm1_all128.json.gz` | Head-only `(3, 2)`, arm $\ge 1$ (`128/128`) | 10,731 | 1,128,321 | `07c7be49df22c7e4dc1855249e42b9ccc71bce4a0a612ac5931210a14c2cfe9e` |
| `cert_m3_k1_general_ideal.json.gz` | Arbitrary-$I_w$ `(3, 1)`, $z \notin I_w$ | 112 | 10,802 | `7a3ae334508a59fbc3fc8fa97810d062851981f00876780f726cfdcf11032e27` |
| `cert_ext_b1_free.json.gz` | Free Exterior Subcase B1 ($w_1 \parallel x$) | 1,089 | 130,625 | `754b7695466584979154a4af2f45e9c570999ffbd47e7575662df759a89177a4` |
| **Total** | **7 disjoint top-level certificates** | **17,432** | **1,946,434** | All 7 dual-mode verified |

---

## 4. Higher-Delay Exact-Rational Farkas Certificates (Companion Release Archive, 166,135 Leaves)

Because `cert_3max_h10.json.gz` exceeds GitHub's 100 MiB per-file Git blob limit, the seven higher-delay certificates (`382,523,534` compressed bytes total) are archived in `branch2-higher-delay-farkas-certs-h5-h11.tar` (`382,535,680` bytes, SHA-256 `3cdb259a02f8b27bc02572dc77696d7893e0e3e4266b2d73e1203b523e6e4f2b`) attached to both the GitHub Release and the Zenodo deposit:

| Delay $h$ | Archive Member | Analytic Excl. | Farkas Leaves | Compressed Bytes | SHA-256 |
|---:|---|---:|---:|---:|---|
| 5 | `certs_branch2/cert_3max_h5.json.gz` | 1 | 3,412 | 7,703,005 | `c4e0f37ff5aba2ece739580e0f6253aafa8bc96bfc762e5e4d660e6197241ca9` |
| 6 | `certs_branch2/cert_3max_h6.json.gz` | 3 | 4,604 | 7,890,270 | `fb6677e27da70150d088bac79a3c7b06ef2f9aa92962e05c4624049faac1769c` |
| 7 | `certs_branch2/cert_3max_h7.json.gz` | 36 | 6,684 | 11,181,347 | `e46081d2049816a596c4bb00fa76d33f8a1262751833d682b86efeb2c79e4281` |
| 8 | `certs_branch2/cert_3max_h8.json.gz` | 518 | 8,361 | 15,675,759 | `6a4586186508fc48864483f52c3c1d1bc854839d4bb15b5332f140f693cb44bd` |
| 9 | `certs_branch2/cert_3max_h9.json.gz` | 6,404 | 27,206 | 50,462,128 | `3e744cb8ecb44bdbbbc877e34d48d12d12b70f53474a98bc8e91c13f0d0d0b7c` |
| 10 | `certs_branch2/cert_3max_h10.json.gz` | — | 102,971 | 262,756,568 | `2cc1e9156bac15ce87cb0bb6c3513e128d625de98c9e2ceed71e1dda2d0d70f6` |
| 11 | `certs_branch2/cert_3max_h11.json.gz` | — | 12,897 | 26,854,457 | `64530266ccaf3d33541097223258a116e3cff7c2c567c209abb270f279be2625` |
| **Total** | **7 archives** | **6,962** | **166,135** | **382,523,534** | All 7 dual-mode verified |
