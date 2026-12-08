# Unconditional Exact Classical Crossing Numbers of $K_{4,4,7}$ through $K_{4,4,10}$ (The Woodall Bipartite Horizon), General Reversed-Pair Peeling, and Even-Part Horizon Collapse

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24944585.svg)](https://doi.org/10.5281/zenodo.24944585)

> **AI-Provenance & Review Status:** All proofs, Lean 4 formalizations, SAT/LRAT encoders, exact integer dual LP verifiers, zero-float C++17 PSD/branch-and-bound engines, and manuscript text in this archive were generated and audited by AI agents with **zero human peer review yet**. Independent human verification is strongly encouraged.

---

## Main Results

Building on the companion release for $K_{4,4,4} = 60$, $K_{4,4,5} = 92$, and $K_{4,4,6} = 124$ ([`harborth-k444-k446`](https://github.com/schulzee/harborth-k444-k446)), this repository packages six independently audited theorems and their machine-checkable verification suites:

| Theorem | Exact Statement | Verification Artifact |
| :--- | :--- | :--- |
| **Unconditional $K_{4,4,7}$** | $\mathrm{cr}(K_{4,4,7}) = 168 = H(4,4,7)$ | `verifiers/verify_k447_exact_classical_168_unconditional_lrat.py` + `k447_certify_bb.cpp` (`35/35` `lrat-check`, `605,272` B&B proofs) |
| **Unconditional $K_{4,4,8}$** | $\mathrm{cr}(K_{4,4,8}) = 212 = H(4,4,8)$ | `verifiers/verify_k448_exact_classical_212_unconditional.py` (zero new SAT, `17.5s`) |
| **Unconditional $K_{4,4,9}$** | $\mathrm{cr}(K_{4,4,9}) = 268 = H(4,4,9)$ | `verifiers/verify_k449_highF_and_k4410.py` (`168/168` `lrat-check`, `49.2 GB`) + `verify_k449_lowF_exact_int.py` + `k449_certify_bb.cpp` (`15,645` `(F, orbit)` pairs, `6,132,936` exact `__int128` proofs, `0` floats, `0` witnesses) |
| **Unconditional $K_{4,4,10}$** | $\mathrm{cr}(K_{4,4,10}) = 324 = H(4,4,10)$ | Section 1 & Section 4 of `verifiers/verify_k449_highF_and_k4410.py` (zero new SAT, zero B&B, `0.5s`; 2-line 5-subset integer lift `3*C_5 >= 160 => C_5 >= 54 => C_{10} >= 243 >= 241`) |
| **General Reversed-Pair Peeling** | For ALL $l,m \ge 1, n \ge 2$: $c_{uv}(D) = 0 \implies \mathrm{cr}(D) \ge \mathrm{cr}(K_{l,m,n-2}) + H(l,m,n) - H(l,m,n-2)$ | `docs/PROOF_GENERAL_REVERSED_PAIR_PEELING.md` + `lean/GeneralReversedPairPeeling.lean` (Lean 4.33.1, `0 sorryAx`, `0 native_decide`) |
| **Even-Part Horizon Collapse & Barriers** | General join-graph collapse for $2r \ge \max(2, \tau_4(G) - c_0 + 2)$ (halving $K_{4,4,2r}$ to $2r \ge 34$, $K_{4,6,2r}$ to $2r \ge 80$, $K_{6,6,2r}$ to $2r \ge 192$) + **exact 28-rotation rational non-copositivity of Woodall's $D_8 - 6J$**: $\mathbf{y}^T D_8 \mathbf{y} = \frac{461}{77} < 6$ | `docs/PROOF_EVEN_PART_HORIZON_COLLAPSE.md` + `lean/EvenPartHorizonCollapse.lean` (Lean 4.33.1, `12/12` theorems) + `verifiers/verify_even_part_horizon_collapse.py` (`4/4` PASS, `154 ms`) |

All classical bipartite inputs come strictly from peer-reviewed literature: Kleitman (1970) for $\min(a,b) \le 6$ and Woodall (1993) for $\mathrm{cr}(K_{7,7}) = 81$ and $\mathrm{cr}(K_{7,9}) = 144$ (yielding $\mathrm{cr}(K_{8,n}) = Z(8,n)$ through the Woodall horizon $n = 10$). The entire chain makes **zero** use of unrefereed 2026 preprints, **zero** use of `atlas6.json`, and **zero** floating-point trust.

---

## Repository Layout

- `paper/` — Unified manuscript (`harborth_k44n_woodall_horizon.tex` and compiled `harborth_k44n_woodall_horizon.pdf`).
- `docs/` — Individual self-contained proof dossiers for every theorem plus `DRAWING_TO_CNF_REDUCTION_PROOF.md`.
- `lean/` — Pure-kernel Lean 4.33.1 formalizations (`GeneralReversedPairPeeling.lean`, `EvenPartHorizonCollapse.lean`, `lean-toolchain`).
- `verifiers/` — Self-contained Python + C++17 verification scripts (including the imported upstream modules from `harborth-k444-k446` so every script runs out of the box from `verifiers/`).
- `certs/` — Archived exact integer PSD factor (`k449_psd/BintT.bin`, `k449_psd/prow0.bin`) with `computed_M_PSD = 16783032`.
- `logs/` — Complete unbroken verification logs (compiler version, SHA-256 hashes, Stage 0/1/2 exact results, and LRAT summary).
- `SHA256SUMS` — Cryptographic checksums for all shipped files.

---

## Quick Reproduction

### Prerequisites
- Python 3.10+ with `numpy` and `scipy` (HiGHS LP backend, used strictly as an untrusted dual oracle)
- `clang++` (C++17)
- `cadical` and `lrat-check` on `PATH` (for full SAT/LRAT replay and `compute_all_a` calibration)
- Lean `v4.33.1` with Mathlib (for kernel-checking `lean/*.lean`)

### Commands

```bash
# 1. Exact rational/integer Even-Part Horizon Collapse & 461/77 < 6 Woodall D_8 barrier (~0.2s)
python3 -B -O -W error verifiers/verify_even_part_horizon_collapse.py

# 2. Unconditional K_{4,4,7} = 168 (35/35 lrat-check + 605,272 B&B proofs, ~5 min)
OMP_NUM_THREADS=1 python3 -B -O verifiers/verify_k447_exact_classical_168_unconditional_lrat.py

# 3. Unconditional K_{4,4,8} = 212 (zero new SAT, ~20s)
OMP_NUM_THREADS=1 python3 -B -O verifiers/verify_k448_exact_classical_212_unconditional.py --jobs 6

# 4. Unconditional K_{4,4,9} high-F (F >= 9) + K_{4,4,10} = 324:
#    Fast dry-run of Sec 1, Sec 2 soundness, Sec 3 exact duals, Sec 4 K_{4,4,10} (~10s, no SAT binaries needed):
OMP_NUM_THREADS=1 python3 -B -O verifiers/verify_k449_highF_and_k4410.py --skip-lrat
#    Full 168/168 lrat-check certification (~19 min on 6 cores):
OMP_NUM_THREADS=1 python3 -B -O verifiers/verify_k449_highF_and_k4410.py --jobs 6

# 5. Unconditional K_{4,4,9} low-F (F = 0..8, all 15,645 (F,orbit) pairs, exact __int128, ~12-16 min):
#    Using the archived verified PSD factor (re-verified exhaustively over all 12,703,320 pairs in __int128):
OMP_NUM_THREADS=1 python3 -B -O verifiers/verify_k449_lowF_exact_int.py --jobs 6 --tri-mode tm8 --psd-dir certs/k449_psd
#    Or generating the PSD factor from scratch:
OMP_NUM_THREADS=1 python3 -B -O verifiers/verify_k449_lowF_exact_int.py --jobs 6 --tri-mode tm8

# 6. Verify checksums
shasum -a 256 -c SHA256SUMS
```

---

## License

- Code, Lean 4 formalizations, and verification artifacts: **MIT License** (see `LICENSE`).
- Manuscript (`paper/`) and proof documentation (`docs/`): **CC BY 4.0** (see `LICENSE`).
