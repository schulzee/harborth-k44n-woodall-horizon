# Unconditional Exact Classical Crossing Number of $K_{4,4,8}$

**Theorem.** *The classical topological crossing number of the complete tripartite graph $K_{4,4,8}$ on the sphere $S^2$ equals Harborth's conjectured value:*
$$\operatorname{cr}(K_{4,4,8}) \;=\; 212 \;=\; H(4,4,8).$$

**Context:** The proof uses the classical exact value $\operatorname{cr}(K_{8,8}) = Z(8,8) = 144$ (from Woodall 1993 via $\operatorname{cr}(K_{7,7}) = 81 \implies \operatorname{cr}(K_{7,8}) = 108 \implies \operatorname{cr}(K_{8,8}) = 144$; note that Woodall's $\operatorname{cr}(K_{7,9}) = 144$ further yields $\operatorname{cr}(K_{8,9}) = 192$ and $\operatorname{cr}(K_{8,10}) = 240$, so $K_{4,4,8}$ is not the final Woodall horizon).

**Status & Epistemic Notice:** `PROVED` **`[1-ref]`** (Astra 6.2 Audit [`REFEREE_K448_EXACT_212_UNCONDITIONAL_ASTRA.md`](REFEREE_K448_EXACT_212_UNCONDITIONAL_ASTRA.md): `ACCEPT WITH MINOR REPAIRS`; the single prose repair correcting the Woodall horizon wording has been applied). Generated and verified with AI assistance; zero human peer review yet. Independent human verification is encouraged.  
**Zero-`[SS]` / Zero-`atlas6` / Zero-New-SAT / Zero-Float Proof Chain:** Requires **zero** new SAT calls beyond `#127` (`verify_k447_exact_classical_168_unconditional_lrat.py`), **zero** unrefereed 2026 preprints, **zero** `atlas6.json`, and **zero** floating-point trust.

**Standalone End-to-End Verifier:**
- [`neon/harborth/scripts/verify_k448_exact_classical_212_unconditional.py`](scripts/verify_k448_exact_classical_212_unconditional.py)
- Depends on [`verify_k447_exact_classical_168_unconditional_lrat.py`](scripts/verify_k447_exact_classical_168_unconditional_lrat.py) and [`k447_certify_bb.cpp`](scripts/k447_certify_bb.cpp).

---

## 1. Dependencies

1. **Classical Published Literature:**
   - **Kleitman (1970):** $\operatorname{cr}(K_{4,4}) = 4$ and $\operatorname{cr}(K_{k,8}) = Z(k,8) = 12, 24, 48, 72$ for $k = 3, 4, 5, 6$.
   - **Woodall (1993):** $\operatorname{cr}(K_{7,7}) = 81$, whence exact 1-vertex-deletion averaging yields $\operatorname{cr}(K_{7,8}) \ge \lceil \frac{8}{6}\cdot 81 \rceil = 108 = Z(7,8)$ and $\operatorname{cr}(K_{8,8}) \ge \lceil \frac{8}{6}\cdot 108 \rceil = 144 = Z(8,8)$, plus Woodall's cyclic-rotation distance lower bound $c_{uv}(D) \ge d_{\mathrm{Woodall}}(\pi_u, \pi_v)$ on $K_{2,8}$.
2. **Upstream Unconditional Results (`neon/harborth/` — imported, not re-verified by the $K_{4,4,8}$ script):**
   - **Drawing-to-CNF Reduction (`release_k444_k446/docs/DRAWING_TO_CNF_REDUCTION_PROOF.md`):** $C_4$ single-crossing lemma (yielding exact crossing counts on $K_{2,2}$ and $w_2 = 0$ in every good spherical drawing) and Lemma `J1`.
   - **`#47`/`#61`/`#79`/`#107`/`#111` (`[1-ref]` LRAT-verified):** $C_8$ slot-topology scan + `#45` copositivity, $\Phi_{\mathrm{free}}$, $\mathrm{min\_cr\_S}[0..16]$, $\operatorname{cr}(K_{1,4,4}) \ge 12$ ($w_i \le \min(8, F)$), $\operatorname{cr}(K_{4,4,4}) = 60$, $\operatorname{cr}(K_{4,4,5}) = 92$ (including `verify_k445_f6_lrat.py`), $\operatorname{cr}(K_{4,4,6}) = 124$, `WMAX_CAP_BY_W1[4..9]`, and `K344_SPECS_BY_W1[4..9]`.
   - **`#124` (`[1-ref]` + Lean 4.33.1):** General Reversed-Pair Peeling Theorem (algebraic identities and cycle inequality in Lean 4.33.1; geometric lune/disjointness premises proved in prose).
   - **`#127` (`[1-ref]` `PROOF_K447_EXACT_168_UNCONDITIONAL.md`, Astra audit `REFEREE_K447_EXACT_168_UNCONDITIONAL_ASTRA.md`):** Unconditional $\operatorname{cr}(K_{4,4,7}) = 168$, the five `35/35` `lrat-check`-verified uncoupled $K_{3,4,4}$ triple bounds (`TRI_UNC_MAP`), and Section 4's certified uncoupled bound $W_7 - E_7 \le 9$ for every 7-subset with $c_{ij} \ge 1$.

---

## 2. Upper Bound & Algebraic Reductions ($F \le 6$ and $F \ge 10$)

### 2.1 Explicit Upper Bound $\operatorname{cr}(K_{4,4,8}) \le 212$
Section 1 of the standalone verifier constructs an explicit 16-vertex 3D integer spherical geodesic embedding of $K_{4,4,8}$ on $S^2$ ($A$ near $(\pm M,0,0)$, $B$ near $(0,\pm M,0)$, $C$ split 4+4 near $(0,0,\pm M)$ with $M = 10^5$) and checks in pure integer arithmetic that all $\binom{16}{3} = 560$ vertex triples are strictly non-coplanar and all 80 edges intersect cleanly in **exactly 212 strictly distinct rays**.

### 2.2 Decomposition and Reversed-Pair Peeling ($c_{ij} \ge 1$)
Let $D$ be any good drawing of $K_{4,4,8}$ on $S^2$ with $\operatorname{cr}(D) \le 211$. Write $X_{AB} = 4 + F$ ($F \ge 0$), $m_i = 8 - w_i$ ($w_0 \ge \dots \ge w_7$, $w_i \le \min(8, F)$), $W_8 = \sum_{i=0}^7 w_i$, and $C_8 = \sum_{0 \le i < j \le 7} c_{ij} = 144 + E_8$ ($E_8 \ge 0$ by Woodall's $\operatorname{cr}(K_{8,8}) = 144$). Then:
$$\operatorname{cr}(D) \;=\; (4 + F) + (64 - W_8) + (144 + E_8) \;=\; 212 + F - W_8 + E_8 \;\le\; 211 \;\Longleftrightarrow\; E_8 \;\le\; W_8 - F - 1.$$
By `#124` (General Reversed-Pair Peeling) at $(l, m, n) = (4, 4, 8)$, if $c_{ij}(D) = 0$ then
$$\operatorname{cr}(D) \;\ge\; \operatorname{cr}(K_{4,4,6}) + (8 - 2)\,z(8) + 4\,z(4) + 4\,z(4) \;=\; 124 + 72 + 16 \;=\; 212,$$
contradicting $\operatorname{cr}(D) \le 211$. Hence $c_{ij}(D) \ge 1$ for every $0 \le i < j \le 7$.

### 2.3 Four-Line Algebraic Closure of All $F \in \{0,\dots,6\}$
Every 7-subset $S_7 \subset C$ induces a $K_{4,4,7}$ subdrawing with $\operatorname{cr} \ge 168$ (`#127`), so $C(S_7) \ge 108 + W(S_7) - F$. Summing over all 8 subsets $S_7$ (each edge of $K_8$ appears in 6 subsets):
$$6(144 + E_8) \;=\; 6 C_8 \;=\; \sum_{S_7} C(S_7) \;\ge\; 8 \cdot 108 + \sum_{i=0}^7 (W_8 - w_i - F) \;=\; 864 + 7 W_8 - 8 F \;\implies\; 6 E_8 \;\ge\; 7 W_8 - 8 F.$$
Combining with $6 E_8 \le 6 W_8 - 6 F - 6$ yields $W_8 \le 2 F - 6$. Since $E_8 \ge 0$ also forces $W_8 \ge F + 1$, we obtain
$$F + 1 \;\le\; W_8 \;\le\; 2 F - 6 \;\implies\; F \;\ge\; 7.$$
Thus **all $F \in \{0, 1, 2, 3, 4, 5, 6\}$ are closed unconditionally**.

### 2.4 Four-Line Algebraic Closure of All $F \ge 10$
Under the counterexample hypothesis $\operatorname{cr}(D) \le 211$, Section 2.2 already gives $c_{ij}(D) \ge 1$ for every pair $i \ne j$ in $C$. Hence every 7-subset $S_7 \subset C$ also satisfies $c_{ij} \ge 1$ on all pairs, so `#127` Section 4's certified pure-integer dual bound $W(S_7) - E(S_7) \le 9$ applies directly to every 7-subset $S_7 \subset C$, giving $C(S_7) \ge 108 + W(S_7) - 9$. Summing over all 8 subsets $S_7$:
$$6(144 + E_8) \;=\; 6 C_8 \;\ge\; 8 \cdot 108 + \sum_{i=0}^7 (W_8 - w_i - 9) \;=\; 864 + 7 W_8 - 72 \;\implies\; 6 E_8 \;\ge\; 7 W_8 - 72.$$
Combining with $6 E_8 \le 6 W_8 - 6 F - 6$ yields $W_8 \le 66 - 6 F$. Since $W_8 \ge F + 1$, we obtain
$$F + 1 \;\le\; 66 - 6 F \;\implies\; 7 F \;\le\; 65 \;\implies\; F \;\le\; 9.$$
Thus **all $F \ge 10$ are closed unconditionally**.

---

## 3. Lossless Exact-Integer $K_8$ LP Reduction ($F \in \{7, 8, 9\}$) and Star-Level B&B Closure

For $F \in \{7, 8, 9\}$, every surviving non-increasing 8-tuple satisfies $F + 1 \le W_8 \le \min(2F - 6, 66 - 6F)$ and $w_0 \le F$, which directly forces
$$w_7 \;=\; W_8 - (w_0 + \dots + w_6) \;\ge\; F + 1 - 7 w_0 \;\ge\; 1 - 6 w_0 \;>\; -6 w_0,$$
so restricting to $w_7 \ge -6 w_0$ excludes zero candidate tuples. Section 3 of the standalone verifier certifies in exact pure-integer dual arithmetic:
- **$F = 9$:** `0` surviving 8-tuples (**CLOSED**).
- **$F = 7$:** Unique surviving 8-tuple $(1,1,1,1,1,1,1,1)$ ($W_8 = 8$, $\operatorname{req} = 145$).
- **$F = 8$:** Only two surviving 8-tuples: $(2,1,1,1,1,1,1,1)$ ($W_8 = 9$, $\operatorname{req} = 145$) and $(2,2,1,1,1,1,1,1)$ ($W_8 = 10$, $\operatorname{req} = 146$).

By the upstream $C_4$ single-crossing lemma, every good spherical drawing already has $w_2 = 0$ ($w_1 = 4 + F$). Section 4 closes all three remaining tuples across every canonical orbit of $w_1 = 4 + F$ — and as a harmless defensive check, also across all $w_2 \ge 1$ branches with $w_1 + 2w_2 = 4 + F$ — using `k447_certify_bb.cpp` (which proves no drawing-compatible crossing vector satisfying all supplied pairwise and suffix bounds has total below `req`):
- **$F = 7$ ($w_1 \in \{5, 7, 9, 11\}$, `4,072` orbits):** Every orbit certifies $(1^7) \implies C_7 \ge 109$ (`0` witnesses), whence $6 C_8 \ge 8 \cdot 109 = 872 \implies C_8 \ge \lceil 872 / 6 \rceil = 146 > 145$.
- **$F = 8$ ($w_1 = 4$ trivial since $w_i \le 0$; $w_1 \in \{6, 8, 10, 12\}$, `8,675` orbits):** Every orbit certifies $(2, 1^6) \implies C_7 \ge 109$ and $(2, 2, 1^5) \implies C_7 \ge 110$ (`0` witnesses), whence:
  - on $(2, 1^7)$: $6 C_8 \ge 7 \cdot 109 + 108 = 871 \implies C_8 \ge \lceil 871 / 6 \rceil = 146 > 145$;
  - on $(2, 2, 1^6)$: $6 C_8 \ge 6 \cdot 110 + 2 \cdot 109 = 878 \implies C_8 \ge \lceil 878 / 6 \rceil = 147 > 146$.

Hence $\operatorname{cr}(K_{4,4,8}) = 212 = H(4,4,8)$. $\square$

---

## 4. End-to-End Verification Log

Executed cleanly in a single unbroken run (`exit 0`, **`17.5s`** wall clock on 14 cores):

```text
OMP_NUM_THREADS=1 tools/venv/bin/python -B -O neon/harborth/scripts/verify_k448_exact_classical_212_unconditional.py --jobs 14

=== Section 1: Exact 3D Integer Spherical Geodesic Witness cr(K_{4,4,8}) <= 212 ===
  [PASS] Explicit 3D integer spherical geodesic K_{4,4,8}: cr == 212 (560 triples, 2408 disjoint pairs, 212 distinct rays, 4 ms)
=== Section 2: Woodall Z(8,8)=144, Reversed-Pair Peeling, & Algebraic Closure of F<=6, F>=10 ===
  [PASS] 2A Woodall (1993): Z(7,7)=81 => Z(7,8)=108 => Z(8,8)=144
  [PASS] 2B Reversed-Pair Peeling (#124): cr(K_{4,4,6})=124 + 6*12 + 8 + 8 == 212 => c_{ij} >= 1
  [PASS] 2C 8-fold K_{4,4,7}=168 averaging: F+1 <= W_8 <= 2F-6 => ALL F in {0..6} CLOSED!
  [PASS] 2D 8-fold uncoupled K_{4,4,7} dual (max_gap=9): F+1 <= W_8 <= 66-6F => ALL F >= 10 CLOSED!
=== Section 3: 100% Lossless Exact-Integer Dual K_8 LP for F in {7, 8, 9} ===
  [PASS] F=7 (W_8 in [8..8], checked=24699, int_duals=1): 1 surviving 8-tuples -> [(1, 1, 1, 1, 1, 1, 1, 1)]
  [PASS] F=8 (W_8 in [9..10], checked=96805, int_duals=12): 2 surviving 8-tuples -> [(2, 2, 1, 1, 1, 1, 1, 1), (2, 1, 1, 1, 1, 1, 1, 1)]
  [PASS] F=9 (W_8 in [10..12], checked=125304, int_duals=78): 0 surviving 8-tuples -> []
  [PASS] Section 3 complete: F=9 CLOSED; ONLY 3 8-tuples survive across ALL F >= 0 (844 ms)
=== Section 4: Exact Integer Star-Level Rotation B&B Closure of F = 7 and F = 8 (ALL w_2 >= 0) ===
  [PASS] F=7, w1= 5 (w2=3): orbs=   5/   5, proved=    5/    5, wits=0, nodes=        5, wall=1.13s
  [PASS] F=7, w1= 7 (w2=2): orbs=  83/  83, proved=   83/   83, wits=0, nodes=       78, wall=1.00s
  [PASS] F=7, w1= 9 (w2=1): orbs= 582/ 582, proved=  582/  582, wits=0, nodes=  8315857, wall=1.48s
  [PASS] F=7, w1=11 (w2=0): orbs=3402/3402, proved= 3402/ 3402, wits=0, nodes= 19322819, wall=3.04s
  [PASS] F=8, w1= 4 (w2=4): 5 orbits closed trivially (w_i <= 0 => W_8 <= 0)
  [PASS] F=8, w1= 6 (w2=3): orbs=  29/  29, proved=   58/   58, wits=0, nodes=       38, wall=0.90s
  [PASS] F=8, w1= 8 (w2=2): orbs= 241/ 241, proved=  482/  482, wits=0, nodes=      268, wall=1.14s
  [PASS] F=8, w1=10 (w2=1): orbs=1541/1541, proved= 3082/ 3082, wits=0, nodes= 11118763, wall=1.91s
  [PASS] F=8, w1=12 (w2=0): orbs=6864/6864, proved=13728/13728, wits=0, nodes= 18396367, wall=5.11s
  [PASS] Section 4 complete: ALL F=7 and F=8 regimes CLOSED (orbs=12747, queries=21422, nodes=57154195, wall=16.61s)

====================================================================================
ALL SECTIONS PASSED: UNCONDITIONAL PROOF OF cr(K_{4,4,8}) = 212 = H(4,4,8) VERIFIED END-TO-END (17.5s)!
====================================================================================
```

