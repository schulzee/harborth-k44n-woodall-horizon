# Unconditional Exact Classical Crossing Number of $K_{4,4,7}$

**Theorem.** *The classical topological crossing number of the complete tripartite graph $K_{4,4,7}$ on the sphere $S^2$ equals Harborth's conjectured value:*
$$\operatorname{cr}(K_{4,4,7}) \;=\; 168 \;=\; H(4,4,7).$$

**Status & Epistemic Notice:** `PROVED` **`[1-ref]`** (Astra 6.2 Audit [`REFEREE_K447_EXACT_168_UNCONDITIONAL_ASTRA.md`](REFEREE_K447_EXACT_168_UNCONDITIONAL_ASTRA.md): `ACCEPT WITH MINOR REPAIRS`; all 6 required repairs applied and re-verified). Generated and verified with AI assistance; zero human peer review yet. Independent human verification is encouraged.  
**Zero-`[SS]` / Zero-`atlas6` / Zero-Float Proof Chain:** Uses **zero** unrefereed 2026 preprints (zero `[SS]`), **zero** `atlas6.json` dependencies, **zero** 7-apex SAT calls, and **zero** floating-point assumptions (HiGHS is used strictly as an untrusted dual hint oracle; every LP lower bound is certified in exact Python `int` arithmetic, every new SAT deduction is verified by `lrat-check`, and every star-level branch-and-bound proof executes in 100% exact integer C++ arithmetic). Note that the standalone verifier verifies all new $K_{4,4,7}$ proof obligations and imports the upstream `[1-ref]` tables/results listed in Section 1 without re-running their separate verifier suites.

**Standalone End-to-End Verifier:**
- [`neon/harborth/scripts/verify_k447_exact_classical_168_unconditional_lrat.py`](scripts/verify_k447_exact_classical_168_unconditional_lrat.py)
- [`neon/harborth/scripts/k447_certify_bb.cpp`](scripts/k447_certify_bb.cpp)

---

## 1. Complete Dependency Inventory

Every upstream input used in this proof is either classical published literature or already unconditionally LRAT-certified / Lean-verified inside `neon/harborth/`:

1. **Classical Literature:**
   - **Kleitman (1970):** $\operatorname{cr}(K_{3,3}) = 1$, $\operatorname{cr}(K_{4,4}) = 4$, and $\operatorname{cr}(K_{k,8}) = Z(k,8) = 12, 24, 48, 72$ for $k = 3, 4, 5, 6$.
   - **Woodall (1993):** $\operatorname{cr}(K_{7,8}) = Z(7,8) = 108$, together with the exact cyclic-rotation distance lower bound on $K_{2,8}$: for any good drawing of $K_{2,8}$ whose two degree-8 apices $u, v$ have cyclic rotations $\pi_u, \pi_v \in Z_8 := S_8 / C_8$, the number of crossings between their incident stars satisfies
     $$c_{uv}(D) \;\ge\; d_{\mathrm{Woodall}}(\pi_u, \pi_v),$$
     where $d_{\mathrm{Woodall}}(\pi_u, \pi_v)$ is the graph distance in the adjacent-transposition Cayley graph of cyclic permutations $Z_8$ between $\pi_u$ and the mirror reversal $\pi_v^{-1}$ ($0 \le d_{\mathrm{Woodall}} \le 12$, with $d_{\mathrm{Woodall}}(\pi, \pi) = 12$ and $d_{\mathrm{Woodall}}(\pi, \pi^{-1}) = 0$).
2. **Upstream `[1-ref]` Unconditional LRAT & Pure-Math Results (`neon/harborth/release_k444_k446/` & `ADVANCES.md` — imported, not re-verified by the $K_{4,4,7}$ script):**
   - **Drawing-to-CNF Reduction (`release_k444_k446/docs/DRAWING_TO_CNF_REDUCTION_PROOF.md`):** Establishes the $C_4$ single-crossing lemma (every $K_{2,2}$ in a good spherical drawing has at most one crossing, hence exact crossing count equals mod-2 parity and $w_2 = 0$) and Lemma `J1`, justifying exact crossing-count pinning in the pure `s2-j1` SAT encodings.
   - **`#47` / `#79` (`verify_upstream_zero_atlas6_lrat.py`, Secs 1–3, 188/188 LRAT + `C_8` slot-topology scan):**
     - $\operatorname{cr}(K_{1,4,4}) \ge 12$, implying $w_i := 8 - m_i \le F := X_{AB} - 4$ for every apex $i \in C$ (and trivially $w_i \le 8$ since $m_i \ge 0$).
     - Uncoupled ($X_{AB}$-free) $K_{2,4,4}$ curve $\Phi_{\mathrm{free}}(0..12) = [0, 0, 0, 1, 2, 3, 4, 5, 7, 10, 11, 13, 16]$, meaning $w_i + w_j > \Phi_{\mathrm{free}}(e) \implies c_{ij} \ge e + 1$.
     - Coupled $K_{2,4,4}$ curves $\Phi_{j_1}[F](0..12)$ for $F = X_{AB} - 4 \in \{0,\dots,6\}$ (valid for all good drawings with $X_{AB} \le 4 + F$).
   - **`#61` (`verify_upstream_zero_atlas6_lrat.py`, Sec 4, 28/28 LRAT + `#45` copositivity $S_3$ reduction):**
     - $\operatorname{cr}(K_{4,4,4}) = 60$, uncoupled $K_{4,4,4}$ floor table $\mathrm{min\_cr\_S}[0..16] = [24,25,25,25,26,27,30,30,32,32,32,33,35,35,36,36,36]$, and quadratic tail $24 + \max(17, \lceil 3 W^2 / 64 \rceil)$ for $W \ge 17$.
   - **`#111` (`verify_k445_exact_classical_92_unconditional_lrat.py` + `verify_k445_f6_lrat.py`):** $\operatorname{cr}(K_{4,4,5}) = 92$.
   - **`#107` (`verify_k446_exact_classical_124_unconditional_lrat.py`):** $\operatorname{cr}(K_{4,4,6}) = 124$, together with the 945-orbit pure `s2-j1` LRAT-certified core-orbit bounds `WMAX_CAP_BY_W1[4..9] = {4:0, 5:1, 6:2, 7:3, 8:4, 9:4}` and `K344_SPECS_BY_W1[4..9]`.
   - **`#124` (`PROOF_GENERAL_REVERSED_PAIR_PEELING.md` + Lean 4.33.1 `GeneralReversedPairPeeling.lean`):** General Reversed-Pair Peeling Theorem for all $K_{l,m,n}$ (algebraic identities and cycle-lune inequality formalized in Lean 4.33.1; geometric lune/disjointness crossing decomposition and Kleitman base proved in prose).

---

## 2. Decomposition & Upper Bound

### 2.1 Explicit Upper Bound $\operatorname{cr}(K_{4,4,7}) \le 168$
Section 1 of the standalone verifier constructs an explicit 15-vertex 3D integer spherical geodesic embedding of $K_{4,4,7}$ on $S^2$ (with $M = 10^5$, $A$ near $(\pm M, 0, 0)$, $B$ near $(0, \pm M, 0)$, and $C$ split 4+3 near $(0, 0, \pm M)$). Using exact integer determinants and cross products (zero floating point), it verifies:
- All $\binom{15}{3} = 455$ vertex triples are strictly non-coplanar ($\det \ne 0$), guaranteeing all 72 geodesic edges have length strictly less than $\pi$ and no vertex lies on a non-incident arc.
- All 1,920 disjoint edge pairs intersect cleanly in **exactly 168 strictly distinct rays** (no triple crossings).

Hence $\operatorname{cr}(K_{4,4,7}) \le 168$.

### 2.2 Standard Crossing Partition and Reversed-Pair Peeling ($c_{ij} \ge 1$)
Let $D$ be any good drawing of $K_{4,4,7}$ on $S^2$ with tripartition $(A, B, C)$, $|A|=|B|=4$, $|C|=7$, and assume for contradiction that $\operatorname{cr}(D) \le 167$.

Partition the crossings of $D$ into three disjoint sectors:
$$\operatorname{cr}(D) \;=\; X_{AB} + \sum_{i=0}^{6} m_i + C_7,$$
where $X_{AB} := \operatorname{cr}(D|_{A \cup B}) \ge 4$ (Kleitman), $m_i$ is the number of crossings between edges of the star $S_i$ ($i \in C$) and $E(A, B)$, and $C_7 := \sum_{0 \le i < j \le 6} c_{ij} \ge Z(7, 8) = 108$ (Woodall). Writing $F := X_{AB} - 4 \ge 0$, $w_i := 8 - m_i \le \min(8, F)$ (sorted $w_0 \ge w_1 \ge \dots \ge w_6$), $W_7 := \sum_{i=0}^6 w_i$, and $E_7 := C_7 - 108 \ge 0$, we have:
$$\operatorname{cr}(D) \;=\; (4 + F) + (56 - W_7) + (108 + E_7) \;=\; 168 + F - (W_7 - E_7).$$
Thus $\operatorname{cr}(D) \le 167$ is equivalent to:
$$W_7 - E_7 \;\ge\; F + 1 \quad\Longleftrightarrow\quad C_7 \;\le\; 107 + W_7 - F \quad(\text{i.e., } C_7 < \operatorname{req} := 108 + W_7 - F).$$

**Lemma 2.1 ($c_{ij} \ge 1$ for all $i \ne j$).** *Every pair of distinct vertices $i, j \in C$ satisfies $c_{ij}(D) \ge 1$.*  
*Proof.* By `#124` (General Reversed-Pair Peeling Theorem) at $(l, m, n) = (4, 4, 7)$, if $c_{ij}(D) = 0$ then
$$\operatorname{cr}(D) \;\ge\; \operatorname{cr}(K_{4,4,5}) + (7 - 2)\,z(8) + 4\,z(4) + 4\,z(4) \;=\; 92 + 5 \cdot 12 + 8 + 8 \;=\; 168,$$
contradicting $\operatorname{cr}(D) \le 167$. $\square$

---

## 3. Five New Uncoupled ($X_{AB}$-Free) $K_{3,4,4}$ Bounds (`35/35` `lrat-check`)

In Section 2 of the standalone verifier, we establish five **completely uncoupled** (valid for every $F \ge 0$ and every $K_{4,4}$ core) triple crossing lower bounds on $K_{3,4,4}$:

| Apex weight condition $(w_a, w_b, w_c) \ge$ | Forced exact pairwise counts (via $\Phi_{\mathrm{free}}$) | Proved bound on $C_3 = c_{ab}+c_{ac}+c_{bc}$ | Verification |
| :--- | :--- | :--- | :--- |
| $(1, 1, 1)$ | $(4, 4, 4)$ | $C_3 \ge 13$ | 7/7 color-swap+dihedral $(4,4)$ necklaces, pure `s2-j1` + `lrat-check` |
| $(2, 1, 1)$ | $(5, 5, 4)$ | $C_3 \ge 15$ | 7/7 necklaces, pure `s2-j1` + `lrat-check` |
| $(2, 2, 1)$ | $(5, 5, 6)$ | $C_3 \ge 17$ | 7/7 necklaces, pure `s2-j1` + `lrat-check` |
| $(2, 2, 2)$ | $(6, 6, 6)$ | $C_3 \ge 19$ | 7/7 necklaces, pure `s2-j1` + `lrat-check` |
| $(3, 1, 1)$ | $(6, 6, 4)$ | $C_3 \ge 17$ | 7/7 necklaces, pure `s2-j1` + `lrat-check` |

**Soundness of exact pair pinning & symmetry breaking:**
- By upstream LRAT-verified $\Phi_{\mathrm{free}} = [0, 0, 0, 1, 2, 3, 4, 5, \dots]$, the pairwise crossing numbers in each row satisfy $c_{uv} \ge \Phi_{\mathrm{free}}^{-1}(w_u + w_v)$, whose sum already equals the target ceiling $C_3 \le \mathrm{lb} - 1$. Hence $C_3 \le \mathrm{lb} - 1$ forces exact equality on all three pairs.
- For symmetric triples $(1,1,1)$ and $(2,2,2)$, pinning $v_0$ to the minimum-alternation $(4,4)$-necklace (mod color swap and dihedral action) with $v_1 \le_{\mathrm{lex}} v_2$ is WLOG. For asymmetric triples $(2,1,1)$, $(2,2,1)$, $(3,1,1)$, $v_0$ is assigned the unique weight with `min_alt = 0`, while $v_1, v_2$ carry identical weight caps and identical pairwise crossing counts to $v_0$, making $v_1 \le_{\mathrm{lex}} v_2$ and all color-swap/dihedral symmetries on $v_0$'s necklace 100% sound.

---

## 4. Exact Uncoupled Closure of All $F \ge 9$ Under $\operatorname{cr}(D) \le 167$ (Lossless Pure-Integer Duals)

Under the counterexample hypothesis $\operatorname{cr}(D) \le 167$ (which supplies $c_{ij}(D) \ge 1$ via Lemma 2.1), Section 4 of the standalone verifier certifies that for **every** non-increasing integer 7-tuple $w_0 \ge w_1 \ge \dots \ge w_6$ with $w_0 \le 8$:
$$W_7 - E_7 \;\le\; 9.$$
(The printed maximum certified gap `9` at `(2,2,2,2,2,1,-1)` is an upper bound on the LP dual certificates, not a claim of an attainable drawing; only the certified inequality $W_7 - E_7 \le 9$ is used.)

**Direct losslessness of $w_6 \ge -5 w_0$:** Any candidate tuple with $W_7 \ge 10$ and $w_0 \le 8$ automatically satisfies
$$w_6 \;=\; W_7 - (w_0 + \dots + w_5) \;\ge\; 10 - 6 w_0 \;>\; -5 w_0,$$
and similarly every low-$F$ candidate with $W_7 \ge F + 1$ and $w_0 \le F$ satisfies $w_6 \ge F + 1 - 6 w_0 \ge 1 - 5 w_0 > -5 w_0$. Thus restricting to $w_6 \ge -5 w_0$ excludes **zero** candidate tuples in either Section 4 or Section 5.

Every tuple surviving the trivial exact-integer pairwise and 4-subset average prunes is certified by an explicit non-negative integer dual certificate $(D_{\mathrm{eff}}, Y_r \ge 0, Z_e \ge 0)$ satisfying $\sum_{r : e \in S_r} Y_r + Z_e = D_{\mathrm{eff}}$ for every edge $e \in E(K_7)$, proving
$$C_7 \;\ge\; \left\lceil \frac{\sum_r Y_r b_r + \sum_e Z_e L_e}{D_{\mathrm{eff}}} \right\rceil \;\ge\; 108 + W_7 - 9$$
in pure Python `int` arithmetic. Consequently, every good drawing with $F \ge 9$ satisfies $\operatorname{cr}(D) \ge 168 + F - 9 \ge 168$.

---

## 5. Exact Star-Level Rotation B&B Closure of All $F \in \{0..8\}$

For $F = X_{AB} - 4 \in \{0..8\}$, the $K_{4,4}$ subdrawing $D|_{A \cup B}$ has total crossings $X_{AB} = w_1 + 2 w_2 = 4 + F$, where $w_1 = \operatorname{popcount}(x_{\mathrm{mask}})$. By the upstream $C_4$ single-crossing lemma (`DRAWING_TO_CNF_REDUCTION_PROOF.md`), every good spherical drawing already satisfies $w_2 = 0$ (hence $w_1 = 4 + F$). As a harmless defensive check, Section 5 also runs all $(F, w_1, w_2)$ branches with $w_2 \ge 1$ and $w_1 + 2w_2 = 4 + F$ (note that these defensive branches do not extend soundness to non-good drawings).

### 5.1 Exhaustive $\mathbb{F}_2$-Parity Orbit Classification ($w_1 = 4..12$)
Section 3B of the verifier classifies all $6^8 = 1{,}679{,}616$ rotation systems of $K_{4,4}$ into 875 orbits under $((S_4 \times S_4) \rtimes C_2) \times C_2$ (order 2,304, verified by exact orbit-stabilizer sum), solves the 64 $\mathbb{F}_2$ parity equations (rank 27, nullity 9, 512 solutions per rotation orbit; zero solutions with $w_1 \le 3$), and deduplicates all $w_1 \in \{4..12\}$ into exactly
$$[5,\; 5,\; 29,\; 83,\; 241,\; 582,\; 1541,\; 3402,\; 6864] \quad (\text{total } 12{,}752)$$
canonical $(r_A, r_B, x_{\mathrm{mask}})$ orbits (with exact raw-count partition checks).

### 5.2 Exact Single-Apex Star-Rotation Cost $a_{(r_A, r_B, x_{\mathrm{mask}})}(\pi)$
Fix a mod-2 core orbit $(r_A, r_B, x_{\mathrm{mask}})$ and any apex $v \in C$ with star cyclic rotation $\pi \in Z_8$.
- For each $a \in A$, the edge $va$ inserts into one of 4 cyclic gaps $s_a \in \{0,1,2,3\}$ of $r_A(a)$, fixing the 6 cyclic orientations of $(v, b_1, b_2)$ around $a$; similarly $s_b \in \{0,1,2,3\}$ fixes the 6 orientations of $(v, a_1, a_2)$ around $b$.
- Every good drawing of $K_{1,4,4}$ satisfies the 36 $\mathbb{F}_2$ witness parity equations of `RotationEncoder((1,4,4))` linking $x_{\mathrm{mask}}$, the vertex rotations at $v$, and the slot choices $(s_A, s_B) \in \{0..3\}^4 \times \{0..3\}^4$, with mixed crossing count at least the sum of the 24 $A$-side and 24 $B$-side $K_{1,2,2}$ crossing-parity indicators.
- Because the $256$ $A$-slot tuples and $256$ $B$-slot tuples enter the 36-bit parity system additively over $\mathbb{F}_2$, `compute_all_a` computes the exact minimum parity-consistent mixed crossing count $a(\pi)$ across all $256 \times 256$ slot assignments for every $\pi \in Z_8$ in $\approx 3\,\mathrm{ms}$/orbit.
- Since doubly-crossing $K_{2,2}$'s in $D|_{A \cup B}$ do not alter the mod-2 vector $x_{\mathrm{mask}}$, the lower bound $m_i \ge a_{(r_A, r_B, x_{\mathrm{mask}})}(\pi_i)$ (hence $a(\pi_i) \le 8 - w_i$) holds for **every** $w_2 \ge 0$. (Calibrated directly against `RotationEncoder((1,4,4))` in Section 5A and on random `(w1, orb, pi)` triples across $w_1 = 4..12$.)

### 5.3 Exact Integer Branch-and-Bound Certification (`k447_certify_bb.cpp`)
For every $(F, w_1, w_2)$ with $F \in \{0..8\}$, $w_1 \in \{4..4+F\}$, $w_1 + 2w_2 = 4 + F$:
- Every surviving non-increasing weight 7-tuple $w_0 \ge \dots \ge w_6$ is enumerated **losslessly** ($w_6 \ge \max(-5 w_0, F + 1 - \sum_{j<6} w_j)$) using exact pure-integer dual certificates on the valid $(F, w_1)$ constraints (`Phi_j1[F]` for $F \le 6$ / `Phi_free` for $F = 7, 8$; `K344_SPECS_BY_W1[w_1]` for $w_1 \le 9$ plus `TRI_UNC_MAP`; `min_cr_S`; `K_{4,4,4..6}` at $F$; `Z_K8`; $c_{ij} \ge 1$).
- For each surviving tuple, exact pure-integer duals certify suffix lower bounds $\mathrm{sub\_lb}[d]$ on the internal edges of $\{d, \dots, 6\}$ for $d = 0..6$.
- On every canonical orbit of $w_1$, `k447_certify_bb.cpp` proves that **no** drawing-compatible crossing vector $c \in \mathbb{Z}_{\ge 0}^{21}$ and rotation 7-tuple $(\pi_0, \dots, \pi_6) \in Z_8^7$ simultaneously satisfy $a(\pi_s) \le 8 - w_s$, $c_{st} \ge \max(d_{\mathrm{Woodall}}(\pi_s, \pi_t), L_{st})$, $\sum_{d \le s < t \le 6} c_{st} \ge \mathrm{sub\_lb}[d]$ ($d = 0..6$), and $\sum_{0 \le s < t \le 6} c_{st} < \operatorname{req} = 108 + W_7 - F$ (any returned `WIT` is only a candidate from the pairwise relaxation, not necessarily a drawing):
  - **Exact `Aut`-symmetry breaking:** Restricts $\pi_0$ to minimum-pool-index representatives under $\operatorname{Aut}(r_A, r_B, x_{\mathrm{mask}}) \le ((S_4 \times S_4) \rtimes C_2) \times C_2$ (compatible with $\mathrm{idx}(\pi_{s-1}) \le \mathrm{idx}(\pi_s)$ on equal-weight blocks).
  - **Pairwise-disjoint edge-partition bound:** At depth $d$, the three lower bounds `cur_d` (on $\{0..d-1\}$), $\sum_{s=d}^6 \mathrm{inc}[d][s][\pi_s]$ (cross edges $\{0..d-1\} \times \{d..6\}$), and `rem_int[d]` $= \max(\mathrm{sub\_lb}[d], \sum_{d \le s < t} \mathrm{min\_pair\_d}[s][t])$ (on $\{d..6\}$) partition $E(K_7)$ into three pairwise-disjoint edge sets with zero double counting.

---

## 6. End-to-End Verification Log

Executed cleanly in a single unbroken run (`exit 0`, `305.5s` wall clock on 14 cores):

```text
OMP_NUM_THREADS=1 tools/venv/bin/python -B -O neon/harborth/scripts/verify_k447_exact_classical_168_unconditional_lrat.py --jobs 14

=== Section 1: Exact 3D Integer Spherical Geodesic Witness cr(K_{4,4,7}) <= 168 ===
  [PASS] Explicit 3D integer spherical geodesic K_{4,4,7}: cr == 168 (455 triples, 1920 disjoint pairs, 168 distinct rays, 3 ms)
=== Section 2: 35/35 Pure s2-j1 lrat-check Uncoupled K_{3,4,4} Certificates ===
  [PASS] Verified exact Phi_free pair-pinning equivalence for all 5 uncoupled K_{3,4,4} triples
  [PASS] w=(1,1,1) E=(4,4,4)    => C_3 >= 13: 7/7 lrat-check VERIFIED (789383 KB, max=27.0s)
  [PASS] w=(2,1,1) E=(5,5,4)    => C_3 >= 15: 7/7 lrat-check VERIFIED (1321691 KB, max=62.5s)
  [PASS] w=(2,2,1) E=(5,5,6)    => C_3 >= 17: 7/7 lrat-check VERIFIED (1322141 KB, max=61.1s)
  [PASS] w=(2,2,2) E=(6,6,6)    => C_3 >= 19: 7/7 lrat-check VERIFIED (1204297 KB, max=51.8s)
  [PASS] w=(3,1,1) E=(6,6,4)    => C_3 >= 17: 7/7 lrat-check VERIFIED (1704180 KB, max=56.3s)
  [PASS] Section 2 complete: 35/35 UNSAT + lrat-check VERIFIED (6193 MB, 94.7s)
=== Section 3: Reversed-Pair Peeling & Exhaustive F_2 Classification of K_{4,4} (w_1 = 4..12) ===
  [PASS] 3A Reversed-Pair Peeling (#124): cr(K_{4,4,5})=92 + 5*12 + 4*2 + 4*2 == 168 => c_{ij} >= 1
  [PASS] 3B Classified all 875 rot orbits (sum==6^8=1679616); w_1=4..12 orbits: [5, 5, 29, 83, 241, 582, 1541, 3402, 6864] (total=12,752, 183 ms)
=== Section 4: 100% Lossless Exact-Integer Dual Closure of ALL F >= 9 ===
  [PASS] Lossless scan over all Z^7 (W>=10, w0<=8, w6>=-5*w0): 109061 tuples (7883 exact-integer dual certs), max_gap == 9 (wit=((2, 2, 2, 2, 2, 1, -1), 10, 109)) => ALL F >= 9 CLOSED (4034 ms)
=== Section 5: 100% Lossless Exact Integer Star-Level Rotation B&B (F = 0..8, ALL w_2 >= 0) ===
  [PASS] 5A Calibrated C++ compute_all_a exact min(a) == CaDiCaL RotationEncoder((1,4,4)) across 9 orbits (w_1=4..12)
  [PASS] 5B Non-vacuousness check on F=0 orb=0: req=109 found exact wit_c==108 (cr=168), req=108 PROVED >= 108
  [PASS] F=0, w1= 4 (w2=0): 5 orbits closed trivially (w_i <= 0 => cr >= 4 + 56 + 108 = 168)
  [PASS] F=1, w1= 5 (w2=0): orbs=   5/   5, tuples=  6, proved=     30/     30, wits=0, nodes=  103333685, max_orb=0(4525ms), wall=5.41s
  [PASS] F=2, w1= 4 (w2=1): 5 orbits closed trivially (w_i <= 0 => cr >= 170)
  [PASS] F=2, w1= 6 (w2=0): orbs=  29/  29, tuples= 47, proved=   1363/   1363, wits=0, nodes= 1709169946, max_orb=0(32456ms), wall=33.53s
  [PASS] F=3, w1= 5 (w2=1): 0 lossless surviving tuples (closed by exact integer LP!)
  [PASS] F=3, w1= 7 (w2=0): orbs=  83/  83, tuples=325, proved=  26975/  26975, wits=0, nodes=  534783423, max_orb=1(10760ms), wall=12.49s
  [PASS] F=4, w1= 4 (w2=2): 5 orbits closed trivially (w_i <= 0 => cr >= 172)
  [PASS] F=4, w1= 6 (w2=1): orbs=  29/  29, tuples=  2, proved=     58/     58, wits=0, nodes=     810170, max_orb=0(36ms), wall=0.99s
  [PASS] F=4, w1= 8 (w2=0): orbs= 241/ 241, tuples=186, proved=  44826/  44826, wits=0, nodes=  848419502, max_orb=10(32114ms), wall=34.21s
  [PASS] F=5, w1= 5 (w2=2): 0 lossless surviving tuples (closed by exact integer LP!)
  [PASS] F=5, w1= 7 (w2=1): orbs=  83/  83, tuples=165, proved=  13695/  13695, wits=0, nodes=   11243715, max_orb=1(262ms), wall=1.63s
  [PASS] F=5, w1= 9 (w2=0): orbs= 582/ 582, tuples=243, proved= 141426/ 141426, wits=0, nodes= 1228541202, max_orb=0(56195ms), wall=58.49s
  [PASS] F=6, w1= 4 (w2=3): 5 orbits closed trivially (w_i <= 0 => cr >= 174)
  [PASS] F=6, w1= 6 (w2=2): 0 lossless surviving tuples (closed by exact integer LP!)
  [PASS] F=6, w1= 8 (w2=1): orbs= 241/ 241, tuples= 61, proved=  14701/  14701, wits=0, nodes=    7477683, max_orb=10(345ms), wall=2.08s
  [PASS] F=6, w1=10 (w2=0): orbs=1541/1541, tuples=104, proved= 160264/ 160264, wits=0, nodes=  304109680, max_orb=1(3250ms), wall=16.04s
  [PASS] F=7, w1= 5 (w2=3): 0 lossless surviving tuples (closed by exact integer LP!)
  [PASS] F=7, w1= 7 (w2=2): 0 lossless surviving tuples (closed by exact integer LP!)
  [PASS] F=7, w1= 9 (w2=1): orbs= 582/ 582, tuples= 21, proved=  12222/  12222, wits=0, nodes=   16184846, max_orb=0(1017ms), wall=2.62s
  [PASS] F=7, w1=11 (w2=0): orbs=3402/3402, tuples= 36, proved= 122472/ 122472, wits=0, nodes=   35907102, max_orb=249(150ms), wall=12.23s
  [PASS] F=8, w1= 4 (w2=4): 5 orbits closed trivially (w_i <= 0 => cr >= 176)
  [PASS] F=8, w1= 6 (w2=3): 0 lossless surviving tuples (closed by exact integer LP!)
  [PASS] F=8, w1= 8 (w2=2): 0 lossless surviving tuples (closed by exact integer LP!)
  [PASS] F=8, w1=10 (w2=1): orbs=1541/1541, tuples=  8, proved=  12328/  12328, wits=0, nodes=    3000874, max_orb=34(42ms), wall=9.79s
  [PASS] F=8, w1=12 (w2=0): orbs=6864/6864, tuples=  8, proved=  54912/  54912, wits=0, nodes=    6282591, max_orb=7(119ms), wall=14.42s
  [PASS] Section 5 complete: ALL (F=0..8, w_1, w_2>=0) CLOSED (orbs=15223, B&B queries=605272, nodes=4809264419, wall=206.5s)

====================================================================================
ALL SECTIONS PASSED: UNCONDITIONAL PROOF OF cr(K_{4,4,7}) = 168 = H(4,4,7) VERIFIED END-TO-END (305.5s)!
====================================================================================
```

### Independent Calibration & Soundness Checks
- **Exact per-rotation calibration:** `compute_all_a` matched pure `RotationEncoder((1,4,4))` (zero `j1`, SAT at `a` and UNSAT at `a - 1`) on `9/9` random `(w_1, orb, pi)` triples spanning `w_1 = 4..12`.
- **Core automorphism invariance:** `compute_core_auts` verified to preserve `a(pi)` across all `5,040` rotations and `woodall_dist(u, v)` across `45` orbits (`223` core automorphisms, `1,123,920` checks, `0` failures).
- **Non-vacuousness:** On `F = 0 orb = 0` (`aut = 16`), `k447_certify_bb` finds the exact `wit_c = 108` (`cr = 168`) Harborth drawing at `req = 109` (`468` nodes, `13 ms`) and proves `>= 108` at `req = 108`.

