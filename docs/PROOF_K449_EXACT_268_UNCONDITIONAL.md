# Unconditional Exact Classical Crossing Number of $K_{4,4,9}$

**Theorem.** *The classical topological crossing number of the complete tripartite graph $K_{4,4,9}$ on the sphere $S^2$ equals Harborth's conjectured value:*
$$\operatorname{cr}(K_{4,4,9}) \;=\; 268 \;=\; H(4,4,9).$$

**Context:** This proof builds directly on the classical exact value $\operatorname{cr}(K_{8,9}) = Z(8,9) = 192$ (from Woodall 1993 via $\operatorname{cr}(K_{7,9}) = 144 \implies \operatorname{cr}(K_{8,9}) \ge \lceil \frac{8}{6} \cdot 144 \rceil = 192$) together with our `[1-ref]` General Reversed-Pair Peeling Theorem (`#124`), `#127` ($\operatorname{cr}(K_{4,4,7}) = 168$), and `#128` ($\operatorname{cr}(K_{4,4,8}) = 212$). Together with the immediate companion theorem $\operatorname{cr}(K_{4,4,10}) = 324$, it pushes the unconditional classical exact crossing-number frontier of $K_{4,4,n}$ all the way to the true Woodall (1993) bipartite horizon $n = 10$.

**Status & Epistemic Notice:** `PROVED` **`[1-ref]`** (Astra 6.2 Round-1 [`REFEREE_K449_K4410_UNCONDITIONAL_ASTRA.md`](REFEREE_K449_K4410_UNCONDITIONAL_ASTRA.md) + Round-2 [`REFEREE_K449_K4410_UNCONDITIONAL_R2_ASTRA.md`](REFEREE_K449_K4410_UNCONDITIONAL_R2_ASTRA.md): **`ACCEPT WITH MINOR REPAIRS`** — all 3 final comment-only repairs applied). Generated and verified with AI assistance; zero human peer review yet. Independent human verification is encouraged.  
**Zero-`[SS]` / Zero-`atlas6` / Zero-Float Proof Chain:** Uses **zero** unrefereed 2026 preprints, **zero** `atlas6.json`, and **zero** floating-point trust: every new SAT bound is independently verified by `lrat-check` (`168/168`), every LP / Chvátal–Gomory dual bound is certified in exact Python integer arithmetic, and every Stage-0 / Stage-1 / Stage-2 PSD and branch-and-bound pruning step is verified in exact checked `__int128` / `int64` integer arithmetic with explicit runtime domain bounds and zero signed-shift UB.

**Certificate Provenance Note:** These scripts are repository-dependent verifiers: they replay from scratch all `168/168` `lrat-check` UNSAT proofs for `TM8`, all exact-integer $K_7/K_8/K_9/K_{10}$ duals, the explicit 3D spherical geodesic drawings, the exhaustive `12,752`-orbit $\mathbb{F}_2$ classification, the exhaustive `12,703,320`-pair `__int128` PSD check, and all `15,645` `(F, orbit)` low-$F$ proofs. Upstream repository tables and theorems listed in Section 1 (`#47`, `#61`, `#79`, `#107`, `#111`, `#124`, `#127`, `#128`) are imported from their respective upstream scripts/proofs rather than replayed here; prior AI referee labels (`[1-ref]`) record automated audits and do not substitute for independent human peer review.

**Standalone End-to-End Verifiers:**
- High-$F$ ($F \ge 9$), upper bound, and `168/168` `lrat-check` uncoupled triple bounds: [`neon/harborth/scripts/verify_k449_highF_and_k4410.py`](scripts/verify_k449_highF_and_k4410.py)
- Low-$F$ ($F \in \{0,\dots,8\}$) exact zero-float two-stage engine: [`neon/harborth/scripts/verify_k449_lowF_exact_int.py`](scripts/verify_k449_lowF_exact_int.py) + [`neon/harborth/scripts/k449_certify_bb.cpp`](scripts/k449_certify_bb.cpp)

---

## 1. Dependencies

1. **Classical Published Literature:**
   - **Kleitman (1970):** $\operatorname{cr}(K_{4,4}) = 4$ and $\operatorname{cr}(K_{k,8}) = Z(k,8) = 12, 24, 48, 72$ for $k = 3, 4, 5, 6$.
   - **Woodall (1993):** $\operatorname{cr}(K_{7,7}) = 81$ and $\operatorname{cr}(K_{7,9}) = 144$, whence exact 1-vertex-deletion averaging yields $\operatorname{cr}(K_{7,8}) = 108$, $\operatorname{cr}(K_{8,8}) = 144$, and
     $$\operatorname{cr}(K_{8,9}) \;\ge\; \left\lceil \frac{8}{6} \cdot 144 \right\rceil \;=\; 192 \;=\; Z(8,9),$$
     plus Woodall's cyclic-rotation distance lower bound $c_{uv}(D) \ge d_{\mathrm{Woodall}}(\pi_u, \pi_v)$ on $K_{2,8}$.
2. **Upstream Unconditional Results (`neon/harborth/`, `[1-ref]`):**
   - **Drawing-to-CNF Reduction (`release_k444_k446/docs/DRAWING_TO_CNF_REDUCTION_PROOF.md`):** $C_4$ single-crossing lemma (yielding exact crossing counts on $K_{2,2}$ and $w_2 = 0$ in every good spherical drawing) and Lemma `J1`.
   - **`#47`/`#61`/`#79`/`#107`/`#111` (`[1-ref]` LRAT-verified):** $C_8$ slot-topology scan + `#45` copositivity, $\Phi_{\mathrm{free}}$, $\mathrm{min\_cr\_S}[0..16]$, $\operatorname{cr}(K_{1,4,4}) \ge 12$ ($w_i \le \min(8, F)$), $\operatorname{cr}(K_{4,4,4}) = 60$, $\operatorname{cr}(K_{4,4,5}) = 92$, $\operatorname{cr}(K_{4,4,6}) = 124$, `WMAX_CAP_BY_W1[4..9]`, and `K344_SPECS_BY_W1[4..9]`.
   - **`#124` (`[1-ref]` + Lean 4.33.1):** General Reversed-Pair Peeling Theorem.
   - **`#127` (`[1-ref]` `PROOF_K447_EXACT_168_UNCONDITIONAL.md`):** Unconditional $\operatorname{cr}(K_{4,4,7}) = 168$ and the five `35/35` `lrat-check`-verified uncoupled $K_{3,4,4}$ triple bounds: $(1,1,1) \ge 13$, $(2,1,1) \ge 15$, $(2,2,1) \ge 17$, $(2,2,2) \ge 19$, $(3,1,1) \ge 17$.
   - **`#128` (`[1-ref]` `PROOF_K448_EXACT_212_UNCONDITIONAL.md`):** Unconditional $\operatorname{cr}(K_{4,4,8}) = 212$.

---

## 2. Upper Bound, Decomposition, and Reversed-Pair Peeling

### 2.1 Explicit Upper Bound $\operatorname{cr}(K_{4,4,9}) \le 268$
Section 1 of [`verify_k449_highF_and_k4410.py`](scripts/verify_k449_highF_and_k4410.py) constructs an explicit 17-vertex 3D integer spherical geodesic embedding of $K_{4,4,9}$ on $S^2$ ($A$ near $(\pm M, 0, 0)$, $B$ near $(0, \pm M, 0)$, $C$ split $5 + 4$ near $(0, 0, \pm M)$ with $M = 10^5$) and certifies in pure integer arithmetic that all $\binom{17}{3} = 680$ vertex triples are strictly non-coplanar and all `2,952` disjoint edge pairs intersect cleanly in **exactly 268 strictly distinct rays** (`5 ms`).

### 2.2 Crossing Decomposition and $c_{ij} \ge 1$
Let $D$ be any good spherical drawing of $K_{4,4,9}$ with $\operatorname{cr}(D) \le 267$. Write:
- $X_{AB} = \operatorname{cr}_D(K_{4,4}) = 4 + F$ with $F \ge 0$ (by Kleitman's $\operatorname{cr}(K_{4,4}) = 4$);
- for each $v_i \in C$ ($i = 0, \dots, 8$), let $m_i = \operatorname{cr}_D(E(v_i, A \cup B), E(A, B)) = 8 - w_i$, ordered so $w_0 \ge w_1 \ge \dots \ge w_8$, where $\operatorname{cr}(K_{1,4,4}) \ge 12$ gives $w_i \le \min(8, F)$;
- $W_9 = \sum_{i=0}^8 w_i$ and $C_9 = \sum_{0 \le i < j \le 8} c_{ij} = 192 + E_9$ with $E_9 \ge 0$ (by Woodall's $\operatorname{cr}(K_{8,9}) = 192$).

Then the total crossing count is
$$\operatorname{cr}(D) \;=\; (4 + F) + (72 - W_9) + (192 + E_9) \;=\; 268 + F - W_9 + E_9 \;\le\; 267 \;\Longleftrightarrow\; E_9 \;\le\; W_9 - F - 1,$$
which in particular forces $W_9 \ge F + 1$ (since $E_9 \ge 0$).

By `#124` (General Reversed-Pair Peeling) at $(l, m, n) = (4, 4, 9)$, if any pair $i \ne j$ in $C$ satisfies $c_{ij}(D) = 0$, then
$$\operatorname{cr}(D) \;\ge\; \operatorname{cr}(K_{4,4,7}) + (9 - 2)\,z(8) + 4\,z(4) + 4\,z(4) \;=\; 168 + 7 \cdot 12 + 8 + 8 \;=\; 268,$$
contradicting $\operatorname{cr}(D) \le 267$. Hence **$c_{ij}(D) \ge 1$ for every $0 \le i < j \le 8$**.

---

## 3. High-$F$ Closure ($F \ge 9$): `168/168` `lrat-check` Uncoupled Triples & Exact-Integer Duals

### 3.1 Irreducible Minimal 8-Triple Uncoupled Table `TM8`
Section 2 of [`verify_k449_highF_and_k4410.py`](scripts/verify_k449_highF_and_k4410.py) strengthens `#127`'s five uncoupled $K_{3,4,4}$ lower bounds via **168 independent `cadical --lrat=true` + `lrat-check` UNSAT certificates** (`49,179 MB` total proof volume, `1,116.2s` wall clock on 6 cores; pure `s2-j1`, zero `atlas6`, zero $X_{AB}$-coupling, valid for all $F \ge 0$). Exhaustive pair-partition coverage against $\Phi_{\mathrm{free}}$ and symmetry-breaking soundness across all 7 canonical $K_{4,4}$ swap-equivalence necklace classes are programmatically verified inside Section 2:

| Triple lower bound (`TM8`) | Upstream `#127` base | New `lrat-check` proofs | Partition / encoding | Max single proof wall |
| :--- | :---: | :---: | :--- | :---: |
| $w \ge (2,2,2) \implies C_3 \ge 20$ | $C_3 \ge 19$ | `7/7` | $E = (6,6,7)$ | `62.9s` |
| $w \ge (2,2,-1) \implies C_3 \ge 14$ | $C_3 \ge 12$ | `7/7` | 3-totalizer $C_3 \le 13$ | `101.6s` |
| $w \ge (2,2,0) \implies C_3 \ge 16$ | $C_3 \ge 12$ | `7/7` | 3-totalizer $C_3 \le 15$ | `125.3s` |
| $w \ge (2,1,0) \implies C_3 \ge 14$ | $C_3 \ge 12$ | `7/7` | 3-totalizer $C_3 \le 13$ (no $\mathrm{lex}(v_1,v_2)$) | `165.3s` |
| $w \ge (3,1,1) \implies C_3 \ge 18$ | $C_3 \ge 17$ | `14/14` | $E \in \{(6,6,5), (7,6,4)\}$ | `78.1s` |
| $w \ge (2,2,1) \implies C_3 \ge 19$ | $C_3 \ge 17$ | `42/42` | 6 partitions of $17, 18$ | `194.5s` |
| $w \ge (2,1,1) \implies C_3 \ge 17$ | $C_3 \ge 15$ | `42/42` | 6 partitions of $15, 16$ | `161.8s` |
| $w \ge (1,1,1) \implies C_3 \ge 16$ | $C_3 \ge 13$ | `42/42` | 6 partitions of $13, 14, 15$ | `133.5s` |

*(Irreducibility & sharpness: dropping any single bound in `TM8` by 1 produces $1$–$10$ surviving 9-tuples for $W_9 - E_9 \le 9$; furthermore, $(1,1,1)$ at $E=(6,6,4)$ [$C_3=16$] and $(2,1,1)$ at $C_3 \le 17$ are SAT on `s2-j1`, so $(1,1,1) \ge 16$ and $(2,1,1) \ge 17$ are sharp `s2-j1` thresholds.)*

### 3.2 Pure-Integer Dual Certification of Uncoupled $W_9 - E_9 \le 9$ (Closing All $F \ge 9$)
Using HiGHS strictly as an untrusted dual oracle and certifying every linear-programming and Chvátal–Gomory subset bound in exact Python integer arithmetic ($D_{\mathrm{eff}} > 0$, $Y \ge 0$, $Z \ge 0$), Section 3 of [`verify_k449_highF_and_k4410.py`](scripts/verify_k449_highF_and_k4410.py) proves under $c_{ij} \ge 1$:
- **Section 3A (Uncoupled $W_7 - E_7 \le 8$):** Every 7-subset with $c_{ij} \ge 1$ satisfies $W_7 - E_7 \le 8$ (`checked=122,595`, `exact_duals=14,630`, `0` survivors, `11.21s`), sharpening `#127`'s bound of `9` to `8`.
- **Section 3B (Uncoupled $W_8 - E_8 \le 8$):** Every 8-subset with $c_{ij} \ge 1$ satisfies $W_8 - E_8 \le 8$ (`W_8 in [9..10]`, `checked=35,907`, `exact_duals=12`, `0` survivors, `105 ms`).
- **Algebraic $W_9$ and $F$ ceilings:**
  - Averaging $W_7 - E_7 \le 8$ over all $\binom{9}{7} = 36$ 7-subsets (each pair in $21$ subsets) gives
    $$21(192 + E_9) \;\ge\; 36 \cdot 100 + 28 W_9 \;\implies\; 21 E_9 \;\ge\; 28 W_9 - 432.$$
    Under the uncoupled violation $E_9 \le W_9 - 10$, this forces $7 W_9 \le 222 \implies W_9 \le 31$ (and $C_9 \le 192 + 31 - 10 = 213$).
  - Averaging $W_8 - E_8 \le 8$ over all $9$ 8-subsets (each pair in $7$ subsets) gives
    $$7(192 + E_9) \;\ge\; 9 \cdot 136 + 8 W_9 \;\implies\; 7 E_9 \;\ge\; 8 W_9 - 120.$$
    With $E_9 \le W_9 - F - 1$ and $W_9 \ge F + 1$, this yields $F + 1 \le W_9 \le 113 - 7F \implies 8F \le 112 \implies F \le 14$, closing all $F \ge 15$ algebraically.
- **Section 3C (Uncoupled $W_9 - E_9 \le 9$):** Lossless exact-integer dual scan over $W_9 \in [10, 31]$ (`w_0 in 1..8`, `w_8 >= 10 - 8 w_0`, `checked=600,172`, `plain_duals=204`, `cg_duals=5` with `99` cached exact-integer subset duals) yields **`0` survivors** (`3.25s`).

Hence every good drawing with $c_{ij} \ge 1$ satisfies $E_9 \ge W_9 - 9$, contradicting $E_9 \le W_9 - F - 1$ for every $F \ge 9$. **All $F \ge 9$ are closed unconditionally.**

---

## 4. Low-$F$ Closure ($F \in \{0,\dots,8\}$): Zero-Float Two-Stage Exact Integer Certification

For $F \in \{0,\dots,8\}$, we have $X_{AB} = 4 + F \in \{4,\dots,12\}$. Every good spherical drawing has $w_2 = 0$ ($w_1 = 4 + F$) by the upstream $C_4$ single-crossing lemma; as a defensive check, [`verify_k449_lowF_exact_int.py`](scripts/verify_k449_lowF_exact_int.py) certifies **all** pairs $(w_1, w_2)$ with $w_1 \ge 4$, $w_2 \ge 0$, and $w_1 + 2w_2 = 4 + F$ across all `12,752` canonical $\mathbb{F}_2$-parity $K_{4,4}$ core orbits (`w_1 = 4..12`, orbit counts `[5, 5, 29, 83, 241, 582, 1541, 3402, 6864]`, covering all $6^8 = 1,679,616$ rotation assignments).

### 4.1 Exact Integer PSD Factor $Q = B_{\mathrm{int}} B_{\mathrm{int}}^T \le M_{\mathrm{PSD}} \cdot D_{8,\ge 1}$ (Entrywise, Stage 0)
Rather than trusting any floating-point SDP/QP bound, [`verify_k449_lowF_exact_int.py`](scripts/verify_k449_lowF_exact_int.py) computes the $S_8$-invariant eigenspaces of the Woodall matrix $D_{8,\ge 1}[u,v] = \max(d_{\mathrm{Woodall}}(u,v), 1)$ ($5040 \times 5040$) and combines the active eigenspaces selected by an LP (total rank $169$) strictly as an untrusted hint to construct an explicit integer factor $B_{\mathrm{int}} \in \mathbb{Z}^{5040 \times 169}$. Its Gram matrix $Q = B_{\mathrm{int}} B_{\mathrm{int}}^T \in \mathbb{Z}^{5040 \times 5040}$ is positive semidefinite *by construction* ($y^T Q y = \|B_{\mathrm{int}}^T y\|_2^2 \ge 0$ for all $y \in \mathbb{R}^{5040}$). Because every multiplicity vector $y \in \mathbb{Z}_{\ge 0}^{5040}$ is entrywise nonnegative, the **entrywise** domination $Q[u,v] \le M_{\mathrm{PSD}} \cdot D_{8,\ge 1}[u,v]$ (not a Loewner-order inequality) immediately implies $y^T Q y \le M_{\mathrm{PSD}}\, y^T D_{8,\ge 1} y$.

**Stage 0 (`k449_certify_bb --verify-psd`)** enforces `|B_int[u,k]| <= 65,536` at load time and exhaustively verifies in exact `__int128` arithmetic over all $\binom{5040}{2} + 5040 = 12,703,320$ unordered pairs $(u \le v)$:
1. the exact smallest integer denominator $M_{\mathrm{PSD}} = \max_{u \le v,\, Q[u,v]>0} \lceil Q[u,v] / \max(d_{\mathrm{Woodall}}(u,v), 1) \rceil$ satisfies $0 < M_{\mathrm{PSD}} \le 10^8$, every entrywise inequality $Q[u,v] \le M_{\mathrm{PSD}} \cdot \max(d_{\mathrm{Woodall}}(u,v), 1)$ holds, $\max_u Q[u,u] \le 12 M_{\mathrm{PSD}}$, and every $Q[u,v] \in [-(2^{31}-1), 2^{31}-1]$ (safe for `int32` `QMAT` storage), and
2. Woodall's antipodal triangle inequalities $d_{\mathrm{Woodall}}(u,v) \ge 12 - \phi_0(u) - \phi_0(v)$ and $\ge 12 - \psi_0(u) - \psi_0(v)$ (`0` failures).

### 4.2 Calibration, Non-Vacuousness, and Lossless Exact-Integer $K_9$ Dual Filter
- **Calibration (`2A`):** C++ `compute_all_a(rA, rB, x_mask)` exact $\min a(x)$ matches CaDiCaL `RotationEncoder((1,4,4))` across 9 representative core orbits (one per $w_1 \in \{4,\dots,12\}$).
- **Non-vacuousness (`2B`):** On $F = 0$, orbit `0`, setting `req = 193` emits an exact star-level rotation relaxation witness with `wit_c == 192`, while `req = 192` is proved $\ge 192$ (geometric drawing realizability at $\operatorname{cr} = 268$ is independently established by Section 2.1's 3D integer spherical geodesic embedding).
- **Lossless exact-integer $K_9$ LP filter:**
  - *Exact lower bound $w_8 \ge -39$ ($m_i \le 47$):* By `#128` ($\operatorname{cr}(K_{4,4,8}) = 212$), the 8-vertex subdrawing on $\{v_0, \dots, v_7\}$ satisfies $C_8 \ge 144 + W_8 - F$. Adding $\sum_{i=0}^7 c_{i8} \ge 8$ (by Reversed-Pair Peeling $c_{ij} \ge 1$) yields $C_9 \ge 152 + W_9 - w_8 - F$. Comparing against the counterexample ceiling $C_9 \le 191 + W_9 - F$ gives $-w_8 \le 39$, i.e. **$w_i \ge -39$ ($m_i \le 47 < 48$)** for every $i$ and every $F \ge 0$.
  - *Exact $W_9$ ceiling:* Averaging `#128` ($C_8 \ge 144 + W_8 - F$) over all 9 8-subsets gives $7(192+E_9) \ge 9 \cdot 144 + 8 W_9 - 9F \implies W_9 \le 41 + 2F$, while averaging `#127`'s uncoupled $W_7 - E_7 \le 9$ over all 36 7-subsets gives $21(192+E_9) \ge 36 \cdot 99 + 28 W_9 \implies W_9 \le \lfloor (447 - 21F)/7 \rfloor$.
  - For every $(F, w_1, w_2)$, [`verify_k449_lowF_exact_int.py`](scripts/verify_k449_lowF_exact_int.py) losslessly enumerates all non-increasing 9-tuples with $W_9 \in [F+1, \min(41+2F, \lfloor(447-21F)/7\rfloor)]$, $w_0 \le \min(\mathrm{WMAX\_CAP}(w_1), F)$ (and $\le \min(8, F)$ for $w_1 \ge 10$), and $w_8 \ge \max(-40, F+1-8w_0)$ (strictly including all $w_8 \ge -39$). Every eliminated tuple and every suffix/prefix lower bound `sub_lb[0..8]`, `pre_lb[0..9]` passed to C++ is certified in exact Python integer arithmetic using `TM8`, `#127`/`#128`, $Z(8,9) = 192$, and $c_{ij} \ge 1$.

### 4.3 Two-Stage Exact `__int128` Certification (`k449_certify_bb.cpp`)
- **Stage 1 (Exact `__int128` PSD/QP Orbit Closure):** For each core orbit, uses float Frank–Wolfe solely as an untrusted hint to propose a rational scalar $\lambda = \ell_n / \ell_d$ and integer vector $v_{\mathrm{int}} \in \mathbb{Z}^{169}$, then verifies in 100% exact `__int128` arithmetic over all $5,040$ rotations that
  $$X_{AB} + \sum_{i=0}^8 a(x_i) + \max\!\left(192,\;\sum_{0 \le i < j \le 8} \max(d_{\mathrm{Woodall}}(x_i, x_j), 1)\right) \;\ge\; 268$$
  for *every* rotation 9-tuple $(x_0,\dots,x_8)$ simultaneously — closing **`14,011` of `15,645` `(F, orbit)` pairs (`89.6%`) in zero B&B nodes**!
- **Stage 2 (Exact Integer 9-Vertex Star-Level B&B):** For the remaining `1,541` `(F, orbit)` pairs and all surviving weight 9-tuples, proves no drawing-compatible rotation 9-tuple and crossing matrix $(c_{st})$ satisfies $a(x_s) \le 8 - w_s$, $c_{st} \ge \max(d_{\mathrm{Woodall}}(x_s,x_t), L[s][t])$, prefix/suffix bounds `pre_lb`/`sub_lb`, and $\sum c_{st} < \operatorname{req}_c$, using exact `Aut(core)` symmetry breaking on slot `0`, equal-weight block propagation, exact antipodal bounds, and checked `__int128`-verified PSD pruning with exact reduced-cost child filtering (all products with $2S = 512$ promoted to `__int128` prior to multiplication; zero signed bitshifts; explicit runtime bounds on untrusted hint weights `sum(w_val) <= 2560` and `B_int` entries `<= 65,536`).

---

## 5. Complete End-to-End Verification Logs

### 5.1 High-$F$ (`F >= 9`) + `168/168` `lrat-check` + Upper Bound (`1,131.55s` wall on 6 cores, `exit 0`)
```text
OMP_NUM_THREADS=1 tools/venv/bin/python -B -O neon/harborth/scripts/verify_k449_highF_and_k4410.py --jobs 6

=== Section 1: Explicit 3D Geodesic Upper Bounds & Classical/Peeling Arithmetic ===
  [PASS] Explicit 3D integer spherical geodesic K_{4,4,9}: cr == 268 (680 triples, 2952 disjoint pairs, 268 distinct rays, 5 ms)
  [PASS] Explicit 3D integer spherical geodesic K_{4,4,10}: cr == 324 (816 triples, 3552 disjoint pairs, 324 distinct rays, 7 ms)
  [PASS] Woodall (1993): Z(7,9)=144 => Z(8,9)=192 => Z(8,10)=240
  [PASS] Reversed-Pair Peeling (#124): K_{4,4,9} (168+84+16==268) & K_{4,4,10} (212+96+16==324) => c_{ij} >= 1
=== Section 2: 168/168 Pure s2-j1 lrat-check Uncoupled K_{3,4,4} Certificates ===
  [PASS] Exhaustive partition + symmetry-breaking soundness verified for all 8 new triples (24 families)
  [PASS] 168/168 lrat-check VERIFIED (49,179 MB total, 1,116.2s wall across 6 workers)
=== Section 3: 100% Lossless Exact-Integer Dual Certification (W_7-E_7<=8, W_8-E_8<=8, W_9-E_9<=9) ===
  [PASS] 3A Uncoupled W_7 - E_7 <= 8: checked=122595, exact_duals=14630, 0 survivors (11.21s)
  [PASS] 3B Uncoupled W_8 - E_8 <= 8 (W_8 in [9..10]): checked=35907, exact_duals=12, 0 survivors (105 ms)
  [PASS] 3C Uncoupled W_9 - E_9 <= 9 (W_9 in [10..31]): checked=600172, plain_duals=204, cg_duals=5 (cached sub_duals=99), 0 survivors (3.25s) => ALL F >= 9 of K_{4,4,9}=268 CLOSED!
```

### 5.2 Low-$F$ (`F = 0..8`, All `15,645` `(F, orbit)` Pairs, UB-Free Checked Replay, `1077.6s` wall on 10 cores, `exit 0`)
Archived PSD factor: `neon/harborth/certs/k449_psd/{BintT.bin, prow0.bin}`; full verbatim log: `neon/harborth/certs/k449_lowF_verified_r2.log`.

```text
OMP_NUM_THREADS=1 tools/venv/bin/python -B -O neon/harborth/scripts/verify_k449_lowF_exact_int.py --jobs 10 --tri-mode tm8 --save-psd neon/harborth/certs/k449_psd

  [PASS] 0A Reversed-Pair Peeling (#124): cr(K_{4,4,7})=168 + 7*12 + 8 + 8 == 268 => c_{ij} >= 1
  [PASS] 0B Woodall (1993): Z(7,9)=144 => Z(8,9)=ceil(8*144/6)=192; 4 + 9*8 + 192 = 268
  [PASS] 3B Classified all 875 rot orbits (sum==6^8=1679616); w_1=4..12 orbits: [5, 5, 29, 83, 241, 582, 1541, 3402, 6864] (total=12,752, 196 ms)
  [INFO] Compiler: Apple clang version 21.0.0 (clang-2100.3.34.2) (-O3 -std=c++17)
  [INFO] Generated untrusted PSD factor B_int (5040 x 169 int32) in 8.24s
  [INFO] SHA256(BintT.bin)=0103b2a6cae09b01460fefbf59932ef260fa2057954309aac90c62ea0c89aff7
  [INFO] SHA256(prow0.bin)=3ce2acfdd54eae0640ea3bf9395fefd514919ea5e1e8702b55951937e09c6a8c
  [PASS] 1A Exhaustive __int128 entrywise PSD & antipodal check: 12703320 pairs, computed_M_PSD=16783032, max_diag=201353097, q_range=[-3440359,201353097], entry_dom_pass=1, anti_fails=0 (984.974 ms)
  [PASS] 2A Calibrated C++ compute_all_a exact min(a) == CaDiCaL RotationEncoder((1,4,4)) across 9 representative core orbits (one per w_1=4..12)
  [PASS] 2B Non-vacuousness check on F=0 orb=0: req=193 found exact star-level relaxation witness wit_c==192, req=192 PROVED >= 192

  F=0: w1=4(w2=0)   5 orbs trivial
  F=1: w1=5(w2=0)   5 orbs (S1=   0, S2=  5),   19 tuples,        95/       95,  38,932,463 nodes, bb= 29.71s, wits=0
  F=2: w1=4(w2=1)   5 orbs trivial
       w1=6(w2=0)  29 orbs (S1=   7, S2= 22),  200 tuples,     5,800/    5,800, 714,062,149 nodes, bb=113.60s, wits=0
  F=3: w1=5(w2=1)   5 orbs (S1=   1, S2=  4),    2 tuples,        10/       10,      54,973 nodes, bb=  1.55s, wits=0
       w1=7(w2=0)  83 orbs (S1=  29, S2= 54), 1592 tuples,   132,136/  132,136,   6,106,927 nodes, bb= 44.86s, wits=0
  F=4: w1=4(w2=2)   5 orbs trivial
       w1=6(w2=1)  29 orbs (S1=  11, S2= 18),   45 tuples,     1,305/    1,305,     753,088 nodes, bb=  7.28s, wits=0
       w1=8(w2=0) 241 orbs (S1= 153, S2= 88), 1038 tuples,   250,158/  250,158,  57,276,732 nodes, bb=115.98s, wits=0
  F=5: w1=5(w2=2)   5 orbs LP-closed (0 tuples)
       w1=7(w2=1)  83 orbs (S1=  43, S2= 40), 1214 tuples,   100,762/  100,762,     382,123 nodes, bb= 17.90s, wits=0
       w1=9(w2=0) 582 orbs (S1= 427, S2=155), 1719 tuples, 1,000,458/1,000,458,  17,440,606 nodes, bb=200.49s, wits=0
  F=6: w1=4(w2=3)   5 orbs trivial; w1=6(w2=2) 29 orbs LP-closed
       w1=8(w2=1) 241 orbs (S1= 181, S2= 60),  897 tuples,   216,177/  216,177,     271,249 nodes, bb=  8.44s, wits=0
       w1=10(w2=0) 1541 orbs (S1=1282, S2=259), 930 tuples, 1,433,130/1,433,130,   4,175,297 nodes, bb= 44.35s, wits=0
  F=7: w1=5(w2=3)   5 orbs LP-closed
       w1=7(w2=2)  83 orbs (S1=  75, S2=  8),  377 tuples,    31,291/   31,291,      41,028 nodes, bb=  6.45s, wits=0
       w1=9(w2=1) 582 orbs (S1= 519, S2= 63),  440 tuples,   256,080/  256,080,     425,199 nodes, bb=  8.82s, wits=0
       w1=11(w2=0) 3402 orbs (S1=3114, S2=288), 444 tuples, 1,510,488/1,510,488,     929,326 nodes, bb= 26.92s, wits=0
  F=8: w1=4(w2=4)   5 orbs trivial; w1=6(w2=3) 29 orbs LP-closed
       w1=8(w2=2) 241 orbs (S1= 204, S2= 37),  111 tuples,    26,751/   26,751,      17,043 nodes, bb=  3.77s, wits=0
       w1=10(w2=1) 1541 orbs (S1=1406, S2=135), 139 tuples,   214,199/  214,199,     364,127 nodes, bb= 11.23s, wits=0
       w1=12(w2=0) 6864 orbs (S1=6559, S2=305), 139 tuples,   954,096/  954,096,     354,814 nodes, bb= 26.69s, wits=0

  TOTAL: 15,645 (F, orbit) pairs (LP/trivial=93, S1_PSD=14,011, S2_BB=1,541), 6,132,936 proofs, 841,587,144 B&B nodes, 0 witnesses, 1077.6s wall!
```

Combining Section 3 ($F \ge 9$) and Section 4 ($F \in \{0,\dots,8\}$) completes the unconditional classical proof of $\operatorname{cr}(K_{4,4,9}) = 268 = H(4,4,9)$. $\square$
