# General Join-Graph & Even-Part Complete Tripartite Horizon Collapse Theorem (with Lean 4.33.1 Formalization and $K_{4,4,n}$ All-$n$ Bridge & Barrier Analysis)

**Status & Epistemic Notice:** `PROVED` (`[1-ref]`, Astra 6.2 Round-2 `ACCEPT WITH MINOR REPAIRS` in `REFEREE_EVEN_PART_HORIZON_COLLAPSE_R2_ASTRA.md`, with all 4 final documentation/scope clarifications applied; AI-generated; zero human peer review yet; pure-algebraic & combinatorial cores kernel-verified in Lean 4.33.1 with `0` `sorry`, `0` `native_decide`, `0` custom axioms, and exact finite/rational checks verified in pure Python stdlib with `0` floats, `0` `/`, `0` `assert`). Independent human verification is encouraged.

**Artifacts:**
- **Lean 4.33.1 Formalization:** `neon/harborth/lean/MainConjecture/EvenPartHorizonCollapse.lean` (compiled to `neon/harborth/lean/build/EvenPartHorizonCollapse.olean`, `12/12` headline theorems audited via `#print axioms`).
- **Pure-Python Exact Verifier:** `neon/harborth/scripts/verify_even_part_horizon_collapse.py` (`python3 -B -O -W error`, `4/4` sections PASS in `206 ms`).

---

## 1. General Join-Graph Even-Step Horizon Collapse (Arbitrary Host Graph $G$)

Let $G = (V(G), E(G))$ be **any** finite simple graph on $S := |V(G)| \ge 1$ vertices (even **or** odd), and let $G + \overline{K}_n$ denote the **join** of $G$ with an independent set $C$ of $n$ vertices (every $u \in C$ is adjacent to every $v \in V(G)$).

For any drawing $D$ of $G + \overline{K}_n$ on $S^2$ (or $\mathbb{R}^2$), using the standard pairwise edge-crossing counting convention (which coincides with the ordinary crossing number on every simple optimal drawing), partition the pairwise crossings of $D$ into three disjoint sets:
- $X_0 := \operatorname{cr}_D(G)$: crossings between two edges of $E(G)$;
- $X_1 := \sum_{u \in C} x_1(u)$: crossings between $E(G)$ and the star $S_u$ of $u \in C$ (including any self-crossings inside $S_u$ if $D$ is not simple);
- $X_2 := \sum_{\{u, v\} \subset C} c_{uv}$: crossings between distinct stars $S_u, S_v$ ($u \ne v \in C$), with star-crossing degree $d_2(u) := \sum_{v \ne u} c_{uv}$ satisfying $\sum_{u \in C} d_2(u) = 2 X_2$.

Then $\operatorname{cr}(D) = X_0 + X_1 + X_2$, and deleting any vertex $u \in C$ removes exactly $x_1(u) + d_2(u)$ crossings:
$$\operatorname{cr}(D) = \operatorname{cr}(D - u) + x_1(u) + d_2(u).$$

Let $z(k) := \lfloor k/2 \rfloor \lfloor (k-1)/2 \rfloor$ and $Z(S, n) := z(S)\,z(n)$. For arbitrary integers $c_0, c_1 \in \mathbb{Z}$, define the linear-plus-Zarankiewicz target function
$$f(n) := c_0 + c_1 n + Z(S, n).$$

### Theorem 1 (6-Line General Join-Graph Even-Step Reduction — Zero Lower Bound on $X_0$)
*Let $S \ge 1$, $c_0, c_1 \in \mathbb{Z}$, and $r \ge 1$ ($n = 2r$). Let $D$ be any drawing of $G + \overline{K}_{2r}$ (under the pairwise crossing convention above) satisfying:*
1. *(1-vertex deletion)* $\operatorname{cr}(D - u) \ge f(2r - 1)$ for every $u \in C$,
2. *(bipartite Zarankiewicz)* $X_2 \ge Z(S, 2r)$, and
3. *(deficit)* $\operatorname{cr}(D) = f(2r) - L$ for an arbitrary integer $L \in \mathbb{Z}$.

*Setting $F := X_0 - c_0$, $E := X_2 - Z(S, 2r) \ge 0$, and $W := 2r c_1 - X_1$ (with **no** lower bound $X_0 \ge c_0$ and **no** sign restriction on $L$ assumed!), we have:*
$$(2r - 1)\,L + E \;\le\; F, \qquad F + L \;\le\; W \;\le\; 2F - (2r - 2)\,L, \qquad (2r - 1)\,L \;\le\; F.$$

*Proof (6 lines of pure hand algebra; Lean 4 algebraic core: `join_even_step_reduction`).*
Since $z(2r) = r(r - 1)$ and $z(2r - 1) = (r - 1)^2$, we have $z(2r) - z(2r - 1) = r - 1$, hence
$$f(2r) - f(2r - 1) = c_1 + z(S)(r - 1).$$
By (1) and (3), every $u \in C$ satisfies
$$x_1(u) + d_2(u) + L = \operatorname{cr}(D) - \operatorname{cr}(D - u) + L \le f(2r) - f(2r - 1) = c_1 + z(S)(r - 1).$$
Summing over all $2r$ vertices $u \in C$ and using $\sum_u x_1(u) = X_1$, $\sum_u d_2(u) = 2 X_2$, and $2r \cdot z(S)(r - 1) = 2\,z(S)\,r(r - 1) = 2\,Z(S, 2r)$ gives
$$X_1 + 2 X_2 + 2r L \le 2r c_1 + 2 Z(S, 2r).$$
Subtracting the total-crossing identity $X_0 + X_1 + X_2 + L = c_0 + 2r c_1 + Z(S, 2r)$ cancels $X_1$ and $2r c_1$ identically, yielding
$$(2r - 1)\,L + \big(X_2 - Z(S, 2r)\big) \le X_0 - c_0, \quad\text{i.e.,}\quad (2r - 1)\,L + E \le F.$$
Since $E \ge 0$, $(2r - 1) L \le F$. Finally, $W = 2r c_1 - X_1 = F + E + L$, so $0 \le E \le F - (2r - 1)L$ directly gives $F + L \le W \le 2F - (2r - 2)L$. $\square$

> **Improvements over earlier Theorem 6.58 (`EvenEvenUniversal.lean`):**
> 1. **Drops $X_0 \ge Z(2a, 2b)$ completely:** Theorem 1 requires **no** lower bound on $X_0 = \operatorname{cr}_D(G)$ (if $X_0 < c_0$ and $L \ge 1$, then $2r - 1 \le F < 0$ is an immediate contradiction).
> 2. **Arbitrary host graph $G$ on arbitrary (even or odd) order $S$:** No bipartiteness or evenness of $S$ is required.
> 3. **Factor-of-2+ sharper simple-drawing cap (Lemma 1 below):** Replaces the naive independent-edge-pair bound $2\binom{2a}{2}\binom{2b}{2}$ with the sharp simple-drawing cap $\binom{2a}{2}\binom{2b}{2}$, slashing the cap-based sufficient horizon for $K_{4,4,2r}$ from `70` down to **`34`** and for $K_{4,6,2r}$ from `170` down to **`80`**.

---

### Lemma 1 (5-Line $C_4$ Single-Crossing Lemma, Universal 4-Subset Cap, & Sharpness)

Throughout this paper, $\operatorname{cr}_{\max}(G)$ denotes the **maximum crossing number over simple (good) drawings** of $G$ on $S^2$ (adjacent edges do not cross; independent edges cross at most once, transversely; no three open edge interiors meet at a point).

1. **($C_4$ Single-Crossing Lemma.)** *In every simple (good) drawing $D$ on $S^2$, every $4$-cycle $C_4 = (u_1, v_1, u_2, v_2)$ has at most $1$ crossing.*

   *Proof (5 lines).* Let $e_1 = u_1 v_1$, $e_2 = u_2 v_2$, $e_3 = u_1 v_2$, $e_4 = u_2 v_1$. Suppose $e_1$ and $e_2$ cross at a point $p$; by simplicity, $e_1 \cap e_2 = \{p\}$ transversely, so $X := e_1 \cup e_2$ is an embedded $4$-star ($K_{1,4}$) with center $p$ whose four rays alternate in cyclic order $(u_1, u_2, v_1, v_2)$ (or its mirror). Because $e_3, e_4$ are adjacent to both $e_1$ and $e_2$, their interiors are disjoint from $X$. Deleting a small open star neighborhood $N(X)$ from $S^2$ leaves a closed topological disk $\mathbb{D}^2 := S^2 \setminus N(X)$ whose boundary meets the attachment points in cyclic order $(u_1, u_2, v_1, v_2)$. Thus the chord endpoints $\{u_1, v_2\}$ of $e_3' = e_3 \cap \mathbb{D}^2$ and $\{u_2, v_1\}$ of $e_4' = e_4 \cap \mathbb{D}^2$ do **not** alternate on $\partial \mathbb{D}^2$, so by the Jordan Curve Theorem $|e_3 \cap e_4|$ is even; since simplicity gives $|e_3 \cap e_4| \le 1$, we get $|e_3 \cap e_4| = 0$. $\square$

2. **(Universal 4-Subset Simple-Drawing Cap.)** *For every finite simple graph $G = (V, E)$ and every simple drawing $D$ of $G$,*
   $$\operatorname{cr}(D) \;\le\; \operatorname{cr}_{\max}(G) \;\le\; \tau_4(G) \;:=\; \#\Big\{Q \in \binom{V(G)}{4} : G[Q] \supseteq 2K_2\Big\} \;\le\; \binom{|V(G)|}{4}.$$

   *Proof.* Every crossing in $D$ occurs between two vertex-disjoint edges, determining a unique $4$-subset $Q \in \binom{V(G)}{4}$ with $G[Q] \supseteq 2K_2$. No $4$-subset $Q$ can carry two crossings, because repeated crossings of a single matching are forbidden by simplicity, and any two distinct perfect matchings on $4$ vertices have union $C_4$, which would give a simple drawing of $C_4$ with $\ge 2$ crossings, contradicting Part 1. Hence the map $\text{crossing} \mapsto Q$ is injective into $\tau_4(G)$ (abstract counting core in Lean 4: `simple_4subset_cap`). $\square$

3. **(Sharpness for Every Complete Multipartite Graph.)** *For every complete $t$-partite graph $G = K_{x_1, \dots, x_t}$ ($t \ge 2$, $S = \sum_{i=1}^t x_i$),*
   $$\operatorname{cr}_{\max}(K_{x_1, \dots, x_t}) \;=\; \tau_4(K_{x_1, \dots, x_t}) \;=\; \binom{S}{4} - \sum_{i=1}^t \binom{x_i}{4} - \sum_{i=1}^t \binom{x_i}{3}(S - x_i).$$
   *In particular, for complete bipartite graphs $G = K_{m, n}$, $\operatorname{cr}_{\max}(K_{m, n}) = \binom{m}{2}\binom{n}{2}$ is SHARP (over simple drawings).*

   *Proof.* A $4$-subset $Q$ of $K_{x_1, \dots, x_t}$ fails to contain $2K_2$ if and only if some part contains all $4$ vertices of $Q$ (inducing $\overline{K}_4$) or $3$ vertices of $Q$ (inducing $K_{1,3}$), giving the exact formula for $\tau_4$. For sharpness, place all $S$ vertices in **generic** convex position on a circle (perturbing angles slightly if needed so that no three chords are concurrent, excluding triple crossings while preserving the cyclic order) with each part $V_i$ forming a contiguous arc, and draw every edge as a straight chord. This produces a simple drawing. For any $4$-subset $Q = \{i < j < k < l\}$ in cyclic order:
   - if $Q$ has $1$ vertex from each of $4$ parts, all $6$ edges exist and $(i,k)$ crosses $(j,l)$;
   - if $Q$ has $2$ vertices from $V_a$ and $2$ from $V_b$, contiguity places them as $(a_1, a_2, b_1, b_2)$ (up to cyclic shift), so $(a_1, b_1)$ crosses $(a_2, b_2)$;
   - if $Q$ has $2$ vertices from $V_a$, $1$ from $V_b$, $1$ from $V_c$, contiguity places them as $(a_1, a_2, b, c)$ (up to cyclic shift), so the missing edge $(a_1, a_2)$ lies on the boundary and the two diagonals $(a_1, b)$ and $(a_2, c)$ both belong to $G$ and cross.
   Thus **every** $4$-subset with $G[Q] \supseteq 2K_2$ contributes exactly $1$ crossing, attaining $\tau_4(K_{x_1, \dots, x_t})$ identically (verified directly across 34 multipartite families / 11,327 four-subsets in Section 2 of the Python verifier). $\square$

### Theorem 2 (General Join-Graph Even-Step Horizon Collapse)
*Let $G$ be any finite simple graph on $S \ge 1$ vertices, $c_0, c_1 \in \mathbb{Z}$, and $f(n) = c_0 + c_1 n + Z(S, n)$. For **every integer $r \ge 1$** ($n = 2r \ge 2$) satisfying $2r \ge \operatorname{cr}_{\max}(G) - c_0 + 2$ (in particular, $2r \ge \tau_4(G) - c_0 + 2$),*
$$\operatorname{cr}(G + \overline{K}_{2r - 1}) \ge f(2r - 1) \;\;\land\;\; \operatorname{cr}(K_{S, 2r}) \ge Z(S, 2r) \quad\Longrightarrow\quad \operatorname{cr}(G + \overline{K}_{2r}) \ge f(2r).$$

*Proof (Lean 4 algebraic core: `join_even_horizon_collapse`).* Choose a simple optimal drawing $D$ of $G + \overline{K}_{2r}$ (achieving $\operatorname{cr}(D) = \operatorname{cr}(G + \overline{K}_{2r})$ by standard arc-swap elimination of self-, adjacent-, and double-crossings). Its restriction $D[G]$ is simple, so $X_0 \le \operatorname{cr}_{\max}(G) \le \tau_4(G)$. If $\operatorname{cr}(D) = f(2r) - L$ with $L \ge 1$, Theorem 1 yields $2r - 1 \le (2r - 1)L \le X_0 - c_0 \le \operatorname{cr}_{\max}(G) - c_0$, contradicting $2r \ge \operatorname{cr}_{\max}(G) - c_0 + 2$. $\square$

---

## 2. Specialization to Complete Tripartite Graphs $K_{2a, 2b, 2r}$ & $K_{2, m, 2r}$ (and Exact Parity Obstruction)

### Theorem 3 (General Even-Part Tripartite Horizon Collapse)
1. **Exact Identity (all $a, b \ge 1$, all $n \ge 0$, even AND odd; Lean 4: `Htri_even_even_eq_fJoin`):**
   $$H(2a, 2b, n) \;=\; Z(2a, 2b) + n\big(b\,z(2a) + a\,z(2b)\big) + Z(2a + 2b, n) \;=\; Z(2a, 2b) + ab(a + b - 2)\,n + Z(2a + 2b, n).$$
2. **Sharp Simple-Drawing Excess Cap (Lean 4: `Fmax_even_even_formula`):**
   $$F_{\max}(2a, 2b) \;:=\; \binom{2a}{2}\binom{2b}{2} - Z(2a, 2b) \;=\; ab(3ab - a - b).$$
3. **Unconditional Proof of the Even-Step Implication Above the Cap Horizon (Lean 4 lower-bound core: `even_part_tripartite_horizon_collapse`):**
   For **every** $a, b, r \ge 1$ with $2r \ge ab(3ab - a - b) + 2$, the lower-bound implication
   $$\operatorname{cr}(K_{2a, 2b, 2r - 1}) \ge H(2a, 2b, 2r - 1) \;\;\land\;\; \operatorname{cr}(K_{2a + 2b, 2r}) \ge Z(2a + 2b, 2r) \quad\Longrightarrow\quad \operatorname{cr}(K_{2a, 2b, 2r}) \ge H(2a, 2b, 2r)$$
   holds with **zero** computer assistance and **zero** assumption that $\operatorname{cr}(K_{2a, 2b}) \ge Z(2a, 2b)$ (note that the two displayed antecedents remain required hypotheses). Combining this lower inequality with the established Harborth (1971) / Gethner–Hogben–Lidický–Pfender–Ruiz–Young (2017) upper-bound drawing $\operatorname{cr}(K_{l,m,n}) \le H(l,m,n)$ yields exact equality $\operatorname{cr}(K_{2a, 2b, 2r}) = H(2a, 2b, 2r)$.
4. **All $K_{2, m, 2r}$ (both even AND odd $m \ge 1$; Lean 4 lower-bound core: `two_part_tripartite_horizon_collapse`):**
   Since $z(2) = 0$, $H(2, m, n) = z(m)\,n + Z(2 + m, n)$ for all $n \ge 0$, and $F_{\max}(2, m) = \binom{m}{2}$, so the same lower-bound (and hence equality) implication holds for every $r \ge 1$ with $2r \ge \binom{m}{2} + 2$ (including $m = 1$, where the threshold is $2$).

### Table of Cap-Based Sufficient Horizons $N_0(2a, 2b) = 2\lceil (F_{\max} + 2)/2 \rceil$

*(Note: each $N_0(2a, 2b)$ is the exact threshold of this cap-based contradiction method; it is a proved sufficient threshold, not a proved minimal threshold for the actual graph implication.)*

| Family | $S = 2a + 2b$ | $Z(2a, 2b)$ | $\operatorname{cr}_{\max}(K_{2a, 2b}) = \binom{2a}{2}\binom{2b}{2}$ | $F_{\max}(2a, 2b)$ | **Cap-Based Horizon $2r \ge N_0$** | Old Thm 6.58 (`2 * cap`) |
|---|---:|---:|---:|---:|---:|---:|
| **$K_{2, 2, 2r}$** | $4$ | $0$ | $1$ | $1$ | **$2r \ge 4$** | $2r \ge 4$ |
| **$K_{2, 4, 2r}$** | $6$ | $0$ | $6$ | $6$ | **$2r \ge 8$** | $2r \ge 14$ |
| **$K_{2, 6, 2r}$** | $8$ | $0$ | $15$ | $15$ | **$2r \ge 18$** | $2r \ge 32$ |
| **$K_{4, 4, 2r}$** | $8$ | $4$ | $36$ | $32$ | **$2r \ge 34$** | $2r \ge 70$ |
| **$K_{4, 6, 2r}$** | $10$ | $12$ | $90$ | $78$ | **$2r \ge 80$** | $2r \ge 170$ |
| **$K_{6, 6, 2r}$** | $12$ | $36$ | $225$ | $189$ | **$2r \ge 192$** | $2r \ge 416$ |

### Proposition 1 (Exact Parity Classification — Why Odd Parts Fail 1-Step Collapse)
1. **Algebraic Identity (all $l, m, r \in \mathbb{Z}$; Lean 4: `tripartite_even_step_parity_excess`):**
   $$2r\big(H(l, m, 2r) - H(l, m, 2r - 1)\big) - \big(H(l, m, 2r) - Z(l, m) + Z(l + m, 2r)\big) \;=\; r\Big(z(l)(m \bmod 2) + z(m)(l \bmod 2)\Big).$$
2. **Exact Classification for Positive Integers ($l, m, r \ge 1$; Lean 4: `tripartite_even_step_parity_excess_eq_zero_iff`):**
   For **all positive integers $l, m, r \ge 1$**, the right-hand side vanishes if and only if $l, m$ are both even, or one of $l, m$ equals $2$, or $l = m = 1$ (the full disjunction is unchanged if the last clause $l = m = 1$ is written as $\max(l, m) \le 2$, since the preceding cases already cover $l = 2$ and $m = 2$). For $K_{3, 3, 2r}$ and $K_{3, 4, 2r}$, the right-hand side equals $+2r$, adding $+2r$ to the upper bound on $(2r - 1)L$ and making pure 1-vertex deletion vacuous at $L = 1$.

---

## 3. Remark on Complete $k$-Partite Graphs ($k \ge 4$)

We intentionally **do not** invent or assume an unverified general closed-form $k$-partite Harborth conjecture for $k \ge 4$ (where even $K_{1, \dots, 1} = K_k$ reduces to Guy's conjecture, which has a distinct $4$-part structure). Instead, Theorem 2 already handles **every** complete $k$-partite graph $K_{x_1, \dots, x_{k-1}, 2r} = K_{x_1, \dots, x_{k-1}} + \overline{K}_{2r}$ whenever a proved or conjectured formula for $K_{x_1, \dots, x_{k-1}, n}$ takes the linear-plus-Zarankiewicz form $f(n) = c_0 + c_1 n + Z(S, n)$ ($S = \sum_{i=1}^{k-1} x_i$), with the sharp simple-drawing cap $\tau_4(K_{x_1, \dots, x_{k-1}})$ of Lemma 1(3).

*Concrete $k = 4$ illustration:* For $G = K_{2, 2, 2}$ (the planar octahedron, $S = 6$, $c_0 = 0$), Lemma 1(3) gives $\operatorname{cr}_{\max}(K_{2, 2, 2}) = \tau_4(K_{2, 2, 2}) = \binom{6}{4} = 15$. Thus for any target formula of the form $f(n) = c_1 n + Z(6, n)$ (e.g. $3n + Z(6, n)$), Theorem 2 yields an unconditional proof of the even-step implication for every even $2r \ge 18$ directly from $f(2r - 1)$ and Kleitman's $\operatorname{cr}(K_{6, 2r}) = Z(6, 2r)$.

---

## 4. Mission 3B: All-$n$ Conditional Bridge Analysis for $K_{4, 4, n}$ (Gap $2r \in \{10, \dots, 32\}$, Odd $n$, and $K_{3, 4, n}$ Status)

### 4.1 The Even Gap $2r \in \{10, 12, \dots, 32\}$ for $K_{4, 4, 2r}$: Exact Continuous Uncoupled-LP Ceiling
At least $34$ ($2r \ge 34$), Theorem 3 closes $K_{4, 4, 2r}$ from $K_{4, 4, 2r - 1} \ge H$ and $K_{8, 2r} \ge Z$ in 6 lines. At $n = 8$ (together with prior `[1-ref]` $K_{4,4,4..7}$), `#128` (`[1-ref]`) already establishes $\operatorname{cr}(K_{4, 4, 8}) = 212$ unconditionally. For the remaining finite gap $2r \in \{10, 12, \dots, 32\}$ ($12$ even values), Theorem 1 restricts $F = X_{AB} - 4 \in [2r - 1, 32]$ with $F + 1 \le W_{2r} \le 2F - (2r - 2)$.

Can the purely **uncoupled continuous crossing-matrix LP** (using `PHI_FREE`, `TRI_UNC_MAP`, `MIN_CR_S`, `#127` Section 4's $W_7 - E_7 \le 9$, all subset bounds $Z(8, k)$ for $3 \le k \le 2r$, and 1-vertex deletion $C(S_{2r-1}) \ge Z(8, 2r-1) + W(S_{2r-1}) - F$) close $2r \in \{10, \dots, 32\}$? **No — we prove an exact continuous-relaxation obstruction across the entire gap:**

- **Exact Continuous-LP Obstruction on $w = (1^{2r})$ at $F = 2r - 1$ (PROVED, Section 3 of verifier):**
  For **every** even $n = 2r \in \{8, 10, \dots, 32\}$ (so $F = 2r - 1 \le 32$ lies within the simple-drawing host cap $F_{\max}(4,4) = 32$), the constant crossing matrix $c_{ij} \equiv \frac{12(r - 1)}{2r - 1}$ on $w = (1, 1, \dots, 1)$ at $F = 2r - 1$ ($W_{2r} = 2r = F + 1$) has total sum $\binom{2r}{2} c_{ij} = Z(8, 2r)$ ($E_{2r} = 0$, strictly below the required $Z(8, 2r) + 1$) while simultaneously satisfying **every** constraint of the stated continuous LP:
  - $\frac{Z(8, k)}{\binom{k}{2}} \le \frac{12(r-1)}{2r-1}$ for every $3 \le k \le 2r$ (since $Z(8, 2m-1)/\binom{2m-1}{2} = Z(8, 2m)/\binom{2m}{2} = 6 - \frac{6}{2m-1}$ is monotone increasing);
  - $c_{ij} \ge \frac{36}{7} > 4 = \mathrm{inv\_free}[2]$ (`PHI_FREE`), $3 c_{ij} \ge \frac{108}{7} > 13$ (`TRI_UNC(1,1,1)`), $6 c_{ij} \ge \frac{216}{7} > 26$ (`MIN_CR_S[4]`), $21 c_{ij} \ge 108 = \max(108, 108 + 7 - 9)$ (`W_7 - E_7 <= 9`);
  - 1-vertex deletion: $\binom{2r-1}{2} c_{ij} = Z(8, 2r - 1) = Z(8, 2r - 1) + (2r - 1) - F$.

  *(Scope note: this is a continuous-relaxation obstruction — it does not assert feasibility for integer crossing matrices or actual drawings. For $2r \ge 34$, $F = 2r - 1 > 32$ exceeds the host cap $F_{\max}(4, 4) = 32$, so there is no conflict with Theorem 3. Closing the finite gap $2r \in \{10, \dots, 32\}$ requires information beyond this continuous relaxation, such as integrality, additional subset inequalities, or star-/rotation-level geometry as used in `#128` Section 4 for $K_{4, 4, 8}$.)*

### 4.2 Structural Barriers for Odd $n = 2r + 1$ ($K_{4, 4, 2r + 1}$)
1. **Exact Odd-Step $+z(S) r$ Jump Barrier (PROVED, Lean 4: `join_odd_step_jump`):**
   Applying the exact same 1-vertex deletion averaging to $G + \overline{K}_{2r + 1}$ yields
   $$2r\,L + \big(X_2 - Z(S, 2r + 1)\big) \;\le\; (X_0 - c_0) + z(S)\,r.$$
   For $K_{4, 4, 2r + 1}$ ($S = 8$, $z(8) = 12$), this gives $2r L + E_{2r + 1} \le F + 12 r$, so at $L = 1$ we obtain only $E_{2r + 1} \le F + 10 r$ — supplying no useful growing positive lower bound on $F$ (in sharp contrast to even $2r$, where the jump vanishes and forces $F \ge 2r - 1$).
2. **Exact 28-Rotation Rational Non-Copositivity of Woodall's $D_8 - 6J$ (`461/77 < 6`, PROVED, Section 4 of verifier):**
   Let $D_8 \in \mathbb{Z}_{\ge 0}^{5040 \times 5040}$ be Woodall's exact pairwise $K_{2, 8}$ cyclic-rotation antidistance matrix (verified via exact cyclic adjacent-transposition BFS on all $7! = 5{,}040$ cyclic orders and cross-checked against cut-inversion minimum on all $784$ witness pairs).
   Splitting each of the $7$ cyclic orders of the $D_6$ witness (`416/139 < 3`) into $4$ rotations by cloning vertices $1 \mapsto \{1, 6\}$ and $5 \mapsto \{5, 7\}$ in all $4$ local orderings yields $28$ distinct rotations of $\{0, \dots, 7\}$. Assigning equal quarter-weights within each $4$-group from the $7$-group probability vector
   $$\mathbf{w}_7 \;=\; \left(\frac{19}{77},\; \frac{17}{154},\; \frac{4}{77},\; \frac{17}{154},\; \frac{9}{77},\; \frac{19}{77},\; \frac{9}{77}\right)$$
   produces a nonnegative probability vector $\mathbf{y} \in \Delta_{5039}$ with **exactly $28$ positive coordinates** (and zeros elsewhere), satisfying **support stationarity** $D_{28}\mathbf{y} = \frac{461}{77}\mathbf{1}$ across all $28$ supported rows (note: this certifies stationarity on the $28$-coordinate support, not global KKT optimality on $\Delta_{5039}$), with exact rational quadratic value
   $$\mathbf{y}^T D_8 \mathbf{y} \;=\; \frac{461}{77} \;=\; 6 - \frac{1}{77} \;\approx\; 5.9870129870 \;<\; 6.$$
   - **Even discrete multisets ($N = 616 t$, $t \in \mathbb{Z}_{\ge 1}$):** Scaling by $616 t$ (four copies of $(38, 17, 8, 17, 18, 38, 18)t$) yields an explicit $616 t$-vertex rotation multiset whose pairwise Woodall antisum satisfies, for every integer $t \ge 1$,
     $$A_t \;=\; 1{,}135{,}904\, t^2 - 3{,}696\, t \;=\; Z(8, 616 t) - 2{,}464\, t^2 \;<\; Z(8, 616 t)$$
     (at $t = 1$: `1,132,208 < 1,134,672`, deficit `-2,464`).
   - **Odd discrete multisets ($N' = 616 t + 1$, $t \in \mathbb{Z}_{\ge 1}$):** Adding one copy of any supported rotation to the $616 t$-element multiset adds exactly $3{,}688\, t$ to the antisum (verified for all $28$ choices of added rotation), yielding for every integer $t \ge 1$
     $$A'_t \;=\; 1{,}135{,}904\, t^2 - 8\, t \;=\; Z(8, 616 t + 1) - 2{,}464\, t^2 - 8\, t \;<\; Z(8, 616 t + 1)$$
     (at $t = 1$, $N' = 617$: `1,135,896 < 1,138,368`, deficit `-2,472`).

   Thus $D_8 - 6J$ is **strictly non-copositive** on $\mathbb{R}_{\ge 0}^{5040}$: no universal certificate based solely on unconstrained pairwise Woodall $D_8$ distances can certify $\operatorname{cr}(K_{8, n}) \ge Z(8, n)$ (for even or odd $n$) without additional higher-order ($K_{8, k}$, $k \ge 3$) or side-constrained inequalities (note: this does not exclude stronger SDP formulations incorporating additional valid constraints).

### 4.3 Summary of Known $K_{3, 4, n}$ Status (External Project Context — Not Re-Certified Here)
Per external project records (`neon/harborth/STATE.md` and `MEMO_K34N_CLASSICAL_CR_CONVERSION_DESIGN.md`; cited for scope context and not independently re-verified by this package):
- Conditional (`[SS]` Thm 2) exact `iocr` results exist for $K_{3, 4, 4..10}$ and high-coverage all-$n$ `iocr` strata; a zero-`[SS]` classical conversion plan for $K_{3, 4, 4..10}$ is recorded in `MEMO_K34N_CLASSICAL_CR_CONVERSION_DESIGN.md`.
- By Proposition 1 above, $K_{3, 4, 2r}$ has a $+2r$ parity excess ($z(4)(3 \bmod 2) = 2$), so 1-step even-part horizon collapse does **not** apply to $K_{3, 4, 2r}$.

---

## 5. Formalization Scope, Abstraction Boundaries, & Verification Logs

### 5.1 Lean 4.33.1 Abstraction Boundaries (Explicit Disclosure)
The Lean 4.33.1 module `EvenPartHorizonCollapse.lean` kernel-verifies the **algebraic and combinatorial cores** of Theorems 1–3, Proposition 1 (both identity and positive-integer iff), and the odd-step jump barrier, with the following explicit abstraction boundaries:
1. `JoinDrawing` is an abstract record of natural-number crossing counts (`X₀`, `x₁`, `c₂`); it does not formalize graphs, topological embeddings, or drawings on $S^2$.
2. `simple_4subset_cap` assumes the injectivity hypothesis `Set.InjOn quad X`; it does not prove the topological $C_4$ single-crossing lemma (proved in prose in Lemma 1(1)).
3. `tau4_bipartite_card` proves `|(Fin m).powersetCard 2 ×ˢ (Fin n).powersetCard 2| = C(m, 2) * C(n, 2)` without formally identifying that product with graph-defined $\tau_4(K_{m,n})$.
4. The Lean module proves the lower-bound inequalities (`Htri ... ≤ D.total`), and does **not** formalize the multipartite convex sharpness construction, the Harborth upper-bound drawing needed for equality (`=`), or the continuous-LP / Woodall $D_8$ barriers (general multipartite sharpness is proved in prose in Lemma 1(3); the Harborth upper-bound drawing is cited from Harborth 1971 / Gethner et al. 2017; finite sharpness instances, the continuous-LP obstruction, and the Woodall $D_8$ witness are verified in `verify_even_part_horizon_collapse.py`).

### 5.2 Pure-Python Stdlib Exact Verifier (`206 ms`, zero floats / `/` / `assert`)
```text
python3 -B -O -W error neon/harborth/scripts/verify_even_part_horizon_collapse.py

=== Section 1: Exact Identities, Horizon Table, Parity Excess, & Odd-Step Jump ===
  [PASS] Even-even (5904), K_{2,m,n} (820), parity-excess (2160), odd-jump (2160), & 6 concrete horizons verified (26 ms)
=== Section 2: Exact Convex Contiguous-Arc Sharpness (cr_max == tau_4) ===
  [PASS] 34 complete multipartite families (11327 4-subsets): 100% match cr(convex) == tau_4 == closed-form formula (9 ms)
=== Section 3: Exact Continuous Uncoupled-LP Ceiling on K_{4,4,2r} (2r = 8..32) ===
  [PASS] Uniform w=(1^{2r}) exact Fraction continuous-LP feasibility verified for all 2r in 8..32 (0 ms)
=== Section 4: Exact Rational Non-Copositivity of Woodall D_8 - 6J (461/77 < 6) ===
  [PASS] Exact 5,040-rotation BFS D_8 verified; 28-rotation y^T D_8 y == 461/77 < 6 (support-stationary=True); N=616 pair_sum=1132208 = Z(8,616) - 2464; N=617 pair_sum=1135896 = Z(8,617) - 2472 (170 ms)
====================================================================================
ALL 4 SECTIONS PASSED: EVEN-PART HORIZON COLLAPSE & BARRIERS VERIFIED (206 ms)!
====================================================================================
```

### 5.3 Lean 4.33.1 Kernel Verification (`0` `sorryAx`, `0` `native_decide`, `0` custom axioms)
Command: `neon/harborth/lean/check_lean.sh -o neon/harborth/lean/build/EvenPartHorizonCollapse.olean neon/harborth/lean/MainConjecture/EvenPartHorizonCollapse.lean`
All `12/12` headline theorems depend strictly on standard axioms (`[propext, Classical.choice, Quot.sound]` or empty `[]`):
- `join_even_step_reduction`
- `join_even_horizon_collapse`
- `simple_4subset_cap`
- `tau4_bipartite_card`
- `Fmax_even_even_formula`
- `even_part_tripartite_horizon_collapse`
- `two_part_tripartite_horizon_collapse`
- `concrete_horizons_certified`
- `K44_2r_horizon_collapse_ge_34`
- `tripartite_even_step_parity_excess`
- `tripartite_even_step_parity_excess_eq_zero_iff`
- `join_odd_step_jump`
