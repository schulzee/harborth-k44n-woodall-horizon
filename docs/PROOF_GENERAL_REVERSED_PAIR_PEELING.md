# General Reversed-Pair Peeling for Complete Tripartite Graphs

**Status:** Pure-mathematics proof (`0` computer dependence, `0` unrefereed 2026 preprint dependencies; uses only the Jordan Curve Theorem, Kleitman's/Zarankiewicz's classical $\operatorname{cr}(K_{3,N}) = z(N)$, and elementary integer quadratic inequalities).  
**Lean 4 formalization:** `neon/harborth/lean/MainConjecture/GeneralReversedPairPeeling.lean` (verifies Lemma 1 over $\mathbb{Z}$, the inequality portion of Lemma 2 for all $l, m \ge 1$ and all subsets $A$ of size $l$, and the conditional algebraic implication of Theorem 1 assuming the geometric/disjointness crossing decomposition, with zero `sorry` and axioms `[propext, Classical.choice, Quot.sound]`; Lemma 3, the crossing partition, equality attainment in Lemma 2, and $\operatorname{cr}(K_{3,N}) = z(N)$ are proved here in prose).  
**Epistemic / AI-Provenance Notice:** Developed with AI assistance; not yet peer-reviewed by a human mathematician.

---

## 1. Notation and Main Theorem

For any integer $k \ge 0$, define the Zarankiewicz factor
$$z(k) := \left\lfloor \frac{k}{2} \right\rfloor \left\lfloor \frac{k - 1}{2} \right\rfloor, \qquad Z(a, b) := z(a)\,z(b).$$
For positive integers $l, m, n \ge 1$, Harborth's (1971) conjectured crossing number for the complete tripartite graph $K_{l,m,n}$ (with tripartition $(A, B, C)$, $|A|=l$, $|B|=m$, $|C|=n$, $s = l + m + n$) is
$$H(l, m, n) = Z(l, m + n) + Z(m, l + n) + Z(n, l + m) - Z(l, m) - Z(l, n) - Z(m, n),$$
with the convention $H(l, m, 0) := Z(l, m)$ for $K_{l, m, 0} = K_{l, m}$.

A **good drawing** $D$ of a graph $G$ in the sphere $S^2$ is a drawing in which each edge is a simple Jordan arc whose open interior avoids all vertices, no two adjacent edges cross, any two independent edges intersect in at most one point (which must be a proper transverse crossing, not a tangency), and no three edges meet at a common interior crossing point. For two vertices $u, v \in C$ of $K_{l,m,n}$, let $S_u$ and $S_v$ denote their incident stars (each of degree $l + m$ into $A \cup B$), and let $c_{uv}(D)$ denote the number of crossings between edges of $S_u$ and edges of $S_v$.

### Theorem 1 (General Reversed-Pair Peeling)
*Let $l, m \ge 1$ and $n \ge 2$, and let $D$ be any good drawing of $K_{l,m,n}$ on $S^2$. If there exist two distinct vertices $u, v \in C$ whose stars do not cross ($c_{uv}(D) = 0$), then*
$$\operatorname{cr}(D) \;\ge\; \operatorname{cr}\!\bigl(D - \{u, v\}\bigr) + (n - 2)\,z(l + m) + m\,z(l) + l\,z(m) \;=\; \operatorname{cr}\!\bigl(D - \{u, v\}\bigr) + \bigl(H(l, m, n) - H(l, m, n - 2)\bigr).$$

### Corollary 2 (Non-Zero Pair Crossing in Minimal Counterexamples)
*Let $(l, m, n)$ be any triple with $l, m \ge 1, n \ge 2$ such that $\operatorname{cr}(K_{l, m, n-2}) \ge H(l, m, n-2)$ (for $n = 2$, this means $\operatorname{cr}(K_{l, m}) \ge Z(l, m)$). Then every good drawing $D$ of $K_{l, m, n}$ with $\operatorname{cr}(D) < H(l, m, n)$ satisfies $c_{uv}(D) \ge 1$ for every pair of distinct vertices $u, v \in C$. In particular, in any vertex-minimal counterexample to Harborth's conjecture for complete tripartite graphs, every two stars in the same color class of size at least $2$ cross at least once (assuming $\operatorname{cr}(K_{l,m}) \ge Z(l,m)$ for the $n=2$ case, and unconditionally for all parts of size at least $3$).*

---

## 2. Three Elementary Lemmas

### Lemma 1 (Exact Two-Step Harborth Difference)
*For every $l, m \ge 1$ and $n \ge 2$,*
$$H(l, m, n) - H(l, m, n - 2) \;=\; (n - 2)\,z(l + m) + m\,z(l) + l\,z(m).$$

**Proof.** For every integer $k \ge 2$, we have $z(k) - z(k - 2) = k - 2$:
- If $k = 2r$, then $z(2r) - z(2r - 2) = r(r - 1) - (r - 1)(r - 2) = 2r - 2 = k - 2$.
- If $k = 2r + 1$, then $z(2r + 1) - z(2r - 1) = r^2 - (r - 1)^2 = 2r - 1 = k - 2$.

Applying this identity to $z(m + n) - z(m + n - 2) = m + n - 2$, $z(l + n) - z(l + n - 2) = l + n - 2$, and $z(n) - z(n - 2) = n - 2$ (noting that at $n = 2$, $z(0) = 0$ and $H(l, m, 0) = Z(l, m)$ matches the formula identically) gives
\begin{align*}
H(l, m, n) - H(l, m, n - 2)
&= z(l)(m + n - 2) + z(m)(l + n - 2) + z(l + m)(n - 2) - z(l)(n - 2) - z(m)(n - 2) \\
&= (n - 2)\,z(l + m) + m\,z(l) + l\,z(m). \qquad \square
\end{align*}

---

### Lemma 2 (Cycle-Lune Minimum Lemma)
*Let $N = l + m \ge 2$ ($l, m \ge 1$), and let $A \sqcup B = \mathbb{Z}/N\mathbb{Z}$ be any partition of the $N$ vertices of the cycle $C_N$ with $|A| = l$ and $|B| = m$. Writing $\operatorname{dist}_{C_N}(a, b) := \min\bigl((b - a) \bmod N,\, (a - b) \bmod N\bigr) \in \{1, \dots, \lfloor N/2 \rfloor\}$, we have*
$$\sum_{a \in A} \sum_{b \in B} \bigl(\operatorname{dist}_{C_N}(a, b) - 1\bigr) \;\ge\; m\,z(l) + l\,z(m).$$
*Moreover, equality is attained by the explicit four-block cyclic word $A^{\lfloor l/2 \rfloor}\, B^{\lfloor m/2 \rfloor}\, A^{\lceil l/2 \rceil}\, B^{\lceil m/2 \rceil}$ around $C_N$ (permitting empty blocks when $l = 1$ or $m = 1$).*

**Proof.** For any contiguous arc $I \subset \mathbb{Z}/N\mathbb{Z}$ of length $k := \lfloor N/2 \rfloor$, let $a(I) := |A \cap I|$. Then $|B \cap I| = k - a(I)$, $|A \setminus I| = l - a(I)$, and $|B \setminus I| = m - k + a(I)$, so the number of $A$–$B$ pairs separated by the cut $(I, (\mathbb{Z}/N\mathbb{Z}) \setminus I)$ is
$$f\bigl(a(I)\bigr) := a(I)\bigl(m - k + a(I)\bigr) + \bigl(l - a(I)\bigr)\bigl(k - a(I)\bigr) = 2 a(I)^2 + (m - l - 2k)\,a(I) + l k.$$
We consider the parity of $N = l + m$.

**Case 1: $N = 2k$ is even.**  
Pair opposite $k$-arcs into the $k$ diameter cuts $\{I_r, \overline{I_r}\}$ ($r = 0, \dots, k - 1$, where $I_r = \{r, r+1, \dots, r+k-1\}$). Any two vertices $a, b \in \mathbb{Z}/2k\mathbb{Z}$ at cyclic distance $d = \operatorname{dist}_{C_{2k}}(a, b) \in \{1, \dots, k\}$ are separated by **exact $d$** of these $k$ diameter cuts. Hence
$$\sum_{a \in A}\sum_{b \in B} \operatorname{dist}_{C_{2k}}(a, b) \;=\; \sum_{r=0}^{k-1} f\bigl(a(I_r)\bigr).$$
Since $2k = l + m$, we have $m - l - 2k = -2l$, so $f(a) = 2a^2 - 2la + lk$.
- **Subcase 1a ($l = 2p$, $m = 2q$ even; $k = p + q$):** For every integer $a$,
  $$f(a) - 2pq \;=\; 2a^2 - 4pa + 2p(p+q) - 2pq \;=\; 2(a - p)^2 \;\ge\; 0.$$
  Summing over $r = 0, \dots, k-1$ and subtracting $lm = 4pq$ yields
  $$\sum_{a \in A}\sum_{b \in B}\bigl(\operatorname{dist}_{C_{2k}}(a, b) - 1\bigr) \;\ge\; (p + q)(2pq) - 4pq \;=\; 2q\,p(p-1) + 2p\,q(q-1) \;=\; m\,z(l) + l\,z(m).$$
- **Subcase 1b ($l = 2p+1$, $m = 2q+1$ odd; $k = p + q + 1$):** For every integer $a$, the product of two consecutive integers $(a - p)(a - p - 1)$ is nonnegative, so
  $$f(a) - (2pq + p + q + 1) \;=\; 2a^2 - 2(2p+1)a + (2p+1)(p+q+1) - (2pq+p+q+1) \;=\; 2(a - p)(a - p - 1) \;\ge\; 0.$$
  Summing over $r = 0, \dots, k-1$ and subtracting $lm = (2p+1)(2q+1)$ yields
  \begin{align*}
  \sum_{a \in A}\sum_{b \in B}\bigl(\operatorname{dist}_{C_{2k}}(a, b) - 1\bigr)
  &\ge (p + q + 1)(2pq + p + q + 1) - (4pq + 2p + 2q + 1) \\
  &= 2p^2 q + 2p q^2 + p^2 + q^2 \;=\; (2q + 1)p^2 + (2p + 1)q^2 \;=\; m\,z(l) + l\,z(m).
  \end{align*}

**Case 2: $N = 2k + 1$ is odd.**  
By symmetry of $A$ and $B$, assume without loss of generality that $l = 2p$ is even and $m = 2q + 1$ is odd (so $k = p + q$ and $N = 2p + 2q + 1$). Consider all $N$ contiguous $k$-arcs $I_r = \{r, r+1, \dots, r+k-1\}$ ($r = 0, \dots, N-1$). Any two vertices $a, b \in \mathbb{Z}/N\mathbb{Z}$ at cyclic distance $d = \operatorname{dist}_{C_N}(a, b) \in \{1, \dots, k\}$ are separated by **exact $2d$** of the $N$ cuts $(I_r, \overline{I_r})$ (specifically, $d$ cuts with $a \in I_r, b \notin I_r$ and $d$ cuts with $b \in I_r, a \notin I_r$). Hence
$$2 \sum_{a \in A}\sum_{b \in B} \operatorname{dist}_{C_N}(a, b) \;=\; \sum_{r=0}^{N-1} f\bigl(a(I_r)\bigr).$$
Here $m - l - 2k = (2q + 1) - 2p - 2(p + q) = 1 - 4p$, so $f(a) = 2a^2 - (4p - 1)a + 2p(p + q)$ and $f(p) = 2pq + p$. For every integer $a \in \mathbb{Z}$, again using $(a - p)(a - p + 1) \ge 0$, we have the exact identity
$$f(a) - f(p) - (p - a) \;=\; 2(a - p)(a - p + 1) \;\ge\; 0,$$
i.e. $f(a) \ge (2pq + p) + (p - a)$. Every vertex of $A$ lies in exactly $k$ of the $N$ arcs $I_r$, so $\sum_{r=0}^{N-1} a(I_r) = k l = 2p(p + q) = Np - p$, whence $\sum_{r=0}^{N-1} (p - a(I_r)) = p$. Summing over $r = 0, \dots, N-1$ gives
$$2 \sum_{a \in A}\sum_{b \in B} \operatorname{dist}_{C_N}(a, b) \;\ge\; N(2pq + p) + p \;=\; (2p + 2q + 1)(2pq + p) + p \;=\; 4p^2 q + 4p q^2 + 4pq + 2p^2 + 2p.$$
Dividing by $2$ and subtracting $lm = 2p(2q + 1) = 4pq + 2p$ yields
$$\sum_{a \in A}\sum_{b \in B}\bigl(\operatorname{dist}_{C_N}(a, b) - 1\bigr) \;\ge\; 2p^2 q + 2p q^2 - 2pq + p^2 - p \;=\; (2q + 1)p(p - 1) + 2p q^2 \;=\; m\,z(l) + l\,z(m).$$

Finally, in the explicit four-block cyclic word $A^{\lfloor l/2 \rfloor} B^{\lfloor m/2 \rfloor} A^{\lceil l/2 \rceil} B^{\lceil m/2 \rceil}$ on $C_N$ (with empty blocks permitted when $l = 1$ or $m = 1$), every $k$-arc achieves $a(I_r) = p$ in Subcase 1a, $a(I_r) \in \{p, p+1\}$ in Subcase 1b, and $a(I_r) \in \{p-1, p\}$ in Case 2 (and symmetrically $a(I_r) \in \{p, p+1\}$ when $l$ is odd and $m$ is even), making every quadratic slack term vanish identically and giving exact equality. $\square$

---

### Lemma 3 (Lune Crossing Lower Bound for Non-Crossing Stars)
*Let $D$ be a good drawing of $K_{l, m, 2}$ on $S^2$ with parts $(A, B, \{u, v\})$ ($l, m \ge 1$) such that $c_{uv}(D) = 0$. Then the number of crossings in $D$ between edges of $E(A, B)$ and edges of $S_u \cup S_v$ is at least $m\,z(l) + l\,z(m)$.*

**Proof.** Let $N = l + m \ge 2$. Since $D$ is a good drawing and $c_{uv}(D) = 0$, no two edges of $S_u \cup S_v$ cross, so the subdrawing $H_0$ with edge set $S_u \cup S_v$ is a **planar** (crossing-free) embedding of $K_{2, N}$ on $S^2$. Its $N$ internally disjoint $u$–$v$ paths $P_w = uw \cup wv$ ($w \in A \cup B$) meet only at $u$ and $v$. The clockwise cyclic rotation of edges around $u$ induces a cyclic ordering $v_0, v_1, \dots, v_{N-1}$ of $A \cup B$ (identified with $\mathbb{Z}/N\mathbb{Z}$).

Consider any edge $ab \in E(A, B)$ with $a = v_i \in A$ and $b = v_j \in B$, and let $r := (j - i) \bmod N \in \{1, \dots, N - 1\}$, so that $\operatorname{dist}_{C_N}(a, b) = \min(r, N - r)$. The union $J := P_a \cup P_b$ is a simple closed (Jordan) curve on $S^2$, dividing $S^2 \setminus J$ into two complementary open discs $\Delta_+$ and $\Delta_-$, where $\Delta_+$ contains the $r - 1$ open paths $P_{v_{i+1}}, \dots, P_{v_{i+r-1}}$ and $\Delta_-$ contains the $N - r - 1$ open paths $P_{v_{j+1}}, \dots, P_{v_{j+N-r-1}}$ (indices mod $N$). Because $D$ is a good drawing, the open interior of the edge $ab$ avoids all vertices and cannot cross any edge of $P_a \cup P_b$ (all four edges of $J$ are adjacent to $ab$). Hence the open arc $ab$ lies entirely inside one of the two discs, say $\Delta \in \{\Delta_+, \Delta_-\}$. Each path $P_w$ contained in $\Delta$ is a simple arc joining $u$ to $v$ across $\Delta$ that separates $a$ from $b$ on $\partial \Delta = J$; by the Jordan Curve Theorem, the arc $ab$ must cross $P_w$ an odd number of times, hence at least once (and in fact exactly once, since $ab$ crosses each of $uw$ and $wv$ at most once). Therefore $ab$ crosses at least $\min(r - 1, N - r - 1) = \operatorname{dist}_{C_N}(a, b) - 1$ distinct paths $P_w$ ($w \notin \{a, b\}$), yielding at least $\operatorname{dist}_{C_N}(a, b) - 1$ crossings between $ab$ and $S_u \cup S_v$.

Summing over all $(a, b) \in A \times B$ and applying Lemma 2 proves that the total number of crossings between $E(A, B)$ and $S_u \cup S_v$ is at least
$$\sum_{a \in A} \sum_{b \in B} \bigl(\operatorname{dist}_{C_N}(a, b) - 1\bigr) \;\ge\; m\,z(l) + l\,z(m). \qquad \square$$

---

## 3. Proof of Theorem 1 and Corollary 2

**Proof of Theorem 1.** Since $D$ is a good drawing with $c_{uv}(D) = 0$, no two edges of $S_u \cup S_v$ cross each other. Hence the crossings of $D$ partition into three pairwise disjoint sets $\mathcal{X}_1 \sqcup \mathcal{X}_2 \sqcup \mathcal{X}_3$ according to how many of the two crossing edges are incident to $\{u, v\}$ (zero, or one with the other edge incident to $C \setminus \{u, v\}$, or one with the other edge in $E(A, B)$):
1. **$\mathcal{X}_1$:** Crossings in the induced subdrawing $D - \{u, v\}$ (both crossing edges have all four endpoints in $V \setminus \{u, v\}$). Clearly $|\mathcal{X}_1| = \operatorname{cr}(D - \{u, v\})$.
2. **$\mathcal{X}_2$:** For each $z \in C \setminus \{u, v\}$, let $\mathcal{X}_{2, z}$ be the set of crossings in the bipartite subdrawing of $D$ with edge set $S_u \cup S_v \cup S_z \cong K_{3, l+m}$ (omitting edges of $E(A, B)$). Because $D$ is a good drawing, no two edges of a single star $S_u, S_v, S_z$ cross, and by hypothesis $c_{uv}(D) = 0$. Therefore every crossing in $\mathcal{X}_{2, z}$ occurs between an edge of $S_z$ and an edge of $S_u \cup S_v$. Consequently, the $(n - 2)$ sets $\mathcal{X}_{2, z}$ ($z \in C \setminus \{u, v\}$) are pairwise disjoint, and every crossing in $\mathcal{X}_2 := \bigsqcup_{z \in C \setminus \{u,v\}} \mathcal{X}_{2, z}$ involves one edge incident to $\{u, v\}$ and one edge incident to $C \setminus \{u, v\}$. By the classical theorem $\operatorname{cr}(K_{3, N}) = Z(3, N) = z(N)$ for all $N \ge 1$ (Zarankiewicz 1954 / Kleitman 1970), each $|\mathcal{X}_{2, z}| \ge z(l + m)$, so
   $$|\mathcal{X}_2| \;\ge\; (n - 2)\,z(l + m).$$
3. **$\mathcal{X}_3$:** Crossings between an edge of $E(A, B)$ and an edge of $S_u \cup S_v$. Every crossing in $\mathcal{X}_3$ involves one edge in $E(A, B)$ and one edge incident to $\{u, v\}$, so $\mathcal{X}_3$ is disjoint from both $\mathcal{X}_1$ and $\mathcal{X}_2$. Restricting $D$ to $A \cup B \cup \{u, v\}$ and applying Lemma 3 yields
   $$|\mathcal{X}_3| \;\ge\; m\,z(l) + l\,z(m).$$

Summing the three disjoint sets and applying Lemma 1 gives
$$\operatorname{cr}(D) \;\ge\; |\mathcal{X}_1| + |\mathcal{X}_2| + |\mathcal{X}_3| \;\ge\; \operatorname{cr}\!\bigl(D - \{u, v\}\bigr) + (n - 2)\,z(l + m) + m\,z(l) + l\,z(m) \;=\; \operatorname{cr}\!\bigl(D - \{u, v\}\bigr) + \bigl(H(l, m, n) - H(l, m, n - 2)\bigr). \qquad \square$$

**Proof of Corollary 2.** If $\operatorname{cr}(K_{l, m, n - 2}) \ge H(l, m, n - 2)$ and $c_{uv}(D) = 0$, then Theorem 1 immediately yields $\operatorname{cr}(D) \ge H(l, m, n - 2) + (H(l, m, n) - H(l, m, n - 2)) = H(l, m, n)$. Thus any drawing with $\operatorname{cr}(D) < H(l, m, n)$ must satisfy $c_{uv}(D) \ge 1$ for every distinct pair $u, v \in C$. $\square$

---

## 4. Remarks
- **Generality:** Theorem 1 subsumes the specific $K_{4,4,5}$ and $K_{4,4,6}$ reversed-pair peeling lemmas of `harborth-k444-k446` (`v1.0.0`) as the special case $(l, m) = (4, 4)$, $n \in \{5, 6\}$, and holds unconditionally for **every** $l, m \ge 1$ and $n \ge 2$ with zero computer assistance and zero dependence on any 2026 Zarankiewicz preprint.
- **Note on $K_{3, N}$:** The only external input is $\operatorname{cr}(K_{3, N}) = \lfloor N/2 \rfloor \lfloor (N - 1)/2 \rfloor$, which has a half-page elementary induction proof from $\operatorname{cr}(K_{3, 3}) = 1$ (no SAT, no flag algebras, no Kleitman $K_{5, n}$ needed).
