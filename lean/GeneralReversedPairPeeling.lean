import Mathlib.Tactic

/-!
# General Reversed-Pair Peeling for Complete Tripartite Graphs (Pure-Kernel Lean 4)

Formalizes the exact algebraic and combinatorial cores of Theorem 1
(`PROOF_GENERAL_REVERSED_PAIR_PEELING.md`):
  1. `zInt_step2`: For all integers `k`, `zInt k - zInt (k - 2) = k - 2`.
  2. `Htri_step2`: For all integers `l, m, n`,
     `Htri l m n - Htri l m (n - 2) = (n - 2) * zInt (l + m) + m * zInt l + l * zInt m`.
  3. `cycle_lune_minimum_all`: For ALL `l, m ≥ 1` and EVERY subset `A : Finset (Fin (l + m))`
     of cardinality `l` (with complement `B = Aᶜ` of cardinality `m`),
     `∑ a ∈ A, ∑ b ∈ B, (cycDist (l+m) a b - 1) ≥ m * zInt l + l * zInt m`
     (the inequality portion of Lemma 2).
  4. `general_reversed_pair_peeling`: Conditional algebraic conclusion combining (1)–(3)
     with the geometric crossing-decomposition hypothesis
     `crD ≥ crDel + (n - 2) * zInt (l + m) + ∑_{a∈A, b∈B} (cycDist - 1)` to yield
     `crD ≥ crDel + (Htri l m n - Htri l m (n - 2))`.

Scope note: Lemma 3 (Jordan-curve lune lower bound), the crossing partition, equality
attainment in Lemma 2, and `cr(K_{3,N}) = z(N)` are proved in prose in
`PROOF_GENERAL_REVERSED_PAIR_PEELING.md`, not formalized here.
Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace Harborth.GeneralReversedPairPeeling

/-- Zarankiewicz factor `z(k) = (k / 2) * ((k - 1) / 2)` over `ℤ`. -/
def zInt (k : ℤ) : ℤ := (k / 2) * ((k - 1) / 2)

/-- Exact Harborth tripartite bound `H(l, m, n)` over `ℤ` (valid for all `l, m ≥ 1, n ≥ 0`). -/
def Htri (l m n : ℤ) : ℤ :=
  zInt l * zInt (m + n) + zInt m * zInt (l + n) + zInt n * zInt (l + m)
    - zInt l * zInt m - zInt l * zInt n - zInt m * zInt n

/-- Exact 2-step difference `z(k) - z(k - 2) = k - 2` for every integer `k`. -/
theorem zInt_step2 (k : ℤ) : zInt k - zInt (k - 2) = k - 2 := by
  unfold zInt
  have h1 : (k - 2) / 2 = k / 2 - 1 := by omega
  have h2 : (k - 2 - 1) / 2 = (k - 1) / 2 - 1 := by omega
  have h3 : k / 2 + (k - 1) / 2 = k - 1 := by omega
  rw [h1, h2]
  linarith

/-- Lemma 1: Exact 2-step Harborth difference for all integers `l, m, n`. -/
theorem Htri_step2 (l m n : ℤ) :
    Htri l m n - Htri l m (n - 2) = (n - 2) * zInt (l + m) + m * zInt l + l * zInt m := by
  unfold Htri
  have hm : zInt (m + n) - zInt (m + (n - 2)) = m + n - 2 := by
    have heq : m + (n - 2) = (m + n) - 2 := by ring
    rw [heq, zInt_step2]
  have hl : zInt (l + n) - zInt (l + (n - 2)) = l + n - 2 := by
    have heq : l + (n - 2) = (l + n) - 2 := by ring
    rw [heq, zInt_step2]
  have hn : zInt n - zInt (n - 2) = n - 2 := zInt_step2 n
  calc
    (zInt l * zInt (m + n) + zInt m * zInt (l + n) + zInt n * zInt (l + m)
        - zInt l * zInt m - zInt l * zInt n - zInt m * zInt n)
      - (zInt l * zInt (m + (n - 2)) + zInt m * zInt (l + (n - 2)) + zInt (n - 2) * zInt (l + m)
        - zInt l * zInt m - zInt l * zInt (n - 2) - zInt m * zInt (n - 2))
      = zInt l * (zInt (m + n) - zInt (m + (n - 2)))
        + zInt m * (zInt (l + n) - zInt (l + (n - 2)))
        + zInt (l + m) * (zInt n - zInt (n - 2))
        - zInt l * (zInt n - zInt (n - 2))
        - zInt m * (zInt n - zInt (n - 2)) := by ring
    _ = zInt l * (m + n - 2) + zInt m * (l + n - 2) + zInt (l + m) * (n - 2)
        - zInt l * (n - 2) - zInt m * (n - 2) := by rw [hm, hl, hn]
    _ = (n - 2) * zInt (l + m) + m * zInt l + l * zInt m := by ring

/-- Cyclic distance on `Fin N`: `min ((j - i) mod N) ((i - j) mod N)`. -/
def cycDist (N : ℕ) (i j : Fin N) : ℕ :=
  let d := (j.val + N - i.val) % N
  min d (N - d)

/-- The `k`-arc starting at `r` in `Fin N`: `{r, r+1, ..., r+k-1}` mod `N`. -/
def arcK (N k r : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun x : Fin N => (x.val + N - r % N) % N < k)

/-- Cut quadratic `f(a) = a(m - k + a) + (l - a)(k - a) = 2a^2 + (m - l - 2k)a + l k`. -/
def cutQuad (l m k a : ℤ) : ℤ :=
  a * (m - k + a) + (l - a) * (k - a)

/-- Core integer-quadratic inequalities for all three parity cases (Subcase 1a, 1b, Case 2). -/
lemma cutQuad_even_even (p q a : ℤ) :
    cutQuad (2 * p) (2 * q) (p + q) a ≥ 2 * p * q := by
  unfold cutQuad
  nlinarith [sq_nonneg (a - p)]

lemma cutQuad_odd_odd (p q a : ℤ) :
    cutQuad (2 * p + 1) (2 * q + 1) (p + q + 1) a ≥ 2 * p * q + p + q + 1 := by
  unfold cutQuad
  have hconsec : (a - p) * (a - p - 1) ≥ 0 := by
    by_cases h : a ≤ p
    · have h1 : a - p ≤ 0 := by omega
      have h2 : a - p - 1 ≤ 0 := by omega
      nlinarith
    · have h1 : a - p ≥ 1 := by omega
      have h2 : a - p - 1 ≥ 0 := by omega
      nlinarith
  linarith

lemma cutQuad_even_odd (p q a : ℤ) :
    cutQuad (2 * p) (2 * q + 1) (p + q) a ≥ (2 * p * q + p) + (p - a) := by
  unfold cutQuad
  have hconsec : (a - p) * (a - p + 1) ≥ 0 := by
    by_cases h : a ≥ p
    · have h1 : a - p ≥ 0 := by omega
      have h2 : a - p + 1 ≥ 0 := by omega
      nlinarith
    · have h1 : a - p ≤ -1 := by omega
      have h2 : a - p + 1 ≤ 0 := by omega
      nlinarith
  linarith

/-- For any `N ≥ 1`, `k = N / 2`, every vertex `x : Fin N` belongs to exactly `k` of the `N` arcs `arcK N k r`. -/
lemma card_arcs_containing (N k : ℕ) (hk : k ≤ N) (x : Fin N) :
    ((Finset.range N).filter (fun r => x ∈ arcK N k r)).card = k := by
  have hbi : ∀ r ∈ Finset.range N, x ∈ arcK N k r ↔ (x.val + N - r) % N < k := by
    intro r hr
    rw [Finset.mem_range] at hr
    simp [arcK, Nat.mod_eq_of_lt hr]
  rw [Finset.filter_congr hbi]
  -- Map `r ↦ (x.val + N - r) % N` is a bijection from `Finset.range N` to `Finset.range N`
  have hcard :
      ((Finset.range N).filter (fun r => (x.val + N - r) % N < k)).card =
      ((Finset.range N).filter (fun d => d < k)).card := by
    refine Finset.card_bij (fun r _ => (x.val + N - r) % N) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
      exact ⟨Nat.mod_lt _ (Nat.pos_of_ne_zero (by omega)), hr.2⟩
    · intro r1 hr1 r2 hr2 heq
      simp only [Finset.mem_filter, Finset.mem_range] at hr1 hr2
      have hx : x.val < N := x.isLt
      have hN : 0 < N := by omega
      -- Since `r1, r2 < N` and `x.val < N`, `(x + N - r1) ≡ (x + N - r2) (mod N)` implies `r1 = r2`
      by_contra hne
      have h_inj : ∀ a b : ℕ, a < b → b < N → (x.val + N - a) % N = (x.val + N - b) % N → False := by
        intro a b hab hbN heq'
        have hdiff : x.val + N - a = (x.val + N - b) + (b - a) := by omega
        rw [hdiff] at heq'
        have hmod1 : ((x.val + N - b) % N + (b - a) % N) % N = (x.val + N - b) % N := by
          rw [← Nat.add_mod]; exact heq'
        have hdlt : b - a < N := by omega
        rw [Nat.mod_eq_of_lt hdlt] at hmod1
        have hlt1 : (x.val + N - b) % N < N := Nat.mod_lt _ hN
        have hcase : (x.val + N - b) % N + (b - a) < N ∨ N ≤ (x.val + N - b) % N + (b - a) := lt_or_ge _ _
        rcases hcase with hlt2 | hge2
        · rw [Nat.mod_eq_of_lt hlt2] at hmod1; omega
        · have hsub : ((x.val + N - b) % N + (b - a)) % N = (x.val + N - b) % N + (b - a) - N := by
            have heq2 : (x.val + N - b) % N + (b - a) = ((x.val + N - b) % N + (b - a) - N) + N := by omega
            conv_lhs => rw [heq2]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hmod1; omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact h_inj r1 r2 hlt hr2.1 heq
      · exact h_inj r2 r1 hgt hr1.1 heq.symm
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_range] at hd
      refine ⟨(x.val + N - d) % N, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt _ (by omega), ?_⟩
        have hN : 0 < N := by omega
        have hx : x.val < N := x.isLt
        by_cases hle : d ≤ x.val
        · have h1 : (x.val + N - d) % N = x.val - d := by
            have : x.val + N - d = (x.val - d) + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have : x.val + N - (x.val - d) = d + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hd.1]
          exact hd.2
        · have h1 : (x.val + N - d) % N = x.val + N - d := Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have : x.val + N - (x.val + N - d) = d := by omega
          rw [this, Nat.mod_eq_of_lt hd.1]
          exact hd.2
      · have hx : x.val < N := x.isLt
        by_cases hle : d ≤ x.val
        · have h1 : (x.val + N - d) % N = x.val - d := by
            have : x.val + N - d = (x.val - d) + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have : x.val + N - (x.val - d) = d + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hd.1]
        · have h1 : (x.val + N - d) % N = x.val + N - d := Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have : x.val + N - (x.val + N - d) = d := by omega
          rw [this, Nat.mod_eq_of_lt hd.1]
  rw [hcard]
  have hsub : (Finset.range N).filter (fun d => d < k) = Finset.range k := by
    ext d; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hsub, Finset.card_range]

/-- Number of `k`-arcs (`k = N / 2`) in `Finset.range N` that separate `a` and `b` equals `2 * cycDist N a b`. -/
lemma card_arcs_separating (N : ℕ) (hN : 2 ≤ N) (a b : Fin N) :
    ((Finset.range N).filter (fun r => (a ∈ arcK N (N / 2) r) ≠ (b ∈ arcK N (N / 2) r))).card =
    2 * cycDist N a b := by
  set k := N / 2
  have hk : k ≤ N := Nat.div_le_self N 2
  -- Partition separating cuts into (a ∈ I, b ∉ I) and (b ∈ I, a ∉ I)
  have hsep : ∀ r ∈ Finset.range N,
      ((a ∈ arcK N k r) ≠ (b ∈ arcK N k r)) ↔
      ((a ∈ arcK N k r ∧ b ∉ arcK N k r) ∨ (b ∈ arcK N k r ∧ a ∉ arcK N k r)) := by
    intro r _
    by_cases ha : a ∈ arcK N k r <;> by_cases hb : b ∈ arcK N k r <;> simp [ha, hb]
  rw [Finset.filter_congr hsep, Finset.filter_or, Finset.card_union_of_disjoint]
  swap
  · rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_filter] at hr1 hr2
    exact hr1.2.2 hr2.2.1
  -- Show each directed set has cardinality `cycDist N a b`!
  have hdir : ∀ (u v : Fin N),
      ((Finset.range N).filter (fun r => u ∈ arcK N k r ∧ v ∉ arcK N k r)).card = cycDist N u v := by
    intro u v
    set d := (v.val + N - u.val) % N
    have hd_lt : d < N := Nat.mod_lt _ (by omega)
    -- Map `r ↦ (u.val + N - r) % N` carries `u ∈ arcK` to `t < k` and `v ∉ arcK` to `(t + d) % N ≥ k`
    have hbij :
        ((Finset.range N).filter (fun r => u ∈ arcK N k r ∧ v ∉ arcK N k r)).card =
        ((Finset.range k).filter (fun t => k ≤ (t + d) % N)).card := by
      refine Finset.card_bij (fun r _ => (u.val + N - r) % N) ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_range, arcK, Finset.mem_univ, true_and] at hr ⊢
        rw [Nat.mod_eq_of_lt hr.1] at hr
        refine ⟨hr.2.1, ?_⟩
        have hrel : ((u.val + N - r) % N + d) % N = (v.val + N - r) % N := by
          have hu : u.val < N := u.isLt
          have hv : v.val < N := v.isLt
          have hsum : (u.val + N - r) + (v.val + N - u.val) = (v.val + N - r) + N := by omega
          calc ((u.val + N - r) % N + (v.val + N - u.val) % N) % N
              = ((u.val + N - r) + (v.val + N - u.val)) % N := (Nat.add_mod _ _ _).symm
            _ = ((v.val + N - r) + N) % N := by rw [hsum]
            _ = (v.val + N - r) % N := Nat.add_mod_right _ _
        rw [hrel]
        exact Nat.le_of_not_lt hr.2.2
      · intro r1 hr1 r2 hr2 heq
        simp only [Finset.mem_filter, Finset.mem_range] at hr1 hr2
        have hu : u.val < N := u.isLt
        have hN0 : 0 < N := by omega
        by_contra hne
        have h_inj : ∀ a b : ℕ, a < b → b < N → (u.val + N - a) % N = (u.val + N - b) % N → False := by
          intro a b hab hbN heq'
          have hdiff : u.val + N - a = (u.val + N - b) + (b - a) := by omega
          rw [hdiff] at heq'
          have hmod1 : ((u.val + N - b) % N + (b - a) % N) % N = (u.val + N - b) % N := by
            rw [← Nat.add_mod]; exact heq'
          have hdlt : b - a < N := by omega
          rw [Nat.mod_eq_of_lt hdlt] at hmod1
          have hlt1 : (u.val + N - b) % N < N := Nat.mod_lt _ hN0
          rcases lt_or_ge ((u.val + N - b) % N + (b - a)) N with hlt2 | hge2
          · rw [Nat.mod_eq_of_lt hlt2] at hmod1; omega
          · have hsub : ((u.val + N - b) % N + (b - a)) % N = (u.val + N - b) % N + (b - a) - N := by
              have heq2 : (u.val + N - b) % N + (b - a) = ((u.val + N - b) % N + (b - a) - N) + N := by omega
              conv_lhs => rw [heq2]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at hmod1; omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact h_inj r1 r2 hlt hr2.1 heq
        · exact h_inj r2 r1 hgt hr1.1 heq.symm
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_range] at ht
        have hu : u.val < N := u.isLt
        have hv : v.val < N := v.isLt
        have htN : t < N := by omega
        set r := (u.val + N - t) % N
        have hrN : r < N := Nat.mod_lt _ (by omega)
        have hrt : (u.val + N - r) % N = t := by
          by_cases hle : t ≤ u.val
          · have h1 : r = u.val - t := by
              show (u.val + N - t) % N = u.val - t
              have : u.val + N - t = (u.val - t) + N := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1]
            have : u.val + N - (u.val - t) = t + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt htN]
          · have h1 : r = u.val + N - t := Nat.mod_eq_of_lt (by omega)
            rw [h1]
            have : u.val + N - (u.val + N - t) = t := by omega
            rw [this, Nat.mod_eq_of_lt htN]
        refine ⟨r, ?_, hrt⟩
        simp only [Finset.mem_filter, Finset.mem_range, arcK, Finset.mem_univ, true_and, Nat.mod_eq_of_lt hrN]
        refine ⟨hrN, by rw [hrt]; exact ht.1, ?_⟩
        have hrel : (t + d) % N = (v.val + N - r) % N := by
          rw [← hrt]
          have hsum : (u.val + N - r) + (v.val + N - u.val) = (v.val + N - r) + N := by omega
          calc ((u.val + N - r) % N + (v.val + N - u.val) % N) % N
              = ((u.val + N - r) + (v.val + N - u.val)) % N := (Nat.add_mod _ _ _).symm
            _ = ((v.val + N - r) + N) % N := by rw [hsum]
            _ = (v.val + N - r) % N := Nat.add_mod_right _ _
        rw [← hrel]
        omega
    rw [hbij]
    unfold cycDist
    dsimp only
    -- Compute `((Finset.range k).filter (fun t => k ≤ (t + d) % N)).card = min d (N - d)`
    by_cases hdk : d ≤ k
    · have hmin : min d (N - d) = d := min_eq_left (by omega)
      rw [hmin]
      have hset : (Finset.range k).filter (fun t => k ≤ (t + d) % N) = Finset.Ico (k - d) k := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨htk, hge⟩
          have hmod : (t + d) % N = t + d := Nat.mod_eq_of_lt (by omega)
          rw [hmod] at hge
          omega
        · rintro ⟨h1, h2⟩
          have hmod : (t + d) % N = t + d := Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          omega
      rw [hset, Nat.card_Ico]
      omega
    · have hmin : min d (N - d) = N - d := min_eq_right (by omega)
      rw [hmin]
      have hset : (Finset.range k).filter (fun t => k ≤ (t + d) % N) = Finset.range (N - d) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨htk, hge⟩
          by_contra hnot
          have hmod : (t + d) % N = t + d - N := by
            have heq : t + d = (t + d - N) + N := by omega
            conv_lhs => rw [heq]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at hge
          omega
        · intro ht
          have hmod : (t + d) % N = t + d := Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          omega
      rw [hset, Finset.card_range]
  have hsym : cycDist N b a = cycDist N a b := by
    unfold cycDist
    dsimp only
    have ha : a.val < N := a.isLt
    have hb : b.val < N := b.isLt
    by_cases hab : a.val = b.val
    · simp [hab]
    · set d1 := (b.val + N - a.val) % N
      set d2 := (a.val + N - b.val) % N
      have h1 : d1 + d2 = N := by
        by_cases hlt : a.val < b.val
        · have hd1 : d1 = b.val - a.val := by
            show (b.val + N - a.val) % N = b.val - a.val
            have : b.val + N - a.val = (b.val - a.val) + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hd2 : d2 = a.val + N - b.val := Nat.mod_eq_of_lt (by omega)
          omega
        · have hd1 : d1 = b.val + N - a.val := Nat.mod_eq_of_lt (by omega)
          have hd2 : d2 = a.val - b.val := by
            show (a.val + N - b.val) % N = a.val - b.val
            have : a.val + N - b.val = (a.val - b.val) + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
      have : N - d2 = d1 := by omega
      have : N - d1 = d2 := by omega
      rw [‹N - d2 = d1›, ‹N - d1 = d2›, min_comm]
  rw [hdir a b, hdir b a, hsym, two_mul]

/-- Double-counting identity: twice the sum of cyclic distances between `A` and `Aᶜ`
    equals the sum of `cutQuad` over all `N` arcs of length `k = N / 2`. -/
lemma double_count_cycDist (l m : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (A : Finset (Fin (l + m))) (hA : A.card = l) :
    (2 : ℤ) * (∑ a ∈ A, ∑ b ∈ Aᶜ, (cycDist (l + m) a b : ℤ)) =
    ∑ r ∈ Finset.range (l + m),
      cutQuad (l : ℤ) (m : ℤ) (((l + m) / 2 : ℕ) : ℤ) ((A ∩ arcK (l + m) ((l + m) / 2) r).card : ℤ) := by
  let N := l + m
  let k := N / 2
  have hN2 : 2 ≤ l + m := by omega
  have hN0 : 0 < l + m := by omega
  have hAc : Aᶜ.card = m := by
    have := Finset.card_compl A
    rw [Fintype.card_fin, hA] at this
    omega
  -- Express RHS per `r` as the count of separated `(a, b) ∈ A × Aᶜ`
  have hper_r : ∀ r ∈ Finset.range (l + m),
      cutQuad (l : ℤ) (m : ℤ) (k : ℤ) ((A ∩ arcK (l + m) k r).card : ℤ) =
      ∑ a ∈ A, ∑ b ∈ Aᶜ,
        if (a ∈ arcK (l + m) k r) ≠ (b ∈ arcK (l + m) k r) then (1 : ℤ) else 0 := by
    intro r hr
    rw [Finset.mem_range] at hr
    set I := arcK (l + m) k r
    have hIcard : I.card = k := by
      have hbi : I = Finset.univ.filter (fun x : Fin (l + m) => (x.val + (l + m) - r) % (l + m) < k) := by
        ext x; simp [I, arcK, Nat.mod_eq_of_lt hr]
      rw [hbi]
      have h1 : (Finset.univ.filter (fun x : Fin (l + m) => (x.val + (l + m) - r) % (l + m) < k)).card =
                ((Finset.range (l + m)).filter (fun x => (x + (l + m) - r) % (l + m) < k)).card := by
        refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
        · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hx ⊢; exact ⟨x.isLt, hx⟩
        · intro x1 _ x2 _ h; exact Fin.ext h
        · intro x hx; simp only [Finset.mem_filter, Finset.mem_range] at hx
          exact ⟨⟨x, hx.1⟩, by simp [hx.2], rfl⟩
      rw [h1]
      have h2 : ((Finset.range (l + m)).filter (fun x => (x + (l + m) - r) % (l + m) < k)).card = (Finset.range k).card := by
        refine Finset.card_bij (fun x _ => (x + (l + m) - r) % (l + m)) ?_ ?_ ?_
        · intro x hx; simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢; exact hx.2
        · intro x1 hx1 x2 hx2 heq
          simp only [Finset.mem_filter, Finset.mem_range] at hx1 hx2
          by_contra hne
          have h_inj : ∀ a b : ℕ, a < b → b < l + m → (a + (l + m) - r) % (l + m) = (b + (l + m) - r) % (l + m) → False := by
            intro a b hab hbN heq'
            have hdiff : b + (l + m) - r = (a + (l + m) - r) + (b - a) := by omega
            rw [hdiff] at heq'
            have hmod1 : ((a + (l + m) - r) % (l + m) + (b - a) % (l + m)) % (l + m) = (a + (l + m) - r) % (l + m) := by
              rw [← Nat.add_mod]; exact heq'.symm
            have hdlt : b - a < l + m := by omega
            rw [Nat.mod_eq_of_lt hdlt] at hmod1
            have hlt1 : (a + (l + m) - r) % (l + m) < l + m := Nat.mod_lt _ hN0
            rcases lt_or_ge ((a + (l + m) - r) % (l + m) + (b - a)) (l + m) with hlt2 | hge2
            · rw [Nat.mod_eq_of_lt hlt2] at hmod1; omega
            · have hsub : ((a + (l + m) - r) % (l + m) + (b - a)) % (l + m) = (a + (l + m) - r) % (l + m) + (b - a) - (l + m) := by
                have heq2 : (a + (l + m) - r) % (l + m) + (b - a) = ((a + (l + m) - r) % (l + m) + (b - a) - (l + m)) + (l + m) := by omega
                conv_lhs => rw [heq2]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hsub] at hmod1; omega
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact h_inj x1 x2 hlt hx2.1 heq
          · exact h_inj x2 x1 hgt hx1.1 heq.symm
        · intro d hd; rw [Finset.mem_range] at hd
          refine ⟨(r + d) % (l + m), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_range]
            have hdN : d < l + m := by omega
            refine ⟨Nat.mod_lt _ hN0, ?_⟩
            have : ((r + d) % (l + m) + (l + m) - r) % (l + m) = d := by
              by_cases hlt : r + d < l + m
              · rw [Nat.mod_eq_of_lt hlt]
                have heq : r + d + (l + m) - r = d + (l + m) := by omega
                rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hdN]
              · have h1 : (r + d) % (l + m) = r + d - (l + m) := by
                  have heq : r + d = (r + d - (l + m)) + (l + m) := by omega
                  conv_lhs => rw [heq]
                  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [h1]
                have heq : r + d - (l + m) + (l + m) - r = d := by omega
                rw [heq, Nat.mod_eq_of_lt hdN]
            rw [this]; exact hd
          · have hdN : d < l + m := by omega
            by_cases hlt : r + d < l + m
            · rw [Nat.mod_eq_of_lt hlt]
              have heq : r + d + (l + m) - r = d + (l + m) := by omega
              rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hdN]
            · have h1 : (r + d) % (l + m) = r + d - (l + m) := by
                have heq : r + d = (r + d - (l + m)) + (l + m) := by omega
                conv_lhs => rw [heq]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [h1]
              have heq : r + d - (l + m) + (l + m) - r = d := by omega
              rw [heq, Nat.mod_eq_of_lt hdN]
      rw [h2, Finset.card_range]
    -- Count separated pairs `(a, b)`
    have hsplit :
        (∑ a ∈ A, ∑ b ∈ Aᶜ, if (a ∈ I) ≠ (b ∈ I) then (1 : ℤ) else 0) =
        ((A ∩ I).card : ℤ) * ((Aᶜ \ I).card : ℤ) + ((A \ I).card : ℤ) * ((Aᶜ ∩ I).card : ℤ) := by
      have h1 : ∀ a ∈ A,
          (∑ b ∈ Aᶜ, if (a ∈ I) ≠ (b ∈ I) then (1 : ℤ) else 0) =
          if a ∈ I then ((Aᶜ \ I).card : ℤ) else ((Aᶜ ∩ I).card : ℤ) := by
        intro a _
        by_cases ha : a ∈ I
        · simp only [ha, if_true]
          have : (∑ b ∈ Aᶜ, if (True ≠ (b ∈ I)) then (1 : ℤ) else 0) =
                 (∑ b ∈ Aᶜ, if b ∉ I then (1 : ℤ) else 0) := by
            refine Finset.sum_congr rfl (fun b _ => ?_); by_cases hb : b ∈ I <;> simp [hb]
          rw [this, Finset.sum_boole, ← Finset.sdiff_eq_filter]
        · simp only [ha, if_false]
          have : (∑ b ∈ Aᶜ, if (False ≠ (b ∈ I)) then (1 : ℤ) else 0) =
                 (∑ b ∈ Aᶜ, if b ∈ I then (1 : ℤ) else 0) := by
            refine Finset.sum_congr rfl (fun b _ => ?_); by_cases hb : b ∈ I <;> simp [hb]
          rw [this, Finset.sum_boole]
          have hfi : Aᶜ.filter (fun b => b ∈ I) = Aᶜ ∩ I := by ext b; simp [Finset.mem_inter]
          rw [hfi]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite, Finset.sum_const, Finset.sum_const]
      simp only [nsmul_eq_mul]
      have hf1 : A.filter (fun a => a ∈ I) = A ∩ I := by ext a; simp [Finset.mem_inter]
      have hf2 : A.filter (fun a => a ∉ I) = A \ I := by ext a; simp [Finset.mem_sdiff]
      rw [hf1, hf2]
    rw [hsplit]
    -- Relate cardinalities to `l, m, k, a = (A ∩ I).card`
    have ha_sdiff : (A \ I).card + (A ∩ I).card = l := by
      rw [Finset.card_sdiff_add_card_inter, hA]
    have hb_inter : (A ∩ I).card + (Aᶜ ∩ I).card = k := by
      have hu : (A ∩ I) ∪ (Aᶜ ∩ I) = I := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
        by_cases hx : x ∈ A <;> simp [hx]
      have hd : Disjoint (A ∩ I) (Aᶜ ∩ I) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_inter, Finset.mem_compl] at h1 h2; exact h2.1 h1.1
      rw [← Finset.card_union_of_disjoint hd, hu, hIcard]
    have hb_sdiff : (Aᶜ \ I).card + (Aᶜ ∩ I).card = m := by
      rw [Finset.card_sdiff_add_card_inter, hAc]
    unfold cutQuad
    have h1 : ((A \ I).card : ℤ) = (l : ℤ) - ((A ∩ I).card : ℤ) := by omega
    have h2 : ((Aᶜ ∩ I).card : ℤ) = (k : ℤ) - ((A ∩ I).card : ℤ) := by omega
    have h3 : ((Aᶜ \ I).card : ℤ) = (m : ℤ) - (k : ℤ) + ((A ∩ I).card : ℤ) := by omega
    rw [h1, h2, h3]
  change (2 : ℤ) * (∑ a ∈ A, ∑ b ∈ Aᶜ, (cycDist (l + m) a b : ℤ)) =
         ∑ r ∈ Finset.range (l + m), cutQuad (l : ℤ) (m : ℤ) (k : ℤ) ((A ∩ arcK (l + m) k r).card : ℤ)
  rw [Finset.sum_congr rfl hper_r]
  -- Swap sum over `r` inside `(a, b)` and apply `card_arcs_separating`
  symm
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_boole]
  have := card_arcs_separating (l + m) hN2 a b
  exact_mod_cast this

/-- Lemma 2 (Cycle-Lune Minimum Lemma): Exact universal lower bound for ALL `l, m ≥ 1`
    and EVERY placement of `A` (`|A|=l`) and `B = Aᶜ` (`|B|=m`) on `C_{l+m}`! -/
theorem cycle_lune_minimum_all (l m : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (A : Finset (Fin (l + m))) (hA : A.card = l) :
    ∑ a ∈ A, ∑ b ∈ Aᶜ, ((cycDist (l + m) a b : ℤ) - 1) ≥
      (m : ℤ) * zInt (l : ℤ) + (l : ℤ) * zInt (m : ℤ) := by
  let N := l + m
  let k := N / 2
  have hAc : Aᶜ.card = m := by
    have := Finset.card_compl A
    rw [Fintype.card_fin, hA] at this
    omega
  have hsub1 :
      ∑ a ∈ A, ∑ b ∈ Aᶜ, ((cycDist (l + m) a b : ℤ) - 1) =
      (∑ a ∈ A, ∑ b ∈ Aᶜ, (cycDist (l + m) a b : ℤ)) - (l : ℤ) * (m : ℤ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hA, hAc, mul_one]
  rw [hsub1]
  have hdc := double_count_cycDist l m hl hm A hA
  -- Helper: prove `2 * ∑∑ cycDist ≥ 2 * (m*z(l) + l*z(m) + l*m)` by splitting on parity of `(l, m)`
  suffices h2 :
      (2 : ℤ) * (∑ a ∈ A, ∑ b ∈ Aᶜ, (cycDist (l + m) a b : ℤ)) ≥
      (2 : ℤ) * ((m : ℤ) * zInt (l : ℤ) + (l : ℤ) * zInt (m : ℤ) + (l : ℤ) * (m : ℤ)) by
    linarith
  rw [hdc]
  -- Case split on parities of `l` and `m`
  rcases Nat.even_or_odd l with ⟨p, hp⟩ | ⟨p, hp⟩ <;> rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
  · -- Subcase 1a: l = 2p, m = 2q
    have hl2 : (l : ℤ) = 2 * (p : ℤ) := by omega
    have hm2 : (m : ℤ) = 2 * (q : ℤ) := by omega
    have hk2 : (k : ℤ) = (p : ℤ) + (q : ℤ) := by omega
    have hzl : zInt (l : ℤ) = (p : ℤ) * ((p : ℤ) - 1) := by
      unfold zInt; rw [hl2]; have : (2 * (p : ℤ)) / 2 = p := by omega
      have : (2 * (p : ℤ) - 1) / 2 = p - 1 := by omega
      rw [‹(2 * (p : ℤ)) / 2 = p›, ‹(2 * (p : ℤ) - 1) / 2 = p - 1›]
    have hzm : zInt (m : ℤ) = (q : ℤ) * ((q : ℤ) - 1) := by
      unfold zInt; rw [hm2]; have : (2 * (q : ℤ)) / 2 = q := by omega
      have : (2 * (q : ℤ) - 1) / 2 = q - 1 := by omega
      rw [‹(2 * (q : ℤ)) / 2 = q›, ‹(2 * (q : ℤ) - 1) / 2 = q - 1›]
    have hsum :
        ∑ r ∈ Finset.range N, cutQuad (l : ℤ) (m : ℤ) (k : ℤ) ((A ∩ arcK N k r).card : ℤ) ≥
        ∑ _r ∈ Finset.range N, (2 * (p : ℤ) * (q : ℤ)) := by
      refine Finset.sum_le_sum (fun r _ => ?_)
      rw [hl2, hm2, hk2]
      exact cutQuad_even_even p q _
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hNcast : (N : ℤ) = 2 * ((p : ℤ) + (q : ℤ)) := by omega
    rw [hNcast] at hsum
    have halg :
        (2 : ℤ) * ((m : ℤ) * zInt (l : ℤ) + (l : ℤ) * zInt (m : ℤ) + (l : ℤ) * (m : ℤ)) =
        2 * ((p : ℤ) + (q : ℤ)) * (2 * (p : ℤ) * (q : ℤ)) := by
      rw [hzl, hzm, hl2, hm2]; ring
    rw [halg]
    exact hsum
  · -- Case 2a: l = 2p (even), m = 2q + 1 (odd)
    have hl2 : (l : ℤ) = 2 * (p : ℤ) := by omega
    have hm2 : (m : ℤ) = 2 * (q : ℤ) + 1 := by omega
    have hk2 : (k : ℤ) = (p : ℤ) + (q : ℤ) := by omega
    have hNcast : (N : ℤ) = 2 * (p : ℤ) + 2 * (q : ℤ) + 1 := by omega
    have hzl : zInt (l : ℤ) = (p : ℤ) * ((p : ℤ) - 1) := by
      unfold zInt; rw [hl2]; have : (2 * (p : ℤ)) / 2 = p := by omega
      have : (2 * (p : ℤ) - 1) / 2 = p - 1 := by omega
      rw [‹(2 * (p : ℤ)) / 2 = p›, ‹(2 * (p : ℤ) - 1) / 2 = p - 1›]
    have hzm : zInt (m : ℤ) = (q : ℤ) * (q : ℤ) := by
      unfold zInt; rw [hm2]; have : (2 * (q : ℤ) + 1) / 2 = q := by omega
      have : (2 * (q : ℤ) + 1 - 1) / 2 = q := by omega
      rw [‹(2 * (q : ℤ) + 1) / 2 = q›, ‹(2 * (q : ℤ) + 1 - 1) / 2 = q›]
    have hsum_a :
        ∑ r ∈ Finset.range N, ((A ∩ arcK N k r).card : ℤ) = (k : ℤ) * (l : ℤ) := by
      have h1 : ∀ r ∈ Finset.range N,
          ((A ∩ arcK N k r).card : ℤ) = ∑ x ∈ A, if x ∈ arcK N k r then (1 : ℤ) else 0 := by
        intro r _
        rw [Finset.sum_boole]
        have hf : A.filter (fun x => x ∈ arcK N k r) = A ∩ arcK N k r := by ext x; simp [Finset.mem_inter]
        rw [hf]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have h2 : ∀ x ∈ A,
          (∑ r ∈ Finset.range N, if x ∈ arcK N k r then (1 : ℤ) else 0) = (k : ℤ) := by
        intro x _; rw [Finset.sum_boole]
        exact_mod_cast card_arcs_containing N k (Nat.div_le_self N 2) x
      rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, hA, mul_comm]
    have hsum :
        ∑ r ∈ Finset.range N, cutQuad (l : ℤ) (m : ℤ) (k : ℤ) ((A ∩ arcK N k r).card : ℤ) ≥
        ∑ r ∈ Finset.range N, ((2 * (p : ℤ) * (q : ℤ) + (p : ℤ)) + ((p : ℤ) - ((A ∩ arcK N k r).card : ℤ))) := by
      refine Finset.sum_le_sum (fun r _ => ?_)
      rw [hl2, hm2, hk2]
      exact cutQuad_even_odd p q _
    have hsum' :
        ∑ r ∈ Finset.range N, ((2 * (p : ℤ) * (q : ℤ) + (p : ℤ)) + ((p : ℤ) - ((A ∩ arcK N k r).card : ℤ))) =
        (2 : ℤ) * ((m : ℤ) * zInt (l : ℤ) + (l : ℤ) * zInt (m : ℤ) + (l : ℤ) * (m : ℤ)) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, hsum_a, hNcast, hzl, hzm, hl2, hm2, hk2]
      ring
    rw [← hsum']
    exact hsum
  · -- Case 2b: l = 2p + 1 (odd), m = 2q (even) — symmetric via `b = k - a`!
    have hl2 : (l : ℤ) = 2 * (p : ℤ) + 1 := by omega
    have hm2 : (m : ℤ) = 2 * (q : ℤ) := by omega
    have hk2 : (k : ℤ) = (p : ℤ) + (q : ℤ) := by omega
    have hNcast : (N : ℤ) = 2 * (p : ℤ) + 2 * (q : ℤ) + 1 := by omega
    have hzl : zInt (l : ℤ) = (p : ℤ) * (p : ℤ) := by
      unfold zInt; rw [hl2]; have : (2 * (p : ℤ) + 1) / 2 = p := by omega
      have : (2 * (p : ℤ) + 1 - 1) / 2 = p := by omega
      rw [‹(2 * (p : ℤ) + 1) / 2 = p›, ‹(2 * (p : ℤ) + 1 - 1) / 2 = p›]
    have hzm : zInt (m : ℤ) = (q : ℤ) * ((q : ℤ) - 1) := by
      unfold zInt; rw [hm2]; have : (2 * (q : ℤ)) / 2 = q := by omega
      have : (2 * (q : ℤ) - 1) / 2 = q - 1 := by omega
      rw [‹(2 * (q : ℤ)) / 2 = q›, ‹(2 * (q : ℤ) - 1) / 2 = q - 1›]
    have hsum_a :
        ∑ r ∈ Finset.range N, ((A ∩ arcK N k r).card : ℤ) = (k : ℤ) * (l : ℤ) := by
      have h1 : ∀ r ∈ Finset.range N,
          ((A ∩ arcK N k r).card : ℤ) = ∑ x ∈ A, if x ∈ arcK N k r then (1 : ℤ) else 0 := by
        intro r _
        rw [Finset.sum_boole]
        have hf : A.filter (fun x => x ∈ arcK N k r) = A ∩ arcK N k r := by ext x; simp [Finset.mem_inter]
        rw [hf]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have h2 : ∀ x ∈ A,
          (∑ r ∈ Finset.range N, if x ∈ arcK N k r then (1 : ℤ) else 0) = (k : ℤ) := by
        intro x _; rw [Finset.sum_boole]
        exact_mod_cast card_arcs_containing N k (Nat.div_le_self N 2) x
      rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, hA, mul_comm]
    -- Symmetry: `cutQuad (2p+1) (2q) (p+q) a = cutQuad (2q) (2p+1) (q+p) (p+q - a)`
    have hsum :
        ∑ r ∈ Finset.range N, cutQuad (l : ℤ) (m : ℤ) (k : ℤ) ((A ∩ arcK N k r).card : ℤ) ≥
        ∑ r ∈ Finset.range N, ((2 * (q : ℤ) * (p : ℤ) + (q : ℤ)) + ((q : ℤ) - ((k : ℤ) - ((A ∩ arcK N k r).card : ℤ)))) := by
      refine Finset.sum_le_sum (fun r _ => ?_)
      have hsym_q :
          cutQuad (l : ℤ) (m : ℤ) (k : ℤ) ((A ∩ arcK N k r).card : ℤ) =
          cutQuad (2 * (q : ℤ)) (2 * (p : ℤ) + 1) ((q : ℤ) + (p : ℤ)) ((k : ℤ) - ((A ∩ arcK N k r).card : ℤ)) := by
        unfold cutQuad; rw [hl2, hm2, hk2]; ring
      rw [hsym_q]
      exact cutQuad_even_odd q p _
    have hsum' :
        ∑ r ∈ Finset.range N, ((2 * (q : ℤ) * (p : ℤ) + (q : ℤ)) + ((q : ℤ) - ((k : ℤ) - ((A ∩ arcK N k r).card : ℤ)))) =
        (2 : ℤ) * ((m : ℤ) * zInt (l : ℤ) + (l : ℤ) * zInt (m : ℤ) + (l : ℤ) * (m : ℤ)) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.sum_const, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul,
          hsum_a, hNcast, hzl, hzm, hl2, hm2, hk2]
      ring
    rw [← hsum']
    exact hsum
  · -- Subcase 1b: l = 2p + 1, m = 2q + 1
    have hl2 : (l : ℤ) = 2 * (p : ℤ) + 1 := by omega
    have hm2 : (m : ℤ) = 2 * (q : ℤ) + 1 := by omega
    have hk2 : (k : ℤ) = (p : ℤ) + (q : ℤ) + 1 := by omega
    have hNcast : (N : ℤ) = 2 * ((p : ℤ) + (q : ℤ) + 1) := by omega
    have hzl : zInt (l : ℤ) = (p : ℤ) * (p : ℤ) := by
      unfold zInt; rw [hl2]; have : (2 * (p : ℤ) + 1) / 2 = p := by omega
      have : (2 * (p : ℤ) + 1 - 1) / 2 = p := by omega
      rw [‹(2 * (p : ℤ) + 1) / 2 = p›, ‹(2 * (p : ℤ) + 1 - 1) / 2 = p›]
    have hzm : zInt (m : ℤ) = (q : ℤ) * (q : ℤ) := by
      unfold zInt; rw [hm2]; have : (2 * (q : ℤ) + 1) / 2 = q := by omega
      have : (2 * (q : ℤ) + 1 - 1) / 2 = q := by omega
      rw [‹(2 * (q : ℤ) + 1) / 2 = q›, ‹(2 * (q : ℤ) + 1 - 1) / 2 = q›]
    have hsum :
        ∑ r ∈ Finset.range N, cutQuad (l : ℤ) (m : ℤ) (k : ℤ) ((A ∩ arcK N k r).card : ℤ) ≥
        ∑ _r ∈ Finset.range N, (2 * (p : ℤ) * (q : ℤ) + (p : ℤ) + (q : ℤ) + 1) := by
      refine Finset.sum_le_sum (fun r _ => ?_)
      rw [hl2, hm2, hk2]
      exact cutQuad_odd_odd p q _
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    rw [hNcast] at hsum
    have halg :
        (2 : ℤ) * ((m : ℤ) * zInt (l : ℤ) + (l : ℤ) * zInt (m : ℤ) + (l : ℤ) * (m : ℤ)) =
        2 * ((p : ℤ) + (q : ℤ) + 1) * (2 * (p : ℤ) * (q : ℤ) + (p : ℤ) + (q : ℤ) + 1) := by
      rw [hzl, hzm, hl2, hm2]; ring
    rw [halg]
    exact hsum

/-- Theorem 1 (Abstract Peeling Conclusion): combining the disjointness bound
    `crD ≥ crDel + (n - 2) * z(l + m) + ∑_{a∈A, b∈B} (cycDist - 1)` with Lemmas 1 and 2
    gives `crD ≥ crDel + (H(l, m, n) - H(l, m, n - 2))` for ALL `l, m ≥ 1, n ≥ 2`. -/
theorem general_reversed_pair_peeling (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (_hn : 2 ≤ n)
    (A : Finset (Fin (l + m))) (hA : A.card = l)
    (crD crDel : ℤ)
    (h_disj : crD ≥ crDel + ((n : ℤ) - 2) * zInt ((l : ℤ) + (m : ℤ))
        + ∑ a ∈ A, ∑ b ∈ Aᶜ, ((cycDist (l + m) a b : ℤ) - 1)) :
    crD ≥ crDel + (Htri (l : ℤ) (m : ℤ) (n : ℤ) - Htri (l : ℤ) (m : ℤ) ((n : ℤ) - 2)) := by
  have hlune := cycle_lune_minimum_all l m hl hm A hA
  have hstep := Htri_step2 (l : ℤ) (m : ℤ) (n : ℤ)
  linarith

end Harborth.GeneralReversedPairPeeling

#print axioms Harborth.GeneralReversedPairPeeling.Htri_step2
#print axioms Harborth.GeneralReversedPairPeeling.cycle_lune_minimum_all
#print axioms Harborth.GeneralReversedPairPeeling.general_reversed_pair_peeling
