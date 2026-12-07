import Mathlib.Tactic

/-!
# General Join-Graph & Even-Part Complete Tripartite Horizon Collapse (Pure-Kernel Lean 4)

Formalizes the exact **algebraic and combinatorial cores** of
`PROOF_EVEN_PART_HORIZON_COLLAPSE.md`:

1. **General Join-Graph Even-Step Reduction (`join_even_step_reduction`):**
   For ANY host order `S : ℕ` (even or odd!), ANY integers `c₀, c₁, L : ℤ`,
   and `fJoin S c₀ c₁ n = c₀ + c₁ * n + Z(S, n)`, assuming ONLY 1-vertex deletion
   `(D.delOne u).total ≥ f(2r - 1)` and `X₂ ≥ Z(S, 2r)` (**ZERO lower bound `X₀ ≥ c₀`
   and ZERO sign restriction on `L` required!**):
     `(2r - 1) * L + (X₂ - Z(S, 2r)) ≤ X₀ - c₀`,
   and equivalently, with `F = X₀ - c₀`, `W = 2r * c₁ - X₁`:
     `F + L ≤ W ≤ 2F - (2r - 2) * L` and `(2r - 1) * L ≤ F`.

2. **General Join-Graph Horizon Collapse (`join_even_horizon_collapse`):**
   If `X₀ ≤ P` and `2r ≥ P - c₀ + 2` (`r = r' + 1 ≥ 1`), then `hdel` and `hX2` imply
   `D.total ≥ f(2r)`.

3. **Abstract 4-Subset Counting Cap (`simple_4subset_cap` & `tau4_bipartite_card`):**
   Assuming injectivity of a map from a finite crossing set into a target set `τ₄`,
   `X.card ≤ τ₄.card`; and the product of 2-element subset families of `Fin m` and `Fin n`
   has cardinality `Nat.choose m 2 * Nat.choose n 2`.

4. **All Even-Part `K_{2a, 2b, 2r}` (`even_part_tripartite_horizon_collapse`) and All
   `K_{2, m, 2r}` (`two_part_tripartite_horizon_collapse`) Lower-Bound Implications:**
   - Exact identity `H(2a, 2b, n) = Z(2a, 2b) + (b * z(2a) + a * z(2b)) * n + Z(2a + 2b, n)`.
   - Exact polynomial cap `F_max(2a, 2b) = C(2a, 2) * C(2b, 2) - Z(2a, 2b) = a * b * (3 * a * b - a - b)`.
   - Lower-bound implication `hdel → hX2 → H(2a, 2b, 2r) ≤ D.total` for every
     `2r ≥ F_max(2a, 2b) + 2` (ZERO `X₀ ≥ Z(2a, 2b)` assumption!).
   - Certified cap-based sufficient horizons: `K_{2,2,2r}` (`2r ≥ 4`), `K_{2,4,2r}` (`2r ≥ 8`),
     `K_{2,6,2r}` (`2r ≥ 18`), `K_{4,4,2r}` (`2r ≥ 34`), `K_{4,6,2r}` (`2r ≥ 80`),
     `K_{6,6,2r}` (`2r ≥ 192`), and `K_{2,m,2r}` (`2r ≥ C(m,2) + 2`).

5. **Exact Parity Obstruction & Odd-Step Jump Barriers:**
   - `tripartite_even_step_parity_excess`: for ALL `l, m, r : ℤ`, the 1-step excess equals
     `r * (z(l) * (m % 2) + z(m) * (l % 2))`.
   - `tripartite_even_step_parity_excess_eq_zero_iff`: for positive `l, m, r ≥ 1`, this excess
     vanishes iff `(l % 2 = 0 ∧ m % 2 = 0) ∨ l = 2 ∨ m = 2 ∨ (l = 1 ∧ m = 1)`.
   - `join_odd_step_jump`: on odd `n = 2r + 1`, 1-vertex deletion incurs the exact `+z(S) * r`
     jump (`+12r` for `K_{4,4,2r+1}`).

**Abstraction Boundaries:** `JoinDrawing` models natural-number crossing counts directly (not
topological embeddings); `simple_4subset_cap` assumes the `C₄` injectivity hypothesis;
`tau4_bipartite_card` counts `powersetCard 2 ×ˢ powersetCard 2` without graph-theoretic
identification; the topological `C₄` lemma and general multipartite sharpness construction are
proved in prose; the Harborth upper-bound drawing (needed for `=`) is imported by citation
(Harborth 1971 / Gethner et al. 2017); and finite sharpness instances together with the
continuous-LP and Woodall `D₈` barriers are verified in
`scripts/verify_even_part_horizon_collapse.py`.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

open scoped BigOperators

namespace Harborth.EvenPartHorizonCollapse

/-! ### 1. Zarankiewicz, Harborth, and Linear-Plus-Zarankiewicz Functions over `ℤ` -/

/-- Zarankiewicz factor `z(k) = ⌊k/2⌋ * ⌊(k-1)/2⌋` over `ℤ`. -/
def zInt (k : ℤ) : ℤ := (k / 2) * ((k - 1) / 2)

/-- Zarankiewicz number `Z(S, n) = z(S) * z(n)` over `ℤ`. -/
def ZInt (S n : ℤ) : ℤ := zInt S * zInt n

/-- Exact Harborth tripartite bound `H(l, m, n)` over `ℤ`. -/
def Htri (l m n : ℤ) : ℤ :=
  zInt l * zInt (m + n) + zInt m * zInt (l + n) + zInt n * zInt (l + m)
    - zInt l * zInt m - zInt l * zInt n - zInt m * zInt n

/-- General linear-plus-Zarankiewicz target function `f(n) = c₀ + c₁ * n + Z(S, n)` on `G + K̄_n`. -/
def fJoin (S c₀ c₁ n : ℤ) : ℤ := c₀ + c₁ * n + ZInt S n

lemma zInt_even (a : ℤ) : zInt (2 * a) = a * (a - 1) := by
  unfold zInt
  have h1 : (2 * a) / 2 = a := by omega
  have h2 : (2 * a - 1) / 2 = a - 1 := by omega
  rw [h1, h2]

lemma zInt_odd (a : ℤ) : zInt (2 * a + 1) = a * a := by
  unfold zInt
  have h1 : (2 * a + 1) / 2 = a := by omega
  have h2 : (2 * a + 1 - 1) / 2 = a := by omega
  rw [h1, h2]

lemma zInt_two : zInt 2 = 0 := by decide

lemma zInt_four : zInt 4 = 2 := by decide

lemma zInt_eight : zInt 8 = 12 := by decide

lemma zInt_even_sub_odd (r : ℤ) : zInt (2 * r) - zInt (2 * r - 1) = r - 1 := by
  have hodd : 2 * r - 1 = 2 * (r - 1) + 1 := by ring
  rw [hodd, zInt_even, zInt_odd]
  ring

lemma zInt_odd_sub_even (r : ℤ) : zInt (2 * r + 1) - zInt (2 * r) = r := by
  rw [zInt_odd, zInt_even]
  ring

/-- Exact even-step difference `f(2r) - f(2r - 1) = c₁ + z(S) * (r - 1)`. -/
theorem fJoin_even_sub_odd (S c₀ c₁ r : ℤ) :
    fJoin S c₀ c₁ (2 * r) - fJoin S c₀ c₁ (2 * r - 1) = c₁ + zInt S * (r - 1) := by
  unfold fJoin ZInt
  have h := zInt_even_sub_odd r
  calc
    c₀ + c₁ * (2 * r) + zInt S * zInt (2 * r)
      - (c₀ + c₁ * (2 * r - 1) + zInt S * zInt (2 * r - 1))
      = c₁ + zInt S * (zInt (2 * r) - zInt (2 * r - 1)) := by ring
    _ = c₁ + zInt S * (r - 1) := by rw [h]

/-- Exact odd-step difference `f(2r + 1) - f(2r) = c₁ + z(S) * r`. -/
theorem fJoin_odd_sub_even (S c₀ c₁ r : ℤ) :
    fJoin S c₀ c₁ (2 * r + 1) - fJoin S c₀ c₁ (2 * r) = c₁ + zInt S * r := by
  unfold fJoin ZInt
  have h := zInt_odd_sub_even r
  calc
    c₀ + c₁ * (2 * r + 1) + zInt S * zInt (2 * r + 1)
      - (c₀ + c₁ * (2 * r) + zInt S * zInt (2 * r))
      = c₁ + zInt S * (zInt (2 * r + 1) - zInt (2 * r)) := by ring
    _ = c₁ + zInt S * r := by rw [h]

/-- Exact identity `z(x + 2a) - z(x) = a * x + z(2a)` for all integers `x, a`. -/
lemma zInt_add_even (x a : ℤ) : zInt (x + 2 * a) - zInt x = a * x + zInt (2 * a) := by
  unfold zInt
  have h1 : (x + 2 * a) / 2 = x / 2 + a := by omega
  have h2 : (x + 2 * a - 1) / 2 = (x - 1) / 2 + a := by omega
  have h3 : (2 * a) / 2 = a := by omega
  have h4 : (2 * a - 1) / 2 = a - 1 := by omega
  have h5 : x / 2 + (x - 1) / 2 = x - 1 := by omega
  rw [h1, h2, h3, h4]
  calc
    (x / 2 + a) * ((x - 1) / 2 + a) - x / 2 * ((x - 1) / 2)
      = a * (x / 2 + (x - 1) / 2) + a * a := by ring
    _ = a * (x - 1) + a * a := by rw [h5]
    _ = a * x + a * (a - 1) := by ring

/-- Exact Harborth identity for ALL even-even `K_{2a, 2b, n}` (even AND odd `n`):
`H(2a, 2b, n) = Z(2a, 2b) + (b * z(2a) + a * z(2b)) * n + Z(2a + 2b, n)`. -/
theorem Htri_even_even_eq_fJoin (a b n : ℤ) :
    Htri (2 * a) (2 * b) n =
      fJoin (2 * a + 2 * b) (ZInt (2 * a) (2 * b)) (b * zInt (2 * a) + a * zInt (2 * b)) n := by
  unfold Htri fJoin ZInt
  have h1 : zInt (2 * b + n) - zInt n = b * n + zInt (2 * b) := by
    rw [add_comm]; exact zInt_add_even n b
  have h2 : zInt (2 * a + n) - zInt n = a * n + zInt (2 * a) := by
    rw [add_comm]; exact zInt_add_even n a
  have h3 : zInt (2 * a + 2 * b) - zInt (2 * a) = b * (2 * a) + zInt (2 * b) :=
    zInt_add_even (2 * a) b
  have h4 : zInt (2 * b + n) = zInt n + b * n + zInt (2 * b) := by linarith
  have h5 : zInt (2 * a + n) = zInt n + a * n + zInt (2 * a) := by linarith
  have h6 : zInt (2 * a + 2 * b) = zInt (2 * a) + zInt (2 * b) + 2 * a * b := by linarith
  rw [h4, h5]
  ring

/-- Equivalent factored form `b * z(2a) + a * z(2b) = a * b * (a + b - 2)`. -/
theorem even_even_linear_coeff (a b : ℤ) :
    b * zInt (2 * a) + a * zInt (2 * b) = a * b * (a + b - 2) := by
  rw [zInt_even, zInt_even]; ring

/-- Exact Harborth identity for ALL `K_{2, m, n}` (both even AND odd `m`, all `n`):
`H(2, m, n) = z(m) * n + Z(2 + m, n)`. -/
theorem Htri_two_any_eq_fJoin (m n : ℤ) :
    Htri 2 m n = fJoin (2 + m) 0 (zInt m) n := by
  unfold Htri fJoin ZInt
  have h1 : zInt (2 + n) - zInt n = n + zInt 2 := by
    have := zInt_add_even n 1
    simpa [add_comm] using this
  have h2 : zInt (2 + n) = zInt n + n := by rw [zInt_two] at h1; linarith
  rw [zInt_two, h2]
  ring

/-! ### 2. Abstract Join-Graph Drawing Decomposition `G + K̄_n` -/

/-- Crossing decomposition of any drawing `D` of the join `G + K̄_n` (`|C| = n`):
- `X₀`: crossings purely inside `E(G)`.
- `x₁ u`: crossings between `E(G)` and the star of `u ∈ C` (plus any self-star crossings at `u`).
- `c₂ u v`: crossings between the stars of distinct `u, v ∈ C` (symmetric, zero diagonal). -/
structure JoinDrawing (n : ℕ) where
  X₀ : ℕ
  x₁ : Fin n → ℕ
  c₂ : Fin n → Fin n → ℕ
  c₂_symm : ∀ u v : Fin n, c₂ u v = c₂ v u
  c₂_diag : ∀ u : Fin n, c₂ u u = 0

namespace JoinDrawing

variable {n : ℕ} (D : JoinDrawing n)

/-- Total host-vs-star crossings `X₁ = ∑ u, x₁ u`. -/
def X₁ : ℕ := ∑ u : Fin n, D.x₁ u

/-- Star-crossing degree `d₂(u) = ∑ v, c₂ u v`. -/
def d₂ (u : Fin n) : ℕ := ∑ v : Fin n, D.c₂ u v

/-- Total bipartite-star crossings `X₂ = ∑_{u < v} c₂ u v`. -/
def X₂ : ℕ := ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n => u < v), D.c₂ u v

/-- Total crossing count `cr(D) = X₀ + X₁ + X₂`. -/
def total : ℕ := D.X₀ + D.X₁ + D.X₂

/-- Handshaking identity `∑ u, d₂(u) = 2 * X₂`. -/
lemma sum_d₂_eq_two_X₂ : ∑ u : Fin n, D.d₂ u = 2 * D.X₂ := by
  unfold d₂ X₂
  have hsplit : ∀ u : Fin n,
      ∑ v : Fin n, D.c₂ u v =
      (∑ v ∈ Finset.univ.filter (fun v : Fin n => u < v), D.c₂ u v) +
      (∑ v ∈ Finset.univ.filter (fun v : Fin n => v < u), D.c₂ u v) := fun u => by
    have hpart :
        (Finset.univ : Finset (Fin n)) =
        (Finset.univ.filter (fun v : Fin n => u < v)) ∪
        ((Finset.univ.filter (fun v : Fin n => v < u)) ∪ {u}) := by
      ext v; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        true_and, true_iff]
      rcases lt_trichotomy u v with h | rfl | h
      · exact Or.inl h
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl h)
    have hd1 : Disjoint (Finset.univ.filter (fun v : Fin n => u < v))
        ((Finset.univ.filter (fun v : Fin n => v < u)) ∪ {u}) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_univ,
        true_and] at hv1 hv2
      rcases hv2 with hv2 | rfl
      · exact lt_asymm hv1 hv2
      · exact lt_irrefl _ hv1
    have hd2 : Disjoint (Finset.univ.filter (fun v : Fin n => v < u)) ({u} : Finset (Fin n)) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_univ, true_and] at hv1 hv2
      subst hv2; exact lt_irrefl _ hv1
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, D.c₂_diag u, add_zero]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have hswap :
      (∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n => v < u), D.c₂ u v) =
      (∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n => u < v), D.c₂ u v) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    rw [D.c₂_symm u v]
  rw [hswap, two_mul]

/-- Induced drawing after deleting vertex `u ∈ C` (for `n = m + 1`). -/
def delOne {m : ℕ} (D : JoinDrawing (m + 1)) (u : Fin (m + 1)) : JoinDrawing m where
  X₀ := D.X₀
  x₁ := fun i => D.x₁ (u.succAbove i)
  c₂ := fun i j => D.c₂ (u.succAbove i) (u.succAbove j)
  c₂_symm := fun _ _ => D.c₂_symm _ _
  c₂_diag := fun _ => D.c₂_diag _

/-- Single-vertex deletion identity `D.total = (D.delOne u).total + D.x₁ u + D.d₂ u`. -/
lemma total_eq_delOne_add {m : ℕ} (D : JoinDrawing (m + 1)) (u : Fin (m + 1)) :
    D.total = (D.delOne u).total + D.x₁ u + D.d₂ u := by
  unfold total delOne X₁ X₂ d₂
  simp only []
  have hX1 : ∑ i : Fin (m + 1), D.x₁ i = D.x₁ u + ∑ i : Fin m, D.x₁ (u.succAbove i) :=
    Fin.sum_univ_succAbove D.x₁ u
  -- Prove 2 * X₂(D) = 2 * X₂(D.delOne u) + 2 * d₂(u) using `sum_d₂_eq_two_X₂`
  have h2X2 : 2 * D.X₂ = 2 * (D.delOne u).X₂ + 2 * D.d₂ u := by
    rw [← D.sum_d₂_eq_two_X₂, ← (D.delOne u).sum_d₂_eq_two_X₂]
    unfold d₂ delOne
    simp only []
    rw [Fin.sum_univ_succAbove (fun w => ∑ v : Fin (m + 1), D.c₂ w v) u]
    have hinner : ∀ i : Fin m,
        ∑ v : Fin (m + 1), D.c₂ (u.succAbove i) v =
        D.c₂ (u.succAbove i) u + ∑ j : Fin m, D.c₂ (u.succAbove i) (u.succAbove j) := fun i =>
      Fin.sum_univ_succAbove (fun v => D.c₂ (u.succAbove i) v) u
    simp_rw [hinner]
    rw [Finset.sum_add_distrib]
    have hdu : ∑ i : Fin m, D.c₂ (u.succAbove i) u = ∑ v : Fin (m + 1), D.c₂ u v := by
      rw [Fin.sum_univ_succAbove (fun v => D.c₂ u v) u, D.c₂_diag u, zero_add]
      refine Finset.sum_congr rfl fun i _ => D.c₂_symm _ _
    rw [hdu]
    ring
  have hX2 : D.X₂ = (D.delOne u).X₂ + D.d₂ u := by omega
  unfold X₂ d₂ delOne at hX2
  simp only [] at hX2
  omega

end JoinDrawing

/-! ### 3. Theorem 1 & Theorem 2 — General Join-Graph Even-Step Horizon Collapse (ZERO `X₀ ≥ c₀`!) -/

/-- **Theorem 1 (6-Line General Join-Graph Even-Step Reduction, ZERO lower bound on `X₀`):**
For ANY host order `S : ℕ` (even OR odd), ANY `c₀, c₁, L : ℤ`, ANY `r' : ℕ` (writing `n = 2(r'+1)`),
and ANY abstract `JoinDrawing (2r)` satisfying:
- `(hdel)`: every 1-vertex deletion has `total ≥ fJoin S c₀ c₁ (2r - 1)`,
- `(hX2)`: `X₂ ≥ Z(S, 2r)`,
- `(htot)`: `D.total + L = fJoin S c₀ c₁ (2r)` (for arbitrary integer deficit `L : ℤ`),
we obtain (with **NO** lower bound `X₀ ≥ c₀` and **NO** sign restriction on `L` needed!):
1. `(2r - 1) * L + (X₂ - Z(S, 2r)) ≤ X₀ - c₀`,
2. writing `F = X₀ - c₀` and `W = 2r * c₁ - X₁`:
   `F + L ≤ W`, `W ≤ 2 * F - (2r - 2) * L`, and `(2r - 1) * L ≤ F`. -/
theorem join_even_step_reduction {S r' : ℕ} {c₀ c₁ L : ℤ}
    (D : JoinDrawing (2 * r' + 1 + 1))
    (htot : (D.total : ℤ) + L = fJoin (S : ℤ) c₀ c₁ (2 * ((r' : ℤ) + 1)))
    (hdel : ∀ u : Fin (2 * r' + 1 + 1),
      fJoin (S : ℤ) c₀ c₁ (2 * ((r' : ℤ) + 1) - 1) ≤ ((D.delOne u).total : ℤ))
    (hX2 : ZInt (S : ℤ) (2 * ((r' : ℤ) + 1)) ≤ (D.X₂ : ℤ)) :
    let r : ℤ := (r' : ℤ) + 1
    let F : ℤ := (D.X₀ : ℤ) - c₀
    let E : ℤ := (D.X₂ : ℤ) - ZInt (S : ℤ) (2 * r)
    let W : ℤ := 2 * r * c₁ - (D.X₁ : ℤ)
    (2 * r - 1) * L + E ≤ F ∧
    F + L ≤ W ∧
    W ≤ 2 * F - (2 * r - 2) * L ∧
    (2 * r - 1) * L ≤ F := by
  intro r F E W
  have hdiff : fJoin (S : ℤ) c₀ c₁ (2 * r) - fJoin (S : ℤ) c₀ c₁ (2 * r - 1) =
      c₁ + zInt (S : ℤ) * (r - 1) := fJoin_even_sub_odd (S : ℤ) c₀ c₁ r
  -- Step 1: Per-vertex bound `x₁(u) + d₂(u) + L ≤ c₁ + z(S) * (r - 1)`
  have hper : ∀ u : Fin (2 * r' + 1 + 1),
      (D.x₁ u : ℤ) + (D.d₂ u : ℤ) + L ≤ c₁ + zInt (S : ℤ) * (r - 1) := fun u => by
    have h1 : (D.total : ℤ) = ((D.delOne u).total : ℤ) + (D.x₁ u : ℤ) + (D.d₂ u : ℤ) := by
      exact_mod_cast D.total_eq_delOne_add u
    have h2 := hdel u
    linarith
  -- Step 2: Sum over all `2r` vertices `u`
  have hsum : (D.X₁ : ℤ) + 2 * (D.X₂ : ℤ) + (2 * r) * L ≤
      (2 * r) * (c₁ + zInt (S : ℤ) * (r - 1)) := by
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (2 * r' + 1 + 1))))
      fun u _ => hper u
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hs
    have hX1_cast : (∑ u : Fin (2 * r' + 1 + 1), (D.x₁ u : ℤ)) = (D.X₁ : ℤ) := by
      unfold JoinDrawing.X₁; push_cast; rfl
    have hd2_cast : (∑ u : Fin (2 * r' + 1 + 1), (D.d₂ u : ℤ)) = 2 * (D.X₂ : ℤ) := by
      have h := D.sum_d₂_eq_two_X₂
      have h' : (∑ u : Fin (2 * r' + 1 + 1), (D.d₂ u : ℤ)) = (2 * D.X₂ : ℕ) := by
        rw [← h]; push_cast; rfl
      simpa using h'
    have hcard : ((2 * r' + 1 + 1 : ℕ) : ℤ) = 2 * r := by
      simp only [r]; push_cast; ring
    rw [hX1_cast, hd2_cast, hcard] at hs
    linarith
  -- Step 3: Exact identity `(2 * r) * z(S) * (r - 1) = 2 * Z(S, 2r)`
  have hZ : ZInt (S : ℤ) (2 * r) = zInt (S : ℤ) * (r * (r - 1)) := by
    unfold ZInt; rw [zInt_even r]
  have htot_exp : (D.X₀ : ℤ) + (D.X₁ : ℤ) + (D.X₂ : ℤ) + L =
      c₀ + c₁ * (2 * r) + ZInt (S : ℤ) (2 * r) := by
    have hcast : (D.total : ℤ) = (D.X₀ : ℤ) + (D.X₁ : ℤ) + (D.X₂ : ℤ) := by
      unfold JoinDrawing.total; push_cast; rfl
    unfold fJoin at htot
    linarith
  -- Step 4: Subtract `htot_exp` from `hsum`!
  have hmain : (2 * r - 1) * L + E ≤ F := by
    dsimp only [F, E]
    nlinarith [hZ]
  have hE_nonneg : 0 ≤ E := by dsimp only [E]; linarith
  have hW_eq : W = F + E + L := by
    dsimp only [F, E, W]
    linarith
  refine ⟨hmain, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith

/-- **Theorem 2 (General Join-Graph Even-Step Horizon Collapse):**
For ANY `S : ℕ`, `c₀, c₁ : ℤ`, upper bound `P : ℤ` with `(D.X₀ : ℤ) ≤ P`, and ANY even `2r`
with `2r ≥ P - c₀ + 2`, the two hypotheses `hdel` (`G + K̄_{2r-1} ≥ f(2r-1)`) and
`hX2` (`K_{S, 2r} ≥ Z(S, 2r)`) **unconditionally** imply `D.total ≥ f(2r)`. -/
theorem join_even_horizon_collapse {S r' : ℕ} {c₀ c₁ P : ℤ}
    (D : JoinDrawing (2 * r' + 1 + 1))
    (hX0_max : (D.X₀ : ℤ) ≤ P)
    (hhorizon : P - c₀ + 2 ≤ 2 * ((r' : ℤ) + 1))
    (hdel : ∀ u : Fin (2 * r' + 1 + 1),
      fJoin (S : ℤ) c₀ c₁ (2 * ((r' : ℤ) + 1) - 1) ≤ ((D.delOne u).total : ℤ))
    (hX2 : ZInt (S : ℤ) (2 * ((r' : ℤ) + 1)) ≤ (D.X₂ : ℤ)) :
    fJoin (S : ℤ) c₀ c₁ (2 * ((r' : ℤ) + 1)) ≤ (D.total : ℤ) := by
  by_contra hlt
  push Not at hlt
  set L : ℤ := fJoin (S : ℤ) c₀ c₁ (2 * ((r' : ℤ) + 1)) - (D.total : ℤ)
  have hL : 1 ≤ L := by omega
  have htot : (D.total : ℤ) + L = fJoin (S : ℤ) c₀ c₁ (2 * ((r' : ℤ) + 1)) := by omega
  have hF := (join_even_step_reduction D htot hdel hX2).2.2.2
  have h2r_pos : 1 ≤ 2 * ((r' : ℤ) + 1) - 1 := by omega
  have hmul : 2 * ((r' : ℤ) + 1) - 1 ≤ (2 * ((r' : ℤ) + 1) - 1) * L := by nlinarith
  linarith

/-! ### 4. Combinatorial 4-Subset Simple-Drawing Cap (`C₄` Lemma Interface) -/

/-- **Combinatorial Core of Lemma 1 (4-Subset Simple-Drawing Cap):**
If a finite set of crossings `X` maps into a collection `τ₄` of 4-vertex subsets
(e.g. `{Q ∈ powersetCard 4 V | G[Q] ⊇ 2K₂}`) and the map is injective (every 4-subset
contains at most 1 crossing, by the `C₄` single-crossing lemma), then `X.card ≤ τ₄.card`. -/
theorem simple_4subset_cap {α β : Type*} [DecidableEq β]
    (X : Finset α) (τ₄ : Finset β) (quad : α → β)
    (hmem : ∀ x ∈ X, quad x ∈ τ₄)
    (hC4 : Set.InjOn quad (X : Set α)) :
    X.card ≤ τ₄.card :=
  Finset.card_le_card_of_injOn quad hmem hC4

/-- Exact count of `(2, 2)` 4-subsets in `Fin m ⊕ Fin n`: `C(m, 2) * C(n, 2)`. -/
theorem tau4_bipartite_card (m n : ℕ) :
    ((Finset.univ : Finset (Fin m)).powersetCard 2 ×ˢ
      (Finset.univ : Finset (Fin n)).powersetCard 2).card =
      Nat.choose m 2 * Nat.choose n 2 := by
  rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]

/-- Exact algebraic formula for `F_max(2a, 2b) = C(2a, 2) * C(2b, 2) - Z(2a, 2b) = ab(3ab - a - b)`. -/
theorem Fmax_even_even_formula (a b : ℕ) :
    ((Nat.choose (2 * a) 2 * Nat.choose (2 * b) 2 : ℕ) : ℤ) - ZInt (2 * a) (2 * b) =
      (a : ℤ) * (b : ℤ) * (3 * (a : ℤ) * (b : ℤ) - (a : ℤ) - (b : ℤ)) := by
  have hch : ∀ k : ℕ, ((Nat.choose (2 * k) 2 : ℕ) : ℤ) = (k : ℤ) * (2 * (k : ℤ) - 1) := fun k => by
    rw [Nat.choose_two_right]
    have hmul : 2 * k * (2 * k - 1) / 2 = k * (2 * k - 1) := by
      have : 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
    rw [hmul]
    cases k with
    | zero => simp
    | succ k' =>
      have hsub : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
      rw [hsub]
      push_cast
      ring
  push_cast
  rw [hch a, hch b]
  unfold ZInt
  rw [zInt_even (a : ℤ), zInt_even (b : ℤ)]
  ring

/-! ### 5. Main Headline Theorems for All `K_{2a, 2b, 2r}` and All `K_{2, m, 2r}` -/

/-- **Theorem 3 (General Even-Part Complete Tripartite Horizon Collapse — ZERO `X₀ ≥ Z(2a, 2b)`!):**
For ALL `a, b, r ≥ 1` (writing `r = r' + 1`, `n = 2r`), and ANY simple drawing `D` of
`K_{2a, 2b, 2r}` (satisfying `D.X₀ ≤ C(2a, 2) * C(2b, 2)` by the `C₄` lemma):
whenever `2r ≥ C(2a, 2) * C(2b, 2) - Z(2a, 2b) + 2` (equivalently `2r ≥ ab(3ab - a - b) + 2`),
the two hypotheses `cr(K_{2a, 2b, 2r - 1}) ≥ H(2a, 2b, 2r - 1)` and `cr(K_{2a+2b, 2r}) ≥ Z(2a+2b, 2r)`
**unconditionally** imply `cr(D) ≥ H(2a, 2b, 2r)`. -/
theorem even_part_tripartite_horizon_collapse {a b r' : ℕ}
    (D : JoinDrawing (2 * r' + 1 + 1))
    (hX0_simple : D.X₀ ≤ Nat.choose (2 * a) 2 * Nat.choose (2 * b) 2)
    (hhorizon :
      ((Nat.choose (2 * a) 2 * Nat.choose (2 * b) 2 : ℕ) : ℤ) - ZInt (2 * a) (2 * b) + 2 ≤
        2 * ((r' : ℤ) + 1))
    (hdel : ∀ u : Fin (2 * r' + 1 + 1),
      Htri (2 * a) (2 * b) (2 * ((r' : ℤ) + 1) - 1) ≤ ((D.delOne u).total : ℤ))
    (hX2 : ZInt (2 * a + 2 * b) (2 * ((r' : ℤ) + 1)) ≤ (D.X₂ : ℤ)) :
    Htri (2 * a) (2 * b) (2 * ((r' : ℤ) + 1)) ≤ (D.total : ℤ) := by
  have hH_even := Htri_even_even_eq_fJoin (a : ℤ) (b : ℤ) (2 * ((r' : ℤ) + 1))
  have hH_odd := Htri_even_even_eq_fJoin (a : ℤ) (b : ℤ) (2 * ((r' : ℤ) + 1) - 1)
  have hS : ((2 * a + 2 * b : ℕ) : ℤ) = 2 * (a : ℤ) + 2 * (b : ℤ) := by push_cast; ring
  rw [hH_even, ← hS]
  refine join_even_horizon_collapse (S := 2 * a + 2 * b)
    (c₀ := ZInt (2 * a) (2 * b))
    (c₁ := (b : ℤ) * zInt (2 * a) + (a : ℤ) * zInt (2 * b))
    (P := ((Nat.choose (2 * a) 2 * Nat.choose (2 * b) 2 : ℕ) : ℤ))
    D (by exact_mod_cast hX0_simple) hhorizon ?_ ?_
  · intro u
    rw [hS, ← hH_odd]
    exact hdel u
  · rw [hS]
    exact hX2

/-- **Corollary 3b (All `K_{2, m, 2r}`, BOTH Even AND Odd `m`!):**
For ALL `m : ℕ` (even OR odd!) and ALL even `2r ≥ C(m, 2) + 2`, any simple drawing of `K_{2, m, 2r}`
(with `D.X₀ ≤ C(m, 2)`) satisfies `hdel → hX2 → H(2, m, 2r) ≤ D.total`. -/
theorem two_part_tripartite_horizon_collapse {m r' : ℕ}
    (D : JoinDrawing (2 * r' + 1 + 1))
    (hX0_simple : D.X₀ ≤ Nat.choose m 2)
    (hhorizon : (Nat.choose m 2 : ℤ) + 2 ≤ 2 * ((r' : ℤ) + 1))
    (hdel : ∀ u : Fin (2 * r' + 1 + 1),
      Htri 2 (m : ℤ) (2 * ((r' : ℤ) + 1) - 1) ≤ ((D.delOne u).total : ℤ))
    (hX2 : ZInt (2 + (m : ℤ)) (2 * ((r' : ℤ) + 1)) ≤ (D.X₂ : ℤ)) :
    Htri 2 (m : ℤ) (2 * ((r' : ℤ) + 1)) ≤ (D.total : ℤ) := by
  have hH_even := Htri_two_any_eq_fJoin (m : ℤ) (2 * ((r' : ℤ) + 1))
  have hH_odd := Htri_two_any_eq_fJoin (m : ℤ) (2 * ((r' : ℤ) + 1) - 1)
  have hS : ((2 + m : ℕ) : ℤ) = 2 + (m : ℤ) := by push_cast; ring
  rw [hH_even, ← hS]
  refine join_even_horizon_collapse (S := 2 + m) (c₀ := 0) (c₁ := zInt (m : ℤ))
    (P := (Nat.choose m 2 : ℤ)) D (by exact_mod_cast hX0_simple) (by linarith) ?_ ?_
  · intro u
    rw [hS, ← hH_odd]
    exact hdel u
  · rw [hS]
    exact hX2

/-- Certified concrete collapse horizons for small `(2a, 2b)`:
- `K_{2,2,2r}`: `F_max = 1`, collapses for `2r ≥ 4`;
- `K_{2,4,2r}`: `F_max = 6`, collapses for `2r ≥ 8`;
- `K_{2,6,2r}`: `F_max = 15`, collapses for `2r ≥ 18`;
- `K_{4,4,2r}`: `F_max = 32`, collapses for `2r ≥ 34` (vs. old Thm 6.58 `70`);
- `K_{4,6,2r}`: `F_max = 78`, collapses for `2r ≥ 80` (vs. old Thm 6.58 `170`);
- `K_{6,6,2r}`: `F_max = 189`, collapses for `2r ≥ 192` (vs. old Thm 6.58 `416`). -/
theorem concrete_horizons_certified :
    ((Nat.choose 2 2 * Nat.choose 2 2 : ℕ) : ℤ) - ZInt 2 2 + 2 ≤ 4 ∧
    ((Nat.choose 2 2 * Nat.choose 4 2 : ℕ) : ℤ) - ZInt 2 4 + 2 ≤ 8 ∧
    ((Nat.choose 2 2 * Nat.choose 6 2 : ℕ) : ℤ) - ZInt 2 6 + 2 ≤ 18 ∧
    ((Nat.choose 4 2 * Nat.choose 4 2 : ℕ) : ℤ) - ZInt 4 4 + 2 ≤ 34 ∧
    ((Nat.choose 4 2 * Nat.choose 6 2 : ℕ) : ℤ) - ZInt 4 6 + 2 ≤ 80 ∧
    ((Nat.choose 6 2 * Nat.choose 6 2 : ℕ) : ℤ) - ZInt 6 6 + 2 ≤ 192 := by
  decide

/-- Concrete corollary for `K_{4, 4, 2r}`: for EVERY even `2r ≥ 34`,
`cr(K_{4,4,2r-1}) ≥ H` and `cr(K_{8, 2r}) ≥ Z` unconditionally imply `cr(K_{4,4,2r}) ≥ H`. -/
theorem K44_2r_horizon_collapse_ge_34 {r' : ℕ} (hr : 16 ≤ r')
    (D : JoinDrawing (2 * r' + 1 + 1))
    (hX0_simple : D.X₀ ≤ 36)
    (hdel : ∀ u : Fin (2 * r' + 1 + 1),
      Htri 4 4 (2 * ((r' : ℤ) + 1) - 1) ≤ ((D.delOne u).total : ℤ))
    (hX2 : ZInt 8 (2 * ((r' : ℤ) + 1)) ≤ (D.X₂ : ℤ)) :
    Htri 4 4 (2 * ((r' : ℤ) + 1)) ≤ (D.total : ℤ) := by
  have h36 : Nat.choose (2 * 2) 2 * Nat.choose (2 * 2) 2 = 36 := by decide
  have hZ44 : ZInt (2 * ((2 : ℕ) : ℤ)) (2 * ((2 : ℕ) : ℤ)) = 4 := by decide
  refine even_part_tripartite_horizon_collapse (a := 2) (b := 2) D (by rw [h36]; exact hX0_simple)
    (by rw [h36, hZ44]; omega) hdel hX2

/-! ### 6. Exact Structural Barriers: General Parity Excess & Odd-Step `+z(S) * r` Jump -/

/-- Exact parity identity for the 1-step even-`n` linear excess in `K_{l, m, 2r}` (all `l, m, r : ℤ`):
`2r * (H(l, m, 2r) - H(l, m, 2r - 1)) - (H(l, m, 2r) - Z(l, m) + Z(l + m, 2r)) = r * (z(l) * (m % 2) + z(m) * (l % 2))`.
For positive integers `l, m, r ≥ 1`, see `tripartite_even_step_parity_excess_eq_zero_iff` below for
the exact vanishing classification (in particular, `K_{3,3,2r}` and `K_{3,4,2r}` both have excess
`+2r`, so 1-vertex deletion alone does not collapse them). -/
theorem tripartite_even_step_parity_excess (l m r : ℤ) :
    2 * r * (Htri l m (2 * r) - Htri l m (2 * r - 1))
      - (Htri l m (2 * r) - ZInt l m + ZInt (l + m) (2 * r)) =
    r * (zInt l * (m % 2) + zInt m * (l % 2)) := by
  unfold Htri ZInt zInt
  have hm_even : (m + 2 * r) / 2 = m / 2 + r := by omega
  have hm_even1 : (m + 2 * r - 1) / 2 = (m - 1) / 2 + r := by omega
  have hm_odd : (m + (2 * r - 1)) / 2 = (m - 1) / 2 + r := by omega
  have hm_odd1 : (m + (2 * r - 1) - 1) / 2 = m / 2 + r - 1 := by omega
  have hl_even : (l + 2 * r) / 2 = l / 2 + r := by omega
  have hl_even1 : (l + 2 * r - 1) / 2 = (l - 1) / 2 + r := by omega
  have hl_odd : (l + (2 * r - 1)) / 2 = (l - 1) / 2 + r := by omega
  have hl_odd1 : (l + (2 * r - 1) - 1) / 2 = l / 2 + r - 1 := by omega
  have hr_even : (2 * r) / 2 = r := by omega
  have hr_even1 : (2 * r - 1) / 2 = r - 1 := by omega
  have hr_odd : (2 * r - 1 - 1) / 2 = r - 1 := by omega
  have hm_par : m % 2 = 1 - m / 2 + (m - 1) / 2 := by omega
  have hl_par : l % 2 = 1 - l / 2 + (l - 1) / 2 := by omega
  rw [hm_even, hm_even1, hm_odd, hm_odd1, hl_even, hl_even1, hl_odd, hl_odd1,
    hr_even, hr_even1, hr_odd, hm_par, hl_par]
  ring

/-- Exact positive-integer iff classification for Proposition 1:
for all positive integers `l, m, r ≥ 1`, the 1-step even-`n` parity excess
`r * (z(l) * (m % 2) + z(m) * (l % 2))` vanishes iff `l, m` are both even, or one of `l, m`
equals `2`, or `l = m = 1` (the full disjunction is unchanged if the last clause `l = 1 ∧ m = 1`
is written as `l ≤ 2 ∧ m ≤ 2`, since the preceding disjuncts already cover `l = 2` and `m = 2`). -/
theorem tripartite_even_step_parity_excess_eq_zero_iff (l m r : ℤ)
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    r * (zInt l * (m % 2) + zInt m * (l % 2)) = 0 ↔
      (l % 2 = 0 ∧ m % 2 = 0) ∨ l = 2 ∨ m = 2 ∨ (l = 1 ∧ m = 1) := by
  have hz_nonneg : ∀ k : ℤ, 1 ≤ k → 0 ≤ zInt k := fun k hk => by
    unfold zInt
    have h1 : 0 ≤ k / 2 := by omega
    have h2 : 0 ≤ (k - 1) / 2 := by omega
    exact mul_nonneg h1 h2
  have hz_eq_zero : ∀ k : ℤ, 1 ≤ k → (zInt k = 0 ↔ k ≤ 2) := fun k hk => by
    unfold zInt
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h1 | h2 <;> omega
    · intro hle
      have : k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl <;> decide
  have hzl : 0 ≤ zInt l := hz_nonneg l hl
  have hzm : 0 ≤ zInt m := hz_nonneg m hm
  have hml : 0 ≤ m % 2 := by omega
  have hll : 0 ≤ l % 2 := by omega
  have ht1 : 0 ≤ zInt l * (m % 2) := mul_nonneg hzl hml
  have ht2 : 0 ≤ zInt m * (l % 2) := mul_nonneg hzm hll
  constructor
  · intro h
    have hsum : zInt l * (m % 2) + zInt m * (l % 2) = 0 := by
      rcases mul_eq_zero.mp h with hr0 | hs
      · omega
      · exact hs
    have h1 : zInt l * (m % 2) = 0 := by linarith
    have h2 : zInt m * (l % 2) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with hzl0 | hm0 <;> rcases mul_eq_zero.mp h2 with hzm0 | hl0
    · have hl2 : l ≤ 2 := (hz_eq_zero l hl).mp hzl0
      have hm2 : m ≤ 2 := (hz_eq_zero m hm).mp hzm0
      omega
    · have hl2 : l ≤ 2 := (hz_eq_zero l hl).mp hzl0
      omega
    · have hm2 : m ≤ 2 := (hz_eq_zero m hm).mp hzm0
      omega
    · exact Or.inl ⟨hl0, hm0⟩
  · intro h
    rcases h with ⟨hl0, hm0⟩ | rfl | rfl | ⟨rfl, rfl⟩
    · rw [hl0, hm0]; ring
    · have h20 : (2 : ℤ) % 2 = 0 := by decide
      rw [zInt_two, h20]; ring
    · have h20 : (2 : ℤ) % 2 = 0 := by decide
      rw [zInt_two, h20]; ring
    · have h1 : zInt 1 = 0 := by decide
      rw [h1]; ring

/-- **Odd-Step `+z(S) * r` Jump Barrier (`join_odd_step_jump`):**
On odd `n = 2r + 1`, the exact same 1-vertex deletion summation yields
`2r * L + (X₂ - Z(S, 2r + 1)) ≤ (X₀ - c₀) + z(S) * r`.
For `K_{4,4,2r+1}` (`S = 8, z(8) = 12`), the `+12r` jump overwhelms `2r * L` at `L = 1`,
making pure 1-vertex deletion vacuous for bounding `F = X₀ - 4` on odd `n`. -/
theorem join_odd_step_jump {S r : ℕ} {c₀ c₁ L : ℤ}
    (D : JoinDrawing (2 * r + 1))
    (htot : (D.total : ℤ) + L = fJoin (S : ℤ) c₀ c₁ (2 * (r : ℤ) + 1))
    (hdel : ∀ u : Fin (2 * r + 1),
      fJoin (S : ℤ) c₀ c₁ (2 * (r : ℤ)) ≤ ((D.delOne u).total : ℤ)) :
    2 * (r : ℤ) * L + ((D.X₂ : ℤ) - ZInt (S : ℤ) (2 * (r : ℤ) + 1)) ≤
      ((D.X₀ : ℤ) - c₀) + zInt (S : ℤ) * (r : ℤ) := by
  have hdiff := fJoin_odd_sub_even (S : ℤ) c₀ c₁ (r : ℤ)
  have hper : ∀ u : Fin (2 * r + 1),
      (D.x₁ u : ℤ) + (D.d₂ u : ℤ) + L ≤ c₁ + zInt (S : ℤ) * (r : ℤ) := fun u => by
    have h1 : (D.total : ℤ) = ((D.delOne u).total : ℤ) + (D.x₁ u : ℤ) + (D.d₂ u : ℤ) := by
      exact_mod_cast D.total_eq_delOne_add u
    have h2 := hdel u
    linarith
  have hsum : (D.X₁ : ℤ) + 2 * (D.X₂ : ℤ) + (2 * (r : ℤ) + 1) * L ≤
      (2 * (r : ℤ) + 1) * (c₁ + zInt (S : ℤ) * (r : ℤ)) := by
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (2 * r + 1))))
      fun u _ => hper u
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hs
    have hX1_cast : (∑ u : Fin (2 * r + 1), (D.x₁ u : ℤ)) = (D.X₁ : ℤ) := by
      unfold JoinDrawing.X₁; push_cast; rfl
    have hd2_cast : (∑ u : Fin (2 * r + 1), (D.d₂ u : ℤ)) = 2 * (D.X₂ : ℤ) := by
      have h := D.sum_d₂_eq_two_X₂
      have h' : (∑ u : Fin (2 * r + 1), (D.d₂ u : ℤ)) = (2 * D.X₂ : ℕ) := by
        rw [← h]; push_cast; rfl
      simpa using h'
    have hcard : ((2 * r + 1 : ℕ) : ℤ) = 2 * (r : ℤ) + 1 := by push_cast; ring
    rw [hX1_cast, hd2_cast, hcard] at hs
    linarith
  have hZ : ZInt (S : ℤ) (2 * (r : ℤ) + 1) = zInt (S : ℤ) * ((r : ℤ) * (r : ℤ)) := by
    unfold ZInt; rw [zInt_odd (r : ℤ)]
  have htot_exp : (D.X₀ : ℤ) + (D.X₁ : ℤ) + (D.X₂ : ℤ) + L =
      c₀ + c₁ * (2 * (r : ℤ) + 1) + ZInt (S : ℤ) (2 * (r : ℤ) + 1) := by
    have hcast : (D.total : ℤ) = (D.X₀ : ℤ) + (D.X₁ : ℤ) + (D.X₂ : ℤ) := by
      unfold JoinDrawing.total; push_cast; rfl
    unfold fJoin at htot
    linarith
  nlinarith [hZ]

end Harborth.EvenPartHorizonCollapse

-- Full Axiom Audit (must show ONLY standard [propext, Classical.choice, Quot.sound])
#print axioms Harborth.EvenPartHorizonCollapse.join_even_step_reduction
#print axioms Harborth.EvenPartHorizonCollapse.join_even_horizon_collapse
#print axioms Harborth.EvenPartHorizonCollapse.simple_4subset_cap
#print axioms Harborth.EvenPartHorizonCollapse.tau4_bipartite_card
#print axioms Harborth.EvenPartHorizonCollapse.Fmax_even_even_formula
#print axioms Harborth.EvenPartHorizonCollapse.even_part_tripartite_horizon_collapse
#print axioms Harborth.EvenPartHorizonCollapse.two_part_tripartite_horizon_collapse
#print axioms Harborth.EvenPartHorizonCollapse.concrete_horizons_certified
#print axioms Harborth.EvenPartHorizonCollapse.K44_2r_horizon_collapse_ge_34
#print axioms Harborth.EvenPartHorizonCollapse.tripartite_even_step_parity_excess
#print axioms Harborth.EvenPartHorizonCollapse.tripartite_even_step_parity_excess_eq_zero_iff
#print axioms Harborth.EvenPartHorizonCollapse.join_odd_step_jump
