/-
Paper F, Theorem 7.1: the counting step of the dimension bound.
-/
module

public import Mathlib

/-!
# Counting the bar terms in the dimension bound (F l.≈4316-4354)

Theorem F:7.1 (F l.≈4283) bounds the dimension `D_W(n)` of the width-zero subspace by
`log (1 + D_W(n)) ≤ C n² log (2 + n)`. Its proof ends with a count of the terms of the gluing
bars (F l.≈4316-4354): the sum of the quantum degrees of the arrows is `O(n²)`
(F l.≈4328-4333), for a fixed source matching an arrow of degree `s > 0` has at most
`(2 + n)^{C₁ s}` choices of target matching and basis arrow (F l.≈4335-4343), the lists of
positive arrow degrees in the finitely many bars are compositions of integers up to `O(n²)`
with separators for the bars (F l.≈4344-4346), and the factors for the intersection data and
the four-ball ranks are `exp(O(n²))` (F l.≈4346-4349). This file formalizes the arithmetic of
this count; no topology enters.

* `barCompositions B N`: the finite set of `B`-tuples of compositions (lists of positive
  integers) whose sizes add up to at most `N`, i.e. the lists of positive degrees with total at
  most `N`, cut by separators into `B` bars.
* `card_barCompositions_le`: there are at most `2 ^ (2 N + B)` of them.
* `barDegreeLists`, `ncard_barDegreeLists_le`: the same bound for `B`-tuples of lists of
  positive integers with total at most `N`, stated without `Composition`.
* `sum_prod_blocks_le`: multiplying per-arrow bounds `A s ≤ x ^ (C₁ s)` along all arrows and
  summing over all degree lists gives at most `2 ^ (2 N + B) * x ^ (C₁ N)`.
* `log_one_add_le_of_le_sum_prod`: if `D ≤ F * ∑ ∏ A` with `F ≤ exp (K n²)`,
  `A s ≤ (2 + n) ^ (C₁ s)` and total degree `N ≤ a n²`, then
  `log (1 + D) ≤ (1 + K + 2 a + B + C₁ a) n² log (2 + n)` for `n ≥ 1`.
* `exists_log_one_add_le`: the same with a constant `C` depending only on `a`, `B`, `C₁`, `K`,
  as in the statement of Theorem F:7.1.

**Scope.** Not formalized here: the width-zero subspace and its spanning set (F l.≈4283-4315),
the bounds on the four-ball entries (F l.≈4316-4327), the positivity of the arrow degrees from
Lemma F:2.2 and the bound `O(n²)` on their sum (F l.≈4328-4333), the rematching bound for a
single arrow (F l.≈4335-4343), and the passage from the first page of the length filtration to
the filtered colimit (F l.≈4349-4352). These enter here only as the hypotheses of
`log_one_add_le_of_le_sum_prod`.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.SkeinWidth

open Finset

/-- The finite set of compositions (lists of positive integers) of the integers `0, …, N`,
each recorded together with the integer it composes. -/
def compositionsUpTo (N : ℕ) : Finset (Σ n, Composition n) :=
  (range (N + 1)).sigma fun _ => univ

@[simp]
theorem mem_compositionsUpTo {N : ℕ} {c : Σ n, Composition n} :
    c ∈ compositionsUpTo N ↔ c.1 ≤ N := by
  simp [compositionsUpTo]

/-- The `B`-tuples of compositions whose sizes add up to at most `N`: a list of positive degrees
with total at most `N`, cut by separators into `B` bars (F l.≈4344-4346). -/
def barCompositions (B N : ℕ) : Finset (Fin B → Σ n, Composition n) :=
  (Fintype.piFinset fun _ => compositionsUpTo N).filter fun c => ∑ i, (c i).1 ≤ N

@[simp]
theorem mem_barCompositions {B N : ℕ} {c : Fin B → Σ n, Composition n} :
    c ∈ barCompositions B N ↔ ∑ i, (c i).1 ≤ N := by
  simp only [barCompositions, mem_filter, Fintype.mem_piFinset, mem_compositionsUpTo,
    and_iff_right_iff_imp]
  intro h i
  exact (single_le_sum (fun j _ => Nat.zero_le (c j).1) (mem_univ i)).trans h

/-- The weighted count of compositions of size at most `N`, each of size `n` with weight
`4⁻ⁿ`, is at most `2`. -/
theorem sum_compositionsUpTo_le (N : ℕ) :
    ∑ c ∈ compositionsUpTo N, (1 / 4 : ℝ) ^ c.1 ≤ 2 := by
  rw [compositionsUpTo, sum_sigma]
  simp only [sum_const, card_univ, composition_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine le_trans (sum_le_sum fun n _ => ?_) (sum_geometric_two_le (N + 1))
  calc (2 : ℝ) ^ (n - 1) * (1 / 4) ^ n ≤ 2 ^ n * (1 / 4) ^ n := by
        gcongr
        · norm_num
        · exact Nat.sub_le n 1
    _ = (1 / 2) ^ n := by rw [← mul_pow]; norm_num

/-- **Compositions with separators** (F l.≈4344-4346). There are at most `2 ^ (2 N + B)` lists of
positive integers with total at most `N` cut by separators into `B` bars. -/
theorem card_barCompositions_le (B N : ℕ) : #(barCompositions B N) ≤ 2 ^ (2 * N + B) := by
  have key : (#(barCompositions B N) : ℝ) ≤ 4 ^ N * 2 ^ B := by
    calc (#(barCompositions B N) : ℝ) = ∑ _c ∈ barCompositions B N, (1 : ℝ) := by simp
      _ ≤ ∑ c ∈ barCompositions B N, 4 ^ N * ∏ i, (1 / 4 : ℝ) ^ (c i).1 := by
        refine sum_le_sum fun c hc => ?_
        rw [prod_pow_eq_pow_sum, one_div_pow, mul_one_div,
          one_le_div (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) (mem_barCompositions.1 hc)
      _ ≤ ∑ c ∈ Fintype.piFinset fun _ : Fin B => compositionsUpTo N,
            4 ^ N * ∏ i, (1 / 4 : ℝ) ^ (c i).1 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = 4 ^ N * (∑ c ∈ compositionsUpTo N, (1 / 4 : ℝ) ^ c.1) ^ B := by
        rw [← mul_sum, sum_pow']
      _ ≤ 4 ^ N * 2 ^ B := by
        gcongr
        exact sum_compositionsUpTo_le N
  have h : (4 : ℝ) ^ N * 2 ^ B = ((2 ^ (2 * N + B) : ℕ) : ℝ) := by
    push_cast
    rw [pow_add, pow_mul]
    norm_num
  exact_mod_cast key.trans h.le

/-- The `B`-tuples of lists of positive integers whose sums add up to at most `N`. -/
def barDegreeLists (B N : ℕ) : Set (Fin B → List ℕ) :=
  {f | (∀ i, ∀ d ∈ f i, 0 < d) ∧ ∑ i, (f i).sum ≤ N}

theorem barDegreeLists_subset (B N : ℕ) :
    barDegreeLists B N ⊆
      ((barCompositions B N).image fun c i => (c i).2.blocks : Set (Fin B → List ℕ)) := by
  rintro f ⟨hpos, hsum⟩
  refine mem_coe.2 (mem_image.2 ⟨fun i => ⟨(f i).sum, ⟨f i, hpos i _, rfl⟩⟩, ?_, rfl⟩)
  exact mem_barCompositions.2 hsum

theorem barDegreeLists_finite (B N : ℕ) : (barDegreeLists B N).Finite :=
  (Finset.finite_toSet _).subset (barDegreeLists_subset B N)

/-- The bound of `card_barCompositions_le` for tuples of lists of positive integers. -/
theorem ncard_barDegreeLists_le (B N : ℕ) : (barDegreeLists B N).ncard ≤ 2 ^ (2 * N + B) := by
  refine (Set.ncard_le_ncard (barDegreeLists_subset B N) (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact card_image_le.trans (card_barCompositions_le B N)

/-- **Product of per-arrow bounds** along one list of degrees: if an arrow of degree `d` has at
most `x ^ (C₁ d)` choices, a list of degrees with sum `s` has at most `x ^ (C₁ s)` choices
(F l.≈4346-4347). -/
theorem prod_map_le_pow_sum {x : ℝ} {C₁ : ℕ} {A : ℕ → ℝ} (hA0 : ∀ d, 0 ≤ A d)
    (hA : ∀ d, A d ≤ x ^ (C₁ * d)) (l : List ℕ) :
    (l.map A).prod ≤ x ^ (C₁ * l.sum) := by
  induction l with
  | nil => simp
  | cons d l ih =>
    rw [List.map_cons, List.prod_cons, List.sum_cons, mul_add, pow_add]
    exact mul_le_mul (hA d) ih (List.prod_nonneg fun a ha => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
      exact hA0 b) ((hA0 d).trans (hA d))

theorem prod_blocks_nonneg {B : ℕ} {A : ℕ → ℝ} (hA0 : ∀ d, 0 ≤ A d)
    (c : Fin B → Σ n, Composition n) : 0 ≤ ∏ i, ((c i).2.blocks.map A).prod :=
  prod_nonneg fun i _ => List.prod_nonneg fun a ha => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
    exact hA0 b

/-- Multiplying the per-arrow bounds `A d ≤ x ^ (C₁ d)` along all arrows of all bars and summing
over all lists of positive degrees with total at most `N` cut into `B` bars gives at most
`2 ^ (2 N + B) * x ^ (C₁ N)` (F l.≈4344-4348). -/
theorem sum_prod_blocks_le {B N C₁ : ℕ} {x : ℝ} (hx : 1 ≤ x) {A : ℕ → ℝ} (hA0 : ∀ d, 0 ≤ A d)
    (hA : ∀ d, A d ≤ x ^ (C₁ * d)) :
    ∑ c ∈ barCompositions B N, ∏ i, ((c i).2.blocks.map A).prod ≤
      2 ^ (2 * N + B) * x ^ (C₁ * N) := by
  have hterm : ∀ c ∈ barCompositions B N, ∏ i, ((c i).2.blocks.map A).prod ≤ x ^ (C₁ * N) := by
    intro c hc
    calc ∏ i, ((c i).2.blocks.map A).prod ≤ ∏ i, x ^ (C₁ * (c i).1) := by
          refine prod_le_prod₀ (fun i _ => List.prod_nonneg fun a ha => ?_) fun i _ => ?_
          · obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
            exact hA0 b
          · simpa [(c i).2.blocks_sum] using prod_map_le_pow_sum hA0 hA (c i).2.blocks
      _ = x ^ (C₁ * ∑ i, (c i).1) := by rw [prod_pow_eq_pow_sum, mul_sum]
      _ ≤ x ^ (C₁ * N) :=
          pow_le_pow_right₀ hx (Nat.mul_le_mul_left C₁ (mem_barCompositions.1 hc))
  calc ∑ c ∈ barCompositions B N, ∏ i, ((c i).2.blocks.map A).prod
      ≤ ∑ _c ∈ barCompositions B N, x ^ (C₁ * N) := sum_le_sum hterm
    _ = #(barCompositions B N) * x ^ (C₁ * N) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ (2 * N + B) * x ^ (C₁ * N) := by
        gcongr
        exact_mod_cast card_barCompositions_le B N

theorem one_le_log_two_add {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Real.log (2 + n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.le_log_iff_exp_le (by positivity)]
  linarith [Real.exp_one_lt_d9]

/-- **The dimension estimate** of Theorem F:7.1 from the counting step (F l.≈4344-4354), with an
explicit constant. Suppose the sum of the arrow degrees is at most `N ≤ a n²`, an arrow of degree
`d` has at most `A d ≤ (2 + n) ^ (C₁ d)` choices, and the remaining factors (initial matchings,
intersection data, four-ball ranks) contribute `F ≤ exp (K n²)`. If `D` is at most `F` times the
sum over all lists of positive degrees cut into `B` bars of the products of the per-arrow
counts, then `log (1 + D) ≤ (1 + K + 2 a + B + C₁ a) n² log (2 + n)` for `n ≥ 1`. -/
theorem log_one_add_le_of_le_sum_prod {n a B C₁ N : ℕ} {K F D : ℝ} {A : ℕ → ℝ}
    (hn : 1 ≤ n) (hK : 0 ≤ K) (hN : N ≤ a * n ^ 2) (hA0 : ∀ d, 0 ≤ A d)
    (hA : ∀ d, A d ≤ (2 + n : ℝ) ^ (C₁ * d))
    (hF : F ≤ Real.exp (K * n ^ 2)) (hD0 : 0 ≤ D)
    (hD : D ≤ F * ∑ c ∈ barCompositions B N, ∏ i, ((c i).2.blocks.map A).prod) :
    Real.log (1 + D) ≤ (1 + K + 2 * a + B + C₁ * a) * n ^ 2 * Real.log (2 + n) := by
  set x : ℝ := 2 + n with hxdef
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 1 ≤ x := by rw [hxdef]; linarith
  have hlogx : 1 ≤ Real.log x := one_le_log_two_add hn
  have hlog2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by rw [hxdef]; linarith)
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn'
  have hNr : (N : ℝ) ≤ a * n ^ 2 := by exact_mod_cast hN
  set M : ℝ := Real.exp (K * n ^ 2) * (2 ^ (2 * N + B) * x ^ (C₁ * N)) with hM
  have hM1 : 1 ≤ M :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hx))
  have hDM : D ≤ M := hD.trans (mul_le_mul hF (sum_prod_blocks_le hx hA0 hA)
    (sum_nonneg fun c _ => prod_blocks_nonneg hA0 c) (Real.exp_pos _).le)
  have hlogM : Real.log (1 + D) ≤ Real.log 2 + Real.log M := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  have hlogM' : Real.log M =
      K * n ^ 2 + (2 * N + B : ℕ) * Real.log 2 + (C₁ * N : ℕ) * Real.log x := by
    rw [hM, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, add_assoc]
  rw [hlogM'] at hlogM
  push_cast at hlogM
  have hlog2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hB : (B : ℝ) ≤ B * n ^ 2 := le_mul_of_one_le_right (Nat.cast_nonneg B) hn2
  have hlogx0 : 0 ≤ Real.log x := by linarith
  have e1 : Real.log 2 ≤ n ^ 2 * Real.log x := by nlinarith
  have e2 : K * n ^ 2 ≤ K * n ^ 2 * Real.log x := le_mul_of_one_le_right (by positivity) hlogx
  have e3 : (2 * N + B) * Real.log 2 ≤ (2 * a + B) * n ^ 2 * Real.log x := by
    have : (2 * N + B : ℝ) ≤ (2 * a + B) * n ^ 2 := by nlinarith
    calc (2 * N + B) * Real.log 2 ≤ (2 * a + B) * n ^ 2 * Real.log 2 :=
          mul_le_mul_of_nonneg_right this hlog2'
      _ ≤ (2 * a + B) * n ^ 2 * Real.log x :=
          mul_le_mul_of_nonneg_left hlog2 (by positivity)
  have e4 : C₁ * N * Real.log x ≤ C₁ * a * n ^ 2 * Real.log x := by
    have : (C₁ * N : ℝ) ≤ C₁ * a * n ^ 2 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hNr (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right this hlogx0
  nlinarith

/-- **The dimension estimate** of Theorem F:7.1 (F l.≈4283-4285) from the counting step: there is
a constant `C`, depending only on the constants `a`, `B`, `C₁`, `K` of the hypotheses, such that
`log (1 + D) ≤ C n² log (2 + n)` for all `n ≥ 1`. -/
theorem exists_log_one_add_le (a B C₁ : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, ∀ n N : ℕ, ∀ (F D : ℝ) (A : ℕ → ℝ), 1 ≤ n → N ≤ a * n ^ 2 → (∀ d, 0 ≤ A d) →
      (∀ d, A d ≤ (2 + n : ℝ) ^ (C₁ * d)) → F ≤ Real.exp (K * n ^ 2) → 0 ≤ D →
      D ≤ F * ∑ c ∈ barCompositions B N, ∏ i, ((c i).2.blocks.map A).prod →
      Real.log (1 + D) ≤ C * n ^ 2 * Real.log (2 + n) :=
  ⟨1 + K + 2 * a + B + C₁ * a, fun _ _ _ _ _ hn hN hA0 hA hF hD0 hD =>
    log_one_add_le_of_le_sum_prod hn hK hN hA0 hA hF hD0 hD⟩

end ExoticS4.SkeinWidth
