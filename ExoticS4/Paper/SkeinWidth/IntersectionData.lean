/-
Paper F, Theorem 7.1: counting intersection data and generator tuples.
-/
module

public import ExoticS4.Paper.SkeinWidth.MatchingCount

/-!
# Counting intersection data and generator tuples (F l.≈4289-4291, 4304-4306)

The proof of Theorem F:7.1 (F l.≈4283) begins by cutting away the two-skeleton. Up to motion,
the data of at most `n` framed intersection points on the triangles allow `exp(O(n))` choices:
one records for each point its triangle and its sign, since points in a triangle interior can
move past one another and the framings of a given sign vary in a connected space
(F l.≈4289-4291). For fixed intersection data the complement has `O(n)` link ends on the
interfaces, and the Catalan bound on noncrossing matchings gives `exp(O(n))` choices for the
full tuple of matching generators of Lemma F:2.2, one per interface (F l.≈4304-4306). This file
makes both counts explicit; no topology enters.

* `boundedSum ι n`: the functions `ι → ℕ` with sum at most `n`; `card_boundedSum_le`: there are
  at most `2 ^ (n + |ι|)` of them (a weighted stars-and-bars bound).
* `intersectionData T n`: intersection data up to motion for `T` triangles, i.e. the number of
  points of each sign on each triangle, with at most `n` points in all;
  `card_intersectionData_le`: there are at most `2 ^ (n + 2 T)` of them.
* `Matching.natCard_pi_le`: the tuples of crossingless matchings of `2 m_i` points, one per
  interface, number at most `4 ^ (Σ m_i)`.
* `natCard_generatorTuples_le`: if for every intersection data the interfaces carry
  `2 m_i` ends with `Σ m_i ≤ a n`, the pairs (intersection data, generator tuple) number at most
  `2 ^ (n + 2 T) * 4 ^ (a n)`; `natCard_generatorTuples_le_exp` restates this as
  `exp ((log 2 + 2 a log 2) n + 2 T log 2)`.

**Scope.** Not formalized here: that intersection data related by motion give the same
fillings after excision (F l.≈4291-4297), and the bound `O(n)` on the number of ends, which
comes from the bounded number of tetrahedra incident to a triangle (F l.≈4302-4304). The latter
enters as the hypothesis `Σ m_i ≤ a n`.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.SkeinWidth

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The functions `ι → ℕ` whose values add up to at most `n`. -/
def boundedSum (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun _ => range (n + 1)).filter fun c => ∑ j, c j ≤ n

@[simp]
theorem mem_boundedSum {n : ℕ} {c : ι → ℕ} : c ∈ boundedSum ι n ↔ ∑ j, c j ≤ n := by
  simp only [boundedSum, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  intro h j
  exact Nat.lt_succ_of_le ((single_le_sum (fun i _ => Nat.zero_le (c i)) (mem_univ j)).trans h)

/-- **Stars and bars, exponential form.** There are at most `2 ^ (n + |ι|)` functions `ι → ℕ`
with sum at most `n`. -/
theorem card_boundedSum_le (n : ℕ) : #(boundedSum ι n) ≤ 2 ^ (n + Fintype.card ι) := by
  have key : (#(boundedSum ι n) : ℝ) ≤ 2 ^ n * 2 ^ Fintype.card ι := by
    calc (#(boundedSum ι n) : ℝ) = ∑ _c ∈ boundedSum ι n, (1 : ℝ) := by simp
      _ ≤ ∑ c ∈ boundedSum ι n, 2 ^ n * ∏ j, (1 / 2 : ℝ) ^ c j := by
        refine sum_le_sum fun c hc => ?_
        rw [prod_pow_eq_pow_sum, one_div_pow, mul_one_div, one_le_div (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) (mem_boundedSum.1 hc)
      _ ≤ ∑ c ∈ Fintype.piFinset fun _ : ι => range (n + 1),
            2 ^ n * ∏ j, (1 / 2 : ℝ) ^ c j :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = 2 ^ n * (∑ i ∈ range (n + 1), (1 / 2 : ℝ) ^ i) ^ Fintype.card ι := by
        rw [← mul_sum, ← prod_univ_sum, prod_const, card_univ]
      _ ≤ 2 ^ n * 2 ^ Fintype.card ι := by
        gcongr
        exact sum_geometric_two_le (n + 1)
  have h : (2 : ℝ) ^ n * 2 ^ Fintype.card ι = ((2 ^ (n + Fintype.card ι) : ℕ) : ℝ) := by
    push_cast
    rw [pow_add]
  exact_mod_cast key.trans h.le

/-- **Intersection data up to motion** (F l.≈4289-4291): for `T` triangles, the number of
intersection points of each sign (`Bool`) on each triangle, with at most `n` points in all. -/
abbrev intersectionData (T n : ℕ) : Finset (Fin T × Bool → ℕ) :=
  boundedSum (Fin T × Bool) n

/-- **The count of intersection data** (F l.≈4289-4291): for `T` triangles there are at most
`2 ^ (n + 2 T)` choices of intersection data with at most `n` points, explicit for the paper's
`exp(O(n))`. -/
theorem card_intersectionData_le (T n : ℕ) : #(intersectionData T n) ≤ 2 ^ (n + 2 * T) := by
  have := card_boundedSum_le (ι := Fin T × Bool) n
  simpa [Fintype.card_prod, mul_comm] using this

/-- **The count of generator tuples** (F l.≈4304-4306): tuples of crossingless matchings of
`2 m_i` points, one for each interface `i`, number at most `4 ^ (Σ m_i)`. -/
theorem _root_.ExoticS4.Matching.natCard_pi_le {κ : Type*} [Fintype κ] (m : κ → ℕ) :
    Nat.card (∀ i, Matching (m i)) ≤ 4 ^ ∑ i, m i := by
  rw [Nat.card_pi, ← prod_pow_eq_pow_sum]
  exact prod_le_prod fun i _ => Matching.natCard_le

/-- **Joint count of intersection data and generator tuples** (F l.≈4289-4291, 4304-4306). If
for each intersection data `c` with at most `n` points the interfaces `i : κ` carry `2 m c i`
ends with `Σ_i m c i ≤ a n`, then the pairs of intersection data and generator tuples number at
most `2 ^ (n + 2 T) * 4 ^ (a n)`. -/
theorem natCard_generatorTuples_le {κ : Type*} [Fintype κ] {T n a : ℕ}
    (m : (Fin T × Bool → ℕ) → κ → ℕ) (hm : ∀ c ∈ intersectionData T n, ∑ i, m c i ≤ a * n) :
    Nat.card (Σ c : intersectionData T n, ∀ i, Matching (m c i)) ≤
      2 ^ (n + 2 * T) * 4 ^ (a * n) := by
  rw [Nat.card_sigma]
  calc ∑ c : intersectionData T n, Nat.card (∀ i, Matching (m c i))
      ≤ ∑ _c : intersectionData T n, 4 ^ (a * n) := by
        refine sum_le_sum fun c _ => (Matching.natCard_pi_le _).trans ?_
        exact Nat.pow_le_pow_right (by norm_num) (hm c c.property)
    _ = #(intersectionData T n) * 4 ^ (a * n) := by
        rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul]
    _ ≤ 2 ^ (n + 2 * T) * 4 ^ (a * n) :=
        Nat.mul_le_mul_right _ (card_intersectionData_le T n)

/-- The joint count of `natCard_generatorTuples_le` in the form
`exp ((log 2 + 2 a log 2) n + 2 T log 2)`, explicit for the paper's `exp(O(n))`
(F l.≈4289-4291, 4304-4306). -/
theorem natCard_generatorTuples_le_exp {κ : Type*} [Fintype κ] {T n a : ℕ}
    (m : (Fin T × Bool → ℕ) → κ → ℕ) (hm : ∀ c ∈ intersectionData T n, ∑ i, m c i ≤ a * n) :
    (Nat.card (Σ c : intersectionData T n, ∀ i, Matching (m c i)) : ℝ) ≤
      Real.exp ((Real.log 2 + 2 * a * Real.log 2) * n + 2 * T * Real.log 2) := by
  have h := natCard_generatorTuples_le m hm
  have e : ((2 ^ (n + 2 * T) * 4 ^ (a * n) : ℕ) : ℝ) =
      Real.exp ((Real.log 2 + 2 * a * Real.log 2) * n + 2 * T * Real.log 2) := by
    rw [show (2 ^ (n + 2 * T) * 4 ^ (a * n) : ℕ) = 2 ^ (n + 2 * a * n + 2 * T) by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; ring_nf]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    push_cast
    ring
  exact (Nat.cast_le.2 h).trans e.le

end ExoticS4.SkeinWidth
