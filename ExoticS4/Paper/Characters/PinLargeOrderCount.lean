module

public import ExoticS4.Paper.Characters.FiniteProjectiveImage
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-!
# Excluding short split meridians on the pin

The divisor count bounds the number of short eigenvalue ratios. The estimate
used in X l.1537–1545 remains linear in the number of points of the slice
after these additional exclusions.
-/

@[expose] public section

namespace ExoticS4.Characters.Marking

open Finset

private theorem succ_le_two_pow (a : ℕ) : a + 1 ≤ 2 ^ a :=
  Nat.rec (by decide) (fun n ih ↦ by grind [pow_succ, Nat.one_le_two_pow]) a

private theorem succ_pow_four_le (a : ℕ) : (a + 1) ^ 4 ≤ 4 ^ 4 * 2 ^ a :=
  calc
    (a + 1) ^ 4 ≤ (4 * (a / 4 + 1)) ^ 4 :=
      Nat.pow_le_pow_left (by omega) _
    _ ≤ (4 * 2 ^ (a / 4)) ^ 4 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (succ_le_two_pow _)) _
    _ = 4 ^ 4 * 2 ^ (4 * (a / 4)) := by rw [mul_pow, ← pow_mul, mul_comm (a / 4)]
    _ ≤ 4 ^ 4 * 2 ^ a :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

/-- A uniform divisor estimate, written with fourth powers to avoid rounding.
This supplies the (q^{3/4}) loss in the strengthened X l.1537–1545 count. -/
theorem card_divisors_pow_four_le (n : ℕ) :
    n.divisors.card ^ 4 ≤ (4 ^ 16) ^ 4 * n := by
  classical
  by_cases hn : n = 0
  · simp [hn]
  let small := n.primeFactors.filter (· < 16)
  have hsmall : small.card ≤ 16 :=
    (card_le_card (show small ⊆ range 16 from
      fun _ hp ↦ mem_range.mpr (mem_filter.mp hp).2)).trans_eq (card_range _)
  have hlocal (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p + 1) ^ 4 ≤ (if p < 16 then 4 ^ 4 else 1) * p ^ n.factorization p := by
    by_cases h : p < 16
    · simpa only [ite_eq_left h] using (succ_pow_four_le (n.factorization p)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _))
    · rw [ite_eq_right h, one_mul]
      exact (Nat.pow_le_pow_left (succ_le_two_pow _) _).trans
        (by rw [← pow_mul, mul_comm (n.factorization p), pow_mul]
            exact Nat.pow_le_pow_left (by omega) _)
  rw [Nat.card_divisors hn, ← prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < 16 then 4 ^ 4 else 1) * p ^ n.factorization p :=
      prod_le_prod hlocal
    _ = (4 ^ 4) ^ small.card * n := by
      rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn, ← prod_filter, prod_const]
    _ ≤ (4 ^ 16) ^ 4 * n := by
      rw [← pow_mul, ← pow_mul, mul_comm 16]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hsmall))


open scoped Classical in
/-- The trace squares accounted for by split eigenvalue ratios of short order
(X l.1537–1545, with the strengthened meridian test). -/
noncomputable def shortSplitTraceSquares (E : Type*) [Field E] [Fintype E] : Finset E :=
  (univ.filter fun r : Eˣ ↦ orderOf r ≤ (Fintype.card E).sqrt + 1).image
    (fun r : Eˣ ↦ (2 : E) + (r : E) + (↑(r⁻¹) : E))

/-- The short-order exclusion costs at most a constant times (q^{3/4})
trace values, uniformly over the finite fields in X l.1537–1545. -/
theorem card_shortSplitTraceSquares_le {E : Type*} [Field E] [Fintype E] :
    ((shortSplitTraceSquares E).card : ℝ) ≤
      2 * 4 ^ 16 * Real.sqrt (Real.sqrt (Fintype.card E)) ^ 3 := by
  let q : ℕ := Fintype.card E
  let x : ℝ := Real.sqrt (Real.sqrt q)
  have hx₀ : 0 ≤ x := Real.sqrt_nonneg _
  have hx₂ : x ^ 2 = Real.sqrt q := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hx₄ : x ^ 4 = q := calc
    _ = (x ^ 2) ^ 2 := by ring
    _ = q := by rw [hx₂, Real.sq_sqrt (by positivity)]
  have hx₁ : 1 ≤ x ^ 2 := by
    rw [hx₂, Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast (by exact Fintype.card_pos_iff.mpr inferInstance : 0 < q)
  have hsqrt : (q.sqrt : ℝ) ≤ x ^ 2 := by
    rw [hx₂, Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast Nat.sqrt_le' q
  have hn : ((q - 1).divisors.card : ℝ) ≤ 4 ^ 16 * x := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
    rw [mul_pow, hx₄]
    exact_mod_cast (card_divisors_pow_four_le (q - 1)).trans
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hcard : ((shortSplitTraceSquares E).card : ℝ) ≤
      ((q - 1).divisors.card : ℝ) * ((q.sqrt : ℝ) + 1) := by
    exact_mod_cast card_trace_sq_of_short_ratio_le_divisors (E := E) (q.sqrt + 1)
  calc
    _ ≤ _ := hcard
    _ ≤ (4 ^ 16 * x) * (2 * x ^ 2) :=
      mul_le_mul hn (by linarith only [hsqrt, hx₁]) (by positivity) (by positivity)
    _ = 2 * 4 ^ 16 * x ^ 3 := by ring

/-- A split meridian whose ratio is short contributes its trace square to the
short-order exclusion set (X l.1537–1545). -/
theorem mem_shortSplitTraceSquares_of_order_sq_le {E : Type*} [Field E] [Fintype E]
    (z : Eˣ) (h : orderOf (z ^ 2) ≤ (Fintype.card E).sqrt + 1) :
    ((z : E) + (↑z⁻¹ : E)) ^ 2 ∈ shortSplitTraceSquares E := by
  classical
  apply mem_image.mpr
  refine ⟨z ^ 2, mem_filter.mpr ⟨mem_univ _, h⟩, ?_⟩
  have hzinv : ((z : E) * (↑z⁻¹ : E)) = 1 := z.val_inv
  simp only [Units.val_pow_eq_pow_val, ← inv_pow]
  linear_combination -2 * hzinv

open scoped Classical in
/-- The four meridian trace charts bound the points lost by the large-order
test in X l.1537–1545. The point set may already satisfy other tests. -/
theorem card_pin_points_failing_large_order {E P : Type*} [Field E] [Fintype E]
    (points : Finset P) (eigenvalue : Fin 4 → P → Eˣ) (degree : Fin 4 → ℕ)
    (hfiber : ∀ i a, (points.filter fun x ↦
      ((eigenvalue i x : E) + (↑(eigenvalue i x)⁻¹ : E)) ^ 2 = a).card ≤ degree i) :
    ((points.filter fun x ↦ ∃ i,
      orderOf (eigenvalue i x ^ 2) ≤ (Fintype.card E).sqrt + 1).card : ℝ) ≤
      (∑ i, (degree i : ℝ)) * (2 * 4 ^ 16) * Real.sqrt (Real.sqrt (Fintype.card E)) ^ 3 := by
  classical
  let trace (i : Fin 4) (x : P) := ((eigenvalue i x : E) + (↑(eigenvalue i x)⁻¹ : E)) ^ 2
  let bad := shortSplitTraceSquares E
  let badAt (i : Fin 4) := points.filter fun x ↦ trace i x ∈ bad
  have hbadAt (i : Fin 4) : (badAt i).card ≤ degree i * bad.card := by
    apply card_le_mul_card_image_of_maps_to (f := trace i) (fun x hx ↦ (mem_filter.mp hx).2)
    intro a _
    refine (card_le_card (t := points.filter fun x ↦ trace i x = a) ?_).trans (hfiber i a)
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩
  have hsub : (points.filter fun x ↦ ∃ i,
      orderOf (eigenvalue i x ^ 2) ≤ (Fintype.card E).sqrt + 1) ⊆ univ.biUnion badAt := by
    intro x hx
    obtain ⟨hxp, i, hi⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr
      ⟨hxp, mem_shortSplitTraceSquares_of_order_sq_le (eigenvalue i x) hi⟩⟩
  have hcount := (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun i _ ↦ hbadAt i))
  rw [← sum_mul] at hcount
  have hcountReal :
      ((points.filter fun x ↦ ∃ i,
        orderOf (eigenvalue i x ^ 2) ≤ (Fintype.card E).sqrt + 1).card : ℝ)
        ≤ (∑ i, (degree i : ℝ)) * bad.card := by exact_mod_cast hcount
  refine hcountReal.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left card_shortSplitTraceSquares_le (by positivity)

end ExoticS4.Characters.Marking
