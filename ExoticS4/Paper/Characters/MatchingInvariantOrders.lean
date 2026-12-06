import ExoticS4.Paper.Characters.MatchingLaurent
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Orders of the normalized matching Weierstrass coefficients

The degree-36 hypothesis supplies the local coefficient orders in both base
charts. The finite chart uses coprimality. On the chart at infinity, the
constant term of a reflected invariant is its top coefficient.
-/

open Polynomial
open ExoticS4.Certificate

namespace ExoticS4.Characters

variable {k F : Type*} [Field k] [Field F]

private theorem eval₂_nonneg (v : AddValuation F (WithTop ℤ)) (φ : k →+* F)
    (hφ : ∀ a ≠ 0, v (φ a) = 0) {t : F} (ht : 0 ≤ v t) (P : k[X]) :
    0 ≤ v (P.eval₂ φ t) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add]; exact v.map_le_add hp hq
  | monomial n a =>
    by_cases ha : a = 0
    · simp [ha]
    rw [eval₂_monomial, v.map_mul, hφ a ha, zero_add, v.map_pow]
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul]; exact add_nonneg ih ht

private theorem eval₂_unit_of_coprime (v : AddValuation F (WithTop ℤ)) (φ : k →+* F)
    (hφ : ∀ a ≠ 0, v (φ a) = 0) {t : F} (ht : 0 ≤ v t)
    {I J : k[X]} (hIJ : IsCoprime I J) :
    v (I.eval₂ φ t) = 0 ∨ v (J.eval₂ φ t) = 0 := by
  by_contra! h
  have hI := lt_of_le_of_ne (eval₂_nonneg v φ hφ ht I) h.1.symm
  have hJ := lt_of_le_of_ne (eval₂_nonneg v φ hφ ht J) h.2.symm
  obtain ⟨P, Q, hPQ⟩ := hIJ
  have hmap := congrArg (eval₂RingHom φ t) hPQ
  simp only [map_add, map_mul, map_one, coe_eval₂RingHom] at hmap
  have hpos : 0 < v (P.eval₂ φ t * I.eval₂ φ t + Q.eval₂ φ t * J.eval₂ φ t) := by
    apply v.map_lt_add
    · rw [v.map_mul, add_comm]
      exact hI.trans_le (le_add_of_nonneg_right (eval₂_nonneg v φ hφ ht P))
    · rw [v.map_mul, add_comm]
      exact hJ.trans_le (le_add_of_nonneg_right (eval₂_nonneg v φ hφ ht Q))
  rw [hmap, v.map_one] at hpos
  exact (lt_irrefl _ hpos).elim

private theorem eval₂_unit_of_nonzero_constant (v : AddValuation F (WithTop ℤ))
    (φ : k →+* F) (hφ : ∀ a ≠ 0, v (φ a) = 0) {t : F} (ht : 0 < v t)
    {P : k[X]} (hP : P.coeff 0 ≠ 0) : v (P.eval₂ φ t) = 0 := by
  have he : P.eval₂ φ t = t * P.divX.eval₂ φ t + φ (P.coeff 0) := by
    calc
      _ = (Polynomial.X * P.divX + C (P.coeff 0)).eval₂ φ t := by rw [X_mul_divX_add]
      _ = _ := by simp only [eval₂_add, eval₂_mul, eval₂_X, eval₂_C]
  rw [he, v.map_add_eq_of_lt_right, hφ _ hP]
  rw [hφ _ hP, v.map_mul]
  exact ht.trans_le (le_add_of_nonneg_right (eval₂_nonneg v φ hφ ht.le P.divX))

variable [CharZero k]

private theorem scaled_coefficient_orders (v : AddValuation F (WithTop ℤ)) (φ : k →+* F)
    (hφ : ∀ a ≠ 0, v (φ a) = 0) {t : F} {e : ℤ} (he : v t = e) (ht : 0 ≤ v t)
    (I J : k[X]) (hunit : v (I.eval₂ φ t) = 0 ∨ v (J.eval₂ φ t) = 0) :
    let A := φ (-27) * t ^ 2 * I.eval₂ φ t
    let B := φ (-27) * t ^ 3 * J.eval₂ φ t
    (↑(2 * e) : WithTop ℤ) ≤ v A ∧ (↑(3 * e) : WithTop ℤ) ≤ v B ∧
      (v A = ↑(2 * e) ∨ v B = ↑(3 * e)) := by
  have h27 := hφ (-27) (by norm_num)
  have hA : v (φ (-27) * t ^ 2 * I.eval₂ φ t) =
      (↑(2 * e) : WithTop ℤ) + v (I.eval₂ φ t) := by
    simp only [v.map_mul, v.map_pow, h27, zero_add, he, ← WithTop.coe_nsmul, nsmul_eq_mul]
    norm_num
  have hB : v (φ (-27) * t ^ 3 * J.eval₂ φ t) =
      (↑(3 * e) : WithTop ℤ) + v (J.eval₂ φ t) := by
    simp only [v.map_mul, v.map_pow, h27, zero_add, he, ← WithTop.coe_nsmul, nsmul_eq_mul]
    norm_num
  dsimp only
  rw [hA, hB]
  exact ⟨le_add_of_nonneg_right (eval₂_nonneg v φ hφ ht I),
    le_add_of_nonneg_right (eval₂_nonneg v φ hφ ht J),
    hunit.imp (fun h => by rw [h, add_zero]) (fun h => by rw [h, add_zero])⟩

/-- On the finite base chart, the two normalized coefficients have orders at
least `2e` and `3e`, and one bound is attained. If `e=0`, one is a unit.
The hypotheses are those obtained from the degree-36 matching invariants. -/
theorem matching_finite_chart_orders (v : AddValuation F (WithTop ℤ)) (φ : k →+* F)
    (hφ : ∀ a ≠ 0, v (φ a) = 0) {t : F} {e : ℤ} (he : v t = e) (ht : 0 ≤ v t)
    {I J : k[X]} (hIJ : IsCoprime I J) :
    let A := φ (-27) * t ^ 2 * I.eval₂ φ t
    let B := φ (-27) * t ^ 3 * J.eval₂ φ t
    (↑(2 * e) : WithTop ℤ) ≤ v A ∧ (↑(3 * e) : WithTop ℤ) ≤ v B ∧
      (v A = ↑(2 * e) ∨ v B = ↑(3 * e)) :=
  scaled_coefficient_orders v φ hφ he ht I J (eval₂_unit_of_coprime v φ hφ ht hIJ)

omit [CharZero k] in
private theorem reflect_constant_ne_zero {P : k[X]} {n : ℕ} (hn : 0 < n)
    (hP : P.natDegree = n) : (P.reflect n).coeff 0 ≠ 0 := by
  rw [Polynomial.coeff_reflect, Polynomial.revAt_zero, ← hP, ← Polynomial.leadingCoeff]
  apply Polynomial.leadingCoeff_ne_zero.mpr
  intro hz
  simp [hz] at hP
  omega

/-- On the inverse base chart, attaining one invariant degree bound gives the
same orders for the reflected normalized coefficients at an inverse parameter
of positive order. -/
theorem matching_inverse_chart_orders (v : AddValuation F (WithTop ℤ)) (φ : k →+* F)
    (hφ : ∀ a ≠ 0, v (φ a) = 0) {s : F} {e : ℤ} (he : v s = e) (hs : 0 < v s)
    {I J : k[X]} (hdeg : I.natDegree = 12 ∨ J.natDegree = 18) :
    let A := φ (-27) * s ^ 2 * (I.reflect 12).eval₂ φ s
    let B := φ (-27) * s ^ 3 * (J.reflect 18).eval₂ φ s
    (↑(2 * e) : WithTop ℤ) ≤ v A ∧ (↑(3 * e) : WithTop ℤ) ≤ v B ∧
      (v A = ↑(2 * e) ∨ v B = ↑(3 * e)) := by
  apply scaled_coefficient_orders v φ hφ he hs.le
  exact hdeg.imp
    (fun h => eval₂_unit_of_nonzero_constant v φ hφ hs (reflect_constant_ne_zero (by decide) h))
    (fun h => eval₂_unit_of_nonzero_constant v φ hφ hs (reflect_constant_ne_zero (by decide) h))

omit [CharZero k] in
private theorem eval₂_reflect_at_inv (φ : k →+* F) {t : F} (ht : t ≠ 0)
    (I : k[X]) (d : ℕ) (hI : I.natDegree ≤ d) :
    (I.reflect d).eval₂ φ t⁻¹ = I.eval₂ φ t / t ^ d := by
  letI := invertibleOfNonzero ht
  apply (eq_div_iff (pow_ne_zero d ht)).mpr
  simpa only [invOf_eq_inv] using eval₂_reflect_mul_pow φ t d I hI

variable (q Q h H' : k)

open External

/-- The actual normalized finite-chart coefficients of a degree-36 matching
quartic have the coefficient orders required by the local pole test. -/
theorem matching_normalized_finite_orders (v : AddValuation F (WithTop ℤ))
    (φ : k →+* F) (hφ : ∀ a ≠ 0, v (φ a) = 0)
    {t : F} {e : ℤ} (he : v t = e) (ht : 0 ≤ v t)
    (hdeg : max (jInvariant q Q h H').num.natDegree (jInvariant q Q h H').denom.natDegree = 36) :
    let A := -27 * t ^ 8 * invI (φ q) (φ Q) (φ h) (φ H') t
    let B := -27 * t ^ 12 * invJ (φ q) (φ Q) (φ h) (φ H') t
    (↑(2 * e) : WithTop ℤ) ≤ v A ∧ (↑(3 * e) : WithTop ℤ) ≤ v B ∧
      (v A = ↑(2 * e) ∨ v B = ↑(3 * e)) := by
  have ht0 : t ≠ 0 := by
    intro hz
    simp [hz] at he
  have hh := matching_finite_chart_orders v φ hφ he ht (matchingI_J_of_degree hdeg).1
  dsimp only at hh ⊢
  simp only [eval_matchingI φ q Q h H' ht0, eval_matchingJ φ q Q h H' ht0, map_neg, map_ofNat] at hh
  have ha (a : F) : -27 * t ^ 2 * (t ^ 6 * a) = -27 * t ^ 8 * a := by ring
  have hb (b : F) : -27 * t ^ 3 * (t ^ 9 * b) = -27 * t ^ 12 * b := by ring
  rwa [ha, hb] at hh

/-- The inverse chart of the degree-36 matching quartic has the required
coefficient orders at every positive-order inverse base coordinate. -/
theorem matching_normalized_inverse_orders (v : AddValuation F (WithTop ℤ))
    (φ : k →+* F) (hφ : ∀ a ≠ 0, v (φ a) = 0)
    {t : F} {e : ℤ} (he : v t⁻¹ = e) (ht : 0 < v t⁻¹)
    (hdeg : max (jInvariant q Q h H').num.natDegree (jInvariant q Q h H').denom.natDegree = 36) :
    let A := -27 * t⁻¹ ^ 8 * invI (φ q) (φ Q) (φ h) (φ H') t
    let B := -27 * t⁻¹ ^ 12 * invJ (φ q) (φ Q) (φ h) (φ H') t
    (↑(2 * e) : WithTop ℤ) ≤ v A ∧ (↑(3 * e) : WithTop ℤ) ≤ v B ∧
      (v A = ↑(2 * e) ∨ v B = ↑(3 * e)) := by
  have ht0 : t ≠ 0 := by
    intro hz
    simp [hz] at he
  have hh := matching_inverse_chart_orders v φ hφ he ht (matchingI_J_of_degree hdeg).2
  dsimp only at hh ⊢
  rw [eval₂_reflect_at_inv φ ht0 _ 12 (matchingI_natDegree_le q Q h H'),
    eval₂_reflect_at_inv φ ht0 _ 18 (matchingJ_natDegree_le q Q h H')] at hh
  simp only [eval_matchingI φ q Q h H' ht0, eval_matchingJ φ q Q h H' ht0, map_neg, map_ofNat] at hh
  have ha (a : F) : -27 * t⁻¹ ^ 2 * (t ^ 6 * a / t ^ 12) = -27 * t⁻¹ ^ 8 * a := by
    field_simp <;> ring
  have hb (b : F) : -27 * t⁻¹ ^ 3 * (t ^ 9 * b / t ^ 18) = -27 * t⁻¹ ^ 12 * b := by
    field_simp <;> ring
  rwa [ha, hb] at hh

end ExoticS4.Characters
