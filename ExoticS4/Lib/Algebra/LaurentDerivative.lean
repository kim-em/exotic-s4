/-
Characteristic-zero Laurent series with zero derivative (Paper F, Lemma 3.7;
`blueprint/notes-F-companion.md` §F.10).
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.HahnSeries.Basic
public import Mathlib.RingTheory.HahnSeries.Multiplication

/-!
# A Laurent series with zero derivative is constant

In characteristic zero, a formal Laurent series over a field whose derivative vanishes is constant.
The derivative of `LaurentSeries K` is `LaurentSeries.derivative K`, the order-1 Hasse
derivative, an `K`-linear map `K⸨X⸩ → K⸨X⸩`; constant series are `HahnSeries.C K : K →+* K⸨X⸩`.

## Main results

* `LaurentSeries.coeff_derivative`: `(derivative K f).coeff n = (n + 1) • f.coeff (n + 1)`.
* `LaurentSeries.eq_C_of_derivative_eq_zero`: over a field `K` of characteristic zero, if
  `derivative K f = 0` then `f = HahnSeries.C (f.coeff 0)`.

This is the single-variable algebraic core of Paper F, Lemma 3.7. The multi-variable form with
`∇^ν/ν!` additivity of shifts is not claimed here.
-/

@[expose] public section

namespace ExoticS4.LaurentDerivative

open LaurentSeries

variable {K : Type*} [Field K]

/-- Coefficient of the derivative: `(d/dX f).coeff n = (n + 1) • f.coeff (n + 1)`. -/
theorem coeff_derivative (f : LaurentSeries K) (n : ℤ) :
    (derivative K f).coeff n = (n + 1) • f.coeff (n + 1) := by
  rw [derivative_apply, hasseDeriv_coeff, Ring.choose_one_right]
  norm_num

/-- Over a field of characteristic zero, a Laurent series whose derivative vanishes is
constant. Paper F, Lemma 3.7 (algebraic core). -/
theorem eq_C_of_derivative_eq_zero [CharZero K] {f : LaurentSeries K}
    (hf : derivative K f = 0) :
    f = HahnSeries.C (f.coeff 0) := by
  have hcoeff : ∀ m : ℤ, m ≠ 0 → f.coeff m = 0 := by
    intro m hm
    have h := congrArg (fun g : LaurentSeries K => g.coeff (m - 1)) hf
    simp only [HahnSeries.coeff_zero, coeff_derivative, sub_add_cancel] at h
    rw [zsmul_eq_mul] at h
    have hK : (m : K) ≠ 0 := Int.cast_ne_zero.mpr hm
    exact (mul_eq_zero.mp h).resolve_left hK
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [HahnSeries.C, HahnSeries.coeff_single_same]
  · rw [hcoeff n hn]; simp [HahnSeries.C, HahnSeries.coeff_single_of_ne hn]

end ExoticS4.LaurentDerivative
