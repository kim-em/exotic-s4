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
* `innerDeriv`, `eq_C_of_iterate_derivative_eq_zero`: the same for a nested Laurent series
  `f : K⸨s⸩⸨t⸩` whose partial derivative in either variable vanishes — the two-variable
  algebraic core of Paper F, Lemma 3.7. The general multi-variable form with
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
constant. Paper F, Lemma 3.7 (algebraic core), F l.2183–2203. -/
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

/-- Laurent series over a field of characteristic zero are again of characteristic zero. -/
instance [CharZero K] : CharZero (LaurentSeries K) where
  cast_injective := by
    intro m n h
    have h1 : (HahnSeries.C (m : K) : LaurentSeries K) = HahnSeries.C (n : K) := by
      simpa using h
    have h2 : (m : K) = (n : K) := HahnSeries.C_injective h1
    exact_mod_cast h2

/-- The derivative taken in the inner coefficients of a nested Laurent series,
as a Hahn-series map. -/
noncomputable def innerDeriv (f : LaurentSeries (LaurentSeries K)) :
    LaurentSeries (LaurentSeries K) :=
  f.map (derivative K).toAddMonoidHom

/-- Coefficients of `innerDeriv` are the derivatives of the coefficients. -/
@[simp] theorem innerDeriv_coeff (f : LaurentSeries (LaurentSeries K)) (n : ℤ) :
    (innerDeriv f).coeff n = derivative K (f.coeff n) := by
  simp [innerDeriv, HahnSeries.map]

/-- CharZero passes to a second level of Laurent series over a char-zero field. -/
instance instCharZeroLaurentSeriesLaurentSeries [CharZero K] :
    CharZero (LaurentSeries (LaurentSeries K)) := by
  refine ⟨fun m n h => ?_⟩
  have h1 : (HahnSeries.C (m : LaurentSeries K) : LaurentSeries (LaurentSeries K)) =
      HahnSeries.C (n : LaurentSeries K) := by simpa using h
  have h2 : (m : LaurentSeries K) = (n : LaurentSeries K) := HahnSeries.C_injective h1
  exact (inferInstance : CharZero (LaurentSeries K)).cast_injective h2

/-- Two-variable form: if both partial derivatives vanish, the nested Laurent series is a
constant. This is Paper F, Lemma 3.7 for two Laurent variables, F l.2183–2203. -/
theorem eq_C_of_iterate_derivative_eq_zero [CharZero K] {f : LaurentSeries (LaurentSeries K)}
    (hf : derivative (LaurentSeries K) f = 0)
    (hg : innerDeriv f = 0) :
    f = HahnSeries.C (HahnSeries.C ((f.coeff 0).coeff 0)) := by
  have key : (f : LaurentSeries (LaurentSeries K)) = HahnSeries.C (f.coeff 0) :=
    eq_C_of_derivative_eq_zero hf
  have hcoeff : derivative K (f.coeff 0) = 0 := by
    have h := congrArg (fun g : LaurentSeries (LaurentSeries K) => g.coeff 0) hg
    simpa [innerDeriv_coeff] using h
  have hconst : f.coeff 0 = HahnSeries.C ((f.coeff 0).coeff 0) :=
    eq_C_of_derivative_eq_zero hcoeff
  rw [key, hconst]
  simp [HahnSeries.coeff_single_same]

end ExoticS4.LaurentDerivative
