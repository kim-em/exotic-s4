/-
Characteristic-zero Laurent series with zero derivative (Paper F, Lemma 3.7;
`blueprint/notes-F-companion.md` §F.10).
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.HahnSeries.Basic
public import Mathlib.RingTheory.HahnSeries.Multiplication
public import Mathlib.Algebra.Algebra.Rat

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
  algebraic core of Paper F, Lemma 3.7.

## Multi-variable form

For an arbitrary linear order `ι` with finitely many indices, `Exp ι := Lex (ι → ℤ)` is the
exponent group of the `ι`-indexed family of Laurent variables. The order-`k` Hasse derivative
`mvHasseDeriv i k` in the `i`-th variable (`mvDerivative i` is the `k = 1` case) has coefficient
`Ring.choose ((x i) + k) k • f.coeff (x + toLex (Pi.single i k))`.

* `mvHasseDeriv`, `mvHasseDeriv_coeff`, `mvDerivative`, `mvDerivative_coeff`.
* `eq_zero_of_mvDerivative_eq_zero`: over a field of characteristic zero, if every first-order
  Hasse derivative vanishes, every nonzero exponent has vanishing coefficient.
* `eq_C_of_mvDerivative_eq_zero`: hence such a series is constant. This is the
  characteristic-zero algebraic core of Paper F, Lemma 3.7 in several variables. The
  `∇^ν/ν!` additivity-of-shifts formula itself is not claimed here.
-/

@[expose] public section

namespace ExoticS4.LaurentDerivative

open LaurentSeries

variable {K : Type*} [Field K]

/-- Coefficient of the derivative: `(d/dX f).coeff n = (n + 1) • f.coeff (n + 1)`
(F l.2183–2203). -/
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
as a Hahn-series map (F l.2183–2203). -/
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

section MultiVariable

open Pi

/-- Exponent group for an `ι`-indexed family of Laurent variables:
the lexicographic product of `ℤ` over `ι` (F l.2183–2203). -/
abbrev Exp (ι : Type*) := Lex (ι → ℤ)

section HasseDeriv

variable {ι : Type*} [LinearOrder ι] [Finite ι] [CharZero K]

/-- The order-`k` Hasse derivative in the `i`-th variable of a multivariate Laurent series,
shifting the exponent by the unit vector at `i`. Coefficient:
`Ring.choose (x i + k) k • f.coeff (x + toLex (Pi.single i k))`
(F l.2183–2203). -/
noncomputable def mvHasseDeriv (i : ι) (k : ℕ) (f : HahnSeries (Exp ι) K) :
    HahnSeries (Exp ι) K where
  coeff x :=
    Ring.choose ((ofLex x i : K) + (k : K)) k • f.coeff (x + toLex (Pi.single i (k : ℤ)))
  isPWO_support' := by
    have hsub : Function.support (fun x : Exp ι =>
        Ring.choose ((ofLex x i : K) + (k : K)) k •
          f.coeff (x + toLex (Pi.single i (k : ℤ)))) ⊆
        (fun y : Exp ι => y - toLex (Pi.single i (k : ℤ))) '' Function.support f.coeff := by
      intro x hx
      rw [Function.mem_support] at hx
      have hf : f.coeff (x + toLex (Pi.single i (k : ℤ))) ≠ 0 := by
        intro h; simp [h] at hx
      exact ⟨x + toLex (Pi.single i (k : ℤ)), hf, by simp⟩
    refine Set.IsPWO.mono ?_ hsub
    exact Set.IsPWO.image_of_monotone f.isPWO_support fun _ _ hab => add_le_add_left hab _

omit [Finite ι] in
/-- Coefficients of the order-`k` Hasse derivative (F l.2183–2203). -/
theorem mvHasseDeriv_coeff (i : ι) (k : ℕ) (f : HahnSeries (Exp ι) K) (x : Exp ι) :
    (mvHasseDeriv i k f).coeff x =
      Ring.choose ((ofLex x i : K) + (k : K)) k •
        f.coeff (x + toLex (Pi.single i (k : ℤ))) := rfl

/-- The first-order Hasse derivative in the `i`-th variable (F l.2183–2203). -/
noncomputable def mvDerivative (i : ι) (f : HahnSeries (Exp ι) K) : HahnSeries (Exp ι) K :=
  mvHasseDeriv i 1 f

omit [Finite ι] in
/-- Coefficients of the first-order Hasse derivative (F l.2183–2203). -/
theorem mvDerivative_coeff (i : ι) (f : HahnSeries (Exp ι) K) (x : Exp ι) :
    (mvDerivative i f).coeff x =
      ((ofLex x i : K) + 1) • f.coeff (x + toLex (Pi.single i (1 : ℤ))) := by
  rw [mvDerivative, mvHasseDeriv_coeff]
  norm_num [Ring.choose_one_right]

end HasseDeriv

section CharZero

variable {ι : Type*} [LinearOrder ι] [Finite ι] [CharZero K]

omit [Finite ι] in
/-- If all first-order Hasse derivatives vanish, every nonzero exponent has vanishing
coefficient. Paper F, Lemma 3.7, F l.2183–2203. -/
theorem eq_zero_of_mvDerivative_eq_zero {f : HahnSeries (Exp ι) K}
    (hf : ∀ i : ι, mvDerivative i f = 0) {x : Exp ι} (hx : x ≠ 0) :
    f.coeff x = 0 := by
  have hex : ∃ i : ι, ofLex x i ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    apply hx
    have hx0 : ofLex x = (0 : ι → ℤ) := funext hcon
    exact ofLex_inj.mp (by rw [hx0]; rfl)
  obtain ⟨i, hi⟩ := hex
  let y : Exp ι := x - toLex (Pi.single i (1 : ℤ))
  have hxy : y + toLex (Pi.single i (1 : ℤ)) = x := by
    dsimp only [y]; rw [sub_add_cancel]
  have hyi : ofLex y i = ofLex x i - 1 := by
    dsimp only [y]
    rw [ofLex_sub, ofLex_toLex]
    simp [Pi.single_eq_same]
  have hcoeff : (mvDerivative i f).coeff y = 0 := by rw [hf i]; rfl
  rw [mvDerivative_coeff, hxy, hyi] at hcoeff
  have hcast : (↑(ofLex x i - 1) + 1 : K) = (ofLex x i : K) := by
    rw [Int.cast_sub, Int.cast_one]; ring
  rw [hcast] at hcoeff
  have hne : ((ofLex x i : K)) ≠ 0 := Int.cast_ne_zero.mpr hi
  exact (smul_eq_zero.mp hcoeff).resolve_left hne

omit [Finite ι] in
/-- If all first-order Hasse derivatives vanish, the series is a constant.
This is the characteristic-zero algebraic core of Paper F, Lemma 3.7 in several variables
(F l.2183–2203). -/
theorem eq_C_of_mvDerivative_eq_zero {f : HahnSeries (Exp ι) K}
    (hf : ∀ i : ι, mvDerivative i f = 0) :
    f = HahnSeries.C (f.coeff 0) := by
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp [HahnSeries.C, HahnSeries.coeff_single_same]
  · rw [eq_zero_of_mvDerivative_eq_zero hf hx]
    simp [HahnSeries.C, HahnSeries.coeff_single_of_ne hx]

end CharZero

end MultiVariable

end ExoticS4.LaurentDerivative
