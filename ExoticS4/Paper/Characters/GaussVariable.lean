module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import TauCeti.RingTheory.Polynomial.Gauss.Valuation.ResidueField
public import TauCeti.RingTheory.Valuation.Discrete.HasExtension
import TauCeti.RingTheory.Valuation.Discrete.Basic

/-!
# A free parameter over a valued field

In Proposition 3.3, the characteristic-zero construction adjoins independent
parameters with independent residues. Extending the unit-radius Gauss valuation
to the rational function field makes the residue of its variable transcendental.
-/

@[expose] public section

namespace ExoticS4.Characters

open Polynomial IsLocalRing
open scoped nonZeroDivisors

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

/-- The unit-radius Gauss valuation is nonzero on every denominator. -/
theorem gauss_supp_compl : K[X]⁰ ≤ (v.gauss 1).supp.primeCompl := by
  intro p hp hzero
  have hval := ((v.gauss 1).mem_supp_iff p).mp hzero
  rw [Valuation.gauss_apply] at hval
  have h := (gaussValuation_eq_zero_iff v (one_ne_zero : (1 : Γ₀) ≠ 0)).mp hval
  apply nonZeroDivisors.ne_zero hp
  ext i
  simpa using h i

/-- The unit-radius Gauss valuation on the fraction field of the polynomial ring. -/
noncomputable def gaussRatFunc : Valuation (RatFunc K) Γ₀ :=
  (v.gauss 1).extendToLocalization (gauss_supp_compl v) (RatFunc K)

/-- On a polynomial the extended valuation is the maximum of the coefficient values. -/
theorem gaussRatFunc_polynomial (p : K[X]) :
    gaussRatFunc v (algebraMap K[X] (RatFunc K) p) = p.gaussValuation v 1 := by
  rw [gaussRatFunc, Valuation.extendToLocalization_apply_map_apply, Valuation.gauss_apply]

/-- The extension preserves the valuation on the coefficient field. -/
theorem gaussRatFunc_C (a : K) : gaussRatFunc v (RatFunc.C a) = v a := by
  rw [← RatFunc.algebraMap_C, gaussRatFunc_polynomial, gaussValuation_C]

/-- The rational-function variable is a unit of the extended valuation ring. -/
theorem gaussRatFunc_X : gaussRatFunc v RatFunc.X = 1 := by
  rw [← RatFunc.algebraMap_X, gaussRatFunc_polynomial, gaussValuation_X]

/-- Adjoining the independent parameter leaves the value group unchanged.
In particular a surjective discrete valuation stays surjective with the same
normalization. -/
theorem range_gaussRatFunc : Set.range (gaussRatFunc v) = Set.range v := by
  ext γ
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨i, hi, -⟩ := exists_min_eq_gaussValuation v 1 x.num
    obtain ⟨j, hj, -⟩ := exists_min_eq_gaussValuation v 1 x.denom
    refine ⟨x.num.coeff i / x.denom.coeff j, ?_⟩
    conv_rhs => rw [← x.num_div_denom]
    simp only [map_div₀, gaussRatFunc_polynomial]
    simpa only [one_pow, mul_one] using congrArg₂ (· / ·) hi hj
  · rintro ⟨a, rfl⟩
    exact ⟨RatFunc.C a, gaussRatFunc_C v a⟩

/-- Evaluate an integral-coefficient polynomial in the Gauss valuation ring. -/
noncomputable def gaussIntegralEval :
    v.valuationSubring[X] →+* (gaussRatFunc v).valuationSubring :=
  ((algebraMap K[X] (RatFunc K)).comp (mapRingHom (algebraMap v.valuationSubring K))).codRestrict
    (gaussRatFunc v).valuationSubring fun q ↦ by
      change gaussRatFunc v (algebraMap K[X] (RatFunc K) (q.map _)) ≤ 1
      rw [gaussRatFunc_polynomial, gaussValuation_le_iff]
      intro i
      rw [coeff_map, one_pow, mul_one]
      exact (q.coeff i).property

/-- A polynomial evaluated at the Gauss variable has nonzero residue exactly when
its coefficientwise reduction is nonzero. -/
theorem gauss_residue_ne_zero_iff (q : v.valuationSubring[X]) :
    residue _ (gaussIntegralEval v q) ≠ 0 ↔ q.map (residue v.valuationSubring) ≠ 0 := by
  rw [← gaussValuation_map_valuationSubring_eq_one_iff v, ← gaussRatFunc_polynomial]
  rw [residue_ne_zero_iff_isUnit]
  exact (Valuation.integer.integers (gaussRatFunc v)).isUnit_iff_valuation_eq_one

/-- The residue field contains a copy of the polynomial ring in the residue
of the free parameter. In particular every nonzero open condition over the
old residue field stays nonzero at this parameter. The last equality identifies
the embedding on both constants and the variable. -/
theorem exists_injective_gauss_residue_polynomial :
    ∃ i : (ResidueField v.valuationSubring)[X] →+* ResidueField (gaussRatFunc v).valuationSubring,
      Function.Injective i ∧ ∀ q : v.valuationSubring[X],
        i (q.map (residue v.valuationSubring)) = residue _ (gaussIntegralEval v q) := by
  let f := mapRingHom (residue v.valuationSubring)
  let g := (residue (gaussRatFunc v).valuationSubring).comp (gaussIntegralEval v)
  have hf : Function.Surjective f :=
    Polynomial.map_surjective _ (Ideal.Quotient.mk_surjective)
  have hker : RingHom.ker f ≤ RingHom.ker g := by
    intro q hq
    exact not_ne_iff.mp fun h ↦ (gauss_residue_ne_zero_iff v q).mp h hq
  let i := f.liftOfSurjective hf ⟨g, hker⟩
  have hi (q : v.valuationSubring[X]) : i (f q) = g q :=
    f.liftOfSurjective_comp_apply hf ⟨g, hker⟩ q
  refine ⟨i, (RingHom.injective_iff_ker_eq_bot _).mpr ?_, hi⟩
  apply le_antisymm _ bot_le
  intro p hp
  obtain ⟨q, rfl⟩ := hf p
  change i (f q) = 0 at hp
  rw [hi] at hp
  exact not_ne_iff.mp fun h ↦ (gauss_residue_ne_zero_iff v q).mpr h hp

/-- The two independent parameters used for the two knot bars retain every
nonzero bivariate residue-polynomial condition after the two Gauss extensions. -/
theorem exists_injective_two_gauss_residue_polynomial :
    ∃ i : (ResidueField v.valuationSubring)[X][X] →+*
        ResidueField (gaussRatFunc (gaussRatFunc v)).valuationSubring,
      Function.Injective i ∧ ∀ q : v.valuationSubring[X][X],
        i (q.map (mapRingHom (residue v.valuationSubring))) =
          residue _ (gaussIntegralEval (gaussRatFunc v) (q.map (gaussIntegralEval v))) := by
  obtain ⟨i, hi, hcomp⟩ := exists_injective_gauss_residue_polynomial v
  obtain ⟨j, hj, hjcomp⟩ := exists_injective_gauss_residue_polynomial (gaussRatFunc v)
  refine ⟨j.comp (mapRingHom i), hj.comp (map_injective i hi), fun q ↦ ?_⟩
  rw [← hjcomp]
  apply congrArg j
  change (q.map (mapRingHom (residue v.valuationSubring))).map i = _
  rw [map_map, map_map]
  congr 1
  exact RingHom.ext hcomp

/-- Every finite extension of the two-parameter Gauss field carries a
rank-one discrete valuation at each place above the base valuation, provided
the initial valuation is normalized onto a nontrivial cyclic value group. -/
theorem isRankOneDiscrete_of_finite_two_gauss [IsCyclic Γ₀ˣ] [Nontrivial Γ₀ˣ]
    (hv : Function.Surjective v) {E Δ : Type*} [Field E] [LinearOrderedCommGroupWithZero Δ]
    [Algebra (RatFunc (RatFunc K)) E] [FiniteDimensional (RatFunc (RatFunc K)) E]
    (w : Valuation E Δ) [(gaussRatFunc (gaussRatFunc v)).HasExtension w] :
    w.IsRankOneDiscrete := by
  have hsurj : Function.Surjective (gaussRatFunc (gaussRatFunc v)) := by
    rw [← Set.range_eq_univ, range_gaussRatFunc, range_gaussRatFunc, Set.range_eq_univ]
    exact hv
  have := Valuation.IsRankOneDiscrete.of_surjective hsurj
  exact Valuation.IsRankOneDiscrete.of_finite (gaussRatFunc (gaussRatFunc v)) w

end ExoticS4.Characters
