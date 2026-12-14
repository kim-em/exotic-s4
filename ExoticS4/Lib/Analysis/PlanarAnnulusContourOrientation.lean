module

public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan
public import TauCeti.Analysis.Contour.Winding.Number.Homotopy
public import TauCeti.Topology.Circle.Loop
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.Analysis.Contour.Winding.Number.Reparam

/-!
# Positive orientation of contours in a punctured planar annulus

The standard angular parametrization of the round boundary fixes the
orientation of all simple, piecewise `C¹` slices of the annulus. This is
the orientation of the horizontal latitude in the application to Paper X, §2.2,
lines 652–656, and §2.4, lines 864–883.
-/

public section

open Complex Set TauCeti TauCeti.Contour
open scoped unitInterval

namespace ExoticS4

/-- Given a continuous annular map `F : C(I × I, ℂ)` avoiding `0` whose slice `F (1, ·)`
parametrizes the circle of radius `R > 0` once counterclockwise, every simple piecewise `C¹` slice
`γ` of `F` satisfies `jordanSign γ 0 1 = 1`. -/
theorem jordanSign_eq_one_of_roundAnnulusBoundary
    (F : C(I × I, ℂ)) (hclosed : ∀ s, F (s, 0) = F (s, 1))
    (havoid : ∀ p, F p ≠ 0) {R : ℝ} (hR : 0 < R)
    (hround : ∀ t : I, F (1, t) = (R : ℂ) * (unitToCircle t : ℂ))
    {s : I} {γ : ℝ → ℂ} (hγ : ∀ t : I, γ t = F (s, t))
    (hpw : IsPiecewiseC1On γ 0 1) (hinj : InjOn γ (Ico 0 1)) :
    jordanSign γ 0 1 = 1 := by
  let c (t : ℝ) := circleMap 0 R (2 * Real.pi * t)
  have hc (t : I) : c t = F (1, t) := by
    change circleMap 0 R (2 * Real.pi * t) = F (1, t)
    rw [hround, unitToCircle_apply, Circle.coe_exp, circleMap, zero_add]
  let path (a : I) : Path (F (a, 0)) (F (a, 0)) :=
    { toFun := fun t ↦ F (a, t)
      continuous_toFun := F.continuous.comp (continuous_const.prodMk continuous_id)
      source' := rfl
      target' := (hclosed a).symm }
  let H : C(I × I, ℂ) :=
    ⟨fun p ↦ F (Icc.convexComb s 1 p.1, p.2), by fun_prop⟩
  have hext (a : I) (η : ℝ → ℂ) (hη : ∀ t : I, η t = F (a, t)) :
      EqOn (path a).extend η (uIcc 0 1) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    change (path a).extend (⟨t, ht⟩ : I) = η (⟨t, ht⟩ : I)
    rw [Path.extend_extends', hη]
    rfl
  have hcDiff : ContDiff ℝ 1 c :=
    (contDiff_circleMap 0 R).comp (contDiff_const.mul contDiff_id)
  have hcpw : IsPiecewiseC1On c 0 1 := IsPiecewiseC1On.of_contDiffOn hcDiff.contDiffOn
  have hwind := windingNumber_eq_of_homotopy (p := path s) (q := path 1) (w := 0)
    H (fun t ↦ by simp [H, path]) (fun t ↦ by simp [H, path])
    (fun a ↦ hclosed _) (fun p ↦ havoid _)
    (hpw.congr (hext s γ hγ)) (hcpw.congr (hext 1 c hc))
  rw [windingNumber_congr_curve ((hext s γ hγ).mono uIoo_subset_uIcc_self),
    windingNumber_congr_curve ((hext 1 c hc).mono uIoo_subset_uIcc_self)] at hwind
  have hcwind : windingNumber c 0 1 0 = 1 := by
    have hdiff : Differentiable ℝ (circleMap 0 R) :=
      (contDiff_circleMap (n := 1) 0 R).differentiable one_ne_zero
    have hderiv : Continuous (deriv (circleMap 0 R)) :=
      (contDiff_circleMap (n := 1) 0 R).continuous_deriv_one
    have hscale := windingNumber_comp_mul_add (γ := circleMap 0 R) (z₀ := 0)
      (a := 0) (b := 1) (r := 2 * Real.pi) (s := 0) (fun t _ ↦ hdiff t)
      hderiv.continuousOn (fun t _ ↦ circleMap_ne_center (θ := t) hR.ne')
    simpa only [c, Function.comp_def, mul_zero, mul_one, add_zero,
      windingNumber_circleMap_center_eq_one hR.ne'] using hscale
  have hγwind : windingNumber γ 0 1 0 = 1 := hwind.trans hcwind
  have hγclosed : γ 0 = γ 1 := (hγ 0).trans ((hclosed s).trans (hγ 1).symm)
  have hγac := hpw.absolutelyContinuousOnInterval
  have hz : (0 : ℂ) ∈ filledHull (γ '' uIcc 0 1) \ (γ '' uIcc 0 1) := by
    refine ⟨by_contra fun h ↦ one_ne_zero (hγwind.symm.trans
      (hγac.windingNumber_eq_zero_of_notMem_filledHull hγclosed h)), ?_⟩
    rintro ⟨t, ht, hzero⟩
    rw [uIcc_of_le zero_le_one] at ht
    exact havoid (s, ⟨t, ht⟩) ((hγ ⟨t, ht⟩).symm.trans hzero)
  have heq := hγac.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff
    zero_lt_one hγclosed hinj hz
  rw [hγwind] at heq
  exact_mod_cast heq.symm

end ExoticS4
