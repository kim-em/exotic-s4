/- Winding numbers of the actual projected components (F l.1189–1195). -/
module

public import ExoticS4.Lib.Movie.SmoothLinkRegions
public import TauCeti.Analysis.Contour.Winding.Number.Degree
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
public import TauCeti.Analysis.Contour.Winding.Number.Periodic
public import TauCeti.Analysis.Contour.Winding.Number.Reparam
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.TangentJump
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.LocallyConstant

/-!
# Analytic winding numbers and the integral region index

The angular curves are the same actual projected component circles used by
`regionIndex`. Their winding numbers on any full positive angular period are
the degrees of the already constructed component direction maps. The starting
angle may be chosen opposite any prescribed regular point.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function Filter TauCeti
open scoped ContDiff Manifold Topology

variable (L : FramedLink) (p : LinkPole L)

/-- The actual complex projected component with its positive angular parameter
(F l.1189–1195). -/
def angularComponent (i : Fin (SphericalLinkCircles.count L)) (t : ℝ) : ℂ :=
  complexPoint L p ⟨i, Circle.exp t⟩

/-- The actual angular component is smooth on the entire real line
(F l.1189–1195). -/
theorem contDiff_angularComponent (i : Fin (SphericalLinkCircles.count L)) :
    ContDiff ℝ ∞ (angularComponent L p i) :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    (contMDiff_iff_contDiff.mp ((contMDiff_projectedPoint L p i).comp contMDiff_circleExp))

/-- The original positive circle parameter gives period `2π`
(F l.1189–1195). -/
theorem periodic_angularComponent (i : Fin (SphericalLinkCircles.count L)) :
    Periodic (angularComponent L p i) (2 * Real.pi) :=
  fun t => congrArg (fun z => complexPoint L p ⟨i, z⟩) (Circle.periodic_exp t)

/-- Every closed angular interval of length `2π` covers exactly the entire
original projected component (F l.1189–1195). -/
theorem image_angularComponent_period (i : Fin (SphericalLinkCircles.count L)) (a : ℝ) :
    angularComponent L p i '' Icc a (a + 2 * Real.pi) =
      range (fun z : Circle => complexPoint L p ⟨i, z⟩) := by
  change ((fun z : Circle => complexPoint L p ⟨i, z⟩) ∘ Circle.exp) '' _ = _
  rw [image_comp, Circle.periodic_exp.image_Icc Real.two_pi_pos,
    Circle.exp_surjective.range_eq, image_univ]

/-- Winding along any full positive angular period is the degree of the
actual component direction map. The basepoint may be changed without changing
the index (F l.1189–1195). -/
theorem windingNumber_angularComponent (i : Fin (SphericalLinkCircles.count L))
    (y : ProjectionComplement L p) (a : ℝ) :
    Contour.windingNumber (angularComponent L p i) a (a + 2 * Real.pi) y.val =
      (((componentDirections L p i).curry y).circleDegree : ℂ) := by
  have hf : ContDiff ℝ 1 (angularComponent L p i) :=
    (contDiff_angularComponent L p i).of_le (by simp)
  have hs : Contour.windingNumber (angularComponent L p i) a (a + 2 * Real.pi) y.val =
      Contour.windingNumber (angularComponent L p i) 0 (2 * Real.pi) y.val := by
    simpa using Contour.windingNumber_add_mul_eq_of_periodic hf
      (periodic_angularComponent L p i) (fun t => y.property ⟨i, Circle.exp t⟩) 1 a 0
  have hr : Contour.windingNumber
      ((angularComponent L p i) ∘ fun t : ℝ => 2 * Real.pi * t) 0 1 y.val =
      Contour.windingNumber (angularComponent L p i) 0 (2 * Real.pi) y.val := by
    simpa using Contour.windingNumber_comp_mul_add (r := 2 * Real.pi) (s := 0)
      (a := 0) (b := 1) (z₀ := y.val)
      (fun t _ => hf.differentiable one_ne_zero t)
      hf.continuous_deriv_one.continuousOn (fun t _ => y.property ⟨i, Circle.exp t⟩)
  let Γ := (⟨fun z : Circle => complexPoint L p ⟨i, z⟩,
    continuous_complexPoint L p i⟩ : C(Circle, ℂ)).toBasedLoop
  have hΓ : EqOn Γ.extend ((angularComponent L p i) ∘ fun t : ℝ => 2 * Real.pi * t)
      (uIcc 0 1) := fun t ht =>
    (Path.extend_apply Γ (by simpa using ht)).trans
      ((ContinuousMap.toBasedLoop_apply
        (⟨fun z : Circle => complexPoint L p ⟨i, z⟩, continuous_complexPoint L p i⟩ :
          C(Circle, ℂ)) ⟨t, by simpa using ht⟩).trans
        (congrArg (fun z => complexPoint L p ⟨i, z⟩) (unitToCircle_apply _)))
  refine hs.trans (hr.symm.trans
    ((Contour.windingNumber_congr_curve (hΓ.mono uIoo_subset_uIcc_self)).symm.trans ?_))
  refine (Contour.windingNumber_eq_degree_of_eq_div_norm Γ
    ((componentDirections L p i).curry y).toBasedLoop
    ((IsPiecewiseC1On.of_contDiffOn
      (hf.comp (contDiff_const.mul contDiff_id)).contDiffOn).congr hΓ) ?_ ?_).trans
        (congrArg (fun n : ℤ => (n : ℂ)) (Circle.degree_toBasedLoop _))
  · exact fun t => (ContinuousMap.toBasedLoop_apply
      (⟨fun z : Circle => complexPoint L p ⟨i, z⟩, continuous_complexPoint L p i⟩ :
        C(Circle, ℂ)) t).symm ▸ y.property ⟨i, unitToCircle t⟩
  · intro t
    rw [ContinuousMap.toBasedLoop_apply, ContinuousMap.curry_apply]
    rw [show Γ t = complexPoint L p ⟨i, unitToCircle t⟩ from
      ContinuousMap.toBasedLoop_apply _ t]
    exact ContinuousMap.coe_normalizeToCircle_apply _ _ _

/-- Each actual angular component is absolutely continuous on every compact
interval; this is derived from its smoothness (F l.1189–1195). -/
theorem absolutelyContinuous_angularComponent (i : Fin (SphericalLinkCircles.count L))
    (a b : ℝ) : AbsolutelyContinuousOnInterval (angularComponent L p i) a b :=
  IsPiecewiseC1On.absolutelyContinuousOnInterval (IsPiecewiseC1On.of_contDiffOn
    ((contDiff_angularComponent L p i).of_le
      (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).contDiffOn)

/-- Winding about a point missing one actual component is constant in an
open ball missing that whole component (F l.1189–1195). -/
theorem exists_component_winding_neighborhood (i : Fin (SphericalLinkCircles.count L))
    (z : ℂ) (hz : ∀ w : Circle, complexPoint L p ⟨i, w⟩ ≠ z) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball z r,
      (∀ w : Circle, complexPoint L p ⟨i, w⟩ ≠ y) ∧
      Contour.windingNumber (angularComponent L p i) 0 (2 * Real.pi) y =
        Contour.windingNumber (angularComponent L p i) 0 (2 * Real.pi) z := by
  have ho : IsOpen (range (fun w : Circle => complexPoint L p ⟨i, w⟩))ᶜ :=
    (isCompact_range (continuous_complexPoint L p i)).isClosed.isOpen_compl
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho z (by simpa using hz)
  refine ⟨r, hr, fun y hy => ⟨fun w heq => hball hy ⟨w, heq⟩, ?_⟩⟩
  refine AbsolutelyContinuousOnInterval.windingNumber_eq_of_mem_connectedComponentIn
    (absolutelyContinuous_angularComponent L p i 0 (2 * Real.pi))
    (by simpa using (periodic_angularComponent L p i 0).symm) ?_
  simpa only [uIcc_of_le (le_of_lt Real.two_pi_pos),
    show angularComponent L p i '' Icc 0 (2 * Real.pi) =
      range (fun w : Circle => complexPoint L p ⟨i, w⟩) from
        by simpa using image_angularComponent_period L p i 0] using
    (convex_ball z r).isPreconnected.subset_connectedComponentIn
      (Metric.mem_ball_self hr) hball hy

end ExoticS4.Movie.SmoothSphericalCrossings
