module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.FunProp

/-!
# Change of coordinates on a retained shell

The rescaled displacement of a smooth change of coordinates has a smooth
value at scale zero, its derivative. The chain rule there and ordinary
substitution at positive scale give a single transition law. This is a
local chart calculation for F l.319–324, 386–398, 427–430.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.FramedShellScreens

open scoped ContDiff

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Rescaled displacement in the target coordinates, in its integral form.
The parameter, center and marked vector may all vary (F l.388–390). -/
def zoom (f : E → F) (x : E) (s : ℝ) (v : E) : F :=
  ∫ u in (0 : ℝ)..1, fderiv ℝ f (x + (u * s) • v) v

/-- All spatial derivatives extend jointly in center, relative scale and
screen site (F l.319–324, 388–393). -/
theorem contDiff_zoom {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : E × ℝ × E ↦ zoom f p.1 p.2.1 p.2.2) := by
  exact ContDiff.parametric_intervalIntegral (f := fun p : (E × ℝ × E) × ℝ ↦
    fderiv ℝ f (p.1.1 + (p.2 * p.1.2.1) • p.1.2.2) p.1.2.2)
    (((hf.fderiv_right (m := ∞) (by simp)).comp (by fun_prop)).clm_apply (by fun_prop))

/-- The transition on the direction screen before normalizing the direction
(F l.388–390). -/
@[simp] theorem zoom_zero [CompleteSpace F] (f : E → F) (x v : E) :
    zoom f x 0 v = fderiv ℝ f x v := by simp [zoom]

/-- Blowing down the screen displacement gives exactly the physical change
of coordinates (F l.388–393). -/
theorem smul_zoom [CompleteSpace F] {f : E → F} (hf : ContDiff ℝ ∞ f) (x : E) (s : ℝ) (v : E) :
    s • zoom f x s v = f (x + s • v) - f x := by
  let g := fun u : ℝ ↦ x + (u * s) • v
  have hd (u : ℝ) : HasDerivAt g (s • v) u := by
    simpa [g] using ((((hasDerivAt_id' u).mul_const s).smul_const v).const_add x)
  have h (u : ℝ) : HasDerivAt (f ∘ g) (s • fderiv ℝ f (g u) v) u := by
    simpa using (hf.differentiable (by simp) (g u)).hasFDerivAt.comp_hasDerivAt u (hd u)
  have hc : Continuous (fun u : ℝ ↦ s • fderiv ℝ f (g u) v) :=
    continuous_const.smul (((hf.fderiv_right (m := ∞) (by simp)).continuous.comp
      (by dsimp [g]; fun_prop)).clm_apply continuous_const)
  simpa [zoom, intervalIntegral.integral_smul, Function.comp_def, g] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ h u) (hc.intervalIntegrable 0 1)

/-- In every retained coordinate the derivative acting on tangents and
normal classes is the original derivative at the physical point, even when
the parent scale is zero (F l.382–390). -/
theorem fderiv_zoom [CompleteSpace F] {f : E → F} (hf : ContDiff ℝ ∞ f) (x : E) (s : ℝ) (v : E) :
    fderiv ℝ (zoom f x s) v = fderiv ℝ f (x + s • v) := by
  by_cases hs : s = 0
  · have he : zoom f x 0 = fderiv ℝ f x := funext (zoom_zero f x)
    simp [hs, he, ContinuousLinearMap.fderiv]
  · have he : zoom f x s = fun w ↦ s⁻¹ • (f (x + s • w) - f x) := funext fun w ↦ by
      rw [← smul_zoom hf, inv_smul_smul₀ hs]
    have hi : HasFDerivAt (fun w : E ↦ x + s • w) (s • ContinuousLinearMap.id ℝ E) v :=
      ((hasFDerivAt_id v).const_smul s).const_add x
    have ho := (((hf.differentiable (by simp) _).hasFDerivAt.comp v hi).sub_const (f x)).const_smul s⁻¹
    rw [he, show fderiv ℝ (fun w ↦ s⁻¹ • (f (x + s • w) - f x)) v = _ from ho.fderiv]
    ext w
    simp [hs]

/-- Changing the basepoint in a child screen and zooming again gives exactly
the one-step chart at product scale. This also covers simultaneous collapse
of any two consecutive scales (F l.386–398, 427–430). -/
theorem zoom_nested [CompleteSpace F] {f : E → F} (hf : ContDiff ℝ ∞ f)
    (x w v : E) (s t : ℝ) :
    zoom (zoom f x s) w t v = zoom f (x + s • w) (s * t) v := by
  simp [zoom, fderiv_zoom hf, smul_add, smul_smul, add_assoc, mul_left_comm]

/-- The change between three overlapping smooth screen charts satisfies the
cocycle identity at every scale, including the common zero face (F l.319–324,
388–398). -/
theorem zoom_comp [CompleteSpace F] [CompleteSpace G] {f : E → F} {g : F → G}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E) (s : ℝ) (v : E) :
    zoom (g ∘ f) x s v = zoom g (f x) s (zoom f x s v) := by
  by_cases hs : s = 0
  · simp [hs, fderiv_comp x (hg.differentiable (by simp) _) (hf.differentiable (by simp) _)]
  · apply (smul_right_injective _ hs)
    simp [smul_zoom (hg.comp hf), smul_zoom hg, smul_zoom hf]

/-- A nonlinear child chart in a nonlinear parent. The staged and one-step
evaluations agree when the parent collapses, the child collapses, or both do
(F l.321–324, 386–398). -/
theorem zoom_graft [CompleteSpace F] [CompleteSpace G] {f : F → G} {g : E → F}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : F) (y v : E) (s t : ℝ) :
    zoom (zoom f x s ∘ g) y t v = zoom f (x + s • g y) (s * t) (zoom g y t v) := by
  have hi : ContDiff ℝ ∞ (fun w : F ↦ (x, s, w)) := contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  have h : ContDiff ℝ ∞ (zoom f x s) := (contDiff_zoom hf).comp hi
  rw [zoom_comp hg h, zoom_nested hf]

end ExoticS4.Annular.FramedShellScreens
