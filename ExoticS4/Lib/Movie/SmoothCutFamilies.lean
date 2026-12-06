/-
Actual differentials for compact smooth cut families (F l.698-700).
-/
module

public import ExoticS4.Lib.Movie.ParametricCuts
public import ExoticS4.Lib.Lasagna.Surface
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Cut stability with the actual smooth joint differential

In a fixed four-dimensional chart, restrict the total derivative to the spatial
factor. Its continuity follows from smoothness, rather than being supplied as an
independent analytic certificate. The compact reference carrier can be the pullback
of a moving sheet under a smooth ambient motion. Existence and global compatibility
of relative cuts remain separate from this local stability result.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set
open scoped ContDiff Topology

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The *spatial* joint framing/height derivative of a smooth parameter family.
Differentiating with respect to the parameter would test the wrong transversality. -/
def spatialJointDifferential (framing : P × E4 → E2) (height : P × E4 → ℝ)
    (z : P × E4) : E4 →L[ℝ] E2 × ℝ :=
  fderiv ℝ (fun y => (framing y, height y)) z ∘L ContinuousLinearMap.inr ℝ P E4

/-- Smoothness supplies continuity of the actual spatial joint differential. -/
theorem continuous_spatialJointDifferential
    (framing : P × E4 → E2) (height : P × E4 → ℝ)
    (hf : ContDiff ℝ ∞ framing) (hh : ContDiff ℝ ∞ height) :
    Continuous (spatialJointDifferential framing height) := by
  exact ((hf.prodMk hh).continuous_fderiv (by simp)).clm_comp continuous_const

/-- The restricted total derivative is exactly the derivative of the spatial
slice; no parameter tangent direction is counted as a surface tangent direction. -/
theorem spatialJointDifferential_eq_fderiv
    (framing : P × E4 → E2) (height : P × E4 → ℝ)
    (hf : ContDiff ℝ ∞ framing) (hh : ContDiff ℝ ∞ height) (p : P) (x : E4) :
    spatialJointDifferential framing height (p, x) =
      fderiv ℝ (fun y => (framing (p, y), height (p, y))) x := by
  have hinr : (0 : E4 →L[ℝ] P).prod (ContinuousLinearMap.id ℝ E4) =
      ContinuousLinearMap.inr ℝ P E4 := ContinuousLinearMap.ext fun _ => rfl
  simpa only [spatialJointDifferential, hinr, Function.comp_def] using
    (((hf.prodMk hh).differentiable (by simp) (p, x)).hasFDerivAt.comp x
      ((hasFDerivAt_const p x).prodMk (hasFDerivAt_id x))).fderiv.symm

/-- F l.698-700: compact cut stability stated directly using the actual spatial
Fréchet derivative, rather than an independently supplied differential family. -/
theorem isOpen_smoothRegularCuts
    (framing : P × E4 → E2) (height : P × E4 → ℝ)
    (hf : ContDiff ℝ ∞ framing) (hh : ContDiff ℝ ∞ height)
    {K : Set E4} (hK : IsCompact K) :
    IsOpen {z : P × ℝ | ∀ x ∈ K, height (z.1, x) = z.2 →
      Function.Surjective
        (fderiv ℝ (fun y => (framing (z.1, y), height (z.1, y))) x)} := by
  simpa only [RegularCutOn, spatialJointDifferential_eq_fderiv framing height hf hh] using
    isOpen_regularCutOn height (spatialJointDifferential framing height) hh.continuous
      (continuous_spatialJointDifferential framing height hf hh) hK

/-- A concrete family of cut functions whose deformation is confined to the
support of `bump`. The level zero is retained on the protected exterior. -/
def relativeGraphHeight (base bump : E4 → ℝ) (z : ℝ × E4) : ℝ :=
  base z.2 - z.1 * bump z.2

/-- The entire cut family is smooth jointly in its deformation parameter. -/
theorem contDiff_relativeGraphHeight (base bump : E4 → ℝ)
    (hf : ContDiff ℝ ∞ base) (hb : ContDiff ℝ ∞ bump) :
    ContDiff ℝ ∞ (relativeGraphHeight base bump) := by
  exact (hf.comp contDiff_snd).sub (contDiff_fst.mul (hb.comp contDiff_snd))

/-- F l.700: these cut graphs retain a protected boundary exactly at every
parameter, without moving that boundary by a parallel constant level. -/
theorem relativeGraphHeight_eq_on (base bump : E4 → ℝ) {collar : Set E4}
    (hb : EqOn bump 0 collar) (s : ℝ) :
    EqOn (fun x => relativeGraphHeight base bump (s, x)) base collar := by
  exact fun x hx => by simp only [relativeGraphHeight, hb hx, Pi.zero_apply, mul_zero, sub_zero]

end ExoticS4.Movie
