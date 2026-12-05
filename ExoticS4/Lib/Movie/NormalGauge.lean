/-
Changes of the actual radial normal germ (F l.582–586, 596–598).
-/
module

public import ExoticS4.Lib.Lasagna.Surface
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Normal-germ changes and integer twist models

A nonzero complex multiplier changes the ordered normal framing, while retaining
its zero set and tangent kernel. Positive-rescaling invariance of the multiplier
retains the actual radial collar required by `FramedLink`. Such a change is not
asserted to be a framed isotopy. See the frozen vocabulary in blueprint-movies §6.1.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Function
open scoped ContDiff Topology

/-- Ordered real normal coordinates, identified with the standard complex plane.
The first normal coordinate is real and the second is imaginary. -/
def normalComplex : E2 ≃L[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

/-- Multiplication in the ordered normal plane. Nonzero multipliers rotate and
positively rescale its frame; they do not move the link. -/
def normalMul (a : ℂ) : E2 →L[ℝ] E2 :=
  normalComplex.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.mul ℝ ℂ a).comp normalComplex.toContinuousLinearMap)

/-- Read multiplication in the original ordered complex normal coordinates. -/
@[simp] theorem normalComplex_normalMul (a : ℂ) (v : E2) :
    normalComplex (normalMul a v) = a * normalComplex v := by
  simp [normalMul]

/-- Every nonzero multiplier preserves the full normal rank. -/
theorem surjective_normalMul {a : ℂ} (ha : a ≠ 0) : Surjective (normalMul a) := by
  exact normalComplex.symm.surjective.comp
    ((mul_left_surjective₀ ha).comp normalComplex.surjective)

/-- A nonzero multiplier preserves every tangent-kernel equation. -/
theorem injective_normalMul {a : ℂ} (ha : a ≠ 0) : Injective (normalMul a) := by
  exact normalComplex.symm.injective.comp
    ((mul_right_injective₀ ha).comp normalComplex.injective)

/-- At a zero of the defining germ, variation of the multiplier contributes no
extra derivative term. This is the exact ordered normal-frame change. -/
theorem hasFDerivAt_normalMul {f : E4 → E2} {g : E4 → ℂ} {y : E4}
    {f' : E4 →L[ℝ] E2} {g' : E4 →L[ℝ] ℂ}
    (hf : HasFDerivAt f f' y) (hg : HasFDerivAt g g' y) (hz : f y = 0) :
    HasFDerivAt (fun x => normalMul (g x) (f x))
      ((normalMul (g y)).comp f') y := by
  convert normalComplex.symm.hasFDerivAt.comp y
    (hg.mul (normalComplex.hasFDerivAt.comp y hf)) using 1 <;>
    (ext v; simp [normalMul, hz, Function.comp_def])

/-- A supplied smooth, nonvanishing, radial change of the actual normal germ.
These are hypotheses on an actual ambient function, not assumed framing
classification or existence of an extension from a link component. -/
structure NormalGauge (L : FramedLink) where
  /-- The actual multiplier of the ordered defining coordinates. -/
  value : E4 → ℂ
  /-- The radial continuation is unchanged. -/
  radial : ∀ (t : ℝ), 0 < t → ∀ y, value (t • y) = value y
  /-- Smoothness on a genuine neighbourhood of the original cone. -/
  smooth : ∀ᶠ y in 𝓝ˢ L.cone, ContDiffAt ℝ ∞ value y
  /-- No new zeros near the cone. -/
  nonzero : ∀ᶠ y in 𝓝ˢ L.cone, value y ≠ 0

namespace NormalGauge

variable {L : FramedLink} (g : NormalGauge L)

/-- The full new defining map, including its values away from the carrier. -/
def equation (y : E4) : E2 := normalMul (g.value y) (L.f y)

/-- No zeroth-order framing data is discarded by this construction. -/
@[simp] theorem normalComplex_equation (y : E4) :
    normalComplex (g.equation y) = g.value y * normalComplex (L.f y) := by
  exact normalComplex_normalMul _ _

/-- Smoothness retains a genuine open-neighbourhood meaning. -/
theorem contDiffAt_equation {y : E4} (hL : ContDiffAt ℝ ∞ L.f y)
    (hg : ContDiffAt ℝ ∞ g.value y) : ContDiffAt ℝ ∞ g.equation y := by
  exact normalComplex.symm.contDiff.contDiffAt.comp y
    (hg.mul (normalComplex.contDiff.contDiffAt.comp y hL))

/-- F l.596–598: the full framing differential is multiplied by the chosen
complex value; no derivative of the gauge survives on the actual carrier. -/
theorem hasFDerivAt_equation {y : E4} (hy : y ∈ L.cone) :
    HasFDerivAt g.equation ((normalMul (g.value y)).comp (fderiv ℝ L.f y)) y := by
  exact hasFDerivAt_normalMul
    ((show ContDiffAt ℝ ∞ L.f y from
      (subset_of_mem_nhdsSet L.smooth) hy).differentiableAt (by simp)).hasFDerivAt
    ((show ContDiffAt ℝ ∞ g.value y from
      (subset_of_mem_nhdsSet g.smooth) hy).differentiableAt (by simp)).hasFDerivAt
    (L.f_eq_zero y hy)

/-- Nonvanishing of the multiplier preserves the original zero equation. -/
theorem equation_eq_zero_iff {y : E4} (hy : g.value y ≠ 0) :
    g.equation y = 0 ↔ L.f y = 0 := by
  simpa only [equation, map_zero] using
    (injective_normalMul hy).eq_iff (a := L.f y) (b := 0)

/-- The derivative formula for the new actual defining map. -/
theorem fderiv_equation {y : E4} (hy : y ∈ L.cone) :
    fderiv ℝ g.equation y = (normalMul (g.value y)).comp (fderiv ℝ L.f y) := by
  exact (g.hasFDerivAt_equation hy).fderiv

/-- The new defining germ is a submersion at every original cone point. -/
theorem surjective_fderiv_equation {y : E4} (hy : y ∈ L.cone) :
    Surjective (fderiv ℝ g.equation y) := by
  simpa only [g.fderiv_equation hy, ContinuousLinearMap.coe_comp, Function.comp_def] using
    (surjective_normalMul ((subset_of_mem_nhdsSet g.nonzero) hy)).comp (L.submersion y hy)

/-- F l.582–586, 596–598: realize the supplied gauge as a new framed spherical
link on exactly the original cone, with its full positive-radial collar. This is
an actual defining germ and makes no assertion of framed isotopy. -/
def reframe : FramedLink where
  cone := L.cone
  f := g.equation
  smul_mem_cone := L.smul_mem_cone
  f_smul t ht y := by simp only [equation, g.radial t ht y, L.f_smul t ht y]
  zero_notMem := L.zero_notMem
  isClosed := L.isClosed
  f_eq_zero y hy := by simp only [equation, L.f_eq_zero y hy, map_zero]
  smooth := by
    filter_upwards [L.smooth, g.smooth] with y hL hg using g.contDiffAt_equation hL hg
  zeros := by
    filter_upwards [g.nonzero, L.zeros] with y hne hz using
      fun h => hz ((g.equation_eq_zero_iff hne).mp h)
  submersion y hy := g.surjective_fderiv_equation hy

/-- The actual carrier, including every component, is unchanged. -/
@[simp] theorem cone_reframe : g.reframe.cone = L.cone := rfl

/-- The new framed link retains the entire constructed defining function. -/
@[simp] theorem f_reframe : g.reframe.f = g.equation := rfl

/-- Kernel preservation is pointwise on the original actual cone, not on a
polygonal surrogate or on the components of a smoothing. -/
theorem fderiv_equation_apply_eq_zero_iff {y : E4} (hy : y ∈ L.cone) (v : E4) :
    fderiv ℝ g.equation y v = 0 ↔ fderiv ℝ L.f y v = 0 := by
  simpa only [g.fderiv_equation hy, ContinuousLinearMap.comp_apply, map_zero] using
    (injective_normalMul ((subset_of_mem_nhdsSet g.nonzero) hy)).eq_iff
      (a := fderiv ℝ L.f y v) (b := 0)

/-- Unit gauge on a protected region leaves the full defining germ unchanged. -/
theorem equation_eq_of_value_eq_one {y : E4} (hy : g.value y = 1) :
    g.equation y = L.f y := by
  simp [equation, normalMul, hy]

/-- In particular, a protected endpoint/cut/label collar has its full original
defining map whenever the supplied multiplier is one there. -/
theorem eqOn_equation {U : Set E4} (hU : ∀ y ∈ U, g.value y = 1) :
    EqOn g.equation L.f U := by
  exact fun y hy => g.equation_eq_of_value_eq_one (hU y hy)

/-- On a protected link point, unit gauge also preserves the entire ordered
framing differential, even if the gauge varies away from that point. -/
theorem fderiv_equation_eq_of_value_eq_one {y : E4} (hy : y ∈ L.cone)
    (hg : g.value y = 1) : fderiv ℝ g.equation y = fderiv ℝ L.f y := by
  ext v; simp [g.fderiv_equation hy, normalMul, hg]

end NormalGauge

end ExoticS4.Movie
