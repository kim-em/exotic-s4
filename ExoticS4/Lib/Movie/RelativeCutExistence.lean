/-
Relative regular cuts on a boundaryless continued sheet (F l.698-701).
-/
module

public import ExoticS4.Lib.Movie.ParametricCuts
public import TauCeti.Geometry.Manifold.Transversality.RelativeTranslate
public import TauCeti.Geometry.Manifold.RegularValue

/-!
# Regular cuts fixed on a protected zero-cutoff region

Specialize relative transversality to the constant zero map. A nonnegative smooth
cutoff allows arbitrarily small scalar perturbations of the height whose zero cut
is regular, while retaining the original height on the cutoff's zero set. The
original cut must already be regular there. This concerns smooth functions on a
boundaryless continued sheet; ambient cut embeddings, simultaneous label clearance
and globally compatible collars remain separate constructions.
-/

@[expose] public section

namespace ExoticS4.Movie

open Set Metric TauCeti
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Transversality to the constant real zero map tests exactly regularity at
points of the zero cut. Its one-dimensional source contributes no tangent image. -/
theorem transverse_const_zero_iff (height : M → ℝ) (x : M) :
    IsTransverseAt I 𝓘(ℝ) height (fun _ : ℝ => (0 : ℝ)) x ↔
      (height x = 0 → IsRegularPoint I 𝓘(ℝ) height x) := by
  simp [isTransverseAt_iff_range_sup_eq_top, isRegularPoint_iff_surjective_mvfderiv,
    LinearMap.range_eq_top]

/-- The constant-target transversality condition for the entire zero cut. -/
theorem regular_zero_iff_transverse_const (height : M → ℝ) :
    IsRegularValue I 𝓘(ℝ) height 0 ↔
      ∀ x, IsTransverseAt I 𝓘(ℝ) height (fun _ : ℝ => (0 : ℝ)) x := by
  simp only [isRegularValue_iff, transverse_const_zero_iff]

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [LindelofSpace M]

/-- F l.700: arbitrarily small scalar changes of a nonnegative smooth cutoff
give a regular zero cut, fixed wherever the cutoff vanishes. Regularity on that
protected region is a necessary hypothesis, not a consequence of Sard. -/
theorem dense_relativeRegularCuts (height cutoff : M → ℝ)
    (hh : ContMDiff I 𝓘(ℝ) ∞ height) (hc : ContMDiff I 𝓘(ℝ) ∞ cutoff)
    (hnonneg : ∀ x, 0 ≤ cutoff x)
    (hgood : ∀ x, cutoff x = 0 → height x = 0 → IsRegularPoint I 𝓘(ℝ) height x) :
    Dense {a : ℝ | IsRegularValue I 𝓘(ℝ) (fun x => height x + cutoff x * a) 0} := by
  simpa only [← regular_zero_iff_transverse_const, relativeTranslate_def, smul_eq_mul] using
    dense_setOf_forall_isTransverseAt_relativeTranslate hh hc
      (show ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun _ : ℝ => (0 : ℝ)) from contMDiff_const)
      hnonneg (fun x hx => (transverse_const_zero_iff height x).2 (hgood x hx)) (by simp)

/-- F l.700-701: choose an ambient height perturbation with regular zero cut on
an immersed/embedded continued sheet, fixed on the cutoff-zero collar and still
missing a prescribed compact AMBIENT region (e.g. all closed input balls).
Regularity on the protected sheet and original avoidance are necessary hypotheses.
The ambient cut's graph/collar realization is a separate construction. -/
theorem exists_relativeRegularCut_avoiding
    {X : Type*} [TopologicalSpace X] (ι : M → X) (height cutoff : X → ℝ)
    (hh : ContMDiff I 𝓘(ℝ) ∞ (height ∘ ι))
    (hc : ContMDiff I 𝓘(ℝ) ∞ (cutoff ∘ ι))
    (hhX : Continuous height) (hcX : Continuous cutoff)
    (hnonneg : ∀ x : M, 0 ≤ cutoff (ι x))
    (hgood : ∀ x, cutoff (ι x) = 0 → height (ι x) = 0 →
      IsRegularPoint I 𝓘(ℝ) (height ∘ ι) x)
    {B : Set X} (hB : IsCompact B) (haway : ∀ x ∈ B, height x ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    ∃ a : ℝ, ‖a‖ < r ∧
      IsRegularValue I 𝓘(ℝ) (fun x => height (ι x) + cutoff (ι x) * a) 0 ∧
      (∀ x ∈ B, height x + cutoff x * a ≠ 0) ∧
      EqOn (fun x => height x + cutoff x * a) height {x | cutoff x = 0} := by
  let family : ℝ × X → ℝ := fun z => height z.2 + cutoff z.2 * z.1
  have hfamily : Continuous family := (hhX.comp continuous_snd).add
    ((hcX.comp continuous_snd).mul continuous_fst)
  have hopen : IsOpen {a : ℝ | ∀ x ∈ B, family (a, x) ≠ 0} :=
    (isOpen_avoidsCutOn family hfamily hB).preimage (continuous_id.prodMk continuous_const)
  obtain ⟨a, ha, har, haB⟩ :=
    (dense_relativeRegularCuts (height ∘ ι) (cutoff ∘ ι) hh hc hnonneg hgood).exists_mem_open
      (isOpen_ball.inter hopen) ⟨0, mem_ball_self hr,
        by simpa only [mem_ofPred_eq, family, mul_zero, add_zero] using haway⟩
  exact ⟨a, mem_ball_zero_iff.mp har, ha, haB, fun x hx => by
    simp only [show cutoff x = 0 from hx, zero_mul, add_zero]⟩

end ExoticS4.Movie
