import ExoticS4.External.DiffTop
import ExoticS4.External.DiffTopTangent
import ExoticS4.Lib.Annular.EmptyInput
import ExoticS4.Lib.Annular.ExteriorArityComparison

/-!
# Specialization to the reviewed differential topology inputs

Check with the admission files from PRs #1017 and #1054. This standalone
consumer lives outside the library glob until those separate admissions land.
-/

open Set Manifold TauCeti
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

namespace ExoticS4.Annular.ExteriorProductProfile

local notation "D₃" => Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N] [T2Space N] [SecondCountableTopology N]
  {n : ℕ} {U : InteriorInputRegion (𝓡∂ 3) N} {ι : Type}
  {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
  {ambient : TauCeti.Manifold.Orientation (𝓡∂ 3) N (Fin 3)}
  (q : ExteriorProductProfile n U ι)
  {H M : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ ℝ H} [IsManifold I ∞ M] (source : SourceCollars I M ι)

/-- F l.391–398. In every arity the prescribed positive exterior over a
compact smooth three-manifold, including a chamber with fixed levels, is a
Serre fibration over its labelled enlarged input charts. -/
theorem serreFibration_geometricInputs :
    TopCat.serreFibrations (_root_.TopCat.ofHom
      (q.inputs (disc := disc) (ambient := ambient) source)) := by
  apply q.serreFibration_inputs source _ External.DiffTop.continuous_ambientTangentProlongation
  cases n with
  | zero => exact hasSupportedBallSections_zero U.chamber
  | succ k => exact External.DiffTop.hasSupportedBallSections_interior U.interior

variable {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
  (frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin)
  (hframe : _root_.Orientation.map (Fin 3) frame.toLinearEquiv coordinates =
    disc.orientationAt inputDiscOrigin)

local notation "Balls" => PositiveInputConfiguration n U.chamber disc ambient
local notation "Centers" => LinearInputConfiguration n U.chamber coordinates ambient
local notation "proj" => q.inputs (disc := disc) (ambient := ambient) source
local notation "jet" => centerJetMap (n := n) (U := U) (ambient := ambient) frame hframe

/-- F l.385–398. After applying the textbook inputs the outstanding data
concern only the infinitesimal projection and the geometric collar attachments. -/
theorem compare_geometricInputs {Z : Type} [TopologicalSpace Z] (p : C(Z, Centers))
    (hinf : TopCat.serreFibrations (_root_.TopCat.ofHom p))
    (collar : ∀ b : Balls, C(q.Fiber source b, (_root_.TopCat.ofHom p).fiber (jet b)))
    (hcollar : ∀ b, (collar b).IsWeakHomotopyEquivalence)
    (W : Balls → TopologicalSpace.Opens Balls) (memW : ∀ b, b ∈ W b)
    (extend : ∀ b, C(proj ⁻¹' (W b : Set Balls), Z))
    (restrict : ∀ b (a : proj ⁻¹' (W b : Set Balls)),
      extend b a = (collar a.val.val.1 ⟨a.val.val.2, a.val.property⟩).val) :
    ∃ F : C(q.Exterior source, Z), p.comp F = (jet).comp proj ∧ F.IsWeakHomotopyEquivalence ∧
      ∀ b (a : proj ⁻¹' (W b : Set Balls)), F a.val = extend b a := by
  apply q.assemble_collarComparisons source frame hframe p
    (q.serreFibration_geometricInputs source) hinf _ collar hcollar W memW extend restrict
  cases n with
  | zero => exact (positiveInputJetZero (U := U.chamber) (ambient := ambient) frame hframe
      ).isWeakHomotopyEquivalence
  | succ k =>
    exact External.DiffTop.isWeakHomotopyEquivalence_positiveInputJet (N := N) (n := k)
      (disc := disc) (ambient := ambient) U.interior frame hframe
      (continuous_positiveInputJet frame hframe)

end ExoticS4.Annular.ExteriorProductProfile
