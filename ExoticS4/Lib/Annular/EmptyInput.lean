module

public import ExoticS4.Lib.Annular.InputJetTopology
public import TauCeti.Topology.Homotopy.SerreFibration.Basic

/-!
# The empty input profile

For F l.385–398, with or without fixed levels, the empty configuration has no
moving input collars. The centre-jet comparison is a homeomorphism in arity zero
and the positive exterior projection lifts homotopies by fixing the exterior.
-/

@[expose] public noncomputable section

open Set Function Manifold TauCeti
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

namespace ExoticS4.Annular

universe u

variable {V K N : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace K] {J : ModelWithCorners ℝ V K}
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]

local notation "D₃" => Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
  {ambient : TauCeti.Manifold.Orientation J N (Fin 3)}
  {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}

/-- F l.386–393. With no input labels the centre-and-derivative map is a
homeomorphism for every choice of allowed chambers. -/
def positiveInputJetZero {U : Set N}
    (frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin)
    (hframe : _root_.Orientation.map (Fin 3) frame.toLinearEquiv coordinates =
      disc.orientationAt inputDiscOrigin) :
    PositiveInputConfiguration 0 U disc ambient ≃ₜ
      LinearInputConfiguration 0 U coordinates ambient where
  toFun := positiveInputJet frame hframe
  invFun := fun _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  left_inv := fun _ => Subtype.ext (funext fun i => i.elim0)
  right_inv := fun _ => Subtype.ext (funext fun i => i.elim0)
  continuous_toFun := continuous_positiveInputJet frame hframe
  continuous_invFun := continuous_const

omit [FiniteDimensional ℝ V] in
private theorem identityMotions {B : Type*} [TopologicalSpace B] (U : TopologicalSpace.Opens N)
    {carries : (N ≃ₘ⟮J, J⟯ N) → B → B → Prop}
    (h : ∀ b b', carries (Diffeomorph.refl J N ∞) b b') :
    HasSupportedLocalInputMotions B U carries :=
  fun b => ⟨⊤, trivial, ∅, fun _ _ => Diffeomorph.refl J N ∞, isCompact_empty, empty_subset _,
    continuous_const, continuous_const, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl,
    fun b' => h b b'⟩

/-- F l.393–398. The empty family of parametrized balls has the identity ambient section. -/
theorem hasSupportedBallSections_zero (U : TopologicalSpace.Opens N) :
    HasSupportedBallSections 0 U disc ambient :=
  identityMotions U fun _ _ i => i.elim0

/-- F l.393–398. The empty family of frames has the identity ambient section. -/
theorem hasSupportedLinearSections_zero (U : TopologicalSpace.Opens N) :
    HasSupportedLinearSections 0 U coordinates ambient :=
  identityMotions U fun _ _ i => i.elim0

variable {H M ι : Type u} [TopologicalSpace H]
  {I : ModelWithCorners ℝ ℝ H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {U : Set N} (source : SourceCollars I M ι)
  (ports : PositiveInputConfiguration 0 U disc ambient → TargetCollars J N ι)

/-- F l.391–393. In arity zero the entire positive exterior is homeomorphic to the
framed tangle space of the fixed complement, with its prescribed collars. -/
def positiveExteriorZero (e : PositiveInputConfiguration 0 U disc ambient) :
    PositiveFramedExterior source ports ≃ₜ
      FramedExterior source (ports e) e.complementRegion e.complementBank := by
  let allFiber : PositiveFramedExterior source ports ≃ₜ
      {a : PositiveFramedExterior source ports // a.val.1 = e} :=
    { toFun := fun a => ⟨a, Subtype.ext (funext fun i => i.elim0)⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtypeVal }
  exact allFiber.trans (positiveExteriorFiber source ports e)

/-- F l.391–398. The positive exterior projection in arity zero is a Serre fibration.
The lifted homotopy keeps the entire parametrized framed tangle fixed. -/
theorem serreFibration_positiveInputs_zero :
    TopCat.serreFibrations (TopCat.ofHom (positiveInputs source ports)) := by
  apply TopCat.mem_serreFibrations_iff.mpr
  intro n f H _
  exact ⟨f.comp ⟨Prod.snd, continuous_snd⟩, funext fun _ => Subtype.ext (funext fun i => i.elim0),
    fun _ => rfl⟩

end ExoticS4.Annular
