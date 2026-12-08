/-
The centre jets of positive input balls.
-/
module

public import ExoticS4.Lib.Annular.FramedExterior
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

import ExoticS4.Lib.Topology.PositiveInputJetFibre
import ExoticS4.Lib.Topology.PositiveInputJetTrivialization
import TauCeti.Topology.Homotopy.HomotopyGroup.FundamentalGroupAction
import TauCeti.Topology.Homotopy.SerreFibration.Connected
import ExoticS4.Lib.Topology.SerreFibrationLocal

/-!
# The centre jets of positive input balls

The map reading the centre and first derivative of each ball of a configuration of disjoint
oriented closed `3`-balls in an open interior region is a weak homotopy equivalence onto the
oriented frame configurations.

The supported linear sections make the jet map locally trivial, hence a Serre fibration. Its
fibres are nonempty and every compact family in a fibre is null-homotopic: shrink the balls
radially about their centres without changing the jets, then join them in charts by straight
lines to compressed linear balls.
-/

@[expose] public noncomputable section

open Set Filter Topology TauCeti
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney

namespace ExoticS4.Annular

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "D₃" => Metric.closedBall (0 : E₃) 1

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {I : ModelWithCorners ℝ E₃ K} [IsManifold I ∞ N] [T2Space N]
  {n : ℕ} {U : TopologicalSpace.Opens N}
  {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
  {ambient : TauCeti.Manifold.Orientation I N (Fin 3)}
  {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
  {frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin}
  {hframe : _root_.Orientation.map (Fin 3) frame.toLinearEquiv coordinates =
    disc.orientationAt inputDiscOrigin}

/-- The centre and first derivative of disjoint oriented closed `3`-balls give a weak homotopy
equivalence with the ordered oriented frame configurations in the same open interior region. -/
theorem isWeakHomotopyEquivalence_positiveInputJet_of_subset_interior
    (hU : (U : Set N) ⊆ I.interior N)
    (hcont : Continuous
      (positiveInputJet (n := n) (U := (U : Set N)) (ambient := ambient) frame hframe)) :
    (⟨positiveInputJet frame hframe, hcont⟩ :
      C(PositiveInputConfiguration n U disc ambient,
        LinearInputConfiguration n U coordinates ambient)).IsWeakHomotopyEquivalence := by
  let p : TopCat.of (PositiveInputConfiguration n U disc ambient) ⟶
      TopCat.of (LinearInputConfiguration n U coordinates ambient) :=
    TopCat.ofHom ⟨positiveInputJet frame hframe, hcont⟩
  have hp : TauCeti.TopCat.serreFibrations p :=
    TopCat.mem_serreFibrations_of_forall_exists_trivialization fun c ↦ by
      obtain ⟨T, hT⟩ := exists_trivialization_positiveInputJet hU hcont c
      exact ⟨_, _, T, hT⟩
  refine (TauCeti.TopCat.isWeakHomotopyEquivalence_iff_of_mem_serreFibrations hp).2 fun c ↦
    ⟨nonempty_preimage_positiveInputJet (hframe := hframe) hU c, fun e k ↦ ?_⟩
  rcases k with _ | k
  · refine (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero e).1 ?_
    refine ⟨⟨e⟩, fun x y ↦ ?_⟩
    let g : C(Bool, p.fiber c) :=
      ⟨fun b : Bool ↦ if b then x else y, continuous_of_discreteTopology⟩
    obtain ⟨z, ⟨H⟩⟩ := nullhomotopic_of_preimage_positiveInputJet (hframe := hframe) hU c g
    have hjoin (b : Bool) : Joined (if b then x else y) z :=
      ⟨⟨⟨fun t ↦ H (t, b), by fun_prop⟩, by simp [g], by simp⟩⟩
    exact (hjoin true).trans (hjoin false).symm
  · exact subsingleton_homotopyGroup_of_compact_nullhomotopic (Fin (k + 1)) e
      fun f ↦ nullhomotopic_of_preimage_positiveInputJet (hframe := hframe) hU c f

end ExoticS4.Annular
