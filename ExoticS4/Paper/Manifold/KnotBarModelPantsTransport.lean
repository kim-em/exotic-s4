import ExoticS4.Paper.Manifold.KnotBarModelPants
import ExoticS4.Paper.Manifold.KnotBarPantsRealization

/-! # Transfer from the actual C7 model boundary

The source is the actual solid boundary (X 1489–1496, 1512–1522).
The available vertex walls transfer along a supplied diffeomorphism.
A complete pants transfer requires edge cuffs and complementary pants on
the source; those have not yet been constructed. The realization interface
in `KnotBarPantsRealization` is unchanged.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace ExoticS4.KnotBar.Pants

variable {H : CollaredGenusTwoEnd} {n : ℕ}
  (S : BarHeegaardSurface H (genus n))
  (f : ModelSurface n ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ S.carrier)

/-- The actual vertex-labelled closed walls on the supplied surface
(X 1489–1496). These are not the edge cuffs. -/
noncomputable def transportedClosedWall (v : Vertex n) :
    Circle × PlanarHandlebody.WallInterval → S.carrier :=
  f ∘ modelClosedWall v

/-- Transfer retains the full closed annulus, with both original parameters
(X 1489–1496). -/
theorem transportedClosedWall_isClosedEmbedding (v : Vertex n) :
    IsClosedEmbedding (transportedClosedWall S f v) :=
  f.toHomeomorph.isClosedEmbedding.comp (modelClosedWall_isClosedEmbedding v)

/-- Distinct actual vertex walls remain disjoint under transfer
(X 1489–1496). -/
theorem transportedClosedWalls_disjoint {v w : Vertex n} (hvw : v ≠ w) :
    Disjoint (range (transportedClosedWall S f v))
      (range (transportedClosedWall S f w)) := by
  exact disjoint_left.mpr fun _ ⟨p, hp⟩ ⟨q, hq⟩ =>
    disjoint_left.mp (modelClosedWalls_disjoint hvw) ⟨p, rfl⟩
      ⟨q, f.injective (hq.trans hp.symm)⟩

/-- The actual vertex core circles on the supplied splitting surface
(X 1489–1496), with their original angles. -/
noncomputable def transportedVertexCircle (v : Vertex n) : C(Circle, S.carrier) :=
  ⟨fun u => f (modelVertexCircle v u),
    f.contMDiff.continuous.comp (modelVertexCircle v).continuous⟩

/-- Transfer of the actual upper cut piece (X 1489–1496). -/
def transportedUpperPiece : Set S.carrier :=
  f.symm ⁻¹' PlanarHandlebody.upperBoundaryPiece (genus n)

/-- Transfer of the actual lower cut piece (X 1489–1496). -/
def transportedLowerPiece : Set S.carrier :=
  f.symm ⁻¹' PlanarHandlebody.lowerBoundaryPiece (genus n)

/-- The two actual regions remain the precise complement of the vertex
circles after transfer (X 1489–1496). No pants are asserted. -/
theorem transportedPieces_complement :
    transportedUpperPiece S f ∪ transportedLowerPiece S f =
      (⋃ v : Vertex n, range (transportedVertexCircle S f v))ᶜ := by
  ext x
  have h := Set.ext_iff.mp (modelVertexCircles_complement n) (f.symm x)
  simp only [mem_union, mem_compl_iff, mem_iUnion, mem_range] at h ⊢
  have heq (v : Vertex n) (u : Circle) :
      modelVertexCircle v u = f.symm x ↔ transportedVertexCircle S f v u = x :=
    ⟨fun hu => (congrArg f hu).trans (f.apply_symm_apply x),
      fun hu => f.injective (hu.trans (f.apply_symm_apply x).symm)⟩
  simpa only [transportedUpperPiece, transportedLowerPiece, mem_preimage, heq] using h

end ExoticS4.KnotBar.Pants
