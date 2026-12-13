import ExoticS4.Paper.Manifold.KnotBarPantsCuffSides
import ExoticS4.Paper.Manifold.KnotBarModelWalls
import ExoticS4.Paper.Manifold.PlanarHandlebodyBoundaryEuler
import ExoticS4.Paper.Manifold.PlanarHandlebodyWallCuts

/-! # The actual C7 model surface

For X 1489–1496 the model surface is the intrinsic smooth boundary of the
chosen planar solid itself. It is no longer a separate glued quotient.
The identity below needs no classification theorem. Constructing the full
edge-indexed pants coordinates on this boundary remains a geometric task;
the vertex-indexed wall annuli alone are not those pants.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace ExoticS4.KnotBar.Pants

/-- The surface on which the C7 pants must be constructed (X 1489–1496).
It is definitionally the boundary of the chosen solid. -/
abbrev ModelSurface (n : ℕ) := ModelBoundary n

/-- Identification with the actual boundary is the identity (X 1489–1496). -/
def modelSurfaceBoundary (n : ℕ) :
    ModelSurface n ≃ₘ⟮𝓡 2, 𝓡 2⟯ ModelBoundary n := Diffeomorph.refl _ _ _

/-- Singular Euler characteristic of the actual model surface
(X 1489–1496), computed from its planar faces and circular walls. -/
theorem euler_modelSurface (n : ℕ) :
    OAI.AlgebraicTopology.AugmentedSingular.HasEulerCharacteristic ℚ (ModelSurface n)
      (2 - 2 * (genus n : ℤ)) :=
  PlanarHandlebody.euler_boundary (genus n)

/-- The actual vertex-labelled wall core circles, retaining their angular
parameters (X 1489–1496). Their index is not the C7 edge index. -/
def modelVertexCircle {n : ℕ} (v : Vertex n) : C(Circle, ModelSurface n) :=
  PlanarHandlebody.wallCoreCircle (vertexWallEquiv n v)

/-- Cutting the actual C7 model along these vertex circles leaves the two
specified planar pieces (X 1489–1496). This is not yet a pants cut. -/
theorem modelVertexCircles_complement (n : ℕ) :
    PlanarHandlebody.upperBoundaryPiece (genus n) ∪
      PlanarHandlebody.lowerBoundaryPiece (genus n) =
        (⋃ v : Vertex n, range (modelVertexCircle v))ᶜ := by
  unfold modelVertexCircle
  rw [(vertexWallEquiv n).surjective.iUnion_comp
    (fun i => range (PlanarHandlebody.wallCoreCircle i))]
  exact PlanarHandlebody.boundaryPieces_complement (genus n)

/-- A planar piece left by the vertex-wall cuts is not one pair of pants
in any C7 genus (X 1489–1496). The edge-indexed cutting system is still required. -/
theorem modelUpperPiece_not_pants (n : ℕ) :
    ¬ Nonempty (PlanarHandlebody.upperBoundaryPiece (genus n) ≃ₜ
      StandardMarking.planarPants) := by
  rintro ⟨f⟩
  have h := OAI.AlgebraicTopology.AugmentedComplex.HasEulerCharacteristic.unique
    (PlanarHandlebody.euler_upperBoundaryPiece (genus n))
    (OAI.AlgebraicTopology.AugmentedSingular.HasEulerCharacteristic.homeomorph f.symm
      StandardMarking.euler_planarPants)
  simp only [genus, Nat.cast_add, Nat.cast_ofNat] at h
  omega

end ExoticS4.KnotBar.Pants
