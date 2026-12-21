import ExoticS4.Paper.Manifold.PlanarHandlebodyWalls
import ExoticS4.Paper.Manifold.KnotBarPantsIndexing

/-!
# Circular walls of the chosen C7 smooth handlebody model

For X 1489–1496 we use the smooth planar thickening, with vertex zero assigned
to its outer wall and each other vertex assigned to one hole. These walls are
not the `3g-3` C7 edge meridians: the marked pants comparison is still needed.
-/

open TauCeti Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace ExoticS4.KnotBar.Pants

open PlanarHandlebody

/-- The chosen C7 handlebody model is the smooth planar thickening
(X 1489–1496). -/
abbrev ModelHandlebody (n : ℕ) := Solid (genus n)

/-- Its actual intrinsic smooth boundary (X 1489–1496). -/
abbrev ModelBoundary (n : ℕ) := (𝓡∂ (2 + 1)).boundary (ModelHandlebody n)

/-- Label every circular wall by a C7 vertex, with the reference vertex
assigned to the outer wall (X 1493–1495). -/
def vertexWallEquiv (n : ℕ) : Vertex n ≃ WallLabel (genus n) :=
  (vertexEquiv n).trans (finSuccEquiv' 0)

/-- Vertex zero is the outer wall (X 1494–1495). -/
@[simp] theorem vertexWallEquiv_zero (n : ℕ) :
    vertexWallEquiv n (.inl 0) = none := by
  simp [vertexWallEquiv]

/-- Each inner wall has the next conventional vertex index
(X 1493–1495). -/
theorem vertexWallEquiv_symm_some (n : ℕ) (j : Fin (genus n)) :
    (vertexWallEquiv n).symm (some j) = (vertexEquiv n).symm j.succ := by
  simp [vertexWallEquiv]

/-- Closed circular wall coordinates, with the C7 vertex labels
(X 1489–1496). -/
def modelClosedWall {n : ℕ} (v : Vertex n) : Circle × WallInterval → ModelBoundary n :=
  closedWall (vertexWallEquiv n v)

/-- Each C7 circular wall is a closed embedded annulus (X 1489–1496). -/
theorem modelClosedWall_isClosedEmbedding {n : ℕ} (v : Vertex n) :
    IsClosedEmbedding (modelClosedWall v) :=
  closedWall_isClosedEmbedding (vertexWallEquiv n v)

/-- Distinct C7 vertex labels have disjoint closed walls (X 1489–1496). -/
theorem modelClosedWalls_disjoint {n : ℕ} {v w : Vertex n} (hvw : v ≠ w) :
    Disjoint (range (modelClosedWall v)) (range (modelClosedWall w)) :=
  closedWalls_disjoint ((vertexWallEquiv n).injective.ne hvw)

/-- Smooth open annular coordinates on every C7 circular wall
(X 1489–1496), with the original vertical height. -/
def modelWallDiffeomorph {n : ℕ} (v : Vertex n) :
    (Circle × wallHeight) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ), 𝓡 2⟯
      openWallRange (vertexWallEquiv n v) :=
  openWallDiffeomorph (vertexWallEquiv n v)

/-- Distinct vertex labels have disjoint smooth open wall annuli
(X 1489–1496). -/
theorem modelOpenWalls_disjoint {n : ℕ} {v w : Vertex n} (hvw : v ≠ w) :
    Disjoint (openWallRange (vertexWallEquiv n v) : Set (ModelBoundary n))
      (openWallRange (vertexWallEquiv n w)) :=
  openWalls_disjoint ((vertexWallEquiv n).injective.ne hvw)

end ExoticS4.KnotBar.Pants
