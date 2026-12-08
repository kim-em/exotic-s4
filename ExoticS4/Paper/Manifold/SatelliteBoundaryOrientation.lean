import ExoticS4.Paper.Manifold.SatellitePantsRounding
import ExoticS4.Paper.Manifold.SatelliteDrilledBoundaryIdentification
import ExoticS4.Paper.Manifold.SatelliteBoundaryEuler
import TauCeti.Geometry.Manifold.Orientation.Cover.Character

/-!
# Orientation and Euler characteristic of the intrinsic satellite boundary

Transport the homological orientation of the rounded pants product to the
intrinsic boundary of the actual compact satellite bar, and realize it by a
smooth tangent orientation.
-/

open TauCeti Set Topology
open OAI.AlgebraicTopology.AugmentedSingular
open scoped Manifold ContDiff

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas

/-- The compact bar atlas in the successor dimension of the induced boundary charts. -/
local instance orientationBarCharts (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2+1)) (Bar p hp) := barChartedSpace p hp
local instance orientationBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2+1)) ∞ (Bar p hp) := barIsManifold p hp
local instance orientationBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) := isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

local instance roundedBoundaryManifold : IsManifold (𝓡 2) ∞ ↥((𝓡∂ (2+1)).boundary PantsRounding.Solid) :=
  isManifold_boundary (n := 2) (k := ∞) PantsRounding.Solid

/-- The entire intrinsic boundary is path connected. -/
theorem boundary_pathConnectedSpace (p : ℕ) (hp : Odd p) :
    PathConnectedSpace ((𝓡∂ 3).boundary (Bar p hp)) := by
  let e := (boundaryHomeomorph p hp).symm.trans (SeparatingSlit.placementHomeomorph p hp 0)
  let : PathConnectedSpace (DrilledTube.boundaryFaces p hp) :=
    isPathConnected_iff_pathConnectedSpace.mp (SeparatingSlit.boundaryFaces_pathConnected p hp)
  exact e.symm.surjective.pathConnectedSpace e.symm.continuous

/-- Homological orientation from the standard outward boundary orientation of
the rounded pants product, transferred along the original sharp-face parametrization. -/
def boundaryHomologicalOrientation (p : ℕ) (hp : Odd p) :
    HomologicalOrientation ((𝓡∂ 3).boundary (Bar p hp)) (EuclideanSpace ℝ (Fin 2)) 2 :=
  (PantsRounding.boundaryOrientation.toHomologicalOrientation (n := 1) (by simp)).comap
    ((boundaryHomeomorph p hp).symm.trans PantsRounding.boundaryHomeomorph.symm).isOpenEmbedding

/-- A smooth orientation of the actual compact-bar boundary inducing that
specified homological orientation, including its sign. -/
theorem exists_boundaryOrientation (p : ℕ) (hp : Odd p) :
    ∃ o : TauCeti.Manifold.Orientation (𝓡 2) ((𝓡∂ 3).boundary (Bar p hp)) (Fin 2),
      o.toHomologicalOrientation (n := 1) (by simp) = boundaryHomologicalOrientation p hp := by
  let X := ↥((𝓡∂ 3).boundary (Bar p hp))
  let E := EuclideanSpace ℝ (Fin 2)
  let : PathConnectedSpace X := boundary_pathConnectedSpace p hp
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E X
  let x : X := Classical.choice inferInstance
  let o := boundaryHomologicalOrientation p hp
  have hc := o.orientationCharacter_eq_one (by simp) x
  rw [TauCeti.Manifold.OrientationCover.orientationCharacter_eq_orientationCharacter_tangentSpace
    (by simp [E] : Module.finrank ℝ E = 2) x] at hc
  obtain ⟨O⟩ := (VectorBundleOrientation.nonempty_iff_orientationCharacter_eq_one
    (F := E) (E := (TangentSpace (𝓡 2) : X → Type)) (by simp [E]) x).mpr hc
  have O' : VectorBundleOrientation E (TangentSpace (𝓡 2) : X → Type) (Fin 2) := by simpa [E] using O
  let o' : TauCeti.Manifold.Orientation (𝓡 2) X (Fin 2) := TauCeti.Manifold.Orientation.ofVectorBundleOrientation
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation (by simp) O'
  rcases HomologicalOrientation.eq_or_eq_neg (by simp) (o'.toHomologicalOrientation (n := 1) (by simp)) o with h | h
  · exact ⟨o',h.symm⟩
  · exact ⟨-o',by rw [TauCeti.Manifold.Orientation.toHomologicalOrientation_neg]; exact h.symm⟩

/-- Rational singular Euler characteristic of the intrinsic smooth boundary. -/
theorem boundary_euler (p : ℕ) (hp : Odd p) :
    HasEulerCharacteristic ℚ ((𝓡∂ 3).boundary (Bar p hp)) (-2) := by
  rw [boundary_eq_boundarySurface]
  exact boundarySurface_range_euler p hp

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas
