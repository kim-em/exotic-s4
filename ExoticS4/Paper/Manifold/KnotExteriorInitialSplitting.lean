import ExoticS4.External.DiffTopKnotBar
import ExoticS4.Paper.Manifold.BarEuler
import ExoticS4.Paper.Manifold.SatelliteExteriorConnected
import ExoticS4.Paper.Manifold.SatelliteExteriorOrientation
import ExoticS4.Paper.Manifold.RelativeHeegaardCollar

/-! # Initial Heegaard splittings of the actual satellite exteriors

Apply the restated standard existence theorem before attaching the boundary
handle, as required by X l.1445–1451 and 3421–3425.
-/

open TauCeti
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite

open OAI.AlgebraicTopology.AugmentedSingular

private theorem circleEuler : HasEulerCharacteristic ℚ Circle 0 := by
  exact HasEulerCharacteristic.homeomorph (Homeomorph.prodUnique Circle Unit)
    (euler_circleProd (Y := Unit) HasEulerCharacteristic.contractible)

/-- The intrinsic boundary of the actual smooth exterior is a torus,
with its rational singular Euler characteristic (X l.857–867, 1445–1448). -/
theorem exteriorBoundaryEuler (p : ℕ) (hp : Odd p) :
    HasEulerCharacteristic ℚ ↥((𝓡∂ 3).boundary (Exterior p hp)) 0 := by
  exact HasEulerCharacteristic.homeomorph (ExteriorAtlas.boundaryTorus p hp)
    (euler_circleProd circleEuler)

/-- The initial splitting is on `E(K)`, with its full torus boundary on
the negative side; the boundary handle has not yet been added
(X l.1445–1448, 3421–3425). -/
theorem exists_initialSatelliteExteriorSplitting (p : ℕ) (hp : Odd p) :
    ∃ g : ℕ, 1 ≤ g ∧ Nonempty (RelativeHeegaardSplitting (Exterior p hp) 1 g) := by
  let := exterior_pathConnected p hp
  let := (ExteriorAtlas.boundaryTorus p hp).surjective.connectedSpace
    (ExteriorAtlas.boundaryTorus p hp).continuous
  exact External.DiffTop.exists_relativeHeegaardSplitting (Exterior p hp)
    (ExteriorAtlas.exists_exteriorOrientation p hp).some 1
    (by simpa using exteriorBoundaryEuler p hp)

/-- The exterior's three-dimensional atlas for its smooth boundary collar
(X l.1445–1451). -/
noncomputable local instance exteriorCollarCharts (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Exterior p hp) :=
  inferInstanceAs (ChartedSpace (EuclideanHalfSpace 3) (Exterior p hp))

/-- The actual satellite exterior has an initial splitting together with a
smooth negative boundary collar avoiding its old negative co-core neighborhoods
and its positive handlebody. Only the splitting existence inherits the cited
input; the collar and avoidance are proved (X l.1445–1451). -/
theorem exists_initialSatelliteExteriorSplitting_with_negativeCollar (p : ℕ) (hp : Odd p) :
    ∃ g : ℕ, 1 ≤ g ∧ ∃ S : RelativeHeegaardSplitting (Exterior p hp) 1 g,
      ∃ c : SmoothCollar 2 ∞ (Exterior p hp), Set.range c ⊆ S.negative ∧
        Disjoint (Set.range c) (S.positive ∪ S.negativeDisks.neighborhoods) := by
  obtain ⟨g, hg, ⟨S⟩⟩ := exists_initialSatelliteExteriorSplitting p hp
  exact ⟨g, hg, S, S.exists_negativeCollar⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite
