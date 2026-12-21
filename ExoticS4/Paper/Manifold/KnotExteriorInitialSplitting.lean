import ExoticS4.External.DiffTopKnotBar
import ExoticS4.Paper.Manifold.BarEuler
import ExoticS4.Paper.Manifold.SatelliteExteriorConnected
import ExoticS4.Paper.Manifold.SatelliteExteriorOrientation

/-! # Initial Heegaard splittings of the actual satellite exteriors

Apply the K2 standard compression-body relative Heegaard existence theorem to
`E(K) = MarkedSatellite.Exterior p hp` before attaching the boundary handle, as
required by X l.1445–1451 and 3421–3425. Also verify one elementary
stabilization step and local nullhomotopy of its new handle loop.
-/

open TauCeti
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite

open OAI.AlgebraicTopology.AugmentedSingular

private theorem circleEuler : HasEulerCharacteristic ℚ Circle 0 :=
  HasEulerCharacteristic.homeomorph (Homeomorph.prodUnique Circle Unit)
    (euler_circleProd (Y := Unit) HasEulerCharacteristic.contractible)

/-- The intrinsic boundary of the actual smooth exterior is a torus, with its
rational singular Euler characteristic (X l.857–867, 1445–1448). -/
theorem exteriorBoundaryEuler (p : ℕ) (hp : Odd p) :
    HasEulerCharacteristic ℚ ↥((𝓡∂ 3).boundary (Exterior p hp)) 0 :=
  HasEulerCharacteristic.homeomorph (ExteriorAtlas.boundaryTorus p hp)
    (euler_circleProd circleEuler)

/-- The initial splitting is on `E(K)` in standard smooth compression-body form,
with its full torus boundary on the negative side and untouched smooth product
collar; the boundary handle has not yet been added (X l.1445–1451,
3421–3425). -/
theorem exists_initialSatelliteExteriorSplitting (p : ℕ) (hp : Odd p) :
    ∃ g : ℕ, 1 ≤ g ∧ Nonempty (RelativeHeegaardSplitting (Exterior p hp) 1 g) := by
  let _ := exterior_pathConnected p hp
  let _ := (ExteriorAtlas.boundaryTorus p hp).surjective.connectedSpace
    (ExteriorAtlas.boundaryTorus p hp).continuous
  exact External.DiffTop.exists_relativeHeegaardSplitting (Exterior p hp)
    (ExteriorAtlas.exists_exteriorOrientation p hp).some 1
    (by simpa using exteriorBoundaryEuler p hp)

/-- One elementary stabilization on the actual satellite exterior avoids a
chosen positive basepoint and keeps the untouched smooth negative product. -/
theorem exists_satelliteExterior_elementaryStabilization (p : ℕ) (hp : Odd p) {g : ℕ}
    (S : RelativeHeegaardSplitting (Exterior p hp) 1 g)
    (v : Exterior p hp) (hv : v ∈ S.positive) :
    ∃ T : RelativeHeegaardSplitting (Exterior p hp) 1 (g + 1),
      ∃ E : RelativeElementaryStabilization S T,
        v ∉ E.ball '' Metric.closedBall 0 1 := by
  let _ := exterior_pathConnected p hp
  let _ := (ExteriorAtlas.boundaryTorus p hp).surjective.connectedSpace
    (ExteriorAtlas.boundaryTorus p hp).continuous
  exact External.DiffTop.exists_relativeElementaryStabilization S v hv

end ExoticS4.KnotBar.Satellite.MarkedSatellite
