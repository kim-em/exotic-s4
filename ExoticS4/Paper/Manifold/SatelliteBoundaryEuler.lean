import ExoticS4.Paper.Manifold.PantsCollarEuler
import ExoticS4.Paper.Manifold.SatelliteThreeCollarTargets

/-!
# Euler characteristic of the physical marked satellite boundary

Cutting the rounded boundary along its two strand meridians and based external cuff
leaves the two explicitly charted open pants (X l.652–656, 864–883).
-/

open Set Topology
open OAI.AlgebraicTopology.AugmentedSingular
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite
open DrilledTube CutPants

/-- The boundary of the physical marked satellite bar has rational singular Euler
characteristic minus two. The proof uses the three complete annular neighborhoods. -/
theorem boundaryFaces_euler (p : ℕ) (hp : Odd p) :
    HasEulerCharacteristic ℚ (boundaryFaces p hp) (-2) := by
  let n := DrilledTube.longitudeWinding
  let a := threeCollars p hp n 1 (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
  let P := fun b ↦ (roundedChart p hp n 1 b).source
  have he (b : Bool) : HasEulerCharacteristic ℚ (P b) (-1) := by
    apply HasEulerCharacteristic.homeomorph (roundedChart p hp n 1 b).toHomeomorphSourceTarget.symm
    rw [roundedChart_target]
    exact StandardMarking.euler_planarPants
  have hpants : HasEulerCharacteristic ℚ (P false ∪ P true : Set (boundaryFaces p hp)) (-2) :=
    StandardMarking.euler_disjoint_union (roundedChart p hp n 1 false).open_source
      (roundedChart p hp n 1 true).open_source (roundedCharts_disjoint p hp n 1) (he false) (he true)
  exact StandardMarking.euler_of_cuff_complement a (threeCollars_source p hp n 1 _ _)
    (threeCuffs p hp n 1) (threeCollars_zero p hp n 1 _ _) (threeCollars_disjoint p hp n 1 _ _)
    ((roundedChart p hp n 1 false).open_source.union (roundedChart p hp n 1 true).open_source)
    (roundedCharts_complement_threeCuffs p hp n 1) hpants

/-- The embedded boundary face set in the original compact satellite bar has the same
Euler characteristic as its placement in the physical exterior. -/
theorem boundarySurface_range_euler (p : ℕ) (hp : Odd p) :
    HasEulerCharacteristic ℚ (range (boundarySurface p hp)) (-2) :=
  HasEulerCharacteristic.homeomorph ((physicalBar p hp).image (range (boundarySurface p hp))).symm
    (boundaryFaces_euler p hp)

end ExoticS4.KnotBar.Satellite.MarkedSatellite
