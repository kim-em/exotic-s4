import ExoticS4.Paper.Manifold.SatelliteOrientedTube

/-!
# Smooth solid-torus neighborhoods of the four-plat components

The positive meridian convention selects the orientation of the normal disc
in the ambient sphere chart. The compact exterior uses the half-radius tubes.
-/

open TauCeti Manifold Set Topology Metric Complex
open scoped Manifold ContDiff

noncomputable section
namespace ExoticS4.KnotBar.Satellite.FourPlat

attribute [local instance] finrank_euclideanSpace_fin_succ_fact finrank_real_complex_fact'

/-- Disjoint solid-torus neighborhoods of the oriented components. -/
def tubes :=
  NormalFraming.exists_fourPlat_orientedSmoothTubes.choose

/-- Each parametrization carries the named core and the closed tubes are disjoint. -/
theorem tubes_isNeighborhood : IsSolidTorusLinkNeighborhood (fun i ↦ link i) tubes :=
  NormalFraming.exists_fourPlat_orientedSmoothTubes.choose_spec.1

/-- The normal discs give positive meridians for the fixed core orientations. -/
theorem tubes_oriented (i : Fin 2) : IsOrientationPreservingAtCore (tubes i) ambientOrientation :=
  (NormalFraming.exists_fourPlat_orientedSmoothTubes.choose_spec.2 i).1

/-- The selected four-plat tori extend to smooth ambient charts of larger normal discs. -/
theorem tubes_smooth (i : Fin 2) : NormalFraming.SmoothParametrization (tubes i) :=
  (NormalFraming.exists_fourPlat_orientedSmoothTubes.choose_spec.2 i).2

/-- The compact link exterior before gluing the companion (X l.947–961), with half-radius
tubes so that the boundary tori have actual two-sided collars. -/
abbrev Exterior := ↥(linkExterior fun i ↦ tubes i ∘ SolidTorus.halve)

instance : CompactSpace Exterior :=
  isCompact_iff_compactSpace.mp tubes_isNeighborhood.comp_halve.isCompact_linkExterior

instance : ChartedSpace (EuclideanHalfSpace 3) Exterior := tubes_isNeighborhood.exteriorChartedSpace

/-- The two tori forming the manifold boundary are labeled by `D(0)` and `J`. -/
def boundaryTori : (Σ _ : Fin 2, Circle × Circle) ≃ₜ (𝓡∂ 3).boundary Exterior :=
  tubes_isNeighborhood.boundaryHomeomorph

end ExoticS4.KnotBar.Satellite.FourPlat
