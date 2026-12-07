import ExoticS4.Paper.Manifold.SatelliteBandDisk
import ExoticS4.Paper.Manifold.SatelliteBoundarySurface

/-!
# Boundary of the satellite band co-core

For every normal parameter the band rectangle meets the embedded boundary
surface of the compact satellite bar in its four edges (X l.861–867, 1445–1450).
The horizontal edges lie on the end pants and the vertical edges lie on the
two distinct inner cuffs.
-/

open Set
open scoped unitInterval

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk

variable (p : ℕ) (hp : Odd p)

/-- At any normal parameter, precisely the four sides of the band rectangle meet the
embedded boundary surface of the compact bar. -/
theorem thickening_mem_boundarySurface_iff (u t : I) (y : Normal) :
    thickening p hp (u, t, y) ∈ range (boundarySurface p hp) ↔
      t = 0 ∨ t = 1 ∨ u = 0 ∨ u = 1 := by
  rw [boundarySurface_range]
  have he : thickening p hp (u, t, y) ∉ range (outsideAnnulus p hp) := by
    rintro ⟨a, ha⟩
    exact disjoint_range_iff.mp (thickening_disjoint_exterior p hp) _ _ ha.symm
  rw [mem_union, or_iff_left he]
  change fromPants p hp (pantsBlock (u, t, y)) ∈ fromPants p hp '' retainedFaces ↔ _
  rw [(fromPants_closed p hp).injective.mem_set_image]
  change (t = 0 ∨ t = 1 ∨ ‖arc u y‖ = _ ∨ ‖arc u y - 1‖ = _) ↔ _
  rw [(arc_inner_walls u y).1, (arc_inner_walls u y).2]

/-- In particular the actual central co-core has exactly its boundary square on the surface. -/
theorem coCore_mem_boundarySurface_iff (u t : I) :
    coCore p hp (u, t) ∈ range (boundarySurface p hp) ↔
      t = 0 ∨ t = 1 ∨ u = 0 ∨ u = 1 :=
  thickening_mem_boundarySurface_iff p hp u t ⟨0, by constructor <;> norm_num⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk
