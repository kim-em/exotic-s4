import ExoticS4.Paper.Manifold.PolygonCap
import Mathlib.Topology.Subpath

/-!
# Reading a normal-circle segment in a polygon sector

A segment of the positive disk meridian that stays in a sector chart lifts
to the exterior through the inverse sector coordinates. If that chart is
one of the compatible charts of the marked cap collar, the lifted segment
is exactly the subpath of the exterior meridian (X l.692–711, 844–855).
-/

set_option autoImplicit false

noncomputable section

open scoped unitInterval

namespace ExoticS4.KnotBar.PolygonCap

variable {W : Type} [TopologicalSpace W]

/-- Pull a segment of the positive normal circle back through its sector chart. -/
def sectorMeridianArc (e : OpenPartialHomeomorph W Cap) (p : Cap) (s t : I)
    (h : ∀ u, (meridian p).subpath s t u ∈ e.target) :
    Path (e.symm (meridian p s)) (e.symm (meridian p t)) :=
  pathOn ((meridian p).subpath s t) e.continuousOn_symm h

/-- The lifted segment stays in the exterior sector. -/
theorem sectorMeridianArc_mem_source (e : OpenPartialHomeomorph W Cap) (p : Cap) (s t : I)
    (h : ∀ u, (meridian p).subpath s t u ∈ e.target) (u : I) :
    sectorMeridianArc e p s t h u ∈ e.source := by
  rw [sectorMeridianArc, pathOn_apply]
  exact e.map_target (h u)

/-- Reading the lifted segment in its sector chart recovers the normal circle
segment pointwise. -/
theorem sectorMeridianArc_apply_chart (e : OpenPartialHomeomorph W Cap) (p : Cap) (s t : I)
    (h : ∀ u, (meridian p).subpath s t u ∈ e.target) (u : I) :
    e (sectorMeridianArc e p s t h u) = (meridian p).subpath s t u := by
  rw [sectorMeridianArc, pathOn_apply]
  exact e.right_inv (h u)

/-- An exterior meridian segment contained in a compatible cap sector is the
inverse image of the corresponding normal arc under that sector chart. -/
theorem exteriorMeridian_subpath_eq_sector (C : Collar W) (e : OpenPartialHomeomorph W Cap)
    (hagree : ∀ z ∈ e.target, C.chart.symm z = e.symm z)
    (p : Cap) (hp : p ∈ annulus) (s t : I)
    (h : ∀ u, (meridian p).subpath s t u ∈ e.target) :
    (exteriorMeridian C p hp).subpath s t =
      (sectorMeridianArc e p s t h).cast
        (hagree (meridian p s) (by simpa only [Path.source] using h 0))
        (hagree (meridian p t) (by simpa only [Path.target] using h 1)) := by
  apply Path.ext
  funext u
  change C.chart.symm ((meridian p).subpath s t u) = e.symm ((meridian p).subpath s t u)
  exact hagree _ (h u)

end ExoticS4.KnotBar.PolygonCap
