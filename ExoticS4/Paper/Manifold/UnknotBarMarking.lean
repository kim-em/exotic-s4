/-
The external marking distinguishes the two uses of an unknot handlebody.
-/
import ExoticS4.Paper.Manifold.SatelliteBarGroups
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# The external marking of the unknot handlebody

The external circle of the product bar follows the boundary of the punctured torus
(X l.624–632). Its word in the free basis given by the two cutting curves (X l.720–721)
is the boundary commutator, up to conjugation and inversion. The external marking of
the knot bar instead has the word `[a, λ]` (X l.868–884), which specializes to the
identity for `K(1)` (X l.959–963). Thus one cannot use an unmarked handlebody
comparison to identify these external circles.
-/

namespace ExoticS4.KnotBar

open Satellite
open scoped commutatorElement

/-- The external cuff word of the punctured-torus product bar. -/
def productBarExternal : FreeGroup (Fin 2) :=
  ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆

theorem productBarExternal_ne_one : productBarExternal ≠ 1 := by
  intro h
  have hab := commutatorElement_eq_one_iff_commute.mp h
  exact (by decide : (0 : Fin 2) ≠ 1) (FreeGroup.eq_of_commute_of_of hab)

@[simp]
theorem satelliteExternal_one : satelliteExternal 1 = 1 := by
  have hlongitude : satelliteLongitude 1 = 1 := satelliteOneEquiv.injective (by simp)
  simp [satelliteExternal, satelliteBarLongitude, hlongitude]

/-- No group identification can carry the external product-bar word to the external
word of the knot bar for `K(1)`, even before the self-circle markings are imposed. -/
theorem productBarExternal_ne_satelliteExternal_one
    (e : FreeGroup (Fin 2) ≃* SatelliteBarGroup 1) :
    e productBarExternal ≠ satelliteExternal 1 := by
  rw [satelliteExternal_one, ← map_one e]
  exact fun h ↦ productBarExternal_ne_one (e.injective h)

end ExoticS4.KnotBar
