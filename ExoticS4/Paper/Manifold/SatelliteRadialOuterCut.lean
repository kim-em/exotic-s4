import ExoticS4.Paper.Manifold.SatelliteCutPantsModels
import ExoticS4.Paper.Manifold.SatelliteRadialAngle

/-!
# Rim and chord slopes on the physical cut pants

The reciprocal rim radius equals the chord slope at the directions whose
outer points lie on both the radius-two rim and the separating chord.
Every outer point retained in the cut pants has chord slope strictly less
than the reciprocal rim radius.
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883).
-/

open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite
namespace EndPantsAnnuli

open private slope_order from ExoticS4.Paper.Manifold.SatelliteEndPantsAnnuli

namespace RadialCollar

private theorem rim_chord_slope_order (b : Bool) (w : Circle) :
    (1 / rimRadius b w ≤ chord b w ↔ 1 / 4 ≤ facing b w) ∧
      (chord b w ≤ 1 / rimRadius b w ↔ facing b w ≤ 1 / 4) :=
  slope_order b w

/-- The reciprocal rim radius equals the chord slope exactly at the
chord-facing cutoff
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem rimSlope_eq_chord_iff (b : Bool) (w : Circle) :
    1 / rimRadius b w = chord b w ↔ facing b w = 1 / 4 := by
  obtain ⟨hl, hr⟩ := rim_chord_slope_order b w
  exact ⟨fun h ↦ le_antisymm (hr.mp h.ge) (hl.mp h.le),
    fun h ↦ le_antisymm (hl.mpr h.ge) (hr.mpr h.le)⟩

/-- The chord slope is strictly less than the reciprocal rim radius exactly
when the facing coordinate is strictly below one quarter
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem chord_lt_rimSlope_iff (b : Bool) (w : Circle) :
    chord b w < 1 / rimRadius b w ↔ facing b w < 1 / 4 := by
  rw [lt_iff_not_ge, (rim_chord_slope_order b w).1, not_le]

/-- The reciprocal rim radius equals the chord slope exactly when the physical
outer point lies on both the radius-two rim and the separating chord
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem rimSlope_eq_chord_iff_outer_on_rim_and_chord (b : Bool) (w : Circle) :
    1 / rimRadius b w = chord b w ↔
      ‖(halfAnnulus b (w, 1)).val.val‖ = 2 ∧
      (halfAnnulus b (w, 1)).val.val.re = 1 / 2 := by
  rw [rimSlope_eq_chord_iff, halfAnnulus_on_rim, halfAnnulus_on_chord]
  exact ⟨fun h ↦ ⟨h.le, h.ge⟩, fun h ↦ le_antisymm h.1 h.2⟩

end RadialCollar

namespace RadialAngle

/-- The angular slope functions agree exactly at the chord-facing cutoff
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem slopeA_eq_slopeB_iff_facing (b : Bool) (θ : ℝ) :
    slopeA b θ = slopeB b θ ↔ facing b (Circle.exp θ) = 1 / 4 := by
  simpa only [slopeA, rimRadius_exp, chord_exp] using
    RadialCollar.rimSlope_eq_chord_iff b (Circle.exp θ)

/-- The angular chord slope is strictly less than the angular rim slope
exactly on the strict rim side
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem slopeB_lt_slopeA_iff_facing (b : Bool) (θ : ℝ) :
    slopeB b θ < slopeA b θ ↔ facing b (Circle.exp θ) < 1 / 4 := by
  simpa only [slopeA, rimRadius_exp, chord_exp] using
    RadialCollar.chord_lt_rimSlope_iff b (Circle.exp θ)

end RadialAngle
end EndPantsAnnuli

namespace CutPants

open EndPantsAnnuli RadialCollar RadialAngle

/-- An outer point belongs to the physical cut side exactly when the rim slope
is strictly greater than the chord slope (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem polarSide_outer_mem_iff_chord_lt_rimSlope (b : Bool) (w : Circle) (t : I) :
    ((w, 1), t) ∈ polarSide b ↔ chord b w < 1 / rimRadius b w := by
  rw [chord_lt_rimSlope_iff]
  change (_ ∧ ((1 : I) = 1 → facing b w < 1 / 4) ∧ ¬((1 : I) = 0 ∧ t = mid)) ↔ _
  simp

/-- Given a retained outer point in the physical cut side and an angle representing its
direction, the angular rim and chord slopes are unequal
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem polarSide_outer_slope_ne (b : Bool) (x : polarSide b) (hr : x.val.1.2 = 1)
    (θ : ℝ) (hw : Circle.exp θ = x.val.1.1) :
    slopeA b θ ≠ slopeB b θ := by
  apply ne_of_gt
  rw [slopeB_lt_slopeA_iff_facing, hw]
  exact x.property.2.1 hr

/-- Given a direction where the reciprocal rim radius equals the chord slope, the
corresponding outer point is omitted from the physical cut side
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem polarSide_omits_tied_outer (b : Bool) (w : Circle) (t : I)
    (h : 1 / rimRadius b w = chord b w) :
    ((w, 1), t) ∉ polarSide b := by
  rw [polarSide_outer_mem_iff_chord_lt_rimSlope, h]
  exact lt_irrefl _

end CutPants
end ExoticS4.KnotBar.Satellite.MarkedSatellite
