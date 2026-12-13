import ExoticS4.Paper.Manifold.SatelliteCutPantsModels
import ExoticS4.Paper.Manifold.SatelliteRadialAngle

/-!
# Rim and chord slopes on the physical cut pants

The slope switch occurs at the simultaneous rim and chord endpoints. Every
outer point retained in the cut pants is on the strict rim side of this switch
(X l.652–656, 864–883).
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

/-- The two physical slopes tie exactly at the chord-facing cutoff
(X l.652–656, 864–883). -/
theorem rimSlope_eq_chord_iff (b : Bool) (w : Circle) :
    1 / rimRadius b w = chord b w ↔ facing b w = 1 / 4 := by
  obtain ⟨hl, hr⟩ := rim_chord_slope_order b w
  exact ⟨fun h ↦ le_antisymm (hr.mp h.ge) (hl.mp h.le),
    fun h ↦ le_antisymm (hl.mpr h.ge) (hr.mpr h.le)⟩

/-- The rim slope strictly dominates the chord slope on the other side of the
angular cutoff (X l.652–656, 864–883). -/
theorem chord_lt_rimSlope_iff (b : Bool) (w : Circle) :
    chord b w < 1 / rimRadius b w ↔ facing b w < 1 / 4 := by
  rw [lt_iff_not_ge, (rim_chord_slope_order b w).1, not_le]

/-- At a tied direction the physical outer point is simultaneously on the
radius-two rim and the separating chord, and conversely (X l.652–656, 864–883). -/
theorem rimSlope_eq_chord_iff_outer_on_rim_and_chord (b : Bool) (w : Circle) :
    1 / rimRadius b w = chord b w ↔
      ‖(halfAnnulus b (w, 1)).val.val‖ = 2 ∧
      (halfAnnulus b (w, 1)).val.val.re = 1 / 2 := by
  rw [rimSlope_eq_chord_iff, halfAnnulus_on_rim, halfAnnulus_on_chord]
  exact ⟨fun h ↦ ⟨h.le, h.ge⟩, fun h ↦ le_antisymm h.1 h.2⟩

end RadialCollar

namespace RadialAngle

/-- The exact angular slopes agree at the chord-facing cutoff
(X l.652–656, 864–883). -/
theorem slopeA_eq_slopeB_iff_facing (b : Bool) (θ : ℝ) :
    slopeA b θ = slopeB b θ ↔ facing b (Circle.exp θ) = 1 / 4 := by
  simpa only [slopeA, rimRadius_exp, chord_exp] using
    RadialCollar.rimSlope_eq_chord_iff b (Circle.exp θ)

/-- The strict rim side is exactly the angular domain of strict rim-slope dominance
(X l.652–656, 864–883). -/
theorem slopeB_lt_slopeA_iff_facing (b : Bool) (θ : ℝ) :
    slopeB b θ < slopeA b θ ↔ facing b (Circle.exp θ) < 1 / 4 := by
  simpa only [slopeA, rimRadius_exp, chord_exp] using
    RadialCollar.chord_lt_rimSlope_iff b (Circle.exp θ)

end RadialAngle
end EndPantsAnnuli

namespace CutPants

open EndPantsAnnuli RadialCollar RadialAngle

/-- An outer point belongs to the physical cut side exactly when the rim slope
strictly dominates the chord slope (X l.652–656, 864–883). -/
theorem polarSide_outer_mem_iff_chord_lt_rimSlope (b : Bool) (w : Circle) (t : I) :
    ((w, 1), t) ∈ polarSide b ↔ chord b w < 1 / rimRadius b w := by
  rw [chord_lt_rimSlope_iff]
  change (_ ∧ ((1 : I) = 1 → facing b w < 1 / 4) ∧ ¬((1 : I) = 0 ∧ t = mid)) ↔ _
  simp

/-- At any retained outer point the two exact angular slopes are unequal
(X l.652–656, 864–883). -/
theorem polarSide_outer_slope_ne (b : Bool) (x : polarSide b) (hr : x.val.1.2 = 1)
    (θ : ℝ) (hw : Circle.exp θ = x.val.1.1) :
    slopeA b θ ≠ slopeB b θ := by
  apply ne_of_gt
  rw [slopeB_lt_slopeA_iff_facing, hw]
  exact x.property.2.1 hr

/-- The simultaneous rim and chord endpoints are omitted from the physical cut
side (X l.652–656, 864–883). -/
theorem polarSide_omits_tied_outer (b : Bool) (w : Circle) (t : I)
    (h : 1 / rimRadius b w = chord b w) :
    ((w, 1), t) ∉ polarSide b := by
  rw [polarSide_outer_mem_iff_chord_lt_rimSlope, h]
  exact lt_irrefl _

end CutPants
end ExoticS4.KnotBar.Satellite.MarkedSatellite
