import ExoticS4.Paper.Manifold.PolygonThreeTwoFive
import ExoticS4.Paper.Manifold.PolygonStripRadius

/-!
# The radial parameters agree on the four overlaps of polygon 3

At each endpoint of an interface and throughout its bar overlap, the
puncture modulus used by the smooth native strip parameter equals
`exp (-s)`. For bar 45 the cutoff is chosen uniformly for both phases
and both legs of the external cuff (X l.658–669 and 692–711).
-/

set_option autoImplicit false

noncomputable section

open Set
open scoped unitInterval

namespace ExoticS4.KnotBar.PolygonThree

open BarPantsCollar PolygonCap ProductBar

private theorem exp_neg_lt_quarter {s : ℝ} (hs : 4 < s) : Real.exp (-s) < 1 / 4 := by
  rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos _) (by norm_num)]
  exact (by norm_num : (4 : ℝ) < 8).trans (eight_lt_exp (by linarith))

/-- At 2|4 the self-strip interpolation in bar 12 gives exactly the
interface parameter on its seam-2 overlap (X Figure 3). -/
theorem selfStripRadius_slotTwoFour (H : KnotBarPiece)
    (u : Torus) (s : ℝ) (hs : 4 < s) (t : I) (p : Domain)
    (he : truncatedSlotTwoFourPoint u s hs t = seamTwoCollar p) :
    ∃ q : Circle × ℝ, H.space.boundary.cuffCollar 1 (q) =
      (H.space.boundary.pantsChart 1).symm p.2.1 ∧
      H.space.boundary.selfStripRadius 1 (q, p.2.2) = Real.exp (-s) := by
  obtain ⟨hr, hh⟩ := truncatedSlotTwoFourPoint_seamTwo_height u s hs t.property.2 he
  obtain ⟨q, hq, _, hqr⟩ := H.space.boundary.selfStripRadius_of_pants_zero 1 p.2.1.property
    (hr ▸ exp_neg_lt_quarter hs) p.2.2 (hr ▸ Real.exp_le_exp.mpr (neg_le_neg hh))
  exact ⟨q, hq, hqr.trans hr⟩

/-- At 2|5 the same self-strip interpolation gives exactly the
interface parameter on its seam-2 overlap (X Figure 3). -/
theorem selfStripRadius_slotTwoFive (H : KnotBarPiece)
    (u : Torus) (s : ℝ) (hs : 4 < s) (t : I) (p : Domain)
    (he : truncatedSlotTwoFivePoint u s hs t = seamTwoCollar p) :
    ∃ q : Circle × ℝ, H.space.boundary.cuffCollar 1 q =
      (H.space.boundary.pantsChart 1).symm p.2.1 ∧
      H.space.boundary.selfStripRadius 1 (q, p.2.2) = Real.exp (-s) := by
  obtain ⟨hr, hh⟩ := truncatedSlotTwoFivePoint_seamTwo_height u s hs t.property.2 he
  obtain ⟨q, hq, _, hqr⟩ := H.space.boundary.selfStripRadius_of_pants_one 1 p.2.1.property
    (hr ▸ exp_neg_lt_quarter hs) p.2.2 (hr ▸ Real.exp_le_exp.mpr (neg_le_neg hh))
  exact ⟨q, hq, hqr.trans hr⟩

local notation "M₄₅" => roundedProductBarPiece.space.boundary

/-- One positive cutoff suffices for both overlaps with the external
strip of the actual rounded product bar 45 (X Figure 3). -/
theorem exists_externalStripRadius_slotTwoFour_and_slotTwoFive :
    ∃ S : ℝ, 4 ≤ S ∧
    (∀ (u : Torus) (s : ℝ) (hs : 4 < s), S < s → ∀ (t : I) (p : Domain),
      truncatedSlotTwoFourPoint u s hs t = seamFourCollar (barFortyFiveReverse p) →
      ∃ q : Circle × ℝ, (M₄₅).cuffCollar 2 q = ((M₄₅).pantsChart 0).symm p.2.1 ∧
        (M₄₅).externalStripRadius (q, p.2.2) = Real.exp (-s)) ∧
    (∀ (u : Torus) (s : ℝ) (hs : 4 < s), S < s → ∀ (t : I) (p : Domain),
      truncatedSlotTwoFivePoint u s hs t = seamFiveCollar p →
      ∃ q : Circle × ℝ, (M₄₅).cuffCollar 2 q = ((M₄₅).pantsChart 1).symm p.2.1 ∧
        (M₄₅).externalStripRadius (q, p.2.2) = Real.exp (-s)) := by
  obtain ⟨R₀, hR₀⟩ := (M₄₅).exists_externalCollar_norm_bound 0
  obtain ⟨R₁, hR₁⟩ := (M₄₅).exists_externalCollar_norm_bound 1
  refine ⟨max 4 (max R₀ R₁ + 4), le_max_left _ _, ?_, ?_⟩
  · intro u s hs hs' t p he
    obtain ⟨hr, hh⟩ := truncatedSlotTwoFourPoint_seamFour_height u s hs t.property.1 he
    change ‖star (p.2.1 : ℂ)‖ = Real.exp s - 2 at hr
    rw [norm_star] at hr
    have hge : R₀ ≤ ‖(p.2.1 : ℂ)‖ := by
      rw [hr]
      linarith [Real.add_one_le_exp s, le_max_left R₀ R₁,
        le_max_right 4 (max R₀ R₁ + 4)]
    have hrad : (‖(p.2.1 : ℂ)‖ + 2)⁻¹ = Real.exp (-s) := by
      rw [hr, sub_add_cancel, Real.exp_neg]
    obtain ⟨q, hq, hqr⟩ := (M₄₅).externalStripRadius_of_pants_zero p.2.1.property
      (hR₀ p.2.1.property hge) p.2.2 (hrad ▸ Real.exp_le_exp.mpr (neg_le_neg hh))
    exact ⟨q, hq, hqr.trans hrad⟩
  · intro u s hs hs' t p he
    obtain ⟨hr, hh⟩ := truncatedSlotTwoFivePoint_seamFive_height u s hs t.property.1 he
    change ‖seamFiveFiberMap (p.2.1 : ℂ)‖ = Real.exp s at hr
    have hb := norm_sub_norm_le (seamFiveFiberMap (p.2.1 : ℂ)) (2 : ℂ)
    have hn : ‖seamFiveFiberMap (p.2.1 : ℂ) - 2‖ = ‖(p.2.1 : ℂ)‖ + 2 := by
      simp [seamFiveFiberMap, norm_outerFiberMap p.2.1.property.1]
    rw [hr, hn, show ‖(2 : ℂ)‖ = 2 by norm_num] at hb
    have hge : R₁ ≤ ‖(p.2.1 : ℂ)‖ := by
      linarith [Real.add_one_le_exp s, le_max_right R₀ R₁,
        le_max_right 4 (max R₀ R₁ + 4)]
    have hrad : ‖seamFiveFiberMap (p.2.1 : ℂ)‖⁻¹ = Real.exp (-s) := by
      rw [hr, Real.exp_neg]
    obtain ⟨q, hq, hqr⟩ := (M₄₅).externalStripRadius_of_pants_one p.2.1.property
      (hR₁ p.2.1.property hge) p.2.2 (hrad ▸ Real.exp_le_exp.mpr (neg_le_neg hh))
    exact ⟨q, hq, hqr.trans hrad⟩

end ExoticS4.KnotBar.PolygonThree
