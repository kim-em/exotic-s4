import ExoticS4.Paper.Manifold.PolygonThreeOuterSlot
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Positive-height truncation of the 2|4 interface

The truncation meets each bar collar at native height `s`. In the middle
of the slot the outward coordinate interpolates between the two logarithmic
puncture depths (X l.658–669 and Figure 3).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar.PolygonThree

open BarPantsCollar PolygonCap

private theorem eight_lt_exp {s : ℝ} (hs : 3 < s) : 8 < Real.exp s := by
  calc
    8 = (2 : ℝ) ^ 3 := by norm_num
    _ < Real.exp 1 ^ 3 := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by decide)
    _ = Real.exp (3 : ℝ) := by rw [← Real.exp_natCast_mul]; norm_num
    _ < Real.exp s := Real.exp_lt_exp.mpr hs

/-- The seam-4 pants parameter at reciprocal stationary fiber modulus `exp (-s)`
(X l.658–669 and Figure 3). -/
def truncationSeamFour (u : Torus) (s : ℝ) (hs : 4 < s) : Domain :=
  (u.2, ⟨((Real.exp s - 2 : ℝ) : ℂ) * ↑(u.1⁻¹), by
    have he := eight_lt_exp (by linarith only [hs] : 3 < s)
    have hnorm : ‖((Real.exp s - 2 : ℝ) : ℂ) * ↑(u.1⁻¹)‖ = Real.exp s - 2 := by
      simp only [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (by linarith : 0 ≤ Real.exp s - 2)]
    constructor <;> intro h <;> rw [h] at hnorm <;> simp at hnorm <;> linarith⟩, s)

theorem truncationSeamFour_norm (u : Torus) (s : ℝ) (hs : 4 < s) :
    ‖((truncationSeamFour u s hs).2.1 : ℂ)‖ = Real.exp s - 2 := by
  have h := eight_lt_exp (by linarith only [hs] : 3 < s)
  simp only [truncationSeamFour, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (by linarith : 0 ≤ Real.exp s - 2)]

/-- The seam-2 pants parameter at base modulus `exp (-s)`
(X l.658–669 and Figure 3). -/
def truncationSeamTwo (u : Torus) (s : ℝ) (hs : 4 < s) : Domain :=
  (u.1, ⟨(Real.exp (-s) : ℂ) * ↑u.2, by
    have hnorm : ‖(Real.exp (-s) : ℂ) * ↑u.2‖ = Real.exp (-s) := by
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Circle.norm_coe, mul_one]
    constructor
    · exact norm_pos_iff.mp (hnorm.symm ▸ Real.exp_pos _)
    · intro h
      rw [h, norm_one] at hnorm
      exact (Real.exp_lt_one_iff.mpr (by linarith : -s < 0)).ne' hnorm⟩, s)

@[simp] theorem truncationSeamTwo_norm (u : Torus) (s : ℝ) (hs : 4 < s) :
    ‖((truncationSeamTwo u s hs).2.1 : ℂ)‖ = Real.exp (-s) := by
  simp only [truncationSeamTwo, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Circle.norm_coe, mul_one]

private theorem seamFour_taper_lt_reciprocal (p : Domain) (hp : 6 < ‖(p.2.1 : ℂ)‖) :
    baseSeamRadius p.2.1 p.2.2 < (‖(p.2.1 : ℂ)‖ + 2)⁻¹ := by
  have hpos : 0 < ‖(p.2.1 : ℂ)‖ := by linarith
  have ht : pantsTaper p.2.1 ≤ 1 / ‖(p.2.1 : ℂ)‖ ^ 2 :=
    (le_div_iff₀ (pow_pos hpos 2)).mpr (pantsTaper_mul_norm_sq_le_one _)
  refine (baseSeamRadius_lt_bound p.2.1.property p.2.2).trans_le ?_
  calc
    _ ≤ (1 / 64 : ℝ) * (1 / ‖(p.2.1 : ℂ)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left ht (by norm_num)
    _ ≤ _ := by
      rw [← div_eq_mul_one_div, ← one_div]
      exact (div_le_div_iff₀ (pow_pos hpos 2) (by positivity)).mpr
        (by nlinarith [mul_nonneg (show 0 ≤ ‖(p.2.1 : ℂ)‖ - 6 by linarith) hpos.le])

private theorem seamTwo_taper_mul_exp_lt (p : Domain) (hp : ‖(p.2.1 : ℂ)‖ < 1 / 4) :
    Real.exp 1 * fiberSeamRadius p.2.1 p.2.2 < ‖(p.2.1 : ℂ)‖ := by
  have hr := fiberSeamRadius_pos p.2.1.property p.2.2
  have hnorm := norm_pos_iff.mpr p.2.1.property.1
  calc
    _ < 3 * fiberSeamRadius p.2.1 p.2.2 :=
      mul_lt_mul_of_pos_right Real.exp_one_lt_three hr
    _ < 3 * ((1 / 16) * ‖(p.2.1 : ℂ)‖ ^ 2) :=
      mul_lt_mul_of_pos_left ((fiberSeamRadius_lt_bound p.2.1.property p.2.2).trans_le
        (mul_le_mul_of_nonneg_left (pantsTaper_le_norm_sq _) (by norm_num))) (by norm_num)
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hp.le) hnorm.le]

private def logarithmicShift (v : ℝ) : ℝ :=
  v * Real.smoothTransition v

private theorem logarithmicShift_of_nonpos {v : ℝ} (hv : v ≤ 0) :
    logarithmicShift v = 0 := by simp [logarithmicShift, Real.smoothTransition.zero_of_nonpos hv]

private theorem logarithmicShift_of_one_le {v : ℝ} (hv : 1 ≤ v) :
    logarithmicShift v = v := by simp [logarithmicShift, Real.smoothTransition.one_of_one_le hv]

private theorem logarithmicShift_nonneg (v : ℝ) : 0 ≤ logarithmicShift v := by
  rcases le_total v 0 with hv | hv
  · exact (logarithmicShift_of_nonpos hv).ge
  · exact mul_nonneg hv (Real.smoothTransition.nonneg v)

private theorem sub_logarithmicShift_le_one (v : ℝ) : v - logarithmicShift v ≤ 1 := by
  rcases le_total 1 v with hv | hv
  · rw [logarithmicShift_of_one_le hv, sub_self]
    norm_num
  · linarith [logarithmicShift_nonneg v]

/-- Polar coordinates with outward logarithmic depth and the logarithm
of the ratio of the second modulus to the first (X l.658–669 and Figure 3). -/
def truncatedPolar (u : Torus) (s v : ℝ) : ℂ × ℂ :=
  ((Real.exp (-s - logarithmicShift v) : ℂ) * ↑u.1,
    (Real.exp (-s - logarithmicShift v + v) : ℂ) * ↑u.2)

theorem truncatedPolar_norm_fst (u : Torus) (s v : ℝ) :
    ‖(truncatedPolar u s v).1‖ = Real.exp (-s - logarithmicShift v) := by
  simp only [truncatedPolar, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Circle.norm_coe, mul_one]

theorem truncatedPolar_norm_snd (u : Torus) (s v : ℝ) :
    ‖(truncatedPolar u s v).2‖ = Real.exp (-s - logarithmicShift v + v) := by
  simp only [truncatedPolar, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Circle.norm_coe, mul_one]

theorem truncatedPolar_mem_target (u : Torus) {s : ℝ} (hs : 4 < s) (v : ℝ) :
    truncatedPolar u s v ∈ slotTwoFourChart.target := by
  have he : Real.exp (-s + 1) < 1 / 8 := by
    rw [show -s + 1 = -(s - 1) by ring, Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr (eight_lt_exp (by linarith only [hs]))
  rw [slotTwoFourChart_target]
  change (0 < ‖(truncatedPolar u s v).1‖ ∧ ‖(truncatedPolar u s v).1‖ < 1 / 8) ∧
    (0 < ‖(truncatedPolar u s v).2 - 0‖ ∧ ‖(truncatedPolar u s v).2 - 0‖ < 1 / 4)
  rw [sub_zero, truncatedPolar_norm_fst, truncatedPolar_norm_snd]
  exact ⟨⟨Real.exp_pos _,
      (Real.exp_le_exp.mpr (by linarith [logarithmicShift_nonneg v])).trans_lt he⟩,
    Real.exp_pos _, (Real.exp_le_exp.mpr (by linarith [sub_logarithmicShift_le_one v])).trans_lt
      (he.trans (by norm_num))⟩

/-- The transverse logarithmic coordinate of the seam-4 endpoint
of the truncation (X Figure 3). -/
def truncationFourLogRatio (u : Torus) (s : ℝ) (hs : 4 < s) : ℝ :=
  Real.log (baseSeamRadius (truncationSeamFour u s hs).2.1 s) + s

/-- The transverse logarithmic coordinate of the seam-2 endpoint
of the truncation (X Figure 3). -/
def truncationTwoLogRatio (u : Torus) (s : ℝ) (hs : 4 < s) : ℝ :=
  -s - Real.log (fiberSeamRadius (truncationSeamTwo u s hs).2.1 s)

theorem truncationFourLogRatio_neg (u : Torus) (s : ℝ) (hs : 4 < s) :
    truncationFourLogRatio u s hs < 0 := by
  let p := truncationSeamFour u s hs
  have hnorm : ‖(p.2.1 : ℂ)‖ + 2 = Real.exp s := by rw [truncationSeamFour_norm]; ring
  have hr := seamFour_taper_lt_reciprocal p (by linarith [eight_lt_exp (by linarith : 3 < s)])
  change Real.log (baseSeamRadius p.2.1 s) + s < 0
  change baseSeamRadius p.2.1 s < (‖(p.2.1 : ℂ)‖ + 2)⁻¹ at hr
  rw [hnorm, ← Real.exp_neg] at hr
  linarith [Real.log_lt_iff_lt_exp (baseSeamRadius_pos p.2.1.property s) |>.mpr hr]

theorem one_lt_truncationTwoLogRatio (u : Torus) (s : ℝ) (hs : 4 < s) :
    1 < truncationTwoLogRatio u s hs := by
  let p := truncationSeamTwo u s hs
  have hb : Real.exp (-s) < 1 / 4 := by
    rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos _) (by norm_num)]
    linarith [eight_lt_exp (by linarith : 3 < s)]
  have hr := seamTwo_taper_mul_exp_lt p (by simpa only [p, truncationSeamTwo_norm] using hb)
  rw [truncationSeamTwo_norm] at hr
  change Real.exp 1 * fiberSeamRadius p.2.1 s < Real.exp (-s) at hr
  have hl : fiberSeamRadius p.2.1 s < Real.exp (-s) / Real.exp 1 :=
    (lt_div_iff₀ (Real.exp_pos 1)).mpr (by simpa only [mul_comm] using hr)
  rw [← Real.exp_sub] at hl
  change 1 < -s - Real.log (fiberSeamRadius p.2.1 s)
  linarith [Real.log_lt_iff_lt_exp (fiberSeamRadius_pos p.2.1.property s) |>.mpr hl]

/-- In the outer slot, the truncation meets the seam-4 collar with its
original phases at native height s (X Figure 3). -/
theorem truncatedPolar_at_seamFour (u : Torus) (s : ℝ) (hs : 4 < s) :
    truncatedPolar u s (truncationFourLogRatio u s hs) =
      slotTwoFourChart (seamFourCollar (truncationSeamFour u s hs)) := by
  let p := truncationSeamFour u s hs
  have hn : 6 < ‖(p.2.1 : ℂ)‖ := by
    rw [truncationSeamFour_norm]
    linarith [eight_lt_exp (by linarith : 3 < s)]
  have h : 0 < Real.exp s - 2 := by rw [← truncationSeamFour_norm u s hs]; linarith
  have ho : outerFiberMap p.2.1 = (Real.exp s : ℂ) * ↑(u.1⁻¹) := by
    rw [outerFiberMap, truncationSeamFour_norm]
    change ((1 + 2 / (Real.exp s - 2) : ℝ) : ℂ) *
      (((Real.exp s - 2 : ℝ) : ℂ) * ↑(u.1⁻¹)) = (Real.exp s : ℂ) * ↑(u.1⁻¹)
    rw [← mul_assoc]
    congr 1
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp [h.ne']; ring
  rw [(slotTwoFourChart_seamFour p hn).2, truncatedPolar,
    logarithmicShift_of_nonpos (truncationFourLogRatio_neg u s hs).le]
  dsimp only [truncationFourLogRatio]
  change ((Real.exp (-s - 0) : ℂ) * ↑u.1,
      (Real.exp (-s - 0 + (Real.log (baseSeamRadius p.2.1 s) + s)) : ℂ) * ↑u.2) =
    ((outerFiberMap p.2.1)⁻¹, (baseSeamRadius p.2.1 s : ℂ) * ↑u.2 - 0)
  rw [ho, sub_zero, sub_zero, mul_inv, Circle.coe_inv, inv_inv,
    Real.exp_neg, Complex.ofReal_inv,
    show -s + (Real.log (baseSeamRadius p.2.1 s) + s) =
      Real.log (baseSeamRadius p.2.1 s) by ring,
    Real.exp_log (baseSeamRadius_pos p.2.1.property s)]

/-- In the outer slot, the truncation meets the seam-2 collar with its
original phases at native height s (X Figure 3). -/
theorem truncatedPolar_at_seamTwo (u : Torus) (s : ℝ) (hs : 4 < s) :
    truncatedPolar u s (truncationTwoLogRatio u s hs) =
      slotTwoFourChart (seamTwoCollar (truncationSeamTwo u s hs)) := by
  let p := truncationSeamTwo u s hs
  have hb : ‖(p.2.1 : ℂ)‖ < 1 / 4 := by
    rw [truncationSeamTwo_norm, Real.exp_neg, one_div,
      inv_lt_inv₀ (Real.exp_pos _) (by norm_num)]
    linarith [eight_lt_exp (by linarith : 3 < s)]
  rw [slotTwoFourChart_seamTwo p hb, truncatedPolar,
    logarithmicShift_of_one_le (one_lt_truncationTwoLogRatio u s hs).le]
  change ((Real.exp (-s - (-s - Real.log (fiberSeamRadius p.2.1 s))) : ℂ) * ↑u.1,
      (Real.exp (-s - truncationTwoLogRatio u s hs + truncationTwoLogRatio u s hs) : ℂ) * ↑u.2) =
    ((fiberSeamRadius p.2.1 s : ℂ) * ↑u.1, (Real.exp (-s) : ℂ) * ↑u.2)
  rw [sub_add_cancel, show -s - (-s - Real.log (fiberSeamRadius p.2.1 s)) =
    Real.log (fiberSeamRadius p.2.1 s) by ring, Real.exp_log (fiberSeamRadius_pos p.2.1.property s)]

private def truncationLogRatio (u : Torus) (s : ℝ) (hs : 4 < s) (t : ℝ) : ℝ :=
  truncationFourLogRatio u s hs + (truncationTwoLogRatio u s hs - truncationFourLogRatio u s hs) * t

/-- The truncated transverse parametrization crosses 2|4 from seam 4 to
seam 2 at outward height s (X l.658–669 and Figure 3). -/
def truncatedSlotTwoFourPoint (u : Torus) (s : ℝ) (hs : 4 < s) (t : ℝ) : OSpace :=
  slotTwoFourChart.symm (truncatedPolar u s (truncationLogRatio u s hs t))

theorem truncatedSlotTwoFourPoint_zero (u : Torus) (s : ℝ) (hs : 4 < s) :
    truncatedSlotTwoFourPoint u s hs 0 = seamFourCollar (truncationSeamFour u s hs) := by
  let p := truncationSeamFour u s hs
  let q := truncatedPolar u s (truncationFourLogRatio u s hs)
  have hq := truncatedPolar_mem_target u hs (truncationFourLogRatio u s hs)
  have hn : 6 < ‖(p.2.1 : ℂ)‖ := by
    rw [truncationSeamFour_norm]
    linarith [eight_lt_exp (by linarith : 3 < s)]
  change slotTwoFourChart.symm
    (truncatedPolar u s (truncationFourLogRatio u s hs + _ * 0)) = _
  rw [mul_zero, add_zero]
  change slotTwoFourChart.symm q = _
  rw [slotTwoFourChart_symm_eq_seamFour q (slotTwoFourChart_target ▸ hq)]
  have he : q = outerSlotMap 0 (seamFourCoord p) :=
    (truncatedPolar_at_seamFour u s hs).trans (slotTwoFourChart_seamFour p hn).2
  rw [he]
  change seamFourChart.symm (outerSlotMap 0 (outerSlotMap 0 (seamFourCoord p))) =
    seamFourChart.symm (seamFourParam p)
  simp only [seamFourParam_apply, outerSlotMap, inv_inv, sub_zero, Prod.mk.eta]

theorem truncatedSlotTwoFourPoint_one (u : Torus) (s : ℝ) (hs : 4 < s) :
    truncatedSlotTwoFourPoint u s hs 1 = seamTwoCollar (truncationSeamTwo u s hs) := by
  let p := truncationSeamTwo u s hs
  let q := truncatedPolar u s (truncationTwoLogRatio u s hs)
  have hq := truncatedPolar_mem_target u hs (truncationTwoLogRatio u s hs)
  have hn : ‖(p.2.1 : ℂ)‖ < 1 / 4 := by
    rw [truncationSeamTwo_norm, Real.exp_neg, one_div,
      inv_lt_inv₀ (Real.exp_pos _) (by norm_num)]
    linarith [eight_lt_exp (by linarith : 3 < s)]
  have hqeq : q = outerSlotMap 0 (seamTwoCoord p) := by
    rw [show q = slotTwoFourChart (seamTwoCollar p) from truncatedPolar_at_seamTwo u s hs,
      slotTwoFourChart_seamTwo p hn]
    simp [outerSlotMap, seamTwoCoord, mul_comm]
  change slotTwoFourChart.symm (truncatedPolar u s (truncationFourLogRatio u s hs +
    (truncationTwoLogRatio u s hs - truncationFourLogRatio u s hs) * 1)) = _
  rw [mul_one, add_sub_cancel]
  change slotTwoFourChart.symm q = _
  rw [slotTwoFourChart_symm_eq_seamTwo q (slotTwoFourChart_target ▸ hq), hqeq]
  change seamTwoChart.symm (outerSlotMap 0 (outerSlotMap 0 (seamTwoCoord p))) =
    seamTwoChart.symm (seamTwoParam p)
  simp only [seamTwoParam_apply, outerSlotMap, inv_inv, sub_zero, Prod.mk.eta]

private theorem truncatedPolar_smooth_transverse (u : Torus) (s : ℝ) :
    ContDiff ℝ ∞ (truncatedPolar u s) := by
  have hshift : ContDiff ℝ ∞ logarithmicShift :=
    contDiff_id.mul Real.smoothTransition.contDiff
  have hf : ContDiff ℝ ∞ (fun v ↦ -s - logarithmicShift v) :=
    contDiff_const.sub hshift
  exact ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hf)).mul contDiff_const).prodMk
    ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (hf.add contDiff_id))).mul
      contDiff_const)

attribute [local instance] finrank_real_complex_fact'

/-- The truncated transverse arc is smooth, including up to the
two seam-collar endpoints (X Figure 3). -/
theorem truncatedSlotTwoFourPoint_smooth (u : Torus) (s : ℝ) (hs : 4 < s) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ × ℂ) ∞ (truncatedSlotTwoFourPoint u s hs) := by
  have hf : ContDiff ℝ ∞ (truncationLogRatio u s hs) := by unfold truncationLogRatio; fun_prop
  exact slotTwoFourChart_smooth.2.comp_contMDiff
    ((truncatedPolar_smooth_transverse u s).comp hf).contMDiff
    (fun t ↦ truncatedPolar_mem_target u hs (truncationLogRatio u s hs t))

/-- The oriented transverse path from the overlap of bar 45 to that
of bar 12 on the truncated 2|4 slot (X l.658–669 and Figure 3). -/
def truncatedSlotTwoFourArc (u : Torus) (s : ℝ) (hs : 4 < s) :
    Path (seamFourCollar (truncationSeamFour u s hs))
      (seamTwoCollar (truncationSeamTwo u s hs)) where
  toFun t := truncatedSlotTwoFourPoint u s hs t
  continuous_toFun :=
    (truncatedSlotTwoFourPoint_smooth u s hs).continuous.comp continuous_subtypeVal
  source' := truncatedSlotTwoFourPoint_zero u s hs
  target' := truncatedSlotTwoFourPoint_one u s hs

end ExoticS4.KnotBar.PolygonThree
