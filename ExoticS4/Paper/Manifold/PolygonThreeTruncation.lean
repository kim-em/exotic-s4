import ExoticS4.Paper.Manifold.PolygonThreeOuterSlot
import ExoticS4.Paper.Manifold.CableTaperHausdorff
import ExoticS4.Paper.Manifold.BarZeroThreeMarking
import ExoticS4.Paper.Manifold.StationaryCableB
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

theorem eight_lt_exp {s : ℝ} (hs : 3 < s) : 8 < Real.exp s := by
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

/-- Smooth interpolation between zero and the transverse logarithmic coordinate
of the outer interfaces (X l.658–669 and Figure 3). -/
def logarithmicShift (v : ℝ) : ℝ :=
  v * Real.smoothTransition v

theorem contDiff_logarithmicShift : ContDiff ℝ ∞ logarithmicShift :=
  contDiff_id.mul Real.smoothTransition.contDiff

theorem logarithmicShift_of_nonpos {v : ℝ} (hv : v ≤ 0) :
    logarithmicShift v = 0 := by simp [logarithmicShift, Real.smoothTransition.zero_of_nonpos hv]

theorem logarithmicShift_of_one_le {v : ℝ} (hv : 1 ≤ v) :
    logarithmicShift v = v := by simp [logarithmicShift, Real.smoothTransition.one_of_one_le hv]

private theorem logarithmicShift_nonneg (v : ℝ) : 0 ≤ logarithmicShift v := by
  rcases le_total v 0 with hv | hv
  · exact (logarithmicShift_of_nonpos hv).ge
  · exact mul_nonneg hv (Real.smoothTransition.nonneg v)

theorem sub_logarithmicShift_le_one (v : ℝ) : v - logarithmicShift v ≤ 1 := by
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

/-- Outward depth for the truncated 2|4 interface. Near seam 4 it is the
negative logarithm of the first modulus, and near seam 2 that of the
second modulus (X l.658–669 and Figure 3). -/
def truncationDepth (q : ℂ × ℂ) : ℝ :=
  -Real.log ‖q.1‖ - logarithmicShift (Real.log ‖q.2‖ - Real.log ‖q.1‖)

/-- The cap radius associated to the truncated outward depth
(X l.692–711 and Figure 3). -/
def truncatedCapRadius (q : ℂ × ℂ) : ℝ :=
  (1 + Real.exp (-truncationDepth q)) / 2

theorem truncationDepth_polar (u : Torus) (s v : ℝ) :
    truncationDepth (truncatedPolar u s v) = s := by
  rw [truncationDepth, truncatedPolar_norm_fst, truncatedPolar_norm_snd, Real.log_exp,
    Real.log_exp, add_sub_cancel_left]
  ring

theorem truncatedCapRadius_polar (u : Torus) (s v : ℝ) :
    truncatedCapRadius (truncatedPolar u s v) = (1 + Real.exp (-s)) / 2 := by
  rw [truncatedCapRadius, truncationDepth_polar]

/-- The logarithmic depth is smooth throughout the punctured-disk product
(X l.692–711 and Figure 3). -/
theorem truncationDepth_smooth :
    ContDiffOn ℝ ∞ truncationDepth {q | q.1 ≠ 0 ∧ q.2 ≠ 0} := by
  intro q hq
  have h₁ : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ ↦ Real.log ‖p.1‖) q :=
    (Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hq.1)).comp q
      (contDiff_fst.contDiffAt.norm ℝ hq.1)
  have h₂ : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ ↦ Real.log ‖p.2‖) q :=
    (Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hq.2)).comp q
      (contDiff_snd.contDiffAt.norm ℝ hq.2)
  exact (h₁.neg.sub (contDiff_logarithmicShift.contDiffAt.comp q (h₂.sub h₁))).contDiffWithinAt

/-- The radial coordinate of the truncation is smooth on the slot, including
where it changes from one logarithmic puncture depth to the other
(X l.692–711 and Figure 3). -/
theorem truncatedCapRadius_smooth :
    ContDiffOn ℝ ∞ truncatedCapRadius {q | q.1 ≠ 0 ∧ q.2 ≠ 0} :=
  (contDiffOn_const.add (Real.contDiff_exp.comp_contDiffOn truncationDepth_smooth.neg)).div_const 2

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

/-- The logarithmic modulus ratio along the transverse parametrization of 2|4
(X Figure 3). -/
def truncationLogRatio (u : Torus) (s : ℝ) (hs : 4 < s) (t : ℝ) : ℝ :=
  truncationFourLogRatio u s hs + (truncationTwoLogRatio u s hs - truncationFourLogRatio u s hs) * t

/-- The truncated transverse parametrization crosses 2|4 from seam 4 to
seam 2 at outward height s (X l.658–669 and Figure 3). -/
def truncatedSlotTwoFourPoint (u : Torus) (s : ℝ) (hs : 4 < s) (t : ℝ) : OSpace :=
  slotTwoFourChart.symm (truncatedPolar u s (truncationLogRatio u s hs t))

theorem truncatedSlotTwoFourPoint_radius (u : Torus) (s : ℝ) (hs : 4 < s) (t : ℝ) :
    truncatedCapRadius (slotTwoFourChart (truncatedSlotTwoFourPoint u s hs t)) =
      (1 + Real.exp (-s)) / 2 := by
  rw [truncatedSlotTwoFourPoint, slotTwoFourChart.right_inv (truncatedPolar_mem_target u hs _),
    truncatedCapRadius_polar]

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

theorem truncatedPolar_smooth_transverse (u : Torus) (s : ℝ) :
    ContDiff ℝ ∞ (truncatedPolar u s) := by
  have hf : ContDiff ℝ ∞ (fun v ↦ -s - logarithmicShift v) :=
    contDiff_const.sub contDiff_logarithmicShift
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

/-- On the truncated interface, the physical base is the second
punctured-disk coordinate (X l.658–669 and Figure 3). -/
theorem truncatedSlotTwoFourPoint_filledBase (u : Torus) (s : ℝ) (hs : 4 < s) (t : ℝ) :
    filledBase (truncatedSlotTwoFourPoint u s hs t) =
      (truncatedPolar u s (truncationLogRatio u s hs t)).2 := by
  let q := truncatedPolar u s (truncationLogRatio u s hs t)
  let p := (outerSlotCoordinates 0).symm q
  have hq := slotTwoFourChart_target ▸ truncatedPolar_mem_target u hs
    (truncationLogRatio u s hs t)
  have hp := outerSlotCoordinates_symm_mem 0 hq
  let e := stationaryRegionOSpaceChart (outerSlotRegion 0) (outerSlotRegion_fixed 0)
  have ht : p ∈ e.target :=
    (outerSlotRaw_target 0 (fun _ hw ↦ baseEndAnnulus_zero_avoids hw)).symm ▸ hp
  change filledBase (e.symm p) = q.2
  rw [filledBase_stationary_symm _ _ ht]
  simp [p, outerSlotMap]

private theorem rawSlotCoords (q : ℂ × ℂ) (hq : q ∈ slotTwoFourChart.target) :
    (outerSlotCoordinates 0).symm q ∈
      (stationaryRegionOSpaceChart (outerSlotRegion 0) (outerSlotRegion_fixed 0)).target :=
  (outerSlotRaw_target 0 (fun _ hw ↦ baseEndAnnulus_zero_avoids hw)).symm ▸
    outerSlotCoordinates_symm_mem 0 (slotTwoFourChart_target ▸ hq)

theorem slotCoords_of_raw_eq {d : ℂ} {q p : ℂ × ℂ}
    (h : (outerSlotCoordinates d).symm q = p) : q = outerSlotMap d p := by
  rw [← h, outerSlotCoordinates_symm_apply]
  simp only [outerSlotMap, inv_inv, sub_neg_eq_add, add_sub_cancel_right, Prod.mk.eta]

/-- Positive real scaling determines the same unit phase on both sides
of an equality in a punctured-disk coordinate (X Figure 3). -/
theorem circle_eq_of_pos_mul_eq {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    {u u' : Circle} (h : (r : ℂ) * ↑u = (r' : ℂ) * ↑u') : u = u' := by
  apply Circle.ext
  simpa only [PantsShear.phase_pos_mul hr, PantsShear.phase_pos_mul hr'] using
    congrArg PantsShear.phase h

/-- A point of the truncated arc in the seam-4 overlap has native bar
height at least the outward height s (X Figure 3). -/
theorem truncatedSlotTwoFourPoint_seamFour_coordinates (u : Torus) (s : ℝ) (hs : 4 < s)
    {t : ℝ} (ht : 0 ≤ t) {p : Domain}
    (he : truncatedSlotTwoFourPoint u s hs t = seamFourCollar p) :
    p.1 = u.2 ∧ p.2.1 = (truncationSeamFour u s hs).2.1 ∧ s ≤ p.2.2 ∧
      truncationLogRatio u s hs t < 0 := by
  let v := truncationLogRatio u s hs t
  let q := truncatedPolar u s v
  have hq := truncatedPolar_mem_target u hs v
  have hraw : (outerSlotCoordinates 0).symm q = seamFourCoord p := by
    apply stationaryRegionOSpaceChart_symm_inj _ _ _ _ (rawSlotCoords q hq)
      (seamFourImage_subset_target (seamFourCoord_mem p))
    change (stationaryRegionOSpaceChart (outerSlotRegion 0) (outerSlotRegion_fixed 0)).symm
      ((outerSlotCoordinates 0).symm q) = seamFourChart.symm (seamFourParam p) at he
    rwa [seamFourParam_apply] at he
  have hc := slotCoords_of_raw_eq hraw
  have hx : ‖q.1‖ = (‖(p.2.1 : ℂ)‖ + 2)⁻¹ := by
    rw [hc]
    simp [outerSlotMap, seamFourCoord, norm_outerFiberMap p.2.1.property.1]
  have hy : ‖q.2‖ = baseSeamRadius p.2.1 p.2.2 := by
    rw [hc]
    simp [outerSlotMap, seamFourCoord,
      Real.norm_of_nonneg (baseSeamRadius_pos p.2.1.property _).le]
  have hn : 6 < ‖(p.2.1 : ℂ)‖ := by
    have h := (slotTwoFourChart_target ▸ hq).1.2
    rw [hx, one_div, inv_lt_inv₀ (by positivity) (by norm_num)] at h
    linarith
  have hv : v < 0 := by
    have hlt := seamFour_taper_lt_reciprocal p hn
    rw [← hy, ← hx, truncatedPolar_norm_snd, truncatedPolar_norm_fst,
      Real.exp_lt_exp] at hlt
    linarith
  have hq1 : q.1 = (Real.exp (-s) : ℂ) * ↑u.1 := by
    simp only [q, truncatedPolar, logarithmicShift_of_nonpos hv.le, sub_zero]
  let p₀ := truncationSeamFour u s hs
  have hq0 : (truncatedPolar u s (truncationFourLogRatio u s hs)).1 = q.1 := by
    rw [hq1, truncatedPolar,
      logarithmicShift_of_nonpos (truncationFourLogRatio_neg u s hs).le, sub_zero]
  have hn₀ : 6 < ‖(p₀.2.1 : ℂ)‖ := by
    rw [truncationSeamFour_norm]
    linarith [eight_lt_exp (by linarith : 3 < s)]
  rw [truncatedPolar_at_seamFour, (slotTwoFourChart_seamFour p₀ hn₀).2, hc] at hq0
  have hp : (p₀.2.1 : ℂ) = p.2.1 := by
    change (outerFiberMap p₀.2.1)⁻¹ = (outerFiberMap p.2.1)⁻¹ at hq0
    have hmap := congrArg outerFiberInv (inv_injective hq0)
    simpa only [outerFiberInv_map p₀.2.1.property.1, outerFiberInv_map p.2.1.property.1] using hmap
  have hle : truncationFourLogRatio u s hs ≤ v :=
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr
      (by linarith [truncationFourLogRatio_neg u s hs, one_lt_truncationTwoLogRatio u s hs])) ht)
  have hr₀ : Real.exp (-s + truncationFourLogRatio u s hs) = baseSeamRadius p₀.2.1 s := by
    rw [truncationFourLogRatio, show -s + (Real.log (baseSeamRadius p₀.2.1 s) + s) =
      Real.log (baseSeamRadius p₀.2.1 s) by ring,
      Real.exp_log (baseSeamRadius_pos p₀.2.1.property s)]
  have hr : ‖q.2‖ = Real.exp (-s + v) := by
    rw [truncatedPolar_norm_snd, logarithmicShift_of_nonpos hv.le, sub_zero]
  have hle' : baseSeamRadius p.2.1 s ≤ baseSeamRadius p.2.1 p.2.2 := by
    rw [← hp, ← hr₀, hp, ← hy, hr]
    exact Real.exp_le_exp.mpr (by linarith)
  have hphase : u.2 = p.1 := by
    apply circle_eq_of_pos_mul_eq (Real.exp_pos _) (baseSeamRadius_pos p.2.1.property _)
    simpa only [q, truncatedPolar, outerSlotMap, seamFourCoord, sub_zero] using
      (congrArg Prod.snd hc)
  refine ⟨hphase.symm, Subtype.ext hp.symm, unitSigmoid_strictMono.le_iff_le.mp ?_, hv⟩
  unfold baseSeamRadius at hle'
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_right hle' (pantsTaper_pos p.2.1.property))
    (by norm_num)

/-- The radial and native normal parameters on the seam-4 overlap
(X Figure 3). -/
theorem truncatedSlotTwoFourPoint_seamFour_height (u : Torus) (s : ℝ) (hs : 4 < s)
    {t : ℝ} (ht : 0 ≤ t) {p : Domain}
    (he : truncatedSlotTwoFourPoint u s hs t = seamFourCollar p) :
    ‖(p.2.1 : ℂ)‖ = Real.exp s - 2 ∧ s ≤ p.2.2 := by
  obtain ⟨_, hp, hh, _⟩ := truncatedSlotTwoFourPoint_seamFour_coordinates u s hs ht he
  exact ⟨hp ▸ truncationSeamFour_norm u s hs, hh⟩

/-- A point of the truncated arc in the seam-2 overlap has native bar
height at least the outward height s (X Figure 3). -/
theorem truncatedSlotTwoFourPoint_seamTwo_coordinates (u : Torus) (s : ℝ) (hs : 4 < s)
    {t : ℝ} (ht : t ≤ 1) {p : Domain}
    (he : truncatedSlotTwoFourPoint u s hs t = seamTwoCollar p) :
    p.1 = u.1 ∧ p.2.1 = (truncationSeamTwo u s hs).2.1 ∧ s ≤ p.2.2 ∧
      1 < truncationLogRatio u s hs t := by
  let v := truncationLogRatio u s hs t
  let q := truncatedPolar u s v
  have hq := truncatedPolar_mem_target u hs v
  have hraw : (outerSlotCoordinates 0).symm q = seamTwoCoord p := by
    apply stationaryRegionOSpaceChart_symm_inj _ _ _ _ (rawSlotCoords q hq)
      (mem_region_target_two (seamTwoCoord_mem p))
    change (stationaryRegionOSpaceChart (outerSlotRegion 0) (outerSlotRegion_fixed 0)).symm
      ((outerSlotCoordinates 0).symm q) = seamTwoChart.symm (seamTwoParam p) at he
    rwa [seamTwoParam_apply, seamTwoChart_symm_eq_region _ (seamTwoCoord_mem p)] at he
  have hc := slotCoords_of_raw_eq hraw
  have hp : q.2 = (p.2.1 : ℂ) := by rw [hc]; simp [outerSlotMap, seamTwoCoord]
  have hn : ‖(p.2.1 : ℂ)‖ < 1 / 4 := by
    have h : ‖q.2 - 0‖ < 1 / 4 := (slotTwoFourChart_target ▸ hq).2.2
    simpa only [sub_zero, hp] using h
  have hx : ‖q.1‖ = fiberSeamRadius p.2.1 p.2.2 := by
    rw [hc]
    simp [outerSlotMap, seamTwoCoord, Real.norm_of_nonneg (fiberSeamRadius_pos p.2.1.property _).le]
  have hv : 1 < v := by
    have hlt := seamTwo_taper_mul_exp_lt p hn
    rw [← hx, ← hp, truncatedPolar_norm_fst, truncatedPolar_norm_snd,
      ← Real.exp_add, Real.exp_lt_exp] at hlt
    linarith
  have hq2 : q.2 = (Real.exp (-s) : ℂ) * ↑u.2 := by
    simp only [q, truncatedPolar, logarithmicShift_of_one_le hv.le, sub_add_cancel]
  let p₀ := truncationSeamTwo u s hs
  have hp₀ : (p₀.2.1 : ℂ) = p.2.1 := hq2.symm.trans hp
  have hle : v ≤ truncationTwoLogRatio u s hs := by
    have hnonneg : 0 ≤ truncationTwoLogRatio u s hs - truncationFourLogRatio u s hs :=
      by linarith [truncationFourLogRatio_neg u s hs, one_lt_truncationTwoLogRatio u s hs]
    dsimp only [v, truncationLogRatio]
    nlinarith [mul_le_mul_of_nonneg_left ht hnonneg]
  have hr₀ : Real.exp (-s - truncationTwoLogRatio u s hs) = fiberSeamRadius p₀.2.1 s := by
    rw [truncationTwoLogRatio, show -s - (-s - Real.log (fiberSeamRadius p₀.2.1 s)) =
      Real.log (fiberSeamRadius p₀.2.1 s) by ring,
      Real.exp_log (fiberSeamRadius_pos p₀.2.1.property s)]
  have hr : ‖q.1‖ = Real.exp (-s - v) := by
    rw [truncatedPolar_norm_fst, logarithmicShift_of_one_le hv.le]
  have hle' : fiberSeamRadius p.2.1 s ≤ fiberSeamRadius p.2.1 p.2.2 := by
    rw [← hp₀, ← hr₀, hp₀, ← hx, hr]
    exact Real.exp_le_exp.mpr (sub_le_sub_left hle _)
  have hphase : u.1 = p.1 := by
    apply circle_eq_of_pos_mul_eq (Real.exp_pos _) (fiberSeamRadius_pos p.2.1.property _)
    simpa only [q, truncatedPolar, outerSlotMap, seamTwoCoord, mul_inv, Circle.coe_inv,
      inv_inv, mul_comm] using congrArg Prod.fst hc
  refine ⟨hphase.symm, Subtype.ext hp₀.symm, unitSigmoid_strictMono.le_iff_le.mp ?_, hv⟩
  unfold fiberSeamRadius at hle'
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_right hle' (pantsTaper_pos p.2.1.property))
    (by norm_num)

/-- The radial and native normal parameters on the seam-2 overlap
(X Figure 3). -/
theorem truncatedSlotTwoFourPoint_seamTwo_height (u : Torus) (s : ℝ) (hs : 4 < s)
    {t : ℝ} (ht : t ≤ 1) {p : Domain}
    (he : truncatedSlotTwoFourPoint u s hs t = seamTwoCollar p) :
    ‖(p.2.1 : ℂ)‖ = Real.exp (-s) ∧ s ≤ p.2.2 := by
  obtain ⟨_, hp, hh, _⟩ := truncatedSlotTwoFourPoint_seamTwo_coordinates u s hs ht he
  exact ⟨hp ▸ truncationSeamTwo_norm u s hs, hh⟩

/-- Both outer interfaces use the same polar parametrization, which
determines the two phases, the outward depth and the transverse coordinate
(X l.658–669 and Figure 3). -/
theorem truncatedPolar_inj {u u' : Torus} {s s' v v' : ℝ}
    (hq : truncatedPolar u s v = truncatedPolar u' s' v') :
    u = u' ∧ s = s' ∧ v = v' := by
  have hx := congrArg (fun p : ℂ × ℂ ↦ ‖p.1‖) hq
  have hy := congrArg (fun p : ℂ × ℂ ↦ ‖p.2‖) hq
  simp only [truncatedPolar_norm_fst, Real.exp_eq_exp] at hx
  simp only [truncatedPolar_norm_snd, Real.exp_eq_exp] at hy
  have he : v = v' := by linarith
  have he' : s = s' := by rw [← he] at hx; linarith
  subst s'
  have hu : u = u' := by
    rw [← he] at hq
    exact Prod.ext
      (Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
        (congrArg Prod.fst hq)))
      (Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
        (congrArg Prod.snd hq)))
  exact ⟨hu, rfl, he⟩

/-- The truncated interface parametrization retains both torus phases and
both real coordinates (X l.658–669 and Figure 3). -/
theorem truncatedSlotTwoFourPoint_inj {u u' : Torus} {s s' : ℝ} {t t' : ℝ}
    (hs : 4 < s) (hs' : 4 < s')
    (h : truncatedSlotTwoFourPoint u s hs t = truncatedSlotTwoFourPoint u' s' hs' t') :
    u = u' ∧ s = s' ∧ t = t' := by
  let v := truncationLogRatio u s hs t
  let v' := truncationLogRatio u' s' hs' t'
  have hq : truncatedPolar u s v = truncatedPolar u' s' v' := by
    have hp := congrArg slotTwoFourChart h
    change slotTwoFourChart (slotTwoFourChart.symm (truncatedPolar u s v)) =
      slotTwoFourChart (slotTwoFourChart.symm (truncatedPolar u' s' v')) at hp
    rwa [slotTwoFourChart.right_inv (truncatedPolar_mem_target u hs v),
      slotTwoFourChart.right_inv (truncatedPolar_mem_target u' hs' v')] at hp
  obtain ⟨rfl, rfl, he⟩ := truncatedPolar_inj hq
  refine ⟨rfl, rfl, ?_⟩
  have hpos : 0 < truncationTwoLogRatio u s hs - truncationFourLogRatio u s hs :=
    by linarith [truncationFourLogRatio_neg u s hs, one_lt_truncationTwoLogRatio u s hs]
  change truncationLogRatio u s hs t = truncationLogRatio u s hs t' at he
  exact mul_left_cancel₀ hpos.ne' (add_left_cancel he)

/-- The truncated interface stays in the original core and has no limit
there as its outward height tends to infinity, uniformly in transverse
position and phases (X l.658–669 and Figure 3). -/
theorem truncatedSlotTwoFourPoint_no_core_limit {ι : Type*} {l : Filter ι} [NeBot l]
    (u : ι → Torus) (s t : ι → ℝ) (hh : ∀ n, 4 < s n) (hs : Tendsto s l atTop)
    (x : OSpace) : ¬ Tendsto (fun n ↦ truncatedSlotTwoFourPoint (u n) (s n) (hh n) (t n)) l
      (𝓝 x) := by
  intro hx
  have hb : Tendsto (fun n ↦ filledBase (truncatedSlotTwoFourPoint (u n) (s n) (hh n) (t n))) l
      (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [truncatedSlotTwoFourPoint_filledBase, truncatedPolar_norm_snd]
    refine squeeze_zero (g := fun n ↦ Real.exp (-s n + 1))
      (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ Real.exp_le_exp.mpr ?_) ?_
    · linarith [sub_logarithmicShift_le_one (truncationLogRatio (u n) (s n) (hh n) (t n))]
    · exact Real.tendsto_exp_atBot.comp
        (tendsto_atBot_add_const_right l 1 (tendsto_neg_atTop_atBot.comp hs))
  exact filledBase_ne_zero x
    (tendsto_nhds_unique (filledBase.continuous.continuousAt.tendsto.comp hx) hb)

theorem slotTwoFourChart_filledBase {x : OSpace} (hx : x ∈ slotTwoFourChart.source) :
    filledBase x = (slotTwoFourChart x).2 := by
  let q := slotTwoFourChart x
  have h := filledBase_stationary_symm _ _ (rawSlotCoords q (slotTwoFourChart.map_source hx))
  change filledBase (slotTwoFourChart.symm q) = ((outerSlotCoordinates 0).symm q).2 at h
  rw [slotTwoFourChart.left_inv hx] at h
  simpa only [outerSlotCoordinates_symm_apply, outerSlotMap, neg_zero, sub_zero] using h

/-- The 2|4 interface misses seam 1, whose stationary fiber is close to 3
(X l.658–669 and Figure 3). -/
theorem disjoint_slotTwoFourChart_seamOne :
    Disjoint slotTwoFourChart.source (range seamOneCollar) := by
  rw [disjoint_left]
  rintro x hx ⟨p, he⟩
  let q := slotTwoFourChart x
  have hq := slotTwoFourChart.map_source hx
  have hr := outerSlotCoordinates_symm_mem 0 (slotTwoFourChart_target ▸ hq)
  have hp := seamOneCoord_mem p
  have hraw : (outerSlotCoordinates 0).symm q = seamOneCoord p := by
    apply stationaryRegionOSpaceChart_symm_inj _ _ _ _ (rawSlotCoords q hq)
      (mem_region_target_one hp)
    change slotTwoFourChart.symm q = _
    rw [slotTwoFourChart.left_inv hx, ← he]
    exact (seamOneChart_symm_eq_region _ hp)
  have hfar : 8 < ‖(seamOneCoord p).1‖ := hraw ▸ hr.1
  have hbound := norm_sub_norm_le (seamOneCoord p).1 (3 : ℂ)
  norm_num at hbound
  linarith [hp.2.2, pantsTaper_lt_one (seamOneCoord p).2]

/-- The 2|4 interface misses seam 5, whose base lies over the other
punctured disk (X l.658–669 and Figure 3). -/
theorem disjoint_slotTwoFourChart_seamFive :
    Disjoint slotTwoFourChart.source (range seamFiveCollar) := by
  rw [disjoint_left]
  rintro x hx ⟨p, he⟩
  have h0 : filledBase x ∈ baseEndAnnulus 0 := by
    rw [slotTwoFourChart_filledBase hx]
    exact (slotTwoFourChart_target ▸ slotTwoFourChart.map_source hx).2
  have hp := seamFiveImage_subset_target (seamFiveCoord_mem p)
  have h5 := filledBase_stationary_symm _ _ hp
  change filledBase (seamFiveChart.symm (seamFiveCoord p)) = _ at h5
  rw [← seamFiveParam_apply] at h5
  change filledBase (seamFiveCollar p) = _ at h5
  rw [he, seamFiveParam_apply] at h5
  have h1 : filledBase x ∈ baseEndAnnulus 1 :=
    h5.symm ▸ (seamFiveChart_target ▸ hp).2
  exact (not_lt_of_ge (baseEndAnnulus_one_re h1).le) (baseEndAnnulus_zero_re h0)

open CableBar in
/-- Neither tapered attaching end of bar 67 meets the 2|4 interface
(X l.618–623, 658–669 and Figure 3). -/
theorem disjoint_slotTwoFourChart_taperedCable :
    Disjoint slotTwoFourChart.source (attachment taperedEndCollars).source := by
  rw [disjoint_left]
  intro x hx hc
  have hg : (x, attachment taperedEndCollars x) ∈ OpenGlue.graph (attachment taperedEndCollars) :=
    ⟨hc, rfl⟩
  rw [attachment_graph] at hg
  rcases hg with ⟨p, hp⟩ | ⟨p, hp⟩
  · obtain ⟨v, hv⟩ := matchedEndCollars_left_subset ⟨p, congrArg Prod.fst hp⟩
    let q := slotTwoFourChart x
    have hq := slotTwoFourChart.map_source hx
    have hs := stationary_mem_seamSixRegion_of_eq _ _ (rawSlotCoords q hq)
      (seamSixProduct.symm v).property ((slotTwoFourChart.left_inv hx).trans hv.symm)
    have hfar := (outerSlotCoordinates_symm_mem 0 (slotTwoFourChart_target ▸ hq)).1
    linarith [hs.1]
  · have h0 : filledBase x ∈ baseEndAnnulus 0 := by
      rw [slotTwoFourChart_filledBase hx]
      exact (slotTwoFourChart_target ▸ slotTwoFourChart.map_source hx).2
    have hR : taperedRightCollar p = x := congrArg Prod.fst hp
    have h1 := (taperedBlock_subset (taperedProduct p))
    rw [seamSevenWeightedChart_target] at h1
    have hlt : ‖filledBase x - 1‖ < 1 / 4 := by
      rw [← hR, taperedRightCollar_base, add_sub_cancel_left]
      exact h1.1
    have hn := norm_sub_norm_le (1 : ℂ) (filledBase x)
    rw [norm_one, norm_sub_rev] at hn
    have hsmall : ‖filledBase x‖ < 1 / 4 := by simpa only [sub_zero] using h0.2
    linarith

/-- Neither attaching collar of bar 03 meets the 2|4 interface
(X l.649–669 and Figure 3). -/
theorem disjoint_slotTwoFourChart_barZeroThree :
    Disjoint slotTwoFourChart.source barZeroThreeMarkedSeamPair.chart.target := by
  rw [BarAttachment.SeamPair.target_eq_range, disjoint_left]
  rintro x hx ⟨p | p, he⟩
  · rw [barZeroThreeMarkedSeamPair_inl] at he
    let q := slotTwoFourChart x
    have hq := slotTwoFourChart.map_source hx
    have hfar := (outerSlotCoordinates_symm_mem 0 (slotTwoFourChart_target ▸ hq)).1
    have hsmall := seamZeroBarCollar_stationary_bounds _ _ (rawSlotCoords q hq) p
      (he.trans (slotTwoFourChart.left_inv hx).symm)
    linarith [hsmall.1]
  · rw [barZeroThreeMarkedSeamPair_inr] at he
    have hlarge := seamThreeBarCollar_base_bound
      (collarBelow barZeroThreeHeight (p.1, barZeroThreePantsSwap p.2.1, p.2.2))
    rw [he] at hlarge
    have h0 := (slotTwoFourChart_target ▸ slotTwoFourChart.map_source hx).2.2
    rw [← slotTwoFourChart_filledBase hx, sub_zero] at h0
    linarith

end ExoticS4.KnotBar.PolygonThree
