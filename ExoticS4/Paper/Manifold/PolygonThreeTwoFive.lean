import ExoticS4.Paper.Manifold.PolygonThreeTruncation
import ExoticS4.Paper.Manifold.StationaryCableC

/-!
# Positive-height truncation of the 2|5 interface

The two punctured-disk coordinates are `(1/f,w-1)`. We use the outward
depth of the 2|4 interface and choose the two endpoints at the same
native bar height (X l.658–669 and Figure 3).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar.PolygonThree

open BarPantsCollar PolygonCap

private def outerFiber (u : Torus) (s : ℝ) : ℂ := (Real.exp s : ℂ) * ↑(u.1⁻¹)

private theorem norm_outerFiber (u : Torus) (s : ℝ) : ‖outerFiber u s‖ = Real.exp s := by
  simp [outerFiber]

private theorem outerFiber_large (u : Torus) (s : ℝ) (hs : 4 < s) :
    8 < ‖outerFiber u s‖ := by
  rw [norm_outerFiber]
  exact eight_lt_exp (by linarith)

private theorem outerFiber_far (u : Torus) (s : ℝ) (hs : 4 < s) :
    2 < ‖outerFiber u s - 2‖ :=
  (outerSlotFiber_fullTwist_norm (outerFiber_large u s hs))

/-- The seam-5 endpoint with stationary reciprocal fiber modulus `exp (-s)`
and native height s (X Figure 3). -/
def truncationSeamFive (u : Torus) (s : ℝ) (hs : 4 < s) : Domain :=
  (u.2, ⟨seamFiveFiberInv (outerFiber u s),
    seamFiveFiberInv_mem (seamTwoFiber_notMem_punctures _
      ((by norm_num : (5 : ℝ) < 8).trans (outerFiber_large u s hs)))
      (outerFiber_far u s hs)⟩, s)

theorem truncationSeamFive_norm_lower (u : Torus) (s : ℝ) (hs : 4 < s) :
    Real.exp s - 4 ≤ ‖((truncationSeamFive u s hs).2.1 : ℂ)‖ := by
  change Real.exp s - 4 ≤ ‖outerFiberInv (2 - outerFiber u s)‖
  rw [norm_outerFiberInv (by simpa only [norm_sub_rev] using outerFiber_far u s hs :
    2 < ‖(2 : ℂ) - outerFiber u s‖),
    norm_sub_rev]
  have h := norm_sub_norm_le (outerFiber u s) (2 : ℂ)
  rw [norm_outerFiber, show ‖(2 : ℂ)‖ = 2 by norm_num] at h
  linarith

private theorem exp_neg_small (s : ℝ) (hs : 4 < s) : Real.exp (-s) < 1 / 8 := by
  rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos _) (by norm_num)]
  exact eight_lt_exp (by linarith)

/-- The seam-2 endpoint over the base puncture at 1, at native height s
(X Figure 3). -/
def truncationSeamTwoAtOne (u : Torus) (s : ℝ) (hs : 4 < s) : Domain :=
  (u.1, ⟨1 + (Real.exp (-s) : ℂ) * ↑u.2, by
    have hnorm : ‖(Real.exp (-s) : ℂ) * ↑u.2‖ = Real.exp (-s) := by
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Circle.norm_coe, mul_one]
    constructor
    · intro hz
      have he : (Real.exp (-s) : ℂ) * ↑u.2 = -1 := by linear_combination hz
      rw [he, norm_neg, norm_one] at hnorm
      linarith [exp_neg_small s hs]
    · exact fun hz ↦ (Real.exp_pos (-s)).ne' (by
        rw [show (Real.exp (-s) : ℂ) * ↑u.2 = 0 by linear_combination hz, norm_zero] at hnorm
        exact hnorm.symm)⟩, s)

theorem truncationSeamTwoAtOne_norm (u : Torus) (s : ℝ) (hs : 4 < s) :
    ‖((truncationSeamTwoAtOne u s hs).2.1 : ℂ) - 1‖ = Real.exp (-s) := by
  simp only [truncationSeamTwoAtOne, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Circle.norm_coe, mul_one]

private theorem seamFive_taper_lt_reciprocal (p : Domain) (hf : 8 < ‖(seamFiveCoord p).1‖) :
    baseSeamRadius p.2.1 p.2.2 < ‖(seamFiveCoord p).1‖⁻¹ := by
  let r := ‖(p.2.1 : ℂ)‖
  have hnorm : ‖(seamFiveCoord p).1 - 2‖ = r + 2 := by
    simp [seamFiveCoord, seamFiveFiberMap, r, norm_outerFiberMap p.2.1.property.1]
  have htri := norm_sub_norm_le (seamFiveCoord p).1 (2 : ℂ)
  rw [hnorm, show ‖(2 : ℂ)‖ = 2 by norm_num] at htri
  have hr : 4 < r := by linarith
  have ht := pantsTaper_mul_norm_sq_le_one (p.2.1 : ℂ)
  change pantsTaper p.2.1 * r ^ 2 ≤ 1 at ht
  refine (baseSeamRadius_lt_bound p.2.1.property p.2.2).trans_le ?_
  rw [← one_div, le_div_iff₀ (by linarith : 0 < ‖(seamFiveCoord p).1‖)]
  have hprod : pantsTaper p.2.1 * ‖(seamFiveCoord p).1‖ ≤ 64 := calc
    _ ≤ pantsTaper p.2.1 * r ^ 2 :=
      mul_le_mul_of_nonneg_left
        (by nlinarith [mul_nonneg (show 0 ≤ r - 4 by linarith) (show 0 ≤ r by linarith)])
        (pantsTaper_pos p.2.1.property).le
    _ ≤ 64 := ht.trans (by norm_num)
  linarith only [hprod]

private theorem seamTwo_taper_at_one (p : Domain) (hp : ‖(p.2.1 : ℂ) - 1‖ < 1 / 4) :
    Real.exp 1 * fiberSeamRadius p.2.1 p.2.2 < ‖(p.2.1 : ℂ) - 1‖ := by
  have hnorm := norm_pos_iff.mpr (sub_ne_zero.mpr p.2.1.property.2)
  calc
    _ < 3 * fiberSeamRadius p.2.1 p.2.2 :=
      mul_lt_mul_of_pos_right Real.exp_one_lt_three (fiberSeamRadius_pos p.2.1.property _)
    _ < 3 * ((1 / 16) * ‖(p.2.1 : ℂ) - 1‖ ^ 2) :=
      mul_lt_mul_of_pos_left ((fiberSeamRadius_lt_bound p.2.1.property _).trans_le
        (mul_le_mul_of_nonneg_left (pantsTaper_le_sub_one_sq _) (by norm_num))) (by norm_num)
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hp.le) hnorm.le]

/-- The seam-5 endpoint in the transverse logarithmic coordinate
of the 2|5 interface (X Figure 3). -/
def truncationFiveLogRatio (u : Torus) (s : ℝ) (hs : 4 < s) : ℝ :=
  Real.log (baseSeamRadius (truncationSeamFive u s hs).2.1 s) + s

/-- The seam-2 endpoint in the transverse logarithmic coordinate
of the 2|5 interface (X Figure 3). -/
def truncationTwoAtOneLogRatio (u : Torus) (s : ℝ) (hs : 4 < s) : ℝ :=
  -s - Real.log (fiberSeamRadius (truncationSeamTwoAtOne u s hs).2.1 s)

private theorem truncationSeamFive_fiber (u : Torus) (s : ℝ) (hs : 4 < s) :
    (seamFiveCoord (truncationSeamFive u s hs)).1 = outerFiber u s :=
  seamFiveFiberMap_inv (outerFiber_far u s hs)

theorem truncationFiveLogRatio_neg (u : Torus) (s : ℝ) (hs : 4 < s) :
    truncationFiveLogRatio u s hs < 0 := by
  let p := truncationSeamFive u s hs
  have hr := seamFive_taper_lt_reciprocal p
    (truncationSeamFive_fiber u s hs ▸ outerFiber_large u s hs)
  rw [truncationSeamFive_fiber, norm_outerFiber, ← Real.exp_neg] at hr
  change Real.log (baseSeamRadius p.2.1 s) + s < 0
  linarith [Real.log_lt_iff_lt_exp (baseSeamRadius_pos p.2.1.property s) |>.mpr hr]

theorem one_lt_truncationTwoAtOneLogRatio (u : Torus) (s : ℝ) (hs : 4 < s) :
    1 < truncationTwoAtOneLogRatio u s hs := by
  let p := truncationSeamTwoAtOne u s hs
  have hr := seamTwo_taper_at_one p (by
    simpa only [p, truncationSeamTwoAtOne_norm] using (exp_neg_small s hs).trans
      (by norm_num : (1 : ℝ) / 8 < 1 / 4))
  rw [truncationSeamTwoAtOne_norm] at hr
  change Real.exp 1 * fiberSeamRadius p.2.1 s < Real.exp (-s) at hr
  have hl : fiberSeamRadius p.2.1 s < Real.exp (-s) / Real.exp 1 :=
    (lt_div_iff₀ (Real.exp_pos 1)).mpr (by rwa [mul_comm])
  rw [← Real.exp_sub] at hl
  change 1 < -s - Real.log (fiberSeamRadius p.2.1 s)
  linarith [Real.log_lt_iff_lt_exp (fiberSeamRadius_pos p.2.1.property s) |>.mpr hl]

private theorem polar_mem_five (u : Torus) {s : ℝ} (hs : 4 < s) (v : ℝ) :
    truncatedPolar u s v ∈ slotTwoFiveChart.target := by
  rw [slotTwoFiveChart_target, ← slotTwoFourChart_target]
  exact truncatedPolar_mem_target u hs v

/-- The logarithmic modulus ratio along the transverse parametrization of 2|5
(X Figure 3). -/
def truncationFiveTwoLogRatio (u : Torus) (s : ℝ) (hs : 4 < s) (t : ℝ) : ℝ :=
  truncationFiveLogRatio u s hs +
    (truncationTwoAtOneLogRatio u s hs - truncationFiveLogRatio u s hs) * t

/-- The truncated arc crosses 2|5 from seam 5 to seam 2 at outward height s
(X l.658–669 and Figure 3). -/
def truncatedSlotTwoFivePoint (u : Torus) (s : ℝ) (hs : 4 < s) (t : ℝ) : OSpace :=
  slotTwoFiveChart.symm (truncatedPolar u s (truncationFiveTwoLogRatio u s hs t))

theorem truncatedSlotTwoFivePoint_radius (u : Torus) (s : ℝ) (hs : 4 < s) (t : ℝ) :
    truncatedCapRadius (slotTwoFiveChart (truncatedSlotTwoFivePoint u s hs t)) =
      (1 + Real.exp (-s)) / 2 := by
  rw [truncatedSlotTwoFivePoint, slotTwoFiveChart.right_inv (polar_mem_five u hs _),
    truncatedCapRadius_polar]

private theorem polar_at_five (u : Torus) (s : ℝ) (hs : 4 < s) :
    truncatedPolar u s (truncationFiveLogRatio u s hs) =
      outerSlotMap 1 (seamFiveCoord (truncationSeamFive u s hs)) := by
  let p := truncationSeamFive u s hs
  have hf := truncationSeamFive_fiber u s hs
  have hb : Real.exp (-s + (Real.log (baseSeamRadius p.2.1 s) + s)) =
      baseSeamRadius p.2.1 s := by
    rw [show -s + (Real.log (baseSeamRadius p.2.1 s) + s) =
      Real.log (baseSeamRadius p.2.1 s) by ring, Real.exp_log (baseSeamRadius_pos p.2.1.property s)]
  rw [truncatedPolar, logarithmicShift_of_nonpos (truncationFiveLogRatio_neg u s hs).le]
  exact Prod.ext
    (by simp [outerSlotMap, hf, outerFiber, Real.exp_neg,
      Complex.ofReal_inv, Circle.coe_inv, mul_comm])
    (by
      change (Real.exp (-s - 0 + (Real.log (baseSeamRadius p.2.1 s) + s)) : ℂ) * ↑u.2 =
        1 + (baseSeamRadius p.2.1 s : ℂ) * ↑u.2 - 1
      rw [sub_zero, hb, add_sub_cancel_left])

private theorem polar_at_two (u : Torus) (s : ℝ) (hs : 4 < s) :
    truncatedPolar u s (truncationTwoAtOneLogRatio u s hs) =
      outerSlotMap 1 (seamTwoCoord (truncationSeamTwoAtOne u s hs)) := by
  let p := truncationSeamTwoAtOne u s hs
  have hr : Real.exp (-s - truncationTwoAtOneLogRatio u s hs) = fiberSeamRadius p.2.1 s := by
    rw [truncationTwoAtOneLogRatio, show -s - (-s - Real.log (fiberSeamRadius p.2.1 s)) =
      Real.log (fiberSeamRadius p.2.1 s) by ring,
      Real.exp_log (fiberSeamRadius_pos p.2.1.property s)]
  rw [truncatedPolar, logarithmicShift_of_one_le (one_lt_truncationTwoAtOneLogRatio u s hs).le]
  simp [outerSlotMap, seamTwoCoord, truncationSeamTwoAtOne, hr, p,
    Circle.coe_inv, mul_comm]

theorem truncatedSlotTwoFivePoint_zero (u : Torus) (s : ℝ) (hs : 4 < s) :
    truncatedSlotTwoFivePoint u s hs 0 = seamFiveCollar (truncationSeamFive u s hs) := by
  let q := truncatedPolar u s (truncationFiveLogRatio u s hs)
  have hq := slotTwoFiveChart_target ▸ polar_mem_five u hs (truncationFiveLogRatio u s hs)
  rw [truncatedSlotTwoFivePoint, truncationFiveTwoLogRatio, mul_zero, add_zero]
  change slotTwoFiveChart.symm q = _
  rw [slotTwoFiveChart_symm_eq_seamFive q hq, show q = _ from polar_at_five u s hs]
  change seamFiveChart.symm (outerSlotMap (-1) (outerSlotMap 1 (seamFiveCoord _))) =
    seamFiveChart.symm (seamFiveParam _)
  simp [outerSlotMap, sub_add_cancel]

theorem truncatedSlotTwoFivePoint_one (u : Torus) (s : ℝ) (hs : 4 < s) :
    truncatedSlotTwoFivePoint u s hs 1 = seamTwoCollar (truncationSeamTwoAtOne u s hs) := by
  let q := truncatedPolar u s (truncationTwoAtOneLogRatio u s hs)
  have hq := slotTwoFiveChart_target ▸ polar_mem_five u hs (truncationTwoAtOneLogRatio u s hs)
  rw [truncatedSlotTwoFivePoint, truncationFiveTwoLogRatio, mul_one, add_sub_cancel]
  change slotTwoFiveChart.symm q = _
  rw [slotTwoFiveChart_symm_eq_seamTwo q hq, show q = _ from polar_at_two u s hs]
  change seamTwoChart.symm (outerSlotMap (-1) (outerSlotMap 1 (seamTwoCoord _))) =
    seamTwoChart.symm (seamTwoParam _)
  simp [outerSlotMap, sub_add_cancel]

attribute [local instance] finrank_real_complex_fact'

theorem truncatedSlotTwoFivePoint_smooth (u : Torus) (s : ℝ) (hs : 4 < s) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ × ℂ) ∞ (truncatedSlotTwoFivePoint u s hs) := by
  have hf : ContDiff ℝ ∞ (truncationFiveTwoLogRatio u s hs) := by
    unfold truncationFiveTwoLogRatio
    fun_prop
  exact slotTwoFiveChart_smooth.2.comp_contMDiff
    ((truncatedPolar_smooth_transverse u s).comp hf).contMDiff
    (fun t ↦ polar_mem_five u hs (truncationFiveTwoLogRatio u s hs t))

/-- The oriented transverse path in the original core from seam 5 to seam 2
(X l.658–669 and Figure 3). -/
def truncatedSlotTwoFiveArc (u : Torus) (s : ℝ) (hs : 4 < s) :
    Path (seamFiveCollar (truncationSeamFive u s hs))
      (seamTwoCollar (truncationSeamTwoAtOne u s hs)) where
  toFun t := truncatedSlotTwoFivePoint u s hs t
  continuous_toFun :=
    (truncatedSlotTwoFivePoint_smooth u s hs).continuous.comp continuous_subtypeVal
  source' := truncatedSlotTwoFivePoint_zero u s hs
  target' := truncatedSlotTwoFivePoint_one u s hs

theorem truncatedSlotTwoFivePoint_inj {u u' : Torus} {s s' t t' : ℝ}
    (hs : 4 < s) (hs' : 4 < s')
    (h : truncatedSlotTwoFivePoint u s hs t = truncatedSlotTwoFivePoint u' s' hs' t') :
    u = u' ∧ s = s' ∧ t = t' := by
  have hq := congrArg slotTwoFiveChart h
  simp only [truncatedSlotTwoFivePoint, slotTwoFiveChart.right_inv (polar_mem_five _ hs _),
    slotTwoFiveChart.right_inv (polar_mem_five _ hs' _)] at hq
  obtain ⟨rfl, rfl, ht⟩ := truncatedPolar_inj hq
  refine ⟨rfl, rfl, mul_left_cancel₀ ?_ (add_left_cancel ht)⟩
  exact (by linarith [truncationFiveLogRatio_neg u s hs, one_lt_truncationTwoAtOneLogRatio u s hs] :
    0 < truncationTwoAtOneLogRatio u s hs - truncationFiveLogRatio u s hs).ne'

private theorem rawSlotCoords (q : ℂ × ℂ) (hq : q ∈ slotTwoFiveChart.target) :
    (outerSlotCoordinates 1).symm q ∈
      (stationaryRegionOSpaceChart (outerSlotRegion 1) (outerSlotRegion_fixed 1)).target :=
  (outerSlotRaw_target 1 (fun _ hw ↦ baseEndAnnulus_one_avoids hw)).symm ▸
    outerSlotCoordinates_symm_mem 1 (slotTwoFiveChart_target ▸ hq)

private theorem slotTwoFiveChart_filledBase {x : OSpace} (hx : x ∈ slotTwoFiveChart.source) :
    filledBase x = (slotTwoFiveChart x).2 + 1 := by
  let q := slotTwoFiveChart x
  have h := filledBase_stationary_symm _ _ (rawSlotCoords q (slotTwoFiveChart.map_source hx))
  change filledBase (slotTwoFiveChart.symm q) = ((outerSlotCoordinates 1).symm q).2 at h
  rw [slotTwoFiveChart.left_inv hx] at h
  simpa only [outerSlotCoordinates_symm_apply, outerSlotMap, sub_neg_eq_add] using h

theorem truncatedSlotTwoFivePoint_mem_source (u : Torus) (s : ℝ) (hs : 4 < s) (t : ℝ) :
    truncatedSlotTwoFivePoint u s hs t ∈ slotTwoFiveChart.source :=
  slotTwoFiveChart.map_target (polar_mem_five u hs _)

private theorem disjoint_slotTwoFiveChart_weighted :
    Disjoint slotTwoFiveChart.source seamSevenWeightedChart.source := by
  rw [disjoint_left]
  intro x hx hy
  let q := slotTwoFiveChart x
  have hq := slotTwoFiveChart.map_source hx
  have hf := (outerSlotCoordinates_symm_mem 1 (slotTwoFiveChart_target ▸ hq)).1
  have he : seamSevenWeightedChart.symm (seamSevenWeightedChart x) =
      (stationaryRegionOSpaceChart (outerSlotRegion 1) (outerSlotRegion_fixed 1)).symm
        ((outerSlotCoordinates 1).symm q) :=
    (seamSevenWeightedChart.left_inv hy).trans (slotTwoFiveChart.left_inv hx).symm
  have hv := (seamSevenWeightedChart_stationary_coordinates _ _
    (seamSevenWeightedChart.map_source hy) (rawSlotCoords q hq) he).2
  rw [seamSevenProductChart_target] at hv
  linarith [outerSlotFiber_fullTwist_norm hf, hv.1.2]

/-- The entire transverse arc leaves the original core as the outward depth
increases, since the physical base tends to its deleted point 1
(X l.658–669 and Figure 3). -/
theorem truncatedSlotTwoFivePoint_no_core_limit {ι : Type*} {l : Filter ι} [NeBot l]
    (u : ι → Torus) (s t : ι → ℝ) (hh : ∀ n, 4 < s n) (hs : Tendsto s l atTop)
    (x : OSpace) : ¬ Tendsto (fun n ↦ truncatedSlotTwoFivePoint (u n) (s n) (hh n) (t n)) l
      (𝓝 x) := by
  let q (n : ι) := truncatedPolar (u n) (s n) (truncationFiveTwoLogRatio (u n) (s n) (hh n) (t n))
  have hq : Tendsto (fun n ↦ (q n).2) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [q, truncatedPolar_norm_snd]
    refine squeeze_zero (g := fun n ↦ Real.exp (-s n + 1))
      (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ Real.exp_le_exp.mpr ?_) ?_
    · linarith [sub_logarithmicShift_le_one (truncationFiveTwoLogRatio (u n) (s n) (hh n) (t n))]
    · exact Real.tendsto_exp_atBot.comp
        (tendsto_atBot_add_const_right l 1 (tendsto_neg_atTop_atBot.comp hs))
  have hb : Tendsto (fun n ↦ filledBase (truncatedSlotTwoFivePoint (u n) (s n) (hh n) (t n)))
      l (𝓝 1) := by
    simpa only [zero_add] using (hq.add_const 1).congr fun n ↦ by
      rw [slotTwoFiveChart_filledBase (truncatedSlotTwoFivePoint_mem_source _ _ _ _),
        truncatedSlotTwoFivePoint, slotTwoFiveChart.right_inv (polar_mem_five _ (hh n) _)]
  refine no_limit_at_missing_base_one _ (.of_forall fun n ↦ ?_) hb x
  rintro ⟨a, ha⟩
  apply disjoint_left.mp disjoint_slotTwoFiveChart_weighted
    (truncatedSlotTwoFivePoint_mem_source (u n) (s n) (hh n) (t n))
  rw [← ha, ← seamSevenWeightedChart_symm_fill a]
  exact seamSevenWeightedChart.map_target (fillBlock_mem_seamSevenWeightedChart_target a)

/-- Every point of the truncated arc in the seam-5 overlap has native
bar height at least the outward depth (X Figure 3). -/
theorem truncatedSlotTwoFivePoint_seamFive_coordinates (u : Torus) (s : ℝ) (hs : 4 < s)
    {t : ℝ} (ht : 0 ≤ t) {p : Domain}
    (he : truncatedSlotTwoFivePoint u s hs t = seamFiveCollar p) :
    p.1 = u.2 ∧ p.2.1 = (truncationSeamFive u s hs).2.1 ∧ s ≤ p.2.2 ∧
      truncationFiveTwoLogRatio u s hs t < 0 := by
  let v := truncationFiveTwoLogRatio u s hs t
  let q := truncatedPolar u s v
  have hq := polar_mem_five u hs v
  have hraw : (outerSlotCoordinates 1).symm q = seamFiveCoord p := by
    apply stationaryRegionOSpaceChart_symm_inj _ _ _ _ (rawSlotCoords q hq)
      (seamFiveImage_subset_target (seamFiveCoord_mem p))
    change slotTwoFiveChart.symm q = seamFiveChart.symm (seamFiveParam p) at he
    rwa [seamFiveParam_apply] at he
  have hc := slotCoords_of_raw_eq hraw
  have hx : ‖q.1‖ = ‖(seamFiveCoord p).1‖⁻¹ := by
    rw [hc]; exact norm_inv _
  have hy : ‖q.2‖ = baseSeamRadius p.2.1 p.2.2 := by
    rw [hc]
    simp [outerSlotMap, seamFiveCoord,
      Real.norm_of_nonneg (baseSeamRadius_pos p.2.1.property _).le]
  have hf := (outerSlotCoordinates_symm_mem 1 (slotTwoFiveChart_target ▸ hq)).1
  rw [hraw] at hf
  have hv : v < 0 := by
    have hlt := seamFive_taper_lt_reciprocal p hf
    rw [← hy, ← hx, truncatedPolar_norm_snd, truncatedPolar_norm_fst, Real.exp_lt_exp] at hlt
    linarith
  let p₀ := truncationSeamFive u s hs
  have hfiber : (seamFiveCoord p₀).1 = (seamFiveCoord p).1 := by
    apply inv_injective
    have heq : (truncatedPolar u s (truncationFiveLogRatio u s hs)).1 = q.1 := by
      simp only [q, truncatedPolar,
        logarithmicShift_of_nonpos (truncationFiveLogRatio_neg u s hs).le,
        logarithmicShift_of_nonpos hv.le]
    simpa only [polar_at_five, hc, outerSlotMap] using heq
  have hp : (p₀.2.1 : ℂ) = p.2.1 := by
    have hi := congrArg seamFiveFiberInv hfiber
    simpa only [seamFiveCoord, seamFiveFiberInv_map p₀.2.1.property.1,
      seamFiveFiberInv_map p.2.1.property.1] using hi
  have hle : truncationFiveLogRatio u s hs ≤ v :=
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr
      (by linarith [truncationFiveLogRatio_neg u s hs,
        one_lt_truncationTwoAtOneLogRatio u s hs])) ht)
  have hr₀ : Real.exp (-s + truncationFiveLogRatio u s hs) = baseSeamRadius p₀.2.1 s := by
    rw [truncationFiveLogRatio, show -s + (Real.log (baseSeamRadius p₀.2.1 s) + s) =
      Real.log (baseSeamRadius p₀.2.1 s) by ring,
      Real.exp_log (baseSeamRadius_pos p₀.2.1.property s)]
  have hr : ‖q.2‖ = Real.exp (-s + v) := by
    rw [truncatedPolar_norm_snd, logarithmicShift_of_nonpos hv.le, sub_zero]
  have hle' : baseSeamRadius p.2.1 s ≤ baseSeamRadius p.2.1 p.2.2 := by
    rw [← hp, ← hr₀, hp, ← hy, hr]
    exact Real.exp_le_exp.mpr (by linarith)
  have hphase : u.2 = p.1 := by
    apply circle_eq_of_pos_mul_eq (Real.exp_pos _) (baseSeamRadius_pos p.2.1.property _)
    simpa only [q, truncatedPolar, outerSlotMap, seamFiveCoord, add_sub_cancel_left] using
      congrArg Prod.snd hc
  refine ⟨hphase.symm, Subtype.ext hp.symm, unitSigmoid_strictMono.le_iff_le.mp ?_, hv⟩
  unfold baseSeamRadius at hle'
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_right hle' (pantsTaper_pos p.2.1.property))
    (by norm_num)

/-- The radial and native normal parameters on the seam-5 overlap
(X Figure 3). -/
theorem truncatedSlotTwoFivePoint_seamFive_height (u : Torus) (s : ℝ) (hs : 4 < s)
    {t : ℝ} (ht : 0 ≤ t) {p : Domain}
    (he : truncatedSlotTwoFivePoint u s hs t = seamFiveCollar p) :
    ‖(seamFiveCoord p).1‖ = Real.exp s ∧ s ≤ p.2.2 := by
  obtain ⟨_, h₂, hh, _⟩ := truncatedSlotTwoFivePoint_seamFive_coordinates u s hs ht he
  refine ⟨?_, hh⟩
  change ‖seamFiveFiberMap p.2.1‖ = Real.exp s
  rw [h₂]
  exact (congrArg norm (truncationSeamFive_fiber u s hs)).trans (norm_outerFiber u s)

/-- Every point of the truncated arc in the seam-2 overlap has native
bar height at least the outward depth (X Figure 3). -/
theorem truncatedSlotTwoFivePoint_seamTwo_coordinates (u : Torus) (s : ℝ) (hs : 4 < s)
    {t : ℝ} (ht : t ≤ 1) {p : Domain}
    (he : truncatedSlotTwoFivePoint u s hs t = seamTwoCollar p) :
    p.1 = u.1 ∧ p.2.1 = (truncationSeamTwoAtOne u s hs).2.1 ∧ s ≤ p.2.2 ∧
      1 < truncationFiveTwoLogRatio u s hs t := by
  let v := truncationFiveTwoLogRatio u s hs t
  let q := truncatedPolar u s v
  have hq := polar_mem_five u hs v
  have hraw : (outerSlotCoordinates 1).symm q = seamTwoCoord p := by
    apply stationaryRegionOSpaceChart_symm_inj _ _ _ _ (rawSlotCoords q hq)
      (mem_region_target_two (seamTwoCoord_mem p))
    change slotTwoFiveChart.symm q = seamTwoChart.symm (seamTwoParam p) at he
    rwa [seamTwoParam_apply, seamTwoChart_symm_eq_region _ (seamTwoCoord_mem p)] at he
  have hc := slotCoords_of_raw_eq hraw
  have hp : q.2 = (p.2.1 : ℂ) - 1 := by rw [hc]; rfl
  have hn : ‖(p.2.1 : ℂ) - 1‖ < 1 / 4 := by
    have h : ‖q.2 - 0‖ < 1 / 4 := (slotTwoFiveChart_target ▸ hq).2.2
    simpa only [sub_zero, hp] using h
  have hx : ‖q.1‖ = fiberSeamRadius p.2.1 p.2.2 := by
    rw [hc]
    simp [outerSlotMap, seamTwoCoord,
      Real.norm_of_nonneg (fiberSeamRadius_pos p.2.1.property _).le]
  have hv : 1 < v := by
    have hlt := seamTwo_taper_at_one p hn
    rw [← hx, ← hp, truncatedPolar_norm_fst, truncatedPolar_norm_snd,
      ← Real.exp_add, Real.exp_lt_exp] at hlt
    linarith
  have hq2 : q.2 = (Real.exp (-s) : ℂ) * ↑u.2 := by
    simp only [q, truncatedPolar, logarithmicShift_of_one_le hv.le, sub_add_cancel]
  let p₀ := truncationSeamTwoAtOne u s hs
  have hp₀ : (p₀.2.1 : ℂ) = p.2.1 := by
    change 1 + (Real.exp (-s) : ℂ) * ↑u.2 = p.2.1
    rw [← hq2, hp, add_sub_cancel]
  have hle : v ≤ truncationTwoAtOneLogRatio u s hs := by
    have hnonneg : 0 ≤ truncationTwoAtOneLogRatio u s hs - truncationFiveLogRatio u s hs :=
      by linarith [truncationFiveLogRatio_neg u s hs, one_lt_truncationTwoAtOneLogRatio u s hs]
    dsimp only [v, truncationFiveTwoLogRatio]
    nlinarith [mul_le_mul_of_nonneg_left ht hnonneg]
  have hr₀ : Real.exp (-s - truncationTwoAtOneLogRatio u s hs) = fiberSeamRadius p₀.2.1 s := by
    rw [truncationTwoAtOneLogRatio, show -s - (-s - Real.log (fiberSeamRadius p₀.2.1 s)) =
      Real.log (fiberSeamRadius p₀.2.1 s) by ring,
      Real.exp_log (fiberSeamRadius_pos p₀.2.1.property s)]
  have hr : ‖q.1‖ = Real.exp (-s - v) := by
    rw [truncatedPolar_norm_fst, logarithmicShift_of_one_le hv.le]
  have hle' : fiberSeamRadius p.2.1 s ≤ fiberSeamRadius p.2.1 p.2.2 := by
    rw [← hp₀, ← hr₀, hp₀, ← hx, hr]
    exact Real.exp_le_exp.mpr (sub_le_sub_left hle _)
  have hphase : u.1 = p.1 := by
    apply circle_eq_of_pos_mul_eq (Real.exp_pos _) (fiberSeamRadius_pos p.2.1.property _)
    simpa only [q, truncatedPolar, outerSlotMap, seamTwoCoord, mul_inv, Circle.coe_inv, inv_inv,
      mul_comm] using congrArg Prod.fst hc
  refine ⟨hphase.symm, Subtype.ext hp₀.symm, unitSigmoid_strictMono.le_iff_le.mp ?_, hv⟩
  unfold fiberSeamRadius at hle'
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_right hle' (pantsTaper_pos p.2.1.property))
    (by norm_num)

/-- The radial and native normal parameters on the seam-2 overlap
of 2|5 (X Figure 3). -/
theorem truncatedSlotTwoFivePoint_seamTwo_height (u : Torus) (s : ℝ) (hs : 4 < s)
    {t : ℝ} (ht : t ≤ 1) {p : Domain}
    (he : truncatedSlotTwoFivePoint u s hs t = seamTwoCollar p) :
    ‖(p.2.1 : ℂ) - 1‖ = Real.exp (-s) ∧ s ≤ p.2.2 := by
  obtain ⟨_, hp, hh, _⟩ := truncatedSlotTwoFivePoint_seamTwo_coordinates u s hs ht he
  exact ⟨hp ▸ truncationSeamTwoAtOne_norm u s hs, hh⟩

/-- The 2|5 interface misses seam 1, whose fiber coordinate is close to 3
(X l.658–669 and Figure 3). -/
theorem disjoint_slotTwoFiveChart_seamOne :
    Disjoint slotTwoFiveChart.source (range seamOneCollar) := by
  rw [disjoint_left]
  rintro x hx ⟨p, he⟩
  let q := slotTwoFiveChart x
  have hq := slotTwoFiveChart.map_source hx
  have hr := outerSlotCoordinates_symm_mem 1 (slotTwoFiveChart_target ▸ hq)
  have hp := seamOneCoord_mem p
  have hraw : (outerSlotCoordinates 1).symm q = seamOneCoord p := by
    apply stationaryRegionOSpaceChart_symm_inj _ _ _ _ (rawSlotCoords q hq)
      (mem_region_target_one hp)
    change slotTwoFiveChart.symm q = _
    rw [slotTwoFiveChart.left_inv hx, ← he]
    exact seamOneChart_symm_eq_region _ hp
  have hfar : 8 < ‖(seamOneCoord p).1‖ := hraw ▸ hr.1
  have hbound := norm_sub_norm_le (seamOneCoord p).1 (3 : ℂ)
  norm_num at hbound
  linarith [hp.2.2, pantsTaper_lt_one (seamOneCoord p).2]

private theorem slotTwoFiveBase_mem {x : OSpace} (hx : x ∈ slotTwoFiveChart.source) :
    filledBase x ∈ baseEndAnnulus 1 := by
  have h := (slotTwoFiveChart_target ▸ slotTwoFiveChart.map_source hx).2
  change 0 < ‖(slotTwoFiveChart x).2 - 0‖ ∧ ‖(slotTwoFiveChart x).2 - 0‖ < 1 / 4 at h
  change 0 < ‖filledBase x - 1‖ ∧ ‖filledBase x - 1‖ < 1 / 4
  simpa only [slotTwoFiveChart_filledBase hx, add_sub_cancel_right, sub_zero] using h

/-- The two interfaces of polygon 3 occupy disjoint base annuli
in the original core (X Figure 3). -/
theorem disjoint_slotTwoFourChart_slotTwoFiveChart :
    Disjoint slotTwoFourChart.source slotTwoFiveChart.source := by
  rw [disjoint_left]
  intro x h₀ h₁
  have hb : filledBase x ∈ baseEndAnnulus 0 := by
    rw [slotTwoFourChart_filledBase h₀]
    exact (slotTwoFourChart_target ▸ slotTwoFourChart.map_source h₀).2
  exact (not_lt_of_ge (baseEndAnnulus_one_re (slotTwoFiveBase_mem h₁)).le)
    (baseEndAnnulus_zero_re hb)

/-- The 2|5 interface misses seam 4, whose base is near 0
(X l.658–669 and Figure 3). -/
theorem disjoint_slotTwoFiveChart_seamFour :
    Disjoint slotTwoFiveChart.source (range seamFourCollar) := by
  rw [disjoint_left]
  rintro x hx ⟨p, he⟩
  have hp := seamFourImage_subset_target (seamFourCoord_mem p)
  have h4 := filledBase_stationary_symm _ _ hp
  change filledBase (seamFourChart.symm (seamFourCoord p)) = _ at h4
  rw [← seamFourParam_apply] at h4
  change filledBase (seamFourCollar p) = _ at h4
  rw [he, seamFourParam_apply] at h4
  have h0 : filledBase x ∈ baseEndAnnulus 0 :=
    h4.symm ▸ (seamFourChart_target ▸ hp).2
  exact (not_lt_of_ge (baseEndAnnulus_one_re (slotTwoFiveBase_mem hx)).le)
    (baseEndAnnulus_zero_re h0)

open CableBar in
/-- Neither tapered cable end meets the 2|5 interface, since the stationary
fiber has modulus greater than 8 (X l.618–623 and Figure 3). -/
theorem disjoint_slotTwoFiveChart_taperedCable :
    Disjoint slotTwoFiveChart.source (attachment taperedEndCollars).source := by
  rw [disjoint_left]
  intro x hx hc
  have hg : (x, attachment taperedEndCollars x) ∈ OpenGlue.graph (attachment taperedEndCollars) :=
    ⟨hc, rfl⟩
  rw [attachment_graph] at hg
  let q := slotTwoFiveChart x
  have hq := slotTwoFiveChart.map_source hx
  have hf := (outerSlotCoordinates_symm_mem 1 (slotTwoFiveChart_target ▸ hq)).1
  rcases hg with ⟨p, hp⟩ | ⟨p, hp⟩
  · obtain ⟨v, hv⟩ := matchedEndCollars_left_subset ⟨p, congrArg Prod.fst hp⟩
    have hs := stationary_mem_seamSixRegion_of_eq _ _ (rawSlotCoords q hq)
      (seamSixProduct.symm v).property ((slotTwoFiveChart.left_inv hx).trans hv.symm)
    linarith [hs.1]
  · have hv := (seamSevenWeightedChart_stationary_coordinates _ _
      (taperedBlock_subset (taperedProduct p)) (rawSlotCoords q hq)
      ((congrArg Prod.fst hp).trans (slotTwoFiveChart.left_inv hx).symm)).2
    rw [seamSevenProductChart_target] at hv
    exact (not_lt_of_ge (by linarith [outerSlotFiber_fullTwist_norm hf] :
      (3 : ℝ) / 2 ≤ ‖((outerSlotCoordinates 1).symm q).1 - 2‖)) hv.1.2

/-- Neither attaching collar of bar 03 meets the 2|5 interface
(X l.649–669 and Figure 3). -/
theorem disjoint_slotTwoFiveChart_barZeroThree :
    Disjoint slotTwoFiveChart.source barZeroThreeMarkedSeamPair.chart.target := by
  rw [BarAttachment.SeamPair.target_eq_range, disjoint_left]
  rintro x hx ⟨p | p, he⟩
  · rw [barZeroThreeMarkedSeamPair_inl] at he
    let q := slotTwoFiveChart x
    have hq := slotTwoFiveChart.map_source hx
    have hfar := (outerSlotCoordinates_symm_mem 1 (slotTwoFiveChart_target ▸ hq)).1
    have hsmall := seamZeroBarCollar_stationary_bounds _ _ (rawSlotCoords q hq) p
      (he.trans (slotTwoFiveChart.left_inv hx).symm)
    linarith [hsmall.1]
  · rw [barZeroThreeMarkedSeamPair_inr] at he
    have hlarge := seamThreeBarCollar_base_bound
      (collarBelow barZeroThreeHeight (p.1, barZeroThreePantsSwap p.2.1, p.2.2))
    rw [he] at hlarge
    have hm := (slotTwoFiveBase_mem hx).2
    have ht := norm_sub_norm_le (filledBase x) (1 : ℂ)
    rw [norm_one] at ht
    linarith

end ExoticS4.KnotBar.PolygonThree
