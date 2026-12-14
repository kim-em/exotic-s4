import ExoticS4.Paper.Manifold.OuterSlots
import ExoticS4.Paper.Manifold.PolygonCap
import ExoticS4.Paper.Manifold.SeamBarCollars
import ExoticS4.Paper.Manifold.StationaryNodeSlit

/-!
# Radial coordinates on the 2|4 interface

The physical outer slot of polygon 3 is a product of punctured disks. Its two
logarithmic radii determine a common outward coordinate and the transverse
coordinate from seam 4 to seam 2 (X l.658–683 and 692–711).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar.PolygonThree

open BarPantsCollar PolygonCap

/-- The point of the outer slot with the given phases, total logarithmic radius,
and fraction of that radius in the first punctured disk (X l.658–669). -/
def slotPolar (u : Torus) (s t : ℝ) : ℂ × ℂ :=
  ((Real.exp (-s * t) : ℂ) * (u.1 : ℂ), (Real.exp (-s * (1 - t)) : ℂ) * (u.2 : ℂ))

theorem slotPolar_norm_fst (u : Torus) (s t : ℝ) :
    ‖(slotPolar u s t).1‖ = Real.exp (-s * t) := by
  simp [slotPolar, Complex.norm_exp]

theorem slotPolar_norm_snd (u : Torus) (s t : ℝ) :
    ‖(slotPolar u s t).2‖ = Real.exp (-s * (1 - t)) := by
  simp [slotPolar, Complex.norm_exp]

/-- A single cap radius on the slot and its two tapered overlaps (X l.692–711). -/
def slotCapRadius (p : ℂ × ℂ) : ℝ := (1 + ‖p.1‖ * ‖p.2‖) / 2

theorem slotCapRadius_polar (u : Torus) (s t : ℝ) :
    slotCapRadius (slotPolar u s t) = (1 + Real.exp (-s)) / 2 := by
  rw [slotCapRadius, slotPolar_norm_fst, slotPolar_norm_snd, ← Real.exp_add]
  ring_nf

/-- The common radius is smooth on the double punctured plane (X l.692–711). -/
theorem slotCapRadius_smooth :
    ContDiffOn ℝ ∞ slotCapRadius {p | p.1 ≠ 0 ∧ p.2 ≠ 0} := by
  intro p hp
  exact ((contDiffAt_const.add ((contDiff_fst.contDiffAt.norm ℝ hp.1).mul
    (contDiff_snd.contDiffAt.norm ℝ hp.2))).div_const 2).contDiffWithinAt

/-- All transverse coordinates at once give the same limit at the inner radius
as the logarithmic radius increases (X l.692–711). -/
theorem slotCapRadius_tendsto {ι : Type*} {l : Filter ι} (u : ι → Torus) (s t : ι → ℝ)
    (hs : Tendsto s l atTop) :
    Tendsto (fun i ↦ slotCapRadius (slotPolar (u i) (s i) (t i))) l (𝓝 (1 / 2)) := by
  simp_rw [slotCapRadius_polar]
  have he : Tendsto (fun i ↦ Real.exp (-s i)) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hs)
  simpa only [add_zero] using (tendsto_const_nhds.add he).div_const 2

private theorem exp_neg_lt_inv {s : ℝ} (hs : 4 * Real.log 1024 < s) :
    Real.exp (-s / 4) < 1 / 1024 := by
  rw [show (1 / 1024 : ℝ) = Real.exp (-Real.log 1024) by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]]
  exact Real.exp_lt_exp.mpr (by linarith)

/-- The closed transverse interval between the tapered overlaps is contained in
the actual slot coordinates (X l.658–669 and Figure 3). -/
theorem slotPolar_mem_target (u : Torus) {s t : ℝ} (hs : 4 * Real.log 1024 < s)
    (ht : t ∈ Icc (1 / 4 : ℝ) (3 / 4)) : slotPolar u s t ∈ slotTwoFourChart.target := by
  rw [slotTwoFourChart_target]
  have hpos : 0 < s := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 1024)]
  change (0 < ‖(slotPolar u s t).1‖ ∧ ‖(slotPolar u s t).1‖ < 1 / 8) ∧
    (0 < ‖(slotPolar u s t).2 - 0‖ ∧ ‖(slotPolar u s t).2 - 0‖ < 1 / 4)
  rw [sub_zero, slotPolar_norm_fst, slotPolar_norm_snd]
  exact ⟨⟨Real.exp_pos _, (Real.exp_le_exp.mpr (by nlinarith [ht.1, hpos])).trans_lt
      ((exp_neg_lt_inv hs).trans (by norm_num))⟩,
    ⟨Real.exp_pos _, (Real.exp_le_exp.mpr (by nlinarith [ht.2, hpos])).trans_lt
      ((exp_neg_lt_inv hs).trans (by norm_num))⟩⟩

/-- Both torus phases and the two real coordinates are retained by the slot
parametrization whenever the total logarithmic radius is positive. -/
theorem slotPolar_inj {u v : Torus} {s t s' t' : ℝ} (hs : 0 < s)
    (h : slotPolar u s t = slotPolar v s' t') : u = v ∧ s = s' ∧ t = t' := by
  have hr := congrArg slotCapRadius h
  simp only [slotCapRadius_polar] at hr
  have he : s = s' := neg_injective (Real.exp_injective (by linarith only [hr]))
  subst s'
  have hx := congrArg (fun p : ℂ × ℂ ↦ ‖p.1‖) h
  simp only [slotPolar_norm_fst] at hx
  have ht : t = t' := mul_left_cancel₀ (neg_ne_zero.mpr hs.ne') (Real.exp_injective hx)
  subst t'
  refine ⟨Prod.ext ?_ ?_, rfl, rfl⟩
  · exact Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
      (congrArg Prod.fst h))
  · exact Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
      (congrArg Prod.snd h))

private theorem pantsTaper_ge_near_zero (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) :
    ‖z‖ ^ 2 / 64 ≤ pantsTaper z := by
  have hsub : 1 / 2 ≤ ‖z - 1‖ := by
    linarith [show ‖(1 : ℂ)‖ - ‖z‖ ≤ ‖z - 1‖ by
      simpa only [norm_sub_rev] using norm_sub_norm_le (1 : ℂ) z, norm_one (α := ℂ)]
  have hsup : ‖z - 1‖ ≤ 3 / 2 := by linarith [norm_sub_le z (1 : ℂ), norm_one (α := ℂ)]
  rw [pantsTaper, le_div_iff₀ (pantsTaper_denom_pos z), sqNorm_eq, sqNorm_eq]
  have hx : 1 + ‖z‖ ^ 2 ≤ 2 := by
    nlinarith [mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hz)]
  have hy : 1 + ‖z - 1‖ ^ 2 ≤ 4 := by
    nlinarith [mul_nonneg (norm_nonneg (z - 1)) (sub_nonneg.mpr hsup)]
  have hd : (1 + ‖z‖ ^ 2) ^ 2 * (1 + ‖z - 1‖ ^ 2) ≤ 16 := by
    calc
      _ ≤ (2 : ℝ) ^ 2 * 4 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hx 2) hy (by positivity) (by positivity)
      _ = 16 := by norm_num
  calc
    _ ≤ ‖z‖ ^ 2 / 64 * 16 := mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ _ := by
      rw [show ‖z‖ ^ 2 / 64 * 16 = ‖z‖ ^ 2 * (1 / 4) by ring]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)

private theorem pantsTaper_ge_near_infinity (z : ℂ) (hz : 2 ≤ ‖z‖) :
    1 / (8 * ‖z‖ ^ 2) ≤ pantsTaper z := by
  have hsub : 1 ≤ ‖z - 1‖ := by linarith [norm_sub_norm_le z (1 : ℂ), norm_one (α := ℂ)]
  rw [pantsTaper, le_div_iff₀ (pantsTaper_denom_pos z), sqNorm_eq, sqNorm_eq,
    div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 8 * ‖z‖ ^ 2), one_mul]
  calc
    _ ≤ (2 * ‖z‖ ^ 2) ^ 2 * (2 * ‖z - 1‖ ^ 2) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) (by nlinarith) 2) (by nlinarith)
        (by positivity) (by positivity)
    _ = _ := by ring

private theorem exp_triple (s : ℝ) : Real.exp (-s * (3 / 4)) = Real.exp (-s / 4) ^ 3 := by
  rw [pow_succ, pow_two, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private theorem seamTwo_endpoint (u : Torus) {s : ℝ} (hs : 4 * Real.log 1024 < s) :
    (outerSlotCoordinates 0).symm (slotPolar u s (3 / 4)) ∈ seamTwoImage := by
  let p := slotPolar u s (3 / 4)
  let r := Real.exp (-s / 4)
  have hr : 0 < r := Real.exp_pos _
  have hsmall : r < 1 / 1024 := exp_neg_lt_inv hs
  have hy : ‖p.2‖ = r := by rw [slotPolar_norm_snd]; congr 1; ring
  have hx : ‖p.1‖ = r ^ 3 := (slotPolar_norm_fst u s _).trans (exp_triple s)
  change p.2 + 0 ∈ PantsShear.pants ∧ 16 < pantsTaper (p.2 + 0) * ‖p.1⁻¹‖
  rw [add_zero, norm_inv, hx]
  refine ⟨⟨norm_pos_iff.mp (hy.symm ▸ hr), fun h ↦ ?_⟩, ?_⟩
  · rw [h, norm_one] at hy
    linarith
  · rw [← div_eq_mul_inv, lt_div_iff₀ (pow_pos hr 3)]
    have ht := pantsTaper_ge_near_zero p.2 (by rw [hy]; linarith)
    rw [hy] at ht
    refine lt_of_lt_of_le ?_ ht
    nlinarith [mul_pos (sq_pos_of_pos hr) (sub_pos.mpr hsmall)]

private theorem seamFour_endpoint (u : Torus) {s : ℝ} (hs : 4 * Real.log 1024 < s) :
    (outerSlotCoordinates 0).symm (slotPolar u s (1 / 4)) ∈ seamFourImage := by
  let p := slotPolar u s (1 / 4)
  let r := Real.exp (-s / 4)
  have hr : 0 < r := Real.exp_pos _
  have hsmall : r < 1 / 1024 := exp_neg_lt_inv hs
  have hx : ‖p.1‖ = r := by rw [slotPolar_norm_fst]; congr 1; ring
  have hy : ‖p.2‖ = r ^ 3 := by rw [slotPolar_norm_snd, ← exp_triple]; congr 1; ring
  have hf : 8 < ‖p.1⁻¹‖ := by
    rw [norm_inv, hx, lt_inv_comm₀ (by norm_num) hr]
    linarith
  change p.1⁻¹ ∉ punctures ∧ 2 < ‖p.1⁻¹‖ ∧ 0 < ‖p.2 + 0‖ ∧
    ‖p.2 + 0‖ < 1 / 64 * pantsTaper (outerFiberInv p.1⁻¹)
  rw [add_zero, hy]
  have hf' : p.1⁻¹ ∉ punctures :=
    seamTwoFiber_notMem_punctures _ (show 5 < ‖p.1⁻¹‖ by linarith)
  refine ⟨hf', by linarith, pow_pos hr 3, ?_⟩
  have hz := norm_outerFiberInv (show 2 < ‖p.1⁻¹‖ by linarith)
  have ht := pantsTaper_ge_near_infinity (outerFiberInv p.1⁻¹) (by linarith [hz])
  have hu : ‖outerFiberInv p.1⁻¹‖ ≤ r⁻¹ := by rw [hz, norm_inv, hx]; linarith
  have hl : r ^ 2 / 8 ≤ 1 / (8 * ‖outerFiberInv p.1⁻¹‖ ^ 2) := by
    have hv : 0 < ‖outerFiberInv p.1⁻¹‖ := by linarith [hz]
    rw [le_div_iff₀ (by positivity : 0 < 8 * ‖outerFiberInv p.1⁻¹‖ ^ 2)]
    calc
      _ ≤ r ^ 2 / 8 * (8 * (r⁻¹) ^ 2) := by gcongr
      _ = 1 := by field_simp [hr.ne']
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (hl.trans ht) (by norm_num))
  nlinarith [mul_pos (sq_pos_of_pos hr) (sub_pos.mpr hsmall)]

/-- The inverse outer-slot coordinates in the original core (X Figure 3). -/
def slotTwoFourPoint (u : Torus) (s t : ℝ) : OSpace :=
  slotTwoFourChart.symm (slotPolar u s t)

theorem slotTwoFourPoint_mem_source (u : Torus) {s t : ℝ} (hs : 4 * Real.log 1024 < s)
    (ht : t ∈ Icc (1 / 4 : ℝ) (3 / 4)) : slotTwoFourPoint u s t ∈ slotTwoFourChart.source :=
  slotTwoFourChart.map_target (slotPolar_mem_target u hs ht)

/-- The native seam-4 parameter of the endpoint of the fixed-radius arc
and its coordinates before inversion of the outer fiber (X Figure 3). -/
theorem slotTwoFourPoint_seamFour_coordinates (u : Torus) {s : ℝ}
    (hs : 4 * Real.log 1024 < s) :
    ∃ p : Domain, seamFourCollar p = slotTwoFourPoint u s (1 / 4) ∧
      seamFourCoord p = (outerSlotCoordinates 0).symm (slotPolar u s (1 / 4)) := by
  let p := slotPolar u s (1 / 4)
  let q := (outerSlotCoordinates 0).symm p
  have hq : q ∈ seamFourParam.target := seamFourParam_target.symm ▸ seamFour_endpoint u hs
  have he := seamFourParam.right_inv hq
  exact ⟨seamFourParam.symm q, (congrArg seamFourChart.symm he).trans
    (slotTwoFourChart_symm_eq_seamFour p (slotTwoFourChart_target ▸
      slotPolar_mem_target u hs (by norm_num))).symm,
    (seamFourParam_apply _).symm.trans he⟩

/-- On the seam-4 end the fixed-radius arc meets the actual attaching collar. -/
theorem slotTwoFourPoint_seamFour (u : Torus) {s : ℝ} (hs : 4 * Real.log 1024 < s) :
    slotTwoFourPoint u s (1 / 4) ∈ range seamFourCollar :=
  Exists.imp (fun _ h ↦ h.1) (slotTwoFourPoint_seamFour_coordinates u hs)

/-- The fixed transverse fraction `1/4` enters seam 4 at negative native
height, even arbitrarily deep in the slot (X Figure 3). -/
theorem slotTwoFourPoint_seamFour_height_neg (u : Torus) {s : ℝ}
    (hs : 4 * Real.log 1024 < s) {p : Domain}
    (hp : seamFourCoord p = (outerSlotCoordinates 0).symm (slotPolar u s (1 / 4))) :
    p.2.2 < 0 := by
  let r := Real.exp (-s / 4)
  have hr : 0 < r := Real.exp_pos _
  have hsmall : r < 1 / 1024 := exp_neg_lt_inv hs
  have hx : ‖(slotPolar u s (1 / 4)).1‖ = r := by
    rw [slotPolar_norm_fst, mul_one_div]
  have hy : ‖(slotPolar u s (1 / 4)).2‖ = r ^ 3 := by
    rw [slotPolar_norm_snd, ← exp_triple, show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num]
  have hz : ‖(p.2.1 : ℂ)‖ + 2 = r⁻¹ := by
    simpa only [seamFourCoord, outerSlotCoordinates_symm_apply, outerSlotMap,
      norm_outerFiberMap p.2.1.property.1, norm_inv, hx] using
      congrArg (fun q : ℂ × ℂ ↦ ‖q.1‖) hp
  have hb : baseSeamRadius p.2.1 p.2.2 = r ^ 3 := by
    simpa only [seamFourCoord, outerSlotCoordinates_symm_apply, outerSlotMap, sub_neg_eq_add,
      add_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (baseSeamRadius_pos p.2.1.property p.2.2).le, Circle.norm_coe, mul_one, hy] using
      congrArg (fun q : ℂ × ℂ ↦ ‖q.2‖) hp
  have hinv : 1024 < r⁻¹ := (lt_inv_comm₀ (by norm_num) hr).mpr (by simpa using hsmall)
  have hz0 : 0 < ‖(p.2.1 : ℂ)‖ := by linarith
  have ht := pantsTaper_ge_near_infinity (p.2.1 : ℂ) (by linarith)
  have hlow : r ^ 2 / 8 ≤ pantsTaper p.2.1 :=
    le_trans (calc
      r ^ 2 / 8 = 1 / (8 * (r⁻¹) ^ 2) := by field_simp [hr.ne']
      _ ≤ 1 / (8 * ‖(p.2.1 : ℂ)‖ ^ 2) :=
        one_div_le_one_div_of_le (by positivity)
          (by gcongr; linarith)) ht
  have hm := mul_le_mul_of_nonneg_left hlow
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64) (unitSigmoid_pos p.2.2).le)
  rw [← baseSeamRadius, hb] at hm
  have hσ : unitSigmoid p.2.2 ≤ 512 * r := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
    linear_combination 512 * hm
  exact unitSigmoid_strictMono.lt_iff_lt.mp (calc
    unitSigmoid p.2.2 ≤ 512 * r := hσ
    _ < unitSigmoid 0 := by norm_num [unitSigmoid]; linarith)

/-- On the seam-2 end the same arc meets the other actual attaching collar. -/
theorem slotTwoFourPoint_seamTwo (u : Torus) {s : ℝ} (hs : 4 * Real.log 1024 < s) :
    slotTwoFourPoint u s (3 / 4) ∈ range seamTwoCollar := by
  let p := slotPolar u s (3 / 4)
  let q := (outerSlotCoordinates 0).symm p
  have hq : q ∈ seamTwoParam.target := seamTwoParam_target.symm ▸ seamTwo_endpoint u hs
  refine ⟨seamTwoParam.symm q, ?_⟩
  change seamTwoChart.symm (seamTwoParam (seamTwoParam.symm q)) = slotTwoFourChart.symm p
  rw [seamTwoParam.right_inv hq]
  exact (slotTwoFourChart_symm_eq_seamTwo p (slotTwoFourChart_target ▸
    slotPolar_mem_target u hs (by norm_num))).symm

private theorem slotPolar_smooth_transverse (u : Torus) (s : ℝ) :
    ContDiff ℝ ∞ (slotPolar u s) := by
  exact ((Complex.ofRealCLM.contDiff.comp (by fun_prop :
    ContDiff ℝ ∞ (fun t : ℝ ↦ Real.exp (-s * t)))).mul contDiff_const).prodMk
    ((Complex.ofRealCLM.contDiff.comp (by fun_prop :
    ContDiff ℝ ∞ (fun t : ℝ ↦ Real.exp (-s * (1 - t))))).mul contDiff_const)

attribute [local instance] finrank_real_complex_fact'

/-- The physical arc from seam 4 to seam 2 is smooth and lies at one radial level
throughout the original core. -/
theorem slotTwoFourPoint_smooth (u : Torus) {s : ℝ} (hs : 4 * Real.log 1024 < s) :
    ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ℂ × ℂ) ∞ (slotTwoFourPoint u s) (Icc (1 / 4) (3 / 4)) :=
  slotTwoFourChart_smooth.2.comp (slotPolar_smooth_transverse u s).contMDiff.contMDiffOn
    (fun _ ht ↦ slotPolar_mem_target u hs ht)

private def transversePath (u : Torus) (s : ℝ) :
    Path (slotPolar u s (1 / 4)) (slotPolar u s (3 / 4)) where
  toFun t := slotPolar u s (1 / 4 + (t : ℝ) / 2)
  continuous_toFun := (slotPolar_smooth_transverse u s).continuous.comp (by fun_prop)
  source' := by norm_num
  target' := by norm_num

/-- The arc across 2|4, directed from the external match of bar 45 towards the
self-match of bar 12 (X l.658–669 and Figure 3). -/
def slotTwoFourArc (u : Torus) {s : ℝ} (hs : 4 * Real.log 1024 < s) :
    Path (slotTwoFourPoint u s (1 / 4)) (slotTwoFourPoint u s (3 / 4)) :=
  pathOn (transversePath u s) slotTwoFourChart.continuousOn_symm fun t ↦
    slotPolar_mem_target u hs ⟨by linarith [t.property.1], by linarith [t.property.2]⟩

theorem slotTwoFourArc_apply (u : Torus) {s : ℝ} (hs : 4 * Real.log 1024 < s) (t : I) :
    slotTwoFourArc u hs t = slotTwoFourPoint u s (1 / 4 + (t : ℝ) / 2) := rfl

/-- The base coordinate on 2|4 is the second punctured-disk coordinate (X l.658–669). -/
theorem slotTwoFourPoint_filledBase (u : Torus) {s t : ℝ} (hs : 4 * Real.log 1024 < s)
    (ht : t ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    filledBase (slotTwoFourPoint u s t) = (slotPolar u s t).2 := by
  let p := slotPolar u s t
  have hp := slotTwoFourChart_target ▸ slotPolar_mem_target u hs ht
  let q := (outerSlotCoordinates 0).symm p
  let e := stationaryRegionOSpaceChart (outerSlotRegion 0) (outerSlotRegion_fixed 0)
  have hq := outerSlotCoordinates_symm_mem 0 hp
  have hq' : q ∈ e.target :=
    (outerSlotRaw_target 0 (fun _ hw ↦ baseEndAnnulus_zero_avoids hw)).symm ▸ hq
  change filledBase (e.symm q) = p.2
  rw [filledBase_stationary_symm (outerSlotRegion 0) (outerSlotRegion_fixed 0) hq']
  simp [q, outerSlotMap]

/-- At the inner cap radius the 2|4 arc has no limit in the original core,
uniformly in its two phases and transverse position. -/
theorem slotTwoFourPoint_no_core_limit {ι : Type*} {l : Filter ι} [NeBot l]
    (u : ι → Torus) (s t : ι → ℝ) (hs : Tendsto s l atTop)
    (ht : ∀ᶠ i in l, t i ∈ Icc (1 / 4 : ℝ) (3 / 4)) (x : OSpace) :
    ¬ Tendsto (fun i ↦ slotTwoFourPoint (u i) (s i) (t i)) l (𝓝 x) := by
  intro hx
  have he : Tendsto (fun i ↦ -s i / 4) l atBot := by
    refine tendsto_atBot.mpr (fun b ↦ ?_)
    filter_upwards [tendsto_atTop.mp hs (-4 * b)] with i hi
    linarith
  have hb : Tendsto (fun i ↦ filledBase (slotTwoFourPoint (u i) (s i) (t i))) l (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr (fun ε hε ↦ ?_)
    filter_upwards [ht, tendsto_atTop.mp hs (4 * Real.log 1024 + 1),
      (Real.tendsto_exp_atBot.comp he).eventually_lt_const hε] with i hi hsi hEi
    have hdeep : 4 * Real.log 1024 < s i := by linarith only [hsi]
    rw [dist_zero_right, slotTwoFourPoint_filledBase (u i) hdeep hi, slotPolar_norm_snd]
    have hpos : 0 < s i := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 1024)]
    exact (Real.exp_le_exp.mpr (by nlinarith [hi.2, hpos])).trans_lt hEi
  exact filledBase_ne_zero x
    (tendsto_nhds_unique (filledBase.continuous.continuousAt.tendsto.comp hx) hb)

/-- At the outer end of seam 4 the actual slot coordinates are the reciprocal
of the stationary fiber and the original base (X l.588–589 and 661–669). -/
theorem slotTwoFourChart_seamFour (p : Domain) (hp : 6 < ‖(p.2.1 : ℂ)‖) :
    let q := outerSlotMap 0 (seamFourCoord p)
    q ∈ slotTwoFourChart.target ∧ slotTwoFourChart (seamFourCollar p) = q := by
  let q := outerSlotMap 0 (seamFourCoord p)
  have hf : 8 < ‖(seamFourCoord p).1‖ := by
    change 8 < ‖outerFiberMap p.2.1‖
    rw [norm_outerFiberMap p.2.1.property.1]
    linarith
  have hb : ‖(seamFourCoord p).2‖ = baseSeamRadius p.2.1 p.2.2 := by
    simp [seamFourCoord, Real.norm_of_nonneg (baseSeamRadius_pos p.2.1.property p.2.2).le]
  have hq : q ∈ slotTwoFourChart.target := by
    rw [slotTwoFourChart_target]
    change (0 < ‖(seamFourCoord p).1⁻¹‖ ∧ ‖(seamFourCoord p).1⁻¹‖ < 1 / 8) ∧
      (0 < ‖(seamFourCoord p).2 - 0 - 0‖ ∧ ‖(seamFourCoord p).2 - 0 - 0‖ < 1 / 4)
    rw [sub_zero, sub_zero, norm_inv, hb]
    exact ⟨⟨inv_pos.mpr (by linarith), by rwa [one_div, inv_lt_inv₀ (by linarith) (by norm_num)]⟩,
      baseSeamRadius_pos p.2.1.property p.2.2,
      (baseSeamRadius_lt_bound p.2.1.property p.2.2).trans (by linarith [pantsTaper_lt_one p.2.1])⟩
  have hq' : (outerSlotCoordinates 0).symm q = seamFourCoord p := by
    simp [q, outerSlotMap]
  have he : slotTwoFourChart.symm q = seamFourCollar p := by
    rw [slotTwoFourChart_symm_eq_seamFour q (slotTwoFourChart_target ▸ hq), hq']
    change seamFourChart.symm (seamFourCoord p) = seamFourChart.symm (seamFourParam p)
    rw [seamFourParam_apply]
  exact ⟨hq, he ▸ slotTwoFourChart.right_inv hq⟩

/-- The other overlap has the positive seam-2 fiber as the first phase and
the pants coordinate as the second punctured-disk coordinate (X l.661–669). -/
theorem slotTwoFourChart_seamTwo (p : Domain) (hp : ‖(p.2.1 : ℂ)‖ < 1 / 4) :
    slotTwoFourChart (seamTwoCollar p) =
      ((fiberSeamRadius p.2.1 p.2.2 : ℂ) * (p.1 : ℂ), (p.2.1 : ℂ)) := by
  let q := outerSlotMap 0 (seamTwoCoord p)
  have hqeq : q = ((fiberSeamRadius p.2.1 p.2.2 : ℂ) * (p.1 : ℂ), (p.2.1 : ℂ)) := by
    simp [q, outerSlotMap, seamTwoCoord, mul_comm]
  have hr := fiberSeamRadius_pos p.2.1.property p.2.2
  have hq : q ∈ slotTwoFourChart.target := by
    rw [hqeq, slotTwoFourChart_target]
    refine ⟨?_, ?_⟩
    · change 0 < ‖(fiberSeamRadius p.2.1 p.2.2 : ℂ) * (p.1 : ℂ)‖ ∧ _
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one]
      exact ⟨hr, (fiberSeamRadius_lt_bound p.2.1.property p.2.2).trans
        (by linarith [pantsTaper_lt_one p.2.1])⟩
    · exact ⟨by simpa only [sub_zero] using norm_pos_iff.mpr p.2.1.property.1,
        by simpa only [sub_zero] using hp⟩
  have he : slotTwoFourChart.symm q = seamTwoCollar p := by
    rw [slotTwoFourChart_symm_eq_seamTwo q (slotTwoFourChart_target ▸ hq)]
    change seamTwoChart.symm ((outerSlotCoordinates 0).symm q) =
      seamTwoChart.symm (seamTwoParam p)
    rw [seamTwoParam_apply]
    apply congrArg seamTwoChart.symm
    simp [q, outerSlotMap]
  exact (he ▸ slotTwoFourChart.right_inv hq).trans hqeq

/-- Both incident seam overlaps use the same slot radius. On seam 2 it is
the product of the tapered fiber radius with the modulus of the base. -/
theorem slotCapRadius_seamTwo (p : Domain) (hp : ‖(p.2.1 : ℂ)‖ < 1 / 4) :
    slotCapRadius (slotTwoFourChart (seamTwoCollar p)) =
      (1 + fiberSeamRadius p.2.1 p.2.2 * ‖(p.2.1 : ℂ)‖) / 2 := by
  rw [slotTwoFourChart_seamTwo p hp]
  simp [slotCapRadius, Real.norm_of_nonneg (fiberSeamRadius_pos p.2.1.property p.2.2).le]

/-- On the seam-4 overlap the slot radius depends on both the reciprocal
fiber radius and the tapered base radius. -/
theorem slotCapRadius_seamFour (p : Domain) (hp : 6 < ‖(p.2.1 : ℂ)‖) :
    slotCapRadius (slotTwoFourChart (seamFourCollar p)) =
      (1 + (‖(p.2.1 : ℂ)‖ + 2)⁻¹ * baseSeamRadius p.2.1 p.2.2) / 2 := by
  rw [(slotTwoFourChart_seamFour p hp).2]
  simp [slotCapRadius, outerSlotMap, seamFourCoord, norm_outerFiberMap p.2.1.property.1,
    Real.norm_of_nonneg (baseSeamRadius_pos p.2.1.property p.2.2).le]

/-- Approaching the outer puncture in seam 4 sends the slot radius to the
inner circle, even at bounded native height. -/
theorem slotCapRadius_seamFour_tendsto {ι : Type*} {l : Filter ι} (p : ι → Domain)
    (hp : Tendsto (fun i ↦ ‖((p i).2.1 : ℂ)‖) l atTop) :
    Tendsto (fun i ↦ slotCapRadius (slotTwoFourChart (seamFourCollar (p i)))) l (𝓝 (1 / 2)) := by
  have htop : Tendsto (fun i ↦ ‖((p i).2.1 : ℂ)‖ + 2) l atTop := by
    refine tendsto_atTop.mpr fun r ↦ ?_
    filter_upwards [tendsto_atTop.mp hp r] with i hi
    linarith
  have hinv : Tendsto (fun i ↦ (‖((p i).2.1 : ℂ)‖ + 2)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp htop
  have hprod : Tendsto (fun i ↦ (‖((p i).2.1 : ℂ)‖ + 2)⁻¹ *
      baseSeamRadius (p i).2.1 (p i).2.2) l (𝓝 0) := by
    refine squeeze_zero (fun i ↦ by positivity [baseSeamRadius_pos (p i).2.1.property (p i).2.2])
      (fun i ↦ ?_) (by simpa only [zero_mul] using hinv.mul_const (1 / 64 : ℝ))
    exact mul_le_mul_of_nonneg_left
      ((baseSeamRadius_lt_bound (p i).2.1.property (p i).2.2).le.trans
        (by linarith [pantsTaper_lt_one (p i).2.1])) (by positivity)
  have hlim : Tendsto (fun i ↦ (1 + (‖((p i).2.1 : ℂ)‖ + 2)⁻¹ *
      baseSeamRadius (p i).2.1 (p i).2.2) / 2) l (𝓝 (1 / 2)) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hprod).div_const 2
  refine hlim.congr' ?_
  filter_upwards [tendsto_atTop.mp hp 7] with i hi
  exact (slotCapRadius_seamFour (p i) (by linarith)).symm

theorem seamFour_no_core_limit_at_outer_puncture {ι : Type*} {l : Filter ι} [NeBot l]
    (p : ι → Domain) (hp : Tendsto (fun i ↦ ‖((p i).2.1 : ℂ)‖) l atTop) (x : OSpace) :
    ¬ Tendsto (fun i ↦ seamFourCollar (p i)) l (𝓝 x) := by
  intro hx
  have hb : Tendsto (fun i ↦ ‖filledBase (seamFourCollar (p i))‖) l (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [zero_mul] using (tendsto_inv_atTop_zero.comp hp).mul_const (1 / 64 : ℝ))
    filter_upwards [tendsto_atTop.mp hp 1] with i hi
    have hq := seamFourImage_subset_target (seamFourCoord_mem (p i))
    have hb := filledBase_stationary_symm _ _ hq
    change filledBase (seamFourChart.symm (seamFourCoord (p i))) = _ at hb
    rw [← seamFourParam_apply] at hb
    change filledBase (seamFourCollar (p i)) = _ at hb
    rw [hb, seamFourParam_apply]
    have hr := baseSeamRadius_pos (p i).2.1.property (p i).2.2
    rw [show ‖(seamFourCoord (p i)).2‖ = baseSeamRadius (p i).2.1 (p i).2.2 by
      simp [seamFourCoord, Real.norm_of_nonneg hr.le]]
    apply le_trans (baseSeamRadius_lt_bound (p i).2.1.property (p i).2.2).le
    rw [mul_comm (1 / 64 : ℝ), mul_le_mul_iff_left₀ (by norm_num : 0 < (1 / 64 : ℝ))]
    change pantsTaper ((p i).2.1 : ℂ) ≤ ‖((p i).2.1 : ℂ)‖⁻¹
    rw [← one_div, le_div_iff₀ (by linarith only [hi])]
    have hn := pantsTaper_nonneg ((p i).2.1 : ℂ)
    exact (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖((p i).2.1 : ℂ)‖ - 1)]) hn).trans
      (pantsTaper_mul_norm_sq_le_one _)
  exact filledBase_ne_zero x (norm_eq_zero.mp (tendsto_nhds_unique
    ((continuous_norm.comp filledBase.continuous).continuousAt.tendsto.comp hx) hb))

end ExoticS4.KnotBar.PolygonThree
