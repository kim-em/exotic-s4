import ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialOpenOuterWall
import ExoticS4.Paper.Manifold.SatelliteIntrinsicFullOuterSeam
import ExoticS4.Paper.Manifold.SatelliteRadialOuterNativeTransition

/-!
# Outer-rim coordinates of the rescaled radial standard comparison

On the untwisted lower outer seam, the opened square has the same parameter
speed along the end and wall edges. The corresponding physical normal
derivatives in the rounded outer strip can be compared at the chord
coordinate one third (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883).
-/

open TauCeti Set Filter Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open EndPantsAnnuli SeparatingSlit DrilledTube CornerRounding StandardMarking
open AnnulusEndpoint BarAtlas SmoothRadialModel

open private trace trace_on_end trace_on_outer from ExoticS4.Paper.Manifold.SatelliteCutPantsStrips
open private outerWall_place outerWall_rescaling
  from ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialOpenOuterWall
open private turn from ExoticS4.Paper.Manifold.SatelliteRoundedCuff

/-- The selected rim angle at the lower end of the untwisted outer wall
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def radialOuterSeamAngle : Circle := corePhase true (1 / 3)

private theorem radialOuterSeamAngle_re : (radialOuterSeamAngle : ℂ).re = 1 / 6 := by
  rw [radialOuterSeamAngle, corePhase, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  simp only [CornerRounding.sign, ite_true, one_mul]
  rw [Real.cos_arccos (by norm_num) (by norm_num)]
  norm_num

/-- A signed neighborhood in the open perimeter parameter at the lower outer corner
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def radialOuterSeamInterval : Set ℝ := Ioo (-(1 / 1024)) (1 / 1024)

private def outerSeamLevel (d : radialOuterSeamInterval) : Height :=
  ⟨d.val - 1 / 2, by constructor <;> linarith [d.property.1, d.property.2]⟩

private def outerSeamStrip (d : radialOuterSeamInterval) : stripSide false :=
  ⟨(radialOuterSeamAngle, outerSeamLevel d), by
    rintro ⟨h, _⟩
    change 1 / 4 ≤ (radialOuterSeamAngle : ℂ).re at h
    rw [radialOuterSeamAngle_re] at h
    norm_num at h⟩

private def outerSeamRadius (d : radialOuterSeamInterval) : I :=
  ⟨1 + min d.val 0, by
    constructor
    · have h : -(1 / 1024 : ℝ) ≤ min d.val 0 :=
        le_min d.property.1.le (by norm_num)
      linarith
    · linarith [min_le_right d.val 0]⟩

private def outerSeamHeight (d : radialOuterSeamInterval) : I :=
  ⟨max d.val 0, le_max_right _ _, max_le (by linarith [d.property.2]) zero_le_one⟩

private theorem outerSeam_rim (d : radialOuterSeamInterval) :
    (openRimParam (outerSeamLevel d)).val = (outerSeamRadius d, outerSeamHeight d) := by
  apply Prod.ext <;> apply Subtype.ext
  · change (trace (d.val - 1 / 2)).1 = 1 + min d.val 0
    by_cases h : d.val ≤ 0
    · rw [min_eq_left h]
      have he : d.val - 1 / 2 = 1 + d.val - 3 / 2 := by ring
      rw [he, ← show (if false then 3 / 2 - (1 + d.val) else (1 + d.val) - 3 / 2) =
        1 + d.val - 3 / 2 from rfl, trace_on_end false _ ⟨by linarith [d.property.1], by linarith⟩]
    · rw [min_eq_right (le_of_not_ge h),
        trace_on_outer _ ⟨le_of_not_ge h, by linarith [d.property.2]⟩]
      norm_num
  · change (trace (d.val - 1 / 2)).2 = max d.val 0
    by_cases h : d.val ≤ 0
    · rw [max_eq_right h]
      have he : d.val - 1 / 2 = 1 + d.val - 3 / 2 := by ring
      rw [he, ← show (if false then 3 / 2 - (1 + d.val) else (1 + d.val) - 3 / 2) =
        1 + d.val - 3 / 2 from rfl, trace_on_end false _ ⟨by linarith [d.property.1], by linarith⟩]
      rfl
    · rw [max_eq_left (le_of_not_ge h),
        trace_on_outer _ ⟨le_of_not_ge h, by linarith [d.property.2]⟩]

private theorem outerSeamRadius_ge (d : radialOuterSeamInterval) :
    1 / 6 ≤ (outerSeamRadius d : ℝ) := by
  have h : -(1 / 1024 : ℝ) ≤ min d.val 0 := le_min d.property.1.le (by norm_num)
  change 1 / 6 ≤ 1 + min d.val 0
  linarith

private def outerSeamPhysical (p : ℕ) (hp : Odd p) (d : radialOuterSeamInterval) :
    boundaryFaces p hp :=
  (stripHomeomorph p hp 0 false (outerSeamStrip d)).val

private theorem outerSeamPhysical_mem (p : ℕ) (hp : Odd p)
    (e : ℂ ≃ₘ[ℝ] ℂ) (d : radialOuterSeamInterval) :
    outerSeamPhysical p hp d ∈ (normalizedChart p hp 0 0 false e).source := by
  rw [normalizedChart_source, ← physicalAmbient_initial p hp 0 (outerSeamPhysical p hp d)]
  exact (roundCutSide p hp 0 0 false (stripHomeomorph p hp 0 false (outerSeamStrip d))).property

/-- Given a plane diffeomorphism fixing `0` and `1`, the normalized standard pants point
at the given opened-square parameter
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def radialOuterSeamPantsPoint (p : ℕ) (hp : Odd p)
    (e : ℂ ≃ₘ[ℝ] ℂ) (e₀ : e 0 = 0) (e₁ : e 1 = 1) (d : radialOuterSeamInterval) :
    planarPants :=
  ⟨normalizedChart p hp 0 0 false e (outerSeamPhysical p hp d), by
    change _ ∈ PantsShear.pants
    rw [← normalizedChart_target p hp 0 0 false e e₀ e₁]
    exact (normalizedChart p hp 0 0 false e).map_source (outerSeamPhysical_mem p hp e d)⟩

/-- The real extension of the normalized opened-square curve near the lower outer seam
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def radialOuterSeamPantsCurve (e : ℂ ≃ₘ[ℝ] ℂ) (d : ℝ) : ℂ :=
  e ((1 - sectorCollapse ((((2 + (d - 1 / 2)) / (2 - (d - 1 / 2)) : ℝ) : ℂ) *
    (radialOuterSeamAngle : ℂ)))⁻¹)

/-- Given a plane diffeomorphism fixing `0` and `1`, the opened-square curve at the outer seam
uses the unchanged angular coordinate and the smooth normalized Möbius parameter
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem radialOuterSeamPantsPoint_coe (p : ℕ) (hp : Odd p)
    (e : ℂ ≃ₘ[ℝ] ℂ) (e₀ : e 0 = 0) (e₁ : e 1 = 1) (d : radialOuterSeamInterval) :
    (radialOuterSeamPantsPoint p hp e e₀ e₁ d).val = radialOuterSeamPantsCurve e d.val := by
  change _ = e ((1 - sectorCollapse ((endRadius (outerSeamLevel d) : ℂ) *
    (radialOuterSeamAngle : ℂ)))⁻¹)
  let v := outerSeamStrip d
  let y := stripHomeomorph p hp 0 false v
  have hs : (physicalAmbient p hp 0 0).symm y.val = y.val := by
    rw [Homeomorph.symm_apply_eq, physicalAmbient_initial]
  change e (planarChart p hp 0 false ((physicalAmbient p hp 0 0).symm y.val)) = _
  rw [hs, planarChart_apply p hp 0 false y]
  apply congrArg e
  exact (inv_inv (planarEquiv p hp 0 false y).val).symm.trans
    (congrArg (·⁻¹) (planarEquiv_reciprocal p hp 0 false v))

open private sector_radial from ExoticS4.Paper.Manifold.SatelliteCutPantsPlane

/-- The normalized source curve is smooth across the opened-square seam
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem radialOuterSeamPantsCurve_smooth (e : ℂ ≃ₘ[ℝ] ℂ) :
    ContDiffAt ℝ ∞ (radialOuterSeamPantsCurve e) 0 := by
  let r (d : ℝ) := (2 + (d - 1 / 2)) / (2 - (d - 1 / 2))
  have hr : ContDiffAt ℝ ∞ r 0 := by
    dsimp [r]
    fun_prop (disch := norm_num)
  let c (d : ℝ) := (r d : ℂ) * (radialOuterSeamAngle : ℂ)
  have hc : ContDiffAt ℝ ∞ c 0 :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hr).mul contDiffAt_const
  have hn : c 0 ∉ sector := by
    intro hm
    have hh := ((sector_radial (show 0 < r 0 by norm_num [r]) radialOuterSeamAngle).mp hm).2.2
    rw [radialOuterSeamAngle_re] at hh
    norm_num at hh
  have hne : 1 - sectorCollapse (c 0) ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hn ((sectorCollapse_eq_one _).mp h.symm))
  have hs := (contDiffAt_const (c := (1 : ℂ))).sub (sectorCollapse_smooth.contDiffAt.comp 0 hc)
  exact e.contMDiff.contDiff.contDiffAt.comp 0 (hs.inv hne)

private def outerSeamAngleParameter : ℝ := Real.arccos ((1 / 3 : ℝ) / 2)

private theorem exp_outerSeamAngleParameter :
    Circle.exp outerSeamAngleParameter = radialOuterSeamAngle := by
  simp [outerSeamAngleParameter, radialOuterSeamAngle, corePhase, CornerRounding.sign]

private theorem outerSeamSlopes :
    RadialAngle.slopeB false outerSeamAngleParameter <
      RadialAngle.slopeA false outerSeamAngleParameter := by
  rw [RadialAngle.slopeB_lt_slopeA_iff_facing, exp_outerSeamAngleParameter]
  change (radialOuterSeamAngle : ℂ).re < 1 / 4
  rw [radialOuterSeamAngle_re]
  norm_num

private theorem outerSeamRadiusAtOne : RadialAngle.radius false outerSeamAngleParameter 1 = 2 := by
  rw [RadialAngle.radius_one, RadialAngle.outerSlopeRadius, max_eq_left outerSeamSlopes.le,
    RadialAngle.slopeA, ← RadialAngle.rimRadius_exp, RadialCollar.rimRadius]
  norm_num

private def outerSeamPantsDepth (d : ℝ) : ℝ :=
  RadialAngle.radius false outerSeamAngleParameter (1 + d) - 2

/-- The signed native depth along the normalized opened-square curve.
Negative parameter enters the pants, and positive parameter enters the wall
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def radialOuterSeamDepth (d : ℝ) : ℝ :=
  if d ≤ 0 then outerSeamPantsDepth d else (2 * Real.pi - 1) * d

private theorem outerSeamPantsDepth_deriv : HasDerivAt outerSeamPantsDepth (1 / 8) 0 := by
  have h := RadialAngle.hasDerivAt_radius_one_of_slopes_ne false outerSeamSlopes.ne'
  have hg := (hasDerivAt_id (0 : ℝ)).const_add 1
  have h' := (show HasDerivAt (RadialAngle.radius false outerSeamAngleParameter) (1 / 8)
    (1 + (0 : ℝ)) by simpa only [add_zero] using h).comp 0 hg
  change HasDerivAt (fun d : ℝ ↦ RadialAngle.radius false outerSeamAngleParameter (1 + d) - 2) _ _
  simpa only [Function.comp_def, id_eq, mul_one] using h'.sub_const 2

private theorem radialOuterSeamDepth_zero : radialOuterSeamDepth 0 = 0 := by
  simp [radialOuterSeamDepth, outerSeamPantsDepth, outerSeamRadiusAtOne]

/-- The opened-square end edge has native signed-depth derivative one eighth
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem radialOuterSeamDepth_left :
    HasDerivWithinAt radialOuterSeamDepth (1 / 8) (Iic 0) 0 := by
  apply outerSeamPantsDepth_deriv.hasDerivWithinAt.congr_of_mem
  · intro d hd
    exact ite_eq_left hd
  · exact show (0 : ℝ) ≤ 0 from le_rfl

/-- The adjoining wall edge has native signed-depth derivative equal to the
complementary angular length
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem radialOuterSeamDepth_right :
    HasDerivWithinAt radialOuterSeamDepth (2 * Real.pi - 1) (Ici 0) 0 := by
  have h : HasDerivAt (fun d : ℝ ↦ (2 * Real.pi - 1) * d) (2 * Real.pi - 1) 0 := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi - 1)
  apply h.hasDerivWithinAt.congr_of_mem
  · intro d hd
    rcases (show 0 ≤ d from hd).eq_or_lt with he | he
    · subst d
      rw [mul_zero, radialOuterSeamDepth_zero]
    · exact ite_eq_right he.not_ge
  · exact show (0 : ℝ) ≤ 0 from le_rfl

/-- The physical signed depth on the two sides of the lower outer seam
has unequal derivatives in the standard opened-square coordinate
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem radialOuterSeamDepth_not_differentiable :
    ¬ DifferentiableAt ℝ radialOuterSeamDepth 0 := by
  intro hd
  have hl := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _
    hd.hasDerivAt.hasDerivWithinAt radialOuterSeamDepth_left
  have hr := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _
    hd.hasDerivAt.hasDerivWithinAt radialOuterSeamDepth_right
  linarith [Real.pi_gt_three]

private theorem eventually_outerSeamDepth_small :
    ∀ᶠ d : ℝ in 𝓝 0, |radialOuterSeamDepth d| < 1 / 32 := by
  have hl : ∀ᶠ d : ℝ in 𝓝 0, |outerSeamPantsDepth d| < 1 / 32 := by
    apply outerSeamPantsDepth_deriv.continuousAt.abs.preimage_mem_nhds (isOpen_Iio.mem_nhds ?_)
    change |outerSeamPantsDepth 0| < 1 / 32
    norm_num [outerSeamPantsDepth, outerSeamRadiusAtOne]
  have hc : Continuous (fun d : ℝ ↦ (2 * Real.pi - 1) * d) := continuous_const.mul continuous_id
  have hr : ∀ᶠ d : ℝ in 𝓝 0, |(2 * Real.pi - 1) * d| < 1 / 32 :=
    (hc.continuousAt (x := 0)).abs.preimage_mem_nhds
      (isOpen_Iio.mem_nhds (show |(2 * Real.pi - 1) * 0| < 1 / 32 by norm_num))
  filter_upwards [hl, hr] with d hd hd'
  unfold radialOuterSeamDepth
  split_ifs <;> assumption

open private stripToPolar from ExoticS4.Paper.Manifold.SatelliteCutPantsStrips

set_option maxRecDepth 4096 in
private theorem outerSeam_rescaled_placement (p : ℕ) (hp : Odd p) (d : radialOuterSeamInterval) :
    let a := (placementHomeomorph p hp 0).symm
      (radialRescaledPhysicalBoundary p hp 0 0 (outerSeamPhysical p hp d))
    a.val = ((smoothHalfAnnulus false (radialOuterSeamAngle, outerSeamRadius d)).val,
      outerSeamHeight d) := by
  let v := stripToPolar false (outerSeamStrip d)
  have hv : v.val = ((radialOuterSeamAngle, outerSeamRadius d), outerSeamHeight d) := by
    change ((radialOuterSeamAngle, (openRimParam (outerSeamLevel d)).val.1),
      (openRimParam (outerSeamLevel d)).val.2) = _
    rw [outerSeam_rim d]
  have hr : 1 / 6 ≤ (v.val.1.2 : ℝ) := by
    rw [hv]
    exact outerSeamRadius_ge d
  change ((placementHomeomorph p hp 0).symm
    (radialRescaledPhysicalBoundary p hp 0 0 ((polarHomeomorph p hp 0 false v).val))).val = _
  have h := radialRescaledPhysicalBoundary_polar p hp 0 0 false v
  rw [physicalAmbient_initial, physicalAmbient_initial, rescaledPolarPoint_eq_of_ge false v hr] at h
  rw [h, smoothPolarHomeomorph_placement, hv]

private theorem outerSeam_pants_planar (d : radialOuterSeamInterval) (hd : d.val ≤ 0) :
    (smoothHalfAnnulus false (radialOuterSeamAngle, outerSeamRadius d)).val.val =
      outerEndPlanar true (1 / 3, radialOuterSeamDepth d.val) := by
  rw [smoothHalfAnnulus_apply_coe, ← exp_outerSeamAngleParameter, RadialAngle.profile_exp,
    radialOuterSeamDepth, ite_eq_left hd]
  have hr : (outerSeamRadius d : ℝ) = 1 + d.val := by
    change 1 + min d.val 0 = _
    rw [min_eq_left hd]
  rw [hr]
  simp only [outerEndPlanar, outerSeamPantsDepth, ray, EndPantsAnnuli.center, zero_add]
  have hw : (Circle.exp outerSeamAngleParameter : ℂ) = corePhase true (1 / 3) :=
    congrArg Subtype.val exp_outerSeamAngleParameter
  rw [hw]
  congr 2
  ring

private theorem outerSeam_pants_nonpos (d : radialOuterSeamInterval) (hd : d.val ≤ 0) :
    radialOuterSeamDepth d.val ≤ 0 := by
  have ht : 1 + d.val ∈ Icc 0 1 := ⟨by linarith [d.property.1], by linarith⟩
  have h := (RadialAngle.radius_mem_Icc false outerSeamAngleParameter ht).2
  rw [← RadialAngle.radius_one, outerSeamRadiusAtOne] at h
  rw [radialOuterSeamDepth, ite_eq_left hd]
  exact sub_nonpos.mpr h

/-- The compact bar charts used to interpret the intrinsic boundary
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
local instance outerSeamBarCharts (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp
/-- The smooth structure on the compact bar (Paper X, §2.4, lines 864–883). -/
local instance outerSeamBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp
/-- The induced smooth structure on the compact bar boundary (Paper X, §2.4, lines 864–883). -/
local instance outerSeamBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private def outerSeamCoords (d : radialOuterSeamInterval)
    (hnear : |radialOuterSeamDepth d.val| < 1 / 32) : outerStrip :=
  ⟨(1 / 3, radialOuterSeamDepth d.val), by constructor <;> norm_num,
    ⟨by linarith [(abs_lt.mp hnear).1], by linarith [(abs_lt.mp hnear).2]⟩⟩

private def outerSeamOpenWall (d : radialOuterSeamInterval) (hd : 0 < d.val) :
    openOuterWallParameters false :=
  ⟨(radialOuterSeamAngle, d.val - 1 / 2), by
    change (radialOuterSeamAngle : ℂ).re < 1 / 4 ∧ d.val - 1 / 2 ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)
    rw [radialOuterSeamAngle_re]
    exact ⟨by norm_num, by constructor <;> linarith [d.property.2]⟩⟩

private theorem outerSeam_wall_chart (p : ℕ) (hp : Odd p)
    (d : radialOuterSeamInterval) (hd : 0 < d.val) (hnear : |radialOuterSeamDepth d.val| < 1 / 32) :
    (outerStripDiffeomorph p hp false true 0 (outerSeamCoords d hnear)).val =
      radialOuterWall p hp 0 0 (outerWallTorusPoint false (outerSeamOpenWall d hd)) := by
  let q := outerSeamCoords d hnear
  let x := outerWallTorusPoint false (outerSeamOpenWall d hd)
  let v : Band := ⟨q.val.2, q.property.2.1.le, q.property.2.2.le⟩
  let y := outerStripInFullSeam false true 0 q
  have hL : 0 < 2 * Real.pi - 1 := by linarith [Real.pi_gt_three]
  have hv₀ : v.val = (2 * Real.pi - 1) * d.val := ite_eq_right hd.not_ge
  have hv : 0 ≤ v.val := hv₀ ▸ (mul_pos hL hd).le
  have hy : 0 ≤ y.val.2 := hv
  apply Subtype.ext
  change (outerStripMap p hp false true 0 q).val = (radialOuterWall p hp 0 0 x).val
  rw [← fullOuterSeamMap_outerStrip, fullOuterSeamMap_wall p hp false y hy,
    radialOuterWall, outsideFaceDiffeomorph_apply_coe]
  apply congrArg (outsideAnnulus p hp)
  refine Prod.ext ?_ (Subtype.ext ?_)
  · change Circle.exp (polar 1 false true 0 (1 / 3) v.val) = outerPhase 0 0 x.2 * x.1
    rw [polar_rounded_near false true 0 _ (show |v.val| ≤ 1 / 32 from hnear.le)]
    have hphase : outerPhase 0 0 x.2 = 1 := by simp [outerPhase, turn, windingRate]
    rw [hphase, one_mul]
    change radialOuterSeamAngle = rimAngleDiffeomorph false radialOuterSeamAngle
    apply Subtype.ext
    rw [rimAngleDiffeomorph_coe]
    simp [ray, EndPantsAnnuli.center, RadialCollar.rimRadius]
  · change (fullOuterSeamWallHeight false y hy).val = x.2.val
    rw [fullOuterSeamWallHeight_val]
    change v.val / (2 * Real.pi - 1) = d.val - 1 / 2 + 1 / 2
    rw [hv₀, mul_comm, mul_div_cancel_right₀ _ hL.ne', sub_add_cancel]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
-- The dependent native boundary and placement subtypes require extra reduction here.
private theorem outerSeam_rescaled_chart (p : ℕ) (hp : Odd p) (d : radialOuterSeamInterval)
    (hnear : |radialOuterSeamDepth d.val| < 1 / 32) :
    (radialRescaledPhysicalBoundary p hp 0 0 (outerSeamPhysical p hp d)).val =
      physicalBar p hp
        (outerStripDiffeomorph p hp false true 0 (outerSeamCoords d hnear)).val.val := by
  by_cases hd : d.val ≤ 0
  · let P := placementHomeomorph p hp 0
    let a := P.symm (radialRescaledPhysicalBoundary p hp 0 0 (outerSeamPhysical p hp d))
    have ha := outerSeam_rescaled_placement p hp d
    change a.val = _ at ha
    rw [← P.apply_symm_apply (radialRescaledPhysicalBoundary p hp 0 0 (outerSeamPhysical p hp d))]
    change (P a).val = _
    change physicalBar p hp (boundarySurface p hp (boundaryTwist 0 a)) = _
    apply congrArg (physicalBar p hp)
    have hh : outerSeamHeight d = 0 := Subtype.ext (max_eq_right hd)
    rw [hh] at ha
    let r : retainedFaces :=
      ⟨((smoothHalfAnnulus false (radialOuterSeamAngle, outerSeamRadius d)).val, 0), Or.inl rfl⟩
    rw [show a = ⟨r.val, Or.inl r.property⟩ from Subtype.ext ha,
      boundaryTwist_retained, boundarySurface_retained]
    exact (outerStripDiffeomorph_endPlanar p hp false true 0 (outerSeamCoords d hnear)
      (outerSeam_pants_nonpos d hd) hnear.le _ (outerSeam_pants_planar d hd)).symm
  · let x := outerSeamOpenWall d (lt_of_not_ge hd)
    let a := (stripHomeomorph p hp 0 false (toStripSide false (outerWallToStrip false x))).val
    change (radialRescaledPhysicalBoundary p hp 0 0 a).val = _
    rw [outerSeam_wall_chart p hp d (lt_of_not_ge hd) hnear, ← physicalAmbient_initial p hp 0 a]
    dsimp only [a]
    rw [outerWall_rescaling, outerWall_place]
    exact radialOuterWall_place p hp 0 0 (outerWallTorusPoint false x)

/-- Given a plane diffeomorphism fixing `0` and `1` and a marked homeomorphism with the
prescribed rescaled radial formula on the lower pants, the comparison locally maps the
normalized opened-square curve to the constant chord one third with the specified signed
depth in the native outer-strip chart
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem intrinsicRadialRescaledStandardBoundary_outerSeam (p : ℕ) (hp : Odd p)
    (e : ℂ ≃ₘ[ℝ] ℂ) (e₀ : e 0 = 0) (e₁ : e 1 = 1)
    (H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp))
    (hH : ∀ z : planarPants, physicalBar p hp (H (pantsInclusion 0 z)).val =
      (radialRescaledPhysicalBoundary p hp 0 0
        ((normalizedChart p hp 0 0 false e).symm z.val)).val) :
    ∀ᶠ d : ℝ in 𝓝 0, ∃ (hd : d ∈ radialOuterSeamInterval) (q : outerStrip),
      q.val = (1 / 3, radialOuterSeamDepth d) ∧
        H (pantsInclusion 0 (radialOuterSeamPantsPoint p hp e e₀ e₁ ⟨d, hd⟩)) =
          (outerStripDiffeomorph p hp false true 0 q).val := by
  have hI : radialOuterSeamInterval ∈ 𝓝 (0 : ℝ) :=
    isOpen_Ioo.mem_nhds (by norm_num [radialOuterSeamInterval])
  filter_upwards [hI, eventually_outerSeamDepth_small] with d hd hnear
  let t : radialOuterSeamInterval := ⟨d, hd⟩
  let z := radialOuterSeamPantsPoint p hp e e₀ e₁ t
  refine ⟨hd, outerSeamCoords t hnear, rfl, ?_⟩
  apply Subtype.ext
  apply (physicalBar p hp).injective
  change physicalBar p hp (H (pantsInclusion 0 z)).val = _
  rw [hH]
  have hz : (normalizedChart p hp 0 0 false e).symm z.val = outerSeamPhysical p hp t :=
    (normalizedChart p hp 0 0 false e).left_inv (outerSeamPhysical_mem p hp e t)
  rw [hz]
  exact outerSeam_rescaled_chart p hp t hnear

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
