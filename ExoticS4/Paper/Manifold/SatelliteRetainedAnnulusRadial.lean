import ExoticS4.Paper.Manifold.SatelliteRetainedPantsStraightening
import Mathlib.Analysis.Convex.Gauge

/-! # Radial coordinates on the C7 retained annulus

After straightening, the removed region is the open radius-quarter
neighborhood of the real segment from zero to one. Its Minkowski functional
about the midpoint gives radial coordinates without changing the original
outer cuff (X l.1445–1451).
-/

open Set Topology Metric
open scoped unitInterval Pointwise

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk

open private retainedFoot_real_bounds from
  ExoticS4.Paper.Manifold.SatelliteRetainedPantsStraightening

/-- The removed open region, translated so its midpoint is zero
(X l.1445–1451). -/
def centeredInnerRegion : Set ℂ :=
  Complex.ofReal '' Icc (-(1 / 2) : ℝ) (1 / 2) + ball (0 : ℂ) (1 / 4)

private theorem inner_convex : Convex ℝ centeredInnerRegion :=
  ((convex_Icc _ _).linear_image Complex.ofRealCLM.toLinearMap).add (convex_ball _ _)

private theorem inner_open : IsOpen centeredInnerRegion := isOpen_ball.add_left

private theorem inner_ball_subset : ball (0 : ℂ) (1 / 4) ⊆ centeredInnerRegion :=
  fun z hz ↦ ⟨0, ⟨0, by norm_num, by simp⟩, z, hz, zero_add z⟩

private theorem inner_nhds : centeredInnerRegion ∈ nhds (0 : ℂ) :=
  Filter.mem_of_superset (ball_mem_nhds _ (by norm_num)) inner_ball_subset

private theorem inner_norm {z : ℂ} (hz : z ∈ centeredInnerRegion) : ‖z‖ < 3 / 4 := by
  rcases hz with ⟨_, ⟨a, ha, rfl⟩, v, hv, rfl⟩
  exact (norm_add_le (a : ℂ) v).trans_lt (by
    linarith [show ‖(a : ℂ)‖ ≤ 1 / 2 by simpa using abs_le.mpr ha,
      show ‖v‖ < 1 / 4 from mem_ball_zero_iff.mp hv])

private theorem inner_bounded : Bornology.IsVonNBounded ℝ centeredInnerRegion :=
  NormedSpace.isVonNBounded_of_isBounded ℝ
    (isBounded_ball.subset (fun _ hz ↦ mem_ball_zero_iff.mpr (inner_norm hz)))

/-- Minkowski functional of the centered removed region. Its level one
is the actual inner cuff after straightening (X l.1445–1451). -/
def innerGauge : ℂ → ℝ := gauge centeredInnerRegion

/-- The radial coordinate is continuous, including over the semicircle
and straight-segment junctions (X l.1445–1451). -/
theorem continuous_innerGauge : Continuous innerGauge := continuous_gauge inner_convex inner_nhds

private theorem innerGauge_pos {z : ℂ} (hz : z ≠ 0) : 0 < innerGauge z :=
  (gauge_pos (absorbent_nhds_zero inner_nhds) inner_bounded).mpr hz

private theorem innerGauge_lt_one (z : ℂ) : innerGauge z < 1 ↔ z ∈ centeredInnerRegion :=
  inner_open.interior_eq ▸ gauge_lt_one_iff_mem_interior inner_convex inner_nhds

private def projectedReal (x : ℝ) : ℝ := max (-(1 / 2)) (min x (1 / 2))

private theorem projectedReal_mem (x : ℝ) : projectedReal x ∈ Icc (-(1 / 2)) (1 / 2) :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

private def innerDistance (z : ℂ) : ℝ :=
  ‖Complex.mk (max 0 (|z.re| - 1 / 2)) z.im‖

private theorem innerDistance_projected (z : ℂ) :
    innerDistance z = ‖z - (projectedReal z.re : ℂ)‖ := by
  apply sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
  by_cases hl : z.re ≤ -(1 / 2)
  · simp only [projectedReal, min_eq_left (show z.re ≤ 1 / 2 by linarith),
      max_eq_left hl, abs_of_nonpos (show z.re ≤ 0 by linarith),
      max_eq_right (show 0 ≤ -z.re - 1 / 2 by linarith), Complex.sq_norm,
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero]
    ring
  · by_cases hr : 1 / 2 ≤ z.re
    · simp only [projectedReal, min_eq_right hr,
        max_eq_right (show -(1 / 2 : ℝ) ≤ 1 / 2 by norm_num),
        abs_of_nonneg (show 0 ≤ z.re by linarith),
        max_eq_right (show 0 ≤ z.re - 1 / 2 by linarith), Complex.sq_norm,
        Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, sub_zero]
    · simp only [projectedReal, min_eq_left (not_le.mp hr).le,
        max_eq_right (not_le.mp hl).le,
        max_eq_left (show |z.re| - 1 / 2 ≤ 0 by
          linarith [abs_le.mpr ⟨(not_le.mp hl).le, (not_le.mp hr).le⟩]),
        Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, sub_self, sub_zero, mul_zero, zero_add]

private theorem innerDistance_le (z : ℂ) {a : ℝ} (ha : a ∈ Icc (-(1 / 2)) (1 / 2)) :
    innerDistance z ≤ ‖z - (a : ℂ)‖ := by
  have hx : max 0 (|z.re| - 1 / 2) ≤ |z.re - a| :=
    max_le (abs_nonneg _) (by linarith [abs_sub_abs_le_abs_sub z.re a, abs_le.mpr ha])
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [innerDistance, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  nlinarith [sq_le_sq₀ (le_max_left (0 : ℝ) _) (abs_nonneg (z.re - a)) |>.mpr hx,
    sq_abs (z.re - a)]

private theorem mem_inner_iff (z : ℂ) : z ∈ centeredInnerRegion ↔ innerDistance z < 1 / 4 := by
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, v, hv, rfl⟩
    exact (innerDistance_le _ ha).trans_lt (by
      simpa only [add_sub_cancel_left] using mem_ball_zero_iff.mp hv)
  · intro h
    exact ⟨_, ⟨projectedReal z.re, projectedReal_mem _, rfl⟩,
      z - (projectedReal z.re : ℂ),
      mem_ball_zero_iff.mpr ((innerDistance_projected z) ▸ h), (by abel_nf)⟩

private theorem innerDistance_shift_left {z : ℂ} (hz : z.re ≤ 0) :
    innerDistance (z - 1 / 2) = ‖z‖ := by
  rw [innerDistance_projected, projectedReal,
    min_eq_left (show (z - 1 / 2).re ≤ 1 / 2 by simp only [Complex.sub_re]; norm_num; linarith),
    max_eq_left (show (z - 1 / 2).re ≤ -(1 / 2) by simpa using hz)]
  norm_num

private theorem innerDistance_shift_right {z : ℂ} (hz : 1 ≤ z.re) :
    innerDistance (z - 1 / 2) = ‖z - 1‖ := by
  rw [innerDistance_projected, projectedReal,
    min_eq_right (show 1 / 2 ≤ (z - 1 / 2).re by
      linarith [show (z - 1 / 2).re = z.re - 1 / 2 by simp]),
    max_eq_right (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
  push_cast
  congr 1
  ring

private theorem innerDistance_shift_middle {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1) :
    innerDistance (z - 1 / 2) = |z.im| := by
  simp only [innerDistance, Complex.sub_re, show (1 / 2 : ℂ).re = (1 / 2 : ℝ) by norm_num,
    max_eq_left (show |z.re - 1 / 2| - 1 / 2 ≤ 0 by
      linarith [abs_le.mpr (show -(1 / 2 : ℝ) ≤ z.re - 1 / 2 ∧ z.re - 1 / 2 ≤ 1 / 2 by
        constructor <;> linarith [hz.1, hz.2])])]
  simp [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_sq_eq_abs]

private theorem one_le_innerGauge_iff (z : ℂ) :
    1 ≤ innerGauge z ↔ 1 / 4 ≤ innerDistance z := by
  simpa only [not_lt] using not_congr ((innerGauge_lt_one z).trans (mem_inner_iff z))

/-- The concrete straightened retained region is the part of the original
outer disk at Minkowski radius at least one (X l.1445–1451). -/
theorem straightenedRetainedPants_iff_gauge (z : closedBall (0 : ℂ) 2) :
    z ∈ straightenedRetainedPants ↔ 1 ≤ innerGauge (z.val - 1 / 2) := by
  rw [one_le_innerGauge_iff]
  by_cases hl : z.val.re ≤ 0
  · simp only [straightenedRetainedPants, mem_ofPred_eq, ite_eq_left hl,
      innerDistance_shift_left hl]
  · by_cases hr : 1 ≤ z.val.re
    · simp only [straightenedRetainedPants, mem_ofPred_eq, ite_eq_right hl, ite_eq_left hr,
        innerDistance_shift_right hr]
    · simp only [straightenedRetainedPants, mem_ofPred_eq, ite_eq_right hl, ite_eq_right hr,
        innerDistance_shift_middle ⟨(not_le.mp hl).le, (not_le.mp hr).le⟩]

private theorem norm_le_innerGauge (z : ℂ) : ‖z‖ ≤ innerGauge z := by
  simpa only [gauge_unit_ball, innerGauge] using gauge_mono (absorbent_nhds_zero inner_nhds)
    (show centeredInnerRegion ⊆ ball (0 : ℂ) 1 from fun _ hz ↦
      mem_ball_zero_iff.mpr ((inner_norm hz).trans (by norm_num))) z

private def centeredOuterRegion : Set ℂ := ball (-(1 / 2) : ℂ) 2

private theorem outer_nhds : centeredOuterRegion ∈ nhds (0 : ℂ) :=
  isOpen_ball.mem_nhds (by norm_num [centeredOuterRegion, mem_ball, dist_eq_norm])

private def outerGauge : ℂ → ℝ := gauge centeredOuterRegion

private theorem continuous_outerGauge : Continuous outerGauge :=
  continuous_gauge (convex_ball _ _) outer_nhds

private theorem outerGauge_pos {z : ℂ} (hz : z ≠ 0) : 0 < outerGauge z :=
  (gauge_pos (absorbent_nhds_zero outer_nhds)
    (NormedSpace.isVonNBounded_of_isBounded ℝ isBounded_ball)).mpr hz

private theorem outerGauge_le {z : ℂ} : outerGauge z ≤ ‖z‖ / (3 / 2) := by
  simpa only [outerGauge, gauge_ball (show (0 : ℝ) ≤ 3 / 2 by norm_num)] using
    gauge_mono (absorbent_ball_zero (show (0 : ℝ) < 3 / 2 by norm_num))
      (show ball (0 : ℂ) (3 / 2) ⊆ centeredOuterRegion from fun v hv ↦
        (mem_ball.mpr ((dist_eq_norm v (-(1 / 2) : ℂ)).symm ▸ (show ‖v - (-(1 / 2) : ℂ)‖ < 2 from
          (norm_sub_le _ _).trans_lt (by norm_num at *; linarith))))) z

private theorem outerGauge_lt_innerGauge {z : ℂ} (hz : z ≠ 0) : outerGauge z < innerGauge z := by
  linarith [outerGauge_le (z := z), norm_le_innerGauge z, innerGauge_pos hz]

private def outerCentered (w : Circle) : ℂ := 2 * (w : ℂ) - 1 / 2

private theorem outerGauge_outerCentered (w : Circle) : outerGauge (outerCentered w) = 1 := by
  apply (gauge_eq_one_iff_mem_frontier (convex_ball _ _) outer_nhds).mpr
  simp [frontier_ball _ (two_ne_zero), mem_sphere_iff_norm, outerCentered]

private theorem outerCentered_ne (w : Circle) : outerCentered w ≠ 0 := by
  intro h
  simpa only [h, outerGauge, gauge_zero, zero_ne_one] using outerGauge_outerCentered w

private theorem innerGauge_outerCentered (w : Circle) : 1 < innerGauge (outerCentered w) :=
  outerGauge_outerCentered w ▸ outerGauge_lt_innerGauge (outerCentered_ne w)

private def radialScale (g : ℝ) (t : I) : ℝ := (1 + (g - 1) * t.val) / g

private theorem radialScale_bounds {g : ℝ} (hg : 1 ≤ g) (t : I) :
    0 < radialScale g t ∧ radialScale g t ≤ 1 ∧ 1 ≤ radialScale g t * g := by
  have hn : 1 ≤ 1 + (g - 1) * t.val ∧ 1 + (g - 1) * t.val ≤ g :=
    ⟨by nlinarith [t.property.1], by nlinarith [t.property.2]⟩
  exact ⟨div_pos (lt_of_lt_of_le zero_lt_one hn.1) (by linarith),
    (div_le_one (by linarith : 0 < g)).mpr hn.2,
    (div_mul_cancel₀ _ (show g ≠ 0 by linarith)).symm ▸ hn.1⟩

private theorem innerGauge_smul {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    innerGauge (r • z) = r * innerGauge z := gauge_smul_of_nonneg hr z

private theorem outerGauge_smul {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    outerGauge (r • z) = r * outerGauge z := gauge_smul_of_nonneg hr z

private theorem outerGauge_le_one (z : ℂ) :
    outerGauge z ≤ 1 ↔ ‖z + 1 / 2‖ ≤ 2 := by
  simpa only [outerGauge, centeredOuterRegion, closure_ball _ two_ne_zero,
    mem_closedBall, dist_eq_norm, sub_neg_eq_add] using
    gauge_le_one_iff_mem_closure (convex_ball (-(1 / 2) : ℂ) 2) outer_nhds (x := z)

/-- Radial interpolation from the inner cuff to the original outer cuff.
The circle parameter at depth one is the original parameter of `outerCuff`
(X l.1445–1451). -/
def annulusRadialPoint (q : Circle × I) : ℂ :=
  1 / 2 + radialScale (innerGauge (outerCentered q.1)) q.2 • outerCentered q.1

private theorem annulusRadialPoint_mem (q : Circle × I) :
    ‖annulusRadialPoint q‖ ≤ 2 ∧ 1 ≤ innerGauge (annulusRadialPoint q - 1 / 2) := by
  have hb := radialScale_bounds (innerGauge_outerCentered q.1).le q.2
  have ho : outerGauge
      (radialScale (innerGauge (outerCentered q.1)) q.2 • outerCentered q.1) ≤ 1 := by
    simpa only [outerGauge_smul hb.1.le, outerGauge_outerCentered, mul_one] using hb.2.1
  exact ⟨by
    simpa only [annulusRadialPoint, add_comm] using
      (outerGauge_le_one (radialScale (innerGauge (outerCentered q.1)) q.2 •
        outerCentered q.1)).mp ho,
    by simpa only [annulusRadialPoint, add_sub_cancel_left, innerGauge_smul hb.1.le]
      using hb.2.2⟩

private theorem continuous_outerCentered : Continuous outerCentered :=
  (continuous_const.mul continuous_subtypeVal).sub continuous_const

/-- Joint continuity of the radial interpolation on the closed annulus
(X l.1445–1451). -/
theorem continuous_annulusRadialPoint : Continuous annulusRadialPoint := by
  exact continuous_const.add (((continuous_const.add
    (((continuous_innerGauge.comp (continuous_outerCentered.comp continuous_fst)).sub
      continuous_const).mul (continuous_subtypeVal.comp continuous_snd))).div
        (continuous_innerGauge.comp (continuous_outerCentered.comp continuous_fst))
        (fun q ↦ (innerGauge_pos (outerCentered_ne q.1)).ne')).smul
          (continuous_outerCentered.comp continuous_fst))

/-- The interpolation takes values in the actual straightened retained
subspace of the original outer disk (X l.1445–1451). -/
def annulusRadial : C(Circle × I, straightenedRetainedPants) where
  toFun q := ⟨⟨annulusRadialPoint q, mem_closedBall_zero_iff.mpr (annulusRadialPoint_mem q).1⟩,
    (straightenedRetainedPants_iff_gauge _).mpr (annulusRadialPoint_mem q).2⟩
  continuous_toFun := (continuous_annulusRadialPoint.subtype_mk _).subtype_mk _

private theorem outerGauge_annulusRadialPoint (q : Circle × I) :
    outerGauge (annulusRadialPoint q - 1 / 2) =
      radialScale (innerGauge (outerCentered q.1)) q.2 := by
  simp only [annulusRadialPoint, add_sub_cancel_left,
    outerGauge_smul (radialScale_bounds (innerGauge_outerCentered q.1).le q.2).1.le,
    outerGauge_outerCentered, mul_one]

private theorem radialScale_injective {g : ℝ} (hg : 1 < g) :
    Function.Injective (radialScale g) := by
  intro s t h
  exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.mpr hg.ne')
    (add_left_cancel ((div_left_inj₀ (show g ≠ 0 by linarith)).mp h)))

private theorem annulusRadialPoint_injective : Function.Injective annulusRadialPoint := by
  intro q r h
  have hs : radialScale (innerGauge (outerCentered q.1)) q.2 =
      radialScale (innerGauge (outerCentered r.1)) r.2 := by
    simpa only [outerGauge_annulusRadialPoint] using
      congrArg (fun z : ℂ ↦ outerGauge (z - 1 / 2)) h
  have hu : outerCentered q.1 = outerCentered r.1 :=
    smul_right_injective ℂ (radialScale_bounds (innerGauge_outerCentered q.1).le q.2).1.ne'
      (by simpa only [annulusRadialPoint, hs, add_right_inj] using h)
  exact Prod.ext (Subtype.ext (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
    (sub_left_inj.mp hu))) ((radialScale_injective (innerGauge_outerCentered q.1))
      (by simpa only [hu] using hs))

private theorem outerGauge_eq_one (z : ℂ) :
    outerGauge z = 1 ↔ ‖z + 1 / 2‖ = 2 := by
  simpa only [outerGauge, centeredOuterRegion, frontier_ball _ two_ne_zero,
    mem_sphere_iff_norm, sub_neg_eq_add] using
    gauge_eq_one_iff_mem_frontier (convex_ball (-(1 / 2) : ℂ) 2) outer_nhds (x := z)

private def centeredPoint (z : straightenedRetainedPants) : ℂ := z.val.val - 1 / 2

private theorem centeredPoint_inner (z : straightenedRetainedPants) :
    1 ≤ innerGauge (centeredPoint z) := (straightenedRetainedPants_iff_gauge z.val).mp z.property

private theorem centeredPoint_ne (z : straightenedRetainedPants) : centeredPoint z ≠ 0 := by
  intro h
  simpa only [h, innerGauge, gauge_zero, not_le.mpr zero_lt_one] using centeredPoint_inner z

private theorem centeredPoint_outer_pos (z : straightenedRetainedPants) :
    0 < outerGauge (centeredPoint z) := outerGauge_pos (centeredPoint_ne z)

private theorem centeredPoint_outer_le (z : straightenedRetainedPants) :
    outerGauge (centeredPoint z) ≤ 1 := (outerGauge_le_one _).mpr (by
  simpa only [centeredPoint, sub_add_cancel] using mem_closedBall_zero_iff.mp z.val.property)

private def radialAngle (z : straightenedRetainedPants) : Circle :=
  ⟨((outerGauge (centeredPoint z))⁻¹ • centeredPoint z + 1 / 2) / 2, by
    have hn : ‖(outerGauge (centeredPoint z))⁻¹ • centeredPoint z + 1 / 2‖ = 2 :=
      (outerGauge_eq_one _).mp (by
        rw [outerGauge_smul (inv_pos.mpr (centeredPoint_outer_pos z)).le,
          inv_mul_cancel₀ (centeredPoint_outer_pos z).ne'])
    exact mem_sphere_iff_norm.mpr (by
      simp only [sub_zero, norm_div, hn, Complex.norm_ofNat, div_self (two_ne_zero : (2 : ℝ) ≠ 0)])⟩

private theorem outerCentered_radialAngle (z : straightenedRetainedPants) :
    outerCentered (radialAngle z) = (outerGauge (centeredPoint z))⁻¹ • centeredPoint z := by
  dsimp only [outerCentered, radialAngle]
  ring

private theorem innerGauge_radialAngle (z : straightenedRetainedPants) :
    innerGauge (outerCentered (radialAngle z)) =
      innerGauge (centeredPoint z) / outerGauge (centeredPoint z) := by
  rw [outerCentered_radialAngle,
    innerGauge_smul (inv_pos.mpr (centeredPoint_outer_pos z)).le, div_eq_inv_mul]

private def radialDepth (z : straightenedRetainedPants) : I :=
  ⟨(outerGauge (centeredPoint z) * (innerGauge (centeredPoint z) - 1)) /
    (innerGauge (centeredPoint z) - outerGauge (centeredPoint z)), by
    have hd : 0 < innerGauge (centeredPoint z) - outerGauge (centeredPoint z) :=
      sub_pos.mpr (outerGauge_lt_innerGauge (centeredPoint_ne z))
    exact ⟨div_nonneg (mul_nonneg (centeredPoint_outer_pos z).le
      (sub_nonneg.mpr (centeredPoint_inner z))) hd.le,
      (div_le_one hd).mpr (by
        nlinarith [mul_le_mul_of_nonneg_right (centeredPoint_outer_le z)
          (innerGauge_pos (centeredPoint_ne z)).le])⟩⟩

private theorem radialScale_inverse (z : straightenedRetainedPants) :
    radialScale (innerGauge (outerCentered (radialAngle z))) (radialDepth z) =
      outerGauge (centeredPoint z) := by
  rw [innerGauge_radialAngle]
  dsimp only [radialScale, radialDepth]
  field_simp [(centeredPoint_outer_pos z).ne', (innerGauge_pos (centeredPoint_ne z)).ne',
    (sub_pos.mpr (outerGauge_lt_innerGauge (centeredPoint_ne z))).ne']
  ring

private theorem annulusRadial_inverse (z : straightenedRetainedPants) :
    annulusRadial (radialAngle z, radialDepth z) = z := by
  apply Subtype.ext ∘ Subtype.ext
  change annulusRadialPoint (radialAngle z, radialDepth z) = z.val.val
  rw [annulusRadialPoint, radialScale_inverse, outerCentered_radialAngle, smul_smul,
    mul_inv_cancel₀ (centeredPoint_outer_pos z).ne', one_smul]
  simp only [centeredPoint, add_sub_cancel]

/-- Explicit radial homeomorphism from the closed annulus to the
straightened retained planar region. The inverse uses normalization by
the outer gauge and the displayed inner/outer gauge ratio (X l.1445–1451). -/
def straightenedAnnulusHomeomorph : Circle × I ≃ₜ straightenedRetainedPants :=
  Continuous.homeoOfEquivCompactToT2 (f := {
    toFun := annulusRadial
    invFun := fun z ↦ (radialAngle z, radialDepth z)
    left_inv := fun _ ↦ annulusRadialPoint_injective
      (congrArg (fun z : straightenedRetainedPants ↦ z.val.val) (annulusRadial_inverse _))
    right_inv := annulusRadial_inverse }) annulusRadial.continuous

/-- The outer boundary retains the original circle parameter pointwise
(X l.1445–1451). -/
theorem annulusRadialPoint_one (w : Circle) : annulusRadialPoint (w, 1) = 2 * (w : ℂ) := by
  simp only [annulusRadialPoint, radialScale, Set.Icc.coe_one, mul_one,
    add_sub_cancel, div_self (innerGauge_pos (outerCentered_ne w)).ne', one_smul]
  simp only [outerCentered, add_sub_cancel]

/-- Explicit annulus coordinates on the original retained planar region
(X l.1445–1451). -/
def retainedAnnulusHomeomorph : retainedPants ≃ₜ Circle × I :=
  retainedPantsStraightening.trans straightenedAnnulusHomeomorph.symm

private def interchangeDepthHeight : (Circle × I) × I ≃ₜ (Circle × I) × I :=
  (Homeomorph.prodAssoc Circle I I).trans
    (((Homeomorph.refl Circle).prodCongr (Homeomorph.prodComm I I)).trans
      (Homeomorph.prodAssoc Circle I I).symm)

/-- The actual retained pants product is a product collar on its original
attaching annulus. The last coordinate is radial depth, with the original
outer annulus at depth one; the original product height is unchanged
(X l.1445–1451). -/
def retainedCollarCoordinates : retainedPants × I ≃ₜ (Circle × I) × I :=
  (retainedAnnulusHomeomorph.prodCongr (Homeomorph.refl I)).trans interchangeDepthHeight

/-- The annulus coordinates retain the exact original outer cuff
parameter (X l.1445–1451). -/
theorem retainedAnnulusHomeomorph_outer (q : Circle × I) :
    retainedAnnulusHomeomorph (retainedAnnulus q).1 = (q.1, 1) := by
  apply straightenedAnnulusHomeomorph.injective
  simpa only [retainedAnnulusHomeomorph, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
    using (show retainedPantsStraightening (retainedAnnulus q).1 =
      straightenedAnnulusHomeomorph (q.1, 1) from Subtype.ext (Subtype.ext
        ((planarReparametrization_outerCuff q.1).trans (annulusRadialPoint_one q.1).symm)))

/-- The entire original attaching annulus is the depth-one face with
both its original parameters retained (X l.1445–1451). -/
@[simp] theorem retainedCollarCoordinates_annulus (q : Circle × I) :
    retainedCollarCoordinates (retainedAnnulus q) = (q, 1) := by
  change (((retainedAnnulusHomeomorph (retainedAnnulus q).1).1, q.2),
    (retainedAnnulusHomeomorph (retainedAnnulus q).1).2) = _
  rw [retainedAnnulusHomeomorph_outer]

private theorem innerGauge_le_one_of_distance {z : ℂ} (hz : innerDistance z ≤ 1 / 4) :
    innerGauge z ≤ 1 := by
  apply (gauge_le_one_iff_mem_closure inner_convex inner_nhds).mpr
  exact set_vadd_closure_subset _ _ ⟨_, ⟨projectedReal z.re, projectedReal_mem _, rfl⟩,
    z - (projectedReal z.re : ℂ), by
      rw [closure_ball _ (by norm_num : (1 / 4 : ℝ) ≠ 0)]
      exact mem_closedBall_zero_iff.mpr ((innerDistance_projected z) ▸ hz),
    by change (projectedReal z.re : ℂ) + (z - (projectedReal z.re : ℂ)) = z; abel_nf⟩

private theorem innerGauge_eq_one_of_distance {z : ℂ} (hz : innerDistance z = 1 / 4) :
    innerGauge z = 1 := le_antisymm (innerGauge_le_one_of_distance hz.le)
      ((one_le_innerGauge_iff z).mpr hz.ge)

/-- Both actual feet lie on the inner cuff of the retained annulus,
including the entire boundary of each rectangle (X l.1445–1451). -/
theorem innerGauge_straightenedFoot (i : Fin 2) (q : I × I) :
    innerGauge ((straightenedFoot i q).1.val.val - 1 / 2) = 1 := by
  apply innerGauge_eq_one_of_distance
  rw [innerDistance_shift_middle (by
    simpa only [(straightenedFoot_coordinates i q).1] using retainedFoot_real_bounds i q),
    (straightenedFoot_coordinates i q).2.1]
  split_ifs <;> norm_num

/-- Angular coordinates of the actual foot rectangles on the inner face
of the product collar (X l.1445–1451). -/
def collarFootAngle (i : Fin 2) : C(I × I, Circle) :=
  ⟨fun q ↦ (retainedCollarCoordinates (retainedFoot i q)).1.1,
    (continuous_fst.comp continuous_fst).comp
      (retainedCollarCoordinates.continuous.comp (retainedFoot i).continuous)⟩

/-- Both actual feet are carried to the inner face of the explicit product
collar. Their original height parameters and all rectangle edges are
retained pointwise (X l.1445–1451). -/
theorem retainedCollarCoordinates_foot (i : Fin 2) (q : I × I) :
    retainedCollarCoordinates (retainedFoot i q) = ((collarFootAngle i q, q.2), 0) := by
  have hd : radialDepth (straightenedFoot i q).1 = 0 := by
    apply Subtype.ext
    simp only [radialDepth, centeredPoint, innerGauge_straightenedFoot, sub_self,
      mul_zero, zero_div, Set.Icc.coe_zero]
  change ((radialAngle (straightenedFoot i q).1, q.2),
    radialDepth (straightenedFoot i q).1) = ((radialAngle (straightenedFoot i q).1, q.2), 0)
  rw [hd]

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk
