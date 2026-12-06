/-
The actual based crossing-disk parallel of the four-plat link.
-/
import ExoticS4.Paper.Manifold.FourPlatLink
import ExoticS4.Paper.Manifold.PathGroup
import TauCeti.Topology.Homotopy.Path
import TauCeti.Topology.Covering.Convex

/-!
# The crossing-disk loop in the link complement

In the stereographic model of X Figure 4, the crossing disk meets the first
component in two real points. A chord separates them. Its two orientations
cancel in the ordered product of the two based disk loops. An explicit affine
family of circles carries this product to a positive parallel of the crossing
circle, with the basepoint tracked throughout (X l.947–955, l.1034–1037).
-/

open TauCeti Manifold Set Topology Metric Complex
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar.Satellite.FourPlat

noncomputable section

attribute [local instance] finrank_euclideanSpace_fin_succ_fact finrank_real_complex_fact'

/-- The two punctures of the oriented horizontal disk, in coordinates centred at the
crossing circle. The order is increasing real coordinate. -/
private def leftPuncture : ℝ := 1 - Real.sqrt (1 - ((1 - Real.sqrt 33) / 8) ^ 2)
private def rightPuncture : ℝ := 1 - Real.sqrt (1 - ((1 + Real.sqrt 33) / 8) ^ 2)

private theorem puncture_bounds :
    0 < leftPuncture ∧ leftPuncture < 1 / 3 ∧
      1 / 3 < rightPuncture ∧ rightPuncture < 5 / 6 := by
  have h33sq := Real.sq_sqrt (show 0 ≤ (33 : ℝ) by norm_num)
  have hs₁ : 5 < Real.sqrt 33 := by nlinarith [Real.sqrt_nonneg 33]
  have hs₂ : Real.sqrt 33 < 6 := by nlinarith [Real.sqrt_nonneg 33]
  have hL : -5 / 8 < (1 - Real.sqrt 33) / 8 ∧ (1 - Real.sqrt 33) / 8 < -1 / 2 := by
    constructor <;> linarith
  have hR : 3 / 4 < (1 + Real.sqrt 33) / 8 ∧ (1 + Real.sqrt 33) / 8 < 7 / 8 := by
    constructor <;> linarith
  have hLsq : 0 < ((1 - Real.sqrt 33) / 8) ^ 2 ∧ ((1 - Real.sqrt 33) / 8) ^ 2 < 25 / 64 := by
    constructor
    · exact sq_pos_of_ne_zero ((hL.2.trans (by norm_num)).ne)
    · nlinarith [mul_pos (show 0 < 5 / 8 + (1 - Real.sqrt 33) / 8 by linarith)
        (show 0 < 5 / 8 - (1 - Real.sqrt 33) / 8 by linarith)]
  have hRsq : 9 / 16 < ((1 + Real.sqrt 33) / 8) ^ 2 ∧
      ((1 + Real.sqrt 33) / 8) ^ 2 < 49 / 64 := by
    constructor
    · nlinarith [mul_pos (show 0 < (1 + Real.sqrt 33) / 8 - 3 / 4 by linarith)
        (show 0 < (1 + Real.sqrt 33) / 8 + 3 / 4 by linarith)]
    · nlinarith [mul_pos (show 0 < 7 / 8 - (1 + Real.sqrt 33) / 8 by linarith)
        (show 0 < 7 / 8 + (1 + Real.sqrt 33) / 8 by linarith)]
  unfold leftPuncture rightPuncture
  have hSL := Real.sq_sqrt (show 0 ≤ 1 - ((1 - Real.sqrt 33) / 8) ^ 2 by linarith)
  have hSR := Real.sq_sqrt (show 0 ≤ 1 - ((1 + Real.sqrt 33) / 8) ^ 2 by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [Real.sqrt_nonneg (1 - ((1 - Real.sqrt 33) / 8) ^ 2),
    Real.sqrt_nonneg (1 - ((1 + Real.sqrt 33) / 8) ^ 2)]

private theorem strand_disk_puncture {z : Circle} (hz : (strand z).2 = 0)
    (h : ‖(strand z).1 + 1‖ < 1) :
    (strand z).1 + 1 = leftPuncture ∨ (strand z).1 + 1 = rightPuncture := by
  have hneg := (inside_crossingDisk hz).1 h
  have hsq := Circle.normSq_coe z
  rw [Complex.normSq_apply] at hsq
  have hx : (z : ℂ).re = -Real.sqrt (1 - (z : ℂ).im ^ 2) := by
    have hs : 0 ≤ 1 - (z : ℂ).im ^ 2 := by nlinarith
    nlinarith [Real.sq_sqrt hs, Real.sqrt_nonneg (1 - (z : ℂ).im ^ 2)]
  have ht : turn (z : ℂ).im = 1 := by
    rcases (at_crossing_level z).mp hz with he | he
    · apply turn_low
      linarith [Real.sqrt_nonneg (33 : ℝ)]
    · apply turn_high
      have h33 := Real.sq_sqrt (show 0 ≤ (33 : ℝ) by norm_num)
      have h := Real.sqrt_nonneg (33 : ℝ)
      nlinarith
  have hval : (strand z).1 + 1 = ((1 - Real.sqrt (1 - (z : ℂ).im ^ 2) : ℝ) : ℂ) := by
    simp only [strand, ht, Circle.coe_one, mul_one, hx, Complex.ofReal_sub]
    push_cast
    ring
  rw [hval]
  rcases (at_crossing_level z).mp hz with he | he
  · exact Or.inl (by rw [he]; rfl)
  · exact Or.inr (by rw [he]; rfl)

/-- The complement of the two plotted components in stereographic coordinates
(X l.947–955). -/
abbrev ChartLinkComplement : Set (ℂ × ℝ) := (range strand ∪ range crossing)ᶜ

private def puncturedCrossingDisk : Set ℂ :=
  Metric.ball 0 1 ∩ ({(leftPuncture : ℂ), (rightPuncture : ℂ)} : Set ℂ)ᶜ

private theorem crossingDisk_mem (z : puncturedCrossingDisk) :
    (z.val - 1, (0 : ℝ)) ∈ ChartLinkComplement := by
    have hn : ‖z.val‖ < 1 := mem_ball_zero_iff.mp z.property.1
    change (z.val - 1, (0 : ℝ)) ∉ (range strand ∪ range crossing)
    rintro (⟨p, hp⟩ | ⟨p, hp⟩)
    · have hx : (strand p).1 + 1 = z.val := by
        rw [congrArg Prod.fst hp]; ring
      have hp' : (strand p).2 = 0 := congrArg Prod.snd hp
      exact z.property.2 (by
        rw [← hx]
        exact (strand_disk_puncture hp' (hx.symm ▸ hn)).elim
          (fun h ↦ by simp [h]) (fun h ↦ by simp [h]))
    · have he : (p : ℂ) = z.val := by
        have h := congrArg Prod.fst hp
        change (p : ℂ) - 1 = z.val - 1 at h
        exact sub_left_injective h
      rw [← he, Circle.norm_coe] at hn
      exact (lt_irrefl _ hn)

private def crossingDiskEmbedding : C(puncturedCrossingDisk, ChartLinkComplement) where
  toFun z := ⟨(z.val - 1, 0), crossingDisk_mem z⟩
  continuous_toFun := by
    have h : Continuous (fun z : puncturedCrossingDisk ↦ (z.val - 1, (0 : ℝ))) := by fun_prop
    exact h.subtype_mk crossingDisk_mem

/-- The complement of both named components of the four-plat pattern link. -/
abbrev LinkComplement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  (⋃ i : Fin 2, range fun u : Circle ↦ link i u)ᶜ

private theorem crossingChartEmbedding :
    IsSmoothEmbedding 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ chart := by
  unfold chart
  exact isSmoothEmbedding_comp_continuousLinearEquiv _ (isSmoothEmbedding_stereographic'_symm _)

private theorem chart_memSphereComplement (z : ChartLinkComplement) :
    chart z.val ∈ LinkComplement := by
    intro h
    obtain ⟨i, u, hu⟩ := mem_iUnion.mp h
    apply z.property
    fin_cases i
    · have he : chart (strand u) = chart z.val := hu
      exact Or.inl ⟨u, crossingChartEmbedding.isEmbedding.injective he⟩
    · have he : chart (crossing u) = chart z.val := hu
      exact Or.inr ⟨u, crossingChartEmbedding.isEmbedding.injective he⟩

/-- The inclusion of the plotted complement into the spherical link complement
(X l.947–955). -/
def chartIntoSphereComplement : C(ChartLinkComplement, LinkComplement) where
  toFun z := ⟨chart z.val, chart_memSphereComplement z⟩
  continuous_toFun :=
    (crossingChartEmbedding.contMDiff.continuous.comp continuous_subtypeVal).subtype_mk
      chart_memSphereComplement

private def sphericalCrossingDisk : C(puncturedCrossingDisk, LinkComplement) :=
  chartIntoSphereComplement.comp crossingDiskEmbedding

private def diskCenter (t : I) : ℝ := (1 - (t : ℝ)) / 3

private def diskRadius (t : I) : ℝ := (1 - (t : ℝ)) / 2 + (t : ℝ) * (11 / 12)

private theorem center_nonneg (t : I) : 0 ≤ diskCenter t :=
  div_nonneg (sub_nonneg.mpr t.property.2) (by norm_num)

private theorem radius_pos (t : I) : 0 < diskRadius t := by
  dsimp [diskRadius]
  linarith [t.property.1]

private theorem center_add_radius_lt (t : I) : diskCenter t + diskRadius t < 1 := by
  dsimp [diskCenter, diskRadius]
  linarith [t.property.2]

private theorem abs_sub_center_lt_radius (t : I) {x : ℝ} (hx : 0 < x) (hx' : x < 5 / 6) :
    |x - diskCenter t| < diskRadius t := by
  apply abs_lt.mpr
  dsimp [diskCenter, diskRadius]
  constructor <;> linarith [t.property.1]

private theorem innerCircle_mem (t : I) (u : Circle) :
    (diskCenter t : ℂ) + diskRadius t • (u : ℂ) ∈ puncturedCrossingDisk := by
  have hn : ‖diskRadius t • (u : ℂ)‖ = diskRadius t := by
    rw [norm_smul, Real.norm_of_nonneg (radius_pos t).le, Circle.norm_coe, mul_one]
  have hneq (x : ℝ) (hx : 0 < x) (hx' : x < 5 / 6) :
      (diskCenter t : ℂ) + diskRadius t • (u : ℂ) ≠ x := by
    intro he
    have he' := congrArg (fun w : ℂ ↦ ‖w - (diskCenter t : ℂ)‖) he
    rw [add_sub_cancel_left, hn, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at he'
    exact (abs_sub_center_lt_radius t hx hx').not_ge he'.le
  refine ⟨mem_ball_zero_iff.mpr ?_, ?_⟩
  · exact (norm_add_le _ _).trans_lt (by
      rw [Complex.norm_real, Real.norm_of_nonneg (center_nonneg t), hn]
      exact center_add_radius_lt t)
  · intro h
    have hb := puncture_bounds
    rcases (Set.mem_insert_iff.mp h) with he | he
    · exact hneq _ hb.1 (hb.2.1.trans (by norm_num)) he
    · exact hneq _ ((by norm_num : (0 : ℝ) < 1 / 3).trans hb.2.2.1) hb.2.2.2
        (Set.mem_singleton_iff.mp he)

private def innerCircle (t : I) (u : Circle) : puncturedCrossingDisk :=
  ⟨(diskCenter t : ℂ) + diskRadius t • (u : ℂ), innerCircle_mem t u⟩

private theorem innerCircle_continuous :
    Continuous (fun p : I × Circle ↦ innerCircle p.1 p.2) := by
  apply Continuous.subtype_mk
  have hc : Continuous diskCenter := by unfold diskCenter; fun_prop
  have hr : Continuous diskRadius := by unfold diskRadius; fun_prop
  exact (Complex.continuous_ofReal.comp (hc.comp continuous_fst)).add
    ((hr.comp continuous_fst).smul (continuous_subtypeVal.comp continuous_snd))

private def upperUnit : Circle := Circle.exp (Real.pi / 2)
private def lowerUnit : Circle := Circle.exp (3 * Real.pi / 2)

private theorem upperUnit_val : (upperUnit : ℂ) = Complex.I := by simp [upperUnit, Circle.coe_exp]

private theorem lowerUnit_val : (lowerUnit : ℂ) = -Complex.I := by
  rw [lowerUnit, show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Circle.coe_exp]
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  simp [Complex.exp_pi_div_two_mul_I]

private theorem continuousCircleExp : Continuous Circle.exp := by
  apply Continuous.subtype_mk
  change Continuous (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I))
  fun_prop

private def arcDirection (a : ℝ) (t : I) : Circle :=
  Circle.exp (a + Real.pi * t)

private theorem arcDirection_continuous (a : ℝ) : Continuous (arcDirection a) :=
  continuousCircleExp.comp (by fun_prop)

private def innerCircleMap (s : I) : C(Circle, puncturedCrossingDisk) where
  toFun := innerCircle s
  continuous_toFun := by
    have h : Continuous (fun u : Circle ↦ (diskCenter s : ℂ) + diskRadius s • (u : ℂ)) :=
      continuous_const.add ((continuous_const : Continuous (fun _ : Circle ↦ diskRadius s)).smul
        (continuous_subtypeVal : Continuous (Subtype.val : Circle → ℂ)))
    exact h.subtype_mk (innerCircle_mem s)

private def leftUnitArc : Path upperUnit lowerUnit where
  toFun := arcDirection (Real.pi / 2)
  continuous_toFun := arcDirection_continuous _
  source' := by simp [arcDirection, upperUnit]
  target' := by
    change Circle.exp (Real.pi / 2 + Real.pi * (1 : I)) = Circle.exp (3 * Real.pi / 2)
    congr 1
    norm_num
    ring

private def rightUnitArc : Path lowerUnit upperUnit where
  toFun := arcDirection (3 * Real.pi / 2)
  continuous_toFun := arcDirection_continuous _
  source' := by simp [arcDirection, lowerUnit]
  target' := by
    have h : 3 * Real.pi / 2 + Real.pi * (1 : I) = Real.pi / 2 + 2 * Real.pi * (1 : ℤ) := by
      norm_num
      ring
    change Circle.exp (3 * Real.pi / 2 + Real.pi * (1 : I)) = upperUnit
    rw [h, Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one]
    rfl

private def leftArc : Path (innerCircle 0 upperUnit) (innerCircle 0 lowerUnit) :=
  leftUnitArc.map (innerCircleMap 0).continuous

private def rightArc : Path (innerCircle 0 lowerUnit) (innerCircle 0 upperUnit) :=
  rightUnitArc.map (innerCircleMap 0).continuous

private def chordCoord (t : I) : ℂ := (1 / 3 : ℂ) + ((t : ℝ) - 1 / 2 : ℝ) • Complex.I

private theorem chordCoord_continuous : Continuous chordCoord := by
  unfold chordCoord
  fun_prop

private theorem chord_mem (t : I) : chordCoord t ∈ puncturedCrossingDisk := by
  refine ⟨mem_ball_zero_iff.mpr ?_, ?_⟩
  · unfold chordCoord
    apply (norm_add_le _ _).trans_lt
    rw [norm_smul, Complex.norm_I, mul_one, Real.norm_eq_abs,
      show ‖(1 / 3 : ℂ)‖ = 1 / 3 by norm_num]
    have h : |(t : ℝ) - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [t.property.1],
      by linarith [t.property.2]⟩
    linarith
  · intro h
    have hp := puncture_bounds
    rcases Set.mem_insert_iff.mp h with he | he
    · have h := congrArg Complex.re he
      simp [chordCoord] at h
      exact (ne_of_lt hp.2.1) (by simpa [one_div] using h.symm)
    · have h := congrArg Complex.re (Set.mem_singleton_iff.mp he)
      simp [chordCoord] at h
      exact (ne_of_lt hp.2.2.1) (by simpa [one_div] using h)

private def returningChord : Path (innerCircle 0 lowerUnit) (innerCircle 0 upperUnit) where
  toFun t := ⟨chordCoord t, chord_mem t⟩
  continuous_toFun := chordCoord_continuous.subtype_mk _
  source' := by
    apply Subtype.ext
    change chordCoord 0 = (_ : ℂ) + _ • (lowerUnit : ℂ)
    rw [lowerUnit_val]
    simp [chordCoord, diskCenter, diskRadius, Complex.real_smul]
  target' := by
    apply Subtype.ext
    change chordCoord 1 = (_ : ℂ) + _ • (upperUnit : ℂ)
    rw [upperUnit_val]
    norm_num [chordCoord, diskCenter, diskRadius, Complex.real_smul]

private def diskLeftLoop : Path (innerCircle 0 upperUnit) (innerCircle 0 upperUnit) :=
  leftArc.trans returningChord

private def diskRightLoop : Path (innerCircle 0 upperUnit) (innerCircle 0 upperUnit) :=
  returningChord.symm.trans rightArc

private theorem innerCircle_zero_re (u : Circle) :
    (innerCircle 0 u).val.re = 1 / 3 + (u : ℂ).re / 2 := by
  change ((diskCenter 0 : ℂ) + diskRadius 0 • (u : ℂ)).re = _
  simp [diskCenter, diskRadius, Complex.real_smul, Complex.mul_re, div_eq_mul_inv, mul_comm]

private theorem leftUnitArc_re_nonpos (t : I) : (leftUnitArc t : ℂ).re ≤ 0 := by
  change (Circle.exp (Real.pi / 2 + Real.pi * t) : ℂ).re ≤ 0
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  exact Real.cos_nonpos_of_pi_div_two_le_of_le
    (le_add_of_nonneg_right (mul_nonneg Real.pi_pos.le t.property.1))
    (by linarith [mul_le_mul_of_nonneg_left t.property.2 Real.pi_pos.le])

private theorem rightUnitArc_re_nonneg (t : I) : 0 ≤ (rightUnitArc t : ℂ).re := by
  change 0 ≤ (Circle.exp (3 * Real.pi / 2 + Real.pi * t) : ℂ).re
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  rw [show 3 * Real.pi / 2 + Real.pi * (t : ℝ) =
    -(Real.pi / 2) + Real.pi * (t : ℝ) + 2 * Real.pi by ring, Real.cos_add_two_pi]
  exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (le_add_of_nonneg_right (mul_nonneg Real.pi_pos.le t.property.1))
    (by linarith [mul_le_mul_of_nonneg_left t.property.2 Real.pi_pos.le])

private theorem chordCoord_re (t : I) : (chordCoord t).re = 1 / 3 := by
  simp [chordCoord, Complex.real_smul, Complex.mul_re, one_div]

private theorem diskLeftLoop_re (t : I) : (diskLeftLoop t).val.re ≤ 1 / 3 := by
  rw [diskLeftLoop, Path.trans_apply]
  split_ifs
  · change (innerCircle 0 (leftUnitArc _)).val.re ≤ _
    rw [innerCircle_zero_re]
    exact add_le_of_nonpos_right
      (div_nonpos_of_nonpos_of_nonneg (leftUnitArc_re_nonpos _) (by norm_num))
  · exact (chordCoord_re _).le

private theorem diskRightLoop_re (t : I) : 1 / 3 ≤ (diskRightLoop t).val.re := by
  rw [diskRightLoop, Path.trans_apply]
  split_ifs
  · exact (chordCoord_re _).symm.le
  · change _ ≤ (innerCircle 0 (rightUnitArc _)).val.re
    rw [innerCircle_zero_re]
    exact le_add_of_nonneg_right (div_nonneg (rightUnitArc_re_nonneg _) (by norm_num))

private def diskCircleDirection (t : I) : Circle :=
  Circle.exp (Real.pi / 2 + 2 * Real.pi * t)

private theorem diskCircleDirection_continuous : Continuous diskCircleDirection :=
  continuousCircleExp.comp (by fun_prop)

private def diskCircleUnitLoop : Path upperUnit upperUnit where
  toFun := diskCircleDirection
  continuous_toFun := diskCircleDirection_continuous
  source' := by simp [diskCircleDirection, upperUnit]
  target' := by
    have h : Real.pi / 2 + 2 * Real.pi * (1 : I) = Real.pi / 2 + 2 * Real.pi * (1 : ℤ) := by simp
    change Circle.exp (Real.pi / 2 + 2 * Real.pi * (1 : I)) = upperUnit
    rw [h, Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one]
    rfl

private def diskCircleLoop (s : I) : Path (innerCircle s upperUnit) (innerCircle s upperUnit) :=
  diskCircleUnitLoop.map (innerCircleMap s).continuous

private theorem diskCircleLoop_zero : diskCircleLoop 0 = leftArc.trans rightArc := by
  apply Path.ext
  funext t
  rw [Path.trans_apply]
  split_ifs
  · change innerCircle 0 (Circle.exp (Real.pi / 2 + 2 * Real.pi * (t : ℝ))) =
      innerCircle 0 (Circle.exp (Real.pi / 2 + Real.pi * (2 * (t : ℝ))))
    rw [show Real.pi / 2 + 2 * Real.pi * (t : ℝ) =
      Real.pi / 2 + Real.pi * (2 * (t : ℝ)) by ring]
  · change innerCircle 0 (Circle.exp (Real.pi / 2 + 2 * Real.pi * (t : ℝ))) =
      innerCircle 0 (Circle.exp (3 * Real.pi / 2 + Real.pi * (2 * (t : ℝ) - 1)))
    rw [show Real.pi / 2 + 2 * Real.pi * (t : ℝ) =
      3 * Real.pi / 2 + Real.pi * (2 * (t : ℝ) - 1) by ring]

private theorem diskCircleLoop_comparison :
    ∃ p : Path (innerCircle 0 upperUnit) (innerCircle 1 upperUnit),
      ((diskCircleLoop 0).trans p).Homotopic (p.trans (diskCircleLoop 1)) := by
  refine Path.exists_trans_homotopic_trans_of_homotopicWith
    (γ₀ := diskCircleLoop 0) (γ₁ := diskCircleLoop 1) ⟨?_⟩
  exact {
    toFun := fun p ↦ innerCircle p.1 (diskCircleDirection p.2)
    continuous_toFun := by
      have hc' : Continuous diskCenter := by unfold diskCenter; fun_prop
      have hc : Continuous (fun p : I × I ↦ (diskCenter p.1 : ℂ)) :=
        Complex.continuous_ofReal.comp (hc'.comp continuous_fst)
      have hr : Continuous (fun p : I × I ↦ diskRadius p.1) := by unfold diskRadius; fun_prop
      have hd : Continuous (fun p : I × I ↦ (diskCircleDirection p.2 : ℂ)) :=
        continuous_subtypeVal.comp (diskCircleDirection_continuous.comp continuous_snd)
      exact (hc.add (hr.smul hd)).subtype_mk (fun p ↦ innerCircle_mem p.1 (diskCircleDirection p.2))
    map_zero_left := fun _ ↦ rfl
    map_one_left := fun _ ↦ rfl
    prop' := fun t ↦ (diskCircleLoop t).source.trans (diskCircleLoop t).target.symm }

/-- The common basepoint of the two crossing-disk loops. -/
def crossingDiskBase : LinkComplement := sphericalCrossingDisk (innerCircle 0 upperUnit)

/-- The basepoint of the circular parallel to the crossing circle. -/
def crossingParallelBase : LinkComplement := sphericalCrossingDisk (innerCircle 1 upperUnit)

/-- The left semicircle and returning chord, based at the top of the chord. -/
def crossingDiskLeftLoop : Path crossingDiskBase crossingDiskBase :=
  diskLeftLoop.map sphericalCrossingDisk.continuous

/-- The reversed chord and right semicircle, based at the top of the chord. -/
def crossingDiskRightLoop : Path crossingDiskBase crossingDiskBase :=
  diskRightLoop.map sphericalCrossingDisk.continuous

/-- The positive circular parallel inside the crossing disk. -/
def crossingDiskParallel : Path crossingParallelBase crossingParallelBase :=
  (diskCircleLoop 1).map sphericalCrossingDisk.continuous

/-- In the actual link complement the crossing-disk parallel is the ordered product
of the two disk loops, with basing transported across the disk (X l.947–955, l.1034–1037). -/
theorem crossingDiskParallel_based_product :
    ∃ p : Path crossingDiskBase crossingParallelBase,
      pathClass ((p.trans crossingDiskParallel).trans p.symm) =
        pathClass crossingDiskLeftLoop * pathClass crossingDiskRightLoop := by
  obtain ⟨p, hp⟩ := diskCircleLoop_comparison
  let p' := p.map sphericalCrossingDisk.continuous
  refine ⟨p', ?_⟩
  have hf := hp.map sphericalCrossingDisk
  rw [Path.map_trans, Path.map_trans] at hf
  have h := pathClass_eq (hf.symm.hcomp (Path.Homotopic.refl p'.symm))
  change pathClass ((p'.trans crossingDiskParallel).trans p'.symm) =
    pathClass crossingDiskLeftLoop * pathClass crossingDiskRightLoop
  change pathClass ((p'.trans crossingDiskParallel).trans p'.symm) =
    pathClass ((((diskCircleLoop 0).map sphericalCrossingDisk.continuous).trans p').trans
      p'.symm) at h
  let loop := (diskCircleLoop 0).map sphericalCrossingDisk.continuous
  have hc : ((loop.trans p').trans p'.symm).Homotopic loop := by
    rw [← Path.Homotopic.Quotient.eq]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  rw [h, pathClass_eq hc]
  unfold loop
  rw [diskCircleLoop_zero]
  change pathClass ((leftArc.trans rightArc).map sphericalCrossingDisk.continuous) =
    pathClass (diskLeftLoop.map sphericalCrossingDisk.continuous) *
      pathClass (diskRightLoop.map sphericalCrossingDisk.continuous)
  rw [← pathClass_trans, ← Path.map_trans]
  apply pathClass_eq
  apply Path.Homotopic.map _ sphericalCrossingDisk
  rw [← Path.Homotopic.Quotient.eq]
  simp only [diskLeftLoop, diskRightLoop, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk returningChord),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

/-- The left loop stays on the side of the chord with the left puncture. -/
theorem crossingDiskLeftLoop_chart (t : I) :
    ∃ z : ℂ, z.re ≤ -2 / 3 ∧ (crossingDiskLeftLoop t).val = chart (z, 0) := by
  refine ⟨(diskLeftLoop t).val - 1, ?_, rfl⟩
  rw [Complex.sub_re, Complex.one_re]
  linarith [diskLeftLoop_re t]

/-- The right loop stays on the side of the chord with the right puncture. -/
theorem crossingDiskRightLoop_chart (t : I) :
    ∃ z : ℂ, -2 / 3 ≤ z.re ∧ (crossingDiskRightLoop t).val = chart (z, 0) := by
  refine ⟨(diskRightLoop t).val - 1, ?_, rfl⟩
  rw [Complex.sub_re, Complex.one_re]
  linarith [diskRightLoop_re t]

/-- The plotted parallel is the counterclockwise circle of radius `11/12` centred at `-1`
in the original crossing plane (X l.947–955). -/
theorem crossingDiskParallel_chart (t : I) :
    (crossingDiskParallel t).val =
      chart ((11 / 12 : ℝ) • (Circle.exp (Real.pi / 2 + 2 * Real.pi * t) : ℂ) - 1, 0) := by
  change chart ((diskCenter 1 : ℂ) + diskRadius 1 • (diskCircleDirection t : ℂ) - 1, 0) = _
  simp [diskCenter, diskRadius, diskCircleDirection]

/-- The complement after retaining just the crossing circle. -/
abbrev CrossingComplement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  (range fun u : Circle ↦ link 1 u)ᶜ

/-- Forgetting the first component includes the link complement into the crossing-circle
complement. -/
def forgetFirstComponent : C(LinkComplement, CrossingComplement) where
  toFun z := ⟨z.val, fun h ↦ z.property (mem_iUnion_of_mem 1 h)⟩
  continuous_toFun := continuous_subtypeVal.subtype_mk _

private theorem in_crossingComplement (z : Metric.ball (0 : ℂ) 1) :
    chart (z.val - 1, 0) ∈ CrossingComplement := by
  rintro ⟨u, hu⟩
  have hu' : chart (crossing u) = chart (z.val - 1, 0) := hu
  have h := congrArg Prod.fst (crossingChartEmbedding.isEmbedding.injective hu')
  change (u : ℂ) - 1 = z.val - 1 at h
  have hz := mem_ball_zero_iff.mp z.property
  rw [← sub_left_injective h, Circle.norm_coe] at hz
  exact (lt_irrefl _ hz)

private def fullDiskEmbedding : C(Metric.ball (0 : ℂ) 1, CrossingComplement) where
  toFun z := ⟨chart (z.val - 1, 0), in_crossingComplement z⟩
  continuous_toFun := by
    have h : Continuous (fun z : Metric.ball (0 : ℂ) 1 ↦ (z.val - 1, (0 : ℝ))) := by fun_prop
    exact (crossingChartEmbedding.contMDiff.continuous.comp h).subtype_mk in_crossingComplement

private def toFullDisk : C(puncturedCrossingDisk, Metric.ball (0 : ℂ) 1) where
  toFun z := ⟨z.val, z.property.1⟩
  continuous_toFun := continuous_subtypeVal.subtype_mk _

/-- After forgetting the first component the parallel bounds the horizontal disk, so its
based fundamental-group class is trivial (X l.953–955). -/
theorem crossingDiskParallel_forgetFirst :
    pathClass (crossingDiskParallel.map forgetFirstComponent.continuous) = 1 := by
  haveI : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  let γ := (diskCircleLoop 1).map toFullDisk.continuous
  have h := (SimplyConnectedSpace.paths_homotopic γ (Path.refl _)).map fullDiskEmbedding
  exact (pathClass_eq h).trans pathClass_refl

end

end ExoticS4.KnotBar.Satellite.FourPlat
