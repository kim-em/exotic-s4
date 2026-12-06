import ExoticS4.Paper.Manifold.FourPlatLowerCapSweep

/-!
# The two middle meridians across the crossing level

The left oval lies inside the crossing disk at height zero, and the right oval
lies outside it. Both avoid all four strands throughout their height sweep.
The homotopy retains the two distinct basepoint tracks (X l.947–955).
-/

open Set Topology unitInterval

namespace ExoticS4.KnotBar.Satellite.FourPlat

noncomputable section

/-- The straight slab from the foot of the twist box through the crossing level
(X l.947–950). -/
abbrev CrossingHeight := Icc (-1 / 12 : ℝ) (3 / 4)

private theorem gate_bounds (h : CrossingHeight) : 1 / 4 ≤ lowerCapGate h ∧ lowerCapGate h ≤ 1 := by
  have hlo : -3 / 4 ≤ (h : ℝ) := by linarith [h.property.1]
  have hs := lowerCapGate_sq hlo
  have hp := (lowerCapGate_pos hlo).le
  constructor
  · exact (sq_le_sq₀ (by norm_num) hp).mp (by linarith [h.property.1])
  · exact (sq_le_sq₀ hp (by norm_num)).mp (by linarith [h.property.2])

private theorem lowerStrand_re_gt {z : Circle} (h : -1 / 12 ≤ (strand z).2) :
    1 / 4 < |(z : ℂ).re| := by
  apply (sq_lt_sq₀ (by norm_num) (abs_nonneg _)).mp
  rw [sq_abs]
  change -1 / 12 ≤ 2 * (z : ℂ).re ^ 2 - 1 + (z : ℂ).im / 2 at h
  nlinarith [Complex.im_le_norm (z : ℂ), Circle.norm_coe z]

private def sideSign (left : Bool) : ℝ :=
  if left then -1 else 1

/-- A positively oriented oval around one of the middle strands. The gates on
either side of the left puncture are `-r` and `-1/4`, with the right gates
obtained by reflection (X l.947–950). -/
def lowerSideCoord (left : Bool) (h : CrossingHeight) (u : Circle) : ℂ :=
  ⟨(sideSign left * (lowerCapGate h + 1 / 4) - (lowerCapGate h - 1 / 4) * (u : ℂ).im) / 2,
    (1 / 8) * (u : ℂ).re⟩

private theorem im_bounds (u : Circle) : -(1 : ℝ) ≤ (u : ℂ).im ∧ (u : ℂ).im ≤ 1 :=
  abs_le.mp ((Complex.abs_im_le_norm (u : ℂ)).trans_eq (Circle.norm_coe u))

private theorem sideCoord_re_left (h : CrossingHeight) (u : Circle) :
    -1 ≤ (lowerSideCoord true h u).re ∧ (lowerSideCoord true h u).re ≤ -1 / 4 := by
  have hg := gate_bounds h
  have h₀ := mul_nonneg (sub_nonneg.mpr hg.1) (sub_nonneg.mpr (im_bounds u).2)
  have h₁ := mul_nonneg (sub_nonneg.mpr hg.1) (show 0 ≤ 1 + (u : ℂ).im by
    linarith [(im_bounds u).1])
  simp only [lowerSideCoord, sideSign, ite_true, neg_one_mul]
  exact ⟨by nlinarith, by nlinarith⟩

private theorem sideCoord_re_right (h : CrossingHeight) (u : Circle) :
    1 / 4 ≤ (lowerSideCoord false h u).re ∧ (lowerSideCoord false h u).re ≤ 1 := by
  have hg := gate_bounds h
  have h₀ := mul_nonneg (sub_nonneg.mpr hg.1) (sub_nonneg.mpr (im_bounds u).2)
  have h₁ := mul_nonneg (sub_nonneg.mpr hg.1) (show 0 ≤ 1 + (u : ℂ).im by
    linarith [(im_bounds u).1])
  simp only [lowerSideCoord, sideSign, reduceCtorEq, ite_false, one_mul]
  exact ⟨by nlinarith, by nlinarith⟩

private theorem sideCoord_continuous (left : Bool) :
    Continuous (fun p : CrossingHeight × Circle ↦ lowerSideCoord left p.1 p.2) :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (show Continuous (fun p : CrossingHeight × Circle ↦
      ((sideSign left * (lowerCapGate p.1 + 1 / 4) -
        (lowerCapGate p.1 - 1 / 4) * (p.2 : ℂ).im) / 2, (1 / 8) * (p.2 : ℂ).re)) from by
      unfold lowerCapGate
      fun_prop)

private theorem lowerSideCoord_strand (left : Bool) (h : CrossingHeight) (u : Circle) :
    (lowerSideCoord left h u, (h : ℝ)) ∉ range strand := by
  rintro ⟨z, hz⟩
  have hh : (strand z).2 = (h : ℝ) := congrArg Prod.snd hz
  have hre := lowerStrand_real (hh.trans_le h.property.2)
  have hc := hre.symm.trans (congrArg Prod.fst hz)
  have hi : 0 = (1 / 8) * (u : ℂ).re := congrArg Complex.im hc
  have hr : (u : ℂ).re = 0 := by linarith
  have hunit : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe u
  have hsign : (u : ℂ).im = 1 ∨ (u : ℂ).im = -1 :=
    sq_eq_one_iff.mp (by simpa [hr] using hunit)
  have hx : (z : ℂ).re = (lowerSideCoord left h u).re := by
    simpa only [Complex.ofReal_re] using congrArg (fun w : ℂ ↦ w.re) hc
  have hgap := lowerStrand_re_gt (hh ▸ h.property.1)
  have hgate := lowerCapGate_clear (by linarith [h.property.1]) h.property.2 hh
  cases left <;> rcases hsign with hsign | hsign <;>
    simp [lowerSideCoord, sideSign, hsign] at hx
  · apply (not_lt_of_ge (le_of_eq ?_)) hgap
    rw [show (z : ℂ).re = 1 / 4 by linarith]
    norm_num
  · exact hgate (by rw [show (z : ℂ).re = lowerCapGate h by linarith])
  · exact hgate (by rw [show (z : ℂ).re = -lowerCapGate h by linarith, neg_sq])
  · apply (not_lt_of_ge (le_of_eq ?_)) hgap
    rw [show (z : ℂ).re = -1 / 4 by linarith]
    norm_num

private theorem lowerSideCoord_crossing (left : Bool) (h : CrossingHeight) (u : Circle) :
    (lowerSideCoord left h u, (h : ℝ)) ∉ range crossing := by
  rintro ⟨z, hz⟩
  have he : (z : ℂ) = lowerSideCoord left h u + 1 := by
    rw [← show (z : ℂ) - 1 = lowerSideCoord left h u from congrArg Prod.fst hz,
      sub_add_cancel]
  cases left
  · have hx := (sideCoord_re_right h u).1
    have hl := Complex.re_le_norm (z : ℂ)
    rw [Circle.norm_coe, he, Complex.add_re, Complex.one_re] at hl
    linarith
  · have hx : |(z : ℂ).re| ≤ 3 / 4 := by
      rw [he, Complex.add_re, Complex.one_re]
      exact abs_le.mpr ⟨by linarith [(sideCoord_re_left h u).1],
        by linarith [(sideCoord_re_left h u).2]⟩
    have hy : |(z : ℂ).im| ≤ 1 / 8 := by
      rw [he, Complex.add_im, Complex.one_im, add_zero]
      change |(1 / 8) * (u : ℂ).re| ≤ 1 / 8
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
      exact mul_le_of_le_one_right (by norm_num)
        ((Complex.abs_re_le_norm (u : ℂ)).trans_eq (Circle.norm_coe u))
    have hx₂ := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3 / 4)).2 hx
    have hy₂ := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 8)).2 hy
    rw [sq_abs] at hx₂ hy₂
    have hz₂ : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, sq] using Circle.normSq_coe z
    linarith

private theorem lowerSideCoord_mem (left : Bool) (h : CrossingHeight) (u : Circle) :
    chart (lowerSideCoord left h u, h) ∈ LinkComplement := by
  intro he
  obtain ⟨i, z, hz⟩ := mem_iUnion.mp he
  fin_cases i
  · exact lowerSideCoord_strand left h u ⟨z, chart_embedding.isEmbedding.injective hz⟩
  · exact lowerSideCoord_crossing left h u ⟨z, chart_embedding.isEmbedding.injective hz⟩

/-- The middle-strand meridian sweep (X l.947–955). Each oval and its basepoint
stay on their own side of the crossing circle at the crossing level. -/
def lowerSideSweep (left : Bool) : C(CrossingHeight × Circle, LinkComplement) :=
  ⟨fun p ↦ ⟨chart (lowerSideCoord left p.1 p.2, p.1), lowerSideCoord_mem left p.1 p.2⟩,
    (chart_embedding.contMDiff.continuous.comp ((sideCoord_continuous left).prodMk
      (continuous_subtypeVal.comp continuous_fst))).subtype_mk _⟩

/-- The meridian oval at a marked height (X l.947–955). -/
def lowerSideAt (left : Bool) (h : CrossingHeight) : C(Circle, LinkComplement) :=
  (lowerSideSweep left).comp ⟨fun u ↦ (h, u), continuous_const.prodMk continuous_id⟩

/-- The actual sweep between two fixed heights (X l.947–955). -/
def lowerSideHomotopy (left : Bool) {a b : CrossingHeight} (p : Path a b) :
    (lowerSideAt left a).Homotopy (lowerSideAt left b) where
  toFun q := lowerSideSweep left (p q.1, q.2)
  continuous_toFun := (lowerSideSweep left).continuous.comp
    ((p.continuous.comp continuous_fst).prodMk continuous_snd)
  map_zero_left u := congrArg (fun h ↦ lowerSideSweep left (h, u)) p.source
  map_one_left u := congrArg (fun h ↦ lowerSideSweep left (h, u)) p.target

/-- Reading either middle meridian across the crossing level uses its own
based track (X l.947–955, l.1037–1039). -/
theorem lowerSide_transport (left : Bool) {a b : CrossingHeight} (p : Path a b) :
    PathGroup.conjPath ((lowerSideHomotopy left p).evalAt 1)
      (pathClass (Circle.expLoop.map (lowerSideAt left b).continuous)) =
        pathClass (Circle.expLoop.map (lowerSideAt left a).continuous) :=
  conjPath_eq_of_homotopic
    (Path.Homotopic.map_trans_evalAt (lowerSideHomotopy left p) Circle.expLoop)

/-- The common level used to compare the side ovals with cap `23`
(X l.947–950, l.1037–1039). -/
def belowCrossingHeight : CrossingHeight := ⟨-1 / 12, le_rfl, by norm_num⟩

private def innerCapHeight : LowerCapHeight := ⟨-1 / 12, by norm_num, le_rfl⟩

private def clip (left : Bool) (u : Circle) : ℝ :=
  let x := (lowerCapOvalCoord innerCapHeight u).re
  if left then min x 0 else max x 0

private def capCompareCoord (left : Bool) (s : I) (u : Circle) : ℂ :=
  ⟨(1 - (s : ℝ)) * clip left u + (s : ℝ) * (lowerSideCoord left belowCrossingHeight u).re,
    (1 / 8) * (u : ℂ).re⟩

private theorem capCompareCoord_continuous (left : Bool) :
    Continuous (fun p : I × Circle ↦ capCompareCoord left p.1 p.2) := by
  have hx : Continuous (fun u : Circle ↦ -lowerCapGate innerCapHeight * (u : ℂ).im) :=
    continuous_const.mul (Complex.continuous_im.comp continuous_subtypeVal)
  have hclip : Continuous (clip left) := by
    cases left
    · exact hx.max continuous_const
    · exact hx.min continuous_const
  have hside : Continuous (lowerSideCoord left belowCrossingHeight) := by
    change Continuous ((fun p : CrossingHeight × Circle ↦ lowerSideCoord left p.1 p.2) ∘
      fun u : Circle ↦ (belowCrossingHeight, u))
    exact (sideCoord_continuous left).comp (continuous_const.prodMk continuous_id)
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (show Continuous (fun p : I × Circle ↦
      ((1 - (p.1 : ℝ)) * clip left p.2 +
        (p.1 : ℝ) * (lowerSideCoord left belowCrossingHeight p.2).re,
       (1 / 8) * (p.2 : ℂ).re)) from by fun_prop)

private theorem gate_norm_or_small (left : Bool) (s : I) (u : Circle)
    (hr : (u : ℂ).re = 0) :
    (capCompareCoord left s u).re ^ 2 = lowerCapGate innerCapHeight ^ 2 ∨
      |(capCompareCoord left s u).re| ≤ 1 / 4 := by
  have hu : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe u
  have hs : (u : ℂ).im = 1 ∨ (u : ℂ).im = -1 :=
    sq_eq_one_iff.mp (by simpa [hr] using hu)
  have hg : 0 ≤ lowerCapGate innerCapHeight := (lowerCapGate_pos (by norm_num [innerCapHeight])).le
  have he : (innerCapHeight : ℝ) = (belowCrossingHeight : ℝ) := rfl
  cases left <;> rcases hs with hs | hs
  · right
    rw [show (capCompareCoord false s u).re = (s : ℝ) / 4 by
      simp [capCompareCoord, clip, lowerCapOvalCoord, lowerSideCoord, sideSign, hs,
        max_eq_right (neg_nonpos.mpr hg)]
      ring]
    rw [abs_of_nonneg (div_nonneg s.property.1 (by norm_num))]
    linarith [s.property.2]
  · left
    rw [show (capCompareCoord false s u).re = lowerCapGate innerCapHeight by
      simp [capCompareCoord, clip, lowerCapOvalCoord, lowerSideCoord, sideSign, hs,
        max_eq_left hg, ← he]
      ring]
  · left
    rw [show (capCompareCoord true s u).re = -lowerCapGate innerCapHeight by
      simp [capCompareCoord, clip, lowerCapOvalCoord, lowerSideCoord, sideSign, hs,
        min_eq_left (neg_nonpos.mpr hg), ← he]
      ring, neg_sq]
  · right
    rw [show (capCompareCoord true s u).re = -(s : ℝ) / 4 by
      simp [capCompareCoord, clip, lowerCapOvalCoord, lowerSideCoord, sideSign, hs,
        min_eq_right hg]
      ring]
    rw [abs_of_nonpos (by have := s.property.1; linarith)]
    linarith [s.property.2]

private theorem capCompareCoord_mem (left : Bool) (s : I) (u : Circle) :
    chart (capCompareCoord left s u, -1 / 12) ∈ LinkComplement := by
  intro he
  obtain ⟨i, z, hz⟩ := mem_iUnion.mp he
  fin_cases i
  · have hz' : strand z = (capCompareCoord left s u, -1 / 12) :=
      chart_embedding.isEmbedding.injective hz
    have hh : (strand z).2 = -1 / 12 := congrArg Prod.snd hz'
    have hc := (lowerStrand_real (by linarith)).symm.trans (congrArg Prod.fst hz')
    have hi : 0 = (1 / 8) * (u : ℂ).re := congrArg (fun w : ℂ ↦ w.im) hc
    have hx : (z : ℂ).re = (capCompareCoord left s u).re := by
      simpa only [Complex.ofReal_re] using congrArg (fun w : ℂ ↦ w.re) hc
    rcases gate_norm_or_small left s u (by linarith) with hgate | hsmall
    · exact lowerCapGate_clear (by norm_num) (by norm_num) hh (hx ▸ hgate)
    · exact (lowerStrand_re_gt hh.ge).not_ge (hx ▸ hsmall)
  · have hz' : crossing z = (capCompareCoord left s u, -1 / 12) :=
      chart_embedding.isEmbedding.injective hz
    have hh : (0 : ℝ) = -1 / 12 := congrArg Prod.snd hz'
    norm_num at hh

private def capCompare (left : Bool) : C(I × Circle, LinkComplement) :=
  ⟨fun p ↦ ⟨chart (capCompareCoord left p.1 p.2, -1 / 12),
      capCompareCoord_mem left p.1 p.2⟩,
    (chart_embedding.contMDiff.continuous.comp
      ((capCompareCoord_continuous left).prodMk continuous_const)).subtype_mk _⟩

private def clippedCap (left : Bool) : C(Circle, LinkComplement) :=
  (capCompare left).comp ⟨fun u ↦ (0, u), continuous_const.prodMk continuous_id⟩

private def clippedToSide (left : Bool) :
    (clippedCap left).Homotopy (lowerSideAt left belowCrossingHeight) where
  toFun := capCompare left
  continuous_toFun := (capCompare left).continuous
  map_zero_left _ := rfl
  map_one_left u := by
    apply Subtype.ext
    change chart (capCompareCoord left 1 u, -1 / 12) =
      chart (lowerSideCoord left belowCrossingHeight u, -1 / 12)
    apply congrArg (fun w : ℂ ↦ chart (w, -1 / 12))
    apply Complex.ext <;> simp [capCompareCoord, lowerSideCoord]

private theorem clippedCap_one (left : Bool) :
    clippedCap left 1 = lowerCapOvalAt innerCapHeight 1 := by
  apply Subtype.ext
  change chart (capCompareCoord left 0 1, -1 / 12) =
    chart (lowerCapOvalCoord innerCapHeight 1, -1 / 12)
  cases left <;> simp [capCompareCoord, lowerCapOvalCoord, clip]

private theorem clippedCap_neg_one (left : Bool) :
    clippedCap left (-1) = lowerCapOvalAt innerCapHeight (-1) := by
  apply Subtype.ext
  change chart (capCompareCoord left 0 (-1), -1 / 12) =
    chart (lowerCapOvalCoord innerCapHeight (-1), -1 / 12)
  cases left <;> simp [capCompareCoord, lowerCapOvalCoord, clip]

private def clippedHalfLeft (left : Bool) :
    Path (lowerCapOvalAt innerCapHeight 1) (lowerCapOvalAt innerCapHeight (-1)) :=
  (twistBoxLeftHalfCircle.map (clippedCap left).continuous).cast
    (clippedCap_one left).symm (clippedCap_neg_one left).symm

private def clippedHalfRight (left : Bool) :
    Path (lowerCapOvalAt innerCapHeight (-1)) (lowerCapOvalAt innerCapHeight 1) :=
  (twistBoxRightHalfCircle.map (clippedCap left).continuous).cast
    (clippedCap_neg_one left).symm (clippedCap_one left).symm

private theorem halfLeft_im (t : I) : 0 ≤ (twistBoxLeftHalfCircle t : ℂ).im := by
  change 0 ≤ (Circle.exp (Real.pi * (t : ℝ)) : ℂ).im
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_nonneg t.property.1)
    (mul_le_of_le_one_right Real.pi_nonneg t.property.2)

private theorem halfRight_im (t : I) : (twistBoxRightHalfCircle t : ℂ).im ≤ 0 := by
  change (Circle.exp (Real.pi + Real.pi * (t : ℝ)) : ℂ).im ≤ 0
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, add_comm, Real.sin_add_pi]
  exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_nonneg t.property.1) (mul_le_of_le_one_right Real.pi_nonneg t.property.2))

private theorem clippedLeft_outer :
    clippedHalfLeft true =
      twistBoxLeftHalfCircle.map (lowerCapOvalAt innerCapHeight).continuous := by
  apply Path.ext
  funext t
  apply Subtype.ext
  change chart (capCompareCoord true 0 (twistBoxLeftHalfCircle t), -1 / 12) =
    chart (lowerCapOvalCoord innerCapHeight (twistBoxLeftHalfCircle t), -1 / 12)
  have h : -(lowerCapGate innerCapHeight * (twistBoxLeftHalfCircle t : ℂ).im) ≤ 0 :=
    neg_nonpos.mpr (mul_nonneg (Real.sqrt_nonneg _) (halfLeft_im t))
  simp [capCompareCoord, clip, lowerCapOvalCoord, min_eq_left h]

private theorem clippedRight_outer :
    clippedHalfRight false =
      twistBoxRightHalfCircle.map (lowerCapOvalAt innerCapHeight).continuous := by
  apply Path.ext
  funext t
  apply Subtype.ext
  change chart (capCompareCoord false 0 (twistBoxRightHalfCircle t), -1 / 12) =
    chart (lowerCapOvalCoord innerCapHeight (twistBoxRightHalfCircle t), -1 / 12)
  have h : 0 ≤ -(lowerCapGate innerCapHeight * (twistBoxRightHalfCircle t : ℂ).im) :=
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (halfRight_im t))
  simp [capCompareCoord, clip, lowerCapOvalCoord, max_eq_left h]

private theorem clippedMiddle_eq : clippedHalfRight true = (clippedHalfLeft false).symm := by
  apply Path.ext
  funext t
  apply Subtype.ext
  change chart (capCompareCoord true 0 (twistBoxRightHalfCircle t), -1 / 12) =
    chart (capCompareCoord false 0 (twistBoxLeftHalfCircle (unitInterval.symm t)), -1 / 12)
  have hR : 0 ≤ -(lowerCapGate innerCapHeight * (twistBoxRightHalfCircle t : ℂ).im) :=
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (halfRight_im t))
  have hL : -(lowerCapGate innerCapHeight *
      (twistBoxLeftHalfCircle (unitInterval.symm t) : ℂ).im) ≤ 0 :=
    neg_nonpos.mpr (mul_nonneg (Real.sqrt_nonneg _) (halfLeft_im (unitInterval.symm t)))
  have hRe : (twistBoxRightHalfCircle t : ℂ).re =
      (twistBoxLeftHalfCircle (unitInterval.symm t) : ℂ).re := by
    change (Circle.exp (Real.pi + Real.pi * (t : ℝ)) : ℂ).re =
      (Circle.exp (Real.pi * (1 - (t : ℝ))) : ℂ).re
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    rw [add_comm, Real.cos_add_pi, mul_sub, mul_one, Real.cos_sub, Real.cos_pi, Real.sin_pi]
    ring
  simp [capCompareCoord, clip, lowerCapOvalCoord, min_eq_right hR, max_eq_right hL, hRe]

private theorem clippedLoop (left : Bool) :
    (Circle.expLoop.map (clippedCap left).continuous).cast
      (clippedCap_one left).symm (clippedCap_one left).symm =
        (clippedHalfLeft left).trans (clippedHalfRight left) := by
  rw [twistBox_halfCircles, Path.map_trans]
  exact Path.cast_trans _ _ _ (clippedCap_neg_one left).symm _

private theorem clippedProduct_null :
    pathClass ((clippedHalfLeft true).trans (clippedHalfRight true)) *
      pathClass ((clippedHalfLeft false).trans (clippedHalfRight false)) = 1 := by
  rw [← pathClass_trans, clippedLeft_outer, clippedRight_outer, clippedMiddle_eq]
  rw [← lowerCapOval_null innerCapHeight]
  apply pathClass_eq
  rw [twistBox_halfCircles, Path.map_trans]
  apply Path.Homotopic.trans
    (Path.Homotopic.trans_assoc _ _ _)
  rw [← Path.Homotopic.Quotient.eq]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

/-- A path from the common cap base to one of the side-oval basepoints below
the crossing (X l.947–950, l.1037–1039). -/
def lowerSideCapWhisker (left : Bool) :
    Path (lowerCapOvalAt innerCapHeight 1) (lowerSideAt left belowCrossingHeight 1) :=
  ((clippedToSide left).evalAt 1).cast (clippedCap_one left).symm rfl

private theorem lowerSideCapWhisker_apply_class (left : Bool) :
    PathGroup.conjPath (lowerSideCapWhisker left)
      (pathClass (Circle.expLoop.map (lowerSideAt left belowCrossingHeight).continuous)) =
        pathClass ((clippedHalfLeft left).trans (clippedHalfRight left)) := by
  have h := (Path.Homotopic.map_trans_evalAt (clippedToSide left) Circle.expLoop).pathCast
    (clippedCap_one left).symm rfl
  exact conjPath_eq_of_homotopic (by
    simpa only [Path.cast_trans _ _ _ (clippedCap_one left).symm,
      Path.cast_trans _ _ _ rfl, Path.cast_rfl_rfl, lowerSideCapWhisker, clippedLoop] using h)

/-- The two side ovals, whiskered to the common lower base, satisfy cap `23`.
The order is left then right (X l.947–955, l.1037–1039). -/
theorem lowerSideCap_product :
    PathGroup.conjPath (lowerSideCapWhisker true)
      (pathClass (Circle.expLoop.map (lowerSideAt true belowCrossingHeight).continuous)) *
    PathGroup.conjPath (lowerSideCapWhisker false)
      (pathClass (Circle.expLoop.map (lowerSideAt false belowCrossingHeight).continuous)) = 1 := by
  rw [lowerSideCapWhisker_apply_class, lowerSideCapWhisker_apply_class]
  exact clippedProduct_null

end

end ExoticS4.KnotBar.Satellite.FourPlat
