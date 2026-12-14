import ExoticS4.Paper.Manifold.FourPlatCrossingLocalMeridians

/-!
# Original access paths to the negative strand meridians

The two straight paths from the original inside marking to the local meridians lie inside
the physical crossing disk. Their strictly decreasing squared radius determines how they meet
the untwisting annulus (X, lines 947–955 and 1034–1039).
-/

open TauCeti Set Topology Metric Complex
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

private theorem strandSlice_im_zero (h : Height) {w : ℂ} (hw : w ∈ strandSlice h.val) :
    w.im = 0 := by
  rw [strandSlice_eq h] at hw
  rcases hw with he | he | he | he <;> rw [he] <;> simp

/-- The horizontal coordinate of the original inside mark at height `h` (X, lines 947–955). -/
def insideSliceMark (h : Height) : Slice h :=
  ⟨(crossingMark true).val.1, by
    intro hm
    have him := strandSlice_im_zero h hm
    change ((11 / 12 : ℝ) • Complex.I - 1).im = 0 at him
    norm_num [Complex.real_smul] at him⟩

private theorem insideSliceMark_re (h : Height) : (insideSliceMark h).val.re = -1 := by
  change ((11 / 12 : ℝ) • Complex.I - 1).re = -1
  norm_num [Complex.real_smul]

/-- The original inside marking has positive imaginary coordinate (X, lines 947–955). -/
theorem insideSliceMark_im (h : Height) : (insideSliceMark h).val.im = 11 / 12 := by
  change ((11 / 12 : ℝ) • Complex.I - 1).im = 11 / 12
  norm_num [Complex.real_smul]

/-- The selected common inside marking lies in the physical crossing disk
(X, lines 947–955 and 1034–1039). -/
theorem insideSliceMark_mem (h : Height) :
    (insideSliceMark h).val ∈ ball (-1 : ℂ) 1 := by
  change ((11 / 12 : ℝ) • Complex.I - 1) ∈ ball (-1 : ℂ) 1
  rw [mem_ball, dist_eq_norm, sub_neg_eq_add, sub_add_cancel, norm_smul, Complex.norm_I]
  norm_num

/-- The original inside marking lies beyond the outer edge (X, lines 947–955). -/
theorem outer_annulus_lt_insideSliceMark (h : Height) :
    h.val / 2 + 7 / 16 < normSq (insideSliceMark h).val := by
  rw [Complex.normSq_apply, insideSliceMark_re, insideSliceMark_im]
  linarith [h.property.2]

private def insideSegmentCoord (h : Height) (q : Slice h) (t : I) : ℂ :=
  (1 - t.val) • (insideSliceMark h).val + t.val • q.val

private theorem insideSegmentCoord_im (h : Height) (q : Slice h) (hq : q.val.im = 0) (t : I) :
    (insideSegmentCoord h q t).im = (1 - t.val) * (11 / 12) := by
  simp [insideSegmentCoord, Complex.real_smul, Complex.mul_im, insideSliceMark_im, hq]

private theorem insideSegmentCoord_re (h : Height) (q : Slice h) (t : I) :
    -(insideSegmentCoord h q t).re = 1 - t.val * (1 + q.val.re) := by
  simp only [insideSegmentCoord, Complex.real_smul, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, insideSliceMark_re, zero_mul, sub_zero]
  ring

private def insideSegment (h : Height) (q : Slice h) (hq : q.val.im = 0) :
    Path (insideSliceMark h) q where
  toFun t := ⟨insideSegmentCoord h q t, by
    by_cases ht : t = 1
    · simp [ht, insideSegmentCoord]
    · intro hm
      have him := strandSlice_im_zero h hm
      rw [insideSegmentCoord_im h q hq] at him
      exact ht (Subtype.ext (show t.val = 1 by linarith))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold insideSegmentCoord
    fun_prop
  source' := Subtype.ext (by simp [insideSegmentCoord])
  target' := Subtype.ext (by simp [insideSegmentCoord])

private theorem insideSegment_strictAnti (h : Height) (q : Slice h) (him : q.val.im = 0)
    (hre₀ : -1 < q.val.re) (hre₁ : q.val.re < 0) :
    StrictAnti (fun t => normSq (insideSegment h q him t).val) := by
  intro s t hst
  have hst' : s.val < t.val := hst
  have hre : -(insideSegmentCoord h q t).re < -(insideSegmentCoord h q s).re := by
    rw [insideSegmentCoord_re, insideSegmentCoord_re]
    linarith [mul_lt_mul_of_pos_right hst' (show 0 < 1 + q.val.re by linarith)]
  have hre_nonneg : 0 ≤ -(insideSegmentCoord h q t).re := by
    rw [insideSegmentCoord_re]
    nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2)
      (show 0 ≤ 1 + q.val.re by linarith)]
  have hi : (insideSegmentCoord h q t).im ≤ (insideSegmentCoord h q s).im := by
    rw [insideSegmentCoord_im h q him, insideSegmentCoord_im h q him]
    linarith
  have hi_nonneg : 0 ≤ (insideSegmentCoord h q t).im := by
    rw [insideSegmentCoord_im h q him]
    exact mul_nonneg (sub_nonneg.mpr t.property.2) (by norm_num)
  have hr₂ := (sq_lt_sq₀ hre_nonneg (hre_nonneg.trans hre.le)).2 hre
  have hi₂ := (sq_le_sq₀ hi_nonneg (hi_nonneg.trans hi)).2 hi
  change normSq (insideSegmentCoord h q t) < normSq (insideSegmentCoord h q s)
  rw [Complex.normSq_apply, Complex.normSq_apply]
  nlinarith

/-- A positive meridian with a whisker from the original inside marking. The whisker's squared
radius strictly decreases, and it lies above the real axis except possibly at its endpoint
(X, lines 947–955 and 1034–1039). -/
structure InsideMeridianWhisker (h : Height) (i : Fin 4) where
  /-- The actual local disk of the selected meridian. -/
  meridianBall : StrandMeridianBall h i
  /-- The whisker in the original punctured plane. -/
  whisker : Path (insideSliceMark h) (meridianBall.meridian 1)
  im_pos : ∀ t, t ≠ 1 → 0 < (whisker t).val.im
  radius_strictAnti : StrictAnti (fun t => normSq (whisker t).val)

/-- The radius bound for the meridian disk and containment of the whisker in the crossing disk
and closed upper half-plane (X, lines 947–955 and 1034–1039). -/
def InsideMeridianWhisker.IsSmallAndInUpperDisk {h : Height} {i : Fin 4}
    (W : InsideMeridianWhisker h i) : Prop :=
  W.meridianBall.radius < min (inner h) (outer h - inner h) ∧
    (∀ t, (W.whisker t).val ∈ ball (-1 : ℂ) 1) ∧
    (∀ t, 0 ≤ (W.whisker t).val.im)

private theorem meridian_one_coords {h : Height} {i : Fin 4} (B : StrandMeridianBall h i) :
    (B.meridian 1).val = (((slicePuncture h i).re + B.radius / 2 : ℝ) : ℂ) := by
  change B.meridianCoord 1 = _
  unfold StrandMeridianBall.meridianCoord slicePuncture
  simp

/-- The straight upper-half-plane access to a positive meridian with real endpoint in `(-1, 0)`
(X, lines 947–955 and 1034–1039). -/
def insideMeridianWhisker {h : Height} {i : Fin 4} (B : StrandMeridianBall h i)
    (hre₀ : -1 < (B.meridian 1).val.re)
    (hre₁ : (B.meridian 1).val.re < 0) : InsideMeridianWhisker h i := by
  let q := B.meridian 1
  have him : q.val.im = 0 := by simp [q, meridian_one_coords]
  refine ⟨B, insideSegment h q him, ?_, insideSegment_strictAnti h q him hre₀ hre₁⟩
  intro t ht
  change 0 < (insideSegmentCoord h q t).im
  rw [insideSegmentCoord_im h q him]
  have ht' : t.val < 1 := lt_of_le_of_ne t.property.2 (fun he => ht (Subtype.ext he))
  exact mul_pos (sub_pos.mpr ht') (by norm_num)

/-- For a sufficiently small meridian disk about a negative puncture, the straight whisker
lies in the physical crossing disk and in the closed upper half-plane
(X, lines 947–955 and 1034–1039). -/
theorem insideMeridianWhisker_isSmallAndInUpperDisk {h : Height} {i : Fin 4}
    (B : StrandMeridianBall h i) (hsmall : B.radius < min (inner h) (outer h - inner h))
    (hi : i.val < 2) (hre₀ : -1 < (B.meridian 1).val.re) (hre₁ : (B.meridian 1).val.re < 0) :
    (insideMeridianWhisker B hre₀ hre₁).IsSmallAndInUpperDisk := by
  let q := B.meridian 1
  have him : q.val.im = 0 := by simp [q, meridian_one_coords]
  refine ⟨hsmall, ?_, ?_⟩
  · intro t
    have hq : q.val ∈ ball (-1 : ℂ) 1 := by
      simpa [q, originalPunctureSide, hi] using B.meridian_in_side 1
    exact convex_ball (-1 : ℂ) 1 (insideSliceMark_mem h) hq
      (sub_nonneg.mpr t.property.2) t.property.1 (by ring)
  · intro t
    change 0 ≤ (insideSegmentCoord h q t).im
    rw [insideSegmentCoord_im h q him]
    exact mul_nonneg (sub_nonneg.mpr t.property.2) (by norm_num)

/-- The original access is the straight segment from the inside mark to the meridian
(X, lines 947–955 and 1034–1039). -/
theorem insideMeridianWhisker_coord {h : Height} {i : Fin 4} (B : StrandMeridianBall h i)
    (hre₀ : -1 < (B.meridian 1).val.re)
    (hre₁ : (B.meridian 1).val.re < 0) (t : I) :
    ((insideMeridianWhisker B hre₀ hre₁).whisker t).val =
      (1 - t.val) • (insideSliceMark h).val + t.val • (B.meridian 1).val :=
  rfl

private theorem exists_insideOuterMeridianWhisker (h : Height) :
    ∃ W : InsideMeridianWhisker h 0, W.IsSmallAndInUpperDisk ∧
      ∀ t, h.val / 2 + 7 / 16 < normSq (W.whisker t).val := by
  let R := Real.sqrt (h.val / 2 + 7 / 16)
  have hR₀ : 0 ≤ R := Real.sqrt_nonneg _
  have hR₂ : R ^ 2 = h.val / 2 + 7 / 16 := Real.sq_sqrt (by linarith [h.property.1])
  have ho : 0 < outer h := (inner_outer_bounds h).1.trans (inner_outer_bounds h).2.1
  have hR : R < outer h := (sq_lt_sq₀ hR₀ ho.le).mp (hR₂ ▸ fixedAnnulus_lt_outer_sq h)
  let D := min (inner h) (outer h - inner h)
  have hD : 0 < D := lt_min (inner_outer_bounds h).1 (sub_pos.mpr (inner_outer_bounds h).2.1)
  obtain ⟨B, hB⟩ := exists_strandMeridianBall h 0 (min (outer h - R) D)
    (lt_min (sub_pos.mpr hR) hD)
  have hsmall : B.radius < D := hB.trans_le (min_le_right _ _)
  have hBrad : B.radius < outer h - R := hB.trans_le (min_le_left _ _)
  have hre : (B.meridian 1).val.re = -outer h + B.radius / 2 := by
    simp [meridian_one_coords, slicePuncture]
  have hre₀ : -1 < (B.meridian 1).val.re := by
    rw [hre]
    linarith [(inner_outer_bounds h).2.2, B.radius_pos]
  have hre₁ : (B.meridian 1).val.re < 0 := by rw [hre]; linarith [B.radius_pos]
  let W := insideMeridianWhisker B hre₀ hre₁
  refine ⟨W, insideMeridianWhisker_isSmallAndInUpperDisk B hsmall (by decide) hre₀ hre₁,
    fun t => ?_⟩
  have hterm : h.val / 2 + 7 / 16 < normSq (B.meridian 1).val := by
    rw [meridian_one_coords, Complex.normSq_ofReal, ← pow_two]
    have hp : (slicePuncture h (0 : Fin 4)).re = -outer h := by simp [slicePuncture]
    rw [hp, ← hR₂]
    have hr : R < outer h - B.radius / 2 := by linarith [B.radius_pos]
    have hs := (sq_lt_sq₀ hR₀ (hR₀.trans hr.le)).2 hr
    nlinarith
  have hle := W.radius_strictAnti.antitone (show t ≤ 1 from t.property.2)
  change normSq (W.whisker 1).val ≤ normSq (W.whisker t).val at hle
  rw [W.whisker.target] at hle
  exact hterm.trans_le hle

private theorem exists_insideInnerMeridianWhisker (h : Height) :
    ∃ W : InsideMeridianWhisker h 1, W.IsSmallAndInUpperDisk ∧
      normSq (W.whisker 1).val < h.val / 2 + 3 / 8 := by
  obtain ⟨B, hsmall⟩ := exists_strandMeridianBall h 1 (min (inner h) (outer h - inner h))
    (lt_min (inner_outer_bounds h).1 (sub_pos.mpr (inner_outer_bounds h).2.1))
  have hB : B.radius < inner h := hsmall.trans_le (min_le_left _ _)
  have hre : (B.meridian 1).val.re = -inner h + B.radius / 2 := by
    simp [meridian_one_coords, slicePuncture]
  have hre₀ : -1 < (B.meridian 1).val.re := by
    rw [hre]
    linarith [(inner_outer_bounds h).2.1, (inner_outer_bounds h).2.2, B.radius_pos]
  have hre₁ : (B.meridian 1).val.re < 0 := by rw [hre]; linarith [(inner_outer_bounds h).1]
  let W := insideMeridianWhisker B hre₀ hre₁
  refine ⟨W, insideMeridianWhisker_isSmallAndInUpperDisk B hsmall (by decide) hre₀ hre₁, ?_⟩
  rw [W.whisker.target]
  change normSq (B.meridian 1).val < _
  rw [meridian_one_coords, Complex.normSq_ofReal, ← pow_two]
  have hp : (slicePuncture h (1 : Fin 4)).re = -inner h := by simp [slicePuncture]
  rw [hp]
  have hs : (inner h - B.radius / 2) ^ 2 < inner h ^ 2 :=
    (sq_lt_sq₀ (by linarith [(inner_outer_bounds h).1]) (inner_outer_bounds h).1.le).2
      (by linarith [B.radius_pos])
  calc
    (-inner h + B.radius / 2) ^ 2 = (inner h - B.radius / 2) ^ 2 := by ring
    _ < inner h ^ 2 := hs
    _ < _ := inner_sq_lt_fixedDisk h

/-- Common whiskers in the upper half of the crossing disk from the original inside mark to
both small negative strand meridians. The outer whisker stays outside the untwisting annulus.
The inner whisker crosses each circle of that annulus exactly once inwards
(X, lines 947–955 and 1034–1039). -/
theorem exists_insideCommonMeridianWhiskers (h : Height) :
    ∃ (W₀ : InsideMeridianWhisker h 0) (W₁ : InsideMeridianWhisker h 1),
      (∀ t, h.val / 2 + 7 / 16 < normSq (W₀.whisker t).val) ∧
      (∀ r ∈ Icc (h.val / 2 + 3 / 8) (h.val / 2 + 7 / 16),
        ∃! t : I, 0 < t ∧ t < 1 ∧ normSq (W₁.whisker t).val = r) ∧
      W₀.IsSmallAndInUpperDisk ∧ W₁.IsSmallAndInUpperDisk := by
  obtain ⟨W₀, hUpper₀, h₀⟩ := exists_insideOuterMeridianWhisker h
  obtain ⟨W₁, hUpper₁, h₁⟩ := exists_insideInnerMeridianWhisker h
  refine ⟨W₀, W₁, h₀, ?_, hUpper₀, hUpper₁⟩
  intro r hr
  let f (t : I) := normSq (W₁.whisker t).val
  have hc : Continuous f :=
    Complex.continuous_normSq.comp (continuous_subtypeVal.comp W₁.whisker.continuous)
  have hr₀ : r < f 0 := by
    change r < normSq (W₁.whisker 0).val
    rw [W₁.whisker.source]
    exact hr.2.trans_lt (outer_annulus_lt_insideSliceMark h)
  have hr₁ : f 1 < r := h₁.trans_le hr.1
  obtain ⟨t, ht⟩ := intermediate_value_univ (1 : I) 0 hc ⟨hr₁.le, hr₀.le⟩
  have ht₀ : 0 < t := lt_of_le_of_ne (by exact t.property.1) (fun he => hr₀.ne (he ▸ ht.symm))
  have ht₁ : t < 1 := lt_of_le_of_ne (by exact t.property.2) (fun he => hr₁.ne (he ▸ ht))
  exact ⟨t, ⟨ht₀, ht₁, ht⟩, fun s hs => W₁.radius_strictAnti.injective (hs.2.2.trans ht.symm)⟩

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
