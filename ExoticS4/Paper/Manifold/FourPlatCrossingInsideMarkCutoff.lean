import ExoticS4.Paper.Manifold.FourPlatCrossingInsideAccess
import ExoticS4.Paper.Manifold.FourPlatCrossingOverlapGroups

/-!
# Comparing the two inside markings at the crossing cutoffs

The original inside marking moves along the open upward radius of the crossing disk.
At either cutoff this radius joins the transported marking to the point from which
the two meridian paths start. Untwisting fixes it pointwise.
See X, lines 947–955 and 1034–1039.
-/

open Set Metric Complex Topology
open OAI.AlgebraicTopology.VanKampen
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

/-- The original inside marking regarded as a point of the full overlap
(X, lines 947–955 and 1034–1039). -/
def insideMarkInOverlap : crossingOverlap := ⟨insideMark.val, insideMark.property.1⟩

private theorem atCutoff (b : Bool) : cutoff ≤ directed b (cutoffHeight b).val := by
  cases b <;> norm_num [cutoffHeight, directed]

/-- The original overlap marking transported to the moving punctured slice
(X, lines 947–955 and 1034–1039). -/
def insideTransportedMark (h : Height) : Slice h :=
  (bandSliceToZero h).symm (overlapProjectionZero insideMarkInOverlap)

/-- The transported marking stays on the open upward radius of the physical crossing disk
(X, lines 947–955 and 1034–1039). -/
theorem insideTransportedMark_vertical (h : Height) :
    ∃ r ∈ Ioo (0 : ℝ) 1, (insideTransportedMark h).val = r • Complex.I - 1 := by
  change ∃ r ∈ Ioo (0 : ℝ) 1,
    (bandStraighten.symm (h, (bandStraighten
      (overlapHeight insideMarkInOverlap, (11 / 12 : ℝ) • Complex.I - 1)).2)).2 =
      r • Complex.I - 1
  exact bandStraighten_transport_vertical _ _ (by norm_num : (11 / 12 : ℝ) ∈ Ioo 0 1)

/-- The original inside marking transported by the band chart to the cutoff slice
(X, lines 947–955 and 1034–1039). -/
def insideCutoffMarkSlice (b : Bool) : Slice (cutoffHeight b) :=
  insideTransportedMark (cutoffHeight b)

/-- The horizontal transported marking is the marking of the actual cutoff inclusion
(X, lines 947–955 and 1034–1039). -/
theorem insideCutoffMarkSlice_native (b : Bool) :
    nativeSliceInclusion b (cutoffHeight b) (atCutoff b) (insideCutoffMarkSlice b) =
      cutoffOverlap b insideMarkInOverlap := by
  apply Subtype.ext
  apply Subtype.ext
  exact (cutoffOverlap_coordinates b insideMarkInOverlap).symm

private theorem vertical_im (r : ℝ) : (r • Complex.I - 1).im = r := by
  simp [Complex.real_smul]

private theorem vertical_re (r : ℝ) : (r • Complex.I - 1).re = -1 := by
  simp [Complex.real_smul]

/-- The cutoff image stays on the open upward radius of the physical crossing disk
(X, lines 947–955 and 1034–1039). -/
theorem insideCutoffMarkSlice_vertical (b : Bool) :
    ∃ r ∈ Ioo (0 : ℝ) 1, (insideCutoffMarkSlice b).val = r • Complex.I - 1 :=
  insideTransportedMark_vertical (cutoffHeight b)

private def cutoffRadius (b : Bool) : ℝ := (insideCutoffMarkSlice b).val.im

private theorem cutoffRadius_mem_and_eq (b : Bool) :
    cutoffRadius b ∈ Ioo (0 : ℝ) 1 ∧
      (insideCutoffMarkSlice b).val = cutoffRadius b • Complex.I - 1 := by
  obtain ⟨r, hr, he⟩ := insideCutoffMarkSlice_vertical b
  have h : cutoffRadius b = r := (congrArg Complex.im he).trans (vertical_im r)
  exact ⟨h.symm ▸ hr, h.symm ▸ he⟩

private def comparisonRadius (b : Bool) (t : I) : ℝ :=
  (1 - t.val) * cutoffRadius b + t.val * (11 / 12)

private theorem comparisonRadius_mem (b : Bool) (t : I) :
    comparisonRadius b t ∈ Ioo (0 : ℝ) 1 :=
  convex_Ioo (0 : ℝ) 1 (cutoffRadius_mem_and_eq b).1 (by norm_num)
    (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)

private theorem vertical_not_mem_strandSlice (h : Height) {r : ℝ} (hr : 0 < r) :
    r • Complex.I - 1 ∉ strandSlice h.val := by
  intro hm
  exact hr.ne' ((vertical_im r).symm.trans (strandSlice_im_zero h hm))

/-- The radial segment from the exact cutoff image of the original inside marking to
the initial point of the inside meridian paths (X, lines 947–955 and 1034–1039). -/
def insideCutoffPath (b : Bool) :
    Path (insideCutoffMarkSlice b) (insideSliceMark (cutoffHeight b)) where
  toFun t := ⟨comparisonRadius b t • Complex.I - 1,
    vertical_not_mem_strandSlice _ (comparisonRadius_mem b t).1⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold comparisonRadius
    fun_prop
  source' := Subtype.ext (by
    simp [comparisonRadius, (cutoffRadius_mem_and_eq b).2])
  target' := Subtype.ext (by
    change comparisonRadius b 1 • Complex.I - 1 = (11 / 12 : ℝ) • Complex.I - 1
    simp [comparisonRadius])

/-- Every point of the comparison lies in the disk and on its open upward radius
(X, lines 947–955 and 1034–1039). -/
theorem insideCutoffPath_radial (b : Bool) (t : I) :
    (insideCutoffPath b t).val ∈ ball (-1 : ℂ) 1 ∧
      (insideCutoffPath b t).val.re = -1 ∧ 0 < (insideCutoffPath b t).val.im := by
  let r := comparisonRadius b t
  obtain ⟨hp, hl⟩ := comparisonRadius_mem b t
  change r • Complex.I - 1 ∈ ball (-1 : ℂ) 1 ∧
    (r • Complex.I - 1).re = -1 ∧ 0 < (r • Complex.I - 1).im
  refine ⟨?_, vertical_re r, by rwa [vertical_im]⟩
  rwa [mem_ball, dist_eq_norm, sub_neg_eq_add, sub_add_cancel, norm_smul, Complex.norm_I,
    mul_one, Real.norm_of_nonneg hp.le]

/-- The angular untwisting fixes the radial comparison pointwise at both cutoffs
(X, lines 947–955 and 1034–1039). -/
theorem insideCutoffPath_fixed (b : Bool) (t : I) :
    slicePlanarAuto (cutoffHeight b) (insideCutoffPath b t) = insideCutoffPath b t := by
  let h := cutoffHeight b
  let z := insideCutoffPath b t
  have hre := (insideCutoffPath_radial b t).2.1
  have hn : h.val / 2 + 7 / 16 ≤ normSq z.val := by
    rw [Complex.normSq_apply, show z.val.re = -1 from hre]
    nlinarith [h.property.2, sq_nonneg z.val.im]
  apply Subtype.ext
  change slicePlanarHomeo h.val z.val = z.val
  rw [slicePlanarHomeo_apply]
  exact congrArg Prod.fst (planarize_slice_fixed z.val h.val (Or.inr hn))

/-- The round coordinate of the actual comparison is its unrotated coordinate
(X, lines 947–955 and 1034–1039). -/
theorem insideCutoffPath_round (b : Bool) (t : I) :
    heightHalfRound b (nativeSliceInclusion b (cutoffHeight b) (atCutoff b)
      (insideCutoffPath b t)) =
      roundSliceLevel b (cutoffHeight b) (atCutoff b) (insideCutoffPath b t) := by
  rw [heightHalfRound_nativeSliceInclusion, insideCutoffPath_fixed]

/-- The comparison lies in the positive transverse piece in either half
(X, lines 947–955 and 1034–1039). -/
theorem insideCutoffPath_round_mem (b : Bool) (t : I) :
    heightHalfRound b (nativeSliceInclusion b (cutoffHeight b) (atCutoff b)
      (insideCutoffPath b t)) ∈ roundCover b true := by
  rw [insideCutoffPath_round]
  change 0 < (insideCutoffPath b t).val.im +
    roundGap (realRoundPoint (cutoffHeight b) (insideCutoffPath b t).val.re)
  exact add_pos_of_pos_of_nonneg (insideCutoffPath_radial b t).2.2 (abs_nonneg _)

/-- The exact cutoff image of the original inside marking in the positive round piece
(X, lines 947–955 and 1034–1039). -/
def insideCutoffRoundMark (b : Bool) : roundCover b true :=
  ⟨heightHalfRound b (cutoffOverlap b insideMarkInOverlap), by
    simpa only [Path.source, insideCutoffMarkSlice_native] using insideCutoffPath_round_mem b 0⟩

/-- The initial point of the inside meridian paths in the positive round piece
(X, lines 947–955 and 1034–1039). -/
def insideSliceRoundMark (b : Bool) : roundCover b true :=
  ⟨roundSliceLevel b (cutoffHeight b) (atCutoff b) (insideSliceMark (cutoffHeight b)), by
    have hm := insideCutoffPath_round_mem b 1
    rw [insideCutoffPath_round, Path.target] at hm
    exact hm⟩

/-- The image of the physical radial comparison as a path in the positive transverse piece
(X, lines 947–955 and 1034–1039). -/
def insideCutoffRoundPath (b : Bool) : Path (insideCutoffRoundMark b) (insideSliceRoundMark b) :=
  (restrictPath (((insideCutoffPath b).map
    (nativeSliceInclusion b (cutoffHeight b) (atCutoff b)).continuous).map
    (heightHalfRound b).continuous) (roundCover b true) (insideCutoffPath_round_mem b)).cast
      (Subtype.ext (congrArg (heightHalfRound b) (insideCutoffMarkSlice_native b).symm))
      (Subtype.ext (by
        simpa only [insideSliceRoundMark, Path.target] using (insideCutoffPath_round b 1).symm))

/-- In the positive transverse piece the path has the round coordinates of the radial segment
(X, lines 947–955 and 1034–1039). -/
theorem insideCutoffRoundPath_apply (b : Bool) (t : I) :
    (insideCutoffRoundPath b t).val =
      roundSliceLevel b (cutoffHeight b) (atCutoff b) (insideCutoffPath b t) :=
  insideCutoffPath_round b t

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
