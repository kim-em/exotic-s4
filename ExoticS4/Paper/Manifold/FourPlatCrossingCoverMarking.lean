import ExoticS4.Paper.Manifold.FourPlatCrossingCover
import TauCeti.Analysis.Normed.Module.Ball.Exterior
import TauCeti.Geometry.Manifold.Connected

/-!
# Components of the crossing overlap

The inside and outside markings meet every component of the crossing collar.
A horizontal slice loses only finitely many strand points. The markings can
therefore be reached in their own sides of each slice, and the vertical tracks
then run to height zero (X l.947–955).
-/

open Set Topology TopologicalSpace Metric TauCeti CategoryTheory Limits

namespace ExoticS4.KnotBar.Satellite.FourPlat

noncomputable section

/-- Horizontal coordinates of the plotted first component at a fixed height
(X l.947–950). -/
def strandSlice (h : ℝ) : Set ℂ := {w | (w, h) ∈ range strand}

/-- At any height the strand punctures form a finite set. The height equation
is quadratic in the original parameter's imaginary coordinate (X l.947–950). -/
theorem strandSlice_finite (h : ℝ) : (strandSlice h).Finite := by
  let roots : Set ℝ := {(1 + Real.sqrt (33 - 32 * h)) / 8,
    (1 - Real.sqrt (33 - 32 * h)) / 8}
  let points : ℝ → Set ℂ := fun s ↦
    {((Real.sqrt (1 - s ^ 2) : ℝ) : ℂ) * (turn s : ℂ),
      ((-Real.sqrt (1 - s ^ 2) : ℝ) : ℂ) * (turn s : ℂ)}
  have hr : roots.Finite := by simp [roots]
  refine (hr.biUnion (t := points) (fun s _ ↦ by simp [points])).subset ?_
  rintro w ⟨z, hz⟩
  have hh : (strand z).2 = h := congrArg Prod.snd hz
  have hxy : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe z
  change 2 * (z : ℂ).re ^ 2 - 1 + (z : ℂ).im / 2 = h at hh
  have him : (8 * (z : ℂ).im - 1) ^ 2 = 33 - 32 * h := by nlinarith
  have him' := Real.sq_sqrt (show 0 ≤ 33 - 32 * h by rw [← him]; positivity)
  have hre := Real.sq_sqrt (show 0 ≤ 1 - (z : ℂ).im ^ 2 by nlinarith)
  refine mem_iUnion₂.mpr ⟨(z : ℂ).im, ?_, ?_⟩
  · have he := sq_eq_sq_iff_eq_or_eq_neg.mp (him.trans him'.symm)
    rcases he with he | he <;> simp only [roots, mem_insert_iff, mem_singleton_iff]
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · have he : (z : ℂ).re ^ 2 = (Real.sqrt (1 - (z : ℂ).im ^ 2)) ^ 2 := by linarith
    have hw : (strand z).1 = w := congrArg Prod.fst hz
    rw [← hw]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he <;> simp [points, strand, he]

private abbrev BandHeight := Ioo (-1 / 12 : ℝ) (1 / 12)

private def sideRadius (inside : Bool) : ℝ :=
  if inside then 11 / 12 else 13 / 12

private def markCoord (inside : Bool) : ℂ := sideRadius inside • Complex.I - 1

private def sideDomain (inside : Bool) : Set ℂ :=
  if inside then ball (-1 : ℂ) 1 else (closedBall (-1 : ℂ) 1)ᶜ

private theorem sideRadius_eq (inside : Bool) :
    ‖markCoord inside + 1‖ = sideRadius inside := by
  rw [markCoord, sub_add_cancel, norm_smul, Complex.norm_I, mul_one, Real.norm_of_nonneg]
  cases inside <;> norm_num [sideRadius]

private theorem markCoord_mem_side (inside : Bool) : markCoord inside ∈ sideDomain inside := by
  cases inside <;>
    norm_num [sideDomain, mem_ball, mem_closedBall, dist_eq_norm, sub_neg_eq_add,
      sideRadius_eq, sideRadius]

private theorem side_norm_ne {inside : Bool} {w : ℂ} (hw : w ∈ sideDomain inside) :
    ‖w + 1‖ ≠ 1 := by
  cases inside
  · have hh : 1 < ‖w + 1‖ := by
      simpa [sideDomain, mem_closedBall, dist_eq_norm, sub_neg_eq_add] using hw
    exact hh.ne'
  · have hh : ‖w + 1‖ < 1 := by
      simpa [sideDomain, mem_ball, dist_eq_norm, sub_neg_eq_add] using hw
    exact hh.ne

private theorem markCoord_avoids_strand (inside : Bool) (h : BandHeight) :
    markCoord inside ∉ strandSlice h := by
  rintro ⟨z, hz⟩
  have hh : (strand z).2 = (h : ℝ) := congrArg Prod.snd hz
  have hx : ((z : ℂ).re : ℂ) = markCoord inside :=
    (lowerStrand_real (by linarith [h.property.2])).symm.trans (congrArg Prod.fst hz)
  have hy := congrArg Complex.im hx
  cases inside <;> norm_num [markCoord, sideRadius, Complex.real_smul] at hy

private theorem slice_mem_chart {h : ℝ} {w : ℂ} (hw : w ∉ strandSlice h)
    (hj : h ≠ 0 ∨ ‖w + 1‖ ≠ 1) : (w, h) ∈ ChartLinkComplement := by
  rintro (⟨z, hz⟩ | ⟨z, hz⟩)
  · exact hw ⟨z, hz⟩
  · have hh : (0 : ℝ) = h := congrArg Prod.snd hz
    have he : (z : ℂ) - 1 = w := congrArg Prod.fst hz
    have hnorm : ‖w + 1‖ = 1 := by rw [← he, sub_add_cancel, Circle.norm_coe]
    exact hj.elim (fun hf ↦ hf hh.symm) (fun hf ↦ hf hnorm)

private def crossingMarkFamily (inside : Bool) : C(BandHeight, ChartLinkComplement) where
  toFun h := ⟨(markCoord inside, h), slice_mem_chart (markCoord_avoids_strand inside h)
    (Or.inr (side_norm_ne (markCoord_mem_side inside)))⟩
  continuous_toFun :=
    (continuous_const.prodMk continuous_subtypeVal).subtype_mk _

/-- Mark the inside and outside of the crossing collar at height zero
(X l.947–955). -/
def crossingMark (inside : Bool) : ChartLinkComplement :=
  crossingMarkFamily inside ⟨0, by norm_num, by norm_num⟩

private theorem crossingMarkFamily_overlap (inside : Bool) (h : BandHeight) :
    crossingMarkFamily inside h ∈ crossingOverlap := by
  change |(h : ℝ)| < 1 / 12 ∧ ‖markCoord inside + 1‖ ≠ 1
  exact ⟨abs_lt.mpr ⟨by linarith [h.property.1], h.property.2⟩,
    side_norm_ne (markCoord_mem_side inside)⟩

private theorem sideDomain_open (inside : Bool) : IsOpen (sideDomain inside) := by
  cases inside
  · exact isClosed_closedBall.isOpen_compl
  · exact isOpen_ball

private theorem sideDomain_pathConnected (inside : Bool) : IsPathConnected (sideDomain inside) := by
  cases inside
  · exact isPathConnected_compl_closedBall (by simp [Complex.rank_real_complex]) _ _
  · exact (convex_ball (-1 : ℂ) 1).isPathConnected (nonempty_ball.mpr (by norm_num))

private theorem open_plane_sdiff_finite {s f : Set ℂ} (hs : IsOpen s)
    (hc : IsPathConnected s) (hf : f.Finite) : IsPathConnected (s \ f) := by
  let S : Opens ℂ := ⟨s, hs⟩
  let : ConnectedSpace S := isConnected_iff_connectedSpace.mp hc.isConnected
  have hfin : (Subtype.val ⁻¹' f : Set S).Finite := hf.preimage Subtype.coe_injective.injOn
  have hp := TauCeti.isPathConnected_compl_of_finite_of_one_lt_rank
    (E := ℂ) (by simp [Complex.rank_real_complex]) hfin
  have hi : (Subtype.val : S → ℂ) '' (Subtype.val ⁻¹' f : Set S)ᶜ = s \ f := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.property, hx⟩
    · rintro ⟨hs, hf⟩
      exact ⟨⟨z, hs⟩, hf, rfl⟩
  exact hi ▸ hp.image' continuous_subtypeVal.continuousOn

private def sideSliceInclusion (inside : Bool) (h : BandHeight) :
    C(↥(sideDomain inside \ strandSlice h), ChartLinkComplement) where
  toFun w := ⟨(w, h), slice_mem_chart w.property.2 (Or.inr (side_norm_ne w.property.1))⟩
  continuous_toFun := (continuous_subtypeVal.prodMk continuous_const).subtype_mk _

private theorem joinedIn_slice_to_mark (inside : Bool) (x : ChartLinkComplement)
    (hx : x ∈ crossingOverlap) (hs : x.val.1 ∈ sideDomain inside) :
    JoinedIn crossingOverlap x (crossingMark inside) := by
  have hxb : |x.val.2| < 1 / 12 := hx.1
  let h : BandHeight := ⟨x.val.2, ⟨by linarith [(abs_lt.mp hxb).1], (abs_lt.mp hxb).2⟩⟩
  have hp := open_plane_sdiff_finite (sideDomain_open inside)
    (sideDomain_pathConnected inside) (strandSlice_finite h)
  let := isPathConnected_iff_pathConnectedSpace.mp hp
  let a : ↥(sideDomain inside \ strandSlice h) :=
    ⟨x.val.1, hs, fun he ↦ x.property (Or.inl he)⟩
  let b : ↥(sideDomain inside \ strandSlice h) :=
    ⟨markCoord inside, markCoord_mem_side inside, markCoord_avoids_strand inside h⟩
  have hm : JoinedIn crossingOverlap x (crossingMarkFamily inside h) :=
    ⟨(PathConnectedSpace.somePath a b).map (sideSliceInclusion inside h).continuous,
      fun t ↦ ⟨hxb, side_norm_ne ((PathConnectedSpace.somePath a b) t).property.1⟩⟩
  let : PathConnectedSpace BandHeight :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Ioo (-1 / 12 : ℝ) (1 / 12)).isPathConnected ⟨0, by norm_num, by norm_num⟩)
  exact hm.trans ⟨(PathConnectedSpace.somePath h ⟨0, by norm_num, by norm_num⟩).map
    (crossingMarkFamily inside).continuous, fun _ ↦ crossingMarkFamily_overlap inside _⟩

/-- Every point in the crossing collar can be joined to the inside or the
outside marking within that collar (X l.947–955). -/
theorem crossingOverlap_meets_mark (x : ChartLinkComplement) (hx : x ∈ crossingOverlap) :
    ∃ inside, JoinedIn crossingOverlap x (crossingMark inside) := by
  have hn : ‖x.val.1 + 1‖ ≠ 1 := hx.2
  rcases hn.lt_or_gt with h | h
  · exact ⟨true, joinedIn_slice_to_mark true x hx
      (by simpa [sideDomain, mem_ball, dist_eq_norm, sub_neg_eq_add] using h)⟩
  · exact ⟨false, joinedIn_slice_to_mark false x hx
      (by simpa [sideDomain, mem_closedBall, dist_eq_norm, sub_neg_eq_add] using h)⟩

private theorem farMark_avoids_strand (h : ℝ) : markCoord false ∉ strandSlice h := by
  rintro ⟨z, hz⟩
  have hw : (strand z).1 = markCoord false := congrArg Prod.fst hz
  have hs : ‖(strand z).1‖ ≤ 1 := by
    simpa [strand, norm_mul, Complex.norm_real] using
      (Complex.abs_re_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z)
  have hm : 13 / 12 ≤ ‖markCoord false‖ := by
    simpa [markCoord, sideRadius, Complex.real_smul] using Complex.im_le_norm (markCoord false)
  linarith [hw ▸ hs]

private def farMarkFamily : C(ℝ, ChartLinkComplement) where
  toFun h := ⟨(markCoord false, h), slice_mem_chart (farMark_avoids_strand h)
    (Or.inr (side_norm_ne (markCoord_mem_side false)))⟩
  continuous_toFun :=
    (continuous_const.prodMk continuous_id).subtype_mk _

private def planeSliceInclusion {h : ℝ} (hn : h ≠ 0) :
    C(↥(strandSlice h)ᶜ, ChartLinkComplement) where
  toFun w := ⟨(w, h), slice_mem_chart w.property (Or.inl hn)⟩
  continuous_toFun := (continuous_subtypeVal.prodMk continuous_const).subtype_mk _

private def signedRegion (s : ℝ) : Set ChartLinkComplement :=
  {x | 0 < s * x.val.2} ∪ crossingOverlap

private theorem signedRegion_joined_to_mark (s : ℝ) (x : ChartLinkComplement)
    (hx : 0 < s * x.val.2) : JoinedIn (signedRegion s) x (crossingMark false) := by
  have hn : x.val.2 ≠ 0 := fun he ↦ hx.ne' (by rw [he, mul_zero])
  have hp : IsPathConnected (strandSlice x.val.2)ᶜ := by
    simpa only [sdiff_eq, univ_inter] using open_plane_sdiff_finite isOpen_univ isPathConnected_univ
      (strandSlice_finite x.val.2)
  let := isPathConnected_iff_pathConnectedSpace.mp hp
  let a : ↥(strandSlice x.val.2)ᶜ := ⟨x.val.1, fun he ↦ x.property (Or.inl he)⟩
  let b : ↥(strandSlice x.val.2)ᶜ := ⟨markCoord false, farMark_avoids_strand _⟩
  have hs : JoinedIn (signedRegion s) x (farMarkFamily x.val.2) :=
    ⟨(PathConnectedSpace.somePath a b).map (planeSliceInclusion hn).continuous, fun _ ↦ Or.inl hx⟩
  let p : Path x.val.2 0 :=
    { toFun := fun t ↦ (1 - (t : ℝ)) * x.val.2
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  refine hs.trans ⟨p.map farMarkFamily.continuous, fun t ↦ ?_⟩
  rcases t.property.2.eq_or_lt with ht | ht
  · have he : t = 1 := Subtype.ext ht
    subst t
    change farMarkFamily (p 1) ∈ signedRegion s
    rw [p.target]
    exact Or.inr (crossingMarkFamily_overlap false ⟨0, by norm_num, by norm_num⟩)
  · apply Or.inl
    change 0 < s * ((1 - (t : ℝ)) * x.val.2)
    rw [mul_left_comm]
    exact mul_pos (sub_pos.mpr ht) hx

private theorem upper_meets_mark (x : ChartLinkComplement) (hx : x ∈ crossingUpper) :
    ∃ y ∈ range crossingMark, JoinedIn crossingUpper x y := by
  rcases hx with hs | ho
  · have h : 0 < x.val.2 := hs
    have hj := signedRegion_joined_to_mark 1 x (by simpa using h)
    exact ⟨crossingMark false, mem_range_self false, by
      change JoinedIn ({y : ChartLinkComplement | 0 < y.val.2} ∪ crossingOverlap) x _
      simpa only [signedRegion, one_mul] using hj⟩
  · obtain ⟨b, hb⟩ := crossingOverlap_meets_mark x ho
    exact ⟨crossingMark b, mem_range_self b, hb.mono (fun _ h ↦ Or.inr h)⟩

private theorem lower_meets_mark (x : ChartLinkComplement) (hx : x ∈ crossingLower) :
    ∃ y ∈ range crossingMark, JoinedIn crossingLower x y := by
  rcases hx with hs | ho
  · have h : x.val.2 < 0 := hs
    have hj := signedRegion_joined_to_mark (-1) x (by simpa using h)
    exact ⟨crossingMark false, mem_range_self false, by
      change JoinedIn ({y : ChartLinkComplement | y.val.2 < 0} ∪ crossingOverlap) x _
      simpa only [signedRegion, neg_one_mul, Left.neg_pos_iff] using hj⟩
  · obtain ⟨b, hb⟩ := crossingOverlap_meets_mark x ho
    exact ⟨crossingMark b, mem_range_self b, hb.mono (fun _ h ↦ Or.inr h)⟩

/-- Groupoid van Kampen on the two explicit crossing markings
(X l.947–955, l.1037–1039). -/
theorem crossing_marked_isPushout :
    IsPushout (C := Grpd)
      (Z := Grpd.of (FundamentalGroupoidOn
        (Subtype.val ⁻¹' range crossingMark : Set ↥(crossingUpper ∩ crossingLower))))
      (X := Grpd.of (FundamentalGroupoidOn
        (Subtype.val ⁻¹' range crossingMark : Set crossingUpper)))
      (Y := Grpd.of (FundamentalGroupoidOn
        (Subtype.val ⁻¹' range crossingMark : Set crossingLower)))
      (P := Grpd.of (FundamentalGroupoidOn (range crossingMark)))
      (FundamentalGroupoidOn.map
        (ContinuousMap.inclusion inter_subset_left) fun _ h ↦ h)
      (FundamentalGroupoidOn.map
        (ContinuousMap.inclusion inter_subset_right) fun _ h ↦ h)
      (FundamentalGroupoidOn.map (ContinuousMap.subtypeVal crossingUpper) fun _ h ↦ h)
      (FundamentalGroupoidOn.map (ContinuousMap.subtypeVal crossingLower) fun _ h ↦ h) := by
  have hi (x : ChartLinkComplement) (hx : x ∈ crossingUpper ∩ crossingLower) :
      ∃ y ∈ range crossingMark, JoinedIn (crossingUpper ∩ crossingLower) x y := by
    rw [crossing_inter] at hx ⊢
    obtain ⟨b, hb⟩ := crossingOverlap_meets_mark x hx
    exact ⟨crossingMark b, mem_range_self b, hb⟩
  exact TauCeti.isPushout_fundamentalGroupoidOn upper_meets_mark lower_meets_mark hi
    (by simpa only [isOpen_crossingUpper.interior_eq, isOpen_crossingLower.interior_eq]
      using crossing_cover)

/-- The two markings are in different overlap components (X l.947–955). -/
theorem crossingMark_separated :
    ¬ JoinedIn crossingOverlap (crossingMark true) (crossingMark false) := by
  apply not_joinedIn_crossingOverlap
  · change ‖markCoord true + 1‖ < 1
    norm_num [sideRadius_eq, sideRadius]
  · change 1 < ‖markCoord false + 1‖
    norm_num [sideRadius_eq, sideRadius]

private theorem marks_joined_in_chart :
    JoinedIn (univ : Set ChartLinkComplement) (crossingMark true) (crossingMark false) := by
  let h : BandHeight := ⟨1 / 24, by norm_num, by norm_num⟩
  let : PathConnectedSpace BandHeight :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Ioo (-1 / 12 : ℝ) (1 / 12)).isPathConnected ⟨0, by norm_num, by norm_num⟩)
  have hj : JoinedIn (univ : Set ChartLinkComplement) (crossingMark true)
      (crossingMarkFamily true h) :=
    ⟨(PathConnectedSpace.somePath ⟨0, by norm_num, by norm_num⟩ h).map
      (crossingMarkFamily true).continuous, fun _ ↦ mem_univ _⟩
  exact hj.trans ((signedRegion_joined_to_mark 1 (crossingMarkFamily true h) (by
    change (0 : ℝ) < 1 * (1 / 24)
    norm_num)).mono (subset_univ _))

/-- The plotted link complement is path connected (X l.947–955). -/
theorem chartLinkComplement_pathConnected : PathConnectedSpace ChartLinkComplement := by
  apply pathConnectedSpace_iff_univ.mpr
  refine ⟨crossingMark false, mem_univ _, ?_⟩
  intro x _
  have hx : x ∈ crossingUpper ∪ crossingLower := by rw [crossing_cover]; exact mem_univ _
  have hm : ∃ b, JoinedIn (univ : Set ChartLinkComplement) x (crossingMark b) := by
    rcases hx with hu | hl
    · obtain ⟨_, ⟨b, rfl⟩, hy⟩ := upper_meets_mark x hu
      exact ⟨b, hy.mono (subset_univ _)⟩
    · obtain ⟨_, ⟨b, rfl⟩, hy⟩ := lower_meets_mark x hl
      exact ⟨b, hy.mono (subset_univ _)⟩
  obtain ⟨b, hz⟩ := hm
  cases b
  · exact hz.symm
  · exact (hz.trans marks_joined_in_chart).symm

end

end ExoticS4.KnotBar.Satellite.FourPlat
