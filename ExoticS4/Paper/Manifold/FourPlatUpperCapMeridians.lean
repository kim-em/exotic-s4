import ExoticS4.Paper.Manifold.FourPlatCapBasing
import ExoticS4.Paper.Manifold.FourPlatCrossingSliceOrder
import ExoticS4.Paper.Manifold.FourPlatCrossingTransversePassages

/-!
# Upper cap meridians in the physical height half

Lift the common incoming whisker and the two inner disk loops of the cap basing
to height one of the crossing cover (X l.926–955, l.1034–1039).
-/

open TauCeti Set Topology unitInterval
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

private theorem twistBoxPlane_top_norm_bounds (z : ℂ) (hl : 1 / 2 < ‖z‖) (hu : ‖z‖ < 1) :
    15 / 16 < Complex.normSq (twistBoxPlane 0 z) ∧ Complex.normSq (twistBoxPlane 0 z) < 1 := by
  have radial_lt {x y : ℂ} (h : ‖x‖ < ‖y‖) :
      ‖twistBoxPlane 0 x‖ < ‖twistBoxPlane 0 y‖ := by
    rw [twistBoxPlane_top, twistBoxPlane_top]
    unfold twistBoxRadial
    rw [OrderIso.norm_radialHomeomorph, OrderIso.norm_radialHomeomorph]
    exact OrderIso.strictMono _ h
  have inner : ‖twistBoxPlane 0 (1 / 2)‖ = innerRadius (twistBoxHeight 0) := by
    rw [show (1 / 2 : ℂ) = boxModelPuncture 2 from rfl, twistBoxPlane_apply_puncture]
    simp [twistPuncture, Complex.norm_real, abs_of_pos (innerRadius_pos _)]
  have outer : ‖twistBoxPlane 0 1‖ = 1 := by
    rw [show (1 : ℂ) = boxModelPuncture 3 from rfl, twistBoxPlane_apply_puncture]
    norm_num [twistPuncture, outerRadius, outerParameter, twistBoxHeight]
  have lower := radial_lt (x := 1 / 2) (y := z) (by simpa using hl)
  have upper := radial_lt (x := z) (y := 1) (by simpa using hu)
  rw [inner] at lower
  rw [outer] at upper
  have inner_sq : innerRadius (twistBoxHeight 0) ^ 2 = 15 / 16 := by
    norm_num [innerRadius, innerParameter, twistBoxHeight, div_pow, Real.sq_sqrt]
  rw [Complex.normSq_eq_norm_sq, ← inner_sq, ← one_pow 2]
  exact ⟨(sq_lt_sq₀ (innerRadius_pos _).le (norm_nonneg _)).2 lower,
    (sq_lt_sq₀ (norm_nonneg _) zero_le_one).2 upper⟩

private theorem top_mem (w : ↥((range boxModelPuncture)ᶜ)) :
    (twistBoxPlane 0 w, (twistBoxHeight 0 : ℝ)) ∈ ChartLinkComplement := by
  rintro (⟨u, hu⟩ | ⟨u, hu⟩)
  · apply (twistBoxLevel 0 w).property
    exact mem_iUnion.mpr ⟨0, u, congrArg chart hu⟩
  · apply (twistBoxLevel 0 w).property
    exact mem_iUnion.mpr ⟨1, u, congrArg chart hu⟩

/-- Placement of the cap model plane in the upper half of the crossing cover
(X l.926–955, l.1034–1039). -/
def capTopLevel : C(↥((range boxModelPuncture)ᶜ), heightHalf true) where
  toFun w := ⟨⟨_, top_mem w⟩, by
    change cutoff ≤ directed true (twistBoxHeight 0 : ℝ)
    norm_num [cutoff, directed, twistBoxHeight]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact ((twistBoxPlane 0).continuous.comp continuous_subtypeVal).prodMk continuous_const

/-- Inclusion of the upper half of the crossing cover into the spherical complement
(X l.926–955). -/
def capUpperInclusion : C(heightHalf true, LinkComplement) :=
  chartIntoSphereComplement.comp ⟨Subtype.val, continuous_subtypeVal⟩

/-- The original incoming whisker in the upper half, followed by the chosen disk loop
and the reverse of the whisker (X l.1034–1039). -/
def capUpperDiskLoop (left : Bool) :
    Path (capTopLevel twistBoxAnnularBase) (capTopLevel twistBoxAnnularBase) :=
  let p := twistBoxIncomingBasing.map capTopLevel.continuous
  let γ := if left then twistBoxLeftDiskLoop else twistBoxRightDiskLoop
  (p.trans (γ.map capTopLevel.continuous)).trans p.symm

/-- The retained first meridian is the inverse of the lifted left disk loop
(X l.1034–1039). -/
theorem upperMeridian₁_capUpperDiskLoop :
    pathClass upperMeridian₁ =
      (pathClass ((capUpperDiskLoop true).map capUpperInclusion.continuous))⁻¹ := by
  rw [upperCap_meridian₁]
  simp only [capUpperDiskLoop, Path.map_trans, Path.map_symm, Path.map_map, ite_true]
  rfl

/-- The retained third meridian is the lifted right disk loop in path order
(X l.1034–1039). -/
theorem upperMeridian₃_capUpperDiskLoop :
    pathClass upperMeridian₃ =
      pathClass ((capUpperDiskLoop false).map capUpperInclusion.continuous) := by
  simp only [capUpperDiskLoop, Path.map_trans, Path.map_symm, Path.map_map]
  rfl

private def topChord (s : ℝ) (z : ℂ) : ℂ :=
  (1 - s) • (planarize (z, 1)).1 + s • z

private theorem topChord_fixed (s : ℝ) (z : ℂ) (hz : 15 / 16 ≤ Complex.normSq z) :
    topChord s z = z := by
  rw [topChord, planarize_slice_fixed _ _ (Or.inr (by linarith))]
  simp only [← add_smul, sub_add_cancel, one_smul]

private theorem topChord_norm_le (s : I) (z : ℂ) : ‖topChord s z‖ ≤ ‖z‖ := by
  have hn : ‖(planarize (z, 1)).1‖ = ‖z‖ := by rw [planarize_slice]; simp
  calc
    _ ≤ _ := norm_add_le _ _
    _ = ‖z‖ := by
      rw [norm_smul, norm_smul, hn, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr s.property.2), abs_of_nonneg s.property.1]
      ring

private theorem topChord_mem (s : I) (w : ↥((range boxModelPuncture)ᶜ)) :
    (topChord s (twistBoxPlane 0 w), (1 : ℝ)) ∈ planarHalf true := by
  let z := twistBoxPlane 0 w
  have hactual : planarize (z, 1) ∈ planarHalf true := by
    convert ((heightHalfPlanar true) (capTopLevel w)).property using 2
    norm_num [z, capTopLevel, heightHalfPlanar, twistBoxHeight]
  by_cases hz : 15 / 16 ≤ Complex.normSq z
  · rw [topChord_fixed _ _ hz, ← planarize_slice_fixed z 1 (Or.inr (by linarith))]
    exact hactual
  refine ⟨by norm_num [cutoff, directed], ?_⟩
  intro h
  obtain ⟨hi, he⟩ := (mem_range_planarStrand _).mp h
  let v := topChord s z
  change v.im = 0 at hi
  change v.re ^ 2 + (2 * (1 - 2 * v.re ^ 2 + 1)) ^ 2 = 1 at he
  have hn := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (topChord_norm_le s z)
  change ‖v‖ ^ 2 ≤ ‖z‖ ^ 2 at hn
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] at hn
  have hv : v.re ^ 2 < 15 / 16 := by
    rw [Complex.normSq_apply, hi] at hn
    nlinarith
  have hf : (1 - v.re ^ 2) * (15 - 16 * v.re ^ 2) = 0 := by nlinarith only [he]
  exact (mul_pos (by linarith : 0 < 1 - v.re ^ 2) (by linarith)).ne' hf

/-- At height one the planarized physical placement deforms to the radial placement
through the planar strand complement. The first coordinate is fixed at and beyond the
inner puncture radius (X l.926–955, l.1034–1039). -/
def capTopPlanarSweep : C(I × ↥((range boxModelPuncture)ᶜ), planarHalf true) where
  toFun p := ⟨_, topChord_mem p.1 p.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold topChord
    fun_prop

private theorem sweep_boundary (s : I) (u : Circle) :
    capTopPlanarSweep (s, twistBoxInnerBoundary u) =
      capTopPlanarSweep (0, twistBoxInnerBoundary u) := by
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  change topChord _ _ = topChord _ _
  have hn : ‖(twistBoxInnerBoundary u : ℂ)‖ = 5 / 8 := by
    change ‖((5 / 8 : ℝ) • Complex.I) * (u : ℂ)‖ = _
    rw [norm_mul, norm_smul]
    norm_num
  have h := (twistBoxPlane_top_norm_bounds (twistBoxInnerBoundary u)
    (by rw [hn]; norm_num) (by rw [hn]; norm_num)).1.le
  rw [topChord_fixed _ _ h, topChord_fixed _ _ h]

/-- Interpolation of the diameter with both endpoints fixed at their physical locations
(X l.1034–1039). -/
def topDiameterAt (s : I) :
    Path (capTopPlanarSweep (0, twistBoxInnerBoundary (-1)))
      (capTopPlanarSweep (0, twistBoxInnerAnnularBase)) where
  toFun t := capTopPlanarSweep (s, twistBoxDiameter t)
  continuous_toFun := capTopPlanarSweep.continuous.comp (continuous_const.prodMk
    twistBoxDiameter.continuous)
  source' := by rw [twistBoxDiameter.source, sweep_boundary]
  target' := by rw [twistBoxDiameter.target]; exact sweep_boundary s 1

/-- The planarized physical diameter is homotopic relative to its endpoints to the
radially scaled straight diameter on the first slice (X l.1034–1039). -/
theorem capTopDiameter_homotopic : (topDiameterAt 0).Homotopic (topDiameterAt 1) := by
  refine ⟨{ toFun := fun p ↦ capTopPlanarSweep (p.1, twistBoxDiameter p.2)
            continuous_toFun := capTopPlanarSweep.continuous.comp
              (continuous_fst.prodMk (twistBoxDiameter.continuous.comp continuous_snd))
            map_zero_left := fun _ ↦ rfl
            map_one_left := fun _ ↦ rfl
            prop' := ?_ }⟩
  intro s t ht
  rcases ht with ht | ht
  · subst t
    exact (topDiameterAt s).source.trans (topDiameterAt 0).source.symm
  · obtain rfl : t = 1 := ht
    exact (topDiameterAt s).target.trans (topDiameterAt 0).target.symm

/-- At the initial time the diameter is in the planarized physical placement
(X l.1034–1039). -/
theorem topDiameterAt_zero_apply (t : I) :
    (topDiameterAt 0 t).val = ((heightHalfPlanar true) (capTopLevel (twistBoxDiameter t))).val := by
  apply Prod.ext
  · change topChord 0 _ = _
    simp [topChord, heightHalfPlanar, capTopLevel, twistBoxHeight]
  · change (1 : ℝ) = (planarize _).2
    rw [planarize_height]
    norm_num [capTopLevel, twistBoxHeight]

/-- At the final time the diameter is in the radial placement at height one
(X l.1034–1039). -/
theorem topDiameterAt_one_apply (t : I) :
    (topDiameterAt 1 t).val = (twistBoxPlane 0 (twistBoxDiameter t), 1) := by
  refine Prod.ext ?_ rfl
  change topChord 1 _ = _
  simp [topChord]

private def topCutPoint (x : ℝ) : ℝ × ℝ := (x, 2 * (1 - 2 * x ^ 2 + 1))

private theorem topCutPoint_radius (x : ℝ) :
    roundRadius (topCutPoint x) - 1 = (x ^ 2 - 1) * (16 * x ^ 2 - 15) := by
  unfold roundRadius topCutPoint
  dsimp
  ring

/-- Given a point `w` on the real axis of the punctured cap model plane, the corresponding point
on the real axis of the top slice after straightening (X l.926–955). -/
def capTopRealCut (w : ↥((range boxModelPuncture)ᶜ)) (hw : (w : ℂ).im = 0) : roundCut true :=
  let z := twistBoxPlane 0 w
  ⟨topCutPoint z.re, by
    constructor
    · change cutoff ≤ directed true (2 * z.re ^ 2 - 1 + (2 * (1 - 2 * z.re ^ 2 + 1)) / 2)
      unfold cutoff directed
      dsimp
      linarith
    · intro he
      have hm := (topChord_mem 1 w).2
      apply hm
      apply (mem_range_planarStrand _).2
      have hi : z.im = 0 := by
        obtain ⟨k, _, hk⟩ := twistBoxRadial_pos_smul (twistBoxHeight 0) w
        simp [z, twistBoxPlane_top, hk, Complex.real_smul, hw]
      simpa only [topChord, Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
        using And.intro hi (show z.re ^ 2 + (2 * (1 - 2 * z.re ^ 2 + 1)) ^ 2 = 1 from he)⟩

private theorem topCut_side_label (w : ↥((range boxModelPuncture)ᶜ)) (hw : (w : ℂ).im = 0)
    (hn : ‖(w : ℂ)‖ = 5 / 8) :
    roundCutComponent true (capTopRealCut w hw) = (if (w : ℂ).re < 0 then 0 else 1) := by
  let z := twistBoxPlane 0 w
  have hb := twistBoxPlane_top_norm_bounds (w : ℂ) (by rw [hn]; norm_num) (by rw [hn]; norm_num)
  obtain ⟨k, hk, he⟩ := twistBoxRadial_pos_smul (twistBoxHeight 0) w
  have ha : z = k • (w : ℂ) := (twistBoxPlane_top _).trans he
  have hz : z.im = 0 := by simp [ha, Complex.real_smul, hw]
  have hs : Complex.normSq z = z.re ^ 2 := by simp [Complex.normSq_apply, hz, sq]
  change 15 / 16 < Complex.normSq z ∧ Complex.normSq z < 1 at hb
  rw [hs] at hb
  have hr : roundRadius (topCutPoint z.re) < 1 := by
    have h := topCutPoint_radius z.re
    nlinarith only [h, mul_neg_of_neg_of_pos (sub_neg.mpr hb.2)
      (by linarith [hb.1] : 0 < 16 * z.re ^ 2 - 15)]
  rw [roundCutComponent_upper]
  change (if roundRadius (topCutPoint z.re) < 1 then (if z.re < 0 then _ else _) else _) = _
  rw [ite_eq_left hr]
  have hneg : k * (w : ℂ).re < 0 ↔ (w : ℂ).re < 0 := by
    constructor
    · intro h'
      by_contra! hp
      exact h'.not_ge (mul_nonneg hk.le hp)
    · exact mul_neg_of_pos_of_neg hk
  simp [ha, Complex.real_smul, hneg]

/-- The common crossing time in each semicircle and the vertical diameter
used for the upper cap (X l.1034–1039). -/
def capMid : I := ⟨1 / 2, by constructor <;> norm_num⟩

private theorem leftMid_coord :
    ((twistBoxInnerBoundary (twistBoxLeftHalfCircle capMid)) : ℂ) = -(5 / 8) := by
  change ((5 / 8 : ℝ) • Complex.I) * (Circle.exp (Real.pi * (1 / 2)) : ℂ) = _
  rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Circle.coe_exp, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  norm_num [Complex.real_smul, mul_assoc]

private theorem rightMid_coord :
    ((twistBoxInnerBoundary (twistBoxRightHalfCircle capMid)) : ℂ) = 5 / 8 := by
  change ((5 / 8 : ℝ) • Complex.I) * (Circle.exp (Real.pi + Real.pi * (1 / 2)) : ℂ) = _
  rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Circle.coe_exp, Complex.ofReal_add,
    Complex.ofReal_div, Complex.ofReal_ofNat, add_mul, Complex.exp_add,
    Complex.exp_pi_div_two_mul_I, Complex.exp_pi_mul_I]
  norm_num [Complex.real_smul, mul_assoc]

private theorem diameterMid_coord : (twistBoxDiameter capMid : ℂ) = 0 := by
  change ((2 * (1 / 2 : ℝ) - 1) * (5 / 8)) • Complex.I = _
  norm_num

/-- Component labels at the midpoints of the left half-circle, the diameter, and
the right half-circle. In path order the left disk uses the first two, and the
right disk uses the last two (X l.926–955, l.1034–1039). -/
theorem capTop_disk_cut_labels :
    roundCutComponent true (capTopRealCut (twistBoxInnerBoundary (twistBoxLeftHalfCircle capMid))
      (by rw [leftMid_coord]; norm_num)) = 0 ∧
    roundCutComponent true (capTopRealCut (twistBoxDiameter capMid)
      (by rw [diameterMid_coord]; simp)) = 2 ∧
    roundCutComponent true (capTopRealCut (twistBoxInnerBoundary (twistBoxRightHalfCircle capMid))
      (by rw [rightMid_coord]; norm_num)) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [topCut_side_label _ _ (by rw [leftMid_coord]; norm_num), leftMid_coord]
    norm_num
  · rw [roundCutComponent_upper]
    obtain ⟨k, _, hk⟩ := twistBoxRadial_pos_smul (twistBoxHeight 0) 0
    norm_num [capTopRealCut, topCutPoint, roundRadius, diameterMid_coord, twistBoxPlane_top, hk]
  · rw [topCut_side_label _ _ (by rw [rightMid_coord]; norm_num), rightMid_coord]
    norm_num

private theorem capTop_im_sign (w : ℂ) :
    (0 ≤ (twistBoxPlane 0 w).im ↔ 0 ≤ w.im) ∧
      ((twistBoxPlane 0 w).im ≤ 0 ↔ w.im ≤ 0) := by
  obtain ⟨k, hk, h⟩ := twistBoxRadial_pos_smul (twistBoxHeight 0) w
  rw [twistBoxPlane_top, h]
  simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero]
  constructor <;> constructor
  · intro h'
    by_contra! hneg
    exact (mul_neg_of_pos_of_neg hk hneg).not_ge h'
  · exact mul_nonneg hk.le
  · intro h'
    by_contra! hpos
    exact (mul_pos hk hpos).not_ge h'
  · exact mul_nonpos_of_nonneg_of_nonpos hk.le

/-- Weak transverse signs of the straightened left, diameter, and right arcs on
both sides of their crossing times (X l.926–955, l.1034–1039). -/
theorem capTop_disk_arc_signs (t : I) :
    let L := twistBoxPlane 0 (twistBoxInnerBoundary (twistBoxLeftHalfCircle t))
    let D := twistBoxPlane 0 (twistBoxDiameter t)
    let R := twistBoxPlane 0 (twistBoxInnerBoundary (twistBoxRightHalfCircle t))
    (t ≤ capMid → 0 ≤ L.im ∧ D.im ≤ 0 ∧ R.im ≤ 0) ∧
      (capMid ≤ t → L.im ≤ 0 ∧ 0 ≤ D.im ∧ 0 ≤ R.im) := by
  dsimp only
  simp only [(capTop_im_sign _).1, (capTop_im_sign _).2]
  have hL : ((twistBoxInnerBoundary (twistBoxLeftHalfCircle t)) : ℂ).im =
      5 / 8 * Real.cos (Real.pi * t) := by
    change (((5 / 8 : ℝ) • Complex.I) * (Circle.exp _ : ℂ)).im = _
    simp [Complex.mul_im, Complex.real_smul, Complex.exp_re, Complex.mul_re]
  have hR : ((twistBoxInnerBoundary (twistBoxRightHalfCircle t)) : ℂ).im =
      -(5 / 8) * Real.cos (Real.pi * t) := by
    change (((5 / 8 : ℝ) • Complex.I) * (Circle.exp (Real.pi + Real.pi * t) : ℂ)).im = _
    simp [Complex.mul_im, Complex.real_smul, Complex.exp_re, Complex.mul_re]
  have hD : ((twistBoxDiameter t) : ℂ).im = (2 * (t : ℝ) - 1) * (5 / 8) := by
    change (((2 * (t : ℝ) - 1) * (5 / 8)) • Complex.I).im = _
    simp [Complex.real_smul]
  rw [hL, hD, hR]
  constructor
  · intro ht
    change (t : ℝ) ≤ 1 / 2 at ht
    have hc := Real.cos_nonneg_of_mem_Icc (x := Real.pi * (t : ℝ))
      ⟨by nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le t.property.1],
       by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht)]⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro ht
    change 1 / 2 ≤ (t : ℝ) at ht
    have hc := Real.cos_nonpos_of_pi_div_two_le_of_le
      (x := Real.pi * (t : ℝ))
      (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht)])
      (by nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr t.property.2)])
    exact ⟨by linarith, by linarith, by linarith⟩

private abbrev capFirst {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) :=
  (p.subpath 0 capMid).cast p.source.symm rfl

private abbrev capLast {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) :=
  (p.subpath capMid 1).cast rfl p.target.symm

private theorem cap_split {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) :
    Path.Homotopic.Quotient.mk p =
      Path.Homotopic.Quotient.mk (capFirst p) ▷ Path.Homotopic.Quotient.mk (capLast p) := by
  rw [← Path.Homotopic.Quotient.mk_trans]
  apply Eq.symm
  apply Path.Homotopic.Quotient.eq.mpr
  have H := (Path.Homotopic.subpath_trans_subpath p 0 capMid 1).pathCast p.source.symm p.target.symm
  rw [Path.cast_trans _ _ _ rfl, Path.subpath_zero_one] at H
  exact H

private theorem subpath_mem {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y)
    (U : Set X) (s t : I) (hst : s ≤ t) (h : ∀ u ∈ Icc s t, p u ∈ U) (v : I) :
    p.subpath s t v ∈ U := by
  have hm : p.subpath s t v ∈ range ((p.subpath s t) : I → X) := mem_range_self v
  rw [Path.range_subpath_of_le _ _ _ hst] at hm
  obtain ⟨u, hu, he⟩ := hm
  exact he ▸ h u hu

set_option backward.isDefEq.respectTransparency false in
private theorem capPassage {x : roundCover true true} {y : roundHalf true}
    (a : Path x.val y) (b : Path y x.val) {i j : Fin 3}
    (hi : a capMid ∈ roundOverlapRegion true i) (hj : b capMid ∈ roundOverlapRegion true j)
    (ha : ∀ t, (t ≤ capMid → a t ∈ roundCover true true) ∧
      (capMid ≤ t → a t ∈ roundCover true false))
    (hb : ∀ t, (t ≤ capMid → b t ∈ roundCover true false) ∧
      (capMid ≤ t → b t ∈ roundCover true true))
    (l : Arrow (roundStar true).center x) :
    toLoop (l.map (into (roundCover true true)) ▷ Path.Homotopic.Quotient.mk (a.trans b) ▷
      (l.map (into (roundCover true true))).symm) =
      (roundStar true).stableLetter () i * ((roundStar true).stableLetter () j)⁻¹ := by
  let q : roundOverlapRegion true i := ⟨_, hi⟩
  let r : roundOverlapRegion true j := ⟨_, hj⟩
  let f := Path.Homotopic.Quotient.mk (restrictPath (capFirst a) (roundCover true true)
    (subpath_mem a _ 0 capMid zero_le (fun t ht ↦ (ha t).1 ht.2)))
  let d := Path.Homotopic.Quotient.mk (restrictPath (capLast a) (roundCover true false)
    (subpath_mem a _ capMid 1 (unitInterval.le_one _) (fun t ht ↦ (ha t).2 ht.1)))
  let e := Path.Homotopic.Quotient.mk (restrictPath (capFirst b) (roundCover true false)
    (subpath_mem b _ 0 capMid zero_le (fun t ht ↦ (hb t).1 ht.2)))
  let k := Path.Homotopic.Quotient.mk (restrictPath (capLast b) (roundCover true true)
    (subpath_mem b _ capMid 1 (unitInterval.le_one _) (fun t ht ↦ (hb t).2 ht.1)))
  have H := roundPassage_eq true q r (l ▷ f) (d ▷ e) (l ▷ k.symm)
  refine Eq.trans ?_ H
  apply toPathClass_injective
  simp only [roundPassage, toPathClass_toLoop, map_trans, map_rev, rev_trans, rev_rev,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  rw [cap_split a, cap_split b]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rfl

private abbrev Model := ↥((range boxModelPuncture)ᶜ)

private abbrev capPlanarRound := (heightHalfPlanar true).symm.trans (heightHalfRound true)

private def capRoundAt (s : I) : C(Model, roundHalf true) :=
  capPlanarRound.toContinuousMap.comp (capTopPlanarSweep.comp
    ⟨fun w ↦ (s, w), continuous_const.prodMk continuous_id⟩)

private theorem roundAt_coord (s : I) (w : Model) :
    (capRoundAt s w).val =
      ((topChord s (twistBoxPlane 0 w)).im, topCutPoint (topChord s (twistBoxPlane 0 w)).re) := by
  let q := capTopPlanarSweep (s, w)
  let f (z : ℂ × ℝ) := (z.1.im, z.1.re, 2 * (z.2 - 2 * z.1.re ^ 2 + 1))
  change f ((heightHalfPlanar true) ((heightHalfPlanar true).symm q)).val = _
  exact congrArg (fun v : planarHalf true ↦ f v.val) ((heightHalfPlanar true).apply_symm_apply q)

private theorem roundAt_one (w : Model) :
    (capRoundAt 1 w).val = ((twistBoxPlane 0 w).im, topCutPoint (twistBoxPlane 0 w).re) := by
  rw [roundAt_coord]
  simp [topChord]

private theorem capCoverSign (side : Bool) (x : roundHalf true) (h : 0 ≤ directed side x.val.1) :
    x ∈ roundCover true side := by
  by_cases hz : x.val.1 = 0
  · have hn : roundRadius x.val.2 ≠ 1 := x.property.2.resolve_left (by simp [hz])
    exact add_pos_of_nonneg_of_pos h (abs_pos.mpr (sub_ne_zero.mpr hn))
  · have hp : 0 < directed side x.val.1 := by
      cases side <;> simp_all [directed] <;> grind
    exact add_pos_of_pos_of_nonneg hp (abs_nonneg _)

private theorem roundAt_mem (side : Bool) (w : Model)
    (h : 0 ≤ directed side (twistBoxPlane 0 w).im) :
    capRoundAt 1 w ∈ roundCover true side := by
  apply capCoverSign
  rwa [roundAt_one]

private theorem roundAt_region (w : Model) (hw : (w : ℂ).im = 0) {i : Fin 3}
    (hi : roundCutComponent true (capTopRealCut w hw) = i) :
    capRoundAt 1 w ∈ roundOverlapRegion true i := by
  have hz : (twistBoxPlane 0 w).im = 0 := le_antisymm
    ((capTop_im_sign _).2.mpr hw.le) ((capTop_im_sign _).1.mpr hw.ge)
  have hm : capRoundAt 1 w ∈ roundIntersection true :=
    ⟨roundAt_mem true w (by simp [directed, hz]), roundAt_mem false w (by simp [directed, hz])⟩
  refine ⟨hm, ?_⟩
  have he : (roundIntersectionProduct true ⟨_, hm⟩).2 = capTopRealCut w hw :=
    Subtype.ext (congrArg Prod.snd (roundAt_one w))
  unfold roundIntersectionComponent
  rwa [he]

private abbrev capLeft := twistBoxLeftHalfCircle.map twistBoxInnerBoundary.continuous
private abbrev capRight := twistBoxRightHalfCircle.map twistBoxInnerBoundary.continuous

private theorem inner_mem : capRoundAt 1 twistBoxInnerAnnularBase ∈ roundCover true true := by
  change capRoundAt 1 (twistBoxInnerBoundary 1) ∈ _
  rw [← capLeft.source]
  apply roundAt_mem true
  exact ((capTop_disk_arc_signs 0).1 zero_le).1

private abbrev straightBase : roundCover true true := ⟨_, inner_mem⟩

set_option maxHeartbeats 1300000 in
-- Elaborating the restricted passages requires resolving their dependent path endpoints.
set_option backward.isDefEq.respectTransparency false in
private theorem straightDisk_word (left : Bool) (l : Arrow (roundStar true).center straightBase) :
    toLoop (l.map (into (roundCover true true)) ▷ Path.Homotopic.Quotient.mk
      ((if left then twistBoxLeftDiskLoop else twistBoxRightDiskLoop).map
        (capRoundAt 1).continuous) ▷
      (l.map (into (roundCover true true))).symm) =
      if left then (roundStar true).stableLetter () 0
      else ((roundStar true).stableLetter () 1)⁻¹ := by
  have hL := roundAt_region _ _ capTop_disk_cut_labels.1
  have hD := roundAt_region _ _ capTop_disk_cut_labels.2.1
  have hR := roundAt_region _ _ capTop_disk_cut_labels.2.2
  have hp : (roundStar true).stableLetter () 2 = 1 := (roundStar true).stableLetter_preferred ()
  cases left
  · let a := twistBoxDiameter.symm.map (capRoundAt 1).continuous
    let b := capRight.map (capRoundAt 1).continuous
    have hm : unitInterval.symm capMid = capMid := Subtype.ext (by norm_num [capMid])
    have ha : a capMid ∈ roundOverlapRegion true 2 := by
      change capRoundAt 1 (twistBoxDiameter (unitInterval.symm capMid)) ∈ _
      exact (congrArg (fun s : I ↦ capRoundAt 1 (twistBoxDiameter s) ∈ roundOverlapRegion true 2)
        hm).mpr hD
    have H := capPassage (x := straightBase) a b ha hR (fun t ↦ ?_) (fun t ↦ ?_) l
    · simpa only [Bool.false_eq_true, ite_false, twistBoxRightDiskLoop, Path.map_trans, hp,
        one_mul] using H
    · constructor <;> intro ht
      · apply roundAt_mem true
        apply ((capTop_disk_arc_signs (unitInterval.symm t)).2 ?_).2.1
        change 1 / 2 ≤ 1 - (t : ℝ)
        change (t : ℝ) ≤ 1 / 2 at ht
        linarith
      · apply roundAt_mem false
        apply neg_nonneg.mpr
        apply ((capTop_disk_arc_signs (unitInterval.symm t)).1 ?_).2.1
        change 1 - (t : ℝ) ≤ 1 / 2
        change 1 / 2 ≤ (t : ℝ) at ht
        linarith
    · constructor <;> intro ht
      · exact roundAt_mem false _ (neg_nonneg.mpr (((capTop_disk_arc_signs t).1 ht).2.2))
      · exact roundAt_mem true _ (((capTop_disk_arc_signs t).2 ht).2.2)
  · let a := capLeft.map (capRoundAt 1).continuous
    let b := twistBoxDiameter.map (capRoundAt 1).continuous
    have H := capPassage (x := straightBase) a b hL hD (fun t ↦ ?_) (fun t ↦ ?_) l
    · simpa only [ite_true, twistBoxLeftDiskLoop, Path.map_trans, hp, inv_one, mul_one] using H
    · constructor <;> intro ht
      · exact roundAt_mem true _ (((capTop_disk_arc_signs t).1 ht).1)
      · exact roundAt_mem false _ (neg_nonneg.mpr (((capTop_disk_arc_signs t).2 ht).1))
    · constructor <;> intro ht
      · exact roundAt_mem false _ (neg_nonneg.mpr (((capTop_disk_arc_signs t).1 ht).2.1))
      · exact roundAt_mem true _ (((capTop_disk_arc_signs t).2 ht).2.1)

private abbrev capPhysical := (heightHalfRound true).toContinuousMap.comp capTopLevel

private theorem roundAt_zero (w : Model) : capRoundAt 0 w = capPhysical w := by
  have he : capTopPlanarSweep (0, w) = (heightHalfPlanar true) (capTopLevel w) := by
    apply Subtype.ext
    apply Prod.ext
    · change topChord 0 _ = _
      simp [topChord, heightHalfPlanar, capTopLevel, twistBoxHeight]
    · change (1 : ℝ) = (planarize _).2
      rw [planarize_height]
      norm_num [capTopLevel, twistBoxHeight]
  change heightHalfRound true ((heightHalfPlanar true).symm (capTopPlanarSweep (0, w))) = _
  rw [he, Homeomorph.symm_apply_apply]
  rfl

private def capRoundHomotopy : capPhysical.Homotopy (capRoundAt 1) where
  toFun p := capRoundAt p.1 p.2
  continuous_toFun := capPlanarRound.continuous.comp capTopPlanarSweep.continuous
  map_zero_left := roundAt_zero
  map_one_left _ := rfl

private theorem incoming_mem (t : I) :
    capPhysical (twistBoxIncomingBasing t) ∈ roundCover true true := by
  apply capCoverSign
  rw [← roundAt_zero, roundAt_coord]
  let w := twistBoxIncomingBasing t
  have hn : ‖(w : ℂ)‖ = 3 / 4 - (t : ℝ) / 8 := by
    rw [show (w : ℂ) = _ from twistBoxIncomingBasing_apply t, norm_smul, Real.norm_eq_abs,
      Complex.norm_I, mul_one, abs_of_nonneg (by linarith [t.property.2])]
  have h := (twistBoxPlane_top_norm_bounds (w : ℂ) (by linarith [t.property.2])
    (by linarith [t.property.1])).1.le
  change 0 ≤ (topChord 0 (twistBoxPlane 0 w)).im
  rw [topChord_fixed _ _ h]
  apply (capTop_im_sign _).1.mpr
  rw [show (w : ℂ) = _ from twistBoxIncomingBasing_apply t]
  simp [Complex.real_smul]
  linarith [t.property.2]

/-- The upper cap base in the positive transverse piece of the round half
(X l.926–955, l.1034–1039). -/
def capUpperPositiveBase : roundCover true true :=
  ⟨capPhysical twistBoxAnnularBase, by rw [← twistBoxIncomingBasing.source]; exact incoming_mem 0⟩

private theorem innerTrace_mem (t : I) :
    capRoundHomotopy.evalAt twistBoxInnerAnnularBase t ∈ roundCover true true := by
  change capPlanarRound (capTopPlanarSweep (t, twistBoxInnerBoundary 1)) ∈ _
  rw [sweep_boundary t 1, ← sweep_boundary 1 1]
  exact inner_mem

set_option backward.isDefEq.respectTransparency false in
/-- Given a path class in the positive transverse piece from the upper van Kampen basepoint to
`capUpperPositiveBase`, the original left upper disk loop represents the first stable letter and
the right upper disk loop represents the inverse of the second stable letter
(X l.926–955, l.1034–1039). -/
theorem capUpperDiskLoop_word (left : Bool)
    (l : Arrow (roundStar true).center capUpperPositiveBase) :
    toLoop (l.map (into (roundCover true true)) ▷ Path.Homotopic.Quotient.mk
      ((capUpperDiskLoop left).map (heightHalfRound true).continuous) ▷
      (l.map (into (roundCover true true))).symm) =
      if left then (roundStar true).stableLetter () 0
      else ((roundStar true).stableLetter () 1)⁻¹ := by
  let γ := if left then twistBoxLeftDiskLoop else twistBoxRightDiskLoop
  let p := twistBoxIncomingBasing.map capPhysical.continuous
  let t := capRoundHomotopy.evalAt twistBoxInnerAnnularBase
  let u := Path.Homotopic.Quotient.mk (restrictPath p (roundCover true true) incoming_mem)
  let v := Path.Homotopic.Quotient.mk (restrictPath t (roundCover true true) innerTrace_mem)
  have hw := straightDisk_word left ((l ▷ u) ▷ v)
  have hu : u.map (into (roundCover true true)) = Path.Homotopic.Quotient.mk p := by
    rw [← Path.Homotopic.Quotient.mk_map]
    rfl
  have hv : v.map (into (roundCover true true)) = Path.Homotopic.Quotient.mk t := by
    rw [← Path.Homotopic.Quotient.mk_map]
    rfl
  have hc := Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt capRoundHomotopy γ)
  simp only [Path.Homotopic.Quotient.mk_trans] at hc
  change Path.Homotopic.Quotient.mk (γ.map capPhysical.continuous) ▷ Path.Homotopic.Quotient.mk t =
    Path.Homotopic.Quotient.mk t ▷
      Path.Homotopic.Quotient.mk (γ.map (capRoundAt 1).continuous) at hc
  refine Eq.trans ?_ hw
  apply toPathClass_injective
  simp only [toPathClass_toLoop, map_trans, hu, hv, rev_trans, capUpperDiskLoop, Path.map_trans,
    Path.map_symm, Path.map_map, Path.Homotopic.Quotient.mk_trans]
  let a := l.map (into (roundCover true true))
  let b := Path.Homotopic.Quotient.mk p
  let c := Path.Homotopic.Quotient.mk t
  let g := Path.Homotopic.Quotient.mk (γ.map capPhysical.continuous)
  let g' := Path.Homotopic.Quotient.mk (γ.map (capRoundAt 1).continuous)
  change a ▷ ((b ▷ g) ▷ b.symm) ▷ a.symm =
    ((a ▷ b) ▷ c) ▷ g' ▷ c.symm ▷ b.symm ▷ a.symm
  change g ▷ c = c ▷ g' at hc
  have H : g = (c ▷ g') ▷ c.symm := by
    rw [← hc]
    simp [Path.Homotopic.Quotient.trans_assoc]
  rw [H]
  simp only [Path.Homotopic.Quotient.trans_assoc]

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
