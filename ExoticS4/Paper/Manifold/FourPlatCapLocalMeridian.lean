import ExoticS4.Paper.Manifold.SatelliteCompactBoundaryMeridian
import TauCeti.AlgebraicTopology.FundamentalGroup.PuncturedStarConvex

/-!
# Local meridians in the interior of the four-plat twist box

The normalized planar coordinates together with the height parameter give an open
embedding at every interior height of the twist box. The left inner cap contour
has winding number one about the corresponding puncture (X, lines 947–961 and
1028–1039).
-/

open TauCeti Manifold Set Topology Metric Filter
open scoped unitInterval Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat

attribute [local instance] finrank_euclideanSpace_fin_succ_fact finrank_real_complex_fact'

private abbrev AmbientSphere := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Domain of the normalized moving coordinates at interior times
(X l.947–950, l.1034–1035). -/
abbrev TwistInterior := ↥{p : ℂ × ℝ | p.2 ∈ Ioo (0 : ℝ) 1}

/-- The interior twist parameter considered as a parameter in the closed twist box
(X l.947–950). -/
def TwistInterior.time (p : TwistInterior) : I := ⟨p.val.2, p.property.1.le, p.property.2.le⟩

/-- The time of an interior twist-box coordinate varies continuously
(X l.947–950). -/
theorem TwistInterior.continuous_time : Continuous TwistInterior.time :=
  (continuous_snd.comp continuous_subtypeVal).subtype_mk _

/-- The normalized horizontal and time coordinates, including the actual moving
strands at the model punctures (X l.947–950). -/
def twistInteriorPlacement : C(TwistInterior, AmbientSphere) :=
  ⟨fun p ↦ chart (twistBoxPlane p.time p.val.1, twistBoxHeight p.time),
    chart_embedding.contMDiff.continuous.comp
      ((continuous_twistBoxPlane.comp
        (TwistInterior.continuous_time.prodMk (continuous_fst.comp continuous_subtypeVal))).prodMk
        (show Continuous (fun p : TwistInterior ↦ (1 - p.val.2 / 4 : ℝ)) by fun_prop))⟩

private theorem twistInteriorPlacement_injective : Function.Injective twistInteriorPlacement := by
  intro p q hpq
  have he := chart_embedding.isEmbedding.injective hpq
  have ht := congrArg Prod.snd he
  change (1 - p.val.2 / 4 : ℝ) = 1 - q.val.2 / 4 at ht
  have ht' : p.val.2 = q.val.2 := by linarith
  have ht'' : p.time = q.time := Subtype.ext ht'
  apply Subtype.ext
  refine Prod.ext ((twistBoxPlane q.time).injective ?_) ht'
  have hz := congrArg Prod.fst he
  change twistBoxPlane p.time p.val.1 = twistBoxPlane q.time q.val.1 at hz
  simpa only [ht''] using hz

/-- The normalized coordinates at interior times form an open subset of the
ambient three-sphere (X, lines 947–950 and 1034–1035). -/
theorem twistInteriorPlacement_isOpenEmbedding : IsOpenEmbedding twistInteriorPlacement := by
  let U : TopologicalSpace.Opens (ℂ × ℝ) :=
    ⟨{p | p.2 ∈ Ioo (0 : ℝ) 1}, isOpen_Ioo.preimage continuous_snd⟩
  let : ChartedSpace (ℂ × ℝ) TwistInterior := inferInstanceAs (ChartedSpace (ℂ × ℝ) U)
  exact twistInteriorPlacement.continuous.isOpenEmbedding_of_injective
    (E := ℂ × ℝ) (F := EuclideanSpace ℝ (Fin 3)) twistInteriorPlacement_injective
      (by simp [Module.finrank_prod, Complex.finrank_real_complex])

/-- In this placement the complement of both link components is obtained by
omitting the four constant model punctures (X l.947–950). -/
theorem twistInteriorPlacement_mem_complement (p : TwistInterior) :
    twistInteriorPlacement p ∈ LinkComplement ↔ p.val.1 ∉ range boxModelPuncture := by
  change chart (twistBoxPlane p.time p.val.1, twistBoxHeight p.time) ∈ LinkComplement ↔ _
  rw [chart_twistLevel_mem_linkComplement_iff]
  constructor
  · intro hn h
    obtain ⟨i, hi⟩ := h
    exact hn ⟨i, (twistBoxPlane_apply_puncture p.time i).symm.trans
      (congrArg (twistBoxPlane p.time) hi)⟩
  · intro hn h
    obtain ⟨i, hi⟩ := h
    exact hn ⟨i, (twistBoxPlane p.time).injective
      ((twistBoxPlane_apply_puncture p.time i).trans hi)⟩

/-- Given an interior time, the left inner model puncture is on the surviving
component at some longitude of its tube (X, lines 947–961). -/
theorem twistInteriorPlacement_innerLeft (t : Ioo (0 : ℝ) 1) :
    ∃ z : Circle, link 0 z =
      twistInteriorPlacement ⟨(boxModelPuncture 1, (t : ℝ)), t.property⟩ := by
  let t' : I := ⟨t, t.property.1.le, t.property.2.le⟩
  obtain ⟨z, hz⟩ := (mem_twistPunctures_iff (twistBoxHeight t')
    (twistPuncture (twistBoxHeight t') 1)).1 ⟨1, rfl⟩
  refine ⟨z, ?_⟩
  change chart (strand z) = chart (twistBoxPlane t' (boxModelPuncture 1), twistBoxHeight t')
  rw [twistBoxPlane_apply_puncture t' 1, hz]


private abbrev leftInnerCenter : ℂ := -(1 / 2)

private def inLeftHalfDisk : Set ℂ := closedBall 0 (5 / 8) ∩ {z : ℂ | z.re ≤ 0}

private theorem inLeftHalfDisk_convex : Convex ℝ inLeftHalfDisk :=
  (convex_closedBall 0 _).inter (convex_halfSpace_le Complex.reLm.isLinear 0)

private theorem leftInnerCenter_mem : leftInnerCenter ∈ inLeftHalfDisk := by
  constructor
  · rw [mem_closedBall_zero_iff]
    norm_num
  · change (-(1 / 2 : ℂ)).re ≤ 0
    norm_num [Complex.div_re]

private theorem leftHalfDisk_mem_model {z : ℂ} (h : z ∈ inLeftHalfDisk)
    (hne : z ≠ leftInnerCenter) : z ∈ (range boxModelPuncture)ᶜ := by
  rintro ⟨i, rfl⟩
  have hn := mem_closedBall_zero_iff.mp h.1
  have hre : (boxModelPuncture i).re ≤ 0 := h.2
  fin_cases i
  · norm_num [boxModelPuncture] at hn
  · exact hne rfl
  · norm_num [boxModelPuncture, Complex.div_re] at hre
  · norm_num [boxModelPuncture] at hn

private theorem leftDiskLoop_mem (t : I) : (twistBoxLeftDiskLoop t : ℂ) ∈ inLeftHalfDisk := by
  refine ⟨mem_closedBall_zero_iff.mpr (twistBoxDiskLoops_norm_le t).1, ?_⟩
  change (twistBoxLeftDiskLoop t : ℂ).re ≤ 0
  rw [twistBoxLeftDiskLoop, Path.trans_apply]
  split_ifs with h
  · change (((5 / 8 : ℝ) • Complex.I) *
      (Circle.exp (Real.pi * (↑(⟨2 * (t : ℝ), _⟩ : I) : ℝ)) : ℂ)).re ≤ 0
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le (mul_nonneg (by norm_num) t.property.1))
      (by nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h)] :
        Real.pi * (2 * (t : ℝ)) ≤ Real.pi)
    simp only [Complex.mul_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, mul_one,
      Circle.coe_exp, Complex.exp_mul_I, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, zero_add]
    linarith
  · change ((((2 * (↑(⟨2 * (t : ℝ) - 1, _⟩ : I) : ℝ) - 1) * (5 / 8 : ℝ))) •
      Complex.I).re ≤ 0
    simp [Complex.real_smul]

private def leftDiskShrinkFactor (δ : I) (s : I) : ℝ :=
  (1 - (s : ℝ)) + (s : ℝ) * (δ : ℝ)

private theorem leftDiskShrinkFactor_pos (δ : I) (hδ : 0 < (δ : ℝ)) (s : I) :
    0 < leftDiskShrinkFactor δ s := by
  rcases eq_or_lt_of_le s.property.1 with h | h
  · simp [leftDiskShrinkFactor, ← h]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr s.property.2) (mul_pos h hδ)

private theorem leftDiskShrinkFactor_le (δ s : I) : leftDiskShrinkFactor δ s ≤ 1 := by
  unfold leftDiskShrinkFactor
  linarith [mul_le_mul_of_nonneg_left δ.property.2 s.property.1]

private def shrinkLeftDisk (δ : I) (s : I) (z : ℂ) : ℂ :=
  leftInnerCenter + leftDiskShrinkFactor δ s • (z - leftInnerCenter)

private theorem shrinkLeftDisk_mem (δ : I) (hδ : 0 < (δ : ℝ)) (s t : I) :
    shrinkLeftDisk δ s (twistBoxLeftDiskLoop t) ∈ (range boxModelPuncture)ᶜ := by
  have hf := leftDiskShrinkFactor_pos δ hδ s
  apply leftHalfDisk_mem_model
  · have h := inLeftHalfDisk_convex leftInnerCenter_mem (leftDiskLoop_mem t)
      (sub_nonneg.mpr (leftDiskShrinkFactor_le δ s)) hf.le
      (sub_add_cancel 1 (leftDiskShrinkFactor δ s))
    convert h using 1
    unfold shrinkLeftDisk
    rw [smul_sub, sub_smul, one_smul]
    abel
  · intro he
    have h := add_left_cancel (he.trans (add_zero leftInnerCenter).symm)
    have hne := (smul_eq_zero.mp h).resolve_left hf.ne'
    apply (twistBoxLeftDiskLoop t).property
    exact ⟨1, (sub_eq_zero.mp hne).symm⟩

private def shrinkLeftLoopMap (δ : I) (hδ : 0 < (δ : ℝ)) (a : I) :
    C(I × I, LinkComplement) :=
  twistBoxComplement.comp
    ⟨fun p ↦ (⟨(p.1 : ℝ) * (a : ℝ), mul_nonneg p.1.property.1 a.property.1,
      (mul_le_mul_of_nonneg_right p.1.property.2 a.property.1).trans (by simpa using a.property.2)⟩,
      ⟨shrinkLeftDisk δ p.1 (twistBoxLeftDiskLoop p.2), shrinkLeftDisk_mem δ hδ p.1 p.2⟩),
      ((show Continuous (fun p : I × I ↦ (p.1 : ℝ) * (a : ℝ)) by fun_prop).subtype_mk _).prodMk
        ((show Continuous (fun p : I × I ↦ shrinkLeftDisk δ p.1 (twistBoxLeftDiskLoop p.2)) by
          unfold shrinkLeftDisk leftDiskShrinkFactor
          fun_prop).subtype_mk _)⟩

private theorem shrinkLeftLoopMap_eq_source (δ : I) (hδ : 0 < (δ : ℝ)) (a t : I) :
    shrinkLeftLoopMap δ hδ a (0, t) = twistBoxLevel 0 (twistBoxLeftDiskLoop t) := by
  apply congrArg twistBoxComplement
  apply Prod.ext
  · exact Subtype.ext (by simp)
  · apply Subtype.ext
    change shrinkLeftDisk δ 0 (twistBoxLeftDiskLoop t) = (twistBoxLeftDiskLoop t : ℂ)
    have hf : leftDiskShrinkFactor δ 0 = 1 := by simp [leftDiskShrinkFactor]
    rw [shrinkLeftDisk, hf, one_smul, ← add_sub_assoc, add_sub_cancel_left]

private theorem shrinkLeftLoopMap_eq_ends (δ : I) (hδ : 0 < (δ : ℝ)) (a s : I) :
    shrinkLeftLoopMap δ hδ a (s, 1) = shrinkLeftLoopMap δ hδ a (s, 0) := by
  have h : twistBoxLeftDiskLoop 1 = twistBoxLeftDiskLoop 0 :=
    (twistBoxLeftDiskLoop.target).trans twistBoxLeftDiskLoop.source.symm
  apply congrArg twistBoxComplement
  exact Prod.ext rfl (Subtype.ext (congrArg (fun z : ↥((range boxModelPuncture)ᶜ) ↦
    shrinkLeftDisk δ s z) h))

private def shrinkLeftCircleFamily (δ : I) (hδ : 0 < (δ : ℝ)) (a : I) :
    (⟨fun t : I ↦ twistBoxLevel 0 (twistBoxLeftDiskLoop t),
      (twistBoxLevel 0).continuous.comp twistBoxLeftDiskLoop.continuous⟩ :
      C(I, LinkComplement)).Homotopy
      ⟨fun t : I ↦ shrinkLeftLoopMap δ hδ a (1, t),
        (shrinkLeftLoopMap δ hδ a).continuous.comp (continuous_const.prodMk continuous_id)⟩ where
  toContinuousMap := shrinkLeftLoopMap δ hδ a
  map_zero_left := shrinkLeftLoopMap_eq_source δ hδ a
  map_one_left _ := rfl


/-- Given a positive contraction factor `δ` and a level `a`, the basepoint of the
left inner cap loop after contraction and transport (X, lines 947–950 and 1034–1035). -/
abbrev shrunkLeftCapBase (δ : I) (hδ : 0 < (δ : ℝ)) (a : I) : LinkComplement :=
  shrinkLeftLoopMap δ hδ a (1, 0)

/-- Given a positive contraction factor `δ` and a level `a`, contract the left inner cap loop
about its puncture and transport it to level `a` (X, lines 947–950 and 1034–1035). -/
def shrunkLeftCapLoop (δ : I) (hδ : 0 < (δ : ℝ)) (a : I) :
    Path (shrunkLeftCapBase δ hδ a) (shrunkLeftCapBase δ hδ a) where
  toFun t := shrinkLeftLoopMap δ hδ a (1, t)
  continuous_toFun := (shrinkLeftLoopMap δ hδ a).continuous.comp
    (continuous_const.prodMk continuous_id)
  source' := rfl
  target' := shrinkLeftLoopMap_eq_ends δ hδ a 1

set_option maxHeartbeats 800000 in
-- Comparing the dependent path endpoints unfolds the moving-plane placements.
set_option backward.isDefEq.respectTransparency false in
/-- Given a positive contraction factor `δ` and a level `a`, the cap loop and the contracted
loop represent the same class after change of basepoint by the homotopy
(X, lines 947–950 and 1034–1035). -/
theorem shrunkLeftCapLoop_based (δ : I) (hδ : 0 < (δ : ℝ)) (a : I) :
    ∃ q : Path (twistBoxLevel 0 twistBoxInnerAnnularBase) (shrunkLeftCapBase δ hδ a),
      PathGroup.conjPath q (pathClass (shrunkLeftCapLoop δ hδ a)) =
        pathClass (twistBoxLeftDiskLoop.map (twistBoxLevel 0).continuous) := by
  let H := shrinkLeftCircleFamily δ hδ a
  have h := Path.Homotopic.map_trans_evalAt H Path.id
  let p := twistBoxLeftDiskLoop.map (twistBoxLevel 0).continuous
  let e₀ := (congrArg (twistBoxLevel 0) twistBoxLeftDiskLoop.source).symm
  let e₁ := (shrinkLeftLoopMap_eq_ends δ hδ a 1).symm
  let q := (H.evalAt 0).cast e₀ rfl
  refine ⟨q, ?_⟩
  have h' := h.pathCast e₀ e₁
  have hl : ((Path.id.map p.continuous).trans (H.evalAt 1)).cast e₀ e₁ =
      p.trans q := by
    apply Path.ext
    funext t
    simp only [Path.cast_coe, Path.trans_apply]
    split_ifs
    · rfl
    · exact shrinkLeftLoopMap_eq_ends δ hδ a _
  have hr : ((H.evalAt 0).trans (Path.id.map (shrunkLeftCapLoop δ hδ a).continuous)).cast e₀ e₁ =
      q.trans (shrunkLeftCapLoop δ hδ a) := by
    apply Path.ext
    funext t
    rfl
  rw [hl, hr] at h'
  exact conjPath_eq_of_homotopic h'


/-- Given a positive contraction factor `δ` and a level `a`, a path from the upper cap
basepoint identifies the contracted left contour with the inverse of the first upper cap
meridian in path order (X, lines 947–950 and 1028–1039). -/
theorem upperMeridian₁_shrunkLeftCapLoop (δ : I) (hδ : 0 < (δ : ℝ)) (a : I) :
    ∃ q : Path capTwistBase (shrunkLeftCapBase δ hδ a),
      PathGroup.conjPath q (pathClass (shrunkLeftCapLoop δ hδ a)) =
        (pathClass upperMeridian₁)⁻¹ := by
  obtain ⟨q, hq⟩ := shrunkLeftCapLoop_based δ hδ a
  let p := twistBoxIncomingBasing.map (twistBoxLevel 0).continuous
  refine ⟨p.trans q, ?_⟩
  rw [upperCap_meridian₁, inv_inv, PathGroup.conjPath_trans, hq,
    PathGroup.conjPath_pathClass]
  rfl

/-- The horizontal model coordinates of the shrunken cap path, before applying
the moving-plane placement (X l.947–950, l.1034–1035). -/
def shrunkLeftCapCoordinate (δ t : I) : ℂ :=
  leftInnerCenter + (δ : ℝ) • ((twistBoxLeftDiskLoop t : ℂ) - leftInnerCenter)

/-- Shrinking the left contour puts it in a disk of radius at most 9δ/8
about its puncture in the model plane (X l.947–950, l.1034–1035). -/
theorem shrunkLeftCapCoordinate_dist_le (δ t : I) :
    dist (shrunkLeftCapCoordinate δ t) leftInnerCenter ≤ (9 / 8) * (δ : ℝ) := by
  rw [dist_eq_norm, shrunkLeftCapCoordinate, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg δ.property.1, mul_comm (9 / 8 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ δ.property.1
  have hn := (twistBoxDiskLoops_norm_le t).1
  have hp : ‖leftInnerCenter‖ = 1 / 2 := by norm_num
  linarith [norm_sub_le (twistBoxLeftDiskLoop t : ℂ) leftInnerCenter]

/-- Given a positive contraction factor `δ` and an interior level `a`, the contracted cap
path is the image of its horizontal model contour (X, lines 947–950 and 1034–1035). -/
theorem shrunkLeftCapLoop_twistInteriorPlacement (δ : I) (hδ : 0 < (δ : ℝ)) (a : I)
    (ha : (a : ℝ) ∈ Ioo (0 : ℝ) 1) (t : I) :
    (shrunkLeftCapLoop δ hδ a t : AmbientSphere) =
      twistInteriorPlacement ⟨(shrunkLeftCapCoordinate δ t, (a : ℝ)), ha⟩ := by
  change chart (twistBoxPlane _ (shrinkLeftDisk δ 1 (twistBoxLeftDiskLoop t)),
      twistBoxHeight _) = _
  have hs : shrinkLeftDisk δ 1 (twistBoxLeftDiskLoop t) = shrunkLeftCapCoordinate δ t := by
    simp [shrinkLeftDisk, shrunkLeftCapCoordinate, leftDiskShrinkFactor]
  rw [hs]
  apply congrArg chart
  let h : I := ⟨((1 : I) : ℝ) * (a : ℝ), by simpa using a.property.1,
    by simpa using a.property.2⟩
  have he : h = a := Subtype.ext (by simp [h])
  have he' : TwistInterior.time ⟨(shrunkLeftCapCoordinate δ t, (a : ℝ)), ha⟩ = a := rfl
  change (twistBoxPlane h _, (twistBoxHeight h : ℝ)) =
    (twistBoxPlane (TwistInterior.time ⟨(shrunkLeftCapCoordinate δ t, (a : ℝ)), ha⟩)
      (shrunkLeftCapCoordinate δ t), (twistBoxHeight
        (TwistInterior.time ⟨(shrunkLeftCapCoordinate δ t, (a : ℝ)), ha⟩) : ℝ))
  rw [he, he']


private abbrev LeftModelPlane := ↥((range boxModelPuncture)ᶜ)

/-- The angular coordinate in the horizontal plane about the left inner puncture
(X l.947–950, l.1034–1035). -/
def leftPunctureDirection : C(LeftModelPlane, Circle) :=
  (leftInnerCenter.directionFrom univ).comp
    (ContinuousMap.inclusion fun _ hz ↦
      ⟨mem_univ _, fun he ↦ hz ⟨1, (mem_singleton_iff.mp he).symm⟩⟩)

/-- The normalized horizontal difference from the left inner model puncture
(X l.947–950, l.1034–1035). -/
theorem leftPunctureDirection_coe (z : LeftModelPlane) :
    (leftPunctureDirection z : ℂ) =
      ((z : ℂ) - leftInnerCenter) / ‖(z : ℂ) - leftInnerCenter‖ := by
  rw [leftPunctureDirection, ContinuousMap.comp_apply, Complex.coe_directionFrom_apply]
  rfl

private abbrev RightHalfPlane := ↥{z : ℂ | 0 ≤ z.re}

private def rightHalfDirection : C(RightHalfPlane, Circle) :=
  (leftInnerCenter.directionFrom univ).comp
    ⟨fun z ↦ ⟨z.val, mem_univ _, fun he ↦ by
      have hh := z.property
      change 0 ≤ z.val.re at hh
      rw [mem_singleton_iff.mp he] at hh
      norm_num [Complex.div_re] at hh⟩,
      continuous_subtypeVal.subtype_mk _⟩

private def rightHalfPath {x y : LeftModelPlane} (p : Path x y)
    (hx : 0 ≤ (x : ℂ).re) (hy : 0 ≤ (y : ℂ).re) (hp : ∀ t, 0 ≤ (p t : ℂ).re) :
    Path (⟨x.val, hx⟩ : RightHalfPlane) ⟨y.val, hy⟩ where
  toFun t := ⟨(p t).val, hp t⟩
  continuous_toFun := (continuous_subtypeVal.comp p.continuous).subtype_mk _
  source' := Subtype.ext (congrArg (fun w : LeftModelPlane ↦ (w : ℂ)) p.source)
  target' := Subtype.ext (congrArg (fun w : LeftModelPlane ↦ (w : ℂ)) p.target)

private theorem leftPunctureDirection_rightHalf_homotopic {x y : LeftModelPlane}
    (p q : Path x y) (hp : ∀ t, 0 ≤ (p t : ℂ).re) (hq : ∀ t, 0 ≤ (q t : ℂ).re) :
    (p.map leftPunctureDirection.continuous).Homotopic
      (q.map leftPunctureDirection.continuous) := by
  let hx : 0 ≤ (x : ℂ).re := by simpa only [Path.source] using hp 0
  let hy : 0 ≤ (y : ℂ).re := by simpa only [Path.target] using hp 1
  let p' := rightHalfPath p hx hy hp
  let q' := rightHalfPath q hx hy hq
  let : ContractibleSpace RightHalfPlane :=
    (convex_halfSpace_ge Complex.reLm.isLinear 0).contractibleSpace ⟨0, by simp⟩
  let := SimplyConnectedSpace.ofContractible RightHalfPlane
  exact (SimplyConnectedSpace.paths_homotopic p' q').map rightHalfDirection

private theorem leftPunctureDirection_rightArc_re (t : I) :
    0 ≤ ((twistBoxRightHalfCircle.map twistBoxInnerBoundary.continuous) t : ℂ).re := by
  change 0 ≤ (((5 / 8 : ℝ) • Complex.I) *
      (Circle.exp (Real.pi + Real.pi * (t : ℝ)) : ℂ)).re
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le t.property.1)
    (by nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr t.property.2)] :
      Real.pi * (t : ℝ) ≤ Real.pi)
  simp only [Complex.mul_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, mul_one,
    Circle.coe_exp, Complex.exp_mul_I, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.cos_ofReal_im,
    Complex.sin_ofReal_re, zero_add, Real.sin_add, Real.sin_pi, Real.cos_pi]
  linarith

private theorem leftPunctureDirection_diameter_re (t : I) :
    0 ≤ (twistBoxDiameter t : ℂ).re := by
  change 0 ≤ ((((2 * (t : ℝ) - 1) * (5 / 8 : ℝ))) • Complex.I).re
  simp [Complex.real_smul]

private theorem leftPunctureDirection_leftLoop_homotopic :
    (twistBoxLeftDiskLoop.map leftPunctureDirection.continuous).Homotopic
      (twistBoxInnerBoundaryLoop.map leftPunctureDirection.continuous) := by
  unfold twistBoxLeftDiskLoop twistBoxInnerBoundaryLoop
  rw [twistBox_halfCircles, Path.map_trans, Path.map_trans, Path.map_trans]
  exact (Path.Homotopic.refl _).hcomp
    (leftPunctureDirection_rightHalf_homotopic _ _
      leftPunctureDirection_diameter_re leftPunctureDirection_rightArc_re)

private theorem leftPunctureDirection_fullLoop_degree :
    Circle.degree (twistBoxInnerBoundaryLoop.map leftPunctureDirection.continuous) = 1 := by
  let i : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  let γ := (Path.refl i).mul Circle.expLoop
  have hg : Circle.degree γ = 1 := by
    rw [Circle.degree_mul, Circle.degree_refl, Circle.degree_expLoop, zero_add]
  rw [← hg]
  let w (t : I) := (twistBoxInnerBoundaryLoop t : ℂ)
  have hw (t : I) : ‖w t‖ = 5 / 8 := by
    change ‖((5 / 8 : ℝ) • Complex.I) * (Circle.expLoop t : ℂ)‖ = _
    rw [norm_mul, Circle.norm_coe, norm_smul, Complex.norm_I, mul_one, mul_one]
    norm_num
  apply Circle.degree_eq_of_norm_sub_lt _ _ (z := fun t ↦ w t - leftInnerCenter) (w := w)
  · intro t
    exact leftPunctureDirection_coe _
  · intro t
    rw [hw]
    change Complex.I * (Circle.expLoop t : ℂ) =
      (((5 / 8 : ℝ) • Complex.I) * (Circle.expLoop t : ℂ)) / (↑(5 / 8 : ℝ) : ℂ)
    rw [Complex.real_smul]
    push_cast
    ring
  · intro t
    rw [hw, sub_sub_cancel_left, norm_neg]
    norm_num

/-- The left cap semicircle followed by its diameter winds once positively
around the left inner puncture (X l.947–950, l.1034–1035). -/
theorem twistBoxLeftDiskLoop_degree :
    Circle.degree (twistBoxLeftDiskLoop.map leftPunctureDirection.continuous) = 1 :=
  (Circle.degree_eq_of_homotopic leftPunctureDirection_leftLoop_homotopic).trans
    leftPunctureDirection_fullLoop_degree

end ExoticS4.KnotBar.Satellite.FourPlat
