import ExoticS4.Paper.Manifold.FourPlatSurvivingPreferredParallel
import ExoticS4.Paper.Manifold.FourPlatPeripheral

/-!
# The surviving parallel on strand 2 of the twist box

The positive imaginary displacement in straightened coordinates on strand 2 is
homotopic to the transport of a fixed point in the punctured box plane. The
endpoint tracks retain the basing at both faces of the box (X, lines 947–955
and 1034–1037).
-/

open Set Complex Topology
open scoped unitInterval
open OAI.AlgebraicTopology.VanKampen (restrictPath)

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat

open private circlePoint innerParameter_sq_lt innerParameter_continuous twistBoxHeight_continuous
  twistBoxPlane_inner circlePoint_strand from ExoticS4.Paper.Manifold.FourPlatTwistBox
open private bottomLevelBase_eq from ExoticS4.Paper.Manifold.FourPlatPeripheral

private theorem innerRadius_sq (h : TwistHeight) :
    innerRadius h ^ 2 = 1 - innerParameter h ^ 2 :=
  Real.sq_sqrt (sub_nonneg.mpr (innerParameter_sq_lt h).le)

private theorem innerRadius_continuous : Continuous innerRadius := by
  unfold innerRadius
  exact Real.continuous_sqrt.comp (continuous_const.sub (innerParameter_continuous.pow 2))

/-- The descending left inner strand, in the original core parameter
(X, lines 947–950 and 1034–1035). -/
def leftInnerBoxParameter : C(I, Circle) where
  toFun t := circlePoint (-innerRadius (twistBoxHeight t)) (innerParameter (twistBoxHeight t))
    (by rw [neg_sq, innerRadius_sq, sub_add_cancel])
  continuous_toFun := by
    unfold circlePoint
    exact (Complex.equivRealProdCLM.symm.continuous.comp
      ((innerRadius_continuous.comp twistBoxHeight_continuous).neg.prodMk
        (innerParameter_continuous.comp twistBoxHeight_continuous))).subtype_mk _

/-- A point on the inner radius of the punctured box plane, on the positive
imaginary side of strand 2 (X, lines 947–950). -/
def leftInnerParallelPoint : ↥((range boxModelPuncture)ᶜ) :=
  ⟨⟨-2 / 5, 3 / 10⟩, by
    rintro ⟨i, hi⟩
    have he := congrArg Complex.im hi
    fin_cases i <;> norm_num [boxModelPuncture] at he⟩

private theorem leftInnerParallelPoint_norm : ‖(leftInnerParallelPoint : ℂ)‖ = 1 / 2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), ← Complex.normSq_eq_norm_sq]
  norm_num [leftInnerParallelPoint, Complex.normSq_apply]

private def shiftedCoordinate (ε : ℝ) (p : I × I) : ℂ :=
  let r := innerRadius (twistBoxHeight p.2)
  ⟨-(1 - (p.1 : ℝ) / 5) * r, (1 - (p.1 : ℝ)) * ε + (p.1 : ℝ) * (3 / 5) * r⟩

private theorem shiftedCoordinate_pos (ε : ℝ) (hε : 0 < ε) (p : I × I) :
    0 < (shiftedCoordinate ε p).im := by
  by_cases ht : (p.1 : ℝ) = 0
  · simpa [shiftedCoordinate, ht] using hε
  · change 0 < (1 - (p.1 : ℝ)) * ε + (p.1 : ℝ) * (3 / 5) *
      innerRadius (twistBoxHeight p.2)
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr p.1.property.2) hε.le)
      (mul_pos (mul_pos (lt_of_le_of_ne p.1.property.1 (Ne.symm ht)) (by norm_num))
        (innerRadius_pos _))

private theorem shiftedCoordinate_height_pos (ε : ℝ) (p : I × I) :
    0 < (straightenCoordinates
      (shiftedCoordinate ε p, innerParameter (twistBoxHeight p.2))).2 := by
  change 0 < 2 * normSq (shiftedCoordinate ε p) - 1 + innerParameter (twistBoxHeight p.2) / 2
  let h := twistBoxHeight p.2
  have hreal : (4 / 5 : ℝ) * innerRadius h ≤ -(shiftedCoordinate ε p).re := by
    change (4 / 5 : ℝ) * innerRadius h ≤ -(-(1 - (p.1 : ℝ) / 5) * innerRadius h)
    nlinarith [mul_nonneg (sub_nonneg.mpr p.1.property.2) (innerRadius_pos h).le]
  have hr : 0 ≤ (4 / 5 : ℝ) * innerRadius h :=
    mul_nonneg (by norm_num) (innerRadius_pos h).le
  have hsq := (sq_le_sq₀ hr (hr.trans hreal)).mpr hreal
  have hparam := innerParameter_bounds h
  have hparamSq := (sq_le_sq₀ ((by norm_num : (0 : ℝ) ≤ 1 / 4).trans hparam.1)
    (by norm_num)).mpr hparam.2
  have hradius := innerRadius_sq h
  rw [normSq_apply]
  change 0 < 2 * ((shiftedCoordinate ε p).re * (shiftedCoordinate ε p).re +
    (shiftedCoordinate ε p).im * (shiftedCoordinate ε p).im) - 1 + innerParameter h / 2
  nlinarith only [hsq, hparam.1, hparamSq, hradius, sq_nonneg (shiftedCoordinate ε p).im]

private theorem shiftedCoordinate_continuous (ε : ℝ) : Continuous (shiftedCoordinate ε) := by
  have hr : Continuous (fun p : I × I ↦ innerRadius (twistBoxHeight p.2)) :=
    innerRadius_continuous.comp (twistBoxHeight_continuous.comp continuous_snd)
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (show Continuous (fun p : I × I ↦
      (-(1 - (p.1 : ℝ) / 5) * innerRadius (twistBoxHeight p.2),
        (1 - (p.1 : ℝ)) * ε + (p.1 : ℝ) * (3 / 5) * innerRadius (twistBoxHeight p.2))) by
      fun_prop)

private def shiftedBoxChart (ε : ℝ) : C(I × I, ℂ × ℝ) :=
  straightenCoordinates.toContinuousMap.comp
    ⟨fun p ↦ (shiftedCoordinate ε p, innerParameter (twistBoxHeight p.2)),
      (shiftedCoordinate_continuous ε).prodMk
        (innerParameter_continuous.comp (twistBoxHeight_continuous.comp continuous_snd))⟩

private theorem shiftedBoxChart_mem (ε : ℝ) (hε : 0 < ε) (p : I × I) :
    shiftedBoxChart ε p ∈ ChartLinkComplement := by
  rintro (⟨z, hz⟩ | ⟨z, hz⟩)
  · rw [← straightenCoordinates_circle z] at hz
    have h := straightenCoordinates.injective hz
    exact (shiftedCoordinate_pos ε hε p).ne' (congrArg (fun q : ℂ × ℝ ↦ q.1.im) h).symm
  · exact (shiftedCoordinate_height_pos ε p).ne' (congrArg Prod.snd hz).symm

private def shiftedBoxSweep (ε : ℝ) (hε : 0 < ε) : C(I × I, LinkComplement) :=
  chartIntoSphereComplement.comp
    ⟨fun p ↦ ⟨shiftedBoxChart ε p, shiftedBoxChart_mem ε hε p⟩,
      (shiftedBoxChart ε).continuous.subtype_mk _⟩

/-- The displacement along strand 2 is homotopic to the box transport of
`leftInnerParallelPoint`. The tracks at parameters `0` and `1` identify the
paths at their two ends (X, lines 947–955 and 1034–1037). -/
def leftInnerParallelBoxHomotopy (ε : ℝ) (hε : 0 < ε)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    ((survivingParallel ε hm).comp leftInnerBoxParameter).Homotopy
      (twistBoxComplement.comp ⟨fun t ↦ (t, leftInnerParallelPoint),
        continuous_id.prodMk continuous_const⟩) where
  toFun := shiftedBoxSweep ε hε
  continuous_toFun := (shiftedBoxSweep ε hε).continuous
  map_zero_left t := by
    apply Subtype.ext
    change chart (shiftedBoxChart ε (0, t)) = (survivingParallel ε hm (leftInnerBoxParameter t)).val
    rw [survivingParallel_apply]
    apply congrArg (chart ∘ straightenCoordinates)
    apply Prod.ext
    · apply Complex.ext <;> simp [shiftedCoordinate]; rfl
    · rfl
  map_one_left t := by
    apply Subtype.ext
    change chart (shiftedBoxChart ε (1, t)) =
      chart (twistBoxPlane t leftInnerParallelPoint, twistBoxHeight t)
    apply congrArg chart
    rw [twistBoxPlane_inner t leftInnerParallelPoint_norm]
    apply Prod.ext
    · change shiftedCoordinate ε (1, t) * (innerPhase (twistBoxHeight t) : ℂ) = _
      rw [Complex.real_smul, ← mul_assoc]
      congr 1
      apply Complex.ext <;> norm_num [shiftedCoordinate, leftInnerParallelPoint, Complex.mul_re,
        Complex.mul_im] <;> ring
    · change 2 * normSq (shiftedCoordinate ε (1, t)) - 1 +
        innerParameter (twistBoxHeight t) / 2 = (twistBoxHeight t : ℝ)
      have hn : normSq (shiftedCoordinate ε (1, t)) = innerRadius (twistBoxHeight t) ^ 2 := by
        norm_num [normSq_apply, shiftedCoordinate]
        ring
      rw [hn]
      simpa only [strand, circlePoint, neg_sq] using congrArg Prod.snd
        (circlePoint_strand (twistBoxHeight t)
          (-innerRadius (twistBoxHeight t)) (innerParameter (twistBoxHeight t))
          (by rw [neg_sq, innerRadius_sq, sub_add_cancel]) (Or.inl rfl))

/-- The actual strand-2 segment and the fixed-point box transport agree after
composing with the two endpoint paths (X, lines 947–955 and 1034–1037). -/
theorem leftInnerParallelBox_transport (ε : ℝ) (hε : 0 < ε)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    let H := leftInnerParallelBoxHomotopy ε hε hm
    ((Path.id.map ((survivingParallel ε hm).comp leftInnerBoxParameter).continuous).trans
      (H.evalAt 1)).Homotopic
      ((H.evalAt 0).trans (twistBoxLevelHomotopy.evalAt leftInnerParallelPoint)) :=
  Path.Homotopic.map_trans_evalAt (leftInnerParallelBoxHomotopy ε hε hm) Path.id

private def modelAccessSegment : Path (twistBoxInnerAnnularBase : ℂ) (leftInnerParallelPoint : ℂ) :=
  Path.segment _ _

private theorem modelAccessSegment_apply (t : I) :
    modelAccessSegment t = (1 - (t : ℝ)) • (twistBoxInnerAnnularBase : ℂ) +
      (t : ℝ) • (leftInnerParallelPoint : ℂ) :=
  AffineMap.lineMap_apply_module _ _ _

private theorem innerAnnularBase_val :
    (twistBoxInnerAnnularBase : ℂ) = (5 / 8 : ℝ) • Complex.I := by
  change ((5 / 8 : ℝ) • Complex.I) * ((1 : Circle) : ℂ) = _
  simp

private theorem modelAccessSegment_mem (t : I) :
    modelAccessSegment t ∈ (range boxModelPuncture)ᶜ := by
  rintro ⟨i, hi⟩
  have him := congrArg Complex.im hi
  have hzero : (boxModelPuncture i).im = 0 := by fin_cases i <;> norm_num [boxModelPuncture]
  rw [hzero, modelAccessSegment_apply, innerAnnularBase_val] at him
  norm_num [Complex.real_smul, Complex.mul_im, leftInnerParallelPoint] at him
  linarith [t.property.2]

private def modelAccess : Path twistBoxInnerAnnularBase leftInnerParallelPoint :=
  restrictPath modelAccessSegment _ modelAccessSegment_mem

private theorem modelAccess_norm (t : I) : ‖(modelAccess t : ℂ)‖ ≤ 5 / 8 := by
  change ‖modelAccessSegment t‖ ≤ (5 / 8 : ℝ)
  rw [modelAccessSegment_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.property.2),
    Real.norm_of_nonneg t.property.1, leftInnerParallelPoint_norm, innerAnnularBase_val]
  norm_num [norm_smul]
  linarith [t.property.1]

private def incomingAccess : Path twistBoxAnnularBase leftInnerParallelPoint :=
  twistBoxIncomingBasing.trans modelAccess

private def outgoingAccess : Path twistBoxAnnularBase leftInnerParallelPoint :=
  twistBoxOutgoingBasing.trans modelAccess

private theorem outgoingAccess_apply (t : I) :
    (outgoingAccess t : ℂ) = twistBoxEndpoint (incomingAccess t : ℂ) := by
  simp only [outgoingAccess, incomingAccess, Path.trans_apply]
  split_ifs
  · exact twistBoxOutgoingBasing_apply _
  · exact (twistBoxEndpoint_fixes _ (Or.inl (modelAccess_norm _))).symm

private def boxReturn : Path twistBoxAnnularBase twistBoxAnnularBase :=
  outgoingAccess.trans incomingAccess.symm

private theorem boxReturn_class :
    pathClass boxReturn =
      (PathGroup.conjPath twistBoxIncomingBasing (pathClass twistBoxInnerBoundaryLoop)) ^ 2 := by
  rw [← map_pow, pow_two, ← pathClass_trans, PathGroup.conjPath_pathClass]
  apply pathClass_eq
  have H := twistBoxOutgoingBasing_homotopic.symm.hcomp (Path.Homotopic.refl modelAccess)
  refine ((H.hcomp (Path.Homotopic.refl incomingAccess.symm)).trans ?_)
  rw [← Path.Homotopic.Quotient.eq]
  simp only [incomingAccess, Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk modelAccess),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

private theorem lowerTwistBoxRead_boxReturn :
    lowerTwistBoxRead (pathClass boxReturn) = upperTwistWord := by
  rw [boxReturn_class, map_pow, twistBoxInnerBoundaryLoop_product, map_mul, map_mul]
  change ((lowerTwistBoxRead (withTwistBoxIncomingBasing twistBoxLeftDiskLoop)) *
    (lowerTwistBoxRead (withTwistBoxIncomingBasing twistBoxRightDiskLoop))) ^ 2 = upperTwistWord
  rw [lowerTwistBoxRead_middle.1, lowerTwistBoxRead_middle.2]
  simp only [upperTwistWord, pow_two]
  group

private theorem incomingAtBottom_eq :
    twistBoxStraightBottom leftInnerParallelPoint = twistBoxLevel 1 leftInnerParallelPoint := by
  apply Subtype.ext
  rw [twistBoxStraightBottom_apply]
  change chart (twistBoxRadial (twistBoxHeight 1) leftInnerParallelPoint, 3 / 4) =
    chart (twistBoxPlane 1 leftInnerParallelPoint, (twistBoxHeight 1 : ℝ))
  rw [twistBoxPlane_bottom,
    twistBoxEndpoint_fixes _ (Or.inl (by rw [leftInnerParallelPoint_norm]; norm_num))]
  norm_num [twistBoxHeight]

private theorem outgoingAtBottom :
    (incomingAccess.map (twistBoxLevel 1).continuous).cast
        bottomLevelBase_eq incomingAtBottom_eq =
      outgoingAccess.map twistBoxStraightBottom.continuous := by
  apply Path.ext
  funext t
  apply Subtype.ext
  change chart (twistBoxPlane 1 (incomingAccess t), (twistBoxHeight 1 : ℝ)) =
    (twistBoxStraightBottom (outgoingAccess t)).val
  rw [twistBoxStraightBottom_apply]
  rw [twistBoxPlane_bottom, outgoingAccess_apply]
  norm_num [twistBoxHeight]

private theorem movingAccess :
    Path.Homotopic ((incomingAccess.map (twistBoxLevel 0).continuous).trans
      ((twistBoxLevelHomotopy.evalAt leftInnerParallelPoint).cast rfl incomingAtBottom_eq))
      (peripheralBoxTrack.trans (outgoingAccess.map twistBoxStraightBottom.continuous)) := by
  have h := (Path.Homotopic.map_trans_evalAt twistBoxLevelHomotopy incomingAccess).pathCast
    rfl incomingAtBottom_eq
  rw [Path.cast_trans _ _ _ rfl, Path.cast_trans _ _ _ bottomLevelBase_eq,
    Path.cast_rfl_rfl, outgoingAtBottom] at h
  exact h

/-- The upper annular access to the shifted parallel on strand 2, through the
positive imaginary part of the punctured slice (X, lines 947–950 and 1034–1035). -/
def leftInnerParallelTopAccess (ε : ℝ) (hε : 0 < ε)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    Path capTwistBase (survivingParallel ε hm (leftInnerBoxParameter 0)) :=
  (incomingAccess.map (twistBoxLevel 0).continuous).trans
    ((leftInnerParallelBoxHomotopy ε hε hm).evalAt 0).symm

/-- The straight lower annular access to the same parallel on strand 2,
with the endpoint track of the shift retained (X, lines 947–950 and 1034–1035). -/
def leftInnerParallelBottomAccess (ε : ℝ) (hε : 0 < ε)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    Path (twistBoxStraightBottom twistBoxAnnularBase)
      (survivingParallel ε hm (leftInnerBoxParameter 1)) :=
  (incomingAccess.map twistBoxStraightBottom.continuous).trans
    (((leftInnerParallelBoxHomotopy ε hε hm).evalAt 1).cast rfl incomingAtBottom_eq).symm

private theorem basedParallelBox_transport (ε : ℝ) (hε : 0 < ε)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    (((leftInnerParallelTopAccess ε hε hm).trans
      (Path.id.map ((survivingParallel ε hm).comp leftInnerBoxParameter).continuous)).trans
      (leftInnerParallelBottomAccess ε hε hm).symm).Homotopic
      (peripheralBoxTrack.trans (boxReturn.map twistBoxStraightBottom.continuous)) := by
  let H := leftInnerParallelBoxHomotopy ε hε hm
  let P := Path.id.map ((survivingParallel ε hm).comp leftInnerBoxParameter).continuous
  have ht := (leftInnerParallelBox_transport ε hε hm).pathCast rfl incomingAtBottom_eq
  change (P.trans ((H.evalAt 1).cast rfl incomingAtBottom_eq)).Homotopic
    ((H.evalAt 0).trans
      ((twistBoxLevelHomotopy.evalAt leftInnerParallelPoint).cast rfl incomingAtBottom_eq)) at ht
  have ha := movingAccess
  rw [← Path.Homotopic.Quotient.eq] at ht ha ⊢
  simp only [Path.Homotopic.Quotient.mk_trans] at ht ha
  unfold leftInnerParallelTopAccess leftInnerParallelBottomAccess boxReturn
  simp only [Path.map_trans, Path.map_symm, Path.trans_symm, Path.symm_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  let top := Path.Homotopic.Quotient.mk (incomingAccess.map (twistBoxLevel 0).continuous)
  let bottom := Path.Homotopic.Quotient.mk (incomingAccess.map twistBoxStraightBottom.continuous)
  let shiftTop : Path.Homotopic.Quotient (survivingParallel ε hm (leftInnerBoxParameter 0))
      (twistBoxLevel 0 leftInnerParallelPoint) :=
    Path.Homotopic.Quotient.mk (H.evalAt 0)
  let shiftBottom := Path.Homotopic.Quotient.mk ((H.evalAt 1).cast rfl incomingAtBottom_eq)
  let box := Path.Homotopic.Quotient.mk
    ((twistBoxLevelHomotopy.evalAt leftInnerParallelPoint).cast rfl incomingAtBottom_eq)
  let outer := Path.Homotopic.Quotient.mk peripheralBoxTrack
  let outgoing := Path.Homotopic.Quotient.mk (outgoingAccess.map twistBoxStraightBottom.continuous)
  change (top.trans shiftTop.symm).trans
    ((Path.Homotopic.Quotient.mk P).trans (shiftBottom.trans bottom.symm)) =
      outer.trans (outgoing.trans bottom.symm)
  change (Path.Homotopic.Quotient.mk P).trans shiftBottom = shiftTop.trans box at ht
  change top.trans box = outer.trans outgoing at ha
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk P), ht,
    Path.Homotopic.Quotient.trans_assoc top,
    ← Path.Homotopic.Quotient.trans_assoc shiftTop.symm,
    ← Path.Homotopic.Quotient.trans_assoc shiftTop.symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
    ← Path.Homotopic.Quotient.trans_assoc top, ha, Path.Homotopic.Quotient.trans_assoc]

/-- Descending the physical shifted parallel on strand 2 with the straight annular
accesses at the two faces contributes the positive twist word `d = (u⁻¹ v)²`.
The return to the upper basepoint uses the reverse of `peripheralBoxTrack`
(X, lines 947–955 and 1034–1037). -/
theorem leftInnerParallelBox_word (ε : ℝ) (hε : 0 < ε)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    pathClass ((((leftInnerParallelTopAccess ε hε hm).trans
      (Path.id.map ((survivingParallel ε hm).comp leftInnerBoxParameter).continuous)).trans
      (leftInnerParallelBottomAccess ε hε hm).symm).trans peripheralBoxTrack.symm) =
      upperTwistWord := by
  rw [pathClass_eq ((basedParallelBox_transport ε hε hm).hcomp
    (Path.Homotopic.refl peripheralBoxTrack.symm)), ← PathGroup.conjPath_pathClass,
    ← PathGroup.map_pathClass]
  exact lowerTwistBoxRead_boxReturn

end ExoticS4.KnotBar.Satellite.FourPlat
