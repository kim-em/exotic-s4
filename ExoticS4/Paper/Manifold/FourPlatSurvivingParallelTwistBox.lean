import ExoticS4.Paper.Manifold.FourPlatSurvivingPreferredParallel
import ExoticS4.Paper.Manifold.FourPlatTwistBox

/-!
# The surviving parallel on strand 2 of the twist box

The positive imaginary displacement in straightened coordinates on strand 2 is
homotopic to the transport of a fixed point in the punctured box plane. The
endpoint tracks retain the basing at both faces of the box (X, lines 947–955
and 1034–1037).
-/

open Set Complex Topology
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat

open private circlePoint innerParameter_sq_lt innerParameter_continuous twistBoxHeight_continuous
  twistBoxPlane_inner circlePoint_strand from ExoticS4.Paper.Manifold.FourPlatTwistBox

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
  exact (by
    nlinarith only [hsq, hparam.1, hparamSq, hradius, sq_nonneg (shiftedCoordinate ε p).im] :
    0 < 2 * ((shiftedCoordinate ε p).re * (shiftedCoordinate ε p).re +
      (shiftedCoordinate ε p).im * (shiftedCoordinate ε p).im) - 1 + innerParameter h / 2)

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

end ExoticS4.KnotBar.Satellite.FourPlat
