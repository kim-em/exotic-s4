import ExoticS4.Paper.Manifold.PolygonCircleTranslation
import TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# Phase correction on the interfaces of polygon 3

The fiberwise shears on the two ends of each interface become monomials in
corrected torus phases. The corrections have disjoint supports in the
logarithmic modulus ratio, as prescribed by the end isotopies of
X l.702–706.
-/

set_option autoImplicit false

noncomputable section

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.PolygonThree

open PolygonCap PantsShear BarPantsCollar

attribute [local instance] finrank_real_complex_fact'

private theorem one_add_mul_ne_zero {r : ℝ} (hr : |r| < 1) (u : Circle) :
    1 + (r : ℂ) * ↑u ≠ 0 := by
  intro h
  have he : (r : ℂ) * ↑u = -1 := eq_neg_of_add_eq_zero_right h
  have hn := congrArg norm he
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one,
    norm_neg, norm_one] at hn
  exact hr.ne hn

private def unitResidual (r : ℝ) (hr : |r| < 1) (u : Circle) : Circle :=
  circlePhase (1 + (r : ℂ) * ↑u) (one_add_mul_ne_zero hr u)

private theorem unitResidual_smooth
    {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H P]
    [IsManifold I ∞ P]
    {r : P → ℝ} {u : P → Circle}
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r) (hu : ContMDiff I (𝓡 1) ∞ u)
    (hb : ∀ x, |r x| < 1) :
    ContMDiff I (𝓡 1) ∞ (fun x ↦ unitResidual (r x) (hb x) (u x)) := by
  let f (x : P) : ℂ := 1 + (r x : ℂ) * (u x : ℂ)
  have hcoe : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x ↦ (u x : ℂ)) :=
    contMDiff_coe_sphere.comp hu
  have hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f :=
    contMDiff_const.add ((Complex.ofRealCLM.contDiff.contMDiff.comp hr).mul hcoe)
  apply ContMDiff.codRestrict_sphere
  exact contDiffOn_phase.contMDiffOn.comp_contMDiff hf
    (fun x ↦ one_add_mul_ne_zero (hb x) (u x))

/-- The outward logarithmic depths of the truncated interfaces (X Figure 3). -/
def outwardDepth : Opens ℝ := ⟨Ioi 4, isOpen_Ioi⟩

/-- The logarithmic depth and logarithmic modulus ratio of a slot. -/
abbrev SlotDepths := outwardDepth × ℝ

private abbrev depthModel := ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
private abbrev torusModel := ModelWithCorners.prod (𝓡 1) (𝓡 1)
private abbrev phaseModel := ModelWithCorners.prod depthModel torusModel
private abbrev circlePhaseModel := ModelWithCorners.prod depthModel (𝓡 1)

private theorem depth_exp_gt_eight (s : outwardDepth) : 8 < Real.exp s.val :=
  eight_lt_exp ((by norm_num : (3 : ℝ) < 4).trans s.property)

private def innerCoefficient (p : SlotDepths) : ℝ :=
  Real.smoothTransition p.2 * Real.exp (-p.1.val)

private theorem innerCoefficient_bounds (p : SlotDepths) :
    0 ≤ innerCoefficient p ∧ innerCoefficient p < 1 := by
  have h := Real.exp_lt_one_iff.mpr (show -p.1.val < 0 from by
    have hs : (4 : ℝ) < p.1.val := p.1.property
    linarith)
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.exp_pos _).le,
    (mul_le_of_le_one_left (Real.exp_pos _).le (Real.smoothTransition.le_one _)).trans_lt h⟩

private theorem innerCoefficient_smooth : ContMDiff depthModel 𝓘(ℝ, ℝ) ∞ innerCoefficient :=
  (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_snd).mul
    (Real.contDiff_exp.contMDiff.comp (contMDiff_subtypeVal.comp contMDiff_fst).neg)

private def seamFourCoefficient (p : SlotDepths) : ℝ :=
  (Real.smoothTransition p.2 - 1) / (Real.exp p.1.val - 2)

private theorem seamFourCoefficient_abs_lt_one (p : SlotDepths) :
    |seamFourCoefficient p| < 1 := by
  have hp := depth_exp_gt_eight p.1
  rw [seamFourCoefficient, abs_div, abs_of_pos (by linarith : 0 < Real.exp p.1.val - 2),
    abs_of_nonpos (sub_nonpos.mpr (Real.smoothTransition.le_one _)),
    div_lt_one (by linarith : 0 < Real.exp p.1.val - 2)]
  linarith [Real.smoothTransition.nonneg p.2]

private theorem seamFourCoefficient_smooth :
    ContMDiff depthModel 𝓘(ℝ, ℝ) ∞ seamFourCoefficient := by
  apply ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_snd).sub contMDiff_const).div₀
    ((Real.contDiff_exp.contMDiff.comp (contMDiff_subtypeVal.comp contMDiff_fst)).sub
      contMDiff_const)
  intro p
  change Real.exp p.1.val - 2 ≠ 0
  linarith [depth_exp_gt_eight p.1]

private def secondPhaseShear (f : SlotDepths × Circle → Circle)
    (hf : ContMDiff circlePhaseModel (𝓡 1) ∞ f) :
    (SlotDepths × Torus) ≃ₘ⟮phaseModel, phaseModel⟯ (SlotDepths × Torus) where
  toFun p := (p.1, p.2.1, p.2.2 * f (p.1, p.2.1))
  invFun p := (p.1, p.2.1, p.2.2 * (f (p.1, p.2.1))⁻¹)
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun :=
    contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
      ((contMDiff_snd.comp contMDiff_snd).mul
        (hf.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)))))
  contMDiff_invFun :=
    contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
      ((contMDiff_snd.comp contMDiff_snd).mul
        ((hf.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).inv)))

private def firstPhaseShear (f : SlotDepths × Circle → Circle)
    (hf : ContMDiff circlePhaseModel (𝓡 1) ∞ f) :
    (SlotDepths × Torus) ≃ₘ⟮phaseModel, phaseModel⟯ (SlotDepths × Torus) where
  toFun p := (p.1, p.2.1 * f (p.1, p.2.2), p.2.2)
  invFun p := (p.1, p.2.1 * (f (p.1, p.2.2))⁻¹, p.2.2)
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun :=
    contMDiff_fst.prodMk (((contMDiff_fst.comp contMDiff_snd).mul
      (hf.comp (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)))).prodMk
      (contMDiff_snd.comp contMDiff_snd))
  contMDiff_invFun :=
    contMDiff_fst.prodMk (((contMDiff_fst.comp contMDiff_snd).mul
      ((hf.comp (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))).inv)).prodMk
      (contMDiff_snd.comp contMDiff_snd))

private def seamFourCorrection (d : ℤ) (p : SlotDepths × Circle) : Circle :=
  unitResidual (seamFourCoefficient p.1) (seamFourCoefficient_abs_lt_one p.1) (p.2⁻¹) ^ (-d)

private theorem seamFourCorrection_smooth (d : ℤ) :
    ContMDiff circlePhaseModel (𝓡 1) ∞ (seamFourCorrection d) :=
  (TauCeti.contMDiff_zpow_sphere (-d)).comp
    (unitResidual_smooth (seamFourCoefficient_smooth.comp contMDiff_fst)
      contMDiff_snd.inv (fun p ↦ seamFourCoefficient_abs_lt_one p.1))

private def seamTwoZeroCorrection (b : ℤ) (p : SlotDepths × Circle) : Circle :=
  unitResidual (-innerCoefficient p.1) (by
    rw [abs_neg, abs_of_nonneg (innerCoefficient_bounds p.1).1]
    exact (innerCoefficient_bounds p.1).2) p.2 ^ b

private theorem seamTwoZeroCorrection_smooth (b : ℤ) :
    ContMDiff circlePhaseModel (𝓡 1) ∞ (seamTwoZeroCorrection b) :=
  (TauCeti.contMDiff_zpow_sphere b).comp
    (unitResidual_smooth ((innerCoefficient_smooth.comp contMDiff_fst).neg)
      contMDiff_snd (fun p ↦ by
        change |-innerCoefficient p.1| < 1
        rw [abs_neg, abs_of_nonneg (innerCoefficient_bounds p.1).1]
        exact (innerCoefficient_bounds p.1).2))

/-- The phase change on 2|4 preserves both logarithmic moduli and is
jointly smooth with smooth inverse. On each attaching overlap only the
appropriate circle shear acts (X l.702–706). -/
def slotTwoFourPhaseDiffeomorph (b d : ℤ) :
    (SlotDepths × Torus) ≃ₘ⟮phaseModel, phaseModel⟯ (SlotDepths × Torus) :=
  (secondPhaseShear (seamFourCorrection d) (seamFourCorrection_smooth d)).trans
    (firstPhaseShear (seamTwoZeroCorrection b) (seamTwoZeroCorrection_smooth b))

@[simp] theorem slotTwoFourPhaseDiffeomorph_depths (b d : ℤ) (p : SlotDepths × Torus) :
    (slotTwoFourPhaseDiffeomorph b d p).1 = p.1 := rfl

private theorem seamFourCorrection_of_one_le (d : ℤ) (s : outwardDepth)
    {v : ℝ} (hv : 1 ≤ v) (u : Circle) : seamFourCorrection d ((s, v), u) = 1 := by
  unfold seamFourCorrection
  have hz : seamFourCoefficient (s, v) = 0 := by
    simp [seamFourCoefficient, Real.smoothTransition.one_of_one_le hv]
  have he : unitResidual (seamFourCoefficient (s, v)) (seamFourCoefficient_abs_lt_one _)
      (u⁻¹) = 1 := by
    apply Circle.ext
    simp [unitResidual, circlePhase, phase, hz]
  change unitResidual (seamFourCoefficient (s, v)) (seamFourCoefficient_abs_lt_one _)
    (u⁻¹) ^ (-d) = 1
  rw [he, one_zpow]

private theorem seamTwoZeroCorrection_of_nonpos (b : ℤ) (s : outwardDepth)
    {v : ℝ} (hv : v ≤ 0) (u : Circle) : seamTwoZeroCorrection b ((s, v), u) = 1 := by
  unfold seamTwoZeroCorrection
  have hz : -innerCoefficient (s, v) = 0 := by
    simp [innerCoefficient, Real.smoothTransition.zero_of_nonpos hv]
  have he : unitResidual (-innerCoefficient (s, v)) (by
      rw [hz]; norm_num) u = 1 := by
    apply Circle.ext
    simp [unitResidual, circlePhase, phase, hz]
  exact (congrArg (fun x : Circle ↦ x ^ b) he).trans (one_zpow b)

private theorem slotTwoFourPhaseDiffeomorph_of_nonpos (b d : ℤ) (s : outwardDepth)
    {v : ℝ} (hv : v ≤ 0) (u : Torus) :
    (slotTwoFourPhaseDiffeomorph b d ((s, v), u)).2 =
      (u.1, u.2 * seamFourCorrection d ((s, v), u.1)) := by
  change (u.1 * seamTwoZeroCorrection b ((s, v), u.2 * seamFourCorrection d ((s, v), u.1)),
    u.2 * seamFourCorrection d ((s, v), u.1)) = _
  rw [seamTwoZeroCorrection_of_nonpos _ _ hv, mul_one]

private theorem slotTwoFourPhaseDiffeomorph_of_one_le (b d : ℤ) (s : outwardDepth)
    {v : ℝ} (hv : 1 ≤ v) (u : Torus) :
    (slotTwoFourPhaseDiffeomorph b d ((s, v), u)).2 =
      (u.1 * seamTwoZeroCorrection b ((s, v), u.2), u.2) := by
  change (u.1 * seamTwoZeroCorrection b ((s, v), u.2 * seamFourCorrection d ((s, v), u.1)),
    u.2 * seamFourCorrection d ((s, v), u.1)) = _
  rw [seamFourCorrection_of_one_le _ _ hv, mul_one]

/-- On the 2|4 overlap with bar 12, the true attaching shear in the
corrected phases is the puncture monomial times its constant rotation
(X l.633–648 and Figure 3). -/
theorem slotTwoFourPhase_seamTwo (a b d : ℤ) (s : outwardDepth) (u : Torus)
    {t : ℝ} (ht : t ≤ 1) {p : Domain}
    (he : truncatedSlotTwoFourPoint u s.val s.property t = seamTwoCollar p) :
    let v := truncationLogRatio u s.val s.property t
    let w := (slotTwoFourPhaseDiffeomorph b d ((s, v), u)).2
    (shear a b p).1 = w.1 * w.2 ^ a * (-1 : Circle) ^ b ∧
      (p.2.1 : ℂ) = (Real.exp (-s.val) : ℂ) * ↑w.2 := by
  obtain ⟨h₁, h₂, _, hv⟩ := truncatedSlotTwoFourPoint_seamTwo_coordinates u _ s.property ht he
  have hp : (p.2.1 : ℂ) = (Real.exp (-s.val) : ℂ) * ↑u.2 := congrArg Subtype.val h₂
  dsimp only
  rw [slotTwoFourPhaseDiffeomorph_of_one_le _ _ _ hv.le]
  refine ⟨?_, hp⟩
  apply Circle.ext
  change (p.1 : ℂ) * PantsShear.multiplier a b p.2.1 =
    (u.1 : ℂ) * ↑(seamTwoZeroCorrection b ((s, truncationLogRatio u s.val s.property t), u.2)) *
      (u.2 : ℂ) ^ a * (-1 : ℂ) ^ b
  rw [h₁, hp, multiplier_at_zero_leg a b u.2 (Real.exp_pos _)]
  simp only [seamTwoZeroCorrection, innerCoefficient, Real.smoothTransition.one_of_one_le hv.le,
    one_mul, unitResidual, circlePhase, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
  ac_rfl

/-- On the 2|4 overlap with bar 45, the actual reversed attaching collar
uses the corrected external monomial and the unreversed pants phase
(X l.633–648 and Figure 3). -/
theorem slotTwoFourPhase_seamFour (b c d : ℤ) (s : outwardDepth) (u : Torus)
    {t : ℝ} (ht : 0 ≤ t) {p : Domain}
    (he : truncatedSlotTwoFourPoint u s.val s.property t = seamFourCollar p) :
    let v := truncationLogRatio u s.val s.property t
    let w := (slotTwoFourPhaseDiffeomorph b d ((s, v), u)).2
    (shear c d (barFortyFiveReverse p)).1 = w.2⁻¹ * w.1 ^ (c + d) ∧
      ((barFortyFiveReverse p).2.1 : ℂ) = ((Real.exp s.val - 2 : ℝ) : ℂ) * ↑w.1 := by
  obtain ⟨h₁, h₂, _, hv⟩ := truncatedSlotTwoFourPoint_seamFour_coordinates u _ s.property ht he
  have hp : (p.2.1 : ℂ) = ((Real.exp s.val - 2 : ℝ) : ℂ) * ↑(u.1⁻¹) :=
    congrArg Subtype.val h₂
  have hz : ((barFortyFiveReverse p).2.1 : ℂ) = ((Real.exp s.val - 2 : ℝ) : ℂ) * ↑u.1 := by
    change star (p.2.1 : ℂ) = _
    rw [hp, star_mul, Complex.star_def, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj, inv_inv]
    exact mul_comm _ _
  dsimp only
  rw [slotTwoFourPhaseDiffeomorph_of_nonpos _ _ _ hv.le]
  refine ⟨?_, hz⟩
  have hr : 0 < Real.exp s.val - 2 := by linarith [depth_exp_gt_eight s]
  apply Circle.ext
  change ((p.1⁻¹ : Circle) : ℂ) * PantsShear.multiplier c d (barFortyFiveReverse p).2.1 = _
  rw [h₁, hz, multiplier_at_external_leg c d u.1 hr]
  have hg : (seamFourCorrection d ((s, truncationLogRatio u s.val s.property t), u.1) : ℂ) =
      phase (1 - ((1 / (Real.exp s.val - 2) : ℝ) : ℂ) * (u.1 : ℂ)⁻¹) ^ (-d) := by
    unfold seamFourCorrection
    rw [Circle.coe_zpow]
    congr 1
    simp [unitResidual, circlePhase, seamFourCoefficient,
      Real.smoothTransition.zero_of_nonpos hv.le, sub_eq_add_neg, div_eq_mul_inv]
  simp only [Circle.coe_inv, Circle.coe_mul, Circle.coe_zpow, mul_inv, hg, zpow_neg, inv_inv]
  ring

private theorem loopCorrection_smooth (b : ℤ) :
    ContMDiff circlePhaseModel (𝓡 1) ∞
      (fun p : SlotDepths × Circle ↦ (rowThreePhaseCorrection b (1 - p.1.2) (1, 1)).1) := by
  have hv : ContMDiff circlePhaseModel 𝓘(ℝ, ℝ) ∞ (fun p : SlotDepths × Circle ↦ 1 - p.1.2) :=
    contMDiff_const.sub (contMDiff_snd.comp contMDiff_fst)
  have h : ContDiff ℝ ∞ (fun t : ℝ ↦ -((b + 1 : ℤ) : ℝ) * Real.pi * Real.smoothTransition t) :=
    contDiff_const.mul Real.smoothTransition.contDiff
  change ContMDiff circlePhaseModel (𝓡 1) ∞
    (fun p : SlotDepths × Circle ↦ Circle.exp
      (-((b + 1 : ℤ) : ℝ) * Real.pi * Real.smoothTransition (1 - p.1.2)) * 1)
  simp only [mul_one]
  exact contMDiff_circleExp.comp (h.contMDiff.comp hv)

/-- Place the inverse row-3 return rotation on 2|4. This preserves the
radial and transverse coordinates, and completes the rotation before
reaching either bar overlap (X l.702–706). -/
def slotTwoFourReturnDiffeomorph (b d : ℤ) :
    (SlotDepths × Torus) ≃ₘ⟮phaseModel, phaseModel⟯ (SlotDepths × Torus) :=
  (slotTwoFourPhaseDiffeomorph b d).trans
    (firstPhaseShear (fun p ↦ (rowThreePhaseCorrection b (1 - p.1.2) (1, 1)).1)
      (loopCorrection_smooth b))

@[simp] theorem slotTwoFourReturnDiffeomorph_depths (b d : ℤ) (p : SlotDepths × Torus) :
    (slotTwoFourReturnDiffeomorph b d p).1 = p.1 := rfl

/-- The seam-2 overlap of 2|4 has the same phase after placing the inverse
return rotation, since its logarithmic ratio is greater than one
(X l.702–706 and Figure 3). -/
theorem slotTwoFourReturnDiffeomorph_of_one_le (b d : ℤ) (s : outwardDepth)
    {v : ℝ} (hv : 1 ≤ v) (u : Torus) :
    slotTwoFourReturnDiffeomorph b d ((s, v), u) =
      slotTwoFourPhaseDiffeomorph b d ((s, v), u) := by
  let w := (slotTwoFourPhaseDiffeomorph b d ((s, v), u)).2
  change ((s, v), w.1 * (rowThreePhaseCorrection b (1 - v) (1, 1)).1, w.2) = ((s, v), w)
  rw [rowThreePhaseCorrection_of_nonpos b (sub_nonpos.mpr hv), mul_one]

/-- On the seam-4 side of 2|4, the cumulative row-3 return is cancelled
pointwise, including its translation (X l.702–706 and Figure 3). -/
theorem slotTwoFourReturnDiffeomorph_of_nonpos (b d : ℤ) (s : outwardDepth)
    {v : ℝ} (hv : v ≤ 0) (u : Torus) :
    let w := (slotTwoFourReturnDiffeomorph b d ((s, v), u)).2
    normalizedExternalMatch (normalizedSelfMatch b w) =
      (slotTwoFourPhaseDiffeomorph b d ((s, v), u)).2 := by
  let w := (slotTwoFourPhaseDiffeomorph b d ((s, v), u)).2
  change normalizedExternalMatch (normalizedSelfMatch b
    (w.1 * (rowThreePhaseCorrection b (1 - v) (1, 1)).1, w.2)) = w
  let R := normalizedExternalMatch ∘ normalizedSelfMatch b
  have hcomm (p : Torus) : R (rowThreePhaseCorrection b (1 - v) p) =
      rowThreePhaseCorrection b (1 - v) (R p) := by
    simp only [R, Function.comp_apply, normalizedRowThree_return, rowThreePhaseCorrection]
    exact Prod.ext (by ac_rfl) rfl
  have he : (w.1 * (rowThreePhaseCorrection b (1 - v) (1, 1)).1, w.2) =
      rowThreePhaseCorrection b (1 - v) w := by
    simp [rowThreePhaseCorrection, mul_comm]
  rw [he]
  exact (hcomm w).trans (rowThreePhaseCorrection_of_one_le b (by linarith) w)

private def seamFiveShift (p : SlotDepths) : circleTranslationInterval :=
  ⟨(1 - Real.smoothTransition p.2) * (2 * Real.exp (-p.1.val)), by
    have hs := depth_exp_gt_eight p.1
    have hp : 0 < 2 * Real.exp (-p.1.val) := by positivity
    have h₀ : 0 ≤ 1 - Real.smoothTransition p.2 := sub_nonneg.mpr (Real.smoothTransition.le_one _)
    have h₁ : 1 - Real.smoothTransition p.2 ≤ 1 := by
      linarith [Real.smoothTransition.nonneg p.2]
    refine ⟨by linarith [mul_nonneg h₀ hp.le], (mul_le_of_le_one_left hp.le h₁).trans_lt ?_⟩
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith⟩

private theorem seamFiveShift_smooth : ContMDiff depthModel 𝓘(ℝ, ℝ) ∞ seamFiveShift := by
  intro p
  apply (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
    (U := circleTranslationInterval) _ univ _).mp
  have hr := Real.smoothTransition.contDiff.contMDiff.comp
    (contMDiff_snd : ContMDiff depthModel 𝓘(ℝ, ℝ) ∞ (Prod.snd : SlotDepths → ℝ))
  have hs := Real.contDiff_exp.contMDiff.comp
    ((contMDiff_subtypeVal.comp contMDiff_fst : ContMDiff depthModel 𝓘(ℝ, ℝ) ∞
      (fun p : SlotDepths ↦ p.1.val)).neg)
  exact ((contMDiff_const.sub hr).mul (contMDiff_const.mul hs)) p

private def seamFiveBaseShift : (SlotDepths × Torus) ≃ₘ⟮phaseModel, phaseModel⟯
    (SlotDepths × Torus) where
  toFun p := (p.1, (translatedCircleDiffeomorph (seamFiveShift p.1, p.2.1)).2, p.2.2)
  invFun p := (p.1, (translatedCircleDiffeomorph.symm (seamFiveShift p.1, p.2.1)).2, p.2.2)
  left_inv p := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    exact congrArg Prod.snd
      (translatedCircleDiffeomorph.symm_apply_apply (seamFiveShift p.1, p.2.1))
  right_inv p := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    exact congrArg Prod.snd
      (translatedCircleDiffeomorph.apply_symm_apply (seamFiveShift p.1, p.2.1))
  contMDiff_toFun := contMDiff_fst.prodMk
    ((contMDiff_snd.comp (translatedCircleDiffeomorph.contMDiff.comp
      ((seamFiveShift_smooth.comp contMDiff_fst).prodMk (contMDiff_fst.comp contMDiff_snd)))).prodMk
      (contMDiff_snd.comp contMDiff_snd))
  contMDiff_invFun := contMDiff_fst.prodMk
    ((contMDiff_snd.comp (translatedCircleDiffeomorph.symm.contMDiff.comp
      ((seamFiveShift_smooth.comp contMDiff_fst).prodMk (contMDiff_fst.comp contMDiff_snd)))).prodMk
      (contMDiff_snd.comp contMDiff_snd))

private def seamFiveTranslatedFiber (s : outwardDepth) (u : Circle) : ℂ :=
  2 - (Real.exp s.val : ℂ) * ↑(u⁻¹)

private theorem seamFiveTranslatedFiber_norm (s : outwardDepth) (u : Circle) :
    Real.exp s.val - 2 ≤ ‖seamFiveTranslatedFiber s u‖ := by
  have h := norm_sub_norm_le ((Real.exp s.val : ℂ) * ↑(u⁻¹)) (2 : ℂ)
  rw [← norm_sub_rev] at h
  simpa only [seamFiveTranslatedFiber, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Circle.norm_coe, mul_one, Complex.norm_ofNat] using h

private theorem seamFiveTranslatedFiber_norm_gt (s : outwardDepth) (u : Circle) :
    2 < ‖seamFiveTranslatedFiber s u‖ := by
  linarith [seamFiveTranslatedFiber_norm s u, depth_exp_gt_eight s]

private def seamFiveBase (s : outwardDepth) (u : Circle) : ℂ :=
  outerFiberInv (seamFiveTranslatedFiber s u)

private theorem seamFiveBase_norm_gt (s : outwardDepth) (u : Circle) :
    1 < ‖seamFiveBase s u‖ := by
  rw [seamFiveBase, norm_outerFiberInv (seamFiveTranslatedFiber_norm_gt s u)]
  linarith [seamFiveTranslatedFiber_norm s u, depth_exp_gt_eight s]

private theorem seamFiveBase_smooth :
    ContMDiff circlePhaseModel 𝓘(ℝ, ℂ) ∞
      (fun p : SlotDepths × Circle ↦ seamFiveBase p.1.1 p.2) := by
  have hdepth : ContMDiff circlePhaseModel 𝓘(ℝ, ℝ) ∞
      (fun p : SlotDepths × Circle ↦ p.1.1.val) :=
    contMDiff_subtypeVal.comp (contMDiff_fst.comp contMDiff_fst)
  have hi : ContMDiff circlePhaseModel (𝓡 1) ∞ (fun p : SlotDepths × Circle ↦ p.2⁻¹) :=
    contMDiff_snd.inv
  have hc : ContMDiff circlePhaseModel 𝓘(ℝ, ℂ) ∞
      (fun p : SlotDepths × Circle ↦ ((p.2⁻¹ : Circle) : ℂ)) :=
    contMDiff_coe_sphere.comp hi
  have hf : ContMDiff circlePhaseModel 𝓘(ℝ, ℂ) ∞
      (fun p : SlotDepths × Circle ↦ seamFiveTranslatedFiber p.1.1 p.2) :=
    contMDiff_const.sub ((Complex.ofRealCLM.contDiff.contMDiff.comp
      (Real.contDiff_exp.contMDiff.comp hdepth)).mul hc)
  intro p
  let z := seamFiveTranslatedFiber p.1.1 p.2
  have hz : z ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 2).trans
    (seamFiveTranslatedFiber_norm_gt p.1.1 p.2))
  have hnorm : ContDiffAt ℝ ∞ (norm : ℂ → ℝ) z := contDiffAt_id.norm ℝ hz
  have hcoeff : ContDiffAt ℝ ∞ (fun w : ℂ ↦ 1 - 2 / ‖w‖) z :=
    contDiffAt_const.sub (contDiffAt_const.div hnorm (norm_ne_zero_iff.mpr hz))
  have hinv : ContDiffAt ℝ ∞ outerFiberInv z :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp z hcoeff).mul contDiffAt_id
  exact hinv.contMDiffAt.comp p (hf p)

private def seamFiveResidual (p : SlotDepths × Circle) : ℂ :=
  1 - ((1 - Real.smoothTransition p.1.2 : ℝ) : ℂ) / seamFiveBase p.1.1 p.2

private theorem seamFiveResidual_ne_zero (p : SlotDepths × Circle) :
    seamFiveResidual p ≠ 0 := by
  intro he
  have hn := congrArg norm (sub_eq_zero.mp he)
  have h₀ : 0 ≤ 1 - Real.smoothTransition p.1.2 := sub_nonneg.mpr (Real.smoothTransition.le_one _)
  rw [norm_one, norm_div, Complex.norm_real, Real.norm_of_nonneg h₀] at hn
  have hlt : (1 - Real.smoothTransition p.1.2) / ‖seamFiveBase p.1.1 p.2‖ < 1 := by
    rw [div_lt_one ((by norm_num : (0 : ℝ) < 1).trans (seamFiveBase_norm_gt p.1.1 p.2))]
    linarith [Real.smoothTransition.nonneg p.1.2, seamFiveBase_norm_gt p.1.1 p.2]
  exact hlt.ne hn.symm

private def seamFiveFiberCorrection (d : ℤ) (p : SlotDepths × Circle) : Circle :=
  circlePhase (seamFiveResidual p) (seamFiveResidual_ne_zero p) ^ d

private theorem seamFiveFiberCorrection_smooth (d : ℤ) :
    ContMDiff circlePhaseModel (𝓡 1) ∞ (seamFiveFiberCorrection d) := by
  have ht := Real.smoothTransition.contDiff.contMDiff.comp
    (contMDiff_snd.comp contMDiff_fst : ContMDiff circlePhaseModel 𝓘(ℝ, ℝ) ∞
      (fun p : SlotDepths × Circle ↦ p.1.2))
  have h : ContMDiff circlePhaseModel 𝓘(ℝ, ℂ) ∞ seamFiveResidual :=
    contMDiff_const.sub ((Complex.ofRealCLM.contDiff.contMDiff.comp
      (contMDiff_const.sub ht)).div₀ seamFiveBase_smooth
        (fun p ↦ norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1).trans
          (seamFiveBase_norm_gt p.1.1 p.2))))
  apply (TauCeti.contMDiff_zpow_sphere d).comp
  apply ContMDiff.codRestrict_sphere
  exact contDiffOn_phase.contMDiffOn.comp_contMDiff h seamFiveResidual_ne_zero

private def seamTwoOneCorrection (a : ℤ) (p : SlotDepths × Circle) : Circle :=
  unitResidual (innerCoefficient p.1) (by
    rw [abs_of_nonneg (innerCoefficient_bounds p.1).1]
    exact (innerCoefficient_bounds p.1).2) p.2 ^ a

private theorem seamTwoOneCorrection_smooth (a : ℤ) :
    ContMDiff circlePhaseModel (𝓡 1) ∞ (seamTwoOneCorrection a) :=
  (TauCeti.contMDiff_zpow_sphere a).comp
    (unitResidual_smooth (innerCoefficient_smooth.comp contMDiff_fst)
      contMDiff_snd (fun p ↦ by
        change |innerCoefficient p.1| < 1
        rw [abs_of_nonneg (innerCoefficient_bounds p.1).1]
        exact (innerCoefficient_bounds p.1).2))

/-- The phase change on 2|5 preserves the two moduli. It removes the
seam-5 offset by a smooth family of radial projections on the first
circle, and normalizes the fiber shears on both sides (X l.702–706). -/
def slotTwoFivePhaseDiffeomorph (a d : ℤ) :
    (SlotDepths × Torus) ≃ₘ⟮phaseModel, phaseModel⟯ (SlotDepths × Torus) :=
  ((secondPhaseShear (seamFiveFiberCorrection d) (seamFiveFiberCorrection_smooth d)).trans
    seamFiveBaseShift).trans
      (firstPhaseShear (seamTwoOneCorrection a) (seamTwoOneCorrection_smooth a))

@[simp] theorem slotTwoFivePhaseDiffeomorph_depths (a d : ℤ) (p : SlotDepths × Torus) :
    (slotTwoFivePhaseDiffeomorph a d p).1 = p.1 := rfl

private theorem seamTwoOneCorrection_of_nonpos (a : ℤ) (s : outwardDepth)
    {v : ℝ} (hv : v ≤ 0) (u : Circle) : seamTwoOneCorrection a ((s, v), u) = 1 := by
  have hz : innerCoefficient (s, v) = 0 := by
    simp [innerCoefficient, Real.smoothTransition.zero_of_nonpos hv]
  have he : unitResidual (innerCoefficient (s, v)) (by rw [hz]; norm_num) u = 1 := by
    apply Circle.ext
    simp [unitResidual, circlePhase, phase, hz]
  exact (congrArg (fun x : Circle ↦ x ^ a) he).trans (one_zpow a)

private theorem seamFiveFiberCorrection_of_one_le (d : ℤ) (s : outwardDepth)
    {v : ℝ} (hv : 1 ≤ v) (u : Circle) : seamFiveFiberCorrection d ((s, v), u) = 1 := by
  apply Circle.ext
  unfold seamFiveFiberCorrection
  rw [Circle.coe_zpow]
  simp [seamFiveResidual, circlePhase, phase, Real.smoothTransition.one_of_one_le hv]

private theorem translatedCirclePhase_eq_of_zero (k : circleTranslationInterval)
    (hk : k.val = 0) (u : Circle) : translatedCirclePhase k u = u := by
  apply Circle.ext
  simpa [translatedCirclePhase, circlePhase, hk] using
    (phase_pos_mul (r := 1) (by norm_num) u)

private theorem slotTwoFivePhaseDiffeomorph_of_nonpos (a d : ℤ) (s : outwardDepth)
    {v : ℝ} (hv : v ≤ 0) (u : Torus) :
    (slotTwoFivePhaseDiffeomorph a d ((s, v), u)).2 =
      (translatedCirclePhase (seamFiveShift (s, v)) u.1,
        u.2 * seamFiveFiberCorrection d ((s, v), u.1)) := by
  change (translatedCirclePhase (seamFiveShift (s, v)) u.1 *
    seamTwoOneCorrection a ((s, v), u.2 * seamFiveFiberCorrection d ((s, v), u.1)),
    u.2 * seamFiveFiberCorrection d ((s, v), u.1)) = _
  rw [seamTwoOneCorrection_of_nonpos _ _ hv, mul_one]

private theorem slotTwoFivePhaseDiffeomorph_of_one_le (a d : ℤ) (s : outwardDepth)
    {v : ℝ} (hv : 1 ≤ v) (u : Torus) :
    (slotTwoFivePhaseDiffeomorph a d ((s, v), u)).2 =
      (u.1 * seamTwoOneCorrection a ((s, v), u.2), u.2) := by
  have hk : (seamFiveShift (s, v)).val = 0 := by
    simp [seamFiveShift, Real.smoothTransition.one_of_one_le hv]
  change (translatedCirclePhase (seamFiveShift (s, v)) u.1 *
    seamTwoOneCorrection a ((s, v), u.2 * seamFiveFiberCorrection d ((s, v), u.1)),
    u.2 * seamFiveFiberCorrection d ((s, v), u.1)) = _
  rw [translatedCirclePhase_eq_of_zero _ hk, seamFiveFiberCorrection_of_one_le _ _ hv, mul_one]

/-- At the seam-2 overlap of 2|5 the actual shear becomes the monomial
at the one puncture, and the puncture phase is unchanged (X Figure 3). -/
theorem slotTwoFivePhase_seamTwo (a b d : ℤ) (s : outwardDepth) (u : Torus)
    {t : ℝ} (ht : t ≤ 1) {p : Domain}
    (he : truncatedSlotTwoFivePoint u s.val s.property t = seamTwoCollar p) :
    let v := truncationFiveTwoLogRatio u s.val s.property t
    let w := (slotTwoFivePhaseDiffeomorph a d ((s, v), u)).2
    (shear a b p).1 = w.1 * w.2 ^ b ∧
      (p.2.1 : ℂ) = 1 + (Real.exp (-s.val) : ℂ) * ↑w.2 := by
  obtain ⟨h₁, h₂, _, hv⟩ := truncatedSlotTwoFivePoint_seamTwo_coordinates u _ s.property ht he
  have hp : (p.2.1 : ℂ) = 1 + (Real.exp (-s.val) : ℂ) * ↑u.2 := congrArg Subtype.val h₂
  dsimp only
  rw [slotTwoFivePhaseDiffeomorph_of_one_le _ _ _ hv.le]
  refine ⟨?_, hp⟩
  apply Circle.ext
  change (p.1 : ℂ) * PantsShear.multiplier a b p.2.1 =
    (u.1 : ℂ) *
      ↑(seamTwoOneCorrection a ((s, truncationFiveTwoLogRatio u s.val s.property t), u.2)) *
        (u.2 : ℂ) ^ b
  rw [h₁, hp, multiplier_at_one_leg a b u.2 (Real.exp_pos _)]
  have hg : (seamTwoOneCorrection a
        ((s, truncationFiveTwoLogRatio u s.val s.property t), u.2) : ℂ) =
      phase (1 + (Real.exp (-s.val) : ℂ) * (u.2 : ℂ)) ^ a := by
    unfold seamTwoOneCorrection
    rw [Circle.coe_zpow]
    simp [innerCoefficient, unitResidual, circlePhase, Real.smoothTransition.one_of_one_le hv.le]
  rw [hg]
  ring

private theorem seamFiveBase_corrected_phase (s : outwardDepth) {v : ℝ} (hv : v ≤ 0)
    (u : Circle) :
    phase (seamFiveBase s u) = -((translatedCirclePhase (seamFiveShift (s, v)) u : ℂ)⁻¹) := by
  let k := seamFiveShift (s, v)
  have hk : k.val = 2 * Real.exp (-s.val) := by
    simp [k, seamFiveShift, Real.smoothTransition.zero_of_nonpos hv]
  have H : 0 < 1 - 2 / ‖seamFiveTranslatedFiber s u‖ := by
    rw [sub_pos, div_lt_one ((by norm_num : (0 : ℝ) < 2).trans
      (seamFiveTranslatedFiber_norm_gt s u))]
    exact seamFiveTranslatedFiber_norm_gt s u
  have he : seamFiveTranslatedFiber s u =
      -(Real.exp s.val : ℂ) * star ((u : ℂ) - (k.val : ℂ)) := by
    have hk' : (Real.exp s.val : ℂ) * (k.val : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, hk, mul_left_comm, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, mul_one, Complex.ofReal_ofNat]
    rw [seamFiveTranslatedFiber, star_sub, Complex.star_def, Complex.conj_ofReal,
      ← Circle.coe_inv_eq_conj, mul_sub, neg_mul, neg_mul, hk']
    ring
  have hpos (r : ℝ) (hr : 0 < r) : phase (r : ℂ) = 1 := by
    simpa only [Circle.coe_one, mul_one] using phase_pos_mul hr (1 : Circle)
  have hneg (z : ℂ) : phase (-z) = -phase z := by simp only [phase, norm_neg, neg_div]
  have hstar (z : ℂ) : phase (star z) = star (phase z) := by
    simp only [phase, star_div₀, Complex.star_def, Complex.conj_ofReal, Complex.norm_conj]
  rw [seamFiveBase, outerFiberInv, phase_mul, hpos _ H, one_mul, he, neg_mul, hneg, phase_mul,
    hpos _ (Real.exp_pos _), one_mul, hstar]
  change -star ((translatedCirclePhase k u : Circle) : ℂ) = _
  rw [Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv]

private theorem multiplier_factor_at_nonzero (a b : ℤ) {z : ℂ} (hz : z ≠ 0) :
    PantsShear.multiplier a b z = phase z ^ (a + b) * phase (1 - 1 / z) ^ b := by
  have he : z - 1 = z * (1 - 1 / z) := by field_simp
  rw [PantsShear.multiplier, he, phase_mul, mul_zpow, ← mul_assoc,
    ← zpow_add₀ (phase_ne_zero hz)]

/-- At the seam-5 overlap of 2|5, the corrected phase gives the native
pants direction including the half-turn. The actual shear becomes the
external monomial in that direction (X l.633–648 and Figure 3). -/
theorem slotTwoFivePhase_seamFive (a c d : ℤ) (s : outwardDepth) (u : Torus)
    {t : ℝ} (ht : 0 ≤ t) {p : Domain}
    (he : truncatedSlotTwoFivePoint u s.val s.property t = seamFiveCollar p) :
    let v := truncationFiveTwoLogRatio u s.val s.property t
    let w := (slotTwoFivePhaseDiffeomorph a d ((s, v), u)).2
    (shear c d p).1 = w.2 * ((-1 : Circle) * w.1⁻¹) ^ (c + d) ∧
      phase p.2.1 = -((w.1 : ℂ)⁻¹) := by
  obtain ⟨h₁, h₂, _, hv⟩ := truncatedSlotTwoFivePoint_seamFive_coordinates u _ s.property ht he
  have hz : (p.2.1 : ℂ) = seamFiveBase s u.1 := congrArg Subtype.val h₂
  dsimp only
  rw [slotTwoFivePhaseDiffeomorph_of_nonpos _ _ _ hv.le]
  have hphase := seamFiveBase_corrected_phase s hv.le u.1
  refine ⟨?_, hz ▸ hphase⟩
  have h₀ : seamFiveBase s u.1 ≠ 0 :=
    norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1).trans (seamFiveBase_norm_gt s u.1))
  have hg : (seamFiveFiberCorrection d ((s, truncationFiveTwoLogRatio u s.val s.property t),
        u.1) : ℂ) = phase (1 - 1 / seamFiveBase s u.1) ^ d := by
    unfold seamFiveFiberCorrection
    rw [Circle.coe_zpow]
    simp [circlePhase, seamFiveResidual, Real.smoothTransition.zero_of_nonpos hv.le]
  apply Circle.ext
  change (p.1 : ℂ) * PantsShear.multiplier c d p.2.1 = _
  rw [h₁, hz, multiplier_factor_at_nonzero c d h₀, hphase]
  simp only [Circle.coe_mul, Circle.coe_zpow, Circle.coe_inv, Circle.coe_neg,
    neg_mul, one_mul, hg]
  ring

private def selfMatchFrame (b : ℤ) :
    (SlotDepths × Torus) ≃ₘ⟮phaseModel, phaseModel⟯ (SlotDepths × Torus) where
  toFun p := (p.1, ((-1 : Circle) ^ b)⁻¹ * p.2.1, p.2.2⁻¹)
  invFun p := (p.1, normalizedSelfMatch b p.2)
  left_inv p := by simp [normalizedSelfMatch]
  right_inv p := by simp [normalizedSelfMatch]
  contMDiff_toFun := contMDiff_fst.prodMk
    ((contMDiff_const.mul (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd).inv)
  contMDiff_invFun := contMDiff_fst.prodMk
    ((contMDiff_const.mul (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd).inv)

/-- Put 2|5 in the frame of 2|4 by the inverse normalized self-match.
The 2|4 return diffeomorphism places the other frame transition in
the intervening sector (X l.702–706). -/
def slotTwoFiveFrameDiffeomorph (a b d : ℤ) :
    (SlotDepths × Torus) ≃ₘ⟮phaseModel, phaseModel⟯ (SlotDepths × Torus) :=
  (slotTwoFivePhaseDiffeomorph a d).trans (selfMatchFrame b)

@[simp] theorem slotTwoFiveFrameDiffeomorph_depths (a b d : ℤ) (p : SlotDepths × Torus) :
    (slotTwoFiveFrameDiffeomorph a b d p).1 = p.1 := rfl

/-- The normalized self-match takes the cumulative phase back to the
local phase used by the physical attachments at 2|5 (X Figure 3). -/
theorem normalizedSelfMatch_slotTwoFiveFrameDiffeomorph (a b d : ℤ) (p : SlotDepths × Torus) :
    normalizedSelfMatch b (slotTwoFiveFrameDiffeomorph a b d p).2 =
      (slotTwoFivePhaseDiffeomorph a d p).2 :=
  congrArg Prod.snd ((selfMatchFrame b).symm_apply_apply (slotTwoFivePhaseDiffeomorph a d p))

/-- At the two ends of the self strip, use the same cumulative torus point.
The physical shears have the same fiber and oppositely oriented pants
phases, as required by the self-cuff marking (X Figure 3). -/
theorem slotTwoFourTwoFive_selfMatch_phases (a b d e : ℤ) (hab : a + b = 0)
    (s : outwardDepth) (u v : Torus) {t w : ℝ} (ht : t ≤ 1) (hw : w ≤ 1)
    {p q : Domain}
    (hp : truncatedSlotTwoFourPoint u s.val s.property t = seamTwoCollar p)
    (hq : truncatedSlotTwoFivePoint v s.val s.property w = seamTwoCollar q)
    (hphase : (slotTwoFourReturnDiffeomorph b d
        ((s, truncationLogRatio u s.val s.property t), u)).2 =
      (slotTwoFiveFrameDiffeomorph a b e
        ((s, truncationFiveTwoLogRatio v s.val s.property w), v)).2) :
    (shear a b p).1 = (shear a b q).1 ∧
      phase p.2.1 = (phase ((q.2.1 : ℂ) - 1))⁻¹ := by
  obtain ⟨hf, hz⟩ := slotTwoFourPhase_seamTwo a b d s u ht hp
  obtain ⟨hg, h₁⟩ := slotTwoFivePhase_seamTwo a b e s v hw hq
  have ht' := (truncatedSlotTwoFourPoint_seamTwo_coordinates u s.val s.property ht hp).2.2.2
  rw [slotTwoFourReturnDiffeomorph_of_one_le b d s ht'.le] at hphase
  have hm : normalizedSelfMatch b
      (slotTwoFourPhaseDiffeomorph b d ((s, truncationLogRatio u s.val s.property t), u)).2 =
        (slotTwoFivePhaseDiffeomorph a e
          ((s, truncationFiveTwoLogRatio v s.val s.property w), v)).2 :=
    (congrArg (normalizedSelfMatch b) hphase).trans
      (normalizedSelfMatch_slotTwoFiveFrameDiffeomorph _ _ _ _)
  have hfib := congrArg Prod.fst (normalizedSelfMatch_coordinates a b hab
    (slotTwoFourPhaseDiffeomorph b d ((s, truncationLogRatio u s.val s.property t), u)).2)
  have hbase := congrArg Prod.snd (normalizedSelfMatch_coordinates a b hab
    (slotTwoFourPhaseDiffeomorph b d ((s, truncationLogRatio u s.val s.property t), u)).2)
  rw [hm] at hfib hbase
  refine ⟨hf.trans (hfib.trans hg.symm), ?_⟩
  rw [hz, h₁, add_sub_cancel_left, phase_pos_mul (Real.exp_pos _), phase_pos_mul (Real.exp_pos _)]
  exact congrArg Subtype.val hbase

/-- At the two ends of the external strip, the rotated cumulative phase
gives equal fibers and opposite positive pants phases under the native
zero-twist exponents (X Figure 3). -/
theorem slotTwoFiveTwoFour_externalMatch_phases (a b c d e f : ℤ)
    (h₀ : c + d = -1) (h₁ : e + f = 1)
    (s : outwardDepth) (u v : Torus) {t w : ℝ} (ht : 0 ≤ t) (hw : 0 ≤ w)
    {p q : Domain}
    (hp : truncatedSlotTwoFourPoint u s.val s.property t = seamFourCollar p)
    (hq : truncatedSlotTwoFivePoint v s.val s.property w = seamFiveCollar q)
    (hphase : (slotTwoFourReturnDiffeomorph b d
        ((s, truncationLogRatio u s.val s.property t), u)).2 =
      (slotTwoFiveFrameDiffeomorph a b f
        ((s, truncationFiveTwoLogRatio v s.val s.property w), v)).2) :
    (shear c d (barFortyFiveReverse p)).1 = (shear e f q).1 ∧
      phase (barFortyFiveReverse p).2.1 = (phase q.2.1)⁻¹ := by
  obtain ⟨hf, hz⟩ := slotTwoFourPhase_seamFour b c d s u ht hp
  obtain ⟨hg, hq'⟩ := slotTwoFivePhase_seamFive a e f s v hw hq
  have ht' := (truncatedSlotTwoFourPoint_seamFour_coordinates u s.val s.property ht hp).2.2.2
  have hm := slotTwoFourReturnDiffeomorph_of_nonpos b d s ht'.le u
  dsimp only at hm
  rw [hphase, normalizedSelfMatch_slotTwoFiveFrameDiffeomorph] at hm
  have hfib := congrArg Prod.fst (normalizedExternalMatch_coordinates
    (slotTwoFivePhaseDiffeomorph a f ((s, truncationFiveTwoLogRatio v s.val s.property w), v)).2)
  have hbase := congrArg Prod.snd (normalizedExternalMatch_coordinates
    (slotTwoFivePhaseDiffeomorph a f ((s, truncationFiveTwoLogRatio v s.val s.property w), v)).2)
  rw [hm] at hfib hbase
  rw [h₀] at hf
  rw [h₁] at hg
  refine ⟨hf.trans (hfib.symm.trans hg.symm), ?_⟩
  rw [hz, phase_pos_mul (show 0 < Real.exp s.val - 2 by linarith [depth_exp_gt_eight s]), hq']
  have h := congrArg (fun z : Circle ↦ ((z⁻¹ : Circle) : ℂ)) hbase
  simpa only [Circle.coe_inv, Circle.coe_mul, Circle.coe_neg, Circle.coe_one, neg_mul, one_mul,
    inv_inv] using h.symm

end ExoticS4.KnotBar.PolygonThree
