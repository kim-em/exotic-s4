import ExoticS4.Paper.Manifold.BarSelfTransport
import ExoticS4.Paper.Manifold.OSpaceBundleRel
import ExoticS4.Paper.Manifold.SeamBarCollars
import ExoticS4.Paper.Manifold.OuterMeridian

/-!
# Based loops on the stationary ends

The regular fiber of the stationary C end is the based loop `x₅` of
Table 1 (X l.509–512, 589, 733–743). The comparison uses the positive
circle and the actual tapered collar used to attach bar 45. At the external leg,
a deformation in the stationary region reads the clockwise outer meridian as
`(p * q * y)⁻¹` using the same basing (X l.734–735, 800–811).
-/

set_option autoImplicit false

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar

open BarPantsCollar BarAttachment

variable {U : TopologicalSpace.Opens (ℂ × ℂ)}
  {hfix : ∀ w f, (f, w) ∈ U → pw (-1) w f = f}

/-- On the first bundle slit, the inverse stationary coordinates have the original
bundle point as their value (X l.500–512). -/
theorem stationaryRegionOSpaceChart_symm_ptA {q : ℂ × ℂ} (hA : q ∈ blockA) (hU : q ∈ U) :
    (stationaryRegionOSpaceChart U hfix).symm q = bundleInclusion (ptA q) :=
  let ht : q ∈ (stationaryRegionBlockChart blockA U).target :=
    (stationaryRegionBlockChart_target blockA U).symm ▸ ⟨hA, hU⟩
  Eq.trans
    (congrArg bundleOpenInclusion
      (OpenGlue.partialHomeomorph_symm_left
        (stationaryRegionBlockChart blockA U) (stationaryRegionBlockChart blockB U)
        (stationaryRegion_agree U hfix) (stationaryRegion_inj U hfix)
        ht))
    (congrArg bundleInclusion
      ((congrArg (OpenGlue.inl bundleGlue)
        (Subtype.ext ((stationaryRegionBlockChart blockA U).right_inv ht))).trans
          (ptA_of_mem hA).symm))

/-- On the second bundle slit, the inverse stationary coordinates have the original
bundle point as their value (X l.500–512). -/
theorem stationaryRegionOSpaceChart_symm_ptB {q : ℂ × ℂ} (hB : q ∈ blockB) (hU : q ∈ U) :
    (stationaryRegionOSpaceChart U hfix).symm q = bundleInclusion (ptB q) :=
  let ht : q ∈ (stationaryRegionBlockChart blockB U).target :=
    (stationaryRegionBlockChart_target blockB U).symm ▸ ⟨hB, hU⟩
  Eq.trans
    (congrArg bundleOpenInclusion
      (OpenGlue.partialHomeomorph_symm_right
        (stationaryRegionBlockChart blockA U) (stationaryRegionBlockChart blockB U)
        (stationaryRegion_agree U hfix) (stationaryRegion_inj U hfix)
        ht))
    (congrArg bundleInclusion
      ((congrArg (OpenGlue.inr bundleGlue)
        (Subtype.ext ((stationaryRegionBlockChart blockB U).right_inv ht))).trans
          (ptB_of_mem hB).symm))

private theorem fiberBase_seamFive : 2 < ‖fiberBase - 2‖ :=
  lt_of_lt_of_le (by norm_num [fiberBase] : (2 : ℝ) < |(fiberBase - 2).im|)
    (Complex.abs_im_le_norm _)

private noncomputable abbrev BaseRadius := Ioo (0 : ℝ) (1 / 4)

/-- The C-end base annulus over the stationary global fiber basepoint,
written as a circle times its positive radius. -/
private noncomputable def cCircleCoord (p : Circle × BaseRadius) : ℂ × ℂ :=
  (fiberBase, 1 + (p.2.val : ℂ) * (p.1 : ℂ))

private theorem cCircleCoord_region (p : Circle × BaseRadius) : cCircleCoord p ∈ seamFiveRegion :=
  ⟨fiberBase_seamFive,
    show (0 < ‖(cCircleCoord p).2 - 1‖) ∧ (‖(cCircleCoord p).2 - 1‖ < 1 / 4) from
      by
        simpa only [cCircleCoord, add_sub_cancel_left, norm_mul, Circle.norm_coe,
          mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos p.2.property.1] using
          (show 0 < p.2.val ∧ p.2.val < 1 / 4 from p.2.property)⟩

private noncomputable def cCircleMap : C(Circle × BaseRadius, OSpace) :=
  ⟨fun p ↦ seamFiveChart.symm (cCircleCoord p),
    seamFiveChart.continuousOn_symm.comp_continuous (by unfold cCircleCoord; fun_prop)
      (fun p ↦ (seamFiveChart_target.symm ▸
        ⟨⟨fiberBase_notMem, (cCircleCoord_region p).1⟩, (cCircleCoord_region p).2⟩))⟩

private noncomputable def upperDirection : Circle :=
  ⟨Complex.I, by simp [Submonoid.unitSphere]⟩

private noncomputable def cReference : Circle × BaseRadius :=
  (upperDirection, ⟨1 / 8, by norm_num⟩)

private theorem cReference_eq :
    cCircleMap cReference = bundleInclusion (ptA (fiberBase, meridianTop 1)) :=
  Eq.trans
    (congrArg seamFiveChart.symm (show cCircleCoord cReference = (fiberBase, meridianTop 1) from
      by
        norm_num [cCircleCoord, cReference, upperDirection, meridianTop, div_eq_mul_inv, mul_comm]))
    (stationaryRegionOSpaceChart_symm_ptA ⟨fiberBase_notMem, cornerBaseTop_mem⟩
      ⟨fiberBase_seamFive, by norm_num [baseEndAnnulus, meridianTop, Complex.norm_div]⟩)

private noncomputable def cCollarPoint : Domain :=
  (upperDirection,
    (⟨seamFiveFiberInv fiberBase, seamFiveFiberInv_mem fiberBase_notMem fiberBase_seamFive⟩, 0))

private noncomputable def cCollarRadius : BaseRadius :=
  ⟨baseSeamRadius cCollarPoint.2.1 0,
    baseSeamRadius_pos cCollarPoint.2.1.property 0,
    (baseSeamRadius_lt_bound cCollarPoint.2.1.property 0).trans
      (by nlinarith [pantsTaper_lt_one (cCollarPoint.2.1 : ℂ)])⟩

private theorem cCircleMap_eq_seamFiveCollar (v : Circle) :
    cCircleMap (v, cCollarRadius) = seamFiveCollar (v, cCollarPoint.2) :=
  congrArg seamFiveChart.symm (calc
    cCircleCoord (v, cCollarRadius) = seamFiveCoord (v, cCollarPoint.2) :=
      Prod.ext (seamFiveFiberMap_inv fiberBase_seamFive).symm rfl
    _ = seamFiveParam (v, cCollarPoint.2) := (seamFiveParam_apply _).symm)

private theorem cReference_baseCircle (t : I) :
    (cCircleCoord (circleFiberAt cReference t)).2 =
      (cornerBaseLeft.trans cornerBaseRight) t := by
  change 1 + ((1 / 8 : ℝ) : ℂ) * (↑(Circle.expLoop t * upperDirection) : ℂ) =
    (cornerBaseLeft.trans cornerBaseRight) t
  simp only [Path.trans_apply, Circle.coe_mul, Circle.expLoop_apply, Circle.coe_exp,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  split
  · exact (show 1 + (1 / 8 : ℂ) * (Complex.exp (↑(2 * Real.pi * (t : ℝ)) * Complex.I) *
        Complex.I) = 1 + Complex.I / 8 * Complex.exp (↑(Real.pi * (2 * (t : ℝ))) * Complex.I) from
      by
        rw [show Real.pi * (2 * (t : ℝ)) = 2 * Real.pi * (t : ℝ) by ring]
        ring)
  · exact (show 1 + (1 / 8 : ℂ) * (Complex.exp (↑(2 * Real.pi * (t : ℝ)) * Complex.I) *
        Complex.I) =
        1 - Complex.I / 8 * Complex.exp (↑(Real.pi * (2 * (t : ℝ) - 1)) * Complex.I) from
      by
        rw [show 2 * Real.pi * (t : ℝ) = Real.pi + Real.pi * (2 * (t : ℝ) - 1) by ring,
          Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
        ring)

private theorem cReference_left (t : I) :
    seamFiveChart.symm (fiberBase, cornerBaseLeft t) =
      bundleInclusion (ptA (fiberBase, cornerBaseLeft t)) :=
  stationaryRegionOSpaceChart_symm_ptA ⟨fiberBase_notMem, cornerBaseLeft_mem t⟩
    ⟨fiberBase_seamFive,
      show 0 < ‖cornerBaseLeft t - 1‖ ∧ ‖cornerBaseLeft t - 1‖ < 1 / 4 from
        by rw [cornerBaseLeft_radius]; norm_num⟩

private theorem cReference_right (t : I) :
    seamFiveChart.symm (fiberBase, cornerBaseRight t) =
      bundleInclusion (ptB (fiberBase, cornerBaseRight t)) :=
  stationaryRegionOSpaceChart_symm_ptB
    ⟨fiberBase_notMem, nodeBaseB_subset (cornerBaseRight_mem t)⟩
    ⟨fiberBase_seamFive,
      show 0 < ‖cornerBaseRight t - 1‖ ∧ ‖cornerBaseRight t - 1‖ < 1 / 4 from
        by rw [cornerBaseRight_radius]; norm_num⟩

private theorem cReference_loop :
    (circleFiberAt cReference).map cCircleMap.continuous =
      ((cornerBaseLoop fiberBase_notMem (fullTwist_fiberBase 1)).map
        bundleInclusion.continuous).cast cReference_eq cReference_eq :=
  Path.ext (funext fun t ↦ by
    change seamFiveChart.symm (fiberBase, (cCircleCoord (circleFiberAt cReference t)).2) =
      bundleInclusion (cornerBaseLoop fiberBase_notMem (fullTwist_fiberBase 1) t)
    rw [cReference_baseCircle]
    simp only [cornerBaseLoop, Path.trans_apply]
    split
    · exact cReference_left _
    · exact cReference_right _)

private noncomputable def cReferenceTail : Path oBase (cCircleMap cReference) :=
  ((basA fiberBase_notMem cornerBaseTail cornerBaseTail_mem).map
    bundleInclusion.continuous).cast rfl cReference_eq

private theorem cReference_basing :
    PathGroup.conjPath cReferenceTail (PathGroup.map cCircleMap cReference
      (pathClass (circleFiberAt cReference))) = pathClass oLoopX5 := by
  rw [PathGroup.map_pathClass, cReference_loop]
  apply conjPath_eq_of_homotopic
  let α : Path oBase (bundleInclusion (ptA (fiberBase, meridianTop 1))) :=
    (basA fiberBase_notMem cornerBaseTail cornerBaseTail_mem).map bundleInclusion.continuous
  let β := (cornerBaseLoop fiberBase_notMem (fullTwist_fiberBase 1)).map
    bundleInclusion.continuous
  have h : ((oLoopX5.trans α).cast rfl cReference_eq).Homotopic
      ((α.trans β).cast rfl cReference_eq) := by
    have h₀ := (loopCAt_cornerBaseLoop fiberBase_notMem (fullTwist_fiberBase 1)).symm.map
      bundleInclusion
    rw [Path.map_trans, Path.map_trans] at h₀
    exact h₀.pathCast rfl cReference_eq
  rw [Path.cast_trans oLoopX5 α rfl rfl cReference_eq,
    Path.cast_trans α β rfl cReference_eq cReference_eq, Path.cast_rfl_rfl] at h
  exact h

private noncomputable abbrev cCoreMap : C(Domain, OSpace) :=
  seamInCore barFortyFiveSeamPair 1

private theorem cCollarPoint_eq :
    cCircleMap (upperDirection, cCollarRadius) = cCoreMap cCollarPoint :=
  cCircleMap_eq_seamFiveCollar upperDirection

private noncomputable def cRadialPath : Path cReference (upperDirection, cCollarRadius) :=
  letI : PathConnectedSpace BaseRadius :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Ioo (𝕜 := ℝ) (0 : ℝ) (1 / 4)).isPathConnected
        ⟨cReference.2.val, cReference.2.property⟩)
  (Path.refl upperDirection).prod (PathConnectedSpace.joined cReference.2 cCollarRadius).somePath

private noncomputable def cCollarTail : Path (cCircleMap cReference) (cCoreMap cCollarPoint) :=
  (cRadialPath.map cCircleMap.continuous).cast rfl cCollarPoint_eq.symm

private theorem cCollar_transport :
    PathGroup.conjPath cCollarTail (PathGroup.map cCoreMap cCollarPoint
      (pathClass (circleFiberAt cCollarPoint))) =
        PathGroup.map cCircleMap cReference (pathClass (circleFiberAt cReference)) := by
  have h := congrArg (PathGroup.map cCircleMap cReference) (conjPath_circleFiberAt cRadialPath)
  rw [PathGroup.map_conjPath, PathGroup.map_pathClass, PathGroup.conjPath_pathClass] at h
  rw [PathGroup.map_pathClass, PathGroup.conjPath_pathClass, ← h]
  apply congrArg pathClass
  apply Path.ext
  funext t
  simp only [Path.trans_apply, Path.symm_apply, cCollarTail, Path.cast_coe,
    Path.map_coe, Function.comp_apply]
  split_ifs <;> try rfl
  exact (cCircleMap_eq_seamFiveCollar _).symm

/-- There is a path in `O` from its global basepoint to any seam-5 collar point
which carries the positive regular fiber there to `x₅` (X l.509–512, 589, 740).
In particular this applies at the external leg of the actual bar 45 collar. -/
theorem seamFive_regularFiber_basing (p : Domain) :
    ∃ η : Path oBase (seamInCore barFortyFiveSeamPair 1 p),
      PathGroup.conjPath η (PathGroup.map (seamInCore barFortyFiveSeamPair 1) p
        (pathClass (circleFiberAt p))) = pathClass oLoopX5 := by
  let γ := (PathConnectedSpace.joined cCollarPoint p).somePath
  refine ⟨cReferenceTail.trans (cCollarTail.trans (γ.map cCoreMap.continuous)), ?_⟩
  simp only [PathGroup.conjPath_trans]
  rw [← PathGroup.map_conjPath, conjPath_circleFiberAt, cCollar_transport]
  exact cReference_basing


/-- In the attached bar, the same basing identifies its C-end fiber with the image of
`x₅`, supplying the first marking in `barFortyFive_globalTransport` (X l.800–811). -/
theorem barFortyFive_regularFiber_basing (H : KnotBarPiece) (a b : Fin 2 → ℤ) (p : Domain) :
    let S := barFortyFiveSeamPair
    let f := coreMap S H a b
    ∃ η : Path oBase (seamInCore S 1 p),
      PathGroup.conjPath (η.map f.continuous) (seamFiberClass S H a b 1 p) =
        PathGroup.map f oBase (pathClass oLoopX5) := by
  obtain ⟨η, hη⟩ := seamFive_regularFiber_basing p
  refine ⟨η, ?_⟩
  have h := congrArg (PathGroup.map (coreMap barFortyFiveSeamPair H a b) oBase) hη
  rw [PathGroup.map_conjPath, ← MonoidHom.comp_apply, ← PathGroup.map_comp,
    PathGroup.map_pathClass] at h
  exact h

/-! ### The common basing of the external seam-5 cuff -/

private noncomputable def outerPhase : Path upperDirection (-1) :=
  (PathConnectedSpace.joined _ _).somePath

private noncomputable def outerFamily (s t : I) : ℂ :=
  (↑(2 * (s : ℝ)) : ℂ) + (↑(6 - 2 * (s : ℝ)) : ℂ) *
    (↑(outerPhase s * Circle.expLoop (unitInterval.symm t)) : ℂ)

private theorem continuous_outerFamily : Continuous (fun st : I × I ↦ outerFamily st.1 st.2) := by
  unfold outerFamily
  fun_prop

private theorem outerFamily_radius (s t : I) :
    ‖outerFamily s t - (↑(2 * (s : ℝ)) : ℂ)‖ = 6 - 2 * (s : ℝ) :=
  by
    simp only [outerFamily, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show 0 < 6 - 2 * (s : ℝ) by linarith [s.property.2])]

private theorem outerFamily_stationary (s t : I) :
    2 < ‖outerFamily s t - 2‖ := by
  have h := norm_sub_le (outerFamily s t - 2) ((↑(2 * (s : ℝ)) : ℂ) - 2)
  rw [sub_sub_sub_cancel_right, outerFamily_radius] at h
  have hc : ‖(↑(2 * (s : ℝ)) : ℂ) - 2‖ = 2 - 2 * (s : ℝ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith [s.property.2])]
    ring
  linarith

private theorem outerFamily_ne (s t : I) {x : ℝ} (lo : -1 ≤ x) (hi : x ≤ 3) :
    outerFamily s t ≠ x := by
  intro h
  have hlarge := outerFamily_radius s t
  rw [h, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hlarge
  have hd : |x - 2 * (s : ℝ)| ≤ 3 :=
    abs_le.mpr ⟨by linarith [s.property.2], by linarith [s.property.1]⟩
  linarith [s.property.2]

private theorem outerFamily_notMem (s t : I) : outerFamily s t ∉ punctures := by
  intro h
  simp only [punctures, mem_insert_iff, mem_singleton_iff] at h
  exact h.elim (outerFamily_ne s t (by norm_num) (by norm_num))
    (fun h' ↦ h'.elim (outerFamily_ne s t (by norm_num) (by norm_num))
      (outerFamily_ne s t (by norm_num) (by norm_num)))

private theorem enclosingCircle_apply (t : I) :
    enclosingCircle t = 48 * meridianCircle 0 t := calc
  enclosingCircle t =
      (((meridianLeft 0).trans (meridianRight 0)).map
        (continuous_const.mul continuous_id)) t :=
    congrArg (fun γ : Path outerMeridianTop outerMeridianTop ↦ γ t)
      (Path.map_trans (meridianLeft 0) (meridianRight 0)
        (continuous_const.mul continuous_id)).symm
  _ = 48 * meridianCircle 0 t :=
    congrArg (fun γ : Path (meridianTop 0) (meridianTop 0) ↦ 48 * γ t)
      (meridianCircle_eq_trans 0).symm

private theorem outerFamily_zero (t : I) : outerFamily 0 t = enclosingCircle.symm t := by
  change outerFamily 0 t = enclosingCircle (unitInterval.symm t)
  rw [enclosingCircle_apply, outerFamily, outerPhase.source, Circle.coe_mul,
    Circle.expLoop_apply, Circle.coe_exp]
  change (↑(2 * 0 : ℝ) : ℂ) + (↑(6 - 2 * 0 : ℝ) : ℂ) * (Complex.I *
      Complex.exp (↑(2 * Real.pi * ((unitInterval.symm t : I) : ℝ)) * Complex.I)) =
    48 * (↑(0 : ℝ) + Complex.I / 8 *
      Complex.exp (↑(2 * Real.pi * ((unitInterval.symm t : I) : ℝ)) * Complex.I))
  push_cast
  ring

private theorem outerFamily_one (t : I) :
    outerFamily 1 t = seamFiveFiberMap (PantsShear.legLoop 2 t) := by
  have hn : ‖PantsShear.legLoop 2 t‖ = 2 := by
    change ‖(PantsShear.circleLoop 0 2).symm t‖ = 2
    simpa only [Path.symm_apply, Function.comp_apply, sub_zero,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
      PantsShear.norm_circleLoop_sub 0 2 (unitInterval.symm t)
  rw [seamFiveFiberMap, outerFiberMap, hn]
  rw [outerFamily, outerPhase.target, Circle.coe_mul]
  change (↑(2 * 1 : ℝ) : ℂ) + (↑(6 - 2 * 1 : ℝ) : ℂ) *
      ((-1 : ℂ) * (Circle.expLoop (unitInterval.symm t) : ℂ)) =
    2 - (↑(1 + 2 / 2 : ℝ) : ℂ) * (0 + (2 : ℂ) * (Circle.expLoop (unitInterval.symm t) : ℂ))
  norm_num
  ring

private abbrev CStationary := {f : ℂ // f ∉ punctures ∧ 2 < ‖f - 2‖}
private noncomputable abbrev CStationaryProduct := Circle × (CStationary × BaseRadius)

private noncomputable def cProductCoord (p : CStationaryProduct) : ℂ × ℂ :=
  (p.2.1.val, 1 + (p.2.2.val : ℂ) * (p.1 : ℂ))

private theorem cProductCoord_mem (p : CStationaryProduct) :
    cProductCoord p ∈ seamFiveChart.target := by
  rw [seamFiveChart_target]
  refine ⟨p.2.1.property, ?_⟩
  change 0 < ‖(cProductCoord p).2 - 1‖ ∧ ‖(cProductCoord p).2 - 1‖ < 1 / 4
  simpa only [cProductCoord, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos p.2.2.property.1] using
    (show 0 < p.2.2.val ∧ p.2.2.val < 1 / 4 from p.2.2.property)

private noncomputable def cProductMap : C(CStationaryProduct, OSpace) :=
  ⟨seamFiveChart.symm ∘ cProductCoord, seamFiveChart.continuousOn_symm.comp_continuous
    (by unfold cProductCoord; fun_prop) cProductCoord_mem⟩

private noncomputable def cProductBasePhase : Path upperDirection 1 :=
  (PathConnectedSpace.joined _ _).somePath

private noncomputable def outerEndRadius (t : I) : ℝ := baseSeamRadius (PantsShear.legLoop 2 t) 0

private theorem outerEndRadius_mem (t : I) : outerEndRadius t ∈ BaseRadius :=
  ⟨baseSeamRadius_pos (PantsShear.legLoop_mem 2 t) 0,
    (baseSeamRadius_lt_bound (PantsShear.legLoop_mem 2 t) 0).trans
      (by nlinarith [pantsTaper_lt_one (PantsShear.legLoop 2 t)])⟩

private noncomputable def outerRadius (s t : I) : BaseRadius :=
  ⟨AffineMap.lineMap (1 / 8 : ℝ) (outerEndRadius t) (s : ℝ),
    (convex_Ioo (𝕜 := ℝ) (0 : ℝ) (1 / 4)).lineMap_mem
      (by norm_num) (outerEndRadius_mem t) s.property⟩

private theorem continuous_outerRadius : Continuous (fun p : I × I ↦ outerRadius p.1 p.2) := by
  have hr : Continuous outerEndRadius :=
    continuous_const.mul (contDiff_pantsTaper.continuous.comp (PantsShear.legLoop 2).continuous)
  apply Continuous.subtype_mk
  fun_prop [AffineMap.lineMap_apply]

private noncomputable def cOuterProductFamily (s t : I) : CStationaryProduct :=
  (cProductBasePhase s,
    (⟨outerFamily s t, outerFamily_notMem s t, outerFamily_stationary s t⟩, outerRadius s t))

private theorem continuous_cOuterProductFamily :
    Continuous (fun p : I × I ↦ cOuterProductFamily p.1 p.2) :=
  (cProductBasePhase.continuous.comp continuous_fst).prodMk
    ((continuous_outerFamily.subtype_mk (fun p ↦
      ⟨outerFamily_notMem p.1 p.2, outerFamily_stationary p.1 p.2⟩)).prodMk
      continuous_outerRadius)

private theorem cOuterProductFamily_close (s : I) :
    cOuterProductFamily s 1 = cOuterProductFamily s 0 :=
  Prod.ext (rfl : cProductBasePhase s = cProductBasePhase s)
    (Prod.ext
      (Subtype.ext (show outerFamily s 1 = outerFamily s 0 by simp [outerFamily]))
      (Subtype.ext (show (outerRadius s 1).val = (outerRadius s 0).val by
        norm_num [outerRadius, outerEndRadius])))

private theorem cOuterProduct_zero (t : I) :
    cProductCoord (cOuterProductFamily 0 t) = (enclosingCircle.symm t, meridianTop 1) := by
  apply Prod.ext (outerFamily_zero t)
  change 1 + ((outerRadius 0 t).val : ℂ) * (cProductBasePhase 0 : ℂ) = _
  norm_num [outerRadius, cProductBasePhase.source, upperDirection, meridianTop,
    div_eq_mul_inv, mul_comm]

private theorem cOuterProduct_one (t : I) :
    cProductCoord (cOuterProductFamily 1 t) =
      seamFiveCoord (BarAttachment.legSectionLoop 2 t) := by
  apply Prod.ext (outerFamily_one t)
  change 1 + ((outerRadius 1 t).val : ℂ) * (cProductBasePhase 1 : ℂ) =
    1 + (outerEndRadius t : ℂ) * (1 : ℂ)
  norm_num [outerRadius, cProductBasePhase.target]

private theorem cOuterFamily_start (t : I) :
    cProductMap (cOuterProductFamily 0 t) =
      bundleInclusion (ptA (enclosingCircle.symm t, meridianTop 1)) := by
  have h := cProductCoord_mem (cOuterProductFamily 0 t)
  rw [cOuterProduct_zero, seamFiveChart_target] at h
  exact (congrArg seamFiveChart.symm (cOuterProduct_zero t)).trans
    (stationaryRegionOSpaceChart_symm_ptA ⟨h.1.1, cornerBaseTop_mem⟩ ⟨h.1.2, h.2⟩)

private theorem cOuterFamily_end (t : I) :
    cProductMap (cOuterProductFamily 1 t) =
      seamInCore barFortyFiveSeamPair 1 (BarAttachment.legSectionLoop 2 t) :=
  congrArg seamFiveChart.symm
    ((cOuterProduct_one t).trans (seamFiveParam_apply (BarAttachment.legSectionLoop 2 t)).symm)

private noncomputable def cOuterStart : CStationaryProduct := cOuterProductFamily 0 0
private noncomputable def cOuterEnd : CStationaryProduct := cOuterProductFamily 1 0

private theorem cOuterStart_eq :
    cProductMap cOuterStart = bundleInclusion (ptA (outerMeridianTop, meridianTop 1)) :=
  (cOuterFamily_start 0).trans
    (congrArg (fun f ↦ bundleInclusion (ptA (f, meridianTop 1))) enclosingCircle.symm.source)

private theorem cOuterEnd_eq :
    cProductMap cOuterEnd = cCoreMap (legParamBase 2) :=
  (cOuterFamily_end 0).trans (congrArg cCoreMap (legSectionLoop 2).source)

private noncomputable def cOuterMove : Path cOuterStart cOuterEnd where
  toFun s := cOuterProductFamily s 0
  continuous_toFun := continuous_cOuterProductFamily.comp (continuous_id.prodMk continuous_const)
  source' := rfl
  target' := rfl

private noncomputable def cOuterMoveInO :
    Path (bundleInclusion (ptA (outerMeridianTop, meridianTop 1)))
      (cCoreMap (legParamBase 2)) :=
  (cOuterMove.map cProductMap.continuous).cast cOuterStart_eq.symm cOuterEnd_eq.symm

private noncomputable def cOuterCircleInO :
    Path (bundleInclusion (ptA (outerMeridianTop, meridianTop 1)))
      (bundleInclusion (ptA (outerMeridianTop, meridianTop 1))) :=
  ((fibA enclosingCircle enclosingCircle_notMem cornerBaseTop_mem).symm).map
    bundleInclusion.continuous

private theorem cOuterMove_transport :
    PathGroup.conjPath cOuterMoveInO (PathGroup.map cCoreMap (legParamBase 2)
      (pathClass (legSectionLoop 2))) = pathClass cOuterCircleInO := by
  rw [PathGroup.map_pathClass]
  apply conjPath_eq_of_homotopic
  let H : C(I × I, OSpace) :=
    ⟨fun p ↦ cProductMap (cOuterProductFamily p.2 p.1),
      cProductMap.continuous.comp (continuous_cOuterProductFamily.comp continuous_swap)⟩
  exact homotopic_of_square H _ _ _ _
    (fun t ↦ (cOuterFamily_start t).symm)
    (fun s ↦ congrArg cProductMap (cOuterProductFamily_close s).symm)
    (fun _ ↦ rfl) (fun t ↦ (cOuterFamily_end t).symm)

private noncomputable def cOuterWhisker :
    Path (bundleInclusion (ptA (fiberBase, meridianTop 1)))
      (bundleInclusion (ptA (outerMeridianTop, meridianTop 1))) :=
  (fibA outerMeridianTail outerMeridianTail_notMem cornerBaseTop_mem).map
    bundleInclusion.continuous

private noncomputable def outerPlaneLoop : Path fiberBase fiberBase :=
  basedLoop outerMeridianTail enclosingCircle.symm

private theorem outerPlaneLoop_notMem (t : I) : outerPlaneLoop t ∉ punctures :=
  basedLoop_mem (S := puncturesᶜ) outerMeridianTail enclosingCircle.symm outerMeridianTail_notMem
    (fun s ↦ enclosingCircle_notMem (unitInterval.symm s)) t

private theorem outerPlaneLoop_fibA {w : ℂ} (hw : w ∈ baseA) :
    fibA outerPlaneLoop outerPlaneLoop_notMem hw =
      basedLoop (fibA outerMeridianTail outerMeridianTail_notMem hw)
        (fibA enclosingCircle enclosingCircle_notMem hw).symm :=
  (fibA_basedLoop outerMeridianTail enclosingCircle.symm outerMeridianTail_notMem
    (fun s ↦ enclosingCircle_notMem (unitInterval.symm s)) hw).trans
      (congrArg (basedLoop _) (fibA_symm enclosingCircle enclosingCircle_notMem hw))

private theorem cOuterLocal_basing :
    PathGroup.conjPath cOuterWhisker (pathClass cOuterCircleInO) =
      pathClass ((fibA outerPlaneLoop outerPlaneLoop_notMem cornerBaseTop_mem).map
        bundleInclusion.continuous) := by
  rw [PathGroup.conjPath_pathClass, outerPlaneLoop_fibA, basedLoop, Path.map_trans, Path.map_trans]
  rfl

private noncomputable def cOuterBaseTail :
    Path oBase (bundleInclusion (ptA (fiberBase, meridianTop 1))) :=
  (basA fiberBase_notMem cornerBaseTail cornerBaseTail_mem).map bundleInclusion.continuous

private theorem cOuterGlobal_basing :
    PathGroup.conjPath cOuterBaseTail
      (pathClass ((fibA outerPlaneLoop outerPlaneLoop_notMem cornerBaseTop_mem).map
        bundleInclusion.continuous)) =
      (pathClass oLoopP * pathClass oLoopQ * pathClass oLoopY)⁻¹ := by
  have h := (square_A outerPlaneLoop outerPlaneLoop_notMem fiberBase_notMem fiberBase_notMem
    cornerBaseTail cornerBaseTail_mem).map bundleInclusion
  rw [Path.map_trans, Path.map_trans] at h
  refine (conjPath_eq_of_homotopic h).trans ?_
  rw [outerPlaneLoop_fibA]
  have h₁ := pathClass_eq ((basedLoop_symm (fibA outerMeridianTail outerMeridianTail_notMem wUL_mem)
    (fibA enclosingCircle enclosingCircle_notMem wUL_mem)).map bundleInclusion)
  have h₂ := congrArg (PathGroup.map bundleInclusion bundleBase) pathClass_outerMeridian
  rw [map_inv, map_mul, map_mul, PathGroup.map_pathClass, PathGroup.map_pathClass,
    PathGroup.map_pathClass, PathGroup.map_pathClass] at h₂
  exact h₁.trans h₂

private noncomputable def cProductReference : CStationaryProduct :=
  (upperDirection, (⟨fiberBase, fiberBase_notMem, fiberBase_seamFive⟩, cReference.2))

private theorem outerMeridianTail_stationary (t : I) : 2 < ‖outerMeridianTail t - 2‖ :=
  (show 2 < |(outerMeridianTail t - 2).im| by
    rw [Complex.sub_im, Complex.im_ofNat, sub_zero]
    change 2 < |(Path.segment fiberBase outerMeridianTop t).im|
    rw [segment_im]
    norm_num [fiberBase, outerMeridianTop, meridianTop, Complex.mul_im]
    exact lt_of_lt_of_le (by linarith [t.property.1]) (le_abs_self _)).trans_le
      (Complex.abs_im_le_norm _)

private noncomputable def cOuterWhiskerLift : Path cProductReference cOuterStart where
  toFun t := (upperDirection,
    (⟨outerMeridianTail t, outerMeridianTail_notMem t, outerMeridianTail_stationary t⟩,
      cReference.2))
  continuous_toFun := continuous_const.prodMk
    ((outerMeridianTail.continuous.subtype_mk _).prodMk continuous_const)
  source' := Prod.ext rfl (Prod.ext (Subtype.ext outerMeridianTail.source) rfl)
  target' := Prod.ext cProductBasePhase.source.symm
    (Prod.ext (Subtype.ext (outerMeridianTail.target.trans
      ((outerFamily_zero 0).trans enclosingCircle.symm.source).symm))
      (Subtype.ext (by norm_num [cReference, cOuterStart, cOuterProductFamily, outerRadius])))

private theorem cOuterWhisker_apply (t : I) :
    cProductMap (cOuterWhiskerLift t) = cOuterWhisker t :=
  (congrArg seamFiveChart.symm
    (show cProductCoord (cOuterWhiskerLift t) = (outerMeridianTail t, meridianTop 1) from
      Prod.ext rfl (by norm_num [cProductCoord, cOuterWhiskerLift, cReference, upperDirection,
        meridianTop, div_eq_mul_inv, mul_comm]))).trans
    (stationaryRegionOSpaceChart_symm_ptA
      ⟨outerMeridianTail_notMem t, cornerBaseTop_mem⟩
      ⟨outerMeridianTail_stationary t,
        show (0 < ‖meridianTop 1 - 1‖) ∧ (‖meridianTop 1 - 1‖ < 1 / 4) from
          by norm_num [meridianTop, Complex.norm_div]⟩)

private theorem cOuterEnd_fiber_apply (t : I) :
    cProductMap (circleFiberAt cOuterEnd t) =
      cCoreMap (circleFiberAt (legParamBase 2) t) :=
  congrArg seamFiveChart.symm (calc
    cProductCoord (circleFiberAt cOuterEnd t) = seamFiveCoord (circleFiberAt (legParamBase 2) t) :=
      Prod.ext ((outerFamily_one 0).trans
        (congrArg seamFiveFiberMap (PantsShear.legLoop 2).source)) (by
          change 1 + ((outerRadius 1 0).val : ℂ) * (↑(Circle.expLoop t * cProductBasePhase 1) : ℂ) =
            1 + (baseSeamRadius (PantsShear.legBase 2) 0 : ℂ) * (↑(Circle.expLoop t * 1) : ℂ)
          rw [cProductBasePhase.target]
          norm_num [outerRadius, outerEndRadius])
    _ = seamFiveParam (circleFiberAt (legParamBase 2) t) := (seamFiveParam_apply _).symm)

private noncomputable def cOuterChartTail : Path (cCircleMap cReference)
    (cCoreMap (legParamBase 2)) :=
  (cOuterWhisker.trans cOuterMoveInO).cast cReference_eq rfl

private theorem cOuter_fiber_transport :
    PathGroup.conjPath cOuterChartTail
      (PathGroup.map cCoreMap (legParamBase 2) (pathClass (circleFiberAt (legParamBase 2)))) =
      PathGroup.map cCircleMap cReference (pathClass (circleFiberAt cReference)) := by
  have h := congrArg (PathGroup.map cProductMap cProductReference)
    (conjPath_circleFiberAt (cOuterWhiskerLift.trans cOuterMove))
  rw [PathGroup.map_conjPath, PathGroup.map_pathClass, PathGroup.conjPath_pathClass,
    PathGroup.map_pathClass] at h
  let γ := (cOuterWhiskerLift.trans cOuterMove).map cProductMap.continuous
  let fiberInChart := (circleFiberAt cOuterEnd).map cProductMap.continuous
  let fiberInCollar := (circleFiberAt (legParamBase 2)).map cCoreMap.continuous
  have hγ : cOuterChartTail = γ.cast rfl cOuterEnd_eq.symm := by
    apply Path.ext
    funext t
    change (cOuterWhisker.trans cOuterMoveInO) t =
      cProductMap ((cOuterWhiskerLift.trans cOuterMove) t)
    simp only [Path.trans_apply]
    split
    · exact (cOuterWhisker_apply _).symm
    · rfl
  have hFiber : fiberInCollar = fiberInChart.cast cOuterEnd_eq.symm cOuterEnd_eq.symm :=
    Path.ext (funext fun t ↦ (cOuterEnd_fiber_apply t).symm)
  have hP : (cOuterChartTail.trans fiberInCollar).trans cOuterChartTail.symm =
      (γ.trans fiberInChart).trans γ.symm := by
    rw [hγ, hFiber]
    exact Path.ext (funext fun _ ↦ rfl)
  rw [PathGroup.map_pathClass, PathGroup.conjPath_pathClass, PathGroup.map_pathClass]
  change pathClass ((cOuterChartTail.trans fiberInCollar).trans cOuterChartTail.symm) =
    pathClass ((circleFiberAt cReference).map cCircleMap.continuous)
  rw [hP]
  exact h.trans (congrArg pathClass (Path.ext (funext fun _ ↦ rfl)))

/-- The same approach to the external C cuff of bar 45 gives both the positive
regular fiber `x₅` and the clockwise outer meridian (X l.589, 800–811). -/
theorem seamFive_externalBasing :
    ∃ η : Path oBase (seamInCore barFortyFiveSeamPair 1 (legParamBase 2)),
      PathGroup.conjPath η (PathGroup.map (seamInCore barFortyFiveSeamPair 1) (legParamBase 2)
        (pathClass (circleFiberAt (legParamBase 2)))) = pathClass oLoopX5 ∧
      PathGroup.conjPath η (PathGroup.map (seamInCore barFortyFiveSeamPair 1) (legParamBase 2)
        (pathClass (legSectionLoop 2))) =
          (pathClass oLoopP * pathClass oLoopQ * pathClass oLoopY)⁻¹ := by
  let η := cReferenceTail.trans cOuterChartTail
  refine ⟨η, ?_, ?_⟩
  · change PathGroup.conjPath (cReferenceTail.trans cOuterChartTail)
      (PathGroup.map cCoreMap (legParamBase 2) (pathClass (circleFiberAt (legParamBase 2)))) = _
    rw [PathGroup.conjPath_trans, cOuter_fiber_transport]
    exact cReference_basing
  · have heq : η = cOuterBaseTail.trans (cOuterWhisker.trans cOuterMoveInO) :=
      Path.ext (funext fun _ ↦ rfl)
    change PathGroup.conjPath η
      (PathGroup.map cCoreMap (legParamBase 2) (pathClass (legSectionLoop 2))) = _
    rw [heq, PathGroup.conjPath_trans, PathGroup.conjPath_trans, cOuterMove_transport,
      cOuterLocal_basing]
    exact cOuterGlobal_basing


/-- Both basings persist in bar 45, supplying the external cuff comparisons in
`barFortyFive_globalTransport` (X l.800–811). -/
theorem barFortyFive_externalBasing (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    let S := barFortyFiveSeamPair
    let f := coreMap S H a b
    ∃ η : Path oBase (seamInCore S 1 (legParamBase 2)),
      PathGroup.conjPath (η.map f.continuous) (seamFiberClass S H a b 1 (legParamBase 2)) =
        PathGroup.map f oBase (pathClass oLoopX5) ∧
      PathGroup.conjPath (η.map f.continuous) (seamLegClass S H a b 1 2) =
        PathGroup.map f oBase ((pathClass oLoopP * pathClass oLoopQ * pathClass oLoopY)⁻¹) := by
  obtain ⟨η, hf, hz⟩ := seamFive_externalBasing
  let i := PathGroup.map (coreMap barFortyFiveSeamPair H a b) oBase
  have hf' := congrArg i hf
  have hz' := congrArg i hz
  rw [PathGroup.map_conjPath, ← MonoidHom.comp_apply, ← PathGroup.map_comp,
    PathGroup.map_pathClass] at hf' hz'
  exact ⟨η, hf', hz'⟩

end ExoticS4.KnotBar
