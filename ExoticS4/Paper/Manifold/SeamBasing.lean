import ExoticS4.Paper.Manifold.BarSelfTransport
import ExoticS4.Paper.Manifold.OSpaceBundleRel
import ExoticS4.Paper.Manifold.SeamBarCollars

/-!
# Based loops on the stationary ends

The regular fiber of the stationary C end is the based loop `x₅` of
Table 1 (X l.509–512, 589, 733–743). The comparison uses the positive
circle and the actual tapered collar used to attach bar 45.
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

end ExoticS4.KnotBar
