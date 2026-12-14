import ExoticS4.Paper.Manifold.SatelliteFullOuterSeamSourceCalibration
import ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialOpenOuterWall

/-!
# Smooth wall-side continuation at the full outer seam

The signed outer seam has a smooth wall-side continuation through the zero
rim in the original normalized pants
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883).
-/

open TauCeti Set Topology TopologicalSpace Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open BarAtlas CornerRounding DrilledTube SeparatingSlit EndPantsAnnuli AnnulusEndpoint
open StandardMarking EndPantsAnnuli.RadialCollar

attribute [local instance] finrank_real_complex_fact'

private abbrev OuterWallModel := (𝓡 1).prod 𝓘(ℝ, ℝ)
private abbrev PlaneDiff := ℂ ≃ₘ[ℝ] ℂ

open private width width_gt turn turn_end wallQ
  from ExoticS4.Paper.Manifold.SatelliteRoundedCuff
open private trace from ExoticS4.Paper.Manifold.SatelliteCutPantsStrips
open private wallHeightTranslate
  from ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialOpenOuterWall
open private radius_disk_eq from ExoticS4.Paper.Manifold.SatelliteEndPantsAnnuli

private def wallPositiveExtension (s : I) (v : ℝ) : ℝ :=
  (1 - s.val) * v + s.val * (v * Real.smoothTransition (32 * v - 1))

private def wallTurnExtension (n : ℤ) (s : I) (t : ℝ) : ℝ :=
  windingRate true n *
    ((width * t - wallPositiveExtension s (width * t)) -
      (width * (1 - t) - wallPositiveExtension s (width * (1 - t))))

private theorem wallTurnExtension_eq (n : ℤ) (s t : I) :
    wallTurnExtension n s t.val = turn n s t := by
  have hw : 0 ≤ width := by linarith [width_gt]
  unfold wallTurnExtension turn positive wallPositiveExtension
  simp only [max_eq_left (mul_nonneg hw t.property.1),
    max_eq_left (mul_nonneg hw (sub_nonneg.mpr t.property.2))]

private def wallPhaseExtension (n : ℤ) (s : I) (t : ℝ) : Circle :=
  Circle.exp (n * (2 * Real.pi) * (1 - t)) * Circle.exp (wallTurnExtension n s t)

private theorem wallPhaseExtension_smooth (n : ℤ) (s : I) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (wallPhaseExtension n s) := by
  have ht : ContDiff ℝ ∞ (wallTurnExtension n s) := by
    unfold wallTurnExtension wallPositiveExtension
    fun_prop
  unfold wallPhaseExtension
  exact (contMDiff_circleExp.comp (ContDiff.contMDiff (by fun_prop))).mul
    (contMDiff_circleExp.comp ht.contMDiff)

private theorem wallPhaseExtension_inv (n : ℤ) (s : I) (w : Circle) (t : I) :
    (wallPhaseExtension n s t.val)⁻¹ * w = fullOuterSeamUnwoundPhase n s w t := by
  rw [wallPhaseExtension, wallTurnExtension_eq, mul_inv_rev, mul_assoc]
  rfl

private def wallPhaseShear (n : ℤ) (s : I) :
    (Circle × ℝ) ≃ₘ⟮OuterWallModel, OuterWallModel⟯ (Circle × ℝ) where
  toFun x := ((wallPhaseExtension n s x.2)⁻¹ * x.1, x.2)
  invFun x := (wallPhaseExtension n s x.2 * x.1, x.2)
  left_inv x := by simp
  right_inv x := by simp
  contMDiff_toFun := (((wallPhaseExtension_smooth n s).comp contMDiff_snd).inv.mul
    contMDiff_fst).prodMk contMDiff_snd
  contMDiff_invFun := (((wallPhaseExtension_smooth n s).comp contMDiff_snd).mul
    contMDiff_fst).prodMk contMDiff_snd

private def wallHeight (e : Bool) : ℝ ≃ₘ[ℝ] ℝ where
  toFun d := if e then 1 - d / width else d / width
  invFun t := if e then (1 - t) * width else t * width
  left_inv d := by
    have hw : width ≠ 0 := by linarith [width_gt]
    cases e <;> simp [hw]
  right_inv t := by
    have hw : width ≠ 0 := by linarith [width_gt]
    cases e <;> simp [hw]
  contMDiff_toFun := by
    apply ContDiff.contMDiff
    change ContDiff ℝ ∞ (fun d : ℝ ↦ if e then 1 - d / width else d / width)
    cases e <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> fun_prop
  contMDiff_invFun := by
    apply ContDiff.contMDiff
    change ContDiff ℝ ∞ (fun t : ℝ ↦ if e then (1 - t) * width else t * width)
    cases e <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> fun_prop

private theorem wallHeight_eq (e : Bool) (q : fullOuterSeamDomain) (hd : 0 ≤ q.val.2) :
    wallHeight e q.val.2 = (fullOuterSeamWallHeight e q hd).val := by
  rw [fullOuterSeamWallHeight_val]
  rfl

/-- The extension from native phase and signed depth to the opened strip
undoes winding and rounding, changes to the ray from the corresponding
puncture, and translates the affine wall height by one half
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def fullOuterWallStripDiffeomorph (e b : Bool) (n : ℤ) (s : I) :
    (Circle × ℝ) ≃ₘ⟮OuterWallModel, OuterWallModel⟯ (Circle × ℝ) :=
  (((Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr (wallHeight e)).trans
    (wallPhaseShear n s)).trans
      ((rimAngleDiffeomorph b).symm.prodCongr wallHeightTranslate.symm)

/-- Given a point of nonnegative signed depth, the strip-coordinate extension agrees with
the native wall parameters, including at the zero rim
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem fullOuterWallStripDiffeomorph_apply_wall (e b : Bool) (n : ℤ) (s : I)
    (q : fullOuterSeamDomain) (hd : 0 ≤ q.val.2) :
    let t := fullOuterSeamWallHeight e q hd
    fullOuterWallStripDiffeomorph e b n s q.val =
      ((rimAngleDiffeomorph b).symm (fullOuterSeamUnwoundPhase n s q.val.1 t),
        t.val - 1 / 2) := by
  intro t
  change ((rimAngleDiffeomorph b).symm
    ((wallPhaseExtension n s (wallHeight e q.val.2))⁻¹ * q.val.1),
    wallHeight e q.val.2 - 1 / 2) = _
  rw [show wallHeight e q.val.2 = t.val from wallHeight_eq e q hd, wallPhaseExtension_inv]

private theorem openRimParam_wall (x : Ioo (-(2 : ℝ)) 2) (t : I)
    (hx : x.val = t.val - 1 / 2) : (openRimParam x).val = (1, t) := by
  have hl := t.property.1
  have hu := t.property.2
  apply Prod.ext
  · exact (openRimParam_outer _).mpr (abs_le.mpr ⟨by linarith, by linarith⟩)
  · apply Subtype.ext
    change (trace x.val).2 = t.val
    rw [trace, ite_eq_right (by linarith : ¬ x.val ≤ -(3 / 2))]
    split_ifs <;> dsimp only <;> linarith

private theorem closedOuterWall_place (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool)
    (x : openStripParameters b) (t : I) (hx : x.val.2 = t.val - 1 / 2)
    (hw : facing b x.val.1 < 1 / 4) :
    (stripHomeomorph p hp n b (toStripSide b x)).val =
      placementHomeomorph p hp n (wallQ (rimAngleDiffeomorph b x.val.1) t) := by
  apply (placementHomeomorph p hp n).symm.injective
  rw [Homeomorph.symm_apply_apply, Subtype.ext_iff, strip_coordinates,
    openRimParam_wall _ t hx]
  refine Prod.ext (Subtype.ext ?_) rfl
  change (halfAnnulus b (x.val.1, 1)).val.val =
    2 * (rimAngleDiffeomorph b x.val.1 : ℂ)
  rw [halfAnnulus_outer, rimAngleDiffeomorph_coe]
  have hr : outerRadius b x.val.1 = rimRadius b x.val.1 :=
    (radius_disk_eq b x.val.1).mpr ((chord_lt_rimSlope_iff b x.val.1).mpr hw).le
  rw [hr]
  ring

/-- The open full-seam domain on which the extended wall coordinates
belong to the selected opened pants
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def outerSeamWallBranchDomain (e b : Bool) (n : ℤ) (s : I) : Opens fullOuterSeamDomain :=
  ⟨(fun q : fullOuterSeamDomain ↦ fullOuterWallStripDiffeomorph e b n s q.val) ⁻¹'
    (openStripParameters b : Set _),
    (openStripParameters b).isOpen.preimage
      ((fullOuterWallStripDiffeomorph e b n s).continuous.comp continuous_subtypeVal)⟩

private def wallBranchStrip (e b : Bool) (n : ℤ) (s : I) (q : outerSeamWallBranchDomain e b n s) :
    openStripParameters b :=
  ⟨fullOuterWallStripDiffeomorph e b n s q.val.val, q.property⟩

/-- Given a plane diffeomorphism fixing `0` and `1`, the wall branch extends into the normalized
source pants on an open neighborhood of each regular point of the zero rim
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def outerSeamWallBranch (e b : Bool) (n : ℤ) (s : I) (E : PlaneDiff)
    (h₀ : E 0 = 0) (h₁ : E 1 = 1) (q : outerSeamWallBranchDomain e b n s) : planarPants :=
  normalizedStripPoint E h₀ h₁ b (wallBranchStrip e b n s q)

/-- Given a plane diffeomorphism fixing `0` and `1`, the wall branch is a local diffeomorphism
in the opened-pants coordinates, including at zero signed depth
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem outerSeamWallBranch_local (e b : Bool) (n : ℤ) (s : I) (E : PlaneDiff)
    (h₀ : E 0 = 0) (h₁ : E 1 = 1) :
    IsLocalDiffeomorph OuterWallModel 𝓘(ℝ, ℂ) ∞ (outerSeamWallBranch e b n s E h₀ h₁) := by
  intro q
  have hf := (isLocalDiffeomorph_subtype_val («I» := OuterWallModel) (n := ∞) q).comp
    (hg := isLocalDiffeomorph_subtype_val («I» := OuterWallModel) (n := ∞) q.val)
  have hc := hf.comp (hg := (fullOuterWallStripDiffeomorph e b n s).isLocalDiffeomorph _)
  have hh : IsLocalDiffeomorphAt OuterWallModel OuterWallModel ∞ (wallBranchStrip e b n s) q :=
    IsLocalDiffeomorphAt.of_comp_left (f := Subtype.val) hc (isLocalDiffeomorph_subtype_val _)
      (((fullOuterWallStripDiffeomorph e b n s).continuous.comp
        (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _).continuousAt
  exact hh.comp (hg := normalizedStripPoint_local E h₀ h₁ b _)

set_option maxRecDepth 4096 in
/-- Given a plane diffeomorphism fixing `0` and `1`, the smooth extension agrees with the normalized
pants replacement for the inverse rescaled source on the nonnegative wall side, including at
the regular zero rim
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem outerSeamWallBranch_eq_replacement (p : ℕ) (hp : Odd p) (e b : Bool)
    (n : ℤ) (s : I) (E : PlaneDiff) (h₀ : E 0 = 0) (h₁ : E 1 = 1)
    (q : outerSeamWallBranchDomain e b n s) (hd : 0 ≤ q.val.val.2) :
    q.val ∈ (fullOuterSeamPantsReplacement p hp e b n s E).source ∧
      fullOuterSeamPantsReplacement p hp e b n s E q.val =
        outerSeamWallBranch e b n s E h₀ h₁ q := by
  let t := fullOuterSeamWallHeight e q.val hd
  let w := fullOuterSeamUnwoundPhase n s q.val.val.1 t
  let x := wallBranchStrip e b n s q
  let C := normalizedChart p hp n s b E
  let z := outerSeamWallBranch e b n s E h₀ h₁ q
  have hx : x.val = ((rimAngleDiffeomorph b).symm w, t.val - 1 / 2) :=
    fullOuterWallStripDiffeomorph_apply_wall e b n s q.val hd
  have ht : |x.val.2| ≤ 1 / 2 := by
    rw [hx, abs_le]
    constructor <;> linarith [t.property.1, t.property.2]
  have hw : facing b x.val.1 < 1 / 4 :=
    lt_of_not_ge fun h ↦ x.property.2 ⟨h, ht⟩
  have he : C.symm z.val = fullOuterSeamSourcePoint p hp e n s q.val := by
    change (normalizedChart p hp n s b E).symm (normalizedStripPoint E h₀ h₁ b x).val = _
    rw [normalizedChart_strip_symm, closedOuterWall_place p hp n b x t (congrArg Prod.snd hx) hw,
      fullOuterSeamSourcePoint_wall p hp e n s q.val hd]
    change physicalAmbient p hp n s
      (placementHomeomorph p hp n (wallQ (rimAngleDiffeomorph b x.val.1) t)) =
        physicalAmbient p hp n s (placementHomeomorph p hp n (wallQ w t))
    rw [show x.val.1 = (rimAngleDiffeomorph b).symm w from congrArg Prod.fst hx,
      (rimAngleDiffeomorph b).apply_symm_apply]
  have hz : z.val ∈ C.target := by
    rw [normalizedChart_target p hp n s b E h₀ h₁]
    exact z.property
  have hq : q.val ∈ (fullOuterSeamPantsReplacement p hp e b n s E).source := by
    rw [fullOuterSeamPantsReplacement_source p hp e b n s E h₀ h₁]
    change fullOuterSeamSourcePoint p hp e n s q.val ∈ C.source
    rw [← he]
    exact C.map_target hz
  refine ⟨hq, Subtype.ext ?_⟩
  rw [fullOuterSeamPantsReplacement_val p hp e b n s E hq, ← he]
  exact C.right_inv hz

/-- Given a point at zero signed depth, the full wall extension retains the native phase
before changing to the direction of a ray from the puncture
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem fullOuterWallStripDiffeomorph_apply_zero (e b : Bool) (n : ℤ) (s : I)
    (q : fullOuterSeamDomain) (hd : q.val.2 = 0) :
    fullOuterWallStripDiffeomorph e b n s q.val =
      ((rimAngleDiffeomorph b).symm q.val.1, (endpointHeight e : ℝ) - 1 / 2) := by
  have ht : fullOuterSeamWallHeight e q (le_of_eq hd.symm) = endpointHeight e := by
    apply Subtype.ext
    rw [fullOuterSeamWallHeight_val, hd]
    cases e <;> norm_num [endpointHeight]
  rw [fullOuterWallStripDiffeomorph_apply_wall e b n s q (le_of_eq hd.symm), ht]
  have hturn : turn n s (endpointHeight e) = 0 :=
    turn_end n s _ (by cases e <;> simp [endpointHeight])
  congr 2
  rw [fullOuterSeamUnwoundPhase, hturn, Circle.exp_zero, inv_one, one_mul]
  cases e <;> simp [endpointHeight]

private theorem inverseRimAngle_facing (b : Bool) (w : Circle)
    (hw : if b then 1 / 4 < (w : ℂ).re else (w : ℂ).re < 1 / 4) :
    facing b ((rimAngleDiffeomorph b).symm w) < 1 / 4 := by
  have hre : (2 * (w : ℂ)).re = 2 * (w : ℂ).re := Complex.re_ofReal_mul _ _
  have hhalf : inHalf b (2 * (w : ℂ)) := by
    cases b <;> simp only [inHalf, Bool.false_eq_true, ite_false, ite_true] at hw ⊢ <;>
      rw [hre] <;> linarith
  let a : halfPants b := ⟨outerCuff w, hhalf⟩
  obtain ⟨⟨u, v⟩, hv⟩ := (halfAnnulus b).surjective a
  have he : (halfAnnulus b (u, v)).val.val = 2 * (w : ℂ) :=
    congrArg (fun z : halfPants b ↦ z.val.val) hv
  have hvone : v = 1 := by
    by_contra hvn
    have hh := (halfAnnulus_before_outer b u hvn).1
    rw [he] at hh
    exact hh.ne (by simp)
  subst v
  have hu : facing b u < 1 / 4 := by
    apply lt_of_not_ge
    intro h
    have heq := (halfAnnulus_on_chord b u).mpr h
    rw [he, hre] at heq
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw <;> linarith
  have heq : rimAngleDiffeomorph b u = w := by
    apply Subtype.ext
    have hr : outerRadius b u = rimRadius b u :=
      (radius_disk_eq b u).mpr ((chord_lt_rimSlope_iff b u).mpr hu).le
    rw [rimAngleDiffeomorph_coe, ← hr, ← halfAnnulus_outer, he]
    ring
  rwa [← heq, (rimAngleDiffeomorph b).symm_apply_apply]

/-- Given a point at zero signed depth whose native phase is strictly on the chosen side of the
separating chord, the point belongs to the domain of the smooth wall extension
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem outerSeamWallBranchDomain_mem_zero (e b : Bool) (n : ℤ) (s : I)
    (q : fullOuterSeamDomain) (hd : q.val.2 = 0)
    (hw : if b then 1 / 4 < (q.val.1 : ℂ).re else (q.val.1 : ℂ).re < 1 / 4) :
    q ∈ outerSeamWallBranchDomain e b n s := by
  change fullOuterWallStripDiffeomorph e b n s q.val ∈ openStripParameters b
  rw [fullOuterWallStripDiffeomorph_apply_zero e b n s q hd]
  refine ⟨?_, fun hh ↦ (inverseRimAngle_facing b q.val.1 hw).not_ge hh.1⟩
  cases e <;> norm_num [endpointHeight]

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
