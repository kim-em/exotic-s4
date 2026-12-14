import ExoticS4.Paper.Manifold.SatelliteIntrinsicPunctureWalls
import ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialEndPantsLocal
import ExoticS4.Paper.Manifold.SatelliteIntrinsicSmoothSelfBandCorrection

/-!
# The normalized comparison on the open puncture walls

The two open halves of each puncture wall retain the original meridian angle
and height. Their normalized pants coordinates are given by smooth polar
coordinates, the pants Möbius map, and a plane diffeomorphism fixing `0` and `1`.

The wall coordinates and corrections implement the genus-two marking and
the decomposition of the knot-bar boundary into strand annuli and a
four-holed sphere (Paper X, §2.2, lines 649–656, and §2.4, lines 857–875).
-/

open TauCeti Set Filter Topology TopologicalSpace Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open BarAtlas EndPantsAnnuli SeparatingSlit DrilledTube CornerRounding StandardMarking
open private stripPlane from ExoticS4.Paper.Manifold.SatelliteCutPantsPlane
open private logTime logTime_local from
  ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialEndPantsLocal
open private isClosed_closedSelfBand from
  ExoticS4.Paper.Manifold.SatelliteSelfBandHeightHomeomorph

attribute [local instance] finrank_real_complex_fact'

private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev PlaneDiff := ℂ ≃ₘ[ℝ] ℂ

/-- The selected half of the puncture wall, with endpoints and the central
meridian omitted (X, lines 649–656 and 857–875). -/
def punctureWallHalf (upper : Bool) : Opens (Circle × outsideHeights) :=
  ⟨{q | onBank upper q.2.val}, by
    have hc : Continuous (fun q : Circle × outsideHeights ↦ q.2.val) :=
      continuous_subtypeVal.comp continuous_snd
    cases upper
    · exact isOpen_lt hc continuous_const
    · exact isOpen_lt continuous_const hc⟩

private def wallHalfAxial (upper : Bool) (t : ℝ) : ℝ :=
  (if upper then 5 / 2 else -3 / 2) - t

private def wallHalfAxialDiff (upper : Bool) : ℝ ≃ₘ[ℝ] ℝ where
  toFun := wallHalfAxial upper
  invFun := wallHalfAxial upper
  left_inv t := by unfold wallHalfAxial; ring
  right_inv t := by unfold wallHalfAxial; ring
  contMDiff_toFun := (contDiff_const.sub contDiff_id).contMDiff
  contMDiff_invFun := (contDiff_const.sub contDiff_id).contMDiff

private theorem wallHalfAxial_range (upper : Bool) (x : punctureWallHalf upper) :
    wallHalfAxial upper x.val.2.val ∈ Ioo (-(2 : ℝ)) 2 := by
  have ht := x.val.2.property
  have hx : onBank upper x.val.2.val := x.property
  cases upper <;> simp [wallHalfAxial, onBank] at hx ⊢ <;> constructor <;> linarith [ht.1, ht.2]

private def wallHalfLevel (upper : Bool) (x : punctureWallHalf upper) : Height :=
  ⟨wallHalfAxial upper x.val.2.val, wallHalfAxial_range upper x⟩

private def wallHalfStrip (b upper : Bool) (x : punctureWallHalf upper) : stripSide b :=
  ⟨(x.val.1, wallHalfLevel upper x), by
    rintro ⟨_, hh⟩
    have h := abs_le.mp hh
    have ht := x.val.2.property
    cases upper
    · change -(1 / 2) ≤ -3 / 2 - x.val.2.val ∧ _ at h
      linarith [ht.1]
    · change _ ∧ 5 / 2 - x.val.2.val ≤ 1 / 2 at h
      linarith [ht.2]⟩

private theorem wallHalf_rim (upper : Bool) (x : punctureWallHalf upper) :
    (openRimParam (wallHalfLevel upper x)).val =
      (0, (⟨x.val.2.val, x.val.2.property.1.le, x.val.2.property.2.le⟩ : I)) := by
  have ht := x.val.2.property
  cases upper
  · have h := openRimParam_lower (wallHalfLevel false x) (by
      change -3 / 2 - x.val.2.val ≤ -(3 / 2)
      linarith [ht.1])
    refine Prod.ext h.1 (Subtype.ext (h.2.trans ?_))
    change -3 / 2 - (-3 / 2 - x.val.2.val) = x.val.2.val
    ring
  · have h := openRimParam_upper (wallHalfLevel true x) (by
      change 3 / 2 ≤ 5 / 2 - x.val.2.val
      linarith [ht.2])
    refine Prod.ext h.1 (Subtype.ext (h.2.trans ?_))
    change 5 / 2 - (5 / 2 - x.val.2.val) = x.val.2.val
    ring

private def wallSectorPoint (b upper : Bool) (x : punctureWallHalf upper) : sectorPants :=
  stripPlane b (wallHalfStrip b upper x)

private theorem wallSectorPoint_local (b upper : Bool) (x : punctureWallHalf upper) :
    IsLocalDiffeomorphAt CylinderModel 𝓘(ℝ, ℂ) ∞
      (fun q ↦ (wallSectorPoint b upper q).val) x := by
  let t := wallHalfLevel upper x
  have ht := ((isLocalDiffeomorph_subtype_val (U := outsideHeights) x.val.2).comp
    (hg := (wallHalfAxialDiff upper).isLocalDiffeomorph x.val.2.val)).comp
      (hg := logTime_local t.property)
  have hc := (isLocalDiffeomorph_subtype_val («I» := CylinderModel) x).comp
    (hg := ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph x.val.1).prodMap ht)
  have hp := hc.comp (hg := isLocalDiffeomorph_polar (V := ℂ) _)
  let d : ℂ ≃ₘ[ℝ] ℂ := if b then
    (ContinuousLinearEquiv.neg ℝ : ℂ ≃L[ℝ] ℂ).toDiffeomorph else Diffeomorph.refl _ _ _
  have he : (fun q : punctureWallHalf upper ↦ (wallSectorPoint b upper q).val) =
      d ∘ TauCeti.polar ∘ Prod.map (id : Circle → Circle)
        (logTime ∘ wallHalfAxial upper ∘ (Subtype.val : outsideHeights → ℝ)) ∘ Subtype.val := by
    funext q
    let l := wallHalfLevel upper q
    have hr : 0 < (2 + l.val) / (2 - l.val) :=
      div_pos (by linarith [l.property.1]) (by linarith [l.property.2])
    change (endRadius l : ℂ) * (markedAngle b q.val.1 : ℂ) =
      d (Real.exp ((1 + Real.log ((2 + l.val) / (2 - l.val))) - 1) • (q.val.1 : ℂ))
    rw [add_sub_cancel_left, Real.exp_log hr, Complex.real_smul]
    cases b <;> simp [d, markedAngle, endRadius, l]
  rw [he]
  exact hp.comp (hg := d.isLocalDiffeomorph _)

variable (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)

private def roundedWallPoint (b upper : Bool) (x : punctureWallHalf upper) : boundaryFaces p hp :=
  physicalAmbient p hp n s (stripHomeomorph p hp n b (wallHalfStrip b upper x)).val

private theorem roundedWallPoint_mem (b upper : Bool) (E : PlaneDiff) (x : punctureWallHalf upper) :
    roundedWallPoint p hp n s b upper x ∈ (normalizedChart p hp n s b E).source := by
  rw [normalizedChart_source]
  exact (roundCutSide p hp n s b (stripHomeomorph p hp n b (wallHalfStrip b upper x))).property

/-- Given a planar diffeomorphism `E` fixing `0` and `1`, take the normalized
open pants coordinate on either half of a puncture wall
(X, lines 649–656 and 857–875). -/
def normalizedPunctureWallPoint (b upper : Bool) (E : PlaneDiff)
    (h₀ : E 0 = 0) (h₁ : E 1 = 1) (x : punctureWallHalf upper) : planarPants :=
  ⟨normalizedChart p hp n s b E (roundedWallPoint p hp n s b upper x), by
    change _ ∈ PantsShear.pants
    rw [← normalizedChart_target p hp n s b E h₀ h₁]
    exact (normalizedChart p hp n s b E).map_source (roundedWallPoint_mem p hp n s b upper E x)⟩

set_option maxRecDepth 4096 in
/-- Given a planar diffeomorphism `E` fixing `0` and `1`, the normalized coordinate
on either puncture wall half is a smooth local diffeomorphism into the model
pants (X, lines 649–656 and 857–875). -/
theorem normalizedPunctureWallPoint_local (b upper : Bool) (E : PlaneDiff)
    (h₀ : E 0 = 0) (h₁ : E 1 = 1) (x : punctureWallHalf upper) :
    IsLocalDiffeomorphAt CylinderModel 𝓘(ℝ, ℂ) ∞
      (normalizedPunctureWallPoint p hp n s b upper E h₀ h₁) x := by
  let Z := normalizedPunctureWallPoint p hp n s b upper E h₀ h₁
  have h := wallSectorPoint_local b upper x
  have hS : IsLocalDiffeomorphAt CylinderModel 𝓘(ℝ, ℂ) ∞ (wallSectorPoint b upper) x :=
    IsLocalDiffeomorphAt.of_comp_left (f := Subtype.val) h (isLocalDiffeomorph_subtype_val _)
      (IsInducing.subtypeVal.continuousAt_iff.mpr h.contMDiffAt.continuousAt)
  have hP := (hS.comp (hg := sectorPantsDiffeomorph.isLocalDiffeomorph _)).comp
    (hg := ProductBar.pantsMobius.isLocalDiffeomorph _)
  have hE := (hP.comp (hg := isLocalDiffeomorph_subtype_val _)).comp (hg := E.isLocalDiffeomorph _)
  have he : (Subtype.val : planarPants → ℂ) ∘ Z =
      E ∘ Subtype.val ∘ ProductBar.pantsMobius ∘ sectorPantsDiffeomorph ∘
        wallSectorPoint b upper := by
    funext q
    let v := wallHalfStrip b upper q
    let y := stripHomeomorph p hp n b v
    change E (planarChart p hp n b
        ((physicalAmbient p hp n s).symm (physicalAmbient p hp n s y.val))) = _
    rw [Homeomorph.symm_apply_apply, planarChart_apply p hp n b y]
    apply congrArg E
    simp [wallSectorPoint, planarEquiv, y, v]
  rw [← he] at hE
  exact IsLocalDiffeomorphAt.of_comp_left (f := Subtype.val) hE
    (isLocalDiffeomorph_subtype_val _)
    (IsInducing.subtypeVal.continuousAt_iff.mpr hE.contMDiffAt.continuousAt)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
-- Comparing native subtypes unfolds the product-boundary placement.
private theorem radialRescaledPhysicalBoundary_punctureWall (b upper : Bool)
    (x : punctureWallHalf upper) :
    radialRescaledPhysicalBoundary p hp n s (roundedWallPoint p hp n s b upper x) =
      placementHomeomorph p hp n (punctureWallCoordinates b x.val) := by
  let a := punctureWallCoordinates b x.val
  let P := placementHomeomorph p hp n
  let y := (stripHomeomorph p hp n b (wallHalfStrip b upper x)).val
  have ha : (P.symm y).val = a.val := by
    have h := strip_coordinates p hp n b (wallHalfStrip b upper x)
    change (P.symm y).val = ((halfAnnulus b (x.val.1, (openRimParam
      (wallHalfLevel upper x)).val.1)).val, (openRimParam (wallHalfLevel upper x)).val.2) at h
    rw [wallHalf_rim] at h
    exact h.trans (punctureWallCoordinates_val b x.val).symm
  have hy : P a = y := P.eq_symm_apply.mp (Subtype.ext ha.symm)
  have hf : radialProductBoundaryWith innerRadialParameterChange a = a := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    change radialPantsWith innerRadialParameterChange a.val.1 = a.val.1
    rw [show a.val = _ from punctureWallCoordinates_val b x.val,
      radialPants_halfWith, innerRadialParameterChange.zero, smoothHalfAnnulus_inner]
  have hn : ‖a.val.1.val‖ ≤ 15 / 8 := by
    rw [show a.val = _ from punctureWallCoordinates_val b x.val, halfAnnulus_inner]
    apply (norm_add_le _ _).trans
    cases b <;> norm_num [EndPantsAnnuli.center]
  let A := physicalAmbient p hp n s
  let F := radialPhysicalBoundaryWith innerRadialParameterChange p hp n s
  change F (A y) = P a
  calc
    F (A y) = F (A (P a)) := congrArg (F ∘ A) hy.symm
    _ = A (P (radialProductBoundaryWith innerRadialParameterChange a)) :=
      radialPhysicalBoundary_placedWith innerRadialParameterChange p hp n s a
    _ = A (P a) := congrArg (A ∘ P) hf
    _ = P a := physicalAmbient_fixed_inner p hp n s a hn

private abbrev IntrinsicBoundary := ↥((𝓡∂ 3).boundary (Bar p hp))

/-- The compact bar atlas used by its intrinsic boundary (X, lines 861–867). -/
local instance normalizedWallBarChart : ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) :=
  barChartedSpace p hp
local instance normalizedWallBarManifold : IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) :=
  barIsManifold p hp
local instance normalizedWallBoundaryManifold : IsManifold (𝓡 2) ∞ (IntrinsicBoundary p hp) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev StandardPantsFormula (E : Bool → PlaneDiff)
    (H : MarkedSurface ≃ₜ IntrinsicBoundary p hp) :=
  ∀ (i : Fin 2) (z : planarPants), physicalBar p hp (H (pantsInclusion i z)).val =
    (radialRescaledPhysicalBoundary p hp n s
      ((normalizedChart p hp n s (decide (i = 1)) (E (decide (i = 1)))).symm z.val)).val

/-- Given plane diffeomorphisms `E` fixing `0` and `1` and a homeomorphism `H`
satisfying the normalized radial formula on the open pants, the comparison
agrees with the original meridian and height parametrization on either half
of each puncture wall (X, lines 649–656 and 857–875). -/
theorem intrinsicRadialRescaledPunctureWall_eq
    (E : Bool → PlaneDiff) (hE : ∀ b, E b 0 = 0 ∧ E b 1 = 1)
    (H : MarkedSurface ≃ₜ IntrinsicBoundary p hp) (hH : StandardPantsFormula p hp n s E H)
    (i : Fin 2) (upper : Bool) (x : punctureWallHalf upper) :
    let b := decide (i = 1)
    let z := normalizedPunctureWallPoint p hp n s b upper (E b) (hE b).1 (hE b).2 x
    H (pantsInclusion i z) = (punctureWallDiffeomorph p hp n b x.val).val := by
  let b := decide (i = 1)
  let z := normalizedPunctureWallPoint p hp n s b upper (E b) (hE b).1 (hE b).2 x
  apply (physicalBoundary p hp).injective
  apply Subtype.ext
  change physicalBar p hp (H (pantsInclusion i z)).val =
    (physicalBoundary p hp (punctureWallDiffeomorph p hp n b x.val).val).val
  rw [hH, punctureWallDiffeomorph_physical]
  have hz : (normalizedChart p hp n s b (E b)).symm z.val = roundedWallPoint p hp n s b upper x :=
    (normalizedChart p hp n s b (E b)).left_inv (roundedWallPoint_mem p hp n s b upper (E b) x)
  rw [hz, radialRescaledPhysicalBoundary_punctureWall]

private def openWallPantsChart (i : Fin 2) :
    PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) MarkedSurface ℂ ∞ where
  toPartialEquiv := (markedPantsChart i).toPartialEquiv
  open_source := (markedPantsChart i).open_source
  open_target := (markedPantsChart i).open_target
  contMDiffOn_toFun := markedPantsChart_smooth i
  contMDiffOn_invFun := markedPantsChart_symm_smooth i

private theorem openWallPantsInclusion_local (i : Fin 2) (z : planarPants) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (pantsInclusion i) z := by
  have hz : z.val ∈ (openWallPantsChart i).symm.source := by
    change z.val ∈ (markedPantsChart i).target
    rw [markedPantsChart_target]
    exact z.property
  have h := (isLocalDiffeomorph_subtype_val z).comp
    (hg := PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ (openWallPantsChart i).symm hz)
  exact h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ (markedPantsChart_symm_apply i w).symm)

/-- Given plane diffeomorphisms `E` fixing `0` and `1` and a homeomorphism `H`
satisfying the normalized radial formula on the open pants, the comparison is
a smooth local diffeomorphism at every puncture-wall point away from the end
circles and central self cuffs (X, lines 649–656 and 857–875). -/
theorem intrinsicRadialRescaledPunctureWall_local
    (E : Bool → PlaneDiff) (hE : ∀ b, E b 0 = 0 ∧ E b 1 = 1)
    (H : MarkedSurface ≃ₜ IntrinsicBoundary p hp) (hH : StandardPantsFormula p hp n s E H)
    (i : Fin 2) (upper : Bool) (x : punctureWallHalf upper) :
    let b := decide (i = 1)
    let z := normalizedPunctureWallPoint p hp n s b upper (E b) (hE b).1 (hE b).2 x
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ H (pantsInclusion i z) := by
  let b := decide (i = 1)
  let Z := normalizedPunctureWallPoint p hp n s b upper (E b) (hE b).1 (hE b).2
  let D := punctureWallDiffeomorph p hp n b
  let target (q : punctureWallHalf upper) : IntrinsicBoundary p hp := (D q.val).val
  have he : H ∘ (pantsInclusion i ∘ Z) = target :=
    funext (intrinsicRadialRescaledPunctureWall_eq p hp n s E hE H hH i upper)
  have ht : IsLocalDiffeomorphAt CylinderModel (𝓡 2) ∞ target x :=
    ((isLocalDiffeomorph_subtype_val («I» := CylinderModel) x).comp
      (hg := D.isLocalDiffeomorph x.val)).comp (hg := isLocalDiffeomorph_subtype_val _)
  have hs := (normalizedPunctureWallPoint_local p hp n s b upper (E b) (hE b).1 (hE b).2 x).comp
    (hg := openWallPantsInclusion_local i (Z x))
  exact IsLocalDiffeomorphAt.of_comp_right (e := pantsInclusion i ∘ Z) (f := H) (he.symm ▸ ht) hs

private theorem selfBandHeightSupport_subset_closedBands {δ : Fin 2 → ℝ}
    (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1) :
    selfBandHeightSupport δ ⊆ ⋃ i, closedSelfBand i := by
  intro x hx
  obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.mp hx
  have ht : |q.2| ≤ 1 := (show |q.2| < δ i from hq).le.trans (hδ i).2.le
  exact mem_iUnion.mpr ⟨i, ⟨(q.1, ⟨q.2, abs_le.mp ht⟩), rfl⟩⟩

/-- Given self-band widths `δ i ∈ (0, 1)`, radii `R b ∈ (0, 1 / 15)`, and a
homeomorphism `H` satisfying the radial formula on both self bands, the
corrected comparison is a smooth local diffeomorphism wherever `H` is.
On the open bands this follows from the corrected height formula. On the
complement it follows from agreement on a neighborhood
(X, lines 649–656 and 857–875). -/
theorem intrinsicRadialRescaledSmoothSelfBand_local_of_local {δ : Fin 2 → ℝ}
    (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1) {R : Bool → ℝ}
    (hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15))
    (H : MarkedSurface ≃ₜ IntrinsicBoundary p hp) (hH : RadialRescaledSelfBandFormula p hp n R hR H)
    {x : MarkedSurface} (hx : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ H x) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞
      ((intrinsicSmoothSelfBandCorrection hδ hR).trans H) x := by
  let T := intrinsicSmoothSelfBandCorrection hδ hR
  by_cases hb : x ∈ ⋃ i, closedSelfBand i
  · obtain ⟨i, ⟨⟨w, v⟩, rfl⟩⟩ := mem_iUnion.mp hb
    by_cases hv : v.val ∈ Ioo (-1 : ℝ) 1
    · exact intrinsicRadialRescaledSmoothSelfBand_local p hp n hδ hR H hH i w v.val hv
    · have he : v.val = -1 ∨ v.val = 1 := by
        by_contra! h
        exact hv ⟨lt_of_le_of_ne v.property.1 (Ne.symm h.1), lt_of_le_of_ne v.property.2 h.2⟩
      have hh : δ i < |v.val| := by
        rcases he with he | he <;> rw [he] <;> simpa using (hδ i).2
      have hg := intrinsicSmoothSelfBandCorrection_eventuallyEq_id hδ hR i w v hh
      exact hx.congr_of_eventuallyEq (hg.mono fun y hy ↦ congrArg H hy)
  · have hc : IsClosed (⋃ i, closedSelfBand i) :=
      isClosed_iUnion_of_finite isClosed_closedSelfBand
    have hn : ∀ᶠ y in 𝓝 x, y ∉ ⋃ i, closedSelfBand i := hc.isOpen_compl.mem_nhds hb
    exact hx.congr_of_eventuallyEq (hn.mono fun y hy ↦ congrArg H
      (intrinsicSmoothSelfBandCorrection_of_not_mem hδ hR
        (fun h ↦ hy (selfBandHeightSupport_subset_closedBands hδ h))))

/-- Given self-band widths `δ i ∈ (0, 1)`, radii `R b ∈ (0, 1 / 15)`, plane
diffeomorphisms `E` fixing `0` and `1`, and a homeomorphism `H` satisfying
the radial formulas on the open pants and self bands, the corrected comparison
is a smooth local diffeomorphism at the normalized pants coordinates on both
halves of each open puncture wall (X, lines 649–656 and 857–875). -/
theorem intrinsicRadialRescaledSmoothPunctureWall_local {δ : Fin 2 → ℝ}
    (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1) {R : Bool → ℝ}
    (hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15))
    (E : Bool → PlaneDiff) (hE : ∀ b, E b 0 = 0 ∧ E b 1 = 1)
    (H : MarkedSurface ≃ₜ IntrinsicBoundary p hp) (hH : StandardPantsFormula p hp n s E H)
    (hband : RadialRescaledSelfBandFormula p hp n R hR H)
    (i : Fin 2) (upper : Bool) (x : punctureWallHalf upper) :
    let b := decide (i = 1)
    let z := normalizedPunctureWallPoint p hp n s b upper (E b) (hE b).1 (hE b).2 x
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ ((intrinsicSmoothSelfBandCorrection hδ hR).trans H)
      (pantsInclusion i z) :=
  intrinsicRadialRescaledSmoothSelfBand_local_of_local p hp n hδ hR H hband
    (intrinsicRadialRescaledPunctureWall_local p hp n s E hE H hH i upper x)

/-- Given self-band widths `δ i ∈ (0, 1)`, radii `R b ∈ (0, 1 / 15)`, plane
diffeomorphisms `E` fixing `0` and `1`, and a homeomorphism `H` satisfying
the radial formulas on the open pants and self bands, the corrected comparison
is a smooth local diffeomorphism at the preimage of every interior wall point,
including the central meridian (X, lines 649–656 and 857–875). -/
theorem intrinsicRadialRescaledSmoothPunctureWall_preimage_local {δ : Fin 2 → ℝ}
    (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1) {R : Bool → ℝ}
    (hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15))
    (E : Bool → PlaneDiff) (hE : ∀ b, E b 0 = 0 ∧ E b 1 = 1)
    (H : MarkedSurface ≃ₜ IntrinsicBoundary p hp) (hH : StandardPantsFormula p hp n s E H)
    (hband : RadialRescaledSelfBandFormula p hp n R hR H)
    (i : Fin 2) (q : Circle × outsideHeights) :
    let b := decide (i = 1)
    let T := (intrinsicSmoothSelfBandCorrection hδ hR).trans H
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ T
      (T.symm (punctureWallDiffeomorph p hp n b q).val) := by
  let b := decide (i = 1)
  let T := (intrinsicSmoothSelfBandCorrection hδ hR).trans H
  let y := (punctureWallDiffeomorph p hp n b q).val
  let x := T.symm y
  change IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ T x
  by_cases hx : ∃ (j : Fin 2) (w : Circle) (v : ℝ), v ∈ Ioo (-1) 1 ∧
      cuffInclusion j.castSucc (w, v) = x
  · obtain ⟨j, w, v, hv, he⟩ := hx
    rw [← he]
    exact intrinsicRadialRescaledSmoothSelfBand_local p hp n hδ hR H hband j w v hv
  · have hnot : x ∉ selfBandHeightSupport δ := by
      intro hx'
      obtain ⟨j, ⟨w, v⟩, h, he⟩ := mem_iUnion.mp hx'
      have hv : |v| < 1 := (show |v| < δ j from h).trans (hδ j).2
      exact hx ⟨j, w, v, abs_lt.mp hv, he⟩
    have hTx : T x = H x :=
      congrArg H (intrinsicSmoothSelfBandCorrection_of_not_mem hδ hR hnot)
    have hxy : H.symm y = x := H.symm_apply_eq.mpr ((T.apply_symm_apply y).symm.trans hTx)
    have hheight : q.2.val ≠ 1 / 2 := by
      intro hh
      let v : UnitBandHeight := ⟨0, by norm_num⟩
      let t : selfHeights := ⟨1 / 2, by norm_num⟩
      let w := q.1⁻¹
      have hq : q = (q.1, ⟨t.val, by norm_num [t, outsideHeights]⟩) :=
        Prod.ext rfl (Subtype.ext hh)
      have hy : y = (selfBandDiffeomorph p hp n b (q.1, t)).val :=
        (congrArg (fun z ↦ (punctureWallDiffeomorph p hp n b z).val) hq).trans
          (punctureWallDiffeomorph_middle p hp n b q.1 t)
      have ht : standardSelfHeight (hR b) v = t := by
        apply Subtype.ext
        rw [standardSelfHeight_coe]
        simp [standardSelfHeightReal, v, t]
      have hcenter : H (cuffInclusion i.castSucc (w, 0)) = y := by
        have h := hband i w v
        change H (cuffInclusion i.castSucc (w, 0)) =
          (selfBandDiffeomorph p hp n b (w⁻¹, standardSelfHeight (hR b) v)).val at h
        rw [ht, show w⁻¹ = q.1 from inv_inv q.1, ← hy] at h
        exact h
      exact hx ⟨i, w, 0, by norm_num, (H.eq_symm_apply.mpr hcenter).trans hxy⟩
    let upper := decide (1 / 2 < q.2.val)
    have hb : onBank upper q.2.val := by
      rcases lt_or_gt_of_ne hheight with hl | hu
      · have hh : ¬ 1 / 2 < q.2.val := not_lt_of_ge hl.le
        simpa only [upper, decide_eq_false hh, onBank, Bool.false_eq_true, ite_false] using hl
      · simpa only [upper, decide_eq_true hu, onBank, ite_true] using hu
    let q' : punctureWallHalf upper := ⟨q, hb⟩
    let z := normalizedPunctureWallPoint p hp n s b upper (E b) (hE b).1 (hE b).2 q'
    have hz : pantsInclusion i z = x := by
      have he : H (pantsInclusion i z) = y :=
        intrinsicRadialRescaledPunctureWall_eq p hp n s E hE H hH i upper q'
      exact (H.eq_symm_apply.mpr he).trans hxy
    rw [← hz]
    exact intrinsicRadialRescaledSmoothPunctureWall_local p hp n s hδ hR E hE H hH hband i upper q'

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
