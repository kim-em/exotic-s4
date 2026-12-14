import ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialOpenOuterWall
import ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialOuterSeamStandard
import ExoticS4.Paper.Manifold.SatelliteFullOuterSeamSourceCalibration

/-!
# Smooth end-side germs at the lower outer rim

Paper X, §2.2, lines 652–656, specifies the three cuffs. Section 2.4,
lines 864–883, describes the pants product of the satellite bar and the
separating curve on its boundary. Along the end face, the opened square has
height zero, and its radial parameter is one plus the signed strip offset.
-/

open TauCeti Set Filter Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

set_option maxRecDepth 4096

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open EndPantsAnnuli SeparatingSlit DrilledTube CornerRounding StandardMarking
open AnnulusEndpoint BarAtlas SmoothRadialModel

open private outerSeamLevel outerSeamRadius outerSeamHeight outerSeam_rim outerSeamRadius_ge
  from ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialOuterSeamStandard
open private stripToPolar from ExoticS4.Paper.Manifold.SatelliteCutPantsStrips

/-- Given a meridional phase strictly on the lower pants side of the separating
curve, the opened strip point for the given signed offset (Paper X,
lines 652–656 and 864–883). -/
def lowerEndRimStrip (w : Circle) (hw : (w : ℂ).re < 1 / 4) (d : radialOuterSeamInterval) :
    stripSide false :=
  ⟨(w, outerSeamLevel d), fun h ↦ hw.not_ge h.1⟩

/-- Given a phase strictly on the lower pants side and a nonpositive strip
offset, the rescaled placement has height zero and radial parameter one plus
the offset (for the boundary model of Paper X, lines 864–883). -/
theorem lowerEndRimStrip_placement (p : ℕ) (hp : Odd p) (w : Circle)
    (hw : (w : ℂ).re < 1 / 4) (d : radialOuterSeamInterval) (hd : d.val ≤ 0) :
    let a := (placementHomeomorph p hp 0).symm (radialRescaledPhysicalBoundary p hp 0 0
      (stripHomeomorph p hp 0 false (lowerEndRimStrip w hw d)).val)
    a.val = ((smoothHalfAnnulus false (w, ⟨1 + d.val, by
      constructor <;> linarith [d.property.1]⟩)).val, 0) := by
  let v := stripToPolar false (lowerEndRimStrip w hw d)
  have hv : v.val = ((w, outerSeamRadius d), outerSeamHeight d) := by
    change ((w, (openRimParam (outerSeamLevel d)).val.1),
      (openRimParam (outerSeamLevel d)).val.2) = _
    rw [outerSeam_rim d]
  have hr : 1 / 6 ≤ (v.val.1.2 : ℝ) := by
    rw [hv]
    exact outerSeamRadius_ge d
  change ((placementHomeomorph p hp 0).symm
    (radialRescaledPhysicalBoundary p hp 0 0 ((polarHomeomorph p hp 0 false v).val))).val = _
  have h := radialRescaledPhysicalBoundary_polar p hp 0 0 false v
  rw [physicalAmbient_initial, physicalAmbient_initial, rescaledPolarPoint_eq_of_ge false v hr] at h
  rw [h, smoothPolarHomeomorph_placement, hv]
  simp [outerSeamRadius, outerSeamHeight, min_eq_left hd, max_eq_right hd]

/-- Given a native seam point on the lower end face at the prescribed angular
radial profile, its physical source is the corresponding opened-square point
(for the boundary model of Paper X, lines 864–883). -/
theorem fullOuterSeamSourcePoint_lowerEndRim (p : ℕ) (hp : Odd p) (θ : ℝ)
    (hw : (Circle.exp θ : ℂ).re < 1 / 4) (d : radialOuterSeamInterval) (hd : d.val ≤ 0)
    (q : fullOuterSeamDomain)
    (hq : q.val = (Circle.exp θ, RadialAngle.radius false θ (1 + d.val) - 2))
    (hn : q.val.2 ≤ 0) :
    fullOuterSeamSourcePoint p hp false 0 0 q =
      (stripHomeomorph p hp 0 false (lowerEndRimStrip (Circle.exp θ) hw d)).val := by
  let u : I := ⟨1 + d.val, by constructor <;> linarith [d.property.1]⟩
  let r : retainedFaces := ⟨((smoothHalfAnnulus false (Circle.exp θ, u)).val, 0), Or.inl rfl⟩
  have he : (smoothHalfAnnulus false (Circle.exp θ, u)).val = fullOuterSeamPantsPoint false q := by
    apply Subtype.ext
    rw [smoothHalfAnnulus_apply_coe, RadialAngle.profile_exp,
      fullOuterSeamPantsPoint_coe false q hn, hq]
    simp [ray, EndPantsAnnuli.center, u]
  unfold fullOuterSeamSourcePoint
  apply (radialRescaledPhysicalBoundary p hp 0 0).symm_apply_eq.mpr
  apply Subtype.ext
  let P := placementHomeomorph p hp 0
  let x := (stripHomeomorph p hp 0 false (lowerEndRimStrip (Circle.exp θ) hw d)).val
  let a := P.symm (radialRescaledPhysicalBoundary p hp 0 0 x)
  have ha : a.val = r.val := lowerEndRimStrip_placement p hp _ hw d hd
  change physicalBar p hp (fullOuterSeamMap p hp false q).val =
    (radialRescaledPhysicalBoundary p hp 0 0 x).val
  rw [← P.apply_symm_apply (radialRescaledPhysicalBoundary p hp 0 0 x)]
  change _ = physicalBar p hp (boundarySurface p hp (boundaryTwist 0 a))
  rw [show a = ⟨r.val, Or.inl r.property⟩ from Subtype.ext ha, boundaryTwist_retained,
    boundarySurface_retained, fullOuterSeamMap_end p hp false q hn]
  change _ = physicalBar p hp (fromPants p hp ((smoothHalfAnnulus false (Circle.exp θ, u)).val, 0))
  rw [he]
  rfl

/-- Given a planar normalization fixing `0` and `1`, the normalized pants
coordinate of the lower end source uses the original strip phase and signed
offset shifted by minus one half (for Paper X, lines 652–656 and 864–883). -/
theorem fullOuterSeamSourcePoint_lowerEnd_normalized (p : ℕ) (hp : Odd p)
    (E : ℂ ≃ₘ[ℝ] ℂ) (h₀ : E 0 = 0) (h₁ : E 1 = 1)
    (θ : ℝ) (hw : (Circle.exp θ : ℂ).re < 1 / 4) (d : radialOuterSeamInterval) (hd : d.val ≤ 0)
    (q : fullOuterSeamDomain)
    (hq : q.val = (Circle.exp θ, RadialAngle.radius false θ (1 + d.val) - 2))
    (hn : q.val.2 ≤ 0) :
    let x : openStripParameters false := ⟨(Circle.exp θ, d.val - 1 / 2),
      (outerSeamLevel d).property, fun h ↦ hw.not_ge h.1⟩
    (normalizedChart p hp 0 0 false E).symm (normalizedStripPoint E h₀ h₁ false x).val =
      fullOuterSeamSourcePoint p hp false 0 0 q := by
  dsimp only
  rw [normalizedChart_strip_symm, physicalAmbient_initial,
    fullOuterSeamSourcePoint_lowerEndRim p hp θ hw d hd q hq hn]
  rfl

/-- Given a phase strictly on the lower pants side, the native radius and
lifted angle give smooth local coordinates through the outer radius
(for the boundary model of Paper X, lines 864–883). -/
theorem lowerEndRim_radiusAngle_local {θ : ℝ} (hw : (Circle.exp θ : ℂ).re < 1 / 4) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun x : ℝ × ℝ ↦ (RadialAngle.radius false x.1 x.2, x.1)) (θ, 1) := by
  apply RadialAngle.angleToRadiusAngle_local_at_one
  exact ((RadialAngle.slopeB_lt_slopeA_iff_facing false θ).mpr hw).ne'

open private placed_end from ExoticS4.Paper.Manifold.SatelliteRoundedCuff
open private endpoint_zero_or_one from ExoticS4.Paper.Manifold.SatelliteIntrinsicFullOuterSeam

/-- Given a planar normalization fixing `0` and `1`, the normalized lower
end coordinate is obtained from the lifted radial profile after undoing the
angular adjustment at the given rounding time and winding (for Paper X,
lines 652–656 and 864–883). -/
theorem fullOuterSeamSourcePoint_lowerEnd_normalized_unrounded (p : ℕ) (hp : Odd p)
    (n : ℤ) (s : I) (E : ℂ ≃ₘ[ℝ] ℂ) (h₀ : E 0 = 0) (h₁ : E 1 = 1)
    (θ : ℝ) (hw : (Circle.exp θ : ℂ).re < 1 / 4) (d : radialOuterSeamInterval) (hd : d.val ≤ 0)
    (q : fullOuterSeamDomain) (hq : (fullOuterSeamUnroundedEnd s q).val =
      (Circle.exp θ, RadialAngle.radius false θ (1 + d.val) - 2)) (hn : q.val.2 ≤ 0) :
    let x : openStripParameters false := ⟨(Circle.exp θ, d.val - 1 / 2),
      (outerSeamLevel d).property, fun h ↦ hw.not_ge h.1⟩
    (normalizedChart p hp n s false E).symm (normalizedStripPoint E h₀ h₁ false x).val =
      fullOuterSeamSourcePoint p hp false n s q := by
  let u := outerSeamRadius d
  have hu : u.val = 1 + d.val := by
    change 1 + min d.val 0 = _
    rw [min_eq_left hd]
  have ht : outerSeamHeight d = 0 := Subtype.ext (max_eq_right hd)
  let a : pantsProductBoundary :=
    ⟨((halfAnnulus false (Circle.exp θ, u)).val, 0), Or.inl (Or.inl rfl)⟩
  let w := lowerEndRimStrip (Circle.exp θ) hw d
  have hstrip : (stripHomeomorph p hp n false w).val = placementHomeomorph p hp n a := by
    apply (placementHomeomorph p hp n).symm_apply_eq.mp
    apply Subtype.ext
    rw [strip_coordinates]
    change ((halfAnnulus false (Circle.exp θ, (openRimParam (outerSeamLevel d)).val.1)).val,
      (openRimParam (outerSeamLevel d)).val.2) = _
    rw [outerSeam_rim d, ht]
  have hz : (smoothHalfAnnulus false (Circle.exp θ, u)).val =
      fullOuterSeamPantsPoint false (fullOuterSeamUnroundedEnd s q) := by
    apply Subtype.ext
    rw [smoothHalfAnnulus_apply_coe, RadialAngle.profile_exp,
      fullOuterSeamPantsPoint_coe false (fullOuterSeamUnroundedEnd s q) hn, hq]
    simp [ray, EndPantsAnnuli.center, hu]
  have hfix : innerRadialParameterChange.homeomorph u = u :=
    InnerRadialRescale.intervalHomeomorph_symm_eq_self u (outerSeamRadius_ge d)
  have he := placed_end p hp n (halfAnnulus false (Circle.exp θ, u)).val
    (endpointHeight false) (endpoint_zero_or_one false)
  change placementHomeomorph p hp n a = _ at he
  dsimp only
  rw [normalizedChart_strip_symm, fullOuterSeamSourcePoint_end p hp false n s q hn]
  apply congrArg (physicalAmbient p hp n s)
  change (stripHomeomorph p hp n false w).val = _
  rw [hstrip, he]
  apply congrArg (endPantsOnBoundary p hp _ _)
  apply (radialPantsWith innerRadialParameterChange).toEquiv.eq_symm_apply.mpr
  change radialPantsWith innerRadialParameterChange (halfAnnulus false (Circle.exp θ, u)).val = _
  rw [radialPants_halfWith]
  change (smoothHalfAnnulus false (Circle.exp θ, innerRadialParameterChange.homeomorph u)).val = _
  rw [hfix, hz]

private def lowerEndShift : ℝ ≃ₘ[ℝ] ℝ where
  toFun t := t - 3 / 2
  invFun t := t + 3 / 2
  left_inv _ := by
    dsimp
    ring
  right_inv _ := by
    dsimp
    ring
  contMDiff_toFun := (contDiff_id.sub contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff

set_option maxHeartbeats 800000 in
-- The local inverse proof composes the radial, angular, strip, and pants models.
/-- Given a planar normalization fixing `0` and `1` and a regular lower rim
phase, the end-side pullback extends across the rim in lifted native radius
and angle coordinates by a local diffeomorphism into the normalized pants
(for Paper X, lines 652–656 and 864–883). -/
theorem exists_lowerEndRim_unrounded_inverse (p : ℕ) (hp : Odd p) (n : ℤ) (s : I) (E : ℂ ≃ₘ[ℝ] ℂ)
    (h₀ : E 0 = 0) (h₁ : E 1 = 1) (θ : ℝ) (hw : (Circle.exp θ : ℂ).re < 1 / 4) :
    ∃ G : ℝ × ℝ → planarPants,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G (2, θ) ∧
      ∀ᶠ v : ℝ × ℝ in 𝓝 (θ, 1), ∀ (d : radialOuterSeamInterval), v.2 = 1 + d.val →
        d.val ≤ 0 → ∀ (q : fullOuterSeamDomain),
        (fullOuterSeamUnroundedEnd s q).val =
          (Circle.exp v.1, RadialAngle.radius false v.1 v.2 - 2) → q.val.2 ≤ 0 →
        (normalizedChart p hp n s false E).symm (G (RadialAngle.radius false v.1 v.2, v.1)).val =
          fullOuterSeamSourcePoint p hp false n s q := by
  let R (v : ℝ × ℝ) := (RadialAngle.radius false v.1 v.2, v.1)
  have hR := lowerEndRim_radiusAngle_local hw
  change IsLocalDiffeomorphAt _ _ _ R (θ, 1) at hR
  have hr : R (θ, 1) = (2, θ) := by
    have hs := (RadialAngle.slopeB_lt_slopeA_iff_facing false θ).mpr hw
    refine Prod.ext ?_ rfl
    change RadialAngle.radius false θ 1 = 2
    rw [RadialAngle.radius_one, RadialAngle.outerSlopeRadius, max_eq_left hs.le,
      RadialAngle.slopeA, ← RadialAngle.rimRadius_exp, RadialCollar.rimRadius]
    norm_num
  let S (v : ℝ × ℝ) := (Circle.exp v.1, lowerEndShift v.2)
  have hS : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ S (θ, 1) := by
    rw [show 𝓘(ℝ, ℝ × ℝ) = 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ) from modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod]
    exact (isLocalDiffeomorphAt_circleExp θ).prodMap (lowerEndShift.isLocalDiffeomorph 1)
  have hlevel : (S (θ, 1)).2 ∈ Ioo (-(2 : ℝ)) 2 := by
    constructor
    · change -(2 : ℝ) < 1 - 3 / 2
      norm_num
    · change (1 : ℝ) - 3 / 2 < 2
      norm_num
  let x : openStripParameters false := ⟨S (θ, 1), hlevel, fun h ↦ hw.not_ge h.1⟩
  let J := isLocalDiffeomorph_subtype_val (n := ∞) («I» := (𝓡 1).prod 𝓘(ℝ, ℝ)) x
  let G := normalizedStripPoint E h₀ h₁ false ∘ J.localInverse ∘ S ∘ hR.localInverse
  refine ⟨G, ?_, ?_⟩
  · rw [← hr]
    have h := hR.localInverse_isLocalDiffeomorphAt
    have h' := h.comp (hg := hR.localInverse_left_inv hR.localInverse_mem_target ▸ hS)
    have h'' := J.localInverse_isLocalDiffeomorphAt
    have hN := normalizedStripPoint_local E h₀ h₁ false x
    rw [← J.localInverse_left_inv J.localInverse_mem_target] at hN
    have hpost := h''.comp (hg := hN)
    change IsLocalDiffeomorphAt _ _ _ _ (S (θ, 1)) at hpost
    rw [← hR.localInverse_left_inv hR.localInverse_mem_target] at hpost
    exact h'.comp (hg := hpost)
  · have hs : ContinuousAt S (θ, 1) := hS.contMDiffAt.continuousAt
    have hj := hs.preimage_mem_nhds (J.localInverse.open_source.mem_nhds J.localInverse_mem_source)
    have hphase : Continuous (fun v : ℝ × ℝ ↦ (Circle.exp v.1 : ℂ).re) := by fun_prop
    have hw' : ∀ᶠ v : ℝ × ℝ in 𝓝 (θ, 1), (Circle.exp v.1 : ℂ).re < 1 / 4 :=
      (hphase.continuousAt (x := (θ, 1))).preimage_mem_nhds (isOpen_Iio.mem_nhds hw)
    filter_upwards [hR.localInverse_eventuallyEq_left, hj, hw'] with v hv hjv hwv
    intro d he hd q hq hn
    let y : openStripParameters false := ⟨(Circle.exp v.1, d.val - 1 / 2),
      (outerSeamLevel d).property, fun h ↦ hwv.not_ge h.1⟩
    have hy : S v = y.val := by
      refine Prod.ext rfl ?_
      change v.2 - 3 / 2 = d.val - 1 / 2
      rw [he]
      ring
    change (normalizedChart p hp n s false E).symm
      (normalizedStripPoint E h₀ h₁ false (J.localInverse (S (hR.localInverse (R v))))).val = _
    change hR.localInverse (R v) = v at hv
    change S v ∈ J.localInverse.source at hjv
    rw [hv, hy]
    have hk : J.localInverse y.val = y := Subtype.ext (J.localInverse_right_inv (hy ▸ hjv))
    rw [hk]
    exact fullOuterSeamSourcePoint_lowerEnd_normalized_unrounded p hp n s E h₀ h₁ v.1 hwv d hd q
      (he ▸ hq) hn

open private aspect aspect_initial angular angular_one
  from ExoticS4.Paper.Manifold.SatelliteRoundedCuff

private theorem lowerEndUnround_zero (q : fullOuterSeamDomain) :
    fullOuterSeamUnroundedEnd 0 q = q := by
  apply Subtype.ext
  refine Prod.ext (Subtype.ext ?_) rfl
  change angular (aspect 0 (2 + q.val.2))⁻¹ q.val.1 = _
  rw [aspect_initial, inv_one, angular_one]

set_option maxHeartbeats 800000 in
-- Specializing rounding and winding reduces the dependent seam and placement types.
/-- Given a planar normalization fixing `0` and `1` and a regular lower rim
phase, the unrounded end-side pullback at zero winding and rounding time
extends across the rim in lifted native radius and angle coordinates
(for Paper X, lines 652–656 and 864–883). -/
theorem exists_lowerEndRim_inverse (p : ℕ) (hp : Odd p) (E : ℂ ≃ₘ[ℝ] ℂ)
    (h₀ : E 0 = 0) (h₁ : E 1 = 1) (θ : ℝ) (hw : (Circle.exp θ : ℂ).re < 1 / 4) :
    ∃ G : ℝ × ℝ → planarPants,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G (2, θ) ∧
      ∀ᶠ v : ℝ × ℝ in 𝓝 (θ, 1), ∀ (d : radialOuterSeamInterval), v.2 = 1 + d.val →
        d.val ≤ 0 → ∀ (q : fullOuterSeamDomain),
        q.val = (Circle.exp v.1, RadialAngle.radius false v.1 v.2 - 2) → q.val.2 ≤ 0 →
        (normalizedChart p hp 0 0 false E).symm (G (RadialAngle.radius false v.1 v.2, v.1)).val =
          fullOuterSeamSourcePoint p hp false 0 0 q := by
  simpa only [lowerEndUnround_zero] using exists_lowerEndRim_unrounded_inverse p hp 0 0 E h₀ h₁ θ hw

private theorem lowerEndRadius_one {θ : ℝ} (hw : (Circle.exp θ : ℂ).re < 1 / 4) :
    RadialAngle.radius false θ 1 = 2 := by
  have hs := (RadialAngle.slopeB_lt_slopeA_iff_facing false θ).mpr hw
  rw [RadialAngle.radius_one, RadialAngle.outerSlopeRadius, max_eq_left hs.le,
    RadialAngle.slopeA, ← RadialAngle.rimRadius_exp, RadialCollar.rimRadius]
  norm_num

set_option maxHeartbeats 800000 in
-- The intermediate-value argument reduces the signed interval and seam subtypes.
/-- Given a planar normalization fixing `0` and `1` and a regular lower rim
phase, a local diffeomorphism agrees with the normalized end source on a
nonpositive native half-neighborhood including the rim (for Paper X,
lines 652–656 and 864–883). -/
theorem exists_lowerEndRim_unrounded_native_inverse (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (E : ℂ ≃ₘ[ℝ] ℂ) (h₀ : E 0 = 0) (h₁ : E 1 = 1) (θ : ℝ) (hw : (Circle.exp θ : ℂ).re < 1 / 4) :
    ∃ G : ℝ × ℝ → planarPants,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G (2, θ) ∧
      ∀ᶠ v : ℝ × ℝ in 𝓝 (2, θ), ∀ (q : fullOuterSeamDomain),
        (fullOuterSeamUnroundedEnd s q).val = (Circle.exp v.2, v.1 - 2) → q.val.2 ≤ 0 →
        (normalizedChart p hp n s false E).symm (G v).val =
          fullOuterSeamSourcePoint p hp false n s q := by
  obtain ⟨G, hG, hagree⟩ := exists_lowerEndRim_unrounded_inverse p hp n s E h₀ h₁ θ hw
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hagree
  let a := min (δ / 2) (1 / 2048)
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  have haδ : a < δ := lt_of_le_of_lt (min_le_left ..) (by linarith)
  have ha₁ : a ≤ 1 / 2048 := min_le_right ..
  have hu : 1 - a ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hlt : RadialAngle.radius false θ (1 - a) < 2 := by
    rw [← lowerEndRadius_one hw]
    exact RadialAngle.radius_strictMonoOn false θ hu ⟨zero_le_one, le_rfl⟩ (by linarith)
  have hc : ContinuousAt (fun v : ℝ × ℝ ↦ RadialAngle.radius false v.2 (1 - a)) (2, θ) :=
    (RadialAngle.contDiffAt_radius_of_slopes_ne (n := 0) (t := 1 - a) false
      ((RadialAngle.slopeB_lt_slopeA_iff_facing false θ).mpr hw).ne').continuousAt.comp
      (x := ((2 : ℝ), θ)) (f := fun v : ℝ × ℝ ↦ (v.2, 1 - a))
      (continuous_snd.prodMk continuous_const).continuousAt
  have hwc : Continuous (fun v : ℝ × ℝ ↦ (Circle.exp v.2 : ℂ).re) := by fun_prop
  refine ⟨G, hG, ?_⟩
  filter_upwards [hc.eventually_lt continuous_fst.continuousAt hlt,
    (hwc.continuousAt (x := (2, θ))).preimage_mem_nhds (isOpen_Iio.mem_nhds hw),
    (continuous_snd.continuousAt (x := ((2 : ℝ), θ))).preimage_mem_nhds (Metric.ball_mem_nhds θ hδ)]
    with v hv hwv hδv
  intro q hq hn
  change (fullOuterSeamUnroundedEnd s q).val.2 ≤ 0 at hn
  rw [hq] at hn
  have htop : v.1 ≤ RadialAngle.radius false v.2 1 := by
    rw [lowerEndRadius_one hwv]
    change v.1 - 2 ≤ 0 at hn
    linarith
  have hcont : ContinuousOn (RadialAngle.radius false v.2) (Icc (1 - a) 1) := by
    intro t _
    exact ((RadialAngle.contDiffAt_radius_of_slopes_ne (n := 0) (t := t) false
      ((RadialAngle.slopeB_lt_slopeA_iff_facing false v.2).mpr hwv).ne').continuousAt.comp
        (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  obtain ⟨t, ht, hrt⟩ := intermediate_value_Icc hu.2 hcont (show v.1 ∈ Icc _ _ from ⟨hv.le, htop⟩)
  let d : radialOuterSeamInterval := ⟨t - 1, by constructor <;> linarith [ht.1, ht.2]⟩
  have hb : (v.2, t) ∈ Metric.ball (θ, 1) δ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨hδv, ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hd : d.val ≤ 0 := by
    change t - 1 ≤ 0
    linarith [ht.2]
  have hparam : t = 1 + d.val := by
    change t = 1 + (t - 1)
    ring
  have h := hball hb d hparam hd q
  change RadialAngle.radius false v.2 t = v.1 at hrt
  have hn' : q.val.2 ≤ 0 := by
    change (fullOuterSeamUnroundedEnd s q).val.2 ≤ 0
    rw [hq]
    exact hn
  simpa only [hrt, Prod.mk.eta] using h (by simpa only [hrt] using hq) hn'

set_option maxHeartbeats 800000 in
-- Specializing the unrounded agreement reduces the seam and normalized source subtypes.
/-- Given a planar normalization fixing `0` and `1` and a regular lower rim
phase, a local diffeomorphism agrees with the normalized end source at zero
winding and rounding time on a nonpositive native half-neighborhood
including the rim (for Paper X, lines 652–656 and 864–883). -/
theorem exists_lowerEndRim_native_inverse (p : ℕ) (hp : Odd p) (E : ℂ ≃ₘ[ℝ] ℂ)
    (h₀ : E 0 = 0) (h₁ : E 1 = 1) (θ : ℝ) (hw : (Circle.exp θ : ℂ).re < 1 / 4) :
    ∃ G : ℝ × ℝ → planarPants,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G (2, θ) ∧
      ∀ᶠ v : ℝ × ℝ in 𝓝 (2, θ), ∀ (q : fullOuterSeamDomain),
        q.val = (Circle.exp v.2, v.1 - 2) → q.val.2 ≤ 0 →
        (normalizedChart p hp 0 0 false E).symm (G v).val =
          fullOuterSeamSourcePoint p hp false 0 0 q := by
  simpa only [lowerEndUnround_zero] using
    exists_lowerEndRim_unrounded_native_inverse p hp 0 0 E h₀ h₁ θ hw

open private angular_back angular_norm stretch stretch_ne clip length length_pos
  from ExoticS4.Paper.Manifold.SatelliteRoundedCuff

/-- Signed depth interval where the end profile has its linear central
expression (for the boundary model of Paper X, lines 864–883). -/
def lowerEndAngularDepth : TopologicalSpace.Opens ℝ := ⟨Ioo (-(1 / 32)) (1 / 32), isOpen_Ioo⟩

private def endStretch (s : I) (d : lowerEndAngularDepth) :=
  length ((1 - s.val) * d.val) / length d.val

private theorem endLength_pos (s : I) (d : lowerEndAngularDepth) :
    0 < length ((1 - s.val) * d.val) := by
  apply length_pos
  by_cases hd : 0 ≤ d.val
  · linarith [mul_nonneg (sub_nonneg.mpr s.property.2) hd]
  · nlinarith [d.property.1, mul_nonpos_of_nonneg_of_nonpos s.property.1 (le_of_not_ge hd)]

private theorem endStretch_pos (s : I) (d : lowerEndAngularDepth) : 0 < endStretch s d :=
  div_pos (endLength_pos s d) (length_pos (by linarith [d.property.1]))

private theorem endStretch_smooth (s : I) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (endStretch s) := by
  have hL {f : lowerEndAngularDepth → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f)
      (hp : ∀ d, 0 < length (f d)) :
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun d ↦ length (f d)) := by
    unfold length at *
    intro d
    exact (Real.contDiffAt_sqrt (Real.sqrt_pos.mp (hp d)).ne').contMDiffAt.comp d
      (((contMDiff_const.add hf).pow 2).sub contMDiff_const).contMDiffAt
  exact (hL (contMDiff_const.mul contMDiff_subtypeVal) (endLength_pos s)).div₀
    (hL contMDiff_subtypeVal (fun d ↦ length_pos (by linarith [d.property.1])))
    (fun d ↦ (length_pos (by linarith [d.property.1] : -(1 / 4) < d.val)).ne')

private theorem endStretch_agrees (s : I) (d : lowerEndAngularDepth) (hd : d.val ≤ 0) :
    endStretch s d = (aspect s (2 + d.val))⁻¹ := by
  have hc : clip (2 + d.val) = d.val := by
    have hdepth : -(1 / 8) ≤ d.val := by linarith [d.property.1]
    rw [clip, add_sub_cancel_left, max_eq_right hdepth, min_eq_right hd]
  rw [aspect, hc, negative, min_eq_left hd,
    Real.smoothTransition.zero_of_nonpos (by linarith [d.property.1] : -32 * d.val - 1 ≤ 0)]
  simp [endStretch, inv_div]

private abbrev EndAngularModel := (𝓡 1).prod 𝓘(ℝ, ℝ)

private def endPhaseWith (k : lowerEndAngularDepth → ℝ) (hk : ∀ d, 0 < k d)
    (x : Circle × lowerEndAngularDepth) : Circle :=
  ⟨angular (k x.2) x.1,
    mem_sphere_zero_iff_norm.mpr ((angular_norm (hk _) _).trans (Circle.norm_coe _))⟩

attribute [local instance] finrank_real_complex_fact'

private theorem endPhaseWith_smooth (k : lowerEndAngularDepth → ℝ) (hk : ∀ d, 0 < k d)
    (hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ k) :
    ContMDiff EndAngularModel (𝓡 1) ∞ (endPhaseWith k hk) := by
  apply ContMDiff.codRestrict_sphere
  have hz : ContMDiff EndAngularModel 𝓘(ℝ, ℂ) ∞
      (fun x : Circle × lowerEndAngularDepth ↦ (x.1 : ℂ)) :=
    contMDiff_coe_sphere.comp contMDiff_fst
  have hst : ContMDiff EndAngularModel 𝓘(ℝ, ℂ) ∞
      (fun x : Circle × lowerEndAngularDepth ↦ stretch (k x.2) x.1) := by
    simp only [stretch, Complex.mk_eq_add_mul_I]
    exact (Complex.ofRealCLM.contDiff.contMDiff.comp ((hs.comp contMDiff_snd).mul
      (Complex.reCLM.contDiff.contMDiff.comp hz))).add ((Complex.ofRealCLM.contDiff.contMDiff.comp
      (Complex.imCLM.contDiff.contMDiff.comp hz)).mul contMDiff_const)
  have hn (x : Circle × lowerEndAngularDepth) := stretch_ne (hk x.2).ne' x.1.coe_ne_zero
  change ContMDiff _ _ _ (fun x : Circle × lowerEndAngularDepth ↦
    ((‖(x.1 : ℂ)‖ / ‖stretch (k x.2) x.1‖ : ℝ) : ℂ) * stretch (k x.2) x.1)
  simp only [Circle.norm_coe]
  exact (Complex.ofRealCLM.contDiff.contMDiff.comp
    (contMDiff_const.div₀
      (fun x ↦ (contDiffAt_id.norm ℝ (hn x)).contMDiffAt.comp x (hst x))
      (fun x ↦ norm_ne_zero_iff.mpr (hn x)))).mul hst

/-- At the given rounding time, the smooth end unrounding preserves signed
depth and uses the original inverse angular stretch at nonpositive depth
(for the boundary model of Paper X, lines 864–883). -/
def lowerEndUnroundDiffeomorph (s : I) :
    (Circle × lowerEndAngularDepth) ≃ₘ⟮EndAngularModel, EndAngularModel⟯
      Circle × lowerEndAngularDepth where
  toFun x := (endPhaseWith (endStretch s) (endStretch_pos s) x, x.2)
  invFun x :=
    (endPhaseWith (fun d ↦ (endStretch s d)⁻¹) (fun d ↦ inv_pos.mpr (endStretch_pos s d)) x, x.2)
  left_inv x := Prod.ext (Subtype.ext (angular_back (endStretch_pos s x.2) _)) rfl
  right_inv x := Prod.ext (Subtype.ext (by
    change angular (endStretch s x.2) (angular (endStretch s x.2)⁻¹ x.1) = _
    simpa only [inv_inv] using angular_back (inv_pos.mpr (endStretch_pos s x.2)) (x.1 : ℂ))) rfl
  contMDiff_toFun :=
    (endPhaseWith_smooth _ (endStretch_pos s) (endStretch_smooth s)).prodMk contMDiff_snd
  contMDiff_invFun :=
    (endPhaseWith_smooth _ (fun d ↦ inv_pos.mpr (endStretch_pos s d))
      ((endStretch_smooth s).inv₀ (fun d ↦ (endStretch_pos s d).ne'))).prodMk contMDiff_snd

/-- Given a seam point of nonpositive depth, the smooth end unrounding agrees
with the inverse native angular adjustment (for the boundary model of
Paper X, lines 864–883). -/
theorem lowerEndUnroundDiffeomorph_eq (s : I) (x : Circle × lowerEndAngularDepth)
    (q : fullOuterSeamDomain) (hq : q.val = (x.1, x.2.val)) (hd : x.2.val ≤ 0) :
    ((lowerEndUnroundDiffeomorph s x).1, (lowerEndUnroundDiffeomorph s x).2.val) =
      (fullOuterSeamUnroundedEnd s q).val := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · change angular (endStretch s x.2) x.1 = angular (aspect s (2 + q.val.2))⁻¹ q.val.1
    rw [hq, endStretch_agrees s x.2 hd]
  · exact (congrArg Prod.snd hq).symm

private def lowerEndRadiusShift : ℝ ≃ₘ[ℝ] ℝ where
  toFun t := t + 2
  invFun t := t - 2
  left_inv _ := by
    dsimp
    ring
  right_inv _ := by
    dsimp
    ring
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff

/-- Given a planar normalization fixing `0` and `1` and a regular lower rim
phase, the end-side source extends by a smooth local diffeomorphism in native
phase and depth at the given rounding time and winding (for Paper X,
lines 652–656 and 864–883). -/
theorem exists_lowerEndRim_rounded_inverse (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (E : ℂ ≃ₘ[ℝ] ℂ) (h₀ : E 0 = 0) (h₁ : E 1 = 1) (θ : ℝ)
    (hw : (Circle.exp θ : ℂ).re < 1 / 4) :
    let x₀ : Circle × lowerEndAngularDepth := (Circle.exp θ, ⟨0, by constructor <;> norm_num⟩)
    ∃ G : Circle × lowerEndAngularDepth → planarPants,
      IsLocalDiffeomorphAt EndAngularModel 𝓘(ℝ, ℂ) ∞ G x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ q : fullOuterSeamDomain, q.val = (x.1, x.2.val) → x.2.val ≤ 0 →
        (normalizedChart p hp n s false E).symm (G x).val =
          fullOuterSeamSourcePoint p hp false n s q := by
  intro x₀
  obtain ⟨G, hG, hagree⟩ := exists_lowerEndRim_unrounded_native_inverse p hp n s E h₀ h₁ θ hw
  let U := lowerEndUnroundDiffeomorph s
  have hU : U x₀ = x₀ := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change angular (length ((1 - s.val) * 0) / length 0) (Circle.exp θ) = _
    rw [mul_zero, div_self (length_pos (by norm_num)).ne', angular_one]
  let L := isLocalDiffeomorphAt_circleExp (n := ∞) θ
  let T (x : Circle × lowerEndAngularDepth) : ℝ × ℝ :=
    (lowerEndRadiusShift x.2.val, L.localInverse x.1)
  have hT : IsLocalDiffeomorphAt EndAngularModel 𝓘(ℝ, ℝ × ℝ) ∞ T x₀ := by
    rw [show 𝓘(ℝ, ℝ × ℝ) = 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ) from modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod]
    have hd := (isLocalDiffeomorph_subtype_val («I» := 𝓘(ℝ, ℝ)) x₀.2).comp
      (hg := lowerEndRadiusShift.isLocalDiffeomorph x₀.2.val)
    have hswap := (Diffeomorph.prodComm (𝓡 1) 𝓘(ℝ, ℝ) Circle lowerEndAngularDepth ∞)
      |>.isLocalDiffeomorph x₀
    exact hswap.comp (hg := hd.prodMap L.localInverse_isLocalDiffeomorphAt)
  have hT₀ : T x₀ = (2, θ) := by
    refine Prod.ext ?_ (L.localInverse_left_inv L.localInverse_mem_target)
    change (0 : ℝ) + 2 = 2
    norm_num
  have hC := (U.isLocalDiffeomorph x₀).comp (hg := hU.symm ▸ hT)
  have hC₀ : (T ∘ U) x₀ = (2, θ) := by
    change T (U x₀) = _
    rw [hU, hT₀]
  refine ⟨G ∘ T ∘ U, hC.comp (hg := hC₀.symm ▸ hG), ?_⟩
  have hc : ContinuousAt (T ∘ U) x₀ := hC.contMDiffAt.continuousAt
  have hphase : ContinuousAt (fun x ↦ (U x).1) x₀ :=
    continuous_fst.continuousAt.comp U.continuous.continuousAt
  have hm : (U x₀).1 ∈ L.localInverse.source := hU.symm ▸ L.localInverse_mem_source
  filter_upwards [hc.eventually (hC₀.symm ▸ hagree),
    hphase.preimage_mem_nhds (L.localInverse.open_source.mem_nhds hm)] with x hx hφ
  intro q hq hd
  apply hx q
  · have he := (lowerEndUnroundDiffeomorph_eq s x q hq hd).symm
    rw [he]
    change ((U x).1, (U x).2.val) = (Circle.exp (L.localInverse (U x).1), (U x).2.val + 2 - 2)
    rw [L.localInverse_right_inv hφ, add_sub_cancel_right]
  · simpa only [hq] using hd

/-- Given a planar normalization fixing `0` and `1` and a meridional phase
with real part strictly less than `1 / 4`, the smooth end extension agrees
with the native pants replacement at nonpositive depth, including at depth
zero (for Paper X, lines 652–656 and 864–883). -/
theorem exists_lowerEndRim_replacement_germ (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (E : ℂ ≃ₘ[ℝ] ℂ) (h₀ : E 0 = 0) (h₁ : E 1 = 1) (θ : ℝ)
    (hw : (Circle.exp θ : ℂ).re < 1 / 4) :
    let x₀ : Circle × lowerEndAngularDepth := (Circle.exp θ, ⟨0, by constructor <;> norm_num⟩)
    ∃ G : Circle × lowerEndAngularDepth → planarPants,
      IsLocalDiffeomorphAt EndAngularModel 𝓘(ℝ, ℂ) ∞ G x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ q : fullOuterSeamDomain, q.val = (x.1, x.2.val) → x.2.val ≤ 0 →
        q ∈ (fullOuterSeamPantsReplacement p hp false false n s E).source ∧
        fullOuterSeamPantsReplacement p hp false false n s E q = G x := by
  intro x₀
  obtain ⟨G, hG, hagree⟩ := exists_lowerEndRim_rounded_inverse p hp n s E h₀ h₁ θ hw
  refine ⟨G, hG, ?_⟩
  filter_upwards [hagree] with x hx
  intro q hq hd
  have he := hx q hq hd
  let C := normalizedChart p hp n s false E
  have ht : (G x).val ∈ C.target := by
    rw [normalizedChart_target p hp n s false E h₀ h₁]
    exact (G x).property
  have hm := C.map_target ht
  change C.symm (G x).val = _ at he
  rw [he] at hm
  have hmem : q ∈ (fullOuterSeamPantsReplacement p hp false false n s E).source := by
    rw [fullOuterSeamPantsReplacement_source p hp false false n s E h₀ h₁]
    exact hm
  refine ⟨hmem, Subtype.ext ?_⟩
  exact (fullOuterSeamPantsReplacement_val p hp false false n s E hmem).trans
    ((congrArg C he.symm).trans (C.right_inv ht))

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
