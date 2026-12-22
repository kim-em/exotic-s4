import ExoticS4.Paper.Manifold.SatelliteBoundaryRadialRescaledComparison
import ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialEndPantsLocal

/-!
# Native end charts along the horizontal edges of the exterior cuff

Both horizontal edges of the original logarithmic square lie in an open native
end pants, away from the torus corners. The transverse coordinate comes from
the signed real displacement from the separating chord. These are coordinates
for the two end arcs in the construction of the external circle in Paper X,
§2.4, lines 867–874.
-/

open TauCeti Set Metric Topology Manifold
open scoped unitInterval Manifold ContDiff

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open EndPantsAnnuli SeparatingSlit DrilledTube CornerRounding StandardMarking BarAtlas
open AnnulusEndpoint

open private aperture_lt cos_aperture
  from ExoticS4.Paper.Manifold.SatelliteCutPantsPlane
open private trace trace_on_end from ExoticS4.Paper.Manifold.SatelliteCutPantsStrips
open private slit_model from ExoticS4.Paper.Manifold.SatelliteSectorSignedBand
open private polarBand polarBand_zero
  from ExoticS4.Paper.Manifold.SatellitePhysicalPolarCollar

/-- The noncorner coordinate of either horizontal edge of the logarithmic square
(X l.652–656, 864–883). -/
abbrev HorizontalCuffAngle := Ioo (-1 : ℝ) 1

/-- The original lower or upper horizontal edge, with the two corners omitted
(X l.652–656, 864–883). -/
def horizontalCuffRim (e : Bool) (x : HorizontalCuffAngle) : SectorRim := by
  refine ⟨(x.val,if e then 1 else -1),mem_sphere_zero_iff_norm.mpr ?_⟩
  have hx : ‖x.val‖ ≤ 1 := (abs_lt.mpr x.property).le
  have hy : ‖(if e then 1 else -1 : ℝ)‖ = 1 := by cases e <;> simp
  rw [Prod.norm_def,hy,max_eq_right hx]

/-- The original reciprocal collar phase of a point on the lower or upper horizontal
edge (X l.652–656, 864–883). -/
def horizontalCuffPhase (e : Bool) (x : HorizontalCuffAngle) : Circle :=
  polarRim.symm (horizontalCuffRim e x)

private def chordAngle (x : HorizontalCuffAngle) : Circle := Circle.exp (aperture * x.val)

private theorem facing_chordAngle (x : HorizontalCuffAngle) :
    1/4 < facing false (chordAngle x) := by
  have hu : |x.val| < 1 := abs_lt.mpr x.property
  have ha : |aperture * x.val| < aperture := by
    rw [abs_mul,abs_of_pos aperture_pos]
    simpa using mul_lt_mul_of_pos_left hu aperture_pos
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) aperture_lt.le ha
  change 1/4 < ((chordAngle x : Circle) : ℂ).re
  rw [chordAngle,Circle.coe_exp,Complex.exp_ofReal_mul_I_re]
  rwa [Real.cos_abs,cos_aperture] at h

/-- The unrounded native complex point of the horizontal cuff. The strict angular
interval places it on the chord within the open end pants (X l.652–656, 864–883). -/
def horizontalEndPoint (x : HorizontalCuffAngle) : endFace := by
  let z := (halfAnnulus false (chordAngle x,1)).val
  have hc : z.val.re = 1/2 :=
    (halfAnnulus_on_chord false _).mpr (facing_chordAngle x).le
  have h₂ : ‖z.val‖ < 2 := lt_of_le_of_ne z.property.2.2
    (fun h ↦ (facing_chordAngle x).not_ge ((halfAnnulus_on_rim false _).mp h))
  have h₀ := Complex.abs_re_le_norm z.val
  have h₁ := Complex.abs_re_le_norm (z.val-1)
  rw [Complex.sub_re,Complex.one_re,hc] at h₁
  rw [hc] at h₀
  refine ⟨z.val,?_⟩
  change 1/4 < ‖z.val‖ ∧ 1/4 < ‖z.val-1‖ ∧ ‖z.val‖ < 2
  norm_num at h₀ h₁
  exact ⟨by linarith, by linarith, h₂⟩

/-- The original horizontal cuff has zero signed real displacement
(X l.652–656, 864–883). -/
theorem horizontalEndPoint_on_chord (x : HorizontalCuffAngle) :
    (horizontalEndPoint x).val.re = 1/2 :=
  (halfAnnulus_on_chord false _).mpr (facing_chordAngle x).le

/-- Along the open horizontal edge the native chord coordinate is the
half-tangent of the original meridian angle (X l.652–656, 864–883). -/
theorem horizontalEndPoint_im (x : HorizontalCuffAngle) :
    (horizontalEndPoint x).val.im = Real.tan (aperture * x.val) / 2 := by
  let θ := aperture * x.val
  let w := chordAngle x
  let r := outerRadius false w
  have hcoe : (horizontalEndPoint x).val = (r : ℂ) * (w : ℂ) := by
    change (halfAnnulus false (w,1)).val.val = _
    rw [halfAnnulus_outer]
    simp [ray,EndPantsAnnuli.center,r]
  have hre : (w : ℂ).re = Real.cos θ := by
    change (↑(Circle.exp θ) : ℂ).re = Real.cos θ
    rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_re]
  have him : (w : ℂ).im = Real.sin θ := by
    change (↑(Circle.exp θ) : ℂ).im = Real.sin θ
    rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
  have hr : r * Real.cos θ = 1/2 := by
    simpa only [hcoe,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      hre,zero_mul,sub_zero] using horizontalEndPoint_on_chord x
  have hc : Real.cos θ ≠ 0 := by
    intro h
    rw [h,mul_zero] at hr
    norm_num at hr
  rw [hcoe,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,him,
    zero_mul,add_zero,Real.tan_eq_sin_div_cos]
  change r * Real.sin θ = Real.sin θ / Real.cos θ / 2
  field_simp
  nlinarith only [congrArg (fun t : ℝ ↦ t * Real.sin θ) hr]

private def endPantsPoint (z : endFace) : Pants :=
  ⟨z.val,z.property.1.le,z.property.2.1.le,z.property.2.2.le⟩

private theorem endpoint_zero_or_one (e : Bool) :
    endpointHeight e = 0 ∨ endpointHeight e = 1 := by cases e <;> simp [endpointHeight]

private def endProduct (e : Bool) (z : endFace) : pantsProductBoundary :=
  ⟨(endPantsPoint z,endpointHeight e),(endpoint_zero_or_one e).elim
    (Or.inl ∘ Or.inl) (Or.inl ∘ Or.inr ∘ Or.inl)⟩

private theorem edge_height (e : Bool) (x : HorizontalCuffAngle) :
    (logarithmicCylinder false (horizontalCuffRim e x).val).2.val =
      if e then 1/2 else -1/2 := by
  rw [logarithmicCylinder_height]
  change 2*(Real.exp (reach*(if e then 1 else -1))-1)/
    (Real.exp (reach*(if e then 1 else -1))+1) = _
  have hr : Real.exp reach = 5/3 := by
    unfold reach
    rw [Real.exp_log (by norm_num)]
  cases e
  · rw [ite_eq_right Bool.false_ne_true,mul_neg,mul_one,Real.exp_neg,hr]
    norm_num
  · rw [ite_eq_left rfl,mul_one,hr]
    norm_num

private theorem slit_end (p : ℕ) (hp : Odd p) (n : ℤ)
    (e : Bool) (x : HorizontalCuffAngle) :
    sectorSlit p hp n false (horizontalCuffRim e x) =
      placementHomeomorph p hp n (endProduct e (horizontalEndPoint x)) := by
  apply (placementHomeomorph p hp n).symm.injective
  apply Subtype.ext
  rw [slit_model,Homeomorph.symm_apply_apply]
  refine Prod.ext ?_ (Subtype.ext ?_)
  · rw [logarithmicCylinder_angle]
    rfl
  · have hh := trace_on_end e 1 (by norm_num)
    have he : (if e then 1/2 else (-1/2 : ℝ)) = if e then 3/2-1 else 1-3/2 := by
      cases e <;> norm_num
    change (trace (logarithmicCylinder false (horizontalCuffRim e x).val).2.val).2 =
      (endpointHeight e).val
    rw [edge_height,he,hh]
    cases e <;> rfl

/-- The compact bar atlas used by its intrinsic boundary (X, lines 652–656). -/
local instance horizontalBarCharts (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2+1)) (Bar p hp) := barChartedSpace p hp
/-- The smooth compact bar atlas used in the horizontal end chart (X, lines 652–656). -/
local instance horizontalBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2+1)) ∞ (Bar p hp) := barIsManifold p hp
/-- The induced boundary manifold for the horizontal end chart (X, lines 652–656). -/
local instance horizontalBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

/-- The native horizontal end chart and its smooth inverse, including the actual
rounding at time `s` (X l.652–656, 864–883). -/
def horizontalEndDiffeomorph (p : ℕ) (hp : Odd p) (s : I) (e : Bool) :
    endFace ≃ₘ⟮𝓘(ℝ,ℂ),𝓡 2⟯ (endFaceMap_local p hp e).image :=
  (roundedEndDiff s).trans (endFaceDiffeomorph p hp e)

/-- The rounded native horizontal chart, valued in the whole intrinsic boundary
(X l.652–656, 864–883). -/
def horizontalEndChart (p : ℕ) (hp : Odd p) (s : I) (e : Bool) (z : endFace) :=
  (horizontalEndDiffeomorph p hp s e z).val

private theorem horizontal_local (p : ℕ) (hp : Odd p) (s : I) (e : Bool) :
    IsLocalDiffeomorph 𝓘(ℝ,ℂ) (𝓡 2) ∞ (horizontalEndChart p hp s e) := fun z ↦
  ((horizontalEndDiffeomorph p hp s e).isLocalDiffeomorph z).comp
    (hg := isLocalDiffeomorph_subtype_val _)

open private aspect angular turn turn_end fade from ExoticS4.Paper.Manifold.SatelliteRoundedCuff

private def endPlaced (p : ℕ) (hp : Odd p) (n : ℤ) (s : I) (e : Bool) (z : endFace) :=
  physicalAmbient p hp n s (placementHomeomorph p hp n (endProduct e z))

private theorem horizontal_place (p : ℕ) (hp : Odd p) (n : ℤ) (s : I) (e : Bool)
    (z : endFace) :
    physicalBoundary p hp (horizontalEndChart p hp s e z) = endPlaced p hp n s e z := by
  apply Subtype.ext
  symm
  let q := endProduct e z
  let m := modelAmbient n s q
  have ht := endpoint_zero_or_one e
  let r : retainedFaces := ⟨m.val,ht.imp_right Or.inl⟩
  let P := placementHomeomorph p hp n
  change (P (modelAmbient n s (P.symm (P q)))).val =
    physicalBar p hp (endFaceDiffeomorph p hp e (roundedEndDiff s z)).val.val
  rw [P.symm_apply_apply,endFaceDiffeomorph_apply_coe]
  change physicalBar p hp (boundarySurface p hp (boundaryTwist n ⟨r.val,Or.inl r.property⟩)) = _
  rw [boundaryTwist_retained,boundarySurface_retained]
  apply congrArg (physicalBar p hp)
  apply congrArg (fromPants p hp)
  refine Prod.ext (Subtype.ext ?_) rfl
  change (Circle.exp (fade ‖z.val‖ * turn n s (endpointHeight e)) : ℂ) *
    angular (aspect s ‖z.val‖) z.val = angular (aspect s ‖z.val‖) z.val
  rw [turn_end n s _ ht,mul_zero,Circle.exp_zero,Circle.coe_one,one_mul]

/-- The center of the chord lies in the open end pants (X, lines 864–883). -/
local instance horizontalEndFaceNonempty : Nonempty endFace := ⟨horizontalEndPoint ⟨0,by norm_num⟩⟩

private def horizontalOpen (p : ℕ) (hp : Odd p) (s : I) (e : Bool) :
    OpenPartialHomeomorph endFace ((𝓡∂ 3).boundary (Bar p hp)) :=
  let h := horizontal_local p hp s e
  (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap h.contMDiff.continuous
    (fun _ _ he ↦ (horizontalEndDiffeomorph p hp s e).injective (Subtype.ext he))
    h.isOpenMap).toOpenPartialHomeomorph _

private def horizontalRaw (p : ℕ) (hp : Odd p) (n : ℤ) (s : I) (e : Bool) :
    OpenPartialHomeomorph endFace (boundaryFaces p hp) :=
  (horizontalOpen p hp s e).trans
    (((physicalBoundary p hp).trans
      (radialRescaledPhysicalBoundary p hp n s).symm).toOpenPartialHomeomorph)

/-- The continuous native-to-original source change on the open overlap of the
end chart and the exterior collar of the same rescaled marked boundary
(X l.652–656, 864–883). -/
def horizontalCuffReplacement (p : ℕ) (hp : Odd p) (n : ℤ) (s : I) (e : Bool) :
    OpenPartialHomeomorph endFace (Circle × ℝ) :=
  (horizontalRaw p hp n s e).trans (polarCollar p hp n s).symm

attribute [local irreducible] radialRescaledPhysicalBoundary horizontalEndChart

private theorem raw_rescaled (p : ℕ) (hp : Odd p) (n : ℤ) (s : I) (e : Bool)
    (z : endFace) :
    radialRescaledPhysicalBoundary p hp n s (horizontalRaw p hp n s e z) =
      endPlaced p hp n s e z :=
  ((radialRescaledPhysicalBoundary p hp n s).apply_symm_apply _).trans
    (horizontal_place p hp n s e z)

private theorem replaced_place (p : ℕ) (hp : Odd p) (n : ℤ) (s : I) (e : Bool)
    {z : endFace} (hz : z ∈ (horizontalCuffReplacement p hp n s e).source) :
    radialRescaledPhysicalBoundary p hp n s
        (polarCollar p hp n s (horizontalCuffReplacement p hp n s e z)) =
      endPlaced p hp n s e z :=
  (congrArg (radialRescaledPhysicalBoundary p hp n s)
    ((polarCollar p hp n s).right_inv hz.2)).trans (raw_rescaled p hp n s e z)

private theorem chord_fixed (p : ℕ) (hp : Odd p) (n : ℤ) (s : I) (e : Bool)
    (z : endFace) (hz : z.val.re = 1 / 2) :
    radialRescaledPhysicalBoundary p hp n s (endPlaced p hp n s e z) =
      endPlaced p hp n s e z := by
  let c := innerRadialParameterChange
  unfold radialRescaledPhysicalBoundary endPlaced
  rw [radialPhysicalBoundary_placedWith]
  have h : radialProductBoundaryWith c (endProduct e z) = endProduct e z := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    change radialPantsWith c (endPantsPoint z) = endPantsPoint z
    exact radialPants_fixedWith c _ (Or.inr (Or.inr (Or.inr hz)))
  rw [h]

private theorem phase_placed (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (e : Bool) (x : HorizontalCuffAngle) :
    polarCollar p hp n s (horizontalCuffPhase e x,0) =
      endPlaced p hp n s e (horizontalEndPoint x) := by
  change polarBand p hp n s (horizontalCuffPhase e x,0) = _
  rw [polarBand_zero]
  change physicalAmbient p hp n s
    (sectorSlit p hp n false (polarRim (polarRim.symm (horizontalCuffRim e x)))) = _
  rw [polarRim.apply_symm_apply,slit_end]
  rfl

/-- On the interior of either horizontal edge, the transition to exterior collar
coordinates gives the reciprocal cuff phase at depth zero (X, lines 652–656 and 864–883). -/
theorem horizontalCuffReplacement_zero (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (e : Bool) (x : HorizontalCuffAngle) :
    horizontalEndPoint x ∈ (horizontalCuffReplacement p hp n s e).source ∧
      horizontalCuffReplacement p hp n s e (horizontalEndPoint x) =
        (horizontalCuffPhase e x,0) := by
  let z := horizontalEndPoint x
  let C := polarCollar p hp n s
  have hc : (horizontalCuffPhase e x,0) ∈ C.source := by simp [C]
  have he : horizontalRaw p hp n s e z = C (horizontalCuffPhase e x,0) := by
    apply (radialRescaledPhysicalBoundary p hp n s).injective
    rw [raw_rescaled]
    change endPlaced p hp n s e z =
      radialRescaledPhysicalBoundary p hp n s
        (polarCollar p hp n s (horizontalCuffPhase e x,0))
    rw [phase_placed,chord_fixed p hp n s e z (horizontalEndPoint_on_chord x)]
  have ht : horizontalRaw p hp n s e z ∈ C.target := he ▸ C.map_source hc
  exact ⟨⟨⟨Set.mem_univ _,Set.mem_univ _⟩,ht⟩,
    (congrArg C.symm he).trans (C.left_inv hc)⟩

open private move piece move_half move_cancel
  from ExoticS4.Paper.Manifold.SatelliteBoundaryRadialReparametrization

/-- Any of the radial homeomorphisms preserves both strict sides of the
unrounded separating chord (X l.652–656, 864–883). -/
theorem radialProductBoundaryWith_realSigns (c : RadialParameterChange)
    (z : pantsProductBoundary) :
    (realCoordinate (radialProductBoundaryWith c z) < 1/2 ↔ realCoordinate z < 1/2) ∧
    (1/2 < realCoordinate (radialProductBoundaryWith c z) ↔ 1/2 < realCoordinate z) := by
  have keep (rev b : Bool) (q : Pants) (hq : inHalf b q.val) :
      inHalf b (move c rev q).val := by
    rw [move_half c rev b (⟨q,hq⟩ : halfPants b)]
    exact (piece c rev b ⟨q,hq⟩).property
  have h (b : Bool) : inHalf b (move c false z.val.1).val ↔ inHalf b z.val.1.val := by
    refine ⟨fun hz ↦ ?_,keep false b _⟩
    have hh := keep true b _ hz
    have hc : move c true (move c false z.val.1) = z.val.1 := move_cancel c false _
    rwa [hc] at hh
  have hl : (1/2 ≤ realCoordinate (radialProductBoundaryWith c z)) ↔
      1/2 ≤ realCoordinate z := h true
  have hu : (realCoordinate (radialProductBoundaryWith c z) ≤ 1/2) ↔
      realCoordinate z ≤ 1/2 := h false
  simpa only [not_le] using And.intro (not_congr hl) (not_congr hu)

private def unplace (p : ℕ) (hp : Odd p) (n : ℤ) (s : I) (y : boundaryFaces p hp) :=
  ((placementHomeomorph p hp n).trans (physicalAmbient p hp n s)).symm y

private theorem unplace_apply (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (y : boundaryFaces p hp) :
    unplace p hp n s y =
      (placementHomeomorph p hp n).symm ((physicalAmbient p hp n s).symm y) := rfl

private theorem unplace_rescaled (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (y : boundaryFaces p hp) :
    unplace p hp n s (radialRescaledPhysicalBoundary p hp n s y) =
      radialProductBoundaryWith innerRadialParameterChange (unplace p hp n s y) := by
  simp only [unplace,radialRescaledPhysicalBoundary,radialPhysicalBoundaryWith,
    Homeomorph.trans_apply]
  exact ((placementHomeomorph p hp n).trans (physicalAmbient p hp n s)).symm_apply_apply _

/-- Given a point in the overlap of the native end chart and the exterior collar, the original
signed collar level has the sign of the displacement of the native real coordinate from the
chord, on both ends. (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem horizontalCuffReplacement_depthSigns (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (e : Bool) {z : endFace} (hz : z ∈ (horizontalCuffReplacement p hp n s e).source) :
    ((horizontalCuffReplacement p hp n s e z).2 < 0 ↔ z.val.re < 1/2) ∧
      (0 < (horizontalCuffReplacement p hp n s e z).2 ↔ 1/2 < z.val.re) := by
  let y := horizontalCuffReplacement p hp n s e z
  let a := polarCollar p hp n s y
  have hr : realCoordinate (unplace p hp n s (radialRescaledPhysicalBoundary p hp n s a)) =
      z.val.re := by
    rw [replaced_place p hp n s e hz]
    simp only [unplace_apply,endPlaced,Homeomorph.symm_apply_apply]
    rfl
  have hs := radialProductBoundaryWith_realSigns innerRadialParameterChange (unplace p hp n s a)
  rw [← unplace_rescaled p hp n s a,hr] at hs
  have hl (hy : y.2 < 0) : z.val.re < 1/2 := by
    have h := (polarCollar_off p hp n s y.1 hy.ne).1
    rw [decide_eq_false hy.not_gt,roundedChart_source] at h
    exact hs.1.mpr h.1
  have hu (hy : 0 < y.2) : 1/2 < z.val.re := by
    have h := (polarCollar_off p hp n s y.1 hy.ne').1
    rw [decide_eq_true hy,roundedChart_source] at h
    exact hs.2.mpr h.1
  have hn (hy : y.2 = 0) : z.val.re = 1/2 := by
    have h : realCoordinate (unplace p hp n s a) = 1/2 := by
      change realCoordinate (unplace p hp n s (polarBand p hp n s (y.1,y.2))) = _
      rw [hy,polarBand_zero]
      change realCoordinate (unplace p hp n s
        (physicalAmbient p hp n s (sectorSlit p hp n false (polarRim y.1)))) = _
      rw [unplace_apply,Homeomorph.symm_apply_apply]
      exact sectorSlit_on_chord p hp n false _
    exact le_antisymm (le_of_not_gt fun h' ↦ (hs.2.mp h').ne h.symm)
      (le_of_not_gt fun h' ↦ (hs.1.mp h').ne h)
  change (y.2 < 0 ↔ _) ∧ (0 < y.2 ↔ _)
  rcases lt_trichotomy y.2 0 with h | h | h
  · exact ⟨iff_of_true h (hl h),iff_of_false h.not_gt (hl h).not_gt⟩
  · simp [h,hn h]
  · exact ⟨iff_of_false h.not_gt (hu h).not_gt,iff_of_true h (hu h)⟩

/-- Given a boundary homeomorphism satisfying the rescaled exterior cylinder formula and a point
in the transition source, composing the transition with the homeomorphism gives the rounded
native end chart. (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem horizontalCuffReplacement_marks (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (e : Bool) (H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp))
    (hH : ∀ x : Circle × ℝ, physicalBar p hp (H (cuffInclusion 2 x)).val =
      (radialRescaledPhysicalBoundary p hp n s (polarCollar p hp n s x)).val)
    {z : endFace} (hz : z ∈ (horizontalCuffReplacement p hp n s e).source) :
    H (cuffInclusion 2 (horizontalCuffReplacement p hp n s e z)) =
      horizontalEndChart p hp s e z := by
  apply Subtype.ext
  apply (physicalBar p hp).injective
  rw [hH,replaced_place p hp n s e hz,← horizontal_place p hp n s e z]
  rfl

/-- Given a boundary homeomorphism with the radially rescaled exterior collar
formula, its composition with the transition from the end coordinates is a
local diffeomorphism on the overlap. This applies along the two end arcs used in
Paper X, §2.4, lines 867–874. -/
theorem horizontalCuffReplacement_local (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (e : Bool) (H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp))
    (hH : ∀ x : Circle × ℝ, physicalBar p hp (H (cuffInclusion 2 x)).val =
      (radialRescaledPhysicalBoundary p hp n s (polarCollar p hp n s x)).val)
    {z : endFace} (hz : z ∈ (horizontalCuffReplacement p hp n s e).source) :
    IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) (𝓡 2) ∞
      (fun z' ↦ H (cuffInclusion 2 (horizontalCuffReplacement p hp n s e z'))) z := by
  apply (horizontal_local p hp s e z).congr_of_eventuallyEq
  filter_upwards [(horizontalCuffReplacement p hp n s e).open_source.mem_nhds hz] with z' hz'
  exact horizontalCuffReplacement_marks p hp n s e H hH hz'

/-- Given a boundary homeomorphism with the radially rescaled exterior collar
formula, the original phase at each point in the interior of a horizontal
edge agrees with the rounded end coordinates. These edges model the end arcs
used in Paper X, §2.4, lines 867–874. -/
theorem horizontalCuffReplacement_marks_zero (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (e : Bool) (H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp))
    (hH : ∀ x : Circle × ℝ, physicalBar p hp (H (cuffInclusion 2 x)).val =
      (radialRescaledPhysicalBoundary p hp n s (polarCollar p hp n s x)).val)
    (x : HorizontalCuffAngle) :
    H (cuffInclusion 2 (horizontalCuffPhase e x,0)) =
      horizontalEndChart p hp s e (horizontalEndPoint x) := by
  have h := horizontalCuffReplacement_zero p hp n s e x
  rw [← h.2]
  exact horizontalCuffReplacement_marks p hp n s e H hH h.1

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
