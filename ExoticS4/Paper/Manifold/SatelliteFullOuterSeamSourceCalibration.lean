import ExoticS4.Paper.Manifold.SatelliteIntrinsicFullOuterSeam
import ExoticS4.Paper.Manifold.SatelliteOuterNativeRecalibration

/-!
# Source coordinates at the outer seams of the satellite bar

Paper X, §2.2, lines 652–656, specifies the three cuffs. Section 2.4,
lines 864–883, describes the pants product of the knot bar and the separating
curve on its boundary. In the compact bar model, the inverse rescaled radial
map pulls the signed seam coordinates back to the original physical boundary.
Away from the external cuff, the strict real inequality selects the unique
open pair of pants at an outer rim point.
-/

open TauCeti Set Topology TopologicalSpace Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open BarAtlas CornerRounding DrilledTube SeparatingSlit StandardMarking
open AnnulusEndpoint EndPantsAnnuli

/-- The compact bar atlas used for the full seam source coordinates. -/
local instance fullSeamSourceBarCharts (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2+1)) (Bar p hp) := barChartedSpace p hp

/-- Smoothness for the compact bar in the full seam source coordinates. -/
local instance fullSeamSourceBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2+1)) ∞ (Bar p hp) := barIsManifold p hp

/-- The induced boundary manifold for the full seam source coordinates. -/
local instance fullSeamSourceBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev cyl := (𝓡 1).prod 𝓘(ℝ)
private abbrev PlaneDiff := ℂ ≃ₘ[ℝ] ℂ

open private endpoint_zero_or_one from ExoticS4.Paper.Manifold.SatelliteIntrinsicFullOuterSeam
open private angular angular_back angular_norm aspect aspect_pos turn wallQ placed_end
  from ExoticS4.Paper.Manifold.SatelliteRoundedCuff
open private fixedWall from ExoticS4.Paper.Manifold.SatelliteOuterNativeRecalibration

attribute [local irreducible] radialRescaledPhysicalBoundary radialPhysicalBoundaryWith
  placementHomeomorph physicalAmbient

/-- Pull back the intrinsic seam point by the rescaled radial boundary comparison
(for the boundary model of Paper X, lines 864–883). -/
def fullOuterSeamSourcePoint (p : ℕ) (hp : Odd p) (e : Bool) (n : ℤ) (s : I)
    (q : fullOuterSeamDomain) : boundaryFaces p hp :=
  (radialRescaledPhysicalBoundary p hp n s).symm
    (physicalBoundary p hp (fullOuterSeamMap p hp e q))

/-- The source point of the narrow strip agrees with the full seam source point
under its angular parametrization (for Paper X, lines 864–883). -/
theorem fullOuterSeamSourcePoint_outerStrip (p : ℕ) (hp : Odd p) (e b : Bool) (n : ℤ)
    (s : I) (q : outerStrip) :
    fullOuterSeamSourcePoint p hp e n s (outerStripInFullSeam e b n q) =
      outerStripSourcePoint p hp e b n s q := by
  change (radialRescaledPhysicalBoundary p hp n s).symm
    (physicalBoundary p hp (fullOuterSeamMap p hp e (outerStripInFullSeam e b n q))) =
      (radialRescaledPhysicalBoundary p hp n s).symm
        (physicalBoundary p hp (outerStripMap p hp e b n q))
  rw [fullOuterSeamMap_outerStrip]

private def endBoundary (p : ℕ) (hp : Odd p) (e : Bool) (z : Pants) : boundaryFaces p hp :=
  endPantsOnBoundary p hp (endpointHeight e) (endpoint_zero_or_one e) z

private theorem rescaled_endBoundary (p : ℕ) (hp : Odd p) (e : Bool) (n : ℤ) (s : I)
    (z : Pants) :
    radialRescaledPhysicalBoundary p hp n s
        (physicalAmbient p hp n s (endBoundary p hp e z)) =
      physicalAmbient p hp n s
        (endBoundary p hp e (radialPantsWith innerRadialParameterChange z)) := by
  let t := endpointHeight e
  have ht := endpoint_zero_or_one e
  let a (v : Pants) : pantsProductBoundary := ⟨(v,t),Or.inl (ht.imp_right Or.inl)⟩
  have he (v : Pants) : placementHomeomorph p hp n (a v) = endBoundary p hp e v :=
    placed_end p hp n v t ht
  rw [← he z,← he (radialPantsWith innerRadialParameterChange z)]
  unfold radialRescaledPhysicalBoundary
  rw [radialPhysicalBoundary_placedWith]
  rfl

/-- Invert the end-plane angular adjustment at fixed signed depth
(for the bar model of Paper X, lines 864–883). -/
def fullOuterSeamUnroundedEnd (s : I) (q : fullOuterSeamDomain) : fullOuterSeamDomain :=
  let k := (aspect s (2 + q.val.2))⁻¹
  ⟨(⟨angular k (q.val.1 : ℂ),mem_sphere_zero_iff_norm.mpr
      ((angular_norm (inv_pos.mpr (aspect_pos s _)) _).trans (Circle.norm_coe _))⟩,
    q.val.2),q.property⟩

private theorem endPhase_unrounded (s : I) (q : fullOuterSeamDomain) :
    fullOuterSeamEndPhase s (fullOuterSeamUnroundedEnd s q) = q.val.1 := by
  apply Subtype.ext
  let k := aspect s (2 + q.val.2)
  change angular k (angular k⁻¹ (q.val.1 : ℂ)) = _
  simpa only [inv_inv] using angular_back (inv_pos.mpr (aspect_pos s (2 + q.val.2))) (q.val.1 : ℂ)

/-- Given a full outer seam point of nonpositive signed depth, `fullOuterSeamSourcePoint`
inverts the angular adjustment and then applies the inverse radial map on the end pants at the
same endpoint height (for Paper X, lines 864–883). -/
theorem fullOuterSeamSourcePoint_end (p : ℕ) (hp : Odd p) (e : Bool) (n : ℤ) (s : I)
    (q : fullOuterSeamDomain) (hd : q.val.2 ≤ 0) :
    fullOuterSeamSourcePoint p hp e n s q =
      physicalAmbient p hp n s (endPantsOnBoundary p hp (endpointHeight e) (endpoint_zero_or_one e)
        ((radialPantsWith innerRadialParameterChange).symm
          (fullOuterSeamPantsPoint e (fullOuterSeamUnroundedEnd s q)))) := by
  let z := fullOuterSeamPantsPoint e (fullOuterSeamUnroundedEnd s q)
  let R := radialPantsWith innerRadialParameterChange
  unfold fullOuterSeamSourcePoint
  apply (radialRescaledPhysicalBoundary p hp n s).symm_apply_eq.mpr
  change _ = radialRescaledPhysicalBoundary p hp n s
    (physicalAmbient p hp n s (endBoundary p hp e (R.symm z)))
  rw [rescaled_endBoundary,R.apply_symm_apply]
  apply Subtype.ext
  have he := fullOuterSeamMap_end_rounded p hp e n s (fullOuterSeamUnroundedEnd s q) hd
  dsimp only at he
  have hq : (⟨(fullOuterSeamEndPhase s (fullOuterSeamUnroundedEnd s q),
      q.val.2),q.property⟩ : fullOuterSeamDomain) = q :=
    Subtype.ext (Prod.ext (endPhase_unrounded s q) rfl)
  exact (congrArg (fun x : fullOuterSeamDomain ↦
    physicalBar p hp (fullOuterSeamMap p hp e x).val) hq).symm.trans he

/-- Invert the meridional winding and the angular adjustment on the exterior
wall (for the bar model of Paper X, lines 864–883). -/
def fullOuterSeamUnwoundPhase (n : ℤ) (s : I) (w : Circle) (t : I) : Circle :=
  (Circle.exp (turn n s t))⁻¹ * ((Circle.exp (n * (2 * Real.pi) * (1 - t.val)))⁻¹ * w)

private theorem wallPhase_unwound (n : ℤ) (s : I) (w : Circle) (t : I) :
    fullOuterSeamWallPhase n s (fullOuterSeamUnwoundPhase n s w t) t = w := by
  simp [fullOuterSeamWallPhase,fullOuterSeamUnwoundPhase]

/-- Given a full outer seam point of nonnegative signed depth, the physical source has the
prescribed longitude and the meridian obtained by inverting winding and rounding, and the rescaled
radial map fixes the resulting wall point (for Paper X, lines 864–883). -/
theorem fullOuterSeamSourcePoint_wall (p : ℕ) (hp : Odd p) (e : Bool) (n : ℤ) (s : I)
    (q : fullOuterSeamDomain) (hd : 0 ≤ q.val.2) :
    let t := fullOuterSeamWallHeight e q hd
    let w := fullOuterSeamUnwoundPhase n s q.val.1 t
    fullOuterSeamSourcePoint p hp e n s q =
      physicalAmbient p hp n s
        (placementHomeomorph p hp n ⟨pantsAnnulus (w,t),Or.inr ⟨_,rfl⟩⟩) := by
  intro t w
  unfold fullOuterSeamSourcePoint
  apply (radialRescaledPhysicalBoundary p hp n s).symm_apply_eq.mpr
  change _ = radialRescaledPhysicalBoundary p hp n s
    (physicalAmbient p hp n s (placementHomeomorph p hp n (wallQ w t)))
  rw [fixedWall p hp n s w t]
  apply Subtype.ext
  let q₀ : fullOuterSeamDomain := ⟨(w,q.val.2),q.property⟩
  have he := fullOuterSeamMap_wall_rounded p hp e n s q₀ hd
  dsimp only at he
  have hq : (⟨(fullOuterSeamWallPhase n s w t,q.val.2),q.property⟩ : fullOuterSeamDomain) = q :=
    Subtype.ext (Prod.ext (wallPhase_unwound n s q.val.1 t) rfl)
  exact (congrArg (fun x : fullOuterSeamDomain ↦
    physicalBar p hp (fullOuterSeamMap p hp e x).val) hq).symm.trans he

private theorem rim_norm (e : Bool) (q : fullOuterSeamDomain) (h : q.val.2 = 0) :
    ‖(fullOuterSeamPantsPoint e q : ℂ)‖ = 2 := by
  rw [fullOuterSeamPantsPoint_coe e q h.le,norm_mul,Complex.norm_real,Circle.norm_coe,h]
  norm_num

/-- Given a full outer seam point at zero depth (`q.val.2 = 0`), the inverse rescaled radial map
fixes the end height and meridian phase of the outer rim (for Paper X, lines 864–883). -/
theorem fullOuterSeamSourcePoint_zero (p : ℕ) (hp : Odd p) (e : Bool) (n : ℤ) (s : I)
    (q : fullOuterSeamDomain) (h : q.val.2 = 0) :
    fullOuterSeamSourcePoint p hp e n s q =
      endPantsOnBoundary p hp (endpointHeight e) (endpoint_zero_or_one e)
        (fullOuterSeamPantsPoint e q) := by
  let z := fullOuterSeamPantsPoint e q
  let P := endBoundary p hp e z
  have hz : ‖z.val‖ = 2 := rim_norm e q h
  have hA : physicalAmbient p hp n s P = P :=
    physicalAmbient_outer_end p hp n s z hz (endpointHeight e) (endpoint_zero_or_one e)
  have hR : radialPantsWith innerRadialParameterChange z = z :=
    radialPants_fixedWith _ _ (Or.inr (Or.inr (Or.inl hz)))
  unfold fullOuterSeamSourcePoint
  apply (radialRescaledPhysicalBoundary p hp n s).symm_apply_eq.mpr
  change _ = radialRescaledPhysicalBoundary p hp n s P
  rw [← hA,rescaled_endBoundary,hR,hA]
  apply Subtype.ext
  change physicalBar p hp (fullOuterSeamMap p hp e q).val = P.val
  rw [fullOuterSeamMap_end p hp e q h.le]
  rfl

open private cuff_mem_iff from ExoticS4.Paper.Manifold.SatelliteCutRegions

private theorem rim_strandRegion_iff (p : ℕ) (hp : Odd p) (e b : Bool) (n : ℤ)
    (q : fullOuterSeamDomain) (h : q.val.2 = 0) :
    endBoundary p hp e (fullOuterSeamPantsPoint e q) ∈ strandRegion p hp n b ↔
      if b then 1 / 4 < (q.val.1 : ℂ).re else (q.val.1 : ℂ).re < 1 / 4 := by
  let z := fullOuterSeamPantsPoint e q
  let v : pantsProductBoundary := ⟨(z,endpointHeight e),
    Or.inl ((endpoint_zero_or_one e).imp_right Or.inl)⟩
  have he : placementHomeomorph p hp n v = endBoundary p hp e z :=
    placed_end p hp n z (endpointHeight e) (endpoint_zero_or_one e)
  have hz : z.val.re = 2 * (q.val.1 : ℂ).re := by
    change (fullOuterSeamPantsPoint e q : ℂ).re = _
    rw [fullOuterSeamPantsPoint_coe e q h.le,h,add_zero,Complex.re_ofReal_mul]
  rw [← he]
  cases b
  · change realCoordinate ((placementHomeomorph p hp n).symm (placementHomeomorph p hp n v)) <
      1 / 2 ↔ (q.val.1 : ℂ).re < 1 / 4
    rw [Homeomorph.symm_apply_apply]
    change z.val.re < 1 / 2 ↔ _
    rw [hz]
    constructor <;> intro ha <;> linarith
  · change 1 / 2 <
      realCoordinate ((placementHomeomorph p hp n).symm (placementHomeomorph p hp n v)) ↔
      1 / 4 < (q.val.1 : ℂ).re
    rw [Homeomorph.symm_apply_apply]
    change 1 / 2 < z.val.re ↔ _
    rw [hz]
    constructor <;> intro ha <;> linarith

private theorem end_not_strandMeridian (p : ℕ) (hp : Odd p) (e b : Bool) (n : ℤ)
    (z : Pants) : endBoundary p hp e z ∉ range (strandMeridian p hp n b) := by
  rintro ⟨x,hx⟩
  have he := congrArg Subtype.val hx
  rw [strandMeridian_apply] at he
  change physicalBar p hp (fromPants p hp ((halfAnnulus b (x,0)).val,mid)) =
    physicalBar p hp (fromPants p hp (z,endpointHeight e)) at he
  have ht := congrArg (fun y : Pants × I ↦ y.2.val)
    ((fromPants_closed p hp).injective ((physicalBar p hp).injective he))
  cases e <;> norm_num [mid,endpointHeight] at ht

/-- Given a full outer seam point at zero depth (`q.val.2 = 0`), membership in either normalized
pants chart is equivalent to the corresponding strict real inequality on the meridian phase
(for the separating curve of Paper X, lines 864–883). -/
theorem fullOuterSeamSourcePoint_zero_mem_pants_iff (p : ℕ) (hp : Odd p) (e b : Bool)
    (n : ℤ) (s : I) (E : PlaneDiff) (q : fullOuterSeamDomain) (h : q.val.2 = 0) :
    fullOuterSeamSourcePoint p hp e n s q ∈ (normalizedChart p hp n s b E).source ↔
      if b then 1 / 4 < (q.val.1 : ℂ).re else (q.val.1 : ℂ).re < 1 / 4 := by
  rw [fullOuterSeamSourcePoint_zero p hp e n s q h,normalizedChart_source]
  let z := fullOuterSeamPantsPoint e q
  let P := endBoundary p hp e z
  have hA : (physicalAmbient p hp n s).symm P = P :=
    (physicalAmbient p hp n s).symm_apply_eq.mpr
      (physicalAmbient_outer_end p hp n s z (rim_norm e q h)
        (endpointHeight e) (endpoint_zero_or_one e)).symm
  change ((physicalAmbient p hp n s).symm P ∈ strandRegion p hp n b ∧
    P ∉ range (strandMeridian p hp n b)) ↔ _
  rw [hA,and_iff_left (end_not_strandMeridian p hp e b n z)]
  exact rim_strandRegion_iff p hp e b n q h

/-- A point of the outer rim lies on the rounded external cuff exactly when
its meridian phase has real part `1 / 4` (for the external cuff of Paper X,
lines 652–656 and 864–883). -/
theorem fullOuterSeamRim_on_externalCuff_iff (p : ℕ) (hp : Odd p) (e : Bool)
    (n : ℤ) (s : I) (w : Circle) :
    physicalBar p hp (fullOuterSeamRim p hp e w).val ∈ range (roundedCuff p hp n s) ↔
      (w : ℂ).re = 1 / 4 := by
  let q : fullOuterSeamDomain := ⟨(w,0),by norm_num [fullOuterSeamDomain]⟩
  let z := fullOuterSeamPantsPoint e q
  let P := endBoundary p hp e z
  have hA : physicalAmbient p hp n s P = P :=
    physicalAmbient_outer_end p hp n s z (rim_norm e q rfl)
      (endpointHeight e) (endpoint_zero_or_one e)
  have hz : physicalBar p hp (fullOuterSeamRim p hp e w).val = P.val := by
    rw [← fullOuterSeamMap_zero p hp e w,fullOuterSeamMap_end p hp e q (le_refl 0)]
    rfl
  rw [hz,← hA,mem_roundedCuff_iff,cuff_mem_iff]
  let v : pantsProductBoundary := ⟨(z,endpointHeight e),
    Or.inl ((endpoint_zero_or_one e).imp_right Or.inl)⟩
  have hv : placementHomeomorph p hp n v = P :=
    placed_end p hp n z (endpointHeight e) (endpoint_zero_or_one e)
  rw [← hv,Homeomorph.symm_apply_apply]
  change z.val.re = 1 / 2 ↔ _
  have hre : z.val.re = 2 * (w : ℂ).re := by
    change (fullOuterSeamPantsPoint e q : ℂ).re = _
    rw [fullOuterSeamPantsPoint_coe e q (le_refl 0)]
    change (((2 + 0 : ℝ) : ℂ) * (w : ℂ)).re = _
    rw [Complex.re_ofReal_mul,add_zero]
  rw [hre]
  constructor <;> intro h <;> linarith

/-- The full native seam domain contains its zero-depth rim. -/
local instance fullSeamSourceDomainNonempty : Nonempty fullOuterSeamDomain :=
  ⟨⟨(1,0),by norm_num [fullOuterSeamDomain]⟩⟩

private def intrinsicSeamChart (p : ℕ) (hp : Odd p) (e : Bool) :
    OpenPartialHomeomorph fullOuterSeamDomain ((𝓡∂ 3).boundary (Bar p hp)) :=
  let h := fullOuterSeamMap_local p hp e
  (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap h.contMDiff.continuous
    (fun _ _ he ↦ (fullOuterSeamDiffeomorph p hp e).injective (Subtype.ext he))
    h.isOpenMap).toOpenPartialHomeomorph _

private def physicalSeamChart (p : ℕ) (hp : Odd p) (e : Bool) (n : ℤ) (s : I) :
    OpenPartialHomeomorph fullOuterSeamDomain (boundaryFaces p hp) :=
  (intrinsicSeamChart p hp e).trans
    (((physicalBoundary p hp).trans
      (radialRescaledPhysicalBoundary p hp n s).symm).toOpenPartialHomeomorph)

private def planarPantsInclusion : OpenPartialHomeomorph planarPants ℂ :=
  planarPants.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val

/-- Pull the normalized pants coordinates back to the signed seam by the
inverse rescaled radial map (for Paper X, lines 652–656 and 864–883). -/
def fullOuterSeamPantsReplacement (p : ℕ) (hp : Odd p) (e b : Bool) (n : ℤ) (s : I)
    (E : PlaneDiff) : OpenPartialHomeomorph fullOuterSeamDomain planarPants :=
  ((physicalSeamChart p hp e n s).trans (normalizedChart p hp n s b E)).trans
    planarPantsInclusion.symm

/-- Given a planar normalization fixing `0` and `1`, the replacement domain
is the preimage of the normalized pants chart domain (for Paper X,
lines 652–656 and 864–883). -/
theorem fullOuterSeamPantsReplacement_source (p : ℕ) (hp : Odd p) (e b : Bool)
    (n : ℤ) (s : I) (E : PlaneDiff) (h₀ : E 0 = 0) (h₁ : E 1 = 1) :
    (fullOuterSeamPantsReplacement p hp e b n s E).source =
      fullOuterSeamSourcePoint p hp e n s ⁻¹' (normalizedChart p hp n s b E).source := by
  ext q
  let C := normalizedChart p hp n s b E
  let y := fullOuterSeamSourcePoint p hp e n s q
  change ((_ ∧ y ∈ C.source) ∧ C y ∈ planarPantsInclusion.target) ↔ y ∈ C.source
  refine ⟨fun h ↦ h.1.2,fun h ↦ ⟨⟨⟨mem_univ _,mem_univ _⟩,h⟩,?_⟩⟩
  have htarget : planarPantsInclusion.target = PantsShear.pants := by
    unfold planarPantsInclusion
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target,Subtype.range_coe]
    rfl
  rw [htarget,← normalizedChart_target p hp n s b E h₀ h₁]
  exact C.map_source h

/-- Given a point in the replacement domain, its planar coordinate is the normalized
coordinate of the physical source point (for Paper X, lines 652–656 and 864–883). -/
theorem fullOuterSeamPantsReplacement_val (p : ℕ) (hp : Odd p) (e b : Bool)
    (n : ℤ) (s : I) (E : PlaneDiff) {q : fullOuterSeamDomain}
    (hq : q ∈ (fullOuterSeamPantsReplacement p hp e b n s E).source) :
    (fullOuterSeamPantsReplacement p hp e b n s E q).val =
      normalizedChart p hp n s b E (fullOuterSeamSourcePoint p hp e n s q) :=
  planarPantsInclusion.right_inv hq.2

/-- Given a marked homeomorphism `H` with the rescaled pants placement on
component `i`, its expression on the replacement domain equals the
intrinsic seam map (for Paper X, lines 652–656 and 864–883). -/
theorem fullOuterSeamPantsReplacement_marks (p : ℕ) (hp : Odd p) (e : Bool)
    (n : ℤ) (s : I) (i : Fin 2) (E : PlaneDiff)
    (H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp))
    (hH : ∀ z : planarPants, physicalBar p hp (H (pantsInclusion i z)).val =
      (radialRescaledPhysicalBoundary p hp n s
        ((normalizedChart p hp n s (decide (i = 1)) E).symm z.val)).val)
    {q : fullOuterSeamDomain}
    (hq : q ∈ (fullOuterSeamPantsReplacement p hp e (decide (i = 1)) n s E).source) :
    H (pantsInclusion i (fullOuterSeamPantsReplacement p hp e (decide (i = 1)) n s E q)) =
      fullOuterSeamMap p hp e q := by
  let C := normalizedChart p hp n s (decide (i = 1)) E
  let y := fullOuterSeamSourcePoint p hp e n s q
  have hy : y ∈ C.source := hq.1.2
  apply (physicalBoundary p hp).injective
  apply Subtype.ext
  change physicalBar p hp (H (pantsInclusion i _)).val = _
  rw [hH,fullOuterSeamPantsReplacement_val p hp e _ n s E hq,C.left_inv hy]
  exact congrArg Subtype.val ((radialRescaledPhysicalBoundary p hp n s).apply_symm_apply _)

/-- Given a marked homeomorphism `H` with the rescaled pants placement on
component `i`, its expression in the replacement coordinates is a local
diffeomorphism on the entire replacement domain (for Paper X,
lines 652–656 and 864–883). -/
theorem fullOuterSeamPantsReplacement_local (p : ℕ) (hp : Odd p) (e : Bool)
    (n : ℤ) (s : I) (i : Fin 2) (E : PlaneDiff)
    (H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp))
    (hH : ∀ z : planarPants, physicalBar p hp (H (pantsInclusion i z)).val =
      (radialRescaledPhysicalBoundary p hp n s
        ((normalizedChart p hp n s (decide (i = 1)) E).symm z.val)).val)
    {q : fullOuterSeamDomain}
    (hq : q ∈ (fullOuterSeamPantsReplacement p hp e (decide (i = 1)) n s E).source) :
    IsLocalDiffeomorphAt cyl (𝓡 2) ∞
      (fun x ↦ H (pantsInclusion i (fullOuterSeamPantsReplacement p hp e (decide (i = 1)) n s E x)))
      q := by
  apply (fullOuterSeamMap_local p hp e q).congr_of_eventuallyEq
  have hn := (fullOuterSeamPantsReplacement p hp e (decide (i = 1)) n s E).open_source.mem_nhds hq
  filter_upwards [hn] with x hx
  exact fullOuterSeamPantsReplacement_marks p hp e n s i E H hH hx

/-- Given a planar normalization fixing `0` and `1`, a rim point on the
selected strict side lies in the replacement domain. Its coordinate is the
normalized coordinate of the physical rim point (for Paper X,
lines 652–656 and 864–883). -/
theorem fullOuterSeamPantsReplacement_zero (p : ℕ) (hp : Odd p) (e b : Bool)
    (n : ℤ) (s : I) (E : PlaneDiff) (h₀ : E 0 = 0) (h₁ : E 1 = 1)
    (q : fullOuterSeamDomain) (h : q.val.2 = 0)
    (hb : if b then 1 / 4 < (q.val.1 : ℂ).re else (q.val.1 : ℂ).re < 1 / 4) :
    q ∈ (fullOuterSeamPantsReplacement p hp e b n s E).source ∧
      (fullOuterSeamPantsReplacement p hp e b n s E q).val =
        normalizedChart p hp n s b E
          (endPantsOnBoundary p hp (endpointHeight e) (endpoint_zero_or_one e)
            (fullOuterSeamPantsPoint e q)) := by
  have hq : q ∈ (fullOuterSeamPantsReplacement p hp e b n s E).source := by
    rw [fullOuterSeamPantsReplacement_source p hp e b n s E h₀ h₁]
    exact (fullOuterSeamSourcePoint_zero_mem_pants_iff p hp e b n s E q h).mpr hb
  exact ⟨hq,(fullOuterSeamPantsReplacement_val p hp e b n s E hq).trans
    (congrArg (normalizedChart p hp n s b E) (fullOuterSeamSourcePoint_zero p hp e n s q h))⟩

/-- Given both planar normalizations fixing `0` and `1`, an outer rim point
lies in exactly one of the two replacement domains if and only if it lies off
the rounded external cuff (for Paper X, lines 652–656 and 864–883). -/
theorem fullOuterSeamPantsReplacement_covers_rim_iff (p : ℕ) (hp : Odd p) (e : Bool)
    (n : ℤ) (s : I) (E : Bool → PlaneDiff) (hE : ∀ b, E b 0 = 0 ∧ E b 1 = 1) (w : Circle) :
    let q : fullOuterSeamDomain := ⟨(w,0),by norm_num [fullOuterSeamDomain]⟩
    physicalBar p hp (fullOuterSeamRim p hp e w).val ∉ range (roundedCuff p hp n s) ↔
      ∃! b : Bool, q ∈ (fullOuterSeamPantsReplacement p hp e b n s (E b)).source := by
  intro q
  have hm (b : Bool) : q ∈ (fullOuterSeamPantsReplacement p hp e b n s (E b)).source ↔
      if b then 1 / 4 < (w : ℂ).re else (w : ℂ).re < 1 / 4 := by
    rw [fullOuterSeamPantsReplacement_source p hp e b n s (E b) (hE b).1 (hE b).2]
    exact fullOuterSeamSourcePoint_zero_mem_pants_iff p hp e b n s (E b) q rfl
  rw [fullOuterSeamRim_on_externalCuff_iff]
  constructor
  · intro hn
    rcases lt_or_gt_of_ne hn with hl | hu
    · refine ⟨false,(hm false).mpr hl,?_⟩
      intro b hb
      cases b
      · rfl
      · exact (lt_asymm hl ((hm true).mp hb)).elim
    · refine ⟨true,(hm true).mpr hu,?_⟩
      intro b hb
      cases b
      · exact (lt_asymm hu ((hm false).mp hb)).elim
      · rfl
  · rintro ⟨b,hb,_⟩
    cases b
    · exact (show (w : ℂ).re < 1 / 4 from (hm false).mp hb).ne
    · exact (show 1 / 4 < (w : ℂ).re from (hm true).mp hb).ne'

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
