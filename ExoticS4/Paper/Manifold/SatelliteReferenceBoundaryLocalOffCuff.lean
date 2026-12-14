import ExoticS4.Paper.Manifold.SatelliteHorizontalCuffNativeChart
import ExoticS4.Paper.Manifold.SatelliteIntrinsicNativeBoundaryChartCover
import ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialOpenOuterWall
import ExoticS4.Paper.Manifold.SatelliteIntrinsicStrictEndCoverLocal
import ExoticS4.Paper.Manifold.SatelliteSelfCorrectionProtectsInnerSeams

/-!
# Local smoothness of the reference boundary

Given a marked boundary homeomorphism satisfying the rescaled pants and
self-band formulas at full rounding, the self-band correction makes the
comparison a smooth local diffeomorphism at the preimages of points
outside the rounded exterior cuff and the two native outer rims. The
cuff is the level `1 / 2` of the real coordinate after undoing rounding
and placement (X, lines 652–656 and 864–883).
-/

open TauCeti Set Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite StandardMarking BarAtlas CornerRounding CutPants DrilledTube
open EndPantsAnnuli SeparatingSlit

/-- The compact bar atlas used in the smooth reference comparison
(X, lines 861–867). -/
local instance referenceOffCuffBarChart (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

local instance referenceOffCuffBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

local instance referenceOffCuffBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev ReferenceBoundary (p : ℕ) (hp : Odd p) := ↥((𝓡∂ 3).boundary (Bar p hp))

open private boundaryTransport from ExoticS4.Paper.Manifold.SatelliteSmoothExternalCollar
open private cuff_mem_iff from ExoticS4.Paper.Manifold.SatelliteCutRegions
open private StandardPantsFormula
  from ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialRescaledInnerLocal

open private horizontal_place endProduct from
  ExoticS4.Paper.Manifold.SatelliteHorizontalCuffNativeChart
open private wallQ from ExoticS4.Paper.Manifold.SatelliteRoundedCuff
open private outsideHeight from ExoticS4.Paper.Manifold.SatelliteIntrinsicFaces
open private openWallPantsInclusion_local selfBandHeightSupport_subset_closedBands from
  ExoticS4.Paper.Manifold.SatelliteIntrinsicOpenPunctureWallLocal

section

variable (p : ℕ) (hp : Odd p)

private def unroundedProduct (n : ℤ) : ReferenceBoundary p hp ≃ₜ pantsProductBoundary :=
  (boundaryTransport p hp n).symm.trans (placementHomeomorph p hp n).symm

private theorem unroundedProduct_apply (n : ℤ) (y : ReferenceBoundary p hp)
    (a : pantsProductBoundary)
    (ha : physicalBoundary p hp y =
      physicalAmbient p hp n 1 (placementHomeomorph p hp n a)) :
    unroundedProduct p hp n y = a := by
  change (placementHomeomorph p hp n).symm
    ((physicalAmbient p hp n 1).symm (physicalBoundary p hp y)) = a
  rw [ha, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]

/-- On the native open end, the slab coordinate is the real coordinate
after undoing angular rounding (X, lines 652–656 and 864–883). -/
private theorem protectedSlabCoordinate_endFace (n : ℤ) (e : Bool) (z : endFace) :
    protectedSlabCoordinate p hp n (endFaceDiffeomorph p hp e z).val =
      ((roundedEndDiff 1).symm z).val.re := by
  let q := (roundedEndDiff 1).symm z
  have he : horizontalEndChart p hp 1 e q = (endFaceDiffeomorph p hp e z).val :=
    congrArg (fun x ↦ (endFaceDiffeomorph p hp e x).val) ((roundedEndDiff 1).apply_symm_apply z)
  have h := unroundedProduct_apply p hp n _ (endProduct e q) (horizontal_place p hp n 1 e q)
  rw [he] at h
  change realCoordinate (unroundedProduct p hp n (endFaceDiffeomorph p hp e z).val) = _
  rw [h]
  rfl

private theorem radialOuterWall_physical (n : ℤ) (x : Circle × outsideHeights) :
    physicalBoundary p hp (radialOuterWall p hp n 1 x) =
      physicalAmbient p hp n 1 (placementHomeomorph p hp n (wallQ x.1 (outsideHeight x.2))) := by
  have h := radialOuterWall_place p hp n 1 x
  rw [radialPhysicalBoundary_placed, radialProductBoundary_outer] at h
  exact Subtype.ext h.symm

/-- Given an open complementary annulus point in the radial wall parametrization
with meridian phase `w`, the slab coordinate is `(2 * (w : ℂ)).re`
(X, lines 652–656 and 864–883). -/
private theorem protectedSlabCoordinate_radialOuterWall (n : ℤ) (x : Circle × outsideHeights) :
    protectedSlabCoordinate p hp n (radialOuterWall p hp n 1 x) = (2 * (x.1 : ℂ)).re := by
  change realCoordinate (unroundedProduct p hp n (radialOuterWall p hp n 1 x)) = _
  rw [unroundedProduct_apply p hp n _ _ (radialOuterWall_physical p hp n x)]
  rfl

private theorem radialOuterWall_ne_punctureWall (n : ℤ) (x : Circle × outsideHeights)
    (b : Bool) (q : Circle × outsideHeights) :
    radialOuterWall p hp n 1 x ≠ (punctureWallDiffeomorph p hp n b q).val := by
  intro h
  let a := punctureWallCoordinates b q
  have ha : a.val.1.val = EndPantsAnnuli.center b + (q.1 : ℂ) / 4 :=
    halfAnnulus_inner b q.1
  have hn : ‖a.val.1.val‖ ≤ 15 / 8 := by
    rw [ha]
    apply (norm_add_le _ _).trans
    cases b <;> norm_num [EndPantsAnnuli.center]
  have hw : physicalBoundary p hp (punctureWallDiffeomorph p hp n b q).val =
      physicalAmbient p hp n 1 (placementHomeomorph p hp n a) :=
    (punctureWallDiffeomorph_physical p hp n b q).trans
      (physicalAmbient_fixed_inner p hp n 1 a hn).symm
  have he := (unroundedProduct_apply p hp n _ _ (radialOuterWall_physical p hp n x)).symm.trans
    ((congrArg (unroundedProduct p hp n) h).trans (unroundedProduct_apply p hp n _ _ hw))
  have hr := congrArg (fun z : pantsProductBoundary ↦ ‖z.val.1.val‖) he
  change ‖2 * (x.1 : ℂ)‖ = ‖a.val.1.val‖ at hr
  rw [norm_mul, Circle.norm_coe] at hr
  norm_num at hr
  linarith

set_option maxRecDepth 4096 in
/-- Given a boundary homeomorphism with the normalized rescaled pants formula
at full rounding and the rescaled self-band formula, its self-band correction
is a smooth local diffeomorphism at the inverse image of an open complementary
annulus point whose unrounded real coordinate differs from `1 / 2`
(X, lines 652–656 and 864–883). -/
private theorem intrinsicRadialRescaledSmoothOuterFace_preimage_local (n : ℤ)
    {δ : Fin 2 → ℝ} (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1) {R : Bool → ℝ}
    (hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15))
    (E : Bool → ℂ ≃ₘ[ℝ] ℂ) (hE : ∀ b, E b 0 = 0 ∧ E b 1 = 1)
    (H : MarkedSurface ≃ₜ ReferenceBoundary p hp) (hH : StandardPantsFormula p hp n 1 E H)
    (hband : RadialRescaledSelfBandFormula p hp n R hR H)
    (q : Circle × outsideHeights) (hq : (2 * (q.1 : ℂ)).re ≠ 1 / 2) :
    let T := (intrinsicSmoothSelfBandCorrection hδ hR).trans H
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ T (T.symm (radialOuterWall p hp n 1 q)) := by
  let T := (intrinsicSmoothSelfBandCorrection hδ hR).trans H
  let y := radialOuterWall p hp n 1 q
  let x := H.symm y
  obtain ⟨i, z, he, hloc⟩ :=
    intrinsicRadialRescaledStandardBoundary_openWall_cover p hp n 1 E hE H hH q hq
  have heq : pantsInclusion i z = x := H.eq_symm_apply.mpr he
  have hx : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ H x := by
    rw [← heq]
    exact IsLocalDiffeomorphAt.of_comp_right (f := H) hloc (openWallPantsInclusion_local i z)
  have hb : x ∉ ⋃ i, closedSelfBand i := by
    intro h
    obtain ⟨j, ⟨⟨w, v⟩, hv⟩⟩ := mem_iUnion.mp h
    have hv' : H (cuffInclusion j.castSucc (w, v.val)) = y := H.eq_symm_apply.mp hv
    let b := decide (j = 1)
    let t := standardSelfHeight (hR b) v
    exact radialOuterWall_ne_punctureWall p hp n q b
      (w⁻¹, ⟨t.val, by constructor <;> linarith [t.property.1, t.property.2]⟩)
      (((punctureWallDiffeomorph_middle p hp n b w⁻¹ t).trans
        ((hband j w v).symm.trans hv')).symm)
  have hs : intrinsicSmoothSelfBandCorrection hδ hR x = x :=
    intrinsicSmoothSelfBandCorrection_of_not_mem hδ hR
      (fun hh ↦ hb (selfBandHeightSupport_subset_closedBands hδ hh))
  have hpre : T.symm y = x :=
    T.symm_apply_eq.mpr ((congrArg H hs).trans (H.apply_symm_apply y)).symm
  change IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ T (T.symm y)
  rw [hpre]
  exact intrinsicRadialRescaledSmoothSelfBand_local_of_local p hp n hδ hR H hband hx

end

/-- Given odd `p`, winding `n`, and an intrinsic boundary point, its physical
image lies on the rounded exterior cuff if and only if its real coordinate
after undoing rounding and placement is `1 / 2`
(X, lines 652–656 and 864–883). -/
theorem mem_smoothCuffSet_iff_protectedSlabCoordinate (p : ℕ) (hp : Odd p) (n : ℤ)
    (y : ReferenceBoundary p hp) :
    y ∈ smoothCuffSet p hp n ↔ protectedSlabCoordinate p hp n y = 1 / 2 := by
  let P := physicalBoundary p hp
  let A := physicalAmbient p hp n 1
  let q := A.symm (P y)
  have he : A q = P y := A.apply_symm_apply _
  change (P y).val ∈ range (roundedCuff p hp n 1) ↔
    realCoordinate ((placementHomeomorph p hp n).symm q) = 1 / 2
  rw [← he, mem_roundedCuff_iff p hp n 1, cuff_mem_iff p hp n]

set_option maxRecDepth 4096 in
/-- Given odd `p`, winding `n`, widths `δ i ∈ (0, 1)`, and radii
`R b ∈ (0, 1 / 15)`, let `E b` be planar diffeomorphisms fixing `0`
and `1`. Suppose the marked boundary homeomorphism `H` satisfies the
normalized rescaled pants formula at full rounding and the rescaled
self-band formula. Its self-band correction `T` is a smooth local
diffeomorphism at `T.symm y` whenever `y` is outside the actual rounded
exterior cuff and the ranges of the two native outer rim parametrizations
(X, lines 652–656 and 864–883). -/
theorem intrinsicRadialRescaledReference_local_of_off_cuff_and_outerRims
    (p : ℕ) (hp : Odd p) (n : ℤ) {δ : Fin 2 → ℝ}
    (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1) {R : Bool → ℝ}
    (hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15))
    (E : Bool → ℂ ≃ₘ[ℝ] ℂ) (hE : ∀ b, E b 0 = 0 ∧ E b 1 = 1)
    (H : MarkedSurface ≃ₜ ReferenceBoundary p hp)
    (hH : StandardPantsFormula p hp n 1 E H)
    (hband : RadialRescaledSelfBandFormula p hp n R hR H)
    (y : ReferenceBoundary p hp) (hy : y ∉ smoothCuffSet p hp n)
    (hrim : ∀ (e : Bool) (w : Circle), fullOuterSeamRim p hp e w ≠ y) :
    let T := (intrinsicSmoothSelfBandCorrection hδ hR).trans H
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ T (T.symm y) := by
  have hn : protectedSlabCoordinate p hp n y ≠ 1 / 2 :=
    fun h ↦ hy ((mem_smoothCuffSet_iff_protectedSlabCoordinate p hp n y).mpr h)
  rcases nativeBoundary_chart_cover p hp n y with
    ⟨e, z, rfl⟩ | ⟨q, rfl⟩ | ⟨b, q, rfl⟩ | ⟨b, e, w, rfl⟩ | ⟨e, w, rfl⟩
  · rw [protectedSlabCoordinate_endFace] at hn
    exact intrinsicRadialRescaledSmoothStrictEnd_preimage_local
      p hp n 1 hδ hR E hE H hH hband e z hn
  · let x := (outerShear n 1).symm q
    have hex : radialOuterWall p hp n 1 x = (outsideFaceDiffeomorph p hp q).val := by
      unfold radialOuterWall x
      rw [(outerShear n 1).apply_symm_apply]
    rw [← hex, protectedSlabCoordinate_radialOuterWall] at hn
    rw [← hex]
    exact intrinsicRadialRescaledSmoothOuterFace_preimage_local
      p hp n hδ hR E hE H hH hband x hn
  · cases b
    · exact intrinsicRadialRescaledSmoothPunctureWall_preimage_local
        p hp n 1 hδ hR E hE H hH hband 0 q
    · exact intrinsicRadialRescaledSmoothPunctureWall_preimage_local
        p hp n 1 hδ hR E hE H hH hband 1 q
  · exact intrinsicRadialRescaledSmoothInnerSeam_preimage_local
      p hp n hδ hR E hE H hH hband b e w
  · exact (hrim e w (fullOuterSeamMap_zero p hp e w).symm).elim

end ExoticS4.KnotBar.Satellite
