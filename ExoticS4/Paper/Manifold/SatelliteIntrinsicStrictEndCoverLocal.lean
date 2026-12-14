import ExoticS4.Paper.Manifold.SatelliteIntrinsicOpenPunctureWallLocal
import ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialRescaledEndPantsLocal

/-!
# Strict open end regions of the intrinsic boundary

Inverting the angular rounding locates each open end point away from the
separating chord in one strict half-annulus. Given the normalized pants and
self-band formulas for a marked boundary homeomorphism, the rescaled radius
gives the exact source parameter for the local diffeomorphism after self-band
height smoothing (X, lines 652–656 and 861–883).
-/

open TauCeti Set Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open BarAtlas EndPantsAnnuli InnerRadialRescale SeparatingSlit DrilledTube CornerRounding
open StandardMarking AnnulusEndpoint

open private planarEnd from ExoticS4.Paper.Manifold.SatelliteSmoothPolarCutSide
open private openWallPantsInclusion_local selfBandHeightSupport_subset_closedBands from
  ExoticS4.Paper.Manifold.SatelliteIntrinsicOpenPunctureWallLocal

attribute [local instance] finrank_real_complex_fact'

private abbrev PlaneDiff := ℂ ≃ₘ[ℝ] ℂ

/-- Each open native end point off the separating chord has a strict polar
parameter in its selected half-annulus (X, lines 652–656 and 864–883). -/
theorem exists_strictPlanarEnd (z : endFace) (hz : z.val.re ≠ 1 / 2) :
    ∃ x : strictParameters,
      (smoothHalfAnnulus (decide (1 / 2 < z.val.re))
        (x.val.1, ⟨x.val.2, x.property.1.le, x.property.2.le⟩)).val.val = z.val := by
  let b := decide (1 / 2 < z.val.re)
  let v : Pants := ⟨z.val, z.property.1.le, z.property.2.1.le, z.property.2.2.le⟩
  let q : halfPants b := ⟨v, by
    by_cases h : 1 / 2 < z.val.re
    · simpa only [b, decide_eq_true h, halfPants, mem_ofPred_eq, inHalf, v, ite_true] using h.le
    · simpa only [b, decide_eq_false h, halfPants, mem_ofPred_eq, inHalf, v,
        Bool.false_eq_true, ite_false] using le_of_not_gt h⟩
  obtain ⟨⟨w, t⟩, ht⟩ := (smoothHalfAnnulus b).surjective q
  have he : (smoothHalfAnnulus b (w, t)).val.val = z.val :=
    congrArg (fun u : halfPants b ↦ u.val.val) ht
  have h₀ : t ≠ 0 := by
    rintro rfl
    have hh : ‖z.val - center b‖ = 1 / 4 := by
      rw [← he, smoothHalfAnnulus_inner, halfAnnulus_inner, add_sub_cancel_left]
      simp
    cases hb : b
    · have h := z.property.1
      rw [hb] at hh
      simp [EndPantsAnnuli.center] at hh
      linarith
    · have h := z.property.2.1
      rw [hb] at hh
      simp [EndPantsAnnuli.center] at hh
      linarith
  have h₁ : t ≠ 1 := by
    rintro rfl
    rw [smoothHalfAnnulus_outer] at he
    rcases le_total (facing b w) (1 / 4) with hw | hw
    · exact z.property.2.2.ne (he ▸ (halfAnnulus_on_rim b w).mpr hw)
    · exact hz (he ▸ (halfAnnulus_on_chord b w).mpr hw)
  let x : strictParameters := ⟨(w, t.val),
    lt_of_le_of_ne t.property.1 (fun h ↦ h₀ (Subtype.ext h.symm)),
    lt_of_le_of_ne t.property.2 (fun h ↦ h₁ (Subtype.ext h))⟩
  exact ⟨x, he⟩

/-- For a strict target radius the normalized source uses the forward radial
rescaling (X, lines 652–656 and 864–883). -/
def strictEndSourceParameter (x : strictParameters) : strictParameters :=
  ⟨(x.val.1, rescale x.val.2), by
    have h₀ := rescale_strictMono x.property.1
    have h₁ := rescale_strictMono x.property.2
    rw [rescale_eq_div 0 (by norm_num), zero_div] at h₀
    rw [rescale_eq_self 1 (by norm_num)] at h₁
    exact ⟨h₀, h₁⟩⟩

/-- The inverse radial rescaling recovers exactly the strict target parameter
from its source value (X, lines 652–656 and 864–883). -/
theorem rescaledStrictEndParameter_source (x : strictParameters) :
    rescaledStrictEndParameter (strictEndSourceParameter x) = x := by
  apply Subtype.ext
  rw [rescaledStrictEndParameter_val]
  change (x.val.1, realHomeomorph.symm (realHomeomorph x.val.2)) = x.val
  rw [realHomeomorph.symm_apply_apply]

variable (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)

/-- The compact bar atlas used by its intrinsic boundary (X, lines 861–867). -/
local instance strictEndCoverBarChart : ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) :=
  barChartedSpace p hp
local instance strictEndCoverBarManifold : IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) :=
  barIsManifold p hp
local instance strictEndCoverBoundaryManifold : IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev IntrinsicBoundary := ↥((𝓡∂ 3).boundary (Bar p hp))

/-- The rounded image of a point off the original chord lies in one actual
strict intrinsic end chart (X, lines 652–656 and 864–883). -/
theorem exists_roundedPolarEnd (u : Bool) (z : endFace)
    (hz : ((roundedEndDiff s).symm z).val.re ≠ 1 / 2) :
    let b := decide (1 / 2 < ((roundedEndDiff s).symm z).val.re)
    ∃ x : strictParameters, roundedPolarEnd p hp s u b x =
      (endFaceDiffeomorph p hp u z).val := by
  obtain ⟨x, hx⟩ := exists_strictPlanarEnd ((roundedEndDiff s).symm z) hz
  refine ⟨x, ?_⟩
  have he : planarEnd (decide (1 / 2 < ((roundedEndDiff s).symm z).val.re)) x =
      (roundedEndDiff s).symm z := Subtype.ext hx
  unfold roundedPolarEnd
  rw [he, (roundedEndDiff s).apply_symm_apply]

private abbrev StandardPantsFormula (E : Bool → PlaneDiff)
    (H : MarkedSurface ≃ₜ IntrinsicBoundary p hp) :=
  ∀ (i : Fin 2) (z : planarPants), physicalBar p hp (H (pantsInclusion i z)).val =
    (radialRescaledPhysicalBoundary p hp n s
      ((normalizedChart p hp n s (decide (i = 1)) (E (decide (i = 1)))).symm z.val)).val

private theorem original_end_preimage_outside_selfBands {R : Bool → ℝ}
    (hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15))
    (H : MarkedSurface ≃ₜ IntrinsicBoundary p hp)
    (hband : RadialRescaledSelfBandFormula p hp n R hR H)
    (u : Bool) (z : endFace) :
    H.symm (endFaceDiffeomorph p hp u z).val ∉ ⋃ i, closedSelfBand i := by
  intro hx
  obtain ⟨i, ⟨⟨w, v⟩, he⟩⟩ := mem_iUnion.mp hx
  have he' : H (cuffInclusion i.castSucc (w, v.val)) = (endFaceDiffeomorph p hp u z).val := by
    change cuffInclusion i.castSucc (w, v.val) = H.symm (endFaceDiffeomorph p hp u z).val at he
    exact H.eq_symm_apply.mp he
  let b := decide (i = 1)
  let t := standardSelfHeight (hR b) v
  have hwall : (selfBandDiffeomorph p hp n b (w⁻¹, t)).val =
      (endFaceDiffeomorph p hp u z).val :=
    (hband i w v).symm.trans he'
  have hw := punctureWallDiffeomorph_middle p hp n b w⁻¹ t
  have heq := congrArg Subtype.val (hw.trans hwall)
  rw [punctureWallDiffeomorph_native] at heq
  have hh := congrArg (fun q : Pants × I ↦ q.2.val)
    ((fromPants_closed p hp).injective heq)
  change t.val = (endpointHeight u : ℝ) at hh
  cases u <;> simp [endpointHeight] at hh <;> linarith [t.property.1, t.property.2]

/-- Given widths `0 < δ i < 1`, radii `0 < R b < 1 / 15`, and a boundary
homeomorphism `H` satisfying `RadialRescaledSelfBandFormula`, precomposition
with the self-band height correction preserves the preimage of every native
open end point (X, lines 652–656 and 861–883). -/
theorem intrinsicRadialRescaledSmoothEnd_preimage_eq {δ : Fin 2 → ℝ}
    (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1) {R : Bool → ℝ}
    (hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15))
    (H : MarkedSurface ≃ₜ IntrinsicBoundary p hp)
    (hband : RadialRescaledSelfBandFormula p hp n R hR H)
    (u : Bool) (z : endFace) :
    let T := (intrinsicSmoothSelfBandCorrection hδ hR).trans H
    let y := (endFaceDiffeomorph p hp u z).val
    T.symm y = H.symm y := by
  let T := (intrinsicSmoothSelfBandCorrection hδ hR).trans H
  let y := (endFaceDiffeomorph p hp u z).val
  let x := H.symm y
  have hb := original_end_preimage_outside_selfBands p hp n hR H hband u z
  have hs : intrinsicSmoothSelfBandCorrection hδ hR x = x :=
    intrinsicSmoothSelfBandCorrection_of_not_mem hδ hR
      (fun hh ↦ hb (selfBandHeightSupport_subset_closedBands hδ hh))
  exact T.symm_apply_eq.mpr ((congrArg H hs).trans (H.apply_symm_apply y)).symm

set_option maxRecDepth 4096 in
/-- Given widths `0 < δ i < 1`, radii `0 < R b < 1 / 15`, and planar
diffeomorphisms `E b` fixing zero and one, suppose the same boundary
homeomorphism `H` satisfies the normalized rescaled pants formula at `s`
and `RadialRescaledSelfBandFormula`. After self-band height correction it is a
smooth local diffeomorphism at the preimage of each native open end point whose
inverse under the angular rounding lies off the separating chord
(X, lines 652–656 and 861–883). -/
theorem intrinsicRadialRescaledSmoothStrictEnd_preimage_local {δ : Fin 2 → ℝ}
    (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1) {R : Bool → ℝ}
    (hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15))
    (E : Bool → PlaneDiff) (hE : ∀ b, E b 0 = 0 ∧ E b 1 = 1)
    (H : MarkedSurface ≃ₜ IntrinsicBoundary p hp) (hH : StandardPantsFormula p hp n s E H)
    (hband : RadialRescaledSelfBandFormula p hp n R hR H)
    (u : Bool) (z : endFace) (hz : ((roundedEndDiff s).symm z).val.re ≠ 1 / 2) :
    let T := (intrinsicSmoothSelfBandCorrection hδ hR).trans H
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ T (T.symm (endFaceDiffeomorph p hp u z).val) := by
  let T := (intrinsicSmoothSelfBandCorrection hδ hR).trans H
  let y := (endFaceDiffeomorph p hp u z).val
  let x := H.symm y
  let b := decide (1 / 2 < ((roundedEndDiff s).symm z).val.re)
  let i : Fin 2 := if b then 1 else 0
  have hsel (c : Bool) : decide ((if c then 1 else 0 : Fin 2) = 1) = c := by
    cases c <;> decide
  have hi : decide (i = 1) = b := hsel b
  obtain ⟨a, ha⟩ := exists_roundedPolarEnd p hp s u z hz
  let r := strictEndSourceParameter a
  let q := normalizedEndPoint (E (decide (i = 1))) (hE _).1 (hE _).2 u (decide (i = 1)) r
  obtain ⟨he, hloc⟩ :=
    intrinsicRadialRescaledStandardBoundary_end_local p hp n s E hE H hH i u r
  change H (pantsInclusion i q) = roundedRescaledPolarEnd p hp s u (decide (i = 1)) r at he
  have htarget : roundedRescaledPolarEnd p hp s u (decide (i = 1)) r = y := by
    change roundedPolarEnd p hp s u (decide (i = 1)) (rescaledStrictEndParameter r) = y
    have hr : rescaledStrictEndParameter r = a := rescaledStrictEndParameter_source a
    rw [hi, hr]
    exact ha
  have heq : pantsInclusion i q = x := H.eq_symm_apply.mpr (he.trans htarget)
  have hx : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ H x := by
    rw [← heq]
    exact IsLocalDiffeomorphAt.of_comp_right (f := H) hloc (openWallPantsInclusion_local i q)
  change IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ T (T.symm y)
  rw [show T.symm y = x from intrinsicRadialRescaledSmoothEnd_preimage_eq p hp n hδ hR H hband u z]
  exact intrinsicRadialRescaledSmoothSelfBand_local_of_local p hp n hδ hR H hband hx

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
