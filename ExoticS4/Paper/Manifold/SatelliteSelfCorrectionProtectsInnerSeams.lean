import ExoticS4.Paper.Manifold.SatelliteExteriorSlabProtectsWalls
import ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialRescaledInnerLocal

/-!
# Preservation of the native inner seams by the collar changes

The inner seams are the two end circles of each closed native puncture
cylinder. The physical heights in the self-band support are strictly
between these ends, and the protected exterior slab misses the whole
closed cylinders (X, lines 652–656 and 861–883).
-/

open TauCeti Set Topology Filter Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite

open BarAtlas CornerRounding CutPants DrilledTube EndPantsAnnuli InnerCorner
open AnnulusEndpoint SeparatingSlit StandardMarking

/-- The compact bar atlas used in the inner seam comparison (X, lines 861–867). -/
local instance protectedInnerSeamBarCharts (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

/-- Smoothness for the compact bar with this atlas (X, lines 861–867). -/
local instance protectedInnerSeamBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

/-- The induced intrinsic boundary manifold (X, lines 861–867). -/
local instance protectedInnerSeamBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev IntrinsicBoundary (p : ℕ) (hp : Odd p) := ↥((𝓡∂ 3).boundary (Bar p hp))
private abbrev PlaneDiff := ℂ ≃ₘ[ℝ] ℂ

private abbrev seam (p : ℕ) (hp : Odd p) (b u : Bool) (w : Circle) : IntrinsicBoundary p hp :=
  innerEdgeStrip p hp b u (w, ⟨0, by constructor <;> norm_num⟩)

namespace BarAtlas

/-- The native inner seam at either end of the bar is the endpoint of the
closed puncture cylinder with the same meridian angle (X, lines 652–656 and 864–883). -/
theorem innerEdgeStrip_zero_eq_closedPunctureWall (p : ℕ) (hp : Odd p) (n : ℤ)
    (b u : Bool) (w : Circle) :
    seam p hp b u w = (physicalBoundary p hp).symm
      (placementHomeomorph p hp n (closedPunctureWallCoordinates b w (endpointHeight u))) := by
  let a := closedPunctureWallCoordinates b w (endpointHeight u)
  have hr : a.val ∈ retainedFaces := by
    cases u
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  let k : retainedFaces := ⟨a.val, hr⟩
  apply (physicalBoundary p hp).injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  change physicalBar p hp (seam p hp b u w).val =
    physicalBar p hp (boundarySurface p hp (boundaryTwist n a))
  rw [show a = ⟨k.val, Or.inl k.property⟩ from rfl, boundaryTwist_retained,
    boundarySurface_retained, innerEdgeStrip_zero]
  apply congrArg (physicalBar p hp)
  apply congrArg (fromPants p hp)
  apply Prod.ext
  · apply Subtype.ext
    rw [InnerCorner.cuff_coe]
    change InnerCorner.holeCenter b + _ = (halfAnnulus b (w, 0)).val.val
    rw [halfAnnulus_inner, show InnerCorner.holeCenter b = center b by cases b <;> rfl]
    ring
  · rfl

/-- The entire inner seam avoids the closed bound on exterior collar support
(X, lines 652–656 and 864–883). -/
theorem innerEdgeStrip_zero_not_mem_closure_protectedExteriorSlab (p : ℕ) (hp : Odd p)
    (n : ℤ) (b u : Bool) (w : Circle) :
    seam p hp b u w ∉ closure (protectedExteriorSlab p hp n : Set _) := by
  rw [innerEdgeStrip_zero_eq_closedPunctureWall p hp n]
  exact closedPunctureWall_not_mem_closure_protectedExteriorSlab p hp n b w (endpointHeight u)

end BarAtlas

namespace CutPants

open private isClosed_closedSelfBand
  from ExoticS4.Paper.Manifold.SatelliteSelfBandHeightHomeomorph
open private selfBandHeightSupport_subset_closedBands
  from ExoticS4.Paper.Manifold.SatelliteIntrinsicOpenPunctureWallLocal
open private StandardPantsFormula
  from ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialRescaledInnerLocal

variable (p : ℕ) (hp : Odd p) (n : ℤ)
variable {δ : Fin 2 → ℝ} (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1)
variable {R : Bool → ℝ} (hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15))

include hδ in
/-- Given widths `0 < δ i < 1`, radii `0 < R b < 1 / 15`, and a boundary
homeomorphism `H` satisfying `RadialRescaledSelfBandFormula`, the preimage
of each native inner seam avoids the closure of `selfBandHeightSupport δ`
(X, lines 652–656 and 861–883). -/
theorem innerSeam_preimage_not_mem_closure_selfBandHeightSupport
    (H : MarkedSurface ≃ₜ IntrinsicBoundary p hp)
    (hband : RadialRescaledSelfBandFormula p hp n R hR H)
    (b u : Bool) (w : Circle) :
    H.symm (seam p hp b u w) ∉ closure (selfBandHeightSupport δ) := by
  have hclosed : IsClosed (⋃ i, closedSelfBand i) :=
    isClosed_iUnion_of_finite isClosed_closedSelfBand
  intro hx
  obtain ⟨i, ⟨⟨z, v⟩, hv⟩⟩ :=
    mem_iUnion.mp (closure_minimal (selfBandHeightSupport_subset_closedBands hδ) hclosed hx)
  let d := decide (i = 1)
  let t := standardSelfHeight (hR d) v
  have he : H (cuffInclusion i.castSucc (z, v.val)) = seam p hp b u w :=
    H.eq_symm_apply.mp hv
  have hwall : (selfBandDiffeomorph p hp n d (z⁻¹, t)).val = seam p hp b u w :=
    (hband i z v).symm.trans he
  have hw := punctureWallDiffeomorph_middle p hp n d z⁻¹ t
  have hn := congrArg Subtype.val (hw.trans hwall)
  rw [punctureWallDiffeomorph_native, innerEdgeStrip_zero] at hn
  have hh := congrArg (fun q : Pants × I ↦ q.2.val) ((fromPants_closed p hp).injective hn)
  change t.val = (endpointHeight u : ℝ) at hh
  cases u <;> simp [endpointHeight] at hh <;> linarith [t.property.1, t.property.2]

private theorem preimage_germ_of_eq_off_closed
    (H K : MarkedSurface ≃ₜ IntrinsicBoundary p hp) {S : Set MarkedSurface}
    (hS : IsClosed S) (hK : ∀ x ∉ S, K x = H x) (y : IntrinsicBoundary p hp)
    (hy : H.symm y ∉ S) :
    K.symm y = H.symm y ∧
      (K : MarkedSurface → IntrinsicBoundary p hp) =ᶠ[𝓝 (H.symm y)] H := by
  refine ⟨K.symm_apply_eq.mpr ((hK _ hy).trans (H.apply_symm_apply y)).symm, ?_⟩
  filter_upwards [hS.isOpen_compl.mem_nhds hy] with z hz
  exact hK z hz

/-- Given widths `0 < δ i < 1`, radii `0 < R b < 1 / 15`, and a boundary
homeomorphism `H` satisfying `RadialRescaledSelfBandFormula`, precomposition
with the self-band height correction preserves the preimage of each inner seam
point and the germ of `H` there (X, lines 652–656 and 861–883). -/
theorem intrinsicRadialRescaledSmoothInnerSeam_preimage_germ
    (H : MarkedSurface ≃ₜ IntrinsicBoundary p hp)
    (hband : RadialRescaledSelfBandFormula p hp n R hR H)
    (b u : Bool) (w : Circle) :
    let T := (intrinsicSmoothSelfBandCorrection hδ hR).trans H
    let y := seam p hp b u w
    T.symm y = H.symm y ∧
      (T : MarkedSurface → IntrinsicBoundary p hp) =ᶠ[𝓝 (H.symm y)] H := by
  apply preimage_germ_of_eq_off_closed p hp H _ isClosed_closure
  · intro x hx
    exact congrArg H (intrinsicSmoothSelfBandCorrection_of_not_mem hδ hR
      (fun h ↦ hx (subset_closure h)))
  · exact innerSeam_preimage_not_mem_closure_selfBandHeightSupport p hp n hδ hR H hband b u w

/-- Given widths `0 < δ i < 1`, radii `0 < R b < 1 / 15`, and planar
diffeomorphisms `E b` fixing zero and one, suppose the same boundary
homeomorphism `H` satisfies the normalized rescaled pants formula at `s = 1`
and `RadialRescaledSelfBandFormula`. After self-band height correction it is a
smooth local diffeomorphism at the preimage of every native inner seam point
(X, lines 652–656 and 861–883). -/
theorem intrinsicRadialRescaledSmoothInnerSeam_preimage_local
    (E : Bool → PlaneDiff) (hE : ∀ b, E b 0 = 0 ∧ E b 1 = 1)
    (H : MarkedSurface ≃ₜ IntrinsicBoundary p hp) (hH : StandardPantsFormula p hp n 1 E H)
    (hband : RadialRescaledSelfBandFormula p hp n R hR H)
    (b u : Bool) (w : Circle) :
    let T := (intrinsicSmoothSelfBandCorrection hδ hR).trans H
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ T (T.symm (seam p hp b u w)) := by
  let i : Fin 2 := if b then 1 else 0
  have hi : decide (i = 1) = b := by cases b <;> decide
  let q : rescaledInnerParameters := ⟨(w, 0), by
    change (0 : ℝ) ∈ Ioo (-(1 / 192)) (1 / 192)
    constructor <;> norm_num⟩
  have hq : innerEdgeStrip p hp b u (rescaledInnerNativeParam q) = seam p hp b u w := by
    congr 1
  have he := intrinsicRadialRescaledStandardBoundary_inner_eq p hp n 1 E hE H hH i u q
  have hl := intrinsicRadialRescaledStandardBoundary_inner_local p hp n 1 E hE H hH i u q
  dsimp only at he hl
  rw [hi, hq] at he
  rw [hi] at hl
  have hsource := H.eq_symm_apply.mpr he
  rw [hsource] at hl
  obtain ⟨hpre, hnear⟩ :=
    intrinsicRadialRescaledSmoothInnerSeam_preimage_germ p hp n hδ hR H hband b u w
  dsimp only
  rw [hpre]
  exact hl.congr_of_eventuallyEq hnear

/-- Given boundary homeomorphisms `H` and `K` agreeing at every point whose
image under `H` lies outside the closure of the protected exterior slab,
`K` has the same preimage and germ as `H` at each native inner seam point
(X, lines 652–656 and 861–883). -/
theorem protectedExteriorSlab_preserves_innerSeam_germ
    (H K : MarkedSurface ≃ₜ IntrinsicBoundary p hp)
    (hK : ∀ x, H x ∉ closure (protectedExteriorSlab p hp n : Set _) → K x = H x)
    (b u : Bool) (w : Circle) :
    let y := seam p hp b u w
    K.symm y = H.symm y ∧
      (K : MarkedSurface → IntrinsicBoundary p hp) =ᶠ[𝓝 (H.symm y)] H := by
  let y := seam p hp b u w
  let S := H ⁻¹' closure (protectedExteriorSlab p hp n : Set _)
  have hy : H.symm y ∉ S := by
    change H (H.symm y) ∉ closure (protectedExteriorSlab p hp n : Set _)
    rw [H.apply_symm_apply]
    exact innerEdgeStrip_zero_not_mem_closure_protectedExteriorSlab p hp n b u w
  exact preimage_germ_of_eq_off_closed p hp H K
    (isClosed_closure.preimage H.continuous : IsClosed S) hK y hy

/-- Given boundary homeomorphisms `H` and `K` agreeing at every point whose
image under `H` lies outside the closure of the protected exterior slab,
if `H` is a smooth local diffeomorphism at the preimage of a native inner seam
point, then `K` has the same preimage and is a smooth local diffeomorphism there
(X, lines 652–656 and 861–883). -/
theorem protectedExteriorSlab_preserves_innerSeam_local
    (H K : MarkedSurface ≃ₜ IntrinsicBoundary p hp)
    (hK : ∀ x, H x ∉ closure (protectedExteriorSlab p hp n : Set _) → K x = H x)
    (b u : Bool) (w : Circle)
    (hH : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ H (H.symm (seam p hp b u w))) :
    K.symm (seam p hp b u w) = H.symm (seam p hp b u w) ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ K (K.symm (seam p hp b u w)) := by
  obtain ⟨he, hn⟩ := protectedExteriorSlab_preserves_innerSeam_germ p hp n H K hK b u w
  exact ⟨he, he.symm ▸ hH.congr_of_eventuallyEq hn⟩

end CutPants

end ExoticS4.KnotBar.Satellite.MarkedSatellite
