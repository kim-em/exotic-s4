import ExoticS4.Paper.Manifold.SatelliteExternalPreferredSmoothPhase
import ExoticS4.Paper.Manifold.SatelliteHorizontalCuffNativeChart
import ExoticS4.Paper.Manifold.SatelliteSmoothExternalCollar

/-!
# Exact relative replacement of the standard exterior collar

The preferred smooth external annulus pulls back through the same rescaled
marking on an arbitrarily small prescribed neighborhood of the original cuff.
Its central parameter is the reversed preferred smooth phase, and the two
signs agree with the old collar. This construction realizes the separating
external circle of Paper X, §2.4, lines 867–878, in the boundary marking of
§2.2, lines 648–655.
-/

open TauCeti Set Topology TopologicalSpace Manifold
open scoped unitInterval Manifold ContDiff

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CornerRounding

open CutPants DrilledTube SeparatingSlit StandardMarking BarAtlas

/-- The compact bar charts used for the smooth external collar (X, lines 652–656). -/
local instance replacementBicollarBarCharts (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2+1)) (Bar p hp) := barChartedSpace p hp

/-- Smoothness of the compact bar atlas used in the replacement (X, lines 652–656). -/
local instance replacementBicollarBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2+1)) ∞ (Bar p hp) := barIsManifold p hp

/-- The induced boundary manifold used for the smooth collar comparison (X, lines 652–656). -/
local instance replacementBicollarBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev cyl := (𝓡 1).prod 𝓘(ℝ)

private def reverseCollarPhase : (Circle × ℝ) ≃ₘ⟮cyl,cyl⟯ (Circle × ℝ) :=
  (show Circle ≃ₘ⟮𝓡 1,𝓡 1⟯ Circle from
    { (Homeomorph.inv Circle).toEquiv with
      contMDiff_toFun := contMDiff_id.inv
      contMDiff_invFun := contMDiff_id.inv }).prodCongr
    (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)

open private unplace unplace_apply unplace_rescaled
  from ExoticS4.Paper.Manifold.SatelliteHorizontalCuffNativeChart
open private polarBand polarBand_zero
  from ExoticS4.Paper.Manifold.SatellitePhysicalPolarCollar

private theorem oldPolarCollar_signs (p : ℕ) (hp : Odd p) (x : Circle × ℝ) :
    let a := polarCollar p hp longitudeWinding 1 x
    let r := realCoordinate (unplace p hp longitudeWinding 1 a)
    (1/2 < r ↔ 0 < x.2) ∧ (r < 1/2 ↔ x.2 < 0) := by
  dsimp only
  let r := realCoordinate
    (unplace p hp longitudeWinding 1 (polarCollar p hp longitudeWinding 1 x))
  have hl (hx : x.2 < 0) : r < 1/2 := by
    have h := (polarCollar_off p hp longitudeWinding 1 x.1 hx.ne).1
    rw [decide_eq_false hx.not_gt,roundedChart_source] at h
    exact h.1
  have hu (hx : 0 < x.2) : 1/2 < r := by
    have h := (polarCollar_off p hp longitudeWinding 1 x.1 hx.ne').1
    rw [decide_eq_true hx,roundedChart_source] at h
    exact h.1
  have hz (hx : x.2 = 0) : r = 1/2 := by
    change realCoordinate (unplace p hp longitudeWinding 1
      (polarBand p hp longitudeWinding 1 (x.1,x.2))) = _
    rw [hx,polarBand_zero]
    change realCoordinate (unplace p hp longitudeWinding 1
      (physicalAmbient p hp longitudeWinding 1
        (sectorSlit p hp longitudeWinding false (polarRim x.1)))) = _
    rw [unplace_apply,Homeomorph.symm_apply_apply]
    exact sectorSlit_on_chord p hp longitudeWinding false _
  change (1/2 < r ↔ _) ∧ (r < 1/2 ↔ _)
  rcases lt_trichotomy x.2 0 with h | h | h
  · exact ⟨iff_of_false (hl h).not_gt h.not_gt, iff_of_true (hl h) h⟩
  · simp [h,hz h]
  · exact ⟨iff_of_true (hu h) h, iff_of_false (hu h).not_gt h.not_gt⟩

/-- In the actual rescaled marked collar at the preferred winding and final
rounding time, both signs still identify their original physical strand regions
(X l.652–656, 864–883). -/
theorem rescaledPolarCollar_strandRegions (p : ℕ) (hp : Odd p) (x : Circle × ℝ) :
    let a := radialRescaledPhysicalBoundary p hp longitudeWinding 1
      (polarCollar p hp longitudeWinding 1 x)
    ((physicalAmbient p hp longitudeWinding 1).symm a ∈
      strandRegion p hp longitudeWinding true ↔ 0 < x.2) ∧
    ((physicalAmbient p hp longitudeWinding 1).symm a ∈
      strandRegion p hp longitudeWinding false ↔ x.2 < 0) := by
  let a := polarCollar p hp longitudeWinding 1 x
  let y := radialRescaledPhysicalBoundary p hp longitudeWinding 1 a
  change (1/2 < realCoordinate ((placementHomeomorph p hp longitudeWinding).symm
    ((physicalAmbient p hp longitudeWinding 1).symm y)) ↔ 0 < x.2) ∧
    (realCoordinate ((placementHomeomorph p hp longitudeWinding).symm
      ((physicalAmbient p hp longitudeWinding 1).symm y)) < 1/2 ↔ x.2 < 0)
  rw [← unplace_apply p hp longitudeWinding 1 y]
  have he := radialProductBoundaryWith_realSigns innerRadialParameterChange
    (unplace p hp longitudeWinding 1 a)
  rw [← unplace_rescaled p hp longitudeWinding 1 a] at he
  have h := oldPolarCollar_signs p hp x
  exact ⟨he.2.trans h.1,he.1.trans h.2⟩

private theorem rescaledMarking_markedCuff (p : ℕ) (hp : Odd p)
    (H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp))
    (hH : ∀ x : Circle × ℝ, physicalBar p hp (H (cuffInclusion 2 x)).val =
      (radialRescaledPhysicalBoundary p hp longitudeWinding 1
        (polarCollar p hp longitudeWinding 1 x)).val)
    (w : Circle) :
    physicalBar p hp (H (markedCuff 2 w)).val =
      (threeCuffs p hp longitudeWinding 1 2 (modelCuffPhase p hp longitudeWinding 2 w)).val := by
  change physicalBar p hp (H (cuffInclusion 2 (w,0))).val = _
  rw [hH]
  have h :
      polarCollar p hp longitudeWinding 1 (w,0) =
        threeCuffs p hp longitudeWinding 1 2 (modelCuffPhase p hp longitudeWinding 2 w) := by
    rw [polarCollar_zero]
    apply Subtype.ext
    exact roundedSectorCollar_zero p hp longitudeWinding 1 _
  rw [h,radialRescaledPhysicalBoundary_threeCuffs]

/-- Given a boundary homeomorphism that agrees with the radially rescaled polar
collar on the external cylinder, pull back the preferred smooth bicollar into
any open neighborhood of the external cuff. The pullback preserves the two
strict signed sides and realizes the reversed preferred phase at depth zero.
This models the separating external circle of Paper X, §2.4, lines 867–878,
with the boundary marking of §2.2, lines 648–655. -/
theorem exists_rescaledMarkedExternalBicollar (p : ℕ) (hp : Odd p)
    (H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp))
    (hH : ∀ x : Circle × ℝ, physicalBar p hp (H (cuffInclusion 2 x)).val =
      (radialRescaledPhysicalBoundary p hp longitudeWinding 1
        (polarCollar p hp longitudeWinding 1 x)).val)
    {O : Set MarkedSurface} (hO : IsOpen O) (hcuff : range (markedCuff 2) ⊆ O) :
    ∃ (W : Opens ((𝓡∂ 3).boundary (Bar p hp)))
      (C : (Circle × ℝ) ≃ₘ⟮cyl,𝓡 2⟯ W)
      (J : OpenPartialHomeomorph (Circle × ℝ) (Circle × ℝ)),
      J.source = univ ∧
      (∀ x, cuffInclusion 2 (J x) ∈ O) ∧
      W ≤ roundedSlitSlab p hp longitudeWinding ∧
      (∀ w, J (w,0) = ((preferredSmoothCuff p hp).reversedStandardPhase w,0)) ∧
      (∀ w, (C (w,0)).val = (preferredSmoothCuff p hp).toContinuousMap w⁻¹) ∧
      (∀ x, H (cuffInclusion 2 (J x)) = (C x).val) ∧
      ∀ x, (0 < (J x).2 ↔ 0 < x.2) ∧ ((J x).2 < 0 ↔ x.2 < 0) := by
  let D := preferredSmoothCuff p hp
  let b := (isOpenEmbedding_cuffInclusion 2).toOpenPartialHomeomorph (cuffInclusion 2)
  let A := O ∩ range (cuffInclusion 2)
  have hA : IsOpen A := hO.inter (isOpenEmbedding_cuffInclusion 2).isOpen_range
  have hphase (w : Circle) :
      H (markedCuff 2 (D.reversedStandardPhase w)) = D.toContinuousMap w⁻¹ :=
    D.reversedStandardPhase_apply H (rescaledMarking_markedCuff p hp H hH) w
  have hcover : smoothCuffSet p hp longitudeWinding ⊆ H '' A := by
    rw [← D.range_toContinuousMap]
    rintro _ ⟨w,rfl⟩
    let u := D.reversedStandardPhase w⁻¹
    refine ⟨markedCuff 2 u, ⟨hcuff (mem_range_self u), ⟨(u,0),rfl⟩⟩, ?_⟩
    simpa [u] using hphase w⁻¹
  obtain ⟨W,c,hW,hslab,hzero,hsign⟩ := exists_smooth_externalCollar_with_sides_of_range
    p hp longitudeWinding D.toContinuousMap D.smooth D.range_toContinuousMap
    (H.isOpenMap _ hA) hcover
  let C := reverseCollarPhase.trans c
  have hC (x : Circle × ℝ) : C x = c (x.1⁻¹,x.2) := rfl
  have hCzero (w : Circle) : (C (w,0)).val = D.toContinuousMap w⁻¹ :=
    hzero w⁻¹
  have hmem (x : Circle × ℝ) : H.symm (C x).val ∈ A := by
    obtain ⟨y,hy,he⟩ := hW (C x).property
    have he' : y = H.symm (C x).val := H.eq_symm_apply.mpr he
    exact he' ▸ hy
  let replacementTargetNonempty : Nonempty W := ⟨C (1,0)⟩
  let B := (W.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : W → (𝓡∂ 3).boundary (Bar p hp)))
  let J := (((C.toHomeomorph.toOpenPartialHomeomorph.trans B).trans
    H.symm.toOpenPartialHomeomorph).trans b.symm)
  have hb : b.target = range (cuffInclusion 2) :=
    IsOpenEmbedding.toOpenPartialHomeomorph_target (cuffInclusion 2)
      (isOpenEmbedding_cuffInclusion 2)
  have htarget (x : Circle × ℝ) : H.symm (C x).val ∈ b.target :=
    hb.symm ▸ (hmem x).2
  have hj (x : Circle × ℝ) : cuffInclusion 2 (J x) = H.symm (C x).val :=
    b.right_inv (htarget x)
  have hJ : J.source = univ := by
    apply eq_univ_of_forall
    intro x
    exact ⟨⟨⟨mem_univ _,mem_univ _⟩,mem_univ _⟩,htarget x⟩
  have hmark (x : Circle × ℝ) : H (cuffInclusion 2 (J x)) = (C x).val := by
    rw [hj,H.apply_symm_apply]
  refine ⟨W,C,J,hJ,?_,hslab,?_,hCzero,hmark,?_⟩
  · intro x
    rw [hj]
    exact (hmem x).1
  · intro w
    apply (isOpenEmbedding_cuffInclusion 2).injective
    rw [hj,hCzero,← hphase,H.symm_apply_apply]
    rfl
  · intro x
    let a := radialRescaledPhysicalBoundary p hp longitudeWinding 1
      (polarCollar p hp longitudeWinding 1 (J x))
    have ha : physicalBoundary p hp (C x).val = a := by
      apply Subtype.ext
      change physicalBar p hp (C x).val.val = a.val
      rw [← hmark]
      exact hH (J x)
    have h₀ := hsign x.1⁻¹ x.2
    rw [← hC x,ha] at h₀
    have h₁ := rescaledPolarCollar_strandRegions p hp (J x)
    exact ⟨h₁.1.symm.trans h₀.1,h₁.2.symm.trans h₀.2⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CornerRounding
