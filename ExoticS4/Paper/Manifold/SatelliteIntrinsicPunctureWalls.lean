import ExoticS4.Paper.Manifold.SatelliteIntrinsicSelfCollars
import ExoticS4.Paper.Manifold.SatelliteIntrinsicFaces

/-!
# Smooth coordinates on the full open puncture walls

The native height ranges over the entire interval between the two end faces.
The angle and height are those of the original physical wall in the compact
bar (X, lines 652–656 and 864–883).
-/

open TauCeti Set Topology TopologicalSpace Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas

open CutPants EndPantsAnnuli SeparatingSlit DrilledTube
open private ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants.near_wall from
  ExoticS4.Paper.Manifold.SatelliteSelfCuffCollars
open private ExoticS4.KnotBar.Satellite.MarkedSatellite.SeparatingSlit.placement_retained from
  ExoticS4.Paper.Manifold.SatelliteCutRegions

local instance punctureWallCircleDimension : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩

/-- The compact bar atlas used by its intrinsic boundary (X, lines 861–867). -/
local instance punctureWallBarChart (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

local instance punctureWallBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

local instance punctureWallBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev WallModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev Wall := Circle × outsideHeights

private def fullWallRegion (b : Bool) : Opens pantsProductBoundary :=
  ⟨{q | q.val.2.val ∈ Ioo (0 : ℝ) 1 ∧
    1/4 < ‖q.val.1.val - center (!b)‖ ∧ ‖q.val.1.val‖ < 2},
    by
      have ht : Continuous (fun q : pantsProductBoundary ↦ q.val.2.val) := by fun_prop
      have he : Continuous (fun q : pantsProductBoundary ↦ ‖q.val.1.val-center (!b)‖) := by fun_prop
      have ho : Continuous (fun q : pantsProductBoundary ↦ ‖q.val.1.val‖) := by fun_prop
      exact (isOpen_Ioo (a := 0) (b := 1) |>.preimage ht).inter
        ((isOpen_lt (continuous_const (y := 1 / 4)) he).inter
          (isOpen_lt ho (continuous_const (y := 2))))⟩

private theorem wall_radius (b : Bool) (x : fullWallRegion b) :
    ‖x.val.val.1.val - center b‖ = 1 / 4 := by
  obtain ⟨ht, hother, hout⟩ := x.property
  have h₀ : x.val.val.2 ≠ 0 := fun h ↦ by
    have := congrArg Subtype.val h
    change x.val.val.2.val = 0 at this
    linarith [ht.1]
  have h₁ : x.val.val.2 ≠ 1 := fun h ↦ by
    have := congrArg Subtype.val h
    change x.val.val.2.val = 1 at this
    linarith [ht.2]
  rcases x.val.property with hr | hr
  · rcases hr with h | h | h | h
    · exact (h₀ h).elim
    · exact (h₁ h).elim
    · cases b <;> simp [EndPantsAnnuli.center] at hother ⊢ <;> linarith
    · cases b <;> simp [EndPantsAnnuli.center] at hother ⊢ <;> linarith
  · exact (hout.ne ((mem_outerWall _).mp hr)).elim

private def toBand (b : Bool) (q : Circle × outsideHeights) : fullWallRegion b := by
  let z := (halfAnnulus b (q.1, 0)).val
  have hz : z.val = center b + (q.1:ℂ)/4 := halfAnnulus_inner b _
  have hn : ‖z.val-center b‖ = 1/4 := by rw [hz, add_sub_cancel_left]; simp
  have hr : (z, (⟨q.2.val, q.2.property.1.le, q.2.property.2.le⟩ : I)) ∈ retainedFaces := by
    refine Or.inr (Or.inr ?_)
    cases b
    · exact Or.inl (by simpa [EndPantsAnnuli.center] using hn)
    · exact Or.inr hn
  refine ⟨⟨(z, (⟨q.2.val, q.2.property.1.le, q.2.property.2.le⟩ : I)), Or.inl hr⟩, q.2.property, ?_⟩
  change 1/4 < ‖z.val-center (!b)‖ ∧ ‖z.val‖ < 2
  rw [hz]
  exact ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants.near_wall b q.1

private def fromBand (b : Bool) (x : fullWallRegion b) : Circle × outsideHeights :=
  (⟨4 * (x.val.val.1.val - center b),
      mem_sphere_zero_iff_norm.mpr (by rw [norm_mul, wall_radius]; norm_num)⟩,
   ⟨x.val.val.2.val, x.property.1⟩)

private def nativeWallHomeomorph (b : Bool) : Circle × outsideHeights ≃ₜ fullWallRegion b where
  toFun := toBand b
  invFun := fromBand b
  left_inv x := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change 4*((halfAnnulus b (x.1,0)).val.val - center b) = _
    rw [halfAnnulus_inner]; ring
  right_inv x := by
    refine Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext ?_) rfl))
    change (halfAnnulus b ((fromBand b x).1,0)).val.val = _
    rw [halfAnnulus_inner]
    change center b + 4*(x.val.val.1.val-center b)/4 = _
    ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have h : Continuous (fun q : Wall ↦ halfAnnulus b (q.1, 0)) :=
      (halfAnnulus b).continuous.comp (continuous_fst.prodMk continuous_const)
    exact (continuous_subtypeVal.comp h).prodMk
      ((continuous_subtypeVal.comp continuous_snd).subtype_mk _)
  continuous_invFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk; fun_prop
    · apply Continuous.subtype_mk; fun_prop

/-- The selected puncture wall in the native product boundary
(X, lines 652–656 and 864–883). -/
def punctureWallCoordinates (b : Bool) (q : Circle × outsideHeights) : pantsProductBoundary :=
  (nativeWallHomeomorph b q).val

/-- The native puncture wall uses radius one quarter and the original height
(X, lines 652–656 and 864–883). -/
theorem punctureWallCoordinates_val (b : Bool) (q : Circle × outsideHeights) :
    (punctureWallCoordinates b q).val =
      ((halfAnnulus b (q.1, 0)).val, ⟨q.2.val, q.2.property.1.le, q.2.property.2.le⟩) := rfl

section Physical

variable (p : ℕ) (hp : Odd p) (n : ℤ)

/-- The whole open puncture wall in the physical boundary, at all heights in `(0,1)`
(X, lines 652–656 and 864–883). -/
def physicalPunctureWall (b : Bool) : Opens (boundaryFaces p hp) :=
  ⟨(placementHomeomorph p hp n).symm ⁻¹' fullWallRegion b,
    (fullWallRegion b).isOpen.preimage (placementHomeomorph p hp n).symm.continuous⟩

/-- Product coordinates on the entire open puncture wall, with its native height
and meridian argument (X, lines 652–656 and 864–883). -/
def physicalPunctureWallHomeomorph (b : Bool) :
    Circle × outsideHeights ≃ₜ physicalPunctureWall p hp n b :=
  (nativeWallHomeomorph b).trans (((placementHomeomorph p hp n).image (fullWallRegion b)).trans
    (.setCongr ((placementHomeomorph p hp n).image_eq_preimage_symm (fullWallRegion b))))

end Physical

/-- The full open puncture wall in the intrinsic boundary
(X, lines 652–656 and 864–883). -/
def intrinsicPunctureWall (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) :
    Opens ((𝓡∂ 3).boundary (Bar p hp)) :=
  ⟨physicalBoundary p hp ⁻¹' physicalPunctureWall p hp n b,
    (physicalPunctureWall p hp n b).isOpen.preimage (physicalBoundary p hp).continuous⟩

private def wallChart (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) :
    Wall ≃ₜ intrinsicPunctureWall p hp n b :=
  (physicalPunctureWallHomeomorph p hp n b).trans (((physicalBoundary p hp).symm.image _).trans
    (.setCongr ((physicalBoundary p hp).symm.image_eq_preimage_symm _)))

private def native (b : Bool) (q : Wall) : Pants × I :=
  ((halfAnnulus b (q.1,0)).val,⟨q.2.val,by linarith [q.2.property.1],by linarith [q.2.property.2]⟩)

private theorem native_regular (b : Bool) (q : Wall) : native b q ∈ RegularPants.nativeOpen := by
  apply (RegularPants.mem_nativeOpen_iff _).mpr
  have hw := ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants.near_wall b q.1
  refine ⟨?_,Or.inr ⟨?_,?_⟩⟩
  · change ‖((halfAnnulus b (q.1,0)).val : ℂ)‖ < 2
    simpa only [halfAnnulus_inner] using hw.2
  · change 0 < q.2.val
    linarith [q.2.property.1]
  · change q.2.val < 1
    linarith [q.2.property.2]

private def wallPoint (b : Bool) (q : Wall) : RegularPants.Bank :=
  RegularPants.nativeHomeomorph.symm ⟨native b q,native_regular b q⟩

private theorem wall_position (b : Bool) (q : Wall) :
    RegularPants.position (wallPoint b q) = (EndPantsAnnuli.center b + (q.1 : ℂ)/4,q.2.val) :=
  Prod.ext (halfAnnulus_inner b q.1) rfl

private theorem wall_smooth (b : Bool) : ContMDiff WallModel (𝓡∂ 3) ∞ (wallPoint b) := by
  intro q
  rw [←contMDiffWithinAt_univ,← RegularPants.contMDiffWithinAt_position_comp_iff]
  have h : ContMDiff WallModel RegularPants.ambientModel ∞
      (fun w : Wall ↦ (EndPantsAnnuli.center b + (w.1 : ℂ) / 4, w.2.val)) := by
    apply ContMDiff.prodMk
    · exact contMDiff_const.add ((contMDiff_coe_sphere.comp contMDiff_fst).div_const _)
    · exact contMDiff_subtypeVal.comp contMDiff_snd
  exact (h q).contMDiffWithinAt.congr (fun w _ ↦ wall_position b w) (wall_position b q)

private theorem wallChart_value (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) (q : Wall) :
    ((wallChart p hp n b q).val).val = RegularPants.toBar p hp (wallPoint b q) := by
  apply (physicalBar p hp).injective
  change _ = physicalBar p hp (fromPants p hp (native b q))
  have hr : native b q ∈ retainedFaces := by
    change _ ∨ _ ∨ ‖((halfAnnulus b (q.1, 0)).val : ℂ)‖ = _ ∨
      ‖((halfAnnulus b (q.1, 0)).val : ℂ) - 1‖ = _
    rw [halfAnnulus_inner]
    cases b <;> simp [EndPantsAnnuli.center]
  have hh := ExoticS4.KnotBar.Satellite.MarkedSatellite.SeparatingSlit.placement_retained
    p hp n ⟨native b q, hr⟩
  exact ((physicalBar p hp).apply_symm_apply _).trans hh

private theorem wallChart_smooth (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) :
    ContMDiff WallModel (𝓡 2) ∞ (wallChart p hp n b) := by
  apply (TauCeti.ContMDiff.subtypeVal_comp_iff (intrinsicPunctureWall p hp n b) _).mp
  apply contMDiff_iff_comp_subtypeVal_boundary.mpr
  exact ((pants_local p hp).contMDiff.comp (wall_smooth b)).congr (wallChart_value p hp n b)

private theorem wallChart_symm_smooth (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) :
    ContMDiff (𝓡 2) WallModel ∞ (wallChart p hp n b).symm := by
  let h := wallChart p hp n b
  let f := wallPoint b ∘ h.symm
  have he (y : intrinsicPunctureWall p hp n b) : RegularPants.toBar p hp (f y) = y.val.val := by
    exact (wallChart_value p hp n b (h.symm y)).symm.trans
      (congrArg (fun x : intrinsicPunctureWall p hp n b ↦ x.val.val) (h.apply_symm_apply y))
  have hs : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ f := by
    have hc := (wall_smooth b).continuous.comp h.symm.continuous
    apply ((pants_local p hp).comp_contMDiff_iff hc).mp
    exact ((isImmersion_subtypeVal_boundary (n := 2) (k := ∞)
      (Bar p hp)).contMDiff.comp contMDiff_subtypeVal).congr he
  have hp' := RegularPants.position_smooth.comp hs
  have hz (y : intrinsicPunctureWall p hp n b) : RegularPants.position (f y) =
      (EndPantsAnnuli.center b+((h.symm y).1 : ℂ)/4,(h.symm y).2.val) := wall_position b (h.symm y)
  apply ContMDiff.prodMk
  · have hcomplex : ContMDiff (𝓡 2) 𝓘(ℝ,ℂ) ∞ (fun y ↦ ((h.symm y).1 : ℂ)) := by
      have hc := (contMDiff_fst.comp hp').sub (contMDiff_const (c := EndPantsAnnuli.center b))
      apply ((contMDiff_const (c := (4 : ℂ))).mul hc).congr
      intro y
      change ((h.symm y).1 : ℂ) = 4*((RegularPants.position (f y)).1-EndPantsAnnuli.center b)
      rw [hz]
      ring
    exact hcomplex.codRestrict_sphere (fun y ↦ (h.symm y).1.property)
  · apply (TauCeti.ContMDiff.subtypeVal_comp_iff outsideHeights _).mp
    exact (contMDiff_snd.comp hp').congr (fun y ↦ (congrArg Prod.snd (hz y)).symm)

/-- The full open puncture wall is smoothly parametrized by its original
meridian angle and native height (X, lines 652–656 and 864–883). -/
def punctureWallDiffeomorph (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) :
    (Circle × outsideHeights) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ),𝓡 2⟯ intrinsicPunctureWall p hp n b where
  toEquiv := (wallChart p hp n b).toEquiv
  contMDiff_toFun := wallChart_smooth p hp n b
  contMDiff_invFun := wallChart_symm_smooth p hp n b

/-- The intrinsic wall chart in the original compact satellite placement
(X, lines 652–656 and 864–883). -/
theorem punctureWallDiffeomorph_physical (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool)
    (q : Circle × outsideHeights) :
    physicalBoundary p hp (punctureWallDiffeomorph p hp n b q).val =
      placementHomeomorph p hp n (punctureWallCoordinates b q) :=
  (physicalBoundary p hp).apply_symm_apply _

/-- The open wall chart has the original planar and interval coordinates
in the compact bar (X, lines 652–656 and 864–883). -/
theorem punctureWallDiffeomorph_native (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool)
    (q : Circle × outsideHeights) :
    (punctureWallDiffeomorph p hp n b q).val.val =
      fromPants p hp ((halfAnnulus b (q.1, 0)).val,
        ⟨q.2.val, q.2.property.1.le, q.2.property.2.le⟩) :=
  wallChart_value p hp n b q

/-- On the original middle band the two intrinsic wall charts have identical
meridian-angle and height parameters (X, lines 652–656 and 864–883). -/
theorem punctureWallDiffeomorph_middle (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool)
    (w : Circle) (t : selfHeights) :
    (punctureWallDiffeomorph p hp n b
      (w, ⟨t.val, by constructor <;> linarith [t.property.1, t.property.2]⟩)).val =
        (selfBandDiffeomorph p hp n b (w, t)).val := by
  apply (physicalBoundary p hp).injective
  rw [punctureWallDiffeomorph_physical, selfBandDiffeomorph_physical]
  apply (placementHomeomorph p hp n).symm.injective
  rw [Homeomorph.symm_apply_apply]
  apply Subtype.ext
  rw [punctureWallCoordinates_val]
  obtain ⟨hw, ht⟩ := selfCollar_coordinates p hp n b w t
  exact Prod.ext (Subtype.ext ((halfAnnulus_inner b w).trans hw.symm)) (Subtype.ext ht.symm)

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas
