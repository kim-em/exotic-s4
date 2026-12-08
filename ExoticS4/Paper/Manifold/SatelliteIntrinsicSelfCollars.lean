import ExoticS4.Paper.Manifold.SatelliteDrilledBoundaryIdentification
import ExoticS4.Paper.Manifold.SatelliteSelfCuffCollars
import TauCeti.Geometry.Manifold.Boundary.SmoothMap

/-!
# Smooth coordinates at the physical self meridians

Both physical middle walls of the satellite pants carry their original
meridian angle and interval height in the intrinsic smooth boundary.
-/

open TauCeti Set Topology TopologicalSpace Manifold Function Metric
open scoped Manifold ContDiff unitInterval NNReal

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas
open CutPants EndPantsAnnuli SeparatingSlit DrilledTube

/-- The intrinsic and physically drilled boundary surfaces with the original placement. -/
def physicalBoundary (p : ℕ) (hp : Odd p) :
    (𝓡∂ 3).boundary (Bar p hp) ≃ₜ boundaryFaces p hp :=
  ((physicalBar p hp).image _).trans (.setCongr (physicalBar_image_boundary p hp))

/-- The entire native interval about the middle height of the self walls. -/
abbrev selfHeights : Opens ℝ := ⟨CutPants.InnerHeight,isOpen_Ioo⟩

local instance selfCollarCircleDimension : Fact (Module.finrank ℝ ℂ = 1+1) := ⟨by simp⟩

/-- The compact bar atlas in the successor dimension used by the intrinsic-boundary charts. -/
local instance selfCollarBarCharts (p : ℕ) (hp : Odd p) : ChartedSpace (EuclideanHalfSpace (2+1)) (Bar p hp) := barChartedSpace p hp
local instance selfCollarBarManifold (p : ℕ) (hp : Odd p) : IsManifold (𝓡∂ (2+1)) ∞ (Bar p hp) := barIsManifold p hp
local instance selfCollarBoundaryManifold (p : ℕ) (hp : Odd p) : IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)
/-- The native middle height uses its standard open-interval atlas. -/
local instance selfCollarHeightCharts : ChartedSpace ℝ (↥CutPants.InnerHeight) := inferInstanceAs (ChartedSpace ℝ selfHeights)

private abbrev WallModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev Wall := Circle × selfHeights

/-- The image of the specified physical wall in the intrinsic boundary. -/
def intrinsicBand (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) : Opens ((𝓡∂ 3).boundary (Bar p hp)) :=
  ⟨physicalBoundary p hp ⁻¹' selfBand p hp n b,(selfBand p hp n b).isOpen.preimage (physicalBoundary p hp).continuous⟩

private def wallChart (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) : Wall ≃ₜ intrinsicBand p hp n b :=
  (selfBandHomeomorph p hp n b).trans (((physicalBoundary p hp).symm.image _).trans
    (.setCongr ((physicalBoundary p hp).symm.image_eq_preimage_symm _)))

private def native (b : Bool) (q : Wall) : Pants × I :=
  ((halfAnnulus b (q.1,0)).val,⟨q.2.val,by linarith [q.2.property.1],by linarith [q.2.property.2]⟩)

open private ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants.near_wall
  from ExoticS4.Paper.Manifold.SatelliteSelfCuffCollars
open private ExoticS4.KnotBar.Satellite.MarkedSatellite.SeparatingSlit.placement_retained
  from ExoticS4.Paper.Manifold.SatelliteCutRegions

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

private def bankPoint (b : Bool) (q : Wall) : RegularPants.Bank :=
  RegularPants.nativeHomeomorph.symm ⟨native b q,native_regular b q⟩

private theorem bank_position (b : Bool) (q : Wall) :
    RegularPants.position (bankPoint b q) = (EndPantsAnnuli.center b + (q.1 : ℂ)/4,q.2.val) :=
  Prod.ext (halfAnnulus_inner b q.1) rfl

private theorem bank_smooth (b : Bool) : ContMDiff WallModel (𝓡∂ 3) ∞ (bankPoint b) := by
  intro q
  rw [←contMDiffWithinAt_univ,← RegularPants.contMDiffWithinAt_position_comp_iff]
  have h : ContMDiff WallModel RegularPants.ambientModel ∞ (fun w : Wall ↦ (EndPantsAnnuli.center b+(w.1:ℂ)/4,w.2.val)) := by
    apply ContMDiff.prodMk
    · exact contMDiff_const.add ((contMDiff_coe_sphere.comp contMDiff_fst).div_const _)
    · exact contMDiff_subtypeVal.comp contMDiff_snd
  exact (h q).contMDiffWithinAt.congr (fun w _ ↦ bank_position b w) (bank_position b q)

private theorem wallChart_value (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) (q : Wall) :
    ((wallChart p hp n b q).val).val = RegularPants.toBar p hp (bankPoint b q) := by
  apply (physicalBar p hp).injective
  change _ = physicalBar p hp (fromPants p hp (native b q))
  have hr : native b q ∈ retainedFaces := by
    change _ ∨ _ ∨ ‖((halfAnnulus b (q.1,0)).val : ℂ)‖ = _ ∨ ‖((halfAnnulus b (q.1,0)).val : ℂ)-1‖ = _
    rw [halfAnnulus_inner]
    cases b <;> simp [EndPantsAnnuli.center]
  have hh := ExoticS4.KnotBar.Satellite.MarkedSatellite.SeparatingSlit.placement_retained p hp n ⟨native b q,hr⟩
  exact ((physicalBar p hp).apply_symm_apply _).trans hh

private theorem wallChart_smooth (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) :
    ContMDiff WallModel (𝓡 2) ∞ (wallChart p hp n b) := by
  apply (TauCeti.ContMDiff.subtypeVal_comp_iff (intrinsicBand p hp n b) _).mp
  apply contMDiff_iff_comp_subtypeVal_boundary.mpr
  exact ((pants_local p hp).contMDiff.comp (bank_smooth b)).congr (wallChart_value p hp n b)

private theorem wallChart_symm_smooth (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) :
    ContMDiff (𝓡 2) WallModel ∞ (wallChart p hp n b).symm := by
  let h := wallChart p hp n b
  let f := bankPoint b ∘ h.symm
  have he (y : intrinsicBand p hp n b) : RegularPants.toBar p hp (f y) = y.val.val := by
    exact (wallChart_value p hp n b (h.symm y)).symm.trans (congrArg (fun x : intrinsicBand p hp n b ↦ x.val.val) (h.apply_symm_apply y))
  have hs : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ f := by
    apply ((pants_local p hp).comp_contMDiff_iff ((bank_smooth b).continuous.comp h.symm.continuous)).mp
    exact ((isImmersion_subtypeVal_boundary (n := 2) (k := ∞) (Bar p hp)).contMDiff.comp contMDiff_subtypeVal).congr he
  have hp' := RegularPants.position_smooth.comp hs
  have hz (y : intrinsicBand p hp n b) : RegularPants.position (f y) =
      (EndPantsAnnuli.center b+((h.symm y).1 : ℂ)/4,(h.symm y).2.val) := bank_position b (h.symm y)
  apply ContMDiff.prodMk
  · have hcomplex : ContMDiff (𝓡 2) 𝓘(ℝ,ℂ) ∞ (fun y ↦ ((h.symm y).1 : ℂ)) := by
      apply ((contMDiff_const (c := (4 : ℂ))).mul ((contMDiff_fst.comp hp').sub (contMDiff_const (c := EndPantsAnnuli.center b)))).congr
      intro y
      change ((h.symm y).1 : ℂ) = 4*((RegularPants.position (f y)).1-EndPantsAnnuli.center b)
      rw [hz]
      ring
    exact hcomplex.codRestrict_sphere (fun y ↦ (h.symm y).1.property)
  · apply (TauCeti.ContMDiff.subtypeVal_comp_iff selfHeights _).mp
    exact (contMDiff_snd.comp hp').congr (fun y ↦ (congrArg Prod.snd (hz y)).symm)

/-- The given physical self-meridian band is smoothly parametrized by its
original circle coordinate and the original height in the compact-bar boundary. -/
def selfBandDiffeomorph (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) :
    (Circle × selfHeights) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ),𝓡 2⟯ intrinsicBand p hp n b where
  toEquiv := (wallChart p hp n b).toEquiv
  contMDiff_toFun := wallChart_smooth p hp n b
  contMDiff_invFun := wallChart_symm_smooth p hp n b

/-- Under the drilling homeomorphism the smooth chart is precisely the
given physical self collar, for either strand and any specified winding. -/
theorem selfBandDiffeomorph_physical (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) (q : Circle × selfHeights) :
    physicalBoundary p hp (selfBandDiffeomorph p hp n b q).val = selfCollar p hp n b q :=
  (physicalBoundary p hp).apply_symm_apply _

/-- At height one half, the parametrized circle is the original oriented strand meridian. -/
theorem selfBandDiffeomorph_mid (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) (w : Circle) :
    physicalBoundary p hp (selfBandDiffeomorph p hp n b (w,⟨1/2,by norm_num⟩)).val =
      strandMeridian p hp n b w :=
  (selfBandDiffeomorph_physical p hp n b _).trans (selfCollar_mid p hp n b w)

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas
