import ExoticS4.Paper.Manifold.SatelliteRoundedPants
import ExoticS4.Paper.Manifold.SatelliteSlitBicollar

/-!
# The annular collars of the satellite self meridians

The middle strip of each actual inner wall is a product with its original
meridian argument and native interval height. These two open annuli are fixed
throughout the marked ambient rounding (X l.652–656, 864–883).
-/

open Set Topology TopologicalSpace
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open EndPantsAnnuli SeparatingSlit DrilledTube CornerRounding

/-- The native open height interval about the middle of the inner strand walls. -/
abbrev InnerHeight := Ioo (1/4 : ℝ) (3/4)

private instance : Nonempty InnerHeight := ⟨⟨1/2, by norm_num⟩⟩

private def asHeight (t : InnerHeight) : I :=
  ⟨t.val, by linarith [t.property.1], by linarith [t.property.2]⟩

private def wallBand (b : Bool) : Opens pantsProductBoundary :=
  ⟨{q | q.val.2.val ∈ Ioo (1/4 : ℝ) (3/4) ∧
    1/4 < ‖q.val.1.val - center (!b)‖ ∧ ‖q.val.1.val‖ < 2},
    by
      have ht : Continuous (fun q : pantsProductBoundary ↦ q.val.2.val) := by fun_prop
      have he : Continuous (fun q : pantsProductBoundary ↦ ‖q.val.1.val-center (!b)‖) := by fun_prop
      have ho : Continuous (fun q : pantsProductBoundary ↦ ‖q.val.1.val‖) := by fun_prop
      exact (isOpen_Ioo (a := 1/4) (b := 3/4) |>.preimage ht).inter
        ((isOpen_lt (continuous_const (y := 1/4)) he).inter (isOpen_lt ho (continuous_const (y := 2))))⟩

private theorem wall_radius (b : Bool) (x : wallBand b) : ‖x.val.val.1.val-center b‖ = 1/4 := by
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

private theorem near_wall (b : Bool) (w : Circle) :
    1/4 < ‖center b + (w : ℂ)/4-center (!b)‖ ∧ ‖center b+(w:ℂ)/4‖ < 2 := by
  have ha := norm_sub_le (center b + (w : ℂ)/4-center (!b)) ((w:ℂ)/4)
  have he : center b + (w : ℂ)/4-center (!b)-(w:ℂ)/4 = center b-center (!b) := by ring
  rw [he] at ha
  have hb := norm_add_le (center b) ((w:ℂ)/4)
  have hw : ‖(w:ℂ)/4‖ = 1/4 := by simp
  rw [hw] at ha hb
  have hc : ‖center b-center (!b)‖ = 1 := by cases b <;> norm_num [EndPantsAnnuli.center]
  have hd : ‖center b‖ ≤ 1 := by cases b <;> norm_num [EndPantsAnnuli.center]
  exact ⟨by linarith, by linarith⟩

private def toBand (b : Bool) (q : Circle × InnerHeight) : wallBand b := by
  let z := (halfAnnulus b (q.1, 0)).val
  have hz : z.val = center b + (q.1:ℂ)/4 := halfAnnulus_inner b _
  have hn : ‖z.val-center b‖ = 1/4 := by rw [hz, add_sub_cancel_left]; simp
  have hr : (z, asHeight q.2) ∈ retainedFaces := by
    refine Or.inr (Or.inr ?_)
    cases b
    · exact Or.inl (by simpa [EndPantsAnnuli.center] using hn)
    · exact Or.inr hn
  refine ⟨⟨(z, asHeight q.2), Or.inl hr⟩, q.2.property, ?_⟩
  change 1/4 < ‖z.val-center (!b)‖ ∧ ‖z.val‖ < 2
  rw [hz]
  exact near_wall b q.1

private def fromBand (b : Bool) (x : wallBand b) : Circle × InnerHeight :=
  (⟨4*(x.val.val.1.val-center b), mem_sphere_zero_iff_norm.mpr (by rw [norm_mul, wall_radius]; norm_num)⟩,
   ⟨x.val.val.2.val, x.property.1⟩)

private def nativeWall (b : Bool) : Circle × InnerHeight ≃ₜ wallBand b where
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
    exact (continuous_subtypeVal.comp ((halfAnnulus b).continuous.comp (continuous_fst.prodMk continuous_const))).prodMk
      ((continuous_subtypeVal.comp continuous_snd).subtype_mk _)
  continuous_invFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk; fun_prop
    · apply Continuous.subtype_mk; fun_prop

variable (p : ℕ) (hp : Odd p) (n : ℤ)

/-- The whole open middle band about the chosen self cuff, in the physical boundary. -/
def selfBand (b : Bool) : Opens (boundaryFaces p hp) :=
  ⟨(placementHomeomorph p hp n).symm ⁻¹' wallBand b,
    (wallBand b).isOpen.preimage (placementHomeomorph p hp n).symm.continuous⟩

/-- Product coordinates on the actual inner wall, with its native height and meridian argument. -/
def selfBandHomeomorph (b : Bool) : Circle × InnerHeight ≃ₜ selfBand p hp n b :=
  (nativeWall b).trans (((placementHomeomorph p hp n).image (wallBand b)).trans
    (.setCongr ((placementHomeomorph p hp n).image_eq_preimage_symm (wallBand b))))

/-- The open annular collar about the selected physical strand meridian. -/
def selfCollar (b : Bool) : OpenPartialHomeomorph (Circle × InnerHeight) (boundaryFaces p hp) :=
  ((selfBand p hp n b).isOpen.isOpenEmbedding_subtypeVal.comp (selfBandHomeomorph p hp n b).isOpenEmbedding).toOpenPartialHomeomorph _

/-- The full height strip is available around every meridian angle. -/
@[simp] theorem selfCollar_source (b : Bool) : (selfCollar p hp n b).source = univ := rfl

/-- The collar occupies precisely the selected physical inner wall at native heights between one quarter and three quarters. -/
theorem selfCollar_target (b : Bool) : (selfCollar p hp n b).target = selfBand p hp n b := by
  rw [selfCollar, IsOpenEmbedding.toOpenPartialHomeomorph_target]
  rw [(selfBandHomeomorph p hp n b).surjective.range_comp, Subtype.range_val]

/-- At middle height the collar traces the original based strand meridian pointwise. -/
theorem selfCollar_mid (b : Bool) (w : Circle) :
    selfCollar p hp n b (w, ⟨1/2, by norm_num⟩) = strandMeridian p hp n b w := rfl

/-- Unwinding the ambient placement gives the native circular wall with its original height. -/
theorem selfCollar_coordinates (b : Bool) (w : Circle) (t : InnerHeight) :
    let q := (placementHomeomorph p hp n).symm (selfCollar p hp n b (w,t))
    q.val.1.val = center b + (w:ℂ)/4 ∧ q.val.2.val = t.val := by
  change ((placementHomeomorph p hp n).symm (placementHomeomorph p hp n _)).val.1.val = _ ∧
    ((placementHomeomorph p hp n).symm (placementHomeomorph p hp n _)).val.2.val = _
  rw [Homeomorph.symm_apply_apply]
  exact ⟨halfAnnulus_inner b w,rfl⟩

/-- Both whole self collars remain fixed pointwise at every stage of the exterior rounding. -/
theorem ambient_selfCollar (s : I) (b : Bool) (w : Circle) (t : InnerHeight) :
    physicalAmbient p hp n s (selfCollar p hp n b (w,t)) = selfCollar p hp n b (w,t) := by
  let q := (placementHomeomorph p hp n).symm (selfCollar p hp n b (w,t))
  have he : ‖q.val.1.val‖ ≤ 15/8 := by
    rw [(selfCollar_coordinates p hp n b w t).1]
    apply (norm_add_le _ _).trans
    cases b <;> norm_num [EndPantsAnnuli.center]
  simpa only [q, Homeomorph.apply_symm_apply] using physicalAmbient_fixed_inner p hp n s q he

/-- The two middle collars occupy disjoint physical inner walls. -/
theorem selfCollars_disjoint :
    Disjoint (selfCollar p hp n false).target (selfCollar p hp n true).target := by
  rw [selfCollar_target, selfCollar_target]
  apply disjoint_left.mpr
  intro q h₀ h₁
  let z := (placementHomeomorph p hp n).symm q
  have hr := wall_radius false ⟨z, h₀⟩
  have hl : 1/4 < ‖z.val.1.val-center (!true)‖ := (show z ∈ wallBand true from h₁).2.1
  exact hl.ne' hr

/-- At every rounding time the exterior collar remains disjoint from each entire inner collar. -/
theorem selfCollar_ne_roundedExterior (s : I) (b : Bool) (w u : Circle) (t : InnerHeight) (v : ℝ) :
    selfCollar p hp n b (w,t) ≠ physicalAmbient p hp n s (slitCollar p hp n (u,v)) := by
  intro he
  have h := (physicalAmbient p hp n s).injective ((ambient_selfCollar p hp n s b w t).trans he)
  have hext := slitCollar_avoids_innerWalls p hp n u v
  dsimp only at hext
  rw [← h, (selfCollar_coordinates p hp n b w t).1] at hext
  have hr : ‖center b + (w:ℂ)/4 - center b‖ = 1/4 := by rw [add_sub_cancel_left]; simp
  cases b <;> simp [EndPantsAnnuli.center] at hr hext

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
