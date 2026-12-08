import ExoticS4.Paper.Manifold.SatelliteIntrinsicFaces
import ExoticS4.Paper.Manifold.SatelliteRoundedCuff

/-!
# The external cuff on the regular native boundary charts

Outside the rounding neighborhoods the exterior cuff is the original vertical chord on
each planar end and the prescribed meridional spiral on the complementary annulus.
The bounds on the physical radius and longitude distance overlap the signed corner strips.
-/

open TauCeti Set Topology TopologicalSpace Manifold
open scoped unitInterval Manifold ContDiff

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CornerRounding

open AnnulusEndpoint BarAtlas DrilledTube SeparatingSlit

open private ambient_placed placed_end aspect aspect_agrees clip move turn_end angular_one
  wallQ wall_moved wall_placed turn width from ExoticS4.Paper.Manifold.SatelliteRoundedCuff

private theorem placed_mem_cuff (p : ℕ) (hp : Odd p) (n : ℤ) (q : pantsProductBoundary) :
    (placementHomeomorph p hp n q).val ∈ range (cuff p hp n) ↔ (q.val.1 : ℂ).re = 1/2 := by
  change placement p hp n q ∈ range ((placement p hp n) ∘ modelCuff) ↔ _
  rw [range_comp,(placement_closed p hp n).injective.mem_set_image,modelCuff_range]
  rfl

private theorem end_aspect (s : I) {r : ℝ} (hr : r ≤ 31/16) :
    aspect s r = 1 := by
  apply aspect_agrees
  have hc : clip r ≤ -(1/16) := min_le_of_right_le (max_le (by norm_num) (by linarith))
  have hs : clip r ≤ 0 := by linarith
  rw [(profile_far s (by rw [abs_of_nonpos hs]; linarith)).1,min_eq_left hs]

/-- At each end the original chord equation cuts out exactly the rounded cuff in
the smooth complex face chart up to physical radius `31/16`. -/
theorem endFace_mem_roundedCuff_iff (p : ℕ) (hp : Odd p) (n : ℤ) (s : I) (u : Bool)
    (q : endFace) (hr : ‖q.val‖ ≤ 31/16) :
    physicalBar p hp (endFaceDiffeomorph p hp u q).val.val ∈ range (roundedCuff p hp n s) ↔
      q.val.re = 1/2 := by
  let z : Pants := ⟨q.val,q.property.1.le,q.property.2.1.le,q.property.2.2.le⟩
  let t := endpointHeight u
  have ht : t = 0 ∨ t = 1 := by cases u <;> simp [t,endpointHeight]
  let w : pantsProductBoundary := ⟨(z,t),Or.inl (ht.imp_right Or.inl)⟩
  have he : physicalAmbient p hp n s (placementHomeomorph p hp n w) = placementHomeomorph p hp n w := by
    rw [ambient_placed]
    apply congrArg (placementHomeomorph p hp n)
    apply Subtype.ext
    refine Prod.ext (Subtype.ext ?_) rfl
    change move n s t q.val = q.val
    simp [move,end_aspect s hr,turn_end n s t ht,angular_one]
  have hv : (placementHomeomorph p hp n w).val = physicalBar p hp (endFaceDiffeomorph p hp u q).val.val :=
    congrArg Subtype.val (placed_end p hp n z t ht)
  rw [← hv,← he,mem_roundedCuff_iff,placed_mem_cuff]

private theorem turn_middle (n : ℤ) (s t : I) (h₀ : 1/16 ≤ width*t.val) (h₁ : 1/16 ≤ width*(1-t.val)) :
    turn n s t = 0 := by
  have h (x : ℝ) (hx : 1/16 ≤ x) : positive s x = x := by
    have hr : 0 ≤ x := by linarith
    rw [(profile_far s (by rwa [abs_of_nonneg hr])).2,max_eq_left hr]
  simp [turn,h _ h₀,h _ h₁]

/-- Away from both rounding windows in the complementary annulus, subtracting its original
winding from the meridional phase recovers the same vertical line `Re z = 1/2` at radius two. -/
theorem outsideFace_mem_roundedCuff_iff (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (q : Circle × outsideHeights) (h₀ : 1/16 ≤ (2*Real.pi-1)*q.2.val)
    (h₁ : 1/16 ≤ (2*Real.pi-1)*(1-q.2.val)) :
    physicalBar p hp (outsideFaceDiffeomorph p hp q).val.val ∈ range (roundedCuff p hp n s) ↔
      2 * ((Circle.exp (-(n*(2*Real.pi)*(1-q.2.val))) * q.1 : Circle) : ℂ).re = 1/2 := by
  let t : I := ⟨q.2.val,q.2.property.1.le,q.2.property.2.le⟩
  let a := (n : ℝ)*(2*Real.pi)*(1-t.val)
  let w := Circle.exp (-a) * q.1
  let v := wallQ w t
  have he : physicalAmbient p hp n s (placementHomeomorph p hp n v) = placementHomeomorph p hp n v := by
    rw [ambient_placed]
    apply congrArg (placementHomeomorph p hp n)
    change modelAmbient n s (wallQ w t) = wallQ w t
    rw [wall_moved,turn_middle n s t h₀ h₁,Circle.exp_zero,one_mul]
  have hturn : outerWallTurn n (w,t) = (q.1,t) := by
    refine Prod.ext ?_ rfl
    change Circle.exp a * (Circle.exp (-a) * q.1) = q.1
    rw [← mul_assoc,← Circle.exp_add,add_neg_cancel,Circle.exp_zero,one_mul]
  have hv : (placementHomeomorph p hp n v).val = physicalBar p hp (outsideFaceDiffeomorph p hp q).val.val := by
    rw [show (placementHomeomorph p hp n v).val = _ from wall_placed p hp n w t,hturn]
    rfl
  rw [← hv,← he,mem_roundedCuff_iff,placed_mem_cuff]
  change ((2:ℂ)*(w:ℂ)).re = _ ↔ _
  simp [Complex.mul_re,w,a,t]

open private phase_re from ExoticS4.Paper.Manifold.SatelliteCornerRounding

private theorem phase_cases (w : Circle) : 2*(w:ℂ).re = 1/2 ↔ ∃ b : Bool, w = corePhase b (1/2) := by
  have hr (b : Bool) : (corePhase b (1/2) : ℂ).re = 1/4 :=
    (phase_re b (by norm_num : (1/2 : ℝ)/2 ∈ Icc (-1) 1)).trans (by norm_num)
  constructor
  · intro h
    let a := corePhase true (1/2)
    have h₁ : (w:ℂ).re = (a:ℂ).re := by rw [hr true]; linarith
    have h₂ : (w:ℂ).im ^ 2 = (a:ℂ).im ^ 2 := by
      have hw := Complex.sq_norm_sub_sq_re (w:ℂ)
      have ha := Complex.sq_norm_sub_sq_re (a:ℂ)
      rw [Circle.norm_coe,h₁] at hw
      rw [Circle.norm_coe] at ha
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₂ with he | he
    · exact ⟨true,Subtype.ext (Complex.ext h₁ he)⟩
    · have hneg : corePhase false (1/2) = a⁻¹ := by simp [corePhase,a,sign,Circle.exp_neg]
      refine ⟨false,?_⟩
      rw [hneg]
      apply Subtype.ext
      rw [Circle.coe_inv_eq_conj]
      exact Complex.ext h₁ he
  · rintro ⟨b,rfl⟩
    rw [hr]
    norm_num

/-- On the regular part of the complementary annulus the cuff is exactly the two
wound longitude paths, with the original meridional phase at each end. -/
theorem outsideFace_mem_roundedCuff_iff_phase (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (q : Circle × outsideHeights) (h₀ : 1/16 ≤ (2*Real.pi-1)*q.2.val)
    (h₁ : 1/16 ≤ (2*Real.pi-1)*(1-q.2.val)) :
    physicalBar p hp (outsideFaceDiffeomorph p hp q).val.val ∈ range (roundedCuff p hp n s) ↔
      ∃ b : Bool, q.1 = Circle.exp (n*(2*Real.pi)*(1-q.2.val)) * corePhase b (1/2) := by
  rw [outsideFace_mem_roundedCuff_iff p hp n s q h₀ h₁,phase_cases]
  apply exists_congr
  intro b
  rw [Circle.exp_neg]
  exact inv_mul_eq_iff_eq_mul

/-- Smooth winding of the complementary annulus in its actual angular and height coordinates.
Its constant-meridian sections are the two exterior arcs on the regular part of the annulus. -/
def woundOutsideFace (p : ℕ) (hp : Odd p) (n : ℤ) :
    (Circle × outsideHeights) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ),𝓡 2⟯ (torusFaceMap_local p hp).image := by
  let a (t : outsideHeights) := (n : ℝ)*(2*Real.pi)*(1-t.val)
  have ha : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ a := contMDiff_const.mul (contMDiff_const.sub contMDiff_subtypeVal)
  let d : (Circle × outsideHeights) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ),(𝓡 1).prod 𝓘(ℝ)⟯ (Circle × outsideHeights) := {
    toFun := fun q ↦ (Circle.exp (a q.2)*q.1,q.2)
    invFun := fun q ↦ (Circle.exp (-a q.2)*q.1,q.2)
    left_inv := fun q ↦ by simp [← mul_assoc]
    right_inv := fun q ↦ by simp [← mul_assoc]
    contMDiff_toFun := ((contMDiff_circleExp.comp (ha.comp contMDiff_snd)).mul contMDiff_fst).prodMk contMDiff_snd
    contMDiff_invFun := ((contMDiff_circleExp.comp (ha.neg.comp contMDiff_snd)).mul contMDiff_fst).prodMk contMDiff_snd }
  exact d.trans (outsideFaceDiffeomorph p hp)

/-- In smooth once-unwound coordinates the two arcs of the actual cuff are constant
meridian sections, for every time of the ambient rounding. -/
theorem woundOutsideFace_mem_roundedCuff_iff (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (q : Circle × outsideHeights) (h₀ : 1/16 ≤ (2*Real.pi-1)*q.2.val)
    (h₁ : 1/16 ≤ (2*Real.pi-1)*(1-q.2.val)) :
    physicalBar p hp (woundOutsideFace p hp n q).val.val ∈ range (roundedCuff p hp n s) ↔
      ∃ b : Bool, q.1 = corePhase b (1/2) := by
  let t := Circle.exp ((n:ℝ)*(2*Real.pi)*(1-q.2.val))
  change physicalBar p hp (outsideFaceDiffeomorph p hp (t*q.1,q.2)).val.val ∈ range (roundedCuff p hp n s) ↔ _
  rw [outsideFace_mem_roundedCuff_iff_phase p hp n s (t*q.1,q.2) h₀ h₁]
  exact exists_congr fun _ ↦ mul_right_inj t

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CornerRounding
