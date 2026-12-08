import ExoticS4.Paper.Manifold.SatelliteRegularPants
import TauCeti.Geometry.Manifold.Instances.Cylinder
import TauCeti.Geometry.Manifold.Instances.HalfLine

/-!
# Smooth transitions at the inner satellite cuffs

The signed half-plane coordinates of each rounded corner agree smoothly with
the regular native pants bank on their actual overlap in the compact bar.
-/

open TauCeti Set Topology TopologicalSpace Manifold Function Metric
open scoped Manifold ContDiff unitInterval NNReal

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite
namespace AnnulusEndpoint

/-- Smooth angular, tangential and nonnegative normal coordinates of a corner. -/
abbrev CornerSpace := (Circle × ℝ) × EuclideanHalfSpace 1

/-- The product model for the angular, tangential and one-sided normal coordinates. -/
abbrev CornerModel := ((𝓡 1).prod 𝓘(ℝ)).prod (𝓡∂ 1)

/-- The original topological corner model in the genuine one-dimensional half-space coordinate. -/
def smoothCornerCoordinates : Model ≃ₜ CornerSpace where
  toFun x := ((x.1,x.2.1),EuclideanHalfSpace.normalRay x.2.2)
  invFun y := (y.1.1,y.1.2,⟨y.2.val 0,y.2.property⟩)
  left_inv x := Prod.ext rfl (Prod.ext rfl (Subtype.ext (EuclideanHalfSpace.normalRay_coe_apply_of_nonneg x.2.2.property)))
  right_inv y := Prod.ext rfl (EuclideanHalfSpace.normalRay_normalCoord y.2)
  continuous_toFun := (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
    (EuclideanHalfSpace.continuous_normalRay.comp (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)))
  continuous_invFun := (continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk
    (((EuclideanHalfSpace.contMDiff_val_zero (k := ∞)).continuous.comp continuous_snd).subtype_mk _))

end AnnulusEndpoint

namespace InnerCorner

open AnnulusEndpoint RegularPants

local instance : Fact (Module.finrank ℝ ℂ = 1+1) := ⟨by simp⟩

private theorem native_position (x : Bank) : ((nativeHomeomorph x).val.1 : ℂ) = (position x).1 := rfl

private theorem bank_nonempty : Nonempty Bank := by
  let z : Pants := ⟨-1,by
    change 1/4 ≤ ‖(-1:ℂ)‖ ∧ 1/4 ≤ ‖(-1:ℂ)-1‖ ∧ ‖(-1:ℂ)‖ ≤ 2
    norm_num⟩
  let t : I := ⟨1/2,by constructor <;> norm_num⟩
  have h : (z,t) ∈ nativeOpen := (mem_nativeOpen_iff _).mpr ⟨by norm_num [z],Or.inr (by norm_num [t])⟩
  exact ⟨nativeHomeomorph.symm ⟨(z,t),h⟩⟩

/-- The physical chart change from the regular pants bank to the marked inner corner,
with its supplied meridian angle and its genuine half-space coordinate. -/
def bankChange (p : ℕ) (hp : Odd p) (c u : Bool) : OpenPartialHomeomorph Bank CornerSpace :=
  have : Nonempty Bank := bank_nonempty
  ((toBar_isOpenEmbedding p hp).toOpenPartialHomeomorph _).trans
    ((chart p hp c u).trans smoothCornerCoordinates.toOpenPartialHomeomorph)

private def offset (c : Bool) (x : Bank) := (position x).1 - holeCenter c

private theorem offset_bound (c : Bool) (x : Bank) : 1/4 ≤ ‖offset c x‖ := by
  let z := (nativeHomeomorph x).val.1
  cases c
  · simpa [offset,holeCenter,← native_position] using z.property.1
  · exact z.property.2.1

private def puncturedOffset (c : Bool) (x : Bank) : puncturedSpace ℂ :=
  ⟨offset c x,mem_puncturedSpace.mpr (norm_pos_iff.mp (by linarith [offset_bound c x]))⟩

private def theta (c : Bool) (x : Bank) : Circle := (sphereProdRealDiffeomorph (n := 1) |>.symm (puncturedOffset c x)).1

private theorem offset_smooth (c : Bool) : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℂ) ∞ (offset c) :=
  (contMDiff_fst.comp position_smooth).sub contMDiff_const

private theorem theta_smooth (c : Bool) : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ (theta c) := by
  have h : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℂ) ∞ (puncturedOffset c) :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff (puncturedSpace ℂ) _).mp (offset_smooth c)
  exact contMDiff_fst.comp (sphereProdRealDiffeomorph (n := 1) |>.symm.contMDiff.comp h)

private def inward (u : Bool) (t : ℝ) := if u then 1-t else t

private theorem inward_smooth (u : Bool) : ContDiff ℝ ∞ (inward u) := by
  cases u
  · exact contDiff_id
  · exact contDiff_const.sub contDiff_id

private def radialHeight (c u : Bool) (x : Bank) : ℝ × ℝ := (‖offset c x‖ - 1/4,inward u (position x).2)

private theorem radialHeight_smooth (c u : Bool) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ × ℝ) ∞ (radialHeight c u) := by
  have hr : ContMDiff (𝓡∂ 3) 𝓘(ℝ) ∞ (fun x ↦ ‖offset c x‖) := fun x ↦
    (contDiffAt_norm ℝ (mem_puncturedSpace.mp (puncturedOffset c x).property)).contMDiffAt.comp x (offset_smooth c x)
  exact (hr.sub contMDiff_const).prodMk_space ((inward_smooth u).contMDiff.comp (contMDiff_snd.comp position_smooth))

private theorem radialHeight_ne (c u : Bool) (x : Bank) : radialHeight c u x ≠ (0,0) := by
  have h := (mem_nativeOpen_iff _).mp (nativeHomeomorph x).property
  rcases h.2 with h | h
  · have hh : 1/4 < ‖offset c x‖ := by
      cases c
      · simpa [offset,holeCenter,← native_position] using h.1
      · exact h.2
    exact fun e ↦ (sub_pos.mpr hh).ne' (congrArg Prod.fst e)
  · have hh : 0 < inward u (position x).2 := by
      cases u
      · exact h.1
      · exact sub_pos.mpr h.2
    exact fun e ↦ hh.ne' (congrArg Prod.snd e)

private theorem plane_smooth_bank (c u : Bool) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ × ℝ) ∞ (plane ∘ radialHeight c u) :=
  plane_smooth_off_corner.1.contMDiffOn.comp_contMDiff (radialHeight_smooth c u)
    (fun x ↦ radialHeight_ne c u x)

open private ExoticS4.KnotBar.Satellite.MarkedSatellite.InnerCorner.plane_nonneg
  ExoticS4.KnotBar.Satellite.MarkedSatellite.InnerCorner.wallHeight
  from ExoticS4.Paper.Manifold.SatelliteInnerCorner

private def forward (c u : Bool) (x : Bank) : CornerSpace :=
  let v := plane (radialHeight c u x)
  ((theta c x,v.1),EuclideanHalfSpace.normalRay v.2)

private theorem flat_nonneg (c u : Bool) (x : Bank) : 0 ≤ (plane (radialHeight c u x)).2 := by
  apply (ExoticS4.KnotBar.Satellite.MarkedSatellite.InnerCorner.plane_nonneg ..).mpr
  refine ⟨sub_nonneg.mpr (offset_bound c x),?_⟩
  let t := (nativeHomeomorph x).val.2
  cases u
  · exact t.property.1
  · exact sub_nonneg.mpr t.property.2

private theorem forward_smooth (c u : Bool) : ContMDiff (𝓡∂ 3) CornerModel ∞ (forward c u) := by
  have hp := plane_smooth_bank c u
  exact ((theta_smooth c).prodMk (contDiff_fst.contMDiff.comp hp)).prodMk
    ((contDiff_snd.contMDiff.comp hp).normalRay (flat_nonneg c u))

private theorem theta_coe (c : Bool) (x : Bank) :
    (theta c x : ℂ) = ‖offset c x‖⁻¹ • offset c x := rfl

private theorem bankChange_apply (p : ℕ) (hp : Odd p) (c u : Bool) (x : Bank)
    (hx : x ∈ (bankChange p hp c u).source) : bankChange p hp c u x = forward c u x := by
  have hx' : toBar p hp x ∈ (chart p hp c u).source := hx.2.1
  obtain ⟨b,hd,ht,he⟩ := (mem_chart_source_iff p hp c u _).mp hx'
  have hpos : 0 < 1/4 + depth b := by
    have := b.2.1.property.1
    unfold depth
    positivity
  have hq := (fromPants_closed p hp).injective he
  have hw : offset c x = (1/4 + depth b) • (b.1 : ℂ) := by
    have hh := congrArg (fun q : Pants × I ↦ (q.1 : ℂ)) hq
    change holeCenter c + ((1/4+depth b:ℝ):ℂ)*(b.1:ℂ) = (position x).1 at hh
    change (position x).1 - holeCenter c = _
    rw [← hh,add_sub_cancel_left,Complex.real_smul]
  have hn : ‖offset c x‖ = 1/4 + depth b := by
    rw [hw,norm_smul,Real.norm_of_nonneg hpos.le,Circle.norm_coe,mul_one]
  have hθ : theta c x = b.1 := Subtype.ext (by
    rw [theta_coe,hn,hw,smul_smul,inv_mul_cancel₀ hpos.ne',one_smul])
  have hv : radialHeight c u x = (depth b,(b.2.2:ℝ)) := by
    apply Prod.ext
    · change ‖offset c x‖ - 1/4 = _
      rw [hn]; ring
    · have hh := congrArg (fun q : Pants × I ↦ (q.2:ℝ)) hq
      change ((ExoticS4.KnotBar.Satellite.MarkedSatellite.InnerCorner.wallHeight u b.2.2):ℝ) = (position x).2 at hh
      change inward u (position x).2 = _
      rw [← hh]
      cases u <;> simp [inward,ExoticS4.KnotBar.Satellite.MarkedSatellite.InnerCorner.wallHeight]
  have hvv := (chart_radialBlock p hp c u b hd ht).2
  rw [he] at hvv
  change smoothCornerCoordinates (chart p hp c u (toBar p hp x)) = _
  apply Prod.ext
  · exact Prod.ext ((congrArg Prod.fst hvv).trans hθ.symm)
      (by change _ = (plane (radialHeight c u x)).1; rw [hv]; exact congrArg (fun w : Circle × ℝ × ℝ ↦ w.2.1) hvv)
  · change EuclideanHalfSpace.normalRay _ = EuclideanHalfSpace.normalRay (plane (radialHeight c u x)).2
    rw [hv]
    exact congrArg EuclideanHalfSpace.normalRay (congrArg (fun w : Circle × ℝ × ℝ ↦ w.2.2) hvv)

/-- The actual change of charts from the smooth native bank into each marked rounded corner is smooth. -/
theorem bankChange_smooth (p : ℕ) (hp : Odd p) (c u : Bool) :
    ContMDiffOn (𝓡∂ 3) CornerModel ∞ (bankChange p hp c u) (bankChange p hp c u).source :=
  (forward_smooth c u).contMDiffOn.congr fun x hx ↦ bankChange_apply p hp c u x hx

private def readPlane (q : CornerSpace) : ℝ × ℝ := (q.1.2,q.2.val 0)

private theorem readPlane_smooth : ContMDiff CornerModel 𝓘(ℝ,ℝ × ℝ) ∞ readPlane :=
  (contMDiff_snd.comp contMDiff_fst).prodMk_space (EuclideanHalfSpace.contMDiff_val_zero.comp contMDiff_snd)

private theorem readPlane_forward (c u : Bool) (x : Bank) :
    readPlane (forward c u x) = plane (radialHeight c u x) :=
  Prod.ext rfl (EuclideanHalfSpace.normalRay_coe_apply_of_nonneg (flat_nonneg c u x))

private def restore (c u : Bool) (q : CornerSpace) : ℂ × ℝ :=
  let v := plane.symm (readPlane q)
  (holeCenter c + (1/4 + v.1) • (q.1.1 : ℂ),inward u v.2)

private theorem restore_forward (c u : Bool) (x : Bank) : restore c u (forward c u x) = position x := by
  simp only [restore,readPlane_forward,Homeomorph.symm_apply_apply]
  apply Prod.ext
  · change holeCenter c + (1/4+(‖offset c x‖ - 1/4)) • (theta c x : ℂ) = _
    have hpos : 0 < ‖offset c x‖ := by linarith [offset_bound c x]
    rw [add_sub_cancel,theta_coe,smul_smul,mul_inv_cancel₀ hpos.ne',one_smul]
    change holeCenter c + ((position x).1 - holeCenter c) = (position x).1
    ring
  · change inward u (inward u (position x).2) = _
    cases u <;> simp [inward]

private theorem forward_symm_eq (p : ℕ) (hp : Odd p) (c u : Bool) (y : CornerSpace)
    (hy : y ∈ (bankChange p hp c u).target) : forward c u ((bankChange p hp c u).symm y) = y :=
  (bankChange_apply p hp c u _ ((bankChange p hp c u).map_target hy)).symm.trans ((bankChange p hp c u).right_inv hy)

/-- On the reverse chart overlap, the inverse recovers the original point of the
pants and its original interval height. -/
theorem bankChange_symm_position (p : ℕ) (hp : Odd p) (c u : Bool) (y : CornerSpace)
    (hy : y ∈ (bankChange p hp c u).target) :
    position ((bankChange p hp c u).symm y) =
      let v := plane.symm (y.1.2,y.2.val 0)
      (holeCenter c + (1/4+v.1) • (y.1.1 : ℂ),if u then 1-v.2 else v.2) := by
  exact (restore_forward c u _).symm.trans (congrArg (restore c u) (forward_symm_eq p hp c u y hy))

private theorem target_avoids (p : ℕ) (hp : Odd p) (c u : Bool) :
    MapsTo readPlane (bankChange p hp c u).target ({(0,0)} : Set (ℝ × ℝ))ᶜ := by
  intro y hy
  rw [← forward_symm_eq p hp c u y hy,readPlane_forward]
  have h0 : plane (0,0) = (0,0) := by rw [plane_apply]; norm_num [AnnulusCorner.flat]
  exact fun h ↦ radialHeight_ne c u _ (plane.injective (h.trans h0.symm))

/-- The inverse chart change into the regular bank is smooth, also along each
smooth boundary face adjacent to the corner circle. -/
theorem bankChange_symm_smooth (p : ℕ) (hp : Odd p) (c u : Bool) :
    ContMDiffOn CornerModel (𝓡∂ 3) ∞ (bankChange p hp c u).symm (bankChange p hp c u).target := by
  let S := (bankChange p hp c u).target
  let v := plane.symm ∘ readPlane
  have hv : ContMDiffOn CornerModel 𝓘(ℝ,ℝ × ℝ) ∞ v S :=
    plane_smooth_off_corner.2.contMDiffOn.comp readPlane_smooth.contMDiffOn (target_avoids p hp c u)
  have h₁ := contDiff_fst.contMDiff.comp_contMDiffOn hv
  have h₂ := contDiff_snd.contMDiff.comp_contMDiffOn hv
  have hang : ContMDiff CornerModel 𝓘(ℝ,ℂ) ∞ (fun w : CornerSpace ↦ (w.1.1 : ℂ)) :=
    contMDiff_coe_sphere.comp (contMDiff_fst.comp contMDiff_fst)
  have hs : ContMDiffOn CornerModel RegularPants.ambientModel ∞ (restore c u) S :=
    (contMDiffOn_const.add ((contMDiffOn_const.add h₁).smul hang.contMDiffOn)).prodMk
      ((inward_smooth u).contMDiff.comp_contMDiffOn h₂)
  have he : ContMDiffOn CornerModel RegularPants.ambientModel ∞ (position ∘ (bankChange p hp c u).symm) S :=
    hs.congr fun y hy ↦ bankChange_symm_position p hp c u y hy
  exact fun y hy ↦ contMDiffWithinAt_position_comp_iff.mp (he y hy)

/-- The mutually smooth native and rounded coordinate maps on their actual overlap. -/
def bankPartialDiffeomorph (p : ℕ) (hp : Odd p) (c u : Bool) :
    PartialDiffeomorph (𝓡∂ 3) CornerModel Bank CornerSpace ∞ where
  toPartialEquiv := (bankChange p hp c u).toPartialEquiv
  open_source := (bankChange p hp c u).open_source
  open_target := (bankChange p hp c u).open_target
  contMDiffOn_toFun := bankChange_smooth p hp c u
  contMDiffOn_invFun := bankChange_symm_smooth p hp c u

end InnerCorner
end ExoticS4.KnotBar.Satellite.MarkedSatellite
