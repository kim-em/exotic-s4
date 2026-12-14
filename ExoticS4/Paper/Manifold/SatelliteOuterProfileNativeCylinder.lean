import ExoticS4.Paper.Manifold.SatelliteOuterRimNativeRadiusDerivative
import ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialOpenOuterWall
import TauCeti.Geometry.Manifold.Instances.Cylinder

/-!
# Outer ray profiles in native cylinder coordinates

Paper X, lines 652–656, specifies the cuff marking, and lines 864–883
describe the knot-bar boundary. For this boundary, the origin-centered polar
coordinates convert the strand-centered ray profile to a meridian phase and
a signed radial coordinate. The coordinate map is a smooth local diffeomorphism
at each strict outer rim, with positive outgoing radial derivative.
-/

open TauCeti Set Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.EndPantsAnnuli.RadialAngle

open CutPants RadialCollar SmoothRadialModel
open Manifold.Cone (radiusDomain)
attribute [local instance] finrank_real_complex_fact'

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)

open private radius_eq_rimRadius
  from ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialOpenOuterWall

private abbrev polarInverse :=
  (radialPolarDiffeomorph (V := ℂ) (n := 1)).symm

private def signedRadius : ℝ ≃ₘ[ℝ] ℝ where
  toFun r := r - 2
  invFun r := r + 2
  left_inv r := sub_add_cancel r 2
  right_inv r := add_sub_cancel_right r 2
  contMDiff_toFun := (contDiff_id.sub contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff

private def signedPolar (z : ℂ) : Cylinder :=
  (if h : z ≠ 0 then (polarInverse ⟨z, mem_puncturedSpace.mpr h⟩).2 else 1, ‖z‖ - 2)

private theorem signedPolar_direction {z : ℂ} (hz : z ≠ 0) :
    ((signedPolar z).1 : ℂ) = ‖z‖⁻¹ • z := by
  have h : (signedPolar z).1 = (polarInverse ⟨z, mem_puncturedSpace.mpr hz⟩).2 := by
    change (if h : z ≠ 0 then (polarInverse ⟨z, mem_puncturedSpace.mpr h⟩).2 else 1) = _
    rw [dite_eq_left hz]
  rw [h]
  exact coe_radialPolarDiffeomorph_symm_apply_snd (n := 1) ⟨z, mem_puncturedSpace.mpr hz⟩

private theorem signedPolar_local {z : ℂ} (hz : z ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) CylinderModel ∞ signedPolar z := by
  let v : puncturedSpace ℂ := ⟨z, mem_puncturedSpace.mpr hz⟩
  let swap := Diffeomorph.prodComm 𝓘(ℝ) (𝓡 1) radiusDomain Circle ∞
  let read (q : Circle × radiusDomain) : Cylinder := (q.1, signedRadius q.2.val)
  have hradius (r : radiusDomain) :
      IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : radiusDomain ↦ signedRadius t.val) r :=
    (isLocalDiffeomorph_subtype_val r).comp (hg := signedRadius.isLocalDiffeomorph r.val)
  have hread (q : Circle × radiusDomain) :
      IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ read q :=
    ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph q.1).prodMap (hradius q.2)
  have h := ((polarInverse.isLocalDiffeomorph v).comp
    (hg := swap.isLocalDiffeomorph (polarInverse v))).comp
    (hg := hread (swap (polarInverse v)))
  have he : signedPolar ∘ (Subtype.val : puncturedSpace ℂ → ℂ) = read ∘ (swap ∘ polarInverse) := by
    funext u
    have hu := mem_puncturedSpace.mp u.property
    apply Prod.ext
    · change (if h : (u : ℂ) ≠ 0 then
        (polarInverse ⟨u.val, mem_puncturedSpace.mpr h⟩).2 else 1) = (polarInverse u).2
      rw [dite_eq_left hu]
    · change ‖u.val‖ - 2 = ((polarInverse u).1 : ℝ) - 2
      rw [coe_radialPolarDiffeomorph_symm_apply_fst]
  exact IsLocalDiffeomorphAt.of_comp_right (he.symm ▸ h)
    (isLocalDiffeomorph_subtype_val v)

private def profileRay (b : Bool) (q : Cylinder) : ℂ :=
  ray b q.1 (RadialCollar.profile cutoff b q.1 q.2)

/-- The origin-centered meridian phase and signed radial coordinate of the
strand-centered ray profile. This coordinate map is used for the marked cuffs
and knot-bar boundary of Paper X, lines 652–656 and 864–883. -/
def outerProfileNativeCylinder (b : Bool) (q : Cylinder) : Cylinder :=
  signedPolar (profileRay b q)

/-- In the coordinates for the knot-bar boundary of Paper X, lines 864–883,
the signed radial coordinate is the distance from the outer disk center
minus its radius `2`. -/
theorem outerProfileNativeCylinder_depth (b : Bool) (q : Cylinder) :
    (outerProfileNativeCylinder b q).2 =
      ‖ray b q.1 (RadialCollar.profile cutoff b q.1 q.2)‖ - 2 := rfl

/-- At each nonzero ray profile point, the meridian phase is the unit vector
from the outer disk center. The cuff marking and knot-bar boundary are described
in Paper X, lines 652–656 and 864–883. -/
theorem outerProfileNativeCylinder_phase (b : Bool) (q : Cylinder)
    (hq : ray b q.1 (RadialCollar.profile cutoff b q.1 q.2) ≠ 0) :
    ((outerProfileNativeCylinder b q).1 : ℂ) =
      ‖ray b q.1 (RadialCollar.profile cutoff b q.1 q.2)‖⁻¹ •
        ray b q.1 (RadialCollar.profile cutoff b q.1 q.2) :=
  signedPolar_direction hq

private theorem profileRay_norm_at_one (b : Bool) (w : Circle) (hw : facing b w < 1 / 4) :
    ‖profileRay b (w, 1)‖ = 2 := by
  unfold profileRay
  rw [profile_one cutoff_one, ← halfAnnulus_outer]
  exact (halfAnnulus_on_rim b w).mpr hw.le

private theorem profileRay_ne_zero_at_one (b : Bool) (w : Circle) (hw : facing b w < 1 / 4) :
    profileRay b (w, 1) ≠ 0 := by
  intro h
  have hn := profileRay_norm_at_one b w hw
  rw [h, norm_zero] at hn
  norm_num at hn

/-- At the strict outer rim, the meridian phase is the rim direction and the
signed radial coordinate vanishes. The cuff marking and knot-bar boundary are
described in Paper X, lines 652–656 and 864–883. -/
theorem outerProfileNativeCylinder_at_one (b : Bool) (w : Circle)
    (hw : facing b w < 1 / 4) :
    outerProfileNativeCylinder b (w, 1) = (rimDirectionDiffeomorph b w, 0) := by
  have hn := profileRay_norm_at_one b w hw
  have hnon := profileRay_ne_zero_at_one b w hw
  have hr : 0 ≤ RadialCollar.profile cutoff b w 1 := by
    rw [profile_one cutoff_one, outerRadius_eq]
    exact one_div_nonneg.mpr ((rimInv_pos b w).le.trans (le_max_left _ _))
  have he : RadialCollar.profile cutoff b w 1 = rimRadius b w := radius_eq_rimRadius b w hr hn
  apply Prod.ext
  · apply Subtype.ext
    change ((signedPolar (profileRay b (w, 1))).1 : ℂ) =
      (1 / 2 : ℝ) • ray b w (rimRadius b w)
    rw [signedPolar_direction hnon, hn, inv_eq_one_div, ← he]
    rfl
  · exact sub_eq_zero.mpr hn

/-- The coordinate map for the knot-bar boundary of Paper X, lines 864–883,
is a smooth local diffeomorphism at the strict outer rim of either strand. -/
theorem outerProfileNativeCylinder_local_at_one (b : Bool) (w : Circle)
    (hw : facing b w < 1 / 4) :
    IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ (outerProfileNativeCylinder b) (w, 1) := by
  let θ := (w : ℂ).arg
  have he : Circle.exp θ = w := Circle.exp_arg w
  have ht : facing b (Circle.exp θ) < 1 / 4 := he.symm ▸ hw
  have h := ray_profile_local_at_one b ((slopeB_lt_slopeA_iff_facing b θ).mpr ht).ne'
  rw [he] at h
  exact h.comp (hg := signedPolar_local (profileRay_ne_zero_at_one b w hw))

/-- The transverse derivative of the signed radial coordinate at the strict
outer rim, measured in the strand-centered profile parameter. The boundary
geometry is described in Paper X, lines 864–883. -/
theorem hasDerivAt_outerProfileNativeDepth (b : Bool) (w : Circle)
    (hw : facing b w < 1 / 4) :
    HasDerivAt (fun t ↦ (outerProfileNativeCylinder b (w, t)).2)
      ((RadialCollar.profile cutoff b w 1 + (center b).re * (w : ℂ).re) / 16) 1 := by
  let θ := (w : ℂ).arg
  have he : Circle.exp θ = w := Circle.exp_arg w
  have ht : facing b (Circle.exp θ) < 1 / 4 := he.symm ▸ hw
  have h := (hasDerivAt_nativeRimRadius b ht).sub_const 2
  rw [← profile_exp, he] at h
  exact h

/-- The signed radial coordinate has positive derivative in the outgoing
direction on both strands at the strict outer rim. The boundary geometry is
described in Paper X, lines 864–883. -/
theorem deriv_outerProfileNativeDepth_pos (b : Bool) (w : Circle)
    (hw : facing b w < 1 / 4) :
    0 < deriv (fun t ↦ (outerProfileNativeCylinder b (w, t)).2) 1 := by
  let θ := (w : ℂ).arg
  have he : Circle.exp θ = w := Circle.exp_arg w
  have ht : facing b (Circle.exp θ) < 1 / 4 := he.symm ▸ hw
  have h := deriv_nativeRimRadius_pos b ht
  rw [(hasDerivAt_nativeRimRadius b ht).deriv, ← profile_exp, he] at h
  rwa [(hasDerivAt_outerProfileNativeDepth b w hw).deriv]

end ExoticS4.KnotBar.Satellite.MarkedSatellite.EndPantsAnnuli.RadialAngle
