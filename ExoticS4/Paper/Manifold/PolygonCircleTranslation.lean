import ExoticS4.Paper.Manifold.PolygonThreePhase
import TauCeti.Geometry.Manifold.ContMDiff.Sqrt

/-!
# Angular coordinates after translating the center of a circle

At the outer end of seam 5, the stationary fiber is translated before
taking its reciprocal phase. When the translating vector is shorter
than the radius, radial projection about the new center has a smooth
inverse, given by the positive intersection with a ray (X l.658–669
and l.702–706).
-/

set_option autoImplicit false

noncomputable section

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.PolygonThree

open PantsShear

attribute [local instance] finrank_real_complex_fact'

/-- A real translation of magnitude less than the unit circle's radius. -/
def circleTranslationInterval : Opens ℝ := ⟨Ioo (-1) 1, isOpen_Ioo⟩

private theorem circleTranslation_sq_lt_one (k : circleTranslationInterval) :
    k.val ^ 2 < 1 := by
  have h := (abs_lt.mpr k.property : |k.val| < 1)
  simpa only [sq_abs, one_pow] using
    (sq_lt_sq₀ (abs_nonneg k.val) zero_le_one).mpr h

private theorem sub_circleTranslation_ne_zero (k : circleTranslationInterval) (u : Circle) :
    (u : ℂ) - (k.val : ℂ) ≠ 0 := by
  intro h
  have he := congrArg norm (sub_eq_zero.mp h)
  rw [Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs] at he
  exact (abs_lt.mpr k.property).ne he.symm

/-- The direction of a unit point measured from a translated interior
point of the disk (X Figure 3 and l.702–706). -/
def translatedCirclePhase (k : circleTranslationInterval) (u : Circle) : Circle :=
  circlePhase ((u : ℂ) - (k.val : ℂ)) (sub_circleTranslation_ne_zero k u)

private def rayDiscriminant (k : circleTranslationInterval) (u : Circle) : ℝ :=
  1 - k.val ^ 2 + (k.val * (u : ℂ).re) ^ 2

private theorem rayDiscriminant_pos (k : circleTranslationInterval) (u : Circle) :
    0 < rayDiscriminant k u := by
  unfold rayDiscriminant
  linarith [circleTranslation_sq_lt_one k, sq_nonneg (k.val * (u : ℂ).re)]

private def rayDistance (k : circleTranslationInterval) (u : Circle) : ℝ :=
  Real.sqrt (rayDiscriminant k u) - k.val * (u : ℂ).re

private theorem rayDistance_pos (k : circleTranslationInterval) (u : Circle) :
    0 < rayDistance k u := by
  have hd : (k.val * (u : ℂ).re) ^ 2 < (Real.sqrt (rayDiscriminant k u)) ^ 2 := by
    rw [Real.sq_sqrt (rayDiscriminant_pos k u).le]
    unfold rayDiscriminant
    linarith [circleTranslation_sq_lt_one k]
  have h := (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    (by simpa only [sq_abs] using hd)
  exact sub_pos.mpr ((le_abs_self _).trans_lt h)

private theorem rayDistance_equation (k : circleTranslationInterval) (u : Circle) :
    k.val ^ 2 + 2 * k.val * (u : ℂ).re * rayDistance k u + rayDistance k u ^ 2 = 1 := by
  unfold rayDistance
  have h := Real.sq_sqrt (rayDiscriminant_pos k u).le
  calc
    _ = k.val ^ 2 - (k.val * (u : ℂ).re) ^ 2 + Real.sqrt (rayDiscriminant k u) ^ 2 := by ring
    _ = 1 := by rw [h]; unfold rayDiscriminant; ring

private theorem translated_ray_sq_norm (k : circleTranslationInterval) (u : Circle) (r : ℝ) :
    ‖(k.val : ℂ) + (r : ℂ) * (u : ℂ)‖ ^ 2 =
      k.val ^ 2 + 2 * k.val * (u : ℂ).re * r + r ^ 2 := by
  have hu : Complex.normSq (u : ℂ) = 1 := by
    rw [← Complex.sq_norm, Circle.norm_coe, one_pow]
  rw [Complex.normSq_apply] at hu
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, zero_add]
  linear_combination r ^ 2 * hu

private def translatedRayPoint (k : circleTranslationInterval) (u : Circle) : Circle :=
  ⟨(k.val : ℂ) + (rayDistance k u : ℂ) * (u : ℂ), mem_sphere_zero_iff_norm.mpr (by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [translated_ray_sq_norm, rayDistance_equation, one_pow])⟩

private theorem translatedCirclePhase_rayPoint (k : circleTranslationInterval) (u : Circle) :
    translatedCirclePhase k (translatedRayPoint k u) = u := by
  apply Circle.ext
  change phase ((k.val : ℂ) + (rayDistance k u : ℂ) * (u : ℂ) - (k.val : ℂ)) = _
  rw [add_sub_cancel_left, phase_pos_mul (rayDistance_pos k u)]

private theorem translatedCirclePhase_injective (k : circleTranslationInterval) :
    Function.Injective (translatedCirclePhase k) := by
  intro u v huv
  let w := translatedCirclePhase k u
  let r := ‖(u : ℂ) - (k.val : ℂ)‖
  let t := ‖(v : ℂ) - (k.val : ℂ)‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_circleTranslation_ne_zero k u)
  have ht : 0 < t := norm_pos_iff.mpr (sub_circleTranslation_ne_zero k v)
  have hu : (u : ℂ) = (k.val : ℂ) + (r : ℂ) * (w : ℂ) := by
    change (u : ℂ) = (k.val : ℂ) + (r : ℂ) * (((u : ℂ) - (k.val : ℂ)) / (r : ℂ))
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
    ring
  have hv : (v : ℂ) = (k.val : ℂ) + (t : ℂ) * (w : ℂ) := by
    rw [show w = translatedCirclePhase k v from huv]
    change (v : ℂ) = (k.val : ℂ) + (t : ℂ) * (((v : ℂ) - (k.val : ℂ)) / (t : ℂ))
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr ht.ne')]
    ring
  have hru : k.val ^ 2 + 2 * k.val * (w : ℂ).re * r + r ^ 2 = 1 := by
    rw [← translated_ray_sq_norm, ← hu, Circle.norm_coe, one_pow]
  have htv : k.val ^ 2 + 2 * k.val * (w : ℂ).re * t + t ^ 2 = 1 := by
    rw [← translated_ray_sq_norm, ← hv, Circle.norm_coe, one_pow]
  have hsum : 0 < t + 2 * k.val * (w : ℂ).re :=
    pos_of_mul_pos_left (by nlinarith only [htv, circleTranslation_sq_lt_one k]) ht.le
  have hm : (r - t) * (r + t + 2 * k.val * (w : ℂ).re) = 0 := by
    linear_combination hru - htv
  have he : r = t :=
    sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right (by linarith))
  exact Circle.ext (hu.trans (he.symm ▸ hv).symm)

private abbrev translationModel := ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 1)

private theorem translatedCirclePhase_smooth :
    ContMDiff translationModel (𝓡 1) ∞
      (fun p : circleTranslationInterval × Circle ↦ translatedCirclePhase p.1 p.2) := by
  have hk : ContMDiff translationModel 𝓘(ℝ, ℝ) ∞
      (fun p : circleTranslationInterval × Circle ↦ p.1.val) :=
    contMDiff_subtypeVal.comp contMDiff_fst
  have hu : ContMDiff translationModel 𝓘(ℝ, ℂ) ∞
      (fun p : circleTranslationInterval × Circle ↦ (p.2 : ℂ)) :=
    contMDiff_coe_sphere.comp contMDiff_snd
  have h := hu.sub (Complex.ofRealCLM.contDiff.contMDiff.comp hk)
  apply ContMDiff.codRestrict_sphere
  exact contDiffOn_phase.contMDiffOn.comp_contMDiff h
    (fun p ↦ sub_circleTranslation_ne_zero p.1 p.2)

private theorem translatedRayPoint_smooth :
    ContMDiff translationModel (𝓡 1) ∞
      (fun p : circleTranslationInterval × Circle ↦ translatedRayPoint p.1 p.2) := by
  have hk : ContMDiff translationModel 𝓘(ℝ, ℝ) ∞
      (fun p : circleTranslationInterval × Circle ↦ p.1.val) :=
    contMDiff_subtypeVal.comp contMDiff_fst
  have hu : ContMDiff translationModel 𝓘(ℝ, ℂ) ∞
      (fun p : circleTranslationInterval × Circle ↦ (p.2 : ℂ)) :=
    contMDiff_coe_sphere.comp contMDiff_snd
  have hx := hk.mul (Complex.reCLM.contDiff.contMDiff.comp hu)
  have hd : ContMDiff translationModel 𝓘(ℝ, ℝ) ∞
      (fun p : circleTranslationInterval × Circle ↦ rayDiscriminant p.1 p.2) :=
    (contMDiff_const.sub (hk.pow 2)).add (hx.pow 2)
  have hr : ContMDiff translationModel 𝓘(ℝ, ℝ) ∞
      (fun p : circleTranslationInterval × Circle ↦ rayDistance p.1 p.2) :=
    (hd.sqrt (fun p ↦ (rayDiscriminant_pos p.1 p.2).ne')).sub hx
  apply ContMDiff.codRestrict_sphere
  exact (Complex.ofRealCLM.contDiff.contMDiff.comp hk).add
    ((Complex.ofRealCLM.contDiff.contMDiff.comp hr).mul hu)

/-- Changing the origin within the unit disk gives a jointly smooth
coordinate change on the circle, with smooth inverse and the origin
retained as a parameter (X l.702–706). -/
def translatedCircleDiffeomorph :
    (circleTranslationInterval × Circle) ≃ₘ⟮translationModel, translationModel⟯
      (circleTranslationInterval × Circle) where
  toFun p := (p.1, translatedCirclePhase p.1 p.2)
  invFun p := (p.1, translatedRayPoint p.1 p.2)
  left_inv p := Prod.ext rfl (translatedCirclePhase_injective p.1
    (translatedCirclePhase_rayPoint p.1 (translatedCirclePhase p.1 p.2)))
  right_inv p := Prod.ext rfl (translatedCirclePhase_rayPoint p.1 p.2)
  contMDiff_toFun := contMDiff_fst.prodMk translatedCirclePhase_smooth
  contMDiff_invFun := contMDiff_fst.prodMk translatedRayPoint_smooth

@[simp] theorem translatedCircleDiffeomorph_apply (k : circleTranslationInterval) (u : Circle) :
    translatedCircleDiffeomorph (k, u) = (k, translatedCirclePhase k u) := rfl

@[simp] theorem translatedCircleDiffeomorph_symm_fst (p : circleTranslationInterval × Circle) :
    (translatedCircleDiffeomorph.symm p).1 = p.1 := rfl

end ExoticS4.KnotBar.PolygonThree
