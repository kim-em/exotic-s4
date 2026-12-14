import ExoticS4.Paper.Manifold.SatelliteRadialAngle
import TauCeti.Geometry.Manifold.LocalDiffeomorph.PolarCoord
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

/-!
# Regular outer points of the smoothed satellite half annuli

For the cuff attachments and pants product of Paper X, §2.2, lines 652–656
and §2.4, lines 864–883, consider the smoothed radial parametrization of
the end pants. At angles with unequal rim and chord slopes, the radial
formula extends smoothly through the outer parameter, with radial
derivative `1 / 8` there.
-/

open TauCeti Set Filter Manifold Topology
open scoped unitInterval Manifold ContDiff

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.SmoothRadialModel

/-- Given `0 < A` and `A ≠ B`, the smoothed radial profile has derivative
`1 / 8` at the outer parameter `1`. The cutoff is locally constant there
(for the end pants of Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem hasDerivAt_radial_cutoff_one {A B : ℝ} (hA : 0 < A) (hAB : A ≠ B) :
    HasDerivAt (radial cutoff A B) (1 / 8) 1 := by
  have hsq : HasDerivAt (fun t : ℝ ↦ (A - B) ^ 2 + (1 - t) ^ 2) 0 1 := by
    simpa using (((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub
      (hasDerivAt_id (1 : ℝ))).pow 2).const_add ((A - B) ^ 2)
  have hne : (A - B) ^ 2 + (1 - (1 : ℝ)) ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hAB)) (sq_nonneg _)).ne'
  have hm : HasDerivAt (fun t : ℝ ↦ softmax (1 - t) A B) 0 1 := by
    simpa [softmax] using ((hsq.sqrt hne).const_add (A + B)).div_const 2
  have hr : HasDerivAt (fun t : ℝ ↦ 1 / softmax (1 - t) A B) 0 1 := by
    simpa only [one_div, neg_zero, zero_div, Pi.inv_def] using hm.inv (softmax_pos hA _).ne'
  have hc : HasDerivAt cutoff 0 1 :=
    (hasDerivAt_const (1 : ℝ) (1 : ℝ)).congr_of_eventuallyEq cutoff_eventuallyEq_one
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 / 4 + t / 8) (1 / 8) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).div_const 8).const_add (1 / 4)
  change HasDerivAt (fun t : ℝ ↦ 1 / 4 + t / 8 + cutoff t *
    (1 / softmax (1 - t) A B - 3 / 8)) (1 / 8) 1
  simpa only [Pi.add_def, Pi.mul_def, mul_zero, zero_mul, zero_add, add_zero] using
    hlin.add (hc.mul (hr.sub_const (3 / 8)))

/-- Given a `Cⁿ` cutoff, the radial formula is jointly `Cⁿ` at a point where
its first slope and the argument of the square root are both positive
(for the end pants of Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
private theorem contDiffAt_radial_of_sqrt_pos {n : ℕ∞} {χ : ℝ → ℝ} (hχ : ContDiff ℝ n χ)
    {p : ℝ × ℝ × ℝ} (hA : 0 < p.1)
    (hpos : 0 < (p.1 - p.2.1) ^ 2 + (1 - p.2.2) ^ 2) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ => radial χ q.1 q.2.1 q.2.2) p := by
  have h1 : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ => q.1) p :=
    contDiff_fst.contDiffAt
  have h2 : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ => q.2.1) p :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have h3 : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ => q.2.2) p :=
    (contDiff_snd.comp contDiff_snd).contDiffAt
  have h4 : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ => 1 - q.2.2) p :=
    contDiffAt_const.sub h3
  have hsq : ContDiffAt ℝ n
      (fun q : ℝ × ℝ × ℝ => Real.sqrt ((q.1 - q.2.1) ^ 2 + (1 - q.2.2) ^ 2)) p :=
    (((h1.sub h2).pow 2).add (h4.pow 2)).sqrt hpos.ne'
  have hS : ContDiffAt ℝ n
      (fun q : ℝ × ℝ × ℝ => softmax (1 - q.2.2) q.1 q.2.1) p := by
    change ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ =>
      (q.1 + q.2.1 + Real.sqrt ((q.1 - q.2.1) ^ 2 + (1 - q.2.2) ^ 2)) / 2) p
    exact ((h1.add h2).add hsq).div_const 2
  have hS0 : softmax (1 - p.2.2) p.1 p.2.1 ≠ 0 :=
    (lt_of_lt_of_le hA (le_softmax_left _ _ _)).ne'
  have hχt : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ => χ q.2.2) p :=
    hχ.contDiffAt.comp p h3
  change ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ =>
    1 / 4 + q.2.2 / 8 + χ q.2.2 * (1 / softmax (1 - q.2.2) q.1 q.2.1 - 3 / 8)) p
  exact (contDiffAt_const.add (h3.div_const 8)).add
    (hχt.mul ((contDiffAt_const.div hS hS0).sub contDiffAt_const))

end ExoticS4.KnotBar.Satellite.MarkedSatellite.SmoothRadialModel

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.EndPantsAnnuli.RadialAngle

open SmoothRadialModel

/-- Given distinct rim and chord slopes at a real angle, the radial formula
is jointly of class `Cⁿ` in angle and radial parameter at that angle for
every radial parameter (for the end pants of Paper X, §2.2, lines 652–656
and §2.4, lines 864–883). -/
theorem contDiffAt_radius_of_slopes_ne {n : ℕ∞} (b : Bool) {θ t : ℝ}
    (h : slopeA b θ ≠ slopeB b θ) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ radius b q.1 q.2) (θ, t) := by
  have hs : 0 < (slopeA b θ - slopeB b θ) ^ 2 + (1 - t) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)
  have hc := (contDiffAt_radial_of_sqrt_pos (n := n)
    (χ := cutoff) (p := (slopeA b θ, slopeB b θ, t)) contDiff_cutoff (slopeA_pos b θ) hs).comp
      (θ, t) (contDiff_slopes (n := n) b).contDiffAt
  exact hc

/-- Given distinct rim and chord slopes at a real angle, the radial profile
in angle coordinates is of class `Cⁿ` through the outer parameter `1`
(for the end pants of Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem contDiffAt_profile_exp_one_of_slopes_ne {n : ℕ∞} (b : Bool) {θ : ℝ}
    (h : slopeA b θ ≠ slopeB b θ) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ RadialCollar.profile cutoff b (Circle.exp q.1) q.2)
      (θ, 1) := by
  simpa only [profile_exp] using contDiffAt_radius_of_slopes_ne (t := 1) b h

/-- Given distinct rim and chord slopes at a real angle, the derivative of
the radius in the radial parameter is `1 / 8` at `1`
(for the end pants of Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem hasDerivAt_radius_one_of_slopes_ne (b : Bool) {θ : ℝ}
    (h : slopeA b θ ≠ slopeB b θ) : HasDerivAt (radius b θ) (1 / 8) 1 :=
  hasDerivAt_radial_cutoff_one (slopeA_pos b θ) h

set_option maxHeartbeats 800000 in
-- Compare the two coordinate projections of the Fréchet derivative.
/-- Given distinct rim and chord slopes, sending the real angle and radial
parameter to the radius and real angle is a local diffeomorphism at the
outer parameter `1` (for the end pants of Paper X, §2.2, lines 652–656 and
§2.4, lines 864–883). -/
theorem angleToRadiusAngle_local_at_one (b : Bool) {θ : ℝ}
    (h : slopeA b θ ≠ slopeB b θ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun p : ℝ × ℝ ↦ (radius b p.1 p.2, p.1)) (θ, 1) := by
  let f (p : ℝ × ℝ) := (radius b p.1 p.2, p.1)
  let U : Set (ℝ × ℝ) := {p | slopeA b p.1 ≠ slopeB b p.1}
  have hU : IsOpen U := isOpen_ne_fun
    ((contDiff_slopeA (n := 0) b).continuous.comp continuous_fst)
    ((contDiff_slopeB (n := 0) b).continuous.comp continuous_fst)
  have hs (p : ℝ × ℝ) (hp : p ∈ U) : ContDiffAt ℝ ∞ f p :=
    (contDiffAt_radius_of_slopes_ne (θ := p.1) (t := p.2) b hp).prodMk contDiffAt_fst
  have hbase : (θ, (1 : ℝ)) ∈ U := h
  let L := fderiv ℝ f (θ, 1)
  have hL : HasFDerivAt f L (θ, 1) := ((hs (θ, 1) hbase).differentiableAt (by simp)).hasFDerivAt
  have hLs : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp L) (θ, 1) := hL.snd
  have hl₂ (v : ℝ × ℝ) : (L v).2 = v.1 :=
    DFunLike.congr_fun (hLs.unique hasFDerivAt_fst) v
  have ht : HasDerivAt (fun t : ℝ ↦ (θ, t)) ((0, 1) : ℝ × ℝ) 1 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have hline : HasDerivAt (fun t : ℝ ↦ f (θ, t)) (L (0, 1)) 1 :=
    hL.comp_hasDerivAt 1 ht
  have hline' : HasDerivAt (fun t : ℝ ↦ f (θ, t)) ((1 / 8, 0) : ℝ × ℝ) 1 :=
    (hasDerivAt_radius_one_of_slopes_ne b h).prodMk (hasDerivAt_const _ _)
  have hax := hline.unique hline'
  have hi : Function.Injective L := (injective_iff_map_eq_zero _).mpr fun v hv ↦ by
    have hv₁ : v.1 = 0 := (hl₂ v).symm.trans (congrArg Prod.snd hv)
    have hmul : v = v.2 • ((0, 1) : ℝ × ℝ) := Prod.ext (by simpa using hv₁) (by simp)
    have hv₂ : v.2 = 0 := by
      rw [hmul, map_smul, hax] at hv
      have hh := congrArg Prod.fst hv
      change v.2 * (1 / 8) = 0 at hh
      linarith
    exact Prod.ext hv₁ hv₂
  refine isLocalDiffeomorphAt_of_injective_mfderiv
    (s := U) (fun v hv ↦ (hs v hv).contMDiffAt.contMDiffWithinAt)
    hU hbase BoundarylessManifold.isInteriorPoint (by simp) ?_ rfl
  rw [mfderiv_eq_fderiv]
  exact hi

/-- Given distinct rim and chord slopes, the smoothed planar radial
parametrization is a local diffeomorphism at the outer parameter `1`
(for the end pants of Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem ray_profile_local_at_one (b : Bool) {θ : ℝ} (h : slopeA b θ ≠ slopeB b θ) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      (fun p : Circle × ℝ ↦ ray b p.1 (RadialCollar.profile cutoff b p.1 p.2))
      (Circle.exp θ, 1) := by
  let E (p : ℝ × ℝ) := (Circle.exp p.1, p.2)
  have he : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ E (θ, 1) := by
    rw [show 𝓘(ℝ, ℝ × ℝ) = 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ) from modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod]
    exact (isLocalDiffeomorphAt_circleExp θ).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph 1)
  let f (p : ℝ × ℝ) := (radius b p.1 p.2, p.1)
  have hpos : 0 < (f (θ, 1)).1 :=
    (by norm_num : (0 : ℝ) < 1 / 4).trans_le (radius_mem_Icc b θ ⟨zero_le_one, le_rfl⟩).1
  have hp := (angleToRadiusAngle_local_at_one b h).comp
    (hg := isLocalDiffeomorphAt_complexPolarCoord_symm (f (θ, 1)) hpos.ne' (by simp))
  let T : ℂ ≃ₘ[ℝ] ℂ :=
    { toFun := fun z ↦ center b + z
      invFun := fun z ↦ z - center b
      left_inv := by
        intro z
        ring
      right_inv := by
        intro z
        ring
      contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
      contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff }
  have hT := hp.comp (hg := T.isLocalDiffeomorph (Complex.polarCoord.symm (f (θ, 1))))
  have hEq : (fun p : Circle × ℝ ↦ ray b p.1 (RadialCollar.profile cutoff b p.1 p.2)) ∘ E =
      T ∘ Complex.polarCoord.symm ∘ f := by
    funext p
    change ray b (Circle.exp p.1) (RadialCollar.profile cutoff b (Circle.exp p.1) p.2) =
      center b + Complex.polarCoord.symm (f p)
    simp [ray, f, profile_exp, Circle.coe_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hx : E (θ, 1) = (Circle.exp θ, 1) := rfl
  rw [← hx]
  exact IsLocalDiffeomorphAt.of_comp_right (hEq.symm ▸ hT) he

end ExoticS4.KnotBar.Satellite.MarkedSatellite.EndPantsAnnuli.RadialAngle
