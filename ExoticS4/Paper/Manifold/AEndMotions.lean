/-
Ambient motions on the plane for the framed A-end comparison.
-/
module

public import ExoticS4.Paper.Manifold.AEndTracks

/-!
# Ambient endpoint motions for the A-end comparison

The rigid turn and the three successive half-twists move the tagged punctures
along the paths in `AEndTracks`. The outer germ of the three twists is stationary,
while the middle germ turns through two positive half-turns. These are the
frames needed to obtain the two fixed-hole winding calculations in T3
(X l.473–504).
-/

@[expose] public noncomputable section

open scoped ContDiff Manifold

namespace ExoticS4.KnotBar

/-- A smooth real-parameter family of plane diffeomorphisms with jointly smooth
inverse, as needed for the mapping-torus comparison of X l.492–495. -/
structure AEndPlaneMotion (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  /-- The map at each parameter. -/
  atTime : P → ℂ ≃ₘ[ℝ] ℂ
  /-- Smoothness in the time and space coordinates together. -/
  smooth : ContDiff ℝ ∞ (fun p : P × ℂ => atTime p.1 p.2)
  /-- Joint smoothness of the inverse. -/
  smooth_symm : ContDiff ℝ ∞ (fun p : P × ℂ => (atTime p.1).symm p.2)

namespace AEndPlaneMotion

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Apply one smooth family after another at the same time. -/
def trans (a b : AEndPlaneMotion P) : AEndPlaneMotion P where
  atTime t := (a.atTime t).trans (b.atTime t)
  smooth := b.smooth.comp (contDiff_fst.prodMk a.smooth)
  smooth_symm := a.smooth_symm.comp (contDiff_fst.prodMk b.smooth_symm)

theorem trans_apply (a b : AEndPlaneMotion P) (t : P) (z : ℂ) :
    (a.trans b).atTime t z = b.atTime t (a.atTime t z) := rfl

/-- Invert each member of a smooth family of plane diffeomorphisms. -/
def symm (a : AEndPlaneMotion P) : AEndPlaneMotion P where
  atTime t := (a.atTime t).symm
  smooth := a.smooth_symm
  smooth_symm := a.smooth

theorem symm_atTime (a : AEndPlaneMotion P) (t : P) :
    a.symm.atTime t = (a.atTime t).symm := rfl

/-- Reparametrize a smooth family of plane diffeomorphisms. -/
def reparam (a : AEndPlaneMotion P) {f : Q → P} (hf : ContDiff ℝ ∞ f) :
    AEndPlaneMotion Q where
  atTime t := a.atTime (f t)
  smooth := a.smooth.comp ((hf.comp contDiff_fst).prodMk contDiff_snd)
  smooth_symm := a.smooth_symm.comp ((hf.comp contDiff_fst).prodMk contDiff_snd)

theorem reparam_atTime (a : AEndPlaneMotion P) {f : Q → P} (hf : ContDiff ℝ ∞ f)
    (t : Q) : (a.reparam hf).atTime t = a.atTime (f t) := rfl

/-- A radial twist is jointly smooth in the input and a smooth angle parameter. -/
theorem contDiff_twist_parameter (c : ℂ) {θ : P → ℝ} {ρ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (fun p : P × ℂ => twist c (θ p.1) ρ p.2) := by
  have hnorm : ContDiff ℝ ∞ (fun p : P × ℂ => Complex.normSq (p.2 - c)) := by
    change ContDiff ℝ ∞ (fun p : P × ℂ => Complex.reCLM (p.2 - c) *
      Complex.reCLM (p.2 - c) + Complex.imCLM (p.2 - c) * Complex.imCLM (p.2 - c))
    fun_prop
  have hangle : ContDiff ℝ ∞ (fun p : P × ℂ =>
      Complex.ofRealCLM (θ p.1 * ρ (Complex.normSq (p.2 - c)))) :=
    Complex.ofRealCLM.contDiff.comp ((hθ.comp contDiff_fst).mul (hρ.comp hnorm))
  have hexp := (Complex.contDiff_exp (𝕜 := ℝ) (n := ∞)).comp
    (hangle.mul (contDiff_const (c := Complex.I)))
  exact contDiff_const.add ((contDiff_snd.sub contDiff_const).mul hexp)

/-- Rotate through a smooth time-dependent angle with a fixed radial profile
(X l.469–475, 492–495). -/
def radial (c : ℂ) (θ : P → ℝ) (ρ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (hρ : ContDiff ℝ ∞ ρ) :
    AEndPlaneMotion P where
  atTime t :=
    { toFun := twist c (θ t) ρ
      invFun := twist c (-θ t) ρ
      left_inv := twist_neg_twist c (θ t) ρ
      right_inv := twist_twist_neg c (θ t) ρ
      contMDiff_toFun := (contDiff_twist c (θ t) hρ).contMDiff
      contMDiff_invFun := (contDiff_twist c (-θ t) hρ).contMDiff }
  smooth := contDiff_twist_parameter c hθ hρ
  smooth_symm := contDiff_twist_parameter c hθ.neg hρ

theorem radial_apply (c : ℂ) (θ : P → ℝ) (ρ : ℝ → ℝ)
    (hθ : ContDiff ℝ ∞ θ) (hρ : ContDiff ℝ ∞ ρ) (t : P) (z : ℂ) :
    (radial c θ ρ hθ hρ).atTime t z = twist c (θ t) ρ z := rfl

end AEndPlaneMotion

/-- The clocked rotation angle used in each positive half-turn (X l.492–495). -/
def aEndAngle (t : ℝ) : ℝ :=
  Real.pi * Real.smoothTransition t

@[fun_prop]
theorem contDiff_aEndAngle : ContDiff ℝ ∞ aEndAngle := by
  unfold aEndAngle
  fun_prop

/-- The rigid half-turn about the middle puncture with the clock from
`aEndRigidTrack` (X l.492–495). -/
def aEndRigidMotion : AEndPlaneMotion ℝ :=
  AEndPlaneMotion.radial 1 aEndAngle (fun _ => 1) contDiff_aEndAngle contDiff_const

theorem aEndRigidMotion_apply (t : ℝ) (z : ℂ) :
    aEndRigidMotion.atTime t z = 1 + (z - 1) * aEndTurn t := by
  change twist 1 (aEndAngle t) (fun _ => 1) z = _
  simp [twist, aEndAngle, aEndTurn]

theorem aEndRigidMotion_one (z : ℂ) : aEndRigidMotion.atTime 1 z = 2 - z := by
  rw [aEndRigidMotion_apply, aEndTurn_of_one_le le_rfl]
  ring

theorem aEndRigidMotion_one_symm (z : ℂ) : (aEndRigidMotion.atTime 1).symm z = 2 - z := by
  apply (aEndRigidMotion.atTime 1).injective
  change aEndRigidMotion.atTime 1 ((aEndRigidMotion.atTime 1).symm z) =
    aEndRigidMotion.atTime 1 (2 - z)
  rw [Diffeomorph.apply_symm_apply, aEndRigidMotion_one, sub_sub_cancel]

/-- The ambient three-twist motion with the clocks from `aEndBraidTrack`
(X l.473–495). -/
def aEndBraidMotion : AEndPlaneMotion ℝ :=
  let stage (c : ℂ) (k : ℝ) :=
    AEndPlaneMotion.radial c (fun t => aEndAngle (3 * t - k)) twistProfile (by fun_prop)
      (contDiff_profile _ _)
  ((stage 2 0).trans (stage 0 1)).trans (stage 2 2)

theorem aEndBraidMotion_apply (t : ℝ) (z : ℂ) :
    aEndBraidMotion.atTime t z =
      twist 2 (aEndAngle (3 * t - 2)) twistProfile
        (twist 0 (aEndAngle (3 * t - 1)) twistProfile
          (twist 2 (aEndAngle (3 * t)) twistProfile z)) := by
  simp [aEndBraidMotion, AEndPlaneMotion.trans, AEndPlaneMotion.radial]
  rfl

theorem aEndBraidMotion_one (z : ℂ) :
    aEndBraidMotion.atTime 1 z = rightHalfTwist (halfTwist 1 (rightHalfTwist z)) := by
  rw [aEndBraidMotion_apply]
  norm_num [rightHalfTwist, halfTwist, aEndAngle,
    Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2),
    Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 3)]

private theorem twist_small (c z : ℂ) (t : ℝ) (h : ‖z - c‖ ≤ 3 / 2) :
    twist c (aEndAngle t) twistProfile z = c + (z - c) * aEndTurn t := by
  apply twist_of_le c _ twistProfile_lt
  rw [Complex.normSq_eq_norm_sq]
  gcongr

private theorem twist_far (c z : ℂ) (t : ℝ) (h : 2 ≤ ‖z - c‖) :
    twist c (aEndAngle t) twistProfile z = z := by
  apply twist_of_ge c _ twistProfile_lt
  rw [Complex.normSq_eq_norm_sq]
  gcongr

private theorem twist_before (c z : ℂ) {t : ℝ} (h : t ≤ 0) :
    twist c (aEndAngle t) twistProfile z = z := by
  simp [aEndAngle, Real.smoothTransition.zero_of_nonpos h, twist]

theorem aEndBraidMotion_zero (z : ℂ) : aEndBraidMotion.atTime 0 z = z := by
  rw [aEndBraidMotion_apply, twist_before _ _ (by norm_num : 3 * (0 : ℝ) ≤ 0),
    twist_before _ _ (by norm_num : 3 * (0 : ℝ) - 1 ≤ 0),
    twist_before _ _ (by norm_num : 3 * (0 : ℝ) - 2 ≤ 0)]

/-- The plane motion and the ordered rigid tracks use the same puncture labels
(X l.492–495). -/
theorem aEndRigidMotion_puncture (t : ℝ) (j : Fin 3) :
    aEndRigidMotion.atTime t (aEndRigidTrack 0 j) = aEndRigidTrack t j := by
  rw [aEndRigidMotion_apply]
  fin_cases j <;> norm_num [aEndRigidTrack, aEndTurn_of_nonpos le_rfl, sub_eq_add_neg]

private theorem stage_right_punctures (t : ℝ) :
    twist 2 (aEndAngle t) twistProfile (-1) = -1 ∧
    twist 2 (aEndAngle t) twistProfile 1 = 2 - aEndTurn t ∧
    twist 2 (aEndAngle t) twistProfile 3 = 2 + aEndTurn t := by
  refine ⟨twist_far 2 (-1) t (by norm_num), ?_, ?_⟩
  · rw [twist_small 2 1 t (by norm_num)]
    ring
  · rw [twist_small 2 3 t (by norm_num)]
    ring

private theorem stage_left_punctures (t : ℝ) :
    twist 0 (aEndAngle t) twistProfile (-1) = -aEndTurn t ∧
    twist 0 (aEndAngle t) twistProfile 1 = aEndTurn t ∧
    twist 0 (aEndAngle t) twistProfile 3 = 3 := by
  refine ⟨?_, ?_, twist_far 0 3 t (by norm_num)⟩
  · rw [twist_small 0 (-1) t (by norm_num)]
    ring
  · rw [twist_small 0 1 t (by norm_num)]
    ring

/-- The explicit ambient twists follow the three tracks with their original
tags, including between the three active stages (X l.473–495). -/
theorem aEndBraidMotion_puncture (t : ℝ) (j : Fin 3) :
    aEndBraidMotion.atTime t (aEndRigidTrack 0 j) = aEndBraidTrack t j := by
  rw [aEndBraidMotion_apply]
  obtain ⟨hrp, hrq, hry⟩ := stage_right_punctures (3 * t)
  obtain ⟨hlp, hlq, hly⟩ := stage_left_punctures (3 * t - 1)
  obtain ⟨hsp, hsq, hsy⟩ := stage_right_punctures (3 * t - 2)
  by_cases ht : 3 * t ≤ 1
  · have hv : 3 * t - 1 ≤ 0 := by linarith
    have hw : 3 * t - 2 ≤ 0 := by linarith
    fin_cases j <;> norm_num [aEndRigidTrack, aEndBraidTrack, aEndTurn_of_nonpos le_rfl,
      twist_before _ _ hv, twist_before _ _ hw, aEndTurn_of_nonpos hv,
      aEndTurn_of_nonpos hw, hrp, hrq, hry] <;> ring
  have hu := aEndTurn_of_one_le (show 1 ≤ 3 * t by linarith)
  norm_num [hu] at hrq hry
  by_cases ht' : 3 * t ≤ 2
  · have hw : 3 * t - 2 ≤ 0 := by linarith
    fin_cases j <;> norm_num [aEndRigidTrack, aEndBraidTrack, aEndTurn_of_nonpos le_rfl,
      twist_before _ _ hw, aEndTurn_of_nonpos hw, hu, hrp, hrq, hry, hlp, hlq, hly]
  have hv := aEndTurn_of_one_le (show 1 ≤ 3 * t - 1 by linarith)
  norm_num [hv] at hlp hlq
  fin_cases j <;> norm_num [aEndRigidTrack, aEndBraidTrack, aEndTurn_of_nonpos le_rfl,
    hu, hv, hrp, hrq, hry, hlp, hlq, hly, hsp, hsq, hsy]

/-- The lifted angle of the actual middle germ counts the two right-hand
half-twists. The left-hand half-twist fixes the whole germ (X l.492–495). -/
def aEndMiddleAngle (t : ℝ) : ℝ :=
  aEndAngle (3 * t) + aEndAngle (3 * t - 2)

@[fun_prop]
theorem contDiff_aEndMiddleAngle : ContDiff ℝ ∞ aEndMiddleAngle := by
  unfold aEndMiddleAngle
  fun_prop

private theorem norm_aEndTurn (t : ℝ) : ‖aEndTurn t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem twist_right_at_one {d : ℂ} (hd : ‖d‖ ≤ 1 / 8) (t : ℝ) :
    twist 2 (aEndAngle t) twistProfile (1 + d) = 2 - aEndTurn t + d * aEndTurn t := by
  have h : ‖1 + d - 2‖ ≤ 3 / 2 := by
    rw [show (1 : ℂ) + d - 2 = -1 + d by ring]
    have := norm_add_le (-1 : ℂ) d
    simp only [norm_neg, norm_one] at this
    linarith
  rw [twist_small _ _ _ h]
  ring

private theorem twist_right_at_three {d : ℂ} (hd : ‖d‖ ≤ 1 / 8) (t : ℝ) :
    twist 2 (aEndAngle t) twistProfile (3 + d) = 2 + aEndTurn t + d * aEndTurn t := by
  have h : ‖3 + d - 2‖ ≤ 3 / 2 := by
    rw [show (3 : ℂ) + d - 2 = 1 + d by ring]
    have := norm_add_le (1 : ℂ) d
    simp only [norm_one] at this
    linarith
  rw [twist_small _ _ _ h]
  ring

/-- The germs around the tagged middle disk agree on the entire closed disk
of radius `1/8`, throughout the three-twist motion (X l.492–495). -/
theorem aEndBraidMotion_middle (t : ℝ) {d : ℂ} (hd : ‖d‖ ≤ 1 / 8) :
    aEndBraidMotion.atTime t (1 + d) =
      aEndBraidTrack t 1 + d * Complex.exp ((aEndMiddleAngle t : ℂ) * Complex.I) := by
  have hrot : Complex.exp ((aEndMiddleAngle t : ℂ) * Complex.I) =
      aEndTurn (3 * t) * aEndTurn (3 * t - 2) := by
    simp only [aEndMiddleAngle, aEndAngle, aEndTurn, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [aEndBraidMotion_apply, hrot, twist_right_at_one hd]
  by_cases ht : 3 * t ≤ 1
  · have hv : 3 * t - 1 ≤ 0 := by linarith
    have hw : 3 * t - 2 ≤ 0 := by linarith
    simp [twist_before _ _ hv, twist_before _ _ hw, aEndBraidTrack, aEndTurn_of_nonpos hw]
    ring
  have hu := aEndTurn_of_one_le (show 1 ≤ 3 * t by linarith)
  have h : ‖d * aEndTurn (3 * t)‖ ≤ 1 / 8 := by
    rwa [norm_mul, norm_aEndTurn, mul_one]
  have hf : 2 ≤ ‖3 + d * aEndTurn (3 * t) - 0‖ := by
    have hg := norm_sub_norm_le (3 : ℂ) (-(d * aEndTurn (3 * t)))
    rw [show ‖(3 : ℂ)‖ = 3 by norm_num, norm_neg, sub_neg_eq_add] at hg
    rw [sub_zero]
    linarith
  rw [show 2 - aEndTurn (3 * t) = 3 by norm_num [hu], twist_far _ _ _ hf,
    twist_right_at_three h]
  simp [aEndBraidTrack, hu]
  ring

/-- The support of the three-twist motion stays inside the radius-four disk
about the middle puncture, uniformly in time (X l.492–495). -/
theorem aEndBraidMotion_at_infinity (t : ℝ) {z : ℂ} (hz : 4 ≤ ‖z - 1‖) :
    aEndBraidMotion.atTime t z = z := by
  have h₀ : 2 ≤ ‖z - 0‖ := by
    have h := norm_sub_norm_le (z - 1) (-1 : ℂ)
    simp only [norm_neg, norm_one, sub_neg_eq_add, sub_add_cancel, sub_zero] at h ⊢
    linarith
  have h₂ : 2 ≤ ‖z - 2‖ := by
    have h := norm_sub_norm_le (z - 1) (1 : ℂ)
    rw [show z - 1 - 1 = z - 2 by ring, norm_one] at h
    linarith
  rw [aEndBraidMotion_apply, twist_far _ _ _ h₂, twist_far _ _ _ h₀, twist_far _ _ _ h₂]

end ExoticS4.KnotBar
