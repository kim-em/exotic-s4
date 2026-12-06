/-
The framed ambient isotopy of the A-end return.
-/
module

public import ExoticS4.Paper.Manifold.AEndDiskTransport

/-!
# The framed correction to the inverse half-turn

The finite disk transport is combined with a radial twist supported at
infinity. At comparison parameter one this transports the rigid motion to the
desired germs of the three-twist motion. Correct the remaining diffeomorphism
by composing at a rescaled braid time. This leaves the fixed-hole germs
unchanged and gives the exact endpoint on the entire plane (X l.492–504).
-/

@[expose] public noncomputable section

open Set
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar

private theorem diskPoint_at_start (t : ℝ) (j : Fin 3) (d : ℂ) :
    aEndDiskPoint 0 t j d = aEndRigidMotion.atTime t (aEndRigidTrack 0 j + d) := by
  rw [aEndDiskPoint, aEndTrackHomotopy_of_nonpos le_rfl,
    ← aEndRigidMotion_puncture t j, aEndRigidMotion_apply, aEndRigidMotion_apply]
  simp [aEndDiskAngle, aEndAngle, aEndTurn]
  ring

private theorem diskPoint_at_finish_center (t : ℝ) (j : Fin 3) :
    aEndDiskPoint 1 t j 0 = aEndBraidMotion.atTime t (aEndRigidTrack 0 j) := by
  rw [aEndDiskPoint, aEndTrackHomotopy_of_one_le le_rfl, zero_mul, add_zero,
    aEndBraidMotion_puncture]

private theorem diskPoint_at_finish_middle (t : ℝ) {d : ℂ} (hd : ‖d‖ ≤ 1 / 8) :
    aEndDiskPoint 1 t 1 d = aEndBraidMotion.atTime t (1 + d) := by
  rw [aEndBraidMotion_middle t hd, aEndDiskPoint, aEndTrackHomotopy_of_one_le le_rfl]
  simp [aEndDiskAngle]

/-- The framed correction used in the T3 atlas, with the marked center and
reciprocal outer disk frames (X l.492–504). The parameter is flattened at both
ends to let later slit charts paste smoothly across the cut. -/
structure AEndFramedIsotopy where
  /-- The puncture-fixing smooth family. -/
  motion : AEndPlaneMotion ℝ
  /-- The initial map is the identity on its whole domain. -/
  start : ∀ s ≤ 0, ∀ z, motion.atTime s z = z
  /-- The final map is the exact three-twist map composed with the rigid reversal. -/
  finish : ∀ s, 1 ≤ s → ∀ z,
    motion.atTime s z = rightHalfTwist (halfTwist 1 (rightHalfTwist (2 - z)))
  /-- The whole motion fixes all three ordered finite punctures. -/
  fixed : ∀ s z, z ∈ punctures → motion.atTime s z = z
  /-- Both marked germs acquire a positive half-turn in their local coordinates. -/
  germs : ∃ ε R : ℝ, 0 < ε ∧ 4 < R ∧
    (∀ s d, ‖d‖ ≤ ε → motion.atTime s (1 + d) = 1 +
      d * Complex.exp ((aEndAngle (Real.smoothTransition s) : ℂ) * Complex.I)) ∧
    (∀ s z, R ≤ ‖z - 1‖ → motion.atTime s z = 1 +
      (z - 1) * Complex.exp (-((aEndAngle (Real.smoothTransition s) : ℂ) * Complex.I)))

set_option maxHeartbeats 800000 in
-- The endpoint correction composes several jointly smooth diffeomorphism families.
/-- T3's ambient comparison exists with exact diffeomorphism endpoints,
including the two fixed-hole frames (X l.492–504). -/
theorem nonempty_aEndFramedIsotopy : Nonempty AEndFramedIsotopy := by
  obtain ⟨L, ε, R, hε, hε', hR, hL₀, hLzero, hLfar, hDnear, hLdisk⟩ :=
    exists_aEndFiniteDiskTransport
  let θ (p : ℝ × ℝ) := -(Real.smoothTransition p.1 * aEndAngle p.2)
  let ρ (x : ℝ) := 1 - profile (R + 1) (R + 2) x
  have hangle : ContDiff ℝ ∞ θ := by unfold θ; fun_prop
  have hρ : ContDiff ℝ ∞ ρ := contDiff_const.sub (contDiff_profile _ _)
  let E := AEndPlaneMotion.radial 1 θ ρ hangle hρ
  have hprofile : (R + 1) ^ 2 < (R + 2) ^ 2 := by nlinarith
  have hEnear (s t : ℝ) {z : ℂ} (hz : ‖z - 1‖ ≤ R) : E.atTime (s, t) z = z := by
    have hrad : Complex.normSq (z - 1) ≤ (R + 1) ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      gcongr
      linarith
    simp [E, AEndPlaneMotion.radial_apply, twist, ρ, profile_of_le hprofile hrad]
  have hEfar (s t : ℝ) {z : ℂ} (hz : R + 2 ≤ ‖z - 1‖) :
      E.atTime (s, t) z = 1 + (z - 1) * Complex.exp ((θ (s, t) : ℂ) * Complex.I) := by
    have hrad : (R + 2) ^ 2 ≤ Complex.normSq (z - 1) := by
      rw [Complex.normSq_eq_norm_sq]
      gcongr
    simp [E, AEndPlaneMotion.radial_apply, twist, ρ, profile_of_ge hprofile hrad]
  have hE₀ (t : ℝ) (z : ℂ) : E.atTime (0, t) z = z := by
    simp [E, AEndPlaneMotion.radial_apply, twist, θ]
  have hEzero (s : ℝ) (z : ℂ) : E.atTime (s, 0) z = z := by
    simp [E, AEndPlaneMotion.radial_apply, twist, θ, aEndAngle]
  let D := ((aEndRigidMotion.reparam (contDiff_snd (𝕜 := ℝ) (n := ∞))).trans L).trans E
  have hD (s t : ℝ) (z : ℂ) :
      D.atTime (s, t) z = E.atTime (s, t) (L.atTime (s, t) (aEndRigidMotion.atTime t z)) := rfl
  have hD₀ (t : ℝ) (z : ℂ) : D.atTime (0, t) z = aEndRigidMotion.atTime t z := by
    rw [hD, hL₀, hE₀]
  have hDzero (s : ℝ) (z : ℂ) : D.atTime (s, 0) z = z := by
    rw [hD, hLzero, hEzero, aEndRigidMotion_apply, aEndTurn_of_nonpos le_rfl]
    ring
  have hDdisk (s t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (j : Fin 3) (d : ℂ) (hd : ‖d‖ ≤ ε) :
      D.atTime (s, t) (aEndRigidTrack 0 j + d) = aEndDiskPoint s t j d := by
    rw [hD, ← diskPoint_at_start, hLdisk s t ht j d hd, hEnear s t (hDnear s t ht j d hd)]
  have hDfar (s t : ℝ) {z : ℂ} (hz : R + 2 ≤ ‖z - 1‖) :
      D.atTime (s, t) z = 1 + (z - 1) *
        Complex.exp (((aEndAngle t + θ (s, t) : ℝ) : ℂ) * Complex.I) := by
    have hsize : ‖aEndRigidMotion.atTime t z - 1‖ = ‖z - 1‖ := by
      rw [aEndRigidMotion_apply, add_sub_cancel_left, norm_mul, aEndTurn,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hr : R < ‖aEndRigidMotion.atTime t z - 1‖ := by linarith
    rw [hD, hLfar _ _ _ hr, hEfar _ _ (hsize.symm ▸ hz), aEndRigidMotion_apply,
      add_sub_cancel_left, mul_assoc, aEndTurn, ← Complex.exp_add]
    simp only [aEndAngle, Complex.ofReal_add, Complex.ofReal_mul, add_mul]
  let Q := aEndBraidMotion.trans (D.reparam
    (show ContDiff ℝ ∞ (fun t : ℝ => ((1 : ℝ), t)) from contDiff_const.prodMk contDiff_id)).symm
  have hQ (t : ℝ) (z : ℂ) :
      Q.atTime t z = (D.atTime (1, t)).symm (aEndBraidMotion.atTime t z) := rfl
  have hQfix (t : ℝ) (z : ℂ) (h : D.atTime (1, t) z = aEndBraidMotion.atTime t z) :
      Q.atTime t z = z := by
    rw [hQ, ← h, Diffeomorph.symm_apply_apply]
  have hQcenter (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (j : Fin 3) :
      Q.atTime t (aEndRigidTrack 0 j) = aEndRigidTrack 0 j := by
    apply hQfix
    simpa only [add_zero] using (hDdisk 1 t ht j 0 (by simpa using hε.le)).trans
      (diskPoint_at_finish_center t j)
  have hQmiddle (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (d : ℂ) (hd : ‖d‖ ≤ ε) :
      Q.atTime t (1 + d) = 1 + d := by
    have hm : aEndRigidTrack 0 1 = 1 := rfl
    apply hQfix
    rw [← hm, hDdisk 1 t ht 1 d hd, diskPoint_at_finish_middle t (hd.trans hε'), hm]
  have hQfar (t : ℝ) (z : ℂ) (hz : R + 2 ≤ ‖z - 1‖) : Q.atTime t z = z := by
    apply hQfix
    rw [aEndBraidMotion_at_infinity t (by linarith), hDfar 1 t hz]
    simp [θ]
  have hsmooth : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  let r := aEndRigidMotion.reparam (contDiff_const (c := (1 : ℝ)) (𝕜 := ℝ) (E := ℝ) (n := ∞))
  let K := (r.symm.trans (Q.reparam hsmooth)).trans (D.reparam
    (hsmooth.prodMk (contDiff_const (c := (1 : ℝ)))))
  have hK (s : ℝ) (z : ℂ) :
      K.atTime s z = D.atTime (Real.smoothTransition s, 1)
        (Q.atTime (Real.smoothTransition s) (2 - z)) := by
    simp only [K, r, AEndPlaneMotion.trans_apply, AEndPlaneMotion.reparam_atTime,
      AEndPlaneMotion.symm_atTime, aEndRigidMotion_one_symm]
  have hQ₀ (z : ℂ) : Q.atTime 0 z = z := by
    apply hQfix
    rw [hDzero, aEndBraidMotion_zero]
  have hunit (s : ℝ) : Real.smoothTransition s ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmangle₁ : aEndMiddleAngle 1 = 2 * Real.pi := by
    norm_num [aEndMiddleAngle, aEndAngle,
      Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 3)]
    ring
  refine ⟨⟨K, ?_, ?_, ?_, ε, R + 2, hε, by linarith, ?_, ?_⟩⟩
  · intro s hs z
    rw [hK, Real.smoothTransition.zero_of_nonpos hs, hQ₀, hD₀, aEndRigidMotion_one,
      sub_sub_cancel]
  · intro s hs z
    rw [hK, Real.smoothTransition.one_of_one_le hs, hQ, Diffeomorph.apply_symm_apply,
      aEndBraidMotion_one]
  · intro s z hz
    obtain ⟨j, hj⟩ : ∃ j, aEndRigidTrack 0 j = 2 - z := by
      simp only [punctures, mem_insert_iff, mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨2, by norm_num [aEndRigidTrack, aEndTurn_of_nonpos le_rfl]⟩
      · exact ⟨1, by norm_num [aEndRigidTrack]⟩
      · exact ⟨0, by norm_num [aEndRigidTrack, aEndTurn_of_nonpos le_rfl]⟩
    rw [hK, ← hj, hQcenter _ (hunit s) j, ← add_zero (aEndRigidTrack 0 j),
      hDdisk _ 1 h1 j 0 (by simpa using hε.le), aEndDiskPoint,
      aEndTrackHomotopy_of_outside (.inr le_rfl), zero_mul, add_zero,
      ← aEndRigidMotion_puncture, aEndRigidMotion_one, hj, sub_sub_cancel]
  · intro s d hd
    have hm : aEndRigidTrack 0 1 = 1 := rfl
    have hmid : aEndRigidTrack 1 1 = 1 := rfl
    have hd' : ‖-d‖ ≤ ε := by rwa [norm_neg]
    rw [hK, show 2 - (1 + d) = 1 + -d by ring, hQmiddle _ (hunit s) _ hd',
      ← hm, hDdisk _ 1 h1 1 (-d) hd', aEndDiskPoint,
      aEndTrackHomotopy_of_outside (.inr le_rfl), hmid]
    have hα : aEndDiskAngle (Real.smoothTransition s) 1 1 =
        Real.pi + aEndAngle (Real.smoothTransition s) := by
      simp [aEndDiskAngle, hmangle₁, aEndAngle]
      ring
    rw [hα, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, hm]
    ring
  · intro s z hz
    have hz' : R + 2 ≤ ‖2 - z - 1‖ := by
      rwa [show 2 - z - 1 = -(z - 1) by ring, norm_neg]
    rw [hK, hQfar _ _ hz', hDfar _ 1 hz', show 2 - z - 1 = -(z - 1) by ring]
    have hα : aEndAngle 1 + θ (Real.smoothTransition s, 1) =
        Real.pi - aEndAngle (Real.smoothTransition s) := by
      simp [θ, aEndAngle, mul_comm]
      ring
    rw [hα, Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I,
      div_eq_mul_inv, Complex.exp_neg]
    ring

/-- The endpoint agrees with the actual slit return at the positive-real cut
(X l.473–495). -/
theorem AEndFramedIsotopy.cut_return (K : AEndFramedIsotopy) {s : ℝ}
    (hs : 1 ≤ s) (z : ℂ) :
    aEndReturn (rightHalfTwist (K.motion.atTime s z)) = rightHalfTwist (2 - z) := by
  rw [K.finish s hs]
  exact aEnd_conjugate (2 - z)

end ExoticS4.KnotBar
