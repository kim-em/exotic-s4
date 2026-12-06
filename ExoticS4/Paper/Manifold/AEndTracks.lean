/-
Tagged puncture tracks in the framed comparison of the A-end return.
-/
module

public import ExoticS4.Paper.Manifold.AEndReturn

/-!
# The two motions of the A-end punctures

The three right, left, right half-twists give the same ordered endpoint
configuration as the rigid half-turn about the middle puncture. To compare them,
first interpolate imaginary parts with real parts fixed at the three-twist
tracks. At each real crossing, the two imaginary differences have the same
strict sign. Then interpolate real parts with the rigid turn's imaginary parts
fixed. This is the configuration-space comparison of T3 (X l.473–495).
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace ExoticS4.KnotBar

/-- The positive half-turn with a smooth clock that is constant outside `[0,1]`. -/
def aEndTurn (t : ℝ) : ℂ :=
  Complex.exp ((Real.pi * Real.smoothTransition t : ℝ) * Complex.I)

theorem aEndTurn_of_nonpos {t : ℝ} (ht : t ≤ 0) : aEndTurn t = 1 := by
  simp [aEndTurn, Real.smoothTransition.zero_of_nonpos ht]

theorem aEndTurn_of_one_le {t : ℝ} (ht : 1 ≤ t) : aEndTurn t = -1 := by
  simp [aEndTurn, Real.smoothTransition.one_of_one_le ht, Complex.exp_pi_mul_I]

@[fun_prop]
theorem contDiff_aEndTurn : ContDiff ℝ ∞ aEndTurn := by
  change ContDiff ℝ ∞ (fun t =>
    Complex.exp (Complex.ofRealCLM (Real.pi * Real.smoothTransition t) * Complex.I))
  exact (Complex.contDiff_exp (𝕜 := ℝ)).comp
    ((Complex.ofRealCLM.contDiff.comp (by fun_prop)).mul contDiff_const)

private theorem turn_re_mem (t : ℝ) : -1 ≤ (aEndTurn t).re ∧ (aEndTurn t).re ≤ 1 := by
  rw [aEndTurn, Complex.exp_ofReal_mul_I_re]
  exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

private theorem turn_im_pos {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    0 < (aEndTurn t).im := by
  rw [aEndTurn, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos (Real.smoothTransition.pos_of_pos ht))
    (mul_lt_of_lt_one_right Real.pi_pos (Real.smoothTransition.lt_one_of_lt_one ht'))

/-- The three tagged centers for the rigid half-turn; indices are in initial order
`p,q,y` (X l.492–495). -/
def aEndRigidTrack (t : ℝ) (j : Fin 3) : ℂ :=
  ![1 - 2 * aEndTurn t, 1, 1 + 2 * aEndTurn t] j

/-- The three tagged centers for the successive positive right, left, right
half-twists (X l.473–495). Each ramp starts after the preceding ramp finishes. -/
def aEndBraidTrack (t : ℝ) (j : Fin 3) : ℂ :=
  let u := aEndTurn (3 * t)
  let v := aEndTurn (3 * t - 1)
  let w := aEndTurn (3 * t - 2)
  ![1 - v - w, 1 - u + w, 1 + u + v] j

@[fun_prop]
theorem contDiff_aEndRigidTrack (j : Fin 3) :
    ContDiff ℝ ∞ (fun t => aEndRigidTrack t j) := by
  fin_cases j
  · change ContDiff ℝ ∞ (fun t => 1 - 2 * aEndTurn t)
    fun_prop
  · exact contDiff_const
  · change ContDiff ℝ ∞ (fun t => 1 + 2 * aEndTurn t)
    fun_prop

@[fun_prop]
theorem contDiff_aEndBraidTrack (j : Fin 3) :
    ContDiff ℝ ∞ (fun t => aEndBraidTrack t j) := by
  fin_cases j
  · change ContDiff ℝ ∞ (fun t => 1 - aEndTurn (3 * t - 1) - aEndTurn (3 * t - 2))
    fun_prop
  · change ContDiff ℝ ∞ (fun t => 1 - aEndTurn (3 * t) + aEndTurn (3 * t - 2))
    fun_prop
  · change ContDiff ℝ ∞ (fun t => 1 + aEndTurn (3 * t) + aEndTurn (3 * t - 1))
    fun_prop

/-- At either endpoint and throughout the stationary time intervals, the two
motions have the same ordered centers (X l.492–495). -/
theorem aEndBraidTrack_eq_rigid_of_outside {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) (j : Fin 3) :
    aEndBraidTrack t j = aEndRigidTrack t j := by
  obtain h | h := ht
  · fin_cases j <;> norm_num [aEndBraidTrack, aEndRigidTrack,
      aEndTurn_of_nonpos h, aEndTurn_of_nonpos (show 3 * t ≤ 0 by linarith),
      aEndTurn_of_nonpos (show 3 * t - 1 ≤ 0 by linarith),
      aEndTurn_of_nonpos (show 3 * t - 2 ≤ 0 by linarith)]
  · fin_cases j <;> norm_num [aEndBraidTrack, aEndRigidTrack,
      aEndTurn_of_one_le h, aEndTurn_of_one_le (show 1 ≤ 3 * t by linarith),
      aEndTurn_of_one_le (show 1 ≤ 3 * t - 1 by linarith),
      aEndTurn_of_one_le (show 1 ≤ 3 * t - 2 by linarith)]

/-- The imaginary parts of the rigid tracks are in increasing tagged order in
the interior of the time interval (X l.492–495). -/
theorem aEndRigidTrack_im_lt {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {i j : Fin 3} (hij : i < j) : (aEndRigidTrack t i).im < (aEndRigidTrack t j).im := by
  have h := turn_im_pos ht ht'
  fin_cases i <;> fin_cases j <;> norm_num at hij <;>
    norm_num [aEndRigidTrack, Complex.mul_im] <;> linarith

private theorem turn_im_pos_of_re_zero {t : ℝ} (ht : (aEndTurn t).re = 0) :
    0 < (aEndTurn t).im := by
  have h₀ : 0 < t := by
    by_contra! h
    simp [aEndTurn_of_nonpos h] at ht
  have h₁ : t < 1 := by
    by_contra! h
    simp [aEndTurn_of_one_le h] at ht
  exact turn_im_pos h₀ h₁

/-- At a real crossing of the three-twist motion, the imaginary coordinates
are in the same order as in the rigid motion. The stationary tag is strictly
outside the two active tags' real interval (X l.492–495). -/
theorem aEndBraidTrack_im_lt_of_re_eq {t : ℝ} {i j : Fin 3} (hij : i < j)
    (hre : (aEndBraidTrack t i).re = (aEndBraidTrack t j).re) :
    (aEndBraidTrack t i).im < (aEndBraidTrack t j).im := by
  by_cases h₁ : 3 * t ≤ 1
  · have hv := aEndTurn_of_nonpos (show 3 * t - 1 ≤ 0 by linarith)
    have hw := aEndTurn_of_nonpos (show 3 * t - 2 ≤ 0 by linarith)
    have hbound := turn_re_mem (3 * t)
    fin_cases i <;> fin_cases j <;> norm_num at hij <;>
      norm_num [aEndBraidTrack, hv, hw] at hre ⊢ <;>
      first
      | linarith [hbound.1, hbound.2]
      | linarith [turn_im_pos_of_re_zero
          (show (aEndTurn (3 * t)).re = 0 by linarith)]
  · by_cases h₂ : 3 * t ≤ 2
    · have hu := aEndTurn_of_one_le (show 1 ≤ 3 * t by linarith)
      have hw := aEndTurn_of_nonpos (show 3 * t - 2 ≤ 0 by linarith)
      have hbound := turn_re_mem (3 * t - 1)
      fin_cases i <;> fin_cases j <;> norm_num at hij <;>
        norm_num [aEndBraidTrack, hu, hw] at hre ⊢ <;>
        first
        | linarith [hbound.1, hbound.2]
        | linarith [turn_im_pos_of_re_zero
            (show (aEndTurn (3 * t - 1)).re = 0 by linarith)]
    · have hu := aEndTurn_of_one_le (show 1 ≤ 3 * t by linarith)
      have hv := aEndTurn_of_one_le (show 1 ≤ 3 * t - 1 by linarith)
      have hbound := turn_re_mem (3 * t - 2)
      fin_cases i <;> fin_cases j <;> norm_num at hij <;>
        norm_num [aEndBraidTrack, hu, hv] at hre ⊢ <;>
        first
        | linarith [hbound.1, hbound.2]
        | linarith [turn_im_pos_of_re_zero
            (show (aEndTurn (3 * t - 2)).re = 0 by linarith)]

/-- The first drag keeps the real parts from the three-twist motion and changes
the imaginary parts. The second drag changes the real parts. At `s = 0` this
is the rigid motion and at `s = 1` it is the three-twist motion (X l.492–495). -/
def aEndTrackHomotopy (s t : ℝ) (j : Fin 3) : ℂ :=
  let a := Real.smoothTransition (2 * s)
  let b := Real.smoothTransition (2 * s - 1)
  let r := aEndRigidTrack t j
  let p := aEndBraidTrack t j
  ⟨(1 - a) * r.re + a * p.re, (1 - b) * r.im + b * p.im⟩

/-- The two-parameter center family is smooth, including the joins of its
ramps (X l.492–495). -/
@[fun_prop]
theorem contDiff_aEndTrackHomotopy (j : Fin 3) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => aEndTrackHomotopy p.1 p.2 j) := by
  have coord (c : ℂ →L[ℝ] ℝ) :
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => c (aEndRigidTrack p.2 j)) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => c (aEndBraidTrack p.2 j)) :=
    ⟨c.contDiff.comp ((contDiff_aEndRigidTrack j).comp contDiff_snd),
      c.contDiff.comp ((contDiff_aEndBraidTrack j).comp contDiff_snd)⟩
  have hr := coord Complex.reCLM
  have hi := coord Complex.imCLM
  change ContDiff ℝ ∞ (fun p : ℝ × ℝ => Complex.equivRealProdCLM.symm
    ((1 - Real.smoothTransition (2 * p.1)) * Complex.reCLM (aEndRigidTrack p.2 j) +
        Real.smoothTransition (2 * p.1) * Complex.reCLM (aEndBraidTrack p.2 j),
      (1 - Real.smoothTransition (2 * p.1 - 1)) * Complex.imCLM (aEndRigidTrack p.2 j) +
        Real.smoothTransition (2 * p.1 - 1) * Complex.imCLM (aEndBraidTrack p.2 j)))
  exact Complex.equivRealProdCLM.symm.contDiff.comp (by fun_prop)

theorem aEndTrackHomotopy_of_nonpos {s : ℝ} (hs : s ≤ 0) (t : ℝ) (j : Fin 3) :
    aEndTrackHomotopy s t j = aEndRigidTrack t j := by
  apply Complex.ext <;>
    simp [aEndTrackHomotopy, Real.smoothTransition.zero_of_nonpos (show 2 * s ≤ 0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show 2 * s - 1 ≤ 0 by linarith)]

theorem aEndTrackHomotopy_of_one_le {s : ℝ} (hs : 1 ≤ s) (t : ℝ) (j : Fin 3) :
    aEndTrackHomotopy s t j = aEndBraidTrack t j := by
  apply Complex.ext <;>
    simp [aEndTrackHomotopy, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * s by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * s - 1 by linarith)]

theorem aEndTrackHomotopy_of_outside {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) (s : ℝ) (j : Fin 3) :
    aEndTrackHomotopy s t j = aEndRigidTrack t j := by
  apply Complex.ext <;>
    simp [aEndTrackHomotopy, aEndBraidTrack_eq_rigid_of_outside ht] <;> ring

/-- No tagged punctures collide anywhere in the two-parameter comparison.
The real and imaginary interpolations must be performed in this order
(X l.492–495). -/
theorem aEndTrackHomotopy_injective (s t : ℝ) :
    Function.Injective (aEndTrackHomotopy s t) := by
  suffices ordered : ∀ i j : Fin 3, i < j →
      aEndTrackHomotopy s t i ≠ aEndTrackHomotopy s t j by
    intro i j he
    exact le_antisymm (le_of_not_gt fun h => ordered j i h he.symm)
      (le_of_not_gt fun h => ordered i j h he)
  intro i j hij he
  obtain ht | ht := le_or_gt t 0
  · have hre := congrArg Complex.re he
    rw [aEndTrackHomotopy_of_outside (.inl ht), aEndTrackHomotopy_of_outside (.inl ht)] at hre
    fin_cases i <;> fin_cases j <;> norm_num at hij <;>
      norm_num [aEndRigidTrack, aEndTurn_of_nonpos ht] at hre
  obtain ht' | ht' := le_or_gt 1 t
  · have hre := congrArg Complex.re he
    rw [aEndTrackHomotopy_of_outside (.inr ht'), aEndTrackHomotopy_of_outside (.inr ht')] at hre
    fin_cases i <;> fin_cases j <;> norm_num at hij <;>
      norm_num [aEndRigidTrack, aEndTurn_of_one_le ht'] at hre
  have hr := aEndRigidTrack_im_lt ht ht' hij
  have him := congrArg Complex.im he
  change (1 - Real.smoothTransition (2 * s - 1)) * (aEndRigidTrack t i).im +
      Real.smoothTransition (2 * s - 1) * (aEndBraidTrack t i).im =
    (1 - Real.smoothTransition (2 * s - 1)) * (aEndRigidTrack t j).im +
      Real.smoothTransition (2 * s - 1) * (aEndBraidTrack t j).im at him
  obtain hs | hs := le_or_gt (2 * s) 1
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2 * s - 1 ≤ 0)] at him
    linarith
  have hre := congrArg Complex.re he
  have hbraid : (aEndBraidTrack t i).re = (aEndBraidTrack t j).re := by
    simpa [aEndTrackHomotopy, Real.smoothTransition.one_of_one_le hs.le] using hre
  have hb := aEndBraidTrack_im_lt_of_re_eq hij hbraid
  have h₁ := Real.smoothTransition.le_one (2 * s - 1)
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hr.le),
    mul_pos (Real.smoothTransition.pos_of_pos (by linarith : 0 < 2 * s - 1))
      (sub_pos.mpr hb)]

end ExoticS4.KnotBar
