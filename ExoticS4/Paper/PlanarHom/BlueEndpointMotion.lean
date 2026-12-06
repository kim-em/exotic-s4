/- Smooth endpoint half-twists for blue generators (F l.1257–1262, 1346–1350). -/
module

public import ExoticS4.Lib.Gl2.Tangle.BlueEndpointBraid
public import ExoticS4.Paper.Manifold.Twist

/-!
# A standard chart for each adjacent blue braid letter

The slots lie two units apart on a diameter. A supported radial half-twist
exchanges adjacent slots, with constant time collars and all other slots
fixed. The choices of oriented projection and signed foam recut are separate
from this spatial motion.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace ExoticS4.Gl2.Tangle.BraidLetter

open Equiv ExoticS4.KnotBar

variable {n : ℕ}

/-- Place the ordered slots at spacing two on the real diameter. -/
def slot (j : Fin (n + 1)) : ℂ := ((2 : ℝ) * j.val : ℝ)

theorem slot_injective : Function.Injective (slot (n := n)) := by
  intro i j h
  have hcast : (i.val : ℝ) = j.val := by
    have hr := congrArg Complex.re h
    simp only [slot, Complex.ofReal_re] at hr
    linarith
  exact Fin.ext (by exact_mod_cast hcast)

/-- The midpoint of the two slots involved in the letter. -/
def midpoint (i : Fin n) : ℂ := ((2 : ℝ) * i.val + 1 : ℝ)

/-- The angular profile distinguishes the two crossing directions and is
constant near both temporal ends. -/
def angle (a : BraidLetter (Fin n)) (t : ℝ) : ℝ :=
  (if a.2 then 1 else -1) * Real.pi * Real.smoothTransition (3 * t - 1)

/-- The supported motion for a single adjacent crossing. The inner disk has
radius `3/2`, the outer disk radius `2`. -/
def spatialMotion (a : BraidLetter (Fin n)) (t : ℝ) : ℂ → ℂ :=
  twist (midpoint a.1) (angle a t) (profile (3 / 2) 2)

private theorem contDiff_twist_apply {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : ℂ) {θ : V → ℝ} {z : V → ℂ} (hθ : ContDiff ℝ ∞ θ) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (fun p => twist c (θ p) (profile (3 / 2) 2) (z p)) := by
  have hzc : ContDiff ℝ ∞ (fun p => z p - c) := hz.sub contDiff_const
  have hsq : ContDiff ℝ ∞ (fun p => Complex.normSq (z p - c)) := by
    change ContDiff ℝ ∞ (fun p => Complex.reCLM (z p - c) * Complex.reCLM (z p - c) +
      Complex.imCLM (z p - c) * Complex.imCLM (z p - c))
    exact ((Complex.reCLM.contDiff.comp hzc).mul (Complex.reCLM.contDiff.comp hzc)).add
      ((Complex.imCLM.contDiff.comp hzc).mul (Complex.imCLM.contDiff.comp hzc))
  have hphase := Complex.ofRealCLM.contDiff.comp
    (hθ.mul ((contDiff_profile (3 / 2) 2).comp hsq))
  exact contDiff_const.add (hzc.mul ((Complex.contDiff_exp (𝕜 := ℝ) (n := ∞)).comp
    (hphase.mul contDiff_const)))

private theorem contDiff_angle (a : BraidLetter (Fin n)) : ContDiff ℝ ∞ (angle a) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- The tracks and the surrounding disk motion are jointly smooth in space
and time (F l.1257–1262). -/
theorem contDiff_spatialMotion_joint (a : BraidLetter (Fin n)) :
    ContDiff ℝ ∞ (fun p : ℝ × ℂ => spatialMotion a p.1 p.2) :=
  contDiff_twist_apply _ ((contDiff_angle a).comp contDiff_fst) contDiff_snd

/-- The spatial motion is smooth at each time. -/
theorem contDiff_spatialMotion (a : BraidLetter (Fin n)) (t : ℝ) :
    ContDiff ℝ ∞ (spatialMotion a t) :=
  contDiff_twist _ _ (contDiff_profile _ _)

/-- At each time all slots remain distinct. -/
theorem spatialMotion_injective (a : BraidLetter (Fin n)) (t : ℝ) :
    Function.Injective (spatialMotion a t) :=
  twist_injective _ _ _

/-- Opposite signs give opposite rotation angles. -/
private theorem angle_inverse (a : BraidLetter (Fin n)) (t : ℝ) :
    angle a.inverse t = -angle a t := by
  obtain ⟨i, s⟩ := a
  cases s <;> simp [angle, inverse, neg_mul]

/-- The opposite signed letter undoes the spatial map at the same time. -/
theorem spatialMotion_inverse (a : BraidLetter (Fin n)) (t : ℝ) (z : ℂ) :
    spatialMotion a.inverse t (spatialMotion a t z) = z := by
  change twist (midpoint a.1) (angle a.inverse t) _ (twist (midpoint a.1) (angle a t) _ z) = z
  rw [angle_inverse, twist_neg_twist]

/-- Everything outside the support disk remains stationary. -/
theorem spatialMotion_eq_self (a : BraidLetter (Fin n)) (t : ℝ) {z : ℂ}
    (hz : 2 ^ 2 ≤ Complex.normSq (z - midpoint a.1)) : spatialMotion a t z = z :=
  twist_of_ge _ _ (by norm_num) hz

/-- The incoming time collar is the stationary configuration. -/
theorem spatialMotion_start (a : BraidLetter (Fin n)) {t : ℝ} (ht : t ≤ 1 / 3) (z : ℂ) :
    spatialMotion a t z = z := by
  simp [spatialMotion, angle, twist, Real.smoothTransition.zero_of_nonpos (by linarith : 3*t-1 ≤ 0)]

private theorem normSq_slot_sub_midpoint (i : Fin n) (j : Fin (n + 1)) :
    Complex.normSq (slot j - midpoint i) = ((2 : ℝ) * j.val - (2 * i.val + 1)) ^ 2 := by
  rw [slot, midpoint, ← Complex.ofReal_sub, Complex.normSq_ofReal, sq]

/-- On the outgoing collar the two active sites exchange, and every remaining
site stays fixed (F l.1257–1262). -/
theorem spatialMotion_end (a : BraidLetter (Fin n)) {t : ℝ} (ht : 2 / 3 ≤ t) (j : Fin (n + 1)) :
    spatialMotion a t (slot j) = slot (endpointPermutation [a] j) := by
  have hr : ((3 / 2 : ℝ) ^ 2 < 2 ^ 2) := by norm_num
  have hθ : Complex.exp ((angle a t : ℂ) * Complex.I) = -1 := by
    obtain ⟨i, s⟩ := a
    cases s <;> simp [angle, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 3*t-1),
      Complex.exp_pi_mul_I, Complex.exp_neg]
  change spatialMotion a t (slot j) = slot (swap a.1.castSucc a.1.succ j)
  rcases eq_or_ne j a.1.castSucc with rfl | hj
  · rw [swap_apply_left, spatialMotion, twist_of_le _ _ hr (by
      rw [normSq_slot_sub_midpoint]
      simp only [Fin.val_castSucc]
      nlinarith), hθ]
    simp [slot, midpoint, Fin.val_succ]
    ring
  rcases eq_or_ne j a.1.succ with rfl | hj'
  · rw [swap_apply_right, spatialMotion, twist_of_le _ _ hr (by
      rw [normSq_slot_sub_midpoint]
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
      nlinarith), hθ]
    simp [slot, midpoint, Fin.val_succ]
    ring
  · rw [swap_apply_of_ne_of_ne hj hj']
    apply spatialMotion_eq_self
    rw [normSq_slot_sub_midpoint]
    have hleft : j.val ≠ a.1.val := fun e => hj (Fin.ext e)
    have hright : j.val ≠ a.1.val + 1 := fun e => hj' (Fin.ext e)
    obtain h | h : j.val + 1 ≤ a.1.val ∨ a.1.val + 2 ≤ j.val := by omega
    · have hr' : (j.val : ℝ) + 1 ≤ a.1.val := by exact_mod_cast h
      nlinarith [sq_nonneg ((2 : ℝ) * j.val - 2 * a.1.val + 2)]
    · have hr' : (a.1.val : ℝ) + 2 ≤ j.val := by exact_mod_cast h
      nlinarith [sq_nonneg ((2 : ℝ) * j.val - 2 * a.1.val - 4)]

/-- Shrink the excursion of an adjacent inverse pair in its supporting disk
(F l.1346–1350). The parameter `u` interpolates from the stationary motion to
the concatenated pair. -/
def cancelPairMotion (a : BraidLetter (Fin n)) (u t : ℝ) : ℂ → ℂ :=
  twist (midpoint a.1) (u * (angle a (2 * t) - angle a (2 * t - 1))) (profile (3 / 2) 2)

/-- The cancellation varies smoothly with the contraction parameter, time,
and position. -/
theorem contDiff_cancelPairMotion (a : BraidLetter (Fin n)) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℂ => cancelPairMotion a p.1 p.2.1 p.2.2) := by
  have hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℂ => p.1) := contDiff_fst
  exact contDiff_twist_apply _ (hu.mul
    (((contDiff_angle a).comp (by fun_prop)).sub ((contDiff_angle a).comp (by fun_prop))))
    (contDiff_snd.comp contDiff_snd)

/-- The disk maps in the contraction preserve distinct strands. -/
theorem cancelPairMotion_injective (a : BraidLetter (Fin n)) (u t : ℝ) :
    Function.Injective (cancelPairMotion a u t) :=
  twist_injective _ _ _

/-- At the stationary end of the contraction every time slice is the identity. -/
theorem cancelPairMotion_zero (a : BraidLetter (Fin n)) (t : ℝ) (z : ℂ) :
    cancelPairMotion a 0 t z = z := by
  simp [cancelPairMotion, twist]

/-- At the other end of the contraction the two motions occur in succession. -/
theorem cancelPairMotion_one (a : BraidLetter (Fin n)) (t : ℝ) (z : ℂ) :
    cancelPairMotion a 1 t z = spatialMotion a.inverse (2 * t - 1) (spatialMotion a (2 * t) z) := by
  let c := midpoint a.1
  let ρ := profile (3 / 2) 2
  change twist c (1 * (angle a (2 * t) - angle a (2 * t - 1))) ρ z =
    twist c (angle a.inverse (2 * t - 1)) ρ (twist c (angle a (2 * t)) ρ z)
  rw [one_mul, angle_inverse, twist, twist, normSq_twist_sub, twist_sub,
    mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring_nf

/-- The contraction is relative to the incoming and outgoing time collars. -/
theorem cancelPairMotion_eq_self_of_end (a : BraidLetter (Fin n)) (u t : ℝ) (z : ℂ)
    (ht : t ≤ 1 / 6 ∨ 5 / 6 ≤ t) : cancelPairMotion a u t z = z := by
  rcases ht with ht | ht
  · simp [cancelPairMotion, angle, twist,
      Real.smoothTransition.zero_of_nonpos (show 3 * (2 * t) - 1 ≤ 0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show 3 * (2 * t - 1) - 1 ≤ 0 by linarith)]
  · simp [cancelPairMotion, angle, twist,
      Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * (2 * t) - 1 by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * (2 * t - 1) - 1 by linarith)]

/-- The contraction also preserves the stationary exterior of the supporting disk. -/
theorem cancelPairMotion_eq_self_of_exterior (a : BraidLetter (Fin n)) (u t : ℝ) {z : ℂ}
    (hz : 2 ^ 2 ≤ Complex.normSq (z - midpoint a.1)) : cancelPairMotion a u t z = z :=
  twist_of_ge _ _ (by norm_num) hz

/-- Read a finite braid word by using one time unit for each letter. Its
constant time collars allow the adjacent twist maps to be composed smoothly
(F l.1257–1262). -/
def wordMotion : List (BraidLetter (Fin n)) → ℝ → ℂ → ℂ
  | [], _, z => z
  | a :: w, t, z => wordMotion w (t - 1) (spatialMotion a t z)

/-- The word motion is smooth in time and space. -/
theorem contDiff_wordMotion (w : List (BraidLetter (Fin n))) :
    ContDiff ℝ ∞ (fun p : ℝ × ℂ => wordMotion w p.1 p.2) := by
  induction w with
  | nil => exact contDiff_snd
  | cons a _ ih =>
    exact ih.comp ((contDiff_fst.sub contDiff_const).prodMk (contDiff_spatialMotion_joint a))

/-- The word motion keeps all strands disjoint at each time. -/
theorem wordMotion_injective (w : List (BraidLetter (Fin n))) (t : ℝ) :
    Function.Injective (wordMotion w t) := by
  induction w generalizing t with
  | nil => exact fun _ _ h => h
  | cons a _ ih => exact (ih (t - 1)).comp (spatialMotion_injective a t)

/-- A point outside every letter's support disk stays fixed throughout the
word (F l.1346–1350). -/
theorem wordMotion_eq_self (w : List (BraidLetter (Fin n))) (t : ℝ) (z : ℂ)
    (hz : ∀ a ∈ w, 2 ^ 2 ≤ Complex.normSq (z - midpoint a.1)) : wordMotion w t z = z := by
  induction w generalizing t with
  | nil => rfl
  | cons a w ih =>
    rw [wordMotion, spatialMotion_eq_self a t (hz a List.mem_cons_self)]
    exact ih (t - 1) (fun b hb => hz b (List.mem_cons_of_mem _ hb))

/-- A word motion starts in the fixed standard endpoint configuration. -/
theorem wordMotion_start (w : List (BraidLetter (Fin n))) {t : ℝ} (ht : t ≤ 1 / 3) (z : ℂ) :
    wordMotion w t z = z := by
  induction w generalizing t with
  | nil => rfl
  | cons a _ ih => rw [wordMotion, spatialMotion_start a ht, ih (by linarith)]

/-- The outgoing geometric endpoint configuration agrees with the finite
permutation used to transport the blue orientations (F l.1257–1262). -/
theorem wordMotion_end (w : List (BraidLetter (Fin n))) {t : ℝ} (ht : (w.length : ℝ) ≤ t)
    (j : Fin (n + 1)) : wordMotion w t (slot j) = slot (endpointPermutation w j) := by
  induction w generalizing t j with
  | nil => rfl
  | cons a w ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at ht
    rw [wordMotion, spatialMotion_end a (by linarith), ih (by linarith)]
    rw [show a :: w = [a] ++ w from rfl, endpointPermutation_append, Perm.mul_apply]

end ExoticS4.Gl2.Tangle.BraidLetter
