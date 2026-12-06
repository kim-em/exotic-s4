/-
Exact slit identifications for the clockwise A-end mapping torus.
-/
module

public import ExoticS4.Paper.Manifold.BundleLoops

/-!
# Return map over the A end

Starting in the right second block and following a clockwise circle crosses the lower right
transition backwards, the lower left transition forwards, and the two upper transitions,
which are identities. The endpoint is `aEndReturn f`. See X l.473–495 and T3.
-/

@[expose] public section

namespace ExoticS4.KnotBar

/-- Clockwise return in the right slit block (X l.473–475). -/
noncomputable def aEndReturn (f : ℂ) : ℂ := halfTwist (-1) (fullTwist (-1) f)

/-- On the lower-right overlap the clockwise path passes from the second block into the
first by the inverse full twist (X l.473–475). -/
theorem aEnd_lowerRight {w f : ℂ} (him : w.im < 0) (hre : 1 / 2 < w.re)
    (hf : fullTwist (-1) f ∉ punctures) :
    ptA (fullTwist (-1) f, w) = ptB (f, w) := by
  rw [ptA_eq_ptB ⟨hf, hre.ne', him.ne⟩, pw_of_lowerRight (-1) him hre,
    show -(-1 : ℝ) = 1 by norm_num, fullTwist, fullTwist,
    neg_one_mul, one_mul, twist_twist_neg]

/-- On the lower-left overlap the clockwise path passes from the first block into the
second by the inverse half-twist (X l.473–475). -/
theorem aEnd_lowerLeft {w f : ℂ} (him : w.im < 0) (hre : w.re < 1 / 2)
    (hf : fullTwist (-1) f ∉ punctures) :
    ptA (fullTwist (-1) f, w) = ptB (aEndReturn f, w) := by
  rw [ptA_eq_ptB ⟨hf, hre.ne, him.ne⟩, pw_of_lowerLeft (-1) him hre, aEndReturn]

/-- The upper legs of the return carry the same coordinate in both blocks (X l.473–475). -/
theorem aEnd_upper {w f : ℂ} (him : 0 < w.im) (hre : w.re ≠ 1 / 2)
    (hf : aEndReturn f ∉ punctures) :
    ptA (aEndReturn f, w) = ptB (aEndReturn f, w) :=
  ptA_eq_ptB_of_fixed hf ⟨hre, him.ne'⟩ (pw_of_im_pos (-1) him _)

/-- The half-twist of the two rightmost punctures (X l.474–492). -/
noncomputable def rightHalfTwist (f : ℂ) : ℂ := twist 2 Real.pi twistProfile f

/-- The C twist is the square of the half-twist used to conjugate the A return
(X l.474–492). -/
theorem rightHalfTwist_twice (f : ℂ) : rightHalfTwist (rightHalfTwist f) = fullTwist 1 f := by
  rw [rightHalfTwist, rightHalfTwist, fullTwist, one_mul]
  nth_rw 1 [twist]
  rw [normSq_twist_sub, twist_sub, mul_assoc, ← Complex.exp_add]
  nth_rw 1 [twist]
  push_cast
  ring_nf

/-- The cyclic rearrangement of the two actual slit transitions gives `V H V` after
conjugating the inverse return by `V`. This is the endpoint equation used with the
rigid half-turn (X l.474–495). -/
theorem aEnd_conjugate (f : ℂ) :
    aEndReturn (rightHalfTwist (rightHalfTwist (halfTwist 1 (rightHalfTwist f)))) =
      rightHalfTwist f := by
  simp only [rightHalfTwist_twice, aEndReturn, fullTwist, halfTwist,
    neg_one_mul, one_mul, twist_neg_twist]

end ExoticS4.KnotBar
