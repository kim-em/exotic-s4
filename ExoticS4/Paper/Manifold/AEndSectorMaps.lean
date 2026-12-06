/-
Sector comparisons for the global A-end coordinates.
-/
module

public import ExoticS4.Paper.Manifold.AEndFramedIsotopy
public import ExoticS4.Paper.Manifold.SeamSix

/-!
# Reading the A-end model in the original slit blocks

Use a square root of the base coordinate to write the cut-open fiber coordinate
as `g = 1 + a √w`. The clockwise left branch has a cut on the positive real ray.
In the right second block one uses the principal root and the single map `V`.
The flattened framed correction finishes on the upper right overlap and has
yet to start on the lower right overlap. These formulas give exact transition
equations on the four overlaps of the original bundle (X l.473–504).
-/

@[expose] public noncomputable section

open Set
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar

/-- The root carried along the clockwise circle on the positive-real slit. It
agrees with the principal root below the real axis (X l.473–495). -/
def aEndLeftRoot (w : ℂ) : ℂ :=
  -halfTurnRootB w

theorem aEndLeftRoot_sq (w : ℂ) : aEndLeftRoot w ^ 2 = w := by
  rw [aEndLeftRoot, neg_sq, halfTurnRootB_sq]

theorem aEndLeftRoot_lower {w : ℂ} (hw : w.im < 0) :
    aEndLeftRoot w = Complex.sqrt w := by
  simp [aEndLeftRoot, halfTurnRootB, halfTurnRoot_switch hw.ne, hw.not_gt]

theorem aEndLeftRoot_upper {w : ℂ} (hw : 0 < w.im) :
    aEndLeftRoot w = -Complex.sqrt w := by
  simp [aEndLeftRoot, halfTurnRootB, halfTurnRoot_switch hw.ne', hw]

/-- Parameter for the correction over the positive-real slit. In clockwise
turns it is `2t-1/2`, so the correction runs between the quarter and
three-quarter turns (X l.492–495). -/
def aEndClock (w : ℂ) : ℝ :=
  1 / 2 - Complex.arg (-w) / Real.pi

theorem contDiffAt_aEndClock {w : ℂ} (hw : w ∈ halfTurnSlitB) :
    ContDiffAt ℝ ∞ aEndClock w := by
  have h : ContDiffAt ℝ ∞ (fun z : ℂ => (Complex.log (-z)).im) w :=
    ((Complex.imCLM.contDiff.contDiffAt).comp (-w)
      ((Complex.contDiffAt_log hw).restrict_scalars ℝ)).comp w contDiffAt_id.neg
  exact contDiffAt_const.sub (by simpa only [Complex.log_im] using h.div_const Real.pi)

private theorem aEndClock_lower_right {w : ℂ} (hi : w.im < 0) (hr : 1 / 2 < w.re) :
    aEndClock w ≤ 0 := by
  have h : Real.pi / 2 ≤ Complex.arg (-w) := by
    apply le_of_not_gt
    rw [Complex.arg_lt_pi_div_two_iff]
    simp only [Complex.neg_re, Complex.neg_im, Right.neg_pos_iff, Left.neg_neg_iff, neg_eq_zero]
    exact fun hn => hn.elim (fun h => by linarith) fun h =>
      h.elim hi.not_gt (fun h => by simp [h] at hi)
  unfold aEndClock
  rw [sub_nonpos, le_div_iff₀ Real.pi_pos]
  linarith

private theorem aEndClock_upper_right {w : ℂ} (hi : 0 < w.im) (hr : 1 / 2 < w.re) :
    1 ≤ aEndClock w := by
  have h : Complex.arg (-w) ≤ -(Real.pi / 2) := by
    apply le_of_not_gt
    rw [Complex.neg_pi_div_two_lt_arg_iff]
    simp only [Complex.neg_re, Complex.neg_im, Right.neg_pos_iff, Left.nonneg_neg_iff]
    exact fun hn => hn.elim (fun h => by linarith) hi.not_ge
  unfold aEndClock
  rw [le_sub_iff_add_le]
  have hh := (div_le_div_iff_of_pos_right Real.pi_pos).mpr h
  have he : -(Real.pi / 2) / Real.pi = -(1 / 2) := by field_simp
  linarith [he ▸ hh]

/-- The model-to-bundle map in the first slit block, using the left
branch's unscaled coordinate `g` (X l.473–495). -/
def aEndFirstSector (K : AEndFramedIsotopy) (w g : ℂ) : ℂ :=
  let f := rightHalfTwist (K.motion.atTime (aEndClock w) g)
  if w.im < 0 then fullTwist (-1) f else aEndReturn f

/-- The model-to-bundle map in the second slit block. The left component uses
the left branch and the right component uses the principal branch
(X l.473–495). -/
def aEndSecondSector (K : AEndFramedIsotopy) (w g : ℂ) : ℂ :=
  if w.re < 1 / 2 then aEndReturn (rightHalfTwist (K.motion.atTime (aEndClock w) g))
  else rightHalfTwist g

/-- The appropriate root in each component of the second slit block
(X l.473–495). -/
def aEndSecondRoot (w : ℂ) : ℂ :=
  if w.re < 1 / 2 then aEndLeftRoot w else Complex.sqrt w

theorem aEndSecondRoot_sq (w : ℂ) : aEndSecondRoot w ^ 2 = w := by
  unfold aEndSecondRoot
  split <;> first | exact aEndLeftRoot_sq w | exact halfTurnRoot_sq w

/-- The four comparisons to the original slit transition agree pointwise.
The upper right comparison uses the exact framed return equation, while the
lower right comparison cancels the full twist (X l.473–504). -/
theorem aEndSector_agree (K : AEndFramedIsotopy) {w : ℂ}
    (hi : w.im ≠ 0) (hr : w.re ≠ 1 / 2) (a : ℂ) :
    pw (-1) w (aEndFirstSector K w (1 + a * aEndLeftRoot w)) =
      aEndSecondSector K w (1 + a * aEndSecondRoot w) := by
  rcases lt_or_gt_of_ne hi with hl | hu
  · rcases lt_or_gt_of_ne hr with hleft | hright
    · rw [pw_of_lowerLeft (-1) hl hleft]
      simp only [aEndFirstSector, aEndSecondSector, aEndSecondRoot, hleft, hl, ite_true,
        aEndReturn]
    · rw [pw_of_lowerRight (-1) hl hright]
      simp only [aEndFirstSector, hl, ite_true, aEndSecondSector, aEndSecondRoot,
        not_lt_of_gt hright, ite_false, aEndLeftRoot_lower hl,
        K.start _ (aEndClock_lower_right hl hright), neg_neg]
      simp only [fullTwist, neg_one_mul, one_mul, twist_twist_neg]
  · rcases lt_or_gt_of_ne hr with hleft | hright
    · rw [pw_of_im_pos (-1) hu]
      simp only [aEndFirstSector, aEndSecondSector, aEndSecondRoot, hleft, hu.not_gt,
        ite_true, ite_false]
    · rw [pw_of_im_pos (-1) hu]
      simp only [aEndFirstSector, hu.not_gt, ite_false, aEndSecondSector, aEndSecondRoot,
        not_lt_of_gt hright, aEndLeftRoot_upper hu]
      rw [K.cut_return (aEndClock_upper_right hu hright)]
      congr 1
      ring

end ExoticS4.KnotBar
