module

public import ExoticS4.Lib.Annular.FramedShellTree
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The zero-scale corner of a framed shell comparison

In the unary chart of S3-04, `s` is the parent scale, `k` the remaining
shrink and `w` the axial coordinate in the parent. The world coordinate
is `s * w` and the cumulative shrink is `s * k`. See S3-04b for the
compact family and the distinction between aritywise shrinkage and a
comparison compatible with substitution (F l.382–398, 427–435).
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.FramedShellTree.Shell

open Set
open scoped ContDiff

/-- The swept region of the marked axial interval as the parent scale runs
from zero to one. All marked sites agree at scale zero (F l.386–390). -/
def sweptInterval (J : Set ℝ) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ ↦ (p.1, p.1 * p.2)) '' (Icc 0 1 ×ˢ J)

private theorem value_at_tip {J : Set ℝ} {w c : ℝ} (hw : w ∈ J)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (sweptInterval J))
    (h : ∀ s ∈ Ioc (0 : ℝ) 1, F (s, s * w) = c) : F (0, 0) = c := by
  have hc : ContinuousOn (fun s : ℝ ↦ F (s, s * w)) (Icc 0 1) :=
    hF.comp (continuous_id.prodMk (continuous_id.mul continuous_const)).continuousOn
      (fun s hs ↦ ⟨(s, w), ⟨hs, hw⟩, rfl⟩)
  have he : EqOn (fun s : ℝ ↦ F (s, s * w)) (fun _ ↦ c) (Ioc 0 1) := fun _ hs ↦ h _ hs
  simpa using he.of_subset_closure hc continuousOn_const Ioc_subset_Icc_self
    (by rw [closure_Ioc zero_ne_one]) (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)

/-- Product exterior of a centered unit input in the axial chart
(F l.382–393). -/
def productParent : Shell := ⟨0, 1, fun _ ↦ 0, fun _ ↦ 0⟩

/-- The vertical component of the first normal of the actual graft at a
marked child-coordinate site (F l.382–389, 427–430). -/
theorem two_firstNormalZ (A : Shell) {s : ℝ} (hs : s ≠ 0) (k w : ℝ) :
    ((two productParent A s k).framedPoint (s * w)).2.1.2.2 =
      Real.sin (k * A.angle w) := by
  simp [two, productParent, shrink, graft, framedPoint, hs]

/-- A continuous world-frame reading on the collapsed region would have to
take every ray's value at its common tip. Two different vertical components
therefore obstruct extension even with one fixed remaining shrink
(F l.386–398, 427–430). -/
theorem no_collapsed_frame {J : Set ℝ} (A : Shell) (k : ℝ) {v w : ℝ}
    (hv : v ∈ J) (hw : w ∈ J) (hne : Real.sin (k * A.angle v) ≠ Real.sin (k * A.angle w)) :
    ¬ ∃ F : ℝ × ℝ → ℝ, ContinuousOn F (sweptInterval J) ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, ∀ u ∈ J,
        F (s, s * u) = ((two productParent A s k).framedPoint (s * u)).2.1.2.2 := by
  rintro ⟨F, hF, h⟩
  have tip (u : ℝ) (hu : u ∈ J) : F (0, 0) = Real.sin (k * A.angle u) :=
    value_at_tip hu hF fun s hs ↦ (h s hs u hu).trans (two_firstNormalZ A hs.1.ne' k u)
  exact hne ((tip v hv).symm.trans (tip w hw))

/-- At a positive parent scale the ordinary world-coordinate family of
framed points extends smoothly to cumulative shrink zero (F l.386–393).
The coordinates of `z` are the parent scale, cumulative shrink and site. -/
theorem two_framedPoint_positiveParent (A : Shell) (p : (ℝ × ℝ) × ℝ)
    (hs : 0 < p.1.1) (hh : ContDiff ℝ ∞ A.height) (ha : ContDiff ℝ ∞ A.angle) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × ℝ ↦
      (two productParent A z.1.1 (z.1.2 / z.1.1)).framedPoint z.2) p := by
  apply framedPoint_contDiffAt (fun t : ℝ × ℝ ↦ two productParent A t.1 (t.2 / t.1))
  all_goals dsimp [two, productParent, graft, shrink]
  all_goals fun_prop (disch := positivity)

/-- In parent coordinates the whole point and ordered frame on a rescaled
shell vary smoothly with the remaining shrink, including zero. Profiles
may themselves vary in a smooth parameter chart (F l.382–398). -/
theorem rescaled_framedPoint_contDiffAt {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (A : P → Shell) (k : P → ℝ) (p : P × ℝ) (hk : ContDiffAt ℝ ∞ k p.1)
    (hh : ContDiffAt ℝ ∞ (fun z : P × ℝ ↦ (A z.1).height z.2) p)
    (ha : ContDiffAt ℝ ∞ (fun z : P × ℝ ↦ (A z.1).angle z.2) p) :
    ContDiffAt ℝ ∞ (fun z : P × ℝ ↦ ((A z.1).shrink (k z.1)).framedPoint z.2) p :=
  framedPoint_contDiffAt (fun t ↦ (A t).shrink (k t)) p ((hk.comp p contDiffAt_fst).mul hh)
    ((hk.comp p contDiffAt_fst).mul ha)

/-- Positive similarities preserve the ordered unit normals in the rescaled
parent chart, including the slope contribution of a bent graph
(F l.382–390). -/
theorem two_normals_in_parent (A : Shell) {s : ℝ} (hs : s ≠ 0) (k w : ℝ)
    (h : DifferentiableAt ℝ A.height w) :
    ((two productParent A s k).framedPoint (s * w)).2 = ((A.shrink k).framedPoint w).2 := by
  have hi : HasDerivAt (fun x : ℝ ↦ x / s) (1 / s) (s * w) := (hasDerivAt_id' _).div_const s
  have ho : HasDerivAt A.height (deriv A.height w) (s * w / s) := by simpa [hs] using h.hasDerivAt
  have hm : deriv (two productParent A s k).height (s * w) = k * deriv A.height w := by
    simpa [two, productParent, shrink, graft, Function.comp_def, field, hs, mul_comm] using
      ((((ho.comp (s * w) hi).const_mul s).const_mul k).deriv)
  simp only [framedPoint, hm]
  simp [two, productParent, shrink, graft, hs]

/-- Smooth cutoff strictly inside the axial shell (F l.317–320). -/
def profileBump : ContDiffBump (3 / 4 : ℝ) := ⟨1 / 32, 1 / 16, by norm_num, by norm_num⟩

/-- A straight strand from pole 1 / 2 to pole 1 with a real framing angle
supported in the interior and zero lift on both port collars
(F l.313–324, 382–389). -/
def interiorTwist : Shell :=
  ⟨1 / 4, 1 / 4, fun _ ↦ 0, fun w ↦ Real.pi / 2 * profileBump w⟩

/-- The counterexample has a smooth real lift (F l.317–320). -/
theorem interiorTwist_angle_smooth : ContDiff ℝ ∞ interiorTwist.angle :=
  contDiff_const.mul profileBump.contDiff

/-- Away from the interior bump the real lift itself vanishes, in
particular on neighborhoods of both poles (F l.317–320, 382–389). -/
theorem interiorTwist_angle_zero {w : ℝ} (hw : 1 / 16 ≤ dist w (3 / 4)) :
    interiorTwist.angle w = 0 := by
  simp [interiorTwist, profileBump.zero_of_le_dist hw]

/-- The diagonal collapse with unchanged graft has no continuous world
reading even of the vertical component of the first normal on the swept
closed shell interval (F l.386–398, 427–430). -/
theorem interiorTwist_no_extension :
    ¬ ∃ F : ℝ × ℝ → ℝ, ContinuousOn F (sweptInterval (Icc (1 / 2) 1)) ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, ∀ u ∈ Icc (1 / 2) 1,
        F (s, s * u) = ((two productParent interiorTwist s 1).framedPoint (s * u)).2.1.2.2 := by
  apply no_collapsed_frame interiorTwist 1 (v := 3 / 4) (w := 1) (by constructor <;> norm_num)
    (by constructor <;> norm_num)
  simp [profileBump.zero_of_le_dist (x := 1) (by norm_num [profileBump, Real.dist_eq]),
    interiorTwist,
    profileBump.one_of_mem_closedBall (Metric.mem_closedBall_self profileBump.rIn_pos.le)]

end ExoticS4.Annular.FramedShellTree.Shell
