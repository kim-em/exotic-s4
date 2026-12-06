module

public import ExoticS4.Lib.Movie.ExceptionalQuadruple
public import ExoticS4.Lib.Movie.ProjectionBranch

/-!
# Movie levels in the MM7 and MM8 branch models

F l.599–601, S8 §2.3 and Queffelec–Walker §4.4, §4.9. The formulas use
`(u²,u(t-q(s,u)))` as the displayed planar coordinates, with depth `u`.
This reorders the planar coordinates of `ProjectionBranch.HeightGraph`.
Crossing determinants below use this display order and increasing source depth.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ExceptionalBranchMovies

open ProjectionBranch
open ExceptionalQuadruple (Plane planarDet)
open scoped ContDiff

/-- Read a single planar level from the existing lifted branch family. -/
def strand (q : ℝ × ℝ → ℝ) (s t u : ℝ) : Plane :=
  (u ^ 2, (t - q (s, u)) * u)

/-- The planar level from `strand` is exactly the one in `HeightGraph`. -/
theorem strand_eq_projection (q : ℝ × ℝ → ℝ) (s t u : ℝ) :
    strand q s t u = ((HeightGraph.projection q s (t, u)).2.1,
      (HeightGraph.projection q s (t, u)).1) := rfl

/-- The vertical planar direction and the signed depth both come from the same
source coordinate `u`. Differentiate before evaluating a crossing. -/
theorem hasDerivAt_strand {q : ℝ × ℝ → ℝ} {s t u q' : ℝ}
    (hq : HasDerivAt (fun v => q (s, v)) q' u) :
    HasDerivAt (strand q s t) (2 * u, t - q (s, u) - q' * u) u := by
  unfold strand
  convert ((hasDerivAt_id u).pow 2).prodMk
    ((hq.const_sub t).mul (hasDerivAt_id u)) using 1 <;> simp
  ring

namespace MM7Movie

/-- The exact height of the R2 minimum, on the positive parameter side. -/
theorem minimum_height (s : ℝ) : MM7.reducedHeight (s, s / 2) = -(s ^ 2 / 4) := by
  unfold MM7.reducedHeight
  ring

/-- On the negative side the branch ray has positive slope and no interior R2. -/
theorem negative_side {s : ℝ} (hs : s < 0) :
    ∀ ξ ≥ 0, 0 < MM7.reducedJacobian (s, ξ) := by
  intro ξ hξ
  exact show 0 < 2 * ξ - s by linarith

/-- On the positive side the R2 creates two crossings before the R1 removes
one at height zero. The inward slope at that R1 is negative. -/
theorem positive_side {s : ℝ} (hs : 0 < s) :
    (∃! ξ, 0 < ξ ∧ MM7.reducedJacobian (s, ξ) = 0) ∧
      MM7.reducedHeight (s, s / 2) < 0 ∧ MM7.reducedJacobian (s, 0) < 0 := by
  exact ⟨⟨s / 2, (MM7.r2_iff s (s / 2)).2 ⟨hs, rfl⟩,
    fun ξ hξ => ((MM7.r2_iff s ξ).1 hξ).2⟩,
    by rw [minimum_height]; nlinarith [sq_pos_of_pos hs],
    by simpa [MM7.reducedJacobian] using hs⟩

/-- On an actual opposite pair, the crossing determinant is the reduced
Jacobian times a negative factor for the depth-ordered `u, -u` columns. -/
theorem crossing_det (s u : ℝ) :
    planarDet (deriv (strand MM7.height s (MM7.height (s, u))) u)
      (deriv (strand MM7.height s (MM7.height (s, u))) (-u)) =
      -8 * u ^ 3 * MM7.reducedJacobian (s, u ^ 2) := by
  have hq (v : ℝ) :
      HasDerivAt (fun w => MM7.height (s, w)) (4 * v ^ 3 - 2 * s * v) v := by
    unfold MM7.height
    convert ((hasDerivAt_id v).pow 4).sub (((hasDerivAt_id v).pow 2).const_mul s)
      using 1
    · rfl
    · simp
      ring
  rw [(hasDerivAt_strand (t := MM7.height (s, u)) (hq u)).deriv,
    (hasDerivAt_strand (t := MM7.height (s, u)) (hq (-u))).deriv]
  simp only [MM7.even_height, MM7.reducedJacobian, planarDet]
  ring

end MM7Movie

namespace MM8Movie

/-- Reuse the R1 branch graph, whose internal double locus has height `u²`. -/
def branchHeight (z : ℝ × ℝ) : ℝ := z.2 ^ 2

/-- The regular sheet has first displayed planar coordinate `s-t` and depth `2`. -/
def extraSheet (s : ℝ) (z : ℝ × ℝ) : (ℝ × (ℝ × ℝ)) × ℝ :=
  ((z.2, s - z.1, z.1), 2)

/-- The regular sheet is a jointly smooth graph with a smooth inverse from
its first raw planar coordinate and height. -/
theorem smooth_extraSheet : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => extraSheet z.1 z.2) := by
  fun_prop [extraSheet]

/-- Restrict the branch to `|u| < 1`; its depth is then separated from the
second sheet, including at the projected branch crossing. -/
theorem lift_disjoint {s t u : ℝ} (hu : |u| < 1) (q : ℝ × ℝ) :
    HeightGraph.lift branchHeight s (t, u) ≠ extraSheet s q := by
  simp [HeightGraph.lift, extraSheet, Prod.ext_iff]
  grind [abs_lt]

/-- Intersections of a branch strand with the additional sheet occur at
`u² = s-t`. The projected regular sheet coordinate along it is then forced. -/
theorem branch_meets_sheet_iff (s t u : ℝ) :
    (∃ v, HeightGraph.projection branchHeight s (t, u) = (extraSheet s (t, v)).1) ↔
      u ^ 2 = s - t := by
  simp [HeightGraph.projection, extraSheet, branchHeight, Prod.ext_iff]

/-- The internal branch crossing plus an extra sheet is a genuine triple
coincidence at height `s/2` and requires `s>0`. -/
theorem triple_iff (s t u : ℝ) :
    (u ≠ 0 ∧ HeightGraph.projection branchHeight s (t, u) =
      HeightGraph.projection branchHeight s (t, -u) ∧
      (∃ v, HeightGraph.projection branchHeight s (t, u) = (extraSheet s (t, v)).1)) ↔
      0 < t ∧ t = s / 2 ∧ u ^ 2 = t := by
  rw [branch_meets_sheet_iff]
  simp [HeightGraph.projection, branchHeight, Prod.ext_iff]
  grind [sq_pos_of_ne_zero, mul_eq_zero]

/-- A regular-sheet intersection is tangent exactly at the depth-zero source
and height `s`, where the two intersection points coalesce. -/
theorem extra_sheet_tangency_iff (s t u : ℝ) :
    ((∃ v, HeightGraph.projection branchHeight s (t, u) = (extraSheet s (t, v)).1) ∧
      planarDet (deriv (strand branchHeight s t) u) (0, 1) = 0) ↔ u = 0 ∧ t = s := by
  have hq : HasDerivAt (fun v => branchHeight (s, v)) (2 * u) u := by
    convert (hasDerivAt_id u).pow 2 using 1
    · rfl
    · simp
  rw [branch_meets_sheet_iff, (hasDerivAt_strand (t := t) hq).deriv]
  grind [planarDet]

end MM8Movie

end ExoticS4.Movie.ExceptionalBranchMovies
