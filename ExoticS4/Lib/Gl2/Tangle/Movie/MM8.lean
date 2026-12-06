module

public import ExoticS4.Lib.Movie.ExceptionalBranchMovies

/-!
# The oriented MM8 crossing disk

Bar-Natan Fig. 12, F lines 599–601, 1272–1283 and ETW Lemma 4.14
(lines 2039–2075). Use the increasing source orientations on the Whitney
branch and on the regular sheet of the existing reference with depth two.
The three oriented tangents at the triple have no common increasing braid
coordinate. Reversing the regular blue arrow gives a grouped chart, but
changes two signed crossings.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.Movie.MM8

open ExoticS4.Movie.ExceptionalBranchMovies MM8Movie
open ExoticS4.Movie.ExceptionalQuadruple (Plane planarDet)

/-- Tangent to the displayed regular strand at a fixed movie height, in
the same planar coordinate order as the Whitney strand. -/
theorem regular_tangent (s t v : ℝ) :
    HasDerivAt (fun w => ((extraSheet s (t, w)).1.2.1, (extraSheet s (t, w)).1.1))
      (0, 1) v := (hasDerivAt_const v (s - t)).prodMk (hasDerivAt_id v)

/-- Differentiate the entire Whitney strand before passing to either of
the two distinct sources of the triple. -/
theorem branch_tangent (s t u : ℝ) :
    HasDerivAt (strand branchHeight s t) (2 * u, t - 3 * u ^ 2) u := by
  have hq : HasDerivAt (fun v => branchHeight (s, v)) (2 * u) u := by
    convert (hasDerivAt_id u).pow 2 using 1
    · rfl
    · simp
  have he : t - branchHeight (s, u) - 2 * u * u = t - 3 * u ^ 2 := by
    dsimp [branchHeight]
    ring
  exact he ▸ hasDerivAt_strand (t := t) hq

/-- At each of the two regular-sheet crossings the over-first determinant
is minus twice the Whitney source. They have opposite signs until R2
removal at zero separation (F lines 1272–1276). -/
theorem regular_over_branch (s t u : ℝ) :
    planarDet (0, 1) (deriv (strand branchHeight s t) u) = -2 * u := by
  rw [(branch_tangent s t u).deriv]; simp [planarDet]

/-- At the R2 level the Whitney tangent is `s` times the upward regular
tangent. The removal needs the parallel R2 map on the positive side
and the antiparallel one on the negative side. -/
theorem tangency_tangent (s : ℝ) :
    deriv (strand branchHeight s s) 0 = s • ((0, 1) : Plane) := by
  rw [(branch_tangent ..).deriv]
  simp

/-- The positive-depth Whitney arc is over the negative-depth arc.
At their self crossing the signed determinant is strictly negative. -/
theorem curl_crossing (s d : ℝ) :
    planarDet (deriv (strand branchHeight s (d ^ 2)) d)
      (deriv (strand branchHeight s (d ^ 2)) (-d)) = -8 * d ^ 3 := by
  rw [(branch_tangent ..).deriv, (branch_tangent ..).deriv]; dsimp [planarDet]; ring

/-- The three computed signs are read at a genuine triple, at movie
height `d²` and outer parameter `2d²`. The extra sheet is above both
Whitney sources on the chart core. -/
theorem triple_signs {d : ℝ} (hd : 0 < d) (hcore : d < 1) :
    let s := 2 * d ^ 2
    let t := d ^ 2
    let v := deriv (strand branchHeight s t)
    d < 2 ∧ -d < d ∧
    (d ≠ 0 ∧ ExoticS4.Movie.ProjectionBranch.HeightGraph.projection branchHeight s (t, d) =
      ExoticS4.Movie.ProjectionBranch.HeightGraph.projection branchHeight s (t, -d) ∧
      ∃ w, ExoticS4.Movie.ProjectionBranch.HeightGraph.projection branchHeight s (t, d) =
        (extraSheet s (t, w)).1) ∧
    planarDet (0, 1) (v (-d)) > 0 ∧ planarDet (0, 1) (v d) < 0 ∧ planarDet (v d) (v (-d)) < 0 :=
  ⟨by linarith, by linarith, (triple_iff ..).2 ⟨sq_pos_of_pos hd, by ring, rfl⟩,
    by rw [regular_over_branch]; linarith,
    by rw [regular_over_branch]; linarith,
    by rw [curl_crossing]; nlinarith [pow_pos hd 3]⟩

/-- No derivative of a planar braid coordinate is positive on all three
oriented arcs. The two branch tangents sum to a negative multiple of
the regular-sheet tangent, so the obstruction survives smooth chart changes. -/
theorem no_grouped_axis {d : ℝ} (hd : 0 < d) (L : Plane →ₗ[ℝ] ℝ) :
    let v := deriv (strand branchHeight (2 * d ^ 2) (d ^ 2))
    ¬ (0 < L (v d) ∧ 0 < L (v (-d)) ∧ 0 < L (0, 1)) := by
  dsimp only
  have hv : deriv (strand branchHeight (2 * d ^ 2) (d ^ 2)) d +
      deriv (strand branchHeight (2 * d ^ 2) (d ^ 2)) (-d) =
      (-4 * d ^ 2) • ((0, 1) : Plane) := by
    rw [(branch_tangent ..).deriv, (branch_tangent ..).deriv]
    ext <;> dsimp <;> ring
  intro ⟨hp, hn, hr⟩
  have he := congrArg L hv
  rw [map_add, map_smul, smul_eq_mul] at he
  nlinarith [mul_pos (sq_pos_of_pos hd) hr]

/-- After reversing the regular arrow the negative vertical coordinate
increases along all three sheets. The determinant change at both of its
crossings is explicit; the Whitney self crossing retains its sign. -/
theorem reversed_regular_axis {d : ℝ} (hd : 0 < d) :
    let v := deriv (strand branchHeight (2 * d ^ 2) (d ^ 2))
    0 < -(v d).2 ∧ 0 < -(v (-d)).2 ∧
    planarDet (0, -1) (v (-d)) < 0 ∧ 0 < planarDet (0, -1) (v d) := by
  dsimp only
  rw [(branch_tangent ..).deriv, (branch_tangent ..).deriv]
  dsimp [planarDet]
  constructor <;> first | nlinarith [sq_pos_of_pos hd] | exact ⟨by nlinarith [sq_pos_of_pos hd],
    by constructor <;> linarith⟩

end ExoticS4.Gl2.Tangle.Movie.MM8
