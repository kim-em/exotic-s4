module

public import ExoticS4.Lib.Movie.ConfluenceGraphRank
import TauCeti.Analysis.Calculus.ContDiff.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Raw confluence equations versus their smooth zero sets

F l.587–601. Each graph below is lifted at its displayed source depth or
at a distinct constant depth on each separate sheet. The coefficient δ
changes an independent jet while preserving the solved confluence track.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ConfluenceRankGerms

open Function
open scoped ContDiff

/-- The odd divided equation on the branch with projected coordinates
`(v², v B(s,t,v²), t)` and depth `v`. The signs of `a,b` give both MM1/2
folds. The last coordinate of `z` is squared half-separation. -/
def divided (a b δ : ℝ) (z : ℝ × (ℝ × ℝ)) : ℝ :=
  (z.1 - a * z.2.1 ^ 2 - b * z.2.2) * (z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2 + δ)

/-- The actual lateral coordinate, before resolving the diagonal. -/
def lateral (a b δ s t v : ℝ) : ℝ := v * divided a b δ (s, t, v ^ 2)

/-- The signed pair equation has its physical separation factor. -/
theorem lateral_secant (a b δ s t v : ℝ) :
    lateral a b δ s t v - lateral a b δ s t (-v) =
      2 * v * divided a b δ (s, t, v ^ 2) := by simp [lateral, two_mul, add_mul]

/-- The reduced double reads the same time and height at every δ ≥ 0,
including the degenerate raw equation at δ = 0. -/
theorem divided_zero_iff {a b δ s t ξ : ℝ} (hδ : 0 ≤ δ) :
    divided a b δ (s, t, ξ) = 0 ↔ s = a * t ^ 2 + b * ξ :=
  ⟨fun he => (mul_eq_zero.mp he).elim (fun h => by linarith only [h])
    (fun h =>
      have hs : s = 0 := by nlinarith [sq_nonneg t, sq_nonneg ξ, sq_nonneg s]
      have ht : t = 0 := by nlinarith [sq_nonneg t, sq_nonneg ξ, sq_nonneg s]
      have hx : ξ = 0 := by nlinarith [sq_nonneg t, sq_nonneg ξ, sq_nonneg s]
      by simp [hs, ht, hx]),
    fun he => by simp [divided, he]⟩

/-- Boundary trace of the second physical minor `∂ᵥ(vB)` on the plane `v=0`.
The other minor is `2v`, so the rank test only needs this trace. -/
theorem boundary_minor (a b δ s t : ℝ) :
    deriv (lateral a b δ s t) 0 = divided a b δ (s, t, 0) :=
  have hd : DifferentiableAt ℝ (fun v : ℝ => divided a b δ (s, t, v ^ 2)) 0 := by
    dsimp [divided]; fun_prop
  by
    change deriv (fun v : ℝ => v * divided a b δ (s, t, v ^ 2)) 0 = _
    simpa [Pi.mul_def] using ((hasDerivAt_id (0 : ℝ)).mul hd.hasDerivAt).deriv

/-- The time and height derivatives of the boundary minor are δ and zero.
Since the first physical minor is `2v`, this detects precisely when the
two-minor family rank is two. -/
theorem boundary_minor_differential (a b δ : ℝ) (w : FlagSourcePlane) :
    fderiv ℝ (fun z : FlagSourcePlane => deriv (lateral a b δ z.1 z.2) 0) 0 w = δ * w.1 :=
  let s := ContinuousLinearMap.fst ℝ ℝ ℝ
  let t := ContinuousLinearMap.snd ℝ ℝ ℝ
  let d := s.hasFDerivAt (x := (0 : FlagSourcePlane)) |>.sub ((t.hasFDerivAt.pow 2).const_mul a)
  have weight : DifferentiableAt ℝ (fun z : FlagSourcePlane => z.1 ^ 2 + z.2 ^ 2 + δ) 0 := by
    fun_prop
  by simpa [boundary_minor, divided, s, t, Pi.mul_def, Pi.sub_def] using
    DFunLike.congr_fun (d.mul weight.hasFDerivAt).fderiv w

/-- The actual space-time projection minors of the polynomial branch have full
rank exactly off the wall δ = 0. This applies to both central fold signs. -/
theorem branch_rank_iff (a b δ : ℝ) :
    let M (z : FlagSourcePlane × ℝ) :=
      (2 * z.2, deriv (lateral a b δ z.1.1 z.1.2) z.2)
    Surjective (fderiv ℝ M 0) ↔ δ ≠ 0 :=
  have hs : ContDiffAt ℝ ∞ (fun z : FlagSourcePlane × ℝ => lateral a b δ z.1.1 z.1.2 z.2) 0 := by
    dsimp [lateral, divided]; fun_prop
  have hK := (hs.contDiffAt_deriv_snd (m := 1) (by simp)).differentiableAt one_ne_zero
  (branch_fold_rank_iff hK).trans
    ⟨fun h he => h (ContinuousLinearMap.ext fun v => (boundary_minor_differential a b δ v).trans
      (by simp [he])),
      fun h he => h (by
        simpa using (boundary_minor_differential a b δ (1, 0)).symm.trans
          (DFunLike.congr_fun he (1, 0)))⟩

/-- For the MM4 two-sheet witness, solve the graph difference for outer time.
Its Hessian determinant is −1 at every δ; `t` is physical height. -/
def saddleTime (δ t x : ℝ) : ℝ := t * x + δ * x ^ 2

/-- The actual constant-height derivative on the saddle double. -/
theorem saddleTime_slope (δ t x : ℝ) : deriv (saddleTime δ t) x = t + 2 * δ * x :=
  have h := ((hasDerivAt_id x).const_mul t).add ((hasDerivAt_pow 2 x).const_mul δ)
  by simpa [show saddleTime δ t = (fun u => t * u + δ * u ^ 2) from rfl,
    Pi.add_def, mul_assoc, mul_left_comm, mul_comm] using h.deriv

/-- On the null saddle the stationary equation can only hold at outer
time zero. The reference saddle has two R2s on its born side. -/
theorem null_saddle_no_R2 {s t x : ℝ} (hs : saddleTime 0 t x = s)
    (hc : deriv (saddleTime 0 t) x = 0) : s = 0 := by
  simpa [saddleTime, show t = 0 by simpa [saddleTime_slope] using hc] using hs.symm

/-- The lateral coordinate of the third sheet at MM5. The other stills are
the axes `y=0` and `x=0`; all three lifts have different constant depths. -/
def third (δ s t x : ℝ) : ℝ := x ^ 2 + δ * x + t ^ 2 - s

/-- Concurrence with both axes is a physical height fold for every δ. -/
theorem triple_iff (δ s t x : ℝ) :
    x = 0 ∧ third δ s t x = 0 ↔ x = 0 ∧ s = t ^ 2 := by
  grind [third]

/-- The determinant with the horizontal strand at the triple is exactly δ.
Thus the fold can coincide with a nontransverse still pair (F l.599–601). -/
theorem third_slope (δ : ℝ) : deriv (third δ 0 0) 0 = δ := by
  change deriv (fun x : ℝ => x ^ 2 + δ * x + 0 ^ 2 - 0) 0 = δ
  simpa [third, Pi.add_def] using (((hasDerivAt_pow 2 (0 : ℝ)).add
    ((hasDerivAt_id (0 : ℝ)).const_mul δ))).deriv

end ExoticS4.Movie.ConfluenceRankGerms
