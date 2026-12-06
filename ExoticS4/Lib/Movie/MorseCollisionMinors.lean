module

public import ExoticS4.Lib.Movie.FlagReducedJets
public import TauCeti.Analysis.Calculus.SecondDerivative
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

/-!
# Independent minors at horizontal and height-critical branches

F l.587–601. All examples use a lift which retains the indicated source
coordinates, so they are germs of embeddings. The zero set of the resolved
secant and the first-order Whitney test carry different information.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.MorseCollision

open Filter Function Matrix TauCeti
open scoped ContDiff Topology

/-- For the lift `(v², Y, t, v)` the two sources of a genuine projected
secant have opposite depths. The reduced height is `q = ξ² - sξ`, for
every δ ≥ 0, including δ = 0 (F l.599–601, MM7). -/
def branchLateral (δ s t v : ℝ) : ℝ :=
  let ξ := v ^ 2
  let d := t - (ξ ^ 2 - s * ξ)
  v * (d ^ 3 + δ * d)

/-- Exact zero set of the physical MM7 secant. -/
theorem branchLateral_secant {δ s t v : ℝ} (hδ : 0 ≤ δ) (hv : v ≠ 0) :
    branchLateral δ s t v = branchLateral δ s t (-v) ↔ t = (v ^ 2) ^ 2 - s * v ^ 2 :=
  let d := t - ((v ^ 2) ^ 2 - s * v ^ 2)
  have he : branchLateral δ s t v - branchLateral δ s t (-v) = 2 * v * d * (d ^ 2 + δ) := by
    simp only [branchLateral, even_two.neg_pow]; dsimp [d]; ring
  ⟨fun h =>
    have hz : 2 * v * d * (d ^ 2 + δ) = 0 := he.symm.trans (sub_eq_zero.mpr h)
    sub_eq_zero.mp (show d = 0 from by_contra fun hn =>
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hv) hn)
        (ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hn) hδ))) hz),
    fun h => sub_eq_zero.mp (he.trans (by simp [d, h]))⟩

/-- On the diagonal at s=0 the raw second Whitney row has height
derivative δ. The other projection minor is `2v` (F l.599–601, MM7). -/
theorem branchLateral_whitney (δ : ℝ) :
    deriv (fun t => deriv (branchLateral δ 0 t) 0) 0 = δ :=
  let B (t v : ℝ) := let d := t - ((v ^ 2) ^ 2 - 0 * v ^ 2); d ^ 3 + δ * d
  have eqn (t : ℝ) : deriv (branchLateral δ 0 t) 0 = t ^ 3 + δ * t :=
    have hb : DifferentiableAt ℝ (B t) 0 := by dsimp [B]; fun_prop
    by
      change deriv (fun v : ℝ => v * B t v) 0 = _
      simpa [B, Pi.mul_def] using ((hasDerivAt_id (0 : ℝ)).mul hb.hasDerivAt).deriv
  by simpa only [funext eqn] using (show deriv (fun t : ℝ => t ^ 3 + δ * t) 0 = δ from by
    simpa [Pi.add_def] using
      ((hasDerivAt_pow 3 (0 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).const_mul δ)).deriv)

/-- The passage determinant on a centered branch factors into the unfolding
speed and the fixed-time Whitney determinant. Rows are the derivatives of
`Y_v, h_x, h_v` in `(s,x,v)`. Both kernel derivatives vanish identically
on the centered branch, so the first and last time entries are zero
(F l.599–601, MM12/13). -/
theorem centeredBranch_rank (a b c d e f g : ℝ) :
    Surjective (!![0,a,b; c,d,e; 0,f,g] : Matrix (Fin 3) (Fin 3) ℝ).mulVec ↔
      c ≠ 0 ∧ a * g - b * f ≠ 0 :=
  have det : (!![0,a,b; c,d,e; 0,f,g] : Matrix (Fin 3) (Fin 3) ℝ).det =
      -c * (a * g - b * f) := by simp [Matrix.det_fin_three]; ring
  by simp [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, det]

/-- The actual inward double height at a Morse branch comes from the source
Hessian on the velocity of one signed sheet. A non-null kernel therefore
also prevents an R2 from colliding at this boundary (F l.599–601, MM12/13). -/
theorem inward_height_of_critical_branch {H : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {r : ℝ → ℝ}
    (hH : ContDiffAt ℝ 2 H (γ 0)) (hγ : ContDiffAt ℝ 2 γ 0) (hr : ContDiffAt ℝ ∞ r 0)
    (hcrit : fderiv ℝ H (γ 0) = 0) (he : H ∘ γ =ᶠ[𝓝 0] fun v => r (v ^ 2)) :
    2 * deriv r 0 = fderiv ℝ (fderiv ℝ H) (γ 0) (deriv γ 0) (deriv γ 0) :=
  (iteratedDeriv_two_comp_sq_zero hr).symm.trans ((he.iteratedDeriv_eq 2).symm.trans
    (by simpa [hcrit] using iteratedDeriv_two_comp hH hγ))

/-- The lift `(x,v²,h,v)` has fixed-slice branch at `x=v=0`. The parameter δ
controls the depth Hessian of a nondegenerate saddle (F l.599–601, MM13). -/
def saddleHeight (δ s x v : ℝ) : ℝ := x * (v + s) + δ * v ^ 2

private theorem saddle_x (δ s x v : ℝ) :
    deriv (fun y => saddleHeight δ s y v) x = v + s := by
  simp [saddleHeight]

private theorem saddle_v (δ s x v : ℝ) :
    deriv (saddleHeight δ s x) v = x + 2 * δ * v := by
  change deriv (fun r => x * (r + s) + δ * r ^ 2) v = _
  simpa [Pi.add_def, mul_assoc, mul_comm, mul_left_comm] using
    ((((hasDerivAt_id v).add_const s).const_mul x).add ((hasDerivAt_pow 2 v).const_mul δ)).deriv

/-- The branch test uses the raw derivatives of `v²` and `h` at fixed x.
The simultaneous zero stays at the origin for every s and δ. -/
theorem saddle_branch_iff (δ s x v : ℝ) :
    deriv (fun r : ℝ => r ^ 2) v = 0 ∧ deriv (saddleHeight δ s x) v = 0 ↔ x = 0 ∧ v = 0 := by
  rw [(hasDerivAt_pow 2 v).deriv, saddle_v]; constructor <;> rintro ⟨h, k⟩ <;> constructor <;> grind

/-- The saddle crosses the Whitney branch for every δ. Its height agrees
identically with the branch height when the depth Hessian vanishes. -/
theorem saddle_critical_gap (δ s x v : ℝ) :
    (deriv (fun y => saddleHeight δ s y v) x = 0 ∧ deriv (saddleHeight δ s x) v = 0 ↔
      x = 2 * δ * s ∧ v = -s) ∧
    saddleHeight δ s (2 * δ * s) (-s) - saddleHeight δ s 0 0 = δ * s ^ 2 := by
  rw [saddle_x, saddle_v]
  exact ⟨⟨fun ⟨h,k⟩ => by
    obtain rfl : v = -s := eq_neg_of_add_eq_zero_left h
    exact ⟨by linarith, rfl⟩,
    fun ⟨hx,hv⟩ => by rw [hx, hv]; constructor <;> ring⟩, by dsimp [saddleHeight]; ring⟩

end ExoticS4.Movie.MorseCollision
