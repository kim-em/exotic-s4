/-
Reduced boundary derivatives at a horizontal branch (F l.599–601; S8 §5.1).
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Boundary height jets in the squared coordinate

The second derivative of the reduced height is the fourth derivative of the
signed height divided by twelve. In time-normalized coordinates this is
the inward derivative of the reduced Jacobian used at MM7.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Filter
open scoped ContDiff Topology

private theorem eventually_deriv_comp_sq {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) :
    deriv (fun u => f (u ^ 2)) =ᶠ[𝓝 0] fun u => (2 * u) * deriv f (u ^ 2) :=
  let hd := (hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)
  let hs : Tendsto (fun u : ℝ => u ^ 2) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun u : ℝ => u ^ 2) := by fun_prop
    simpa using (h.continuousAt (x := (0 : ℝ))).tendsto
  (hs.eventually hd).mono fun u hu => by
    simpa [Function.comp_def, mul_comm] using
      ((hu.differentiableAt (by simp)).hasDerivAt.comp (h := fun u : ℝ => u ^ 2) u
      (hasDerivAt_pow 2 u)).deriv

/-- The signed quadratic height jet is twice the linear reduced jet. -/
theorem iteratedDeriv_two_comp_sq_zero {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) :
    iteratedDeriv 2 (fun u => f (u ^ 2)) 0 = 2 * deriv f 0 := by
  have hs : ContDiffAt ℝ ∞ (fun u : ℝ => u ^ 2) 0 := contDiffAt_id.pow 2
  have hdf : ContDiffAt ℝ ∞ (deriv f) 0 := hf.derivWithin (by simp)
  have hd : DifferentiableAt ℝ (fun u => deriv f (u ^ 2)) 0 :=
    let hdf' : ContDiffAt ℝ ∞ (deriv f) ((0 : ℝ) ^ 2) := by simpa using hdf
    (hdf'.comp (f := fun u : ℝ => u ^ 2) 0 hs).differentiableAt (by simp)
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one,
    (eventually_deriv_comp_sq hf).deriv_eq]
  have hmul := ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul hd.hasDerivAt
  have hpi : (fun u : ℝ => (2 * u) * deriv f (u ^ 2)) =
      (fun u : ℝ => 2 * id u) * (fun u => deriv f (u ^ 2)) := rfl
  simpa only [hpi, id_eq, mul_one, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
    zero_mul, add_zero] using hmul.deriv

/-- Corrected S8 l.136. In a smooth time-normalized chart, if the reduced
height is `f(ξ)` and the signed height is `f(u²)`, then the inward derivative
of the reduced Jacobian is the signed fourth derivative divided by twelve. -/
theorem iteratedDeriv_two_eq_four_comp_sq_div_twelve {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) :
    iteratedDeriv 2 f 0 = iteratedDeriv 4 (fun u => f (u ^ 2)) 0 / 12 := by
  let g := fun u : ℝ => deriv f (u ^ 2)
  have hdf : ContDiffAt ℝ ∞ (deriv f) 0 := hf.derivWithin (by simp)
  have hg : ContDiffAt ℝ ∞ g 0 :=
    let hdf' : ContDiffAt ℝ ∞ (deriv f) ((0 : ℝ) ^ 2) := by simpa using hdf
    hdf'.comp (f := fun u : ℝ => u ^ 2) 0 (contDiffAt_id.pow 2)
  have hprod := iteratedDeriv_fun_mul (n := 3) (x := (0 : ℝ))
    (f := id) (g := fun u => 2 * g u) contDiffAt_id
      (contDiffAt_const.mul (hg.of_le (by simp)))
  rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ' (n := 3),
    (eventually_deriv_comp_sq hf).iteratedDeriv_eq 3]
  have he : (fun u : ℝ => (2 * u) * deriv f (u ^ 2)) = fun u => id u * (2 * g u) :=
    funext fun u => (congrArg (· * deriv f (u ^ 2)) (mul_comm 2 u)).trans (mul_assoc u 2 _)
  rw [he, hprod]
  norm_num [Finset.sum_range_succ, iteratedDeriv_id, iteratedDeriv_const_mul_field]
  rw [iteratedDeriv_two_comp_sq_zero hdf,
    show iteratedDeriv 2 f 0 = deriv (deriv f) 0 from by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]]
  ring

end ExoticS4.Movie
