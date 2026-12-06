module

public import ExoticS4.Lib.Movie.FlagGeneric
public import ExoticS4.Lib.Movie.ExceptionalTriple
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Regression for the MM6 passage test

Freeze the vertical third strand of the three distinct-depth sheets in
`ExceptionalTriple.atTangency` at lateral coordinate zero. Every time slice
then has the triple at the Morse double critical point. F l.578–601 use
generic one-parameter changes, for which this persistent incidence is inadmissible.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ExceptionalTriple

open FlagConfiguration

/-- In the frozen family the old triple-on-R2 tests hold at every time,
while the slope along that triple has zero derivative (F l.578–601). -/
theorem frozen_atTangency :
    (∀ s : ℝ, Concurrent (fun _ => atTangency 0) s 0 (0, 0)) ∧
      ((0 : ℝ) ^ 2 + 0 = 0 ∧ ExceptionalQuadruple.planarDet (1, 0) (1, 2 * 0) = 0) ∧
      IsMorseDoubleHeight (fun z => -z.2 ^ 2) ∧
      ¬CrossesDoubleExtremum (fun z => -z.2 ^ 2) (fun _ => 0) :=
  ⟨fun _ => (atTangency_concurrent_iff 0 0 (0, 0)).2 (by simp),
    (atTangency_pair_iff 0 0).2 ⟨rfl, rfl⟩,
    by norm_num [IsMorseDoubleHeight, iteratedDeriv_neg, iteratedDeriv_fun_pow_zero,
      deriv.fun_neg, deriv_pow_field],
    by simp [CrossesDoubleExtremum]⟩

/-- The moving reference strand has lateral coordinate `s` and passes the
strengthened derivative test (F l.578–601). -/
theorem moving_atTangency_passage :
    CrossesDoubleExtremum (fun z => -z.2 ^ 2) id := by
  norm_num [CrossesDoubleExtremum, deriv.fun_neg, deriv_pow_field, deriv_const_mul_field']

end ExoticS4.Movie.ExceptionalTriple
