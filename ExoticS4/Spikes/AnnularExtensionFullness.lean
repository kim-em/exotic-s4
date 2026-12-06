module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Degree-zero simple tests do not detect fullness on extensions

Forgetting the action of the dual numbers on a length-two Jordan block
preserves its underlying short exact sequence. It is full on the trivial
simple, but the projection onto the included vector line has no lift as an
endomorphism of the block (X 4214–4222).
-/

public section

namespace ExoticS4.Annular.ExtensionFullness

/-- Linear endomorphisms of the two-dimensional extension in the displayed basis. -/
abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℚ

/-- The square-zero action sends the quotient basis vector to the included one. -/
def jordan : Mat₂ := !![0, 1; 0, 0]

/-- Linear projection onto the included copy of the trivial simple. -/
def project : Mat₂ := !![1, 0; 0, 0]

/-- All linear maps of the trivial simple intertwine its zero action. -/
theorem simple_full (f : Matrix (Fin 1) (Fin 1) ℚ) : Commute f 0 := Commute.zero_right f

/-- The invariant line and quotient carry zero action. The off-diagonal
map survives on the length-two object. -/
theorem jordan_block :
    jordan * jordan = 0 ∧ jordan * project = 0 ∧ project * jordan = jordan ∧ jordan ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals first
    | ext i j; fin_cases i <;> fin_cases j <;> norm_num [jordan, project, Matrix.mul_apply,
        Fin.sum_univ_succ]
    | intro h; have e := congrFun (congrFun h 0) 1; norm_num [jordan] at e

/-- No endomorphism commuting with the dual-number action realizes this
vector-space arrow between two copies of the filtered object. -/
theorem projection_has_no_lift : ¬ ∃ f : Mat₂, Commute f jordan ∧ f = project := by
  rintro ⟨_, h, rfl⟩
  exact jordan_block.2.2.2 (jordan_block.2.2.1.symm.trans (h.eq.trans jordan_block.2.1))

end ExoticS4.Annular.ExtensionFullness
