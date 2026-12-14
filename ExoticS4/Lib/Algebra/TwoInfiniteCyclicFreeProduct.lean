module

public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic

import Mathlib.Tactic.FinCases

/-! # The free product of two infinite cyclic groups -/

@[expose] public section

open scoped Monoid.Coprod

namespace ExoticS4

/-- The free product of two infinite cyclic groups is free on their two positive
generators, as used in the Seifert–van Kampen calculations for X, lines 720–721
and 947–955. -/
def twoInfiniteCyclicFreeProductEquiv :
    (Multiplicative ℤ ∗ Multiplicative ℤ) ≃* FreeGroup (Fin 2) :=
  MonoidHom.toMulEquiv
    (Monoid.Coprod.lift (zpowersHom _ (FreeGroup.of 0)) (zpowersHom _ (FreeGroup.of 1)))
    (FreeGroup.lift (fun i : Fin 2 ↦ if i = 0 then Monoid.Coprod.inl (Multiplicative.ofAdd 1)
      else Monoid.Coprod.inr (Multiplicative.ofAdd 1)))
    (Monoid.Coprod.hom_ext (MonoidHom.ext_mint (by simp)) (MonoidHom.ext_mint (by simp)))
    (FreeGroup.ext_hom _ _ fun i ↦ by fin_cases i <;> simp)

/-- The positive generator in the first infinite cyclic group maps to the first
free generator (X, lines 720–721 and 947–955). -/
@[simp] theorem twoInfiniteCyclicFreeProductEquiv_inl :
    twoInfiniteCyclicFreeProductEquiv (Monoid.Coprod.inl (Multiplicative.ofAdd 1)) =
      FreeGroup.of 0 := by
  simp [twoInfiniteCyclicFreeProductEquiv]

/-- The positive generator in the second infinite cyclic group maps to the second
free generator (X, lines 720–721 and 947–955). -/
@[simp] theorem twoInfiniteCyclicFreeProductEquiv_inr :
    twoInfiniteCyclicFreeProductEquiv (Monoid.Coprod.inr (Multiplicative.ofAdd 1)) =
      FreeGroup.of 1 := by
  simp [twoInfiniteCyclicFreeProductEquiv]

end ExoticS4
