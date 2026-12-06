module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Constant-determinant arc matrices

The group of points of the arc group `J^g` in X §7 consists of invertible
two-by-two power series matrices whose determinant is a constant unit.
-/

@[expose] public section

noncomputable section

open Matrix PowerSeries

namespace ExoticS4.ArcGroup

/-- `J^g(A) = {g ∈ GL₂(A⟦X⟧) : det g ∈ Aˣ}` (X line 3884): the invertible matrices of arcs whose
determinant is a constant unit. -/
def constDetSubgroup (A : Type*) [CommRing A] : Subgroup (GL (Fin 2) A⟦X⟧) :=
  (Units.map (C : A →+* A⟦X⟧).toMonoidHom).range.comap GeneralLinearGroup.det

lemma mem_constDetSubgroup {A : Type*} [CommRing A] {g : GL (Fin 2) A⟦X⟧} :
    g ∈ constDetSubgroup A ↔ ∃ a : Aˣ, C (a : A) = (g : Matrix (Fin 2) (Fin 2) A⟦X⟧).det := by
  simp [constDetSubgroup, Units.ext_iff]

end ExoticS4.ArcGroup
