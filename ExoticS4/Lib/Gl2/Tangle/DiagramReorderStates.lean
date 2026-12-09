/- States under a reordering of the crossings (F l.1281–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.DiagramReorder
public import ExoticS4.Lib.Gl2.Tangle.Movie.StateMap

/-!
# States under a reordering

At a resolution in which every crossing has degree zero the Koszul sign of a reordering is one.
There the isomorphism sends each state to one state, with coefficient one.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.Diagram.Reordering
open CategoryTheory

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C : Type} {D E : Diagram P k C} (ρ : D.Reordering E)

/-- The sign is one when all crossings have degree zero. -/
theorem sign_eq_one {i : D.complex.X.ι} (h : ∀ c, D.degrees i c = 0) :
    ρ.sign (ρ.vertex i) = 1 := by
  unfold sign Koszul.reorderSign
  refine Finset.prod_eq_one fun x _ => Finset.prod_eq_one fun y _ => ?_
  dsimp only
  rw [ρ.degrees_vertex, ρ.degrees_vertex, h, h, mul_zero, Int.negOnePow_zero, ite_self]

/-- A reordering sends states to states at a resolution with all crossings in degree zero. -/
theorem matches_iso [Nontrivial R] {i : D.complex.X.ι} (h : ∀ c, D.degrees i c = 0) :
    Matches ρ.iso i (ρ.vertex i) :=
  (Matches.recut ρ.recut i).trans (.changeSigns _ _ _ (ρ.sign_eq_one h))

end ExoticS4.Gl2.Tangle.Diagram.Reordering
