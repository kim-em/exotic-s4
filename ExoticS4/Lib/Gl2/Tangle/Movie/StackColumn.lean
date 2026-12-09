/- Unit columns of the recuts for stacking (F l.1212–1232). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.UnitColumn
import all ExoticS4.Lib.Gl2.Tangle.Movie.StackAssoc
import all ExoticS4.Lib.Gl2.Tangle.Movie.StackUnit

/-!
# Unit columns of associativity and of the unit

The recuts which reassociate a stack and which add parallel strands only copy colours, so they
have unit columns at colourings which are constant along the strands.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.UnitColumn
open CategoryTheory MovieTool ReidemeisterThree

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Reassociating a stack has a unit column at every admissible state. -/
theorem assoc (A B C : Diagram P k (Fin 3)) (a : A.complex.X.ι) (b : B.complex.X.ι)
    (c : C.complex.X.ι) (α : (A.complex.X.X a).E → Bool) (β : (B.complex.X.X b).E → Bool)
    (γ : (C.complex.X.X c).E → Bool)
    (h : (stackWeb (stackWeb (A.complex.X.X a).web (B.complex.X.X b).web)
      (C.complex.X.X c).web).Adm (Sum.elim (Sum.elim α β) γ)) :
    UnitColumn (stackAssoc A B C).iso.hom ((a, b), c) (Sum.elim (Sum.elim α β) γ) (a, (b, c))
      (Sum.elim α (Sum.elim β γ)) := by
  have hl : Sum.elim α (Sum.elim β γ) ∘ Equiv.sumAssoc _ _ _ = Sum.elim (Sum.elim α β) γ := by
    funext x
    rcases x with (x | x) | x <;> rfl
  have hv := fun υ => stackAssocTerm_val (A.complex.X.X a) (B.complex.X.X b) (C.complex.X.X c) υ
    (Sum.elim α (Sum.elim β γ))
  refine recut (stackAssoc A B C) ((a, b), c) ((hv _).trans (Web.chi_pos ⟨h, hl⟩)) fun υ hn => ?_
  by_contra h₀
  exact hn ((hv υ).trans (Web.chi_neg fun h' => h₀ (h'.2.symm.trans hl)))

private theorem source_eq (up : Bool) {E : Type} {W : Web (Fin 3) E} {δ : E → Bool}
    {σ : Fin 3 → Bool} (h : Through W δ σ) : δ ∘ unitSource up W = Sum.elim σ δ := by
  funext x
  rcases x with c | x
  · change δ (if (c = 2) = (up = true) then W.next (W.out c) else W.out c) = σ c
    split
    · rw [h.next, h.out]
    · exact h.out c
  · rfl

/-- Adding parallel strands above has a unit column at a colouring constant along strands. -/
theorem unitAbove (D : Diagram P k (Fin 3)) (i : D.complex.X.ι) {δ : (D.complex.X.X i).E → Bool}
    {σ : Fin 3 → Bool} (h : Through (D.complex.X.X i).web δ σ) :
    UnitColumn (stackAbove D).iso.hom i δ ((), i) (Sum.elim σ δ) := by
  have hv := fun υ => aboveTerm_val (D.complex.X.X i) υ (Sum.elim σ δ)
  refine recut (stackAbove D) i ((hv δ).trans (Web.chi_pos ⟨h.adm, (source_eq true h).symm⟩))
    fun υ hn => ?_
  by_contra h₀
  exact hn ((hv υ).trans (Web.chi_neg fun h' =>
    h₀ (funext fun x => (congrFun h'.2 (Sum.inr x)).symm)))

/-- Adding parallel strands below has a unit column at a colouring constant along strands. -/
theorem unitBelow (D : Diagram P k (Fin 3)) (i : D.complex.X.ι) {δ : (D.complex.X.X i).E → Bool}
    {σ : Fin 3 → Bool} (h : Through (D.complex.X.X i).web δ σ) :
    UnitColumn (stackBelow D).iso.hom i δ (i, ()) (Sum.elim δ σ) := by
  have hv := fun υ => belowTerm_val (D.complex.X.X i) υ (Sum.elim δ σ)
  have hs : Sum.elim δ σ =
      δ ∘ unitSource false (D.complex.X.X i).web ∘ (Equiv.sumComm (Fin 3) _).symm := by
    rw [← Function.comp_assoc, source_eq false h]
    funext x
    rcases x with x | x <;> rfl
  refine recut (stackBelow D) i ((hv δ).trans (Web.chi_pos ⟨h.adm, hs⟩)) fun υ hn => ?_
  by_contra h₀
  exact hn ((hv υ).trans (Web.chi_neg fun h' =>
    h₀ (funext fun x => (congrFun h'.2 (Sum.inl x)).symm)))

end ExoticS4.Gl2.Tangle.UnitColumn
