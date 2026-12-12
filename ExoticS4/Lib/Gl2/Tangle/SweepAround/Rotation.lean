/- Rotating a closed stack (MWW (3.1), lines 410–441). -/
module

public import ExoticS4.Lib.Gl2.Tangle.DiagramReorder
public import ExoticS4.Lib.Gl2.Tangle.Movie.VerticalStack

/-!
# Rotating a closed stack

Once the cuts of a stack are closed, the upper and lower diagrams can be exchanged: each cut joins
the end of an arc of one diagram to the start of an arc of the other, in both orders. The cuts
which stay open change sides (`rotateReordering`). In the closed diagram (3.1) this moves the
bottom of the braid past its top.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv Diagram Vertical

variable {C : Type} [Fintype C] [DecidableEq C]

section Web

variable {E F : Type} (s t : C → Bool) (W : Web C E) (V : Web C F)

omit [DecidableEq C] in
/-- Exchanging the two webs of a stack commutes with the successors. -/
theorem web_next_comm (x : E ⊕ F) :
    (Vertical.web t V W).next (sumComm E F x) = sumComm E F ((Vertical.web s W V).next x) := by
  rcases x with a | a
  · by_cases ha : a ∈ Set.range W.out
    · obtain ⟨c, rfl⟩ := ha
      rw [Vertical.web_next_upper]
      exact Vertical.web_next_lower t V W c
    · rw [Vertical.web_next_inl s W V a ha]
      exact Vertical.web_next_inr t V W a ha
  · by_cases ha : a ∈ Set.range V.out
    · obtain ⟨c, rfl⟩ := ha
      rw [Vertical.web_next_lower]
      exact Vertical.web_next_upper t V W c
    · rw [Vertical.web_next_inr s W V a ha]
      exact Vertical.web_next_inl t V W a ha

variable {s t}

omit [Fintype C] [DecidableEq C] in
/-- A cut on opposite sides of the two stacks ends at the same arc. -/
theorem web_out_comm {c : C} (h : t c = !s c) :
    (Vertical.web t V W).out c = sumComm E F ((Vertical.web s W V).out c) := by
  cases hs : s c
  · rw [hs] at h
    rw [Vertical.web_out_top t V W h, Vertical.web_out_bottom s W V (by simp [hs])]
    rfl
  · rw [hs] at h
    rw [Vertical.web_out_bottom t V W (by simp [h]), Vertical.web_out_top s W V hs]
    rfl

end Web

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {B : Type} (s t : C → Bool) (f : B ↪ C) (A D : Diagram P k C)

/-- A closed stack is the closed stack in the other order, with the cuts which stay open on the
other side. -/
def rotateReordering (h : ∀ b, t (f b) = !s (f b)) :
    (Diagram.close f (stack s A D)).Reordering (Diagram.close f (stack t D A)) where
  left := .refl _
  right := .refl _
  arc := sumComm A.smoothing.E D.smoothing.E
  smoothing := (relabel_eq_iff _).mpr ⟨web_next_comm s t A.smoothing.web D.smoothing.web,
    fun b => web_out_comm A.smoothing.web D.smoothing.web (h b),
    show A.smoothing.shift + D.smoothing.shift = D.smoothing.shift + A.smoothing.shift from
      add_comm _ _⟩
  crossing := sumComm A.Crossing D.Crossing
  pair := by
    rintro (c | c)
    · exact Sym2.eq_swap.symm.trans Sym2.eq_swap
    · exact Sym2.eq_swap.symm.trans Sym2.eq_swap
  base := by
    rintro (c | c) <;> rfl

omit [DecidableEq C] in
/-- Rotating keeps the smoothing at every crossing. -/
theorem rotateReordering_vertex (h : ∀ b, t (f b) = !s (f b))
    (i : (Diagram.close f (stack s A D)).complex.X.ι) :
    (rotateReordering s t f A D h).vertex i = (i.2, i.1) := by
  apply (Diagram.close f (stack t D A)).bits.injective
  funext c
  rcases c with c | c
  · exact ((rotateReordering s t f A D h).bits_vertex i (.inr c)).trans rfl
  · exact ((rotateReordering s t f A D h).bits_vertex i (.inl c)).trans rfl

end ExoticS4.Gl2.Tangle.SweepAround
