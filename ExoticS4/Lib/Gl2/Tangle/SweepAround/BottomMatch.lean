/-
The front and back pairs at the bottom of the sweep in matched coordinates (MWW lines 709–739).
-/
module
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.RemovalSign
/-!
# Matching the front and back pairs at the bottom

The two crossings around the closed strand at the bottom of the front sweep and of the back
sweep differ by the two crossing changes. Matching their resolutions flips both crossing bits,
and on the support of the RII removal the matched resolutions give the same resolution of the
standard antiparallel bigon (MWW Lemma 3.11, lines 709–739, PI-001c).
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Diagram MovieTool Vertical
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C B : Type} [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]
  (s : C → Bool) (e : C ≃ B ⊕ Unit) (b : B) (W : Diagram P k B)

/-- The front pair around the closed strand matched with the back pair. -/
def aroundMatch :
    (aroundStack (P := P) (k := k) s e b false W).Match (aroundStack s e b true W) :=
  (stackMatch s (stackMatch s (strandChangeBack _) (besideMatch e (.refl W)))
    (strandChange _)).close _

omit [Fintype B] [DecidableEq B] in
/-- The crossing changes keep the parity of the degree at every crossing: the Koszul signs of the
front and back changes of cuts agree at matched resolutions. -/
theorem aroundMatch_degrees_even
    (i : (aroundStack (P := P) (k := k) s e b false W).complex.X.ι)
    (c : (aroundStack (P := P) (k := k) s e b false W).Crossing) :
    Even ((aroundStack (P := P) (k := k) s e b true W).degrees
        ((aroundMatch s e b W).index i) c -
      (aroundStack (P := P) (k := k) s e b false W).degrees i c) := by
  rcases c with ((u | (c | x)) | v)
  · have h1 : (aroundStack (P := P) (k := k) s e b true W).base (.inl (.inl u)) = -1 := by
      simp [aroundStack, Diagram.base, strandCrossing, Vertical.stack, beside,
        Diagram.compose]
    have h2 : (aroundStack (P := P) (k := k) s e b false W).base (.inl (.inl u)) = 0 := by
      simp [aroundStack, Diagram.base, strandCrossing, Vertical.stack, beside,
        Diagram.compose]
    have h3 : (aroundStack (P := P) (k := k) s e b true W).bits ((aroundMatch s e b W).index i)
        (.inl (.inl u)) = !(aroundStack (P := P) (k := k) s e b false W).bits i (.inl (.inl u)) :=
      rfl
    unfold Diagram.degrees
    erw [h1, h2, h3]; rw [Int.even_iff]
    cases (aroundStack (P := P) (k := k) s e b false W).bits i (.inl (.inl u)) <;> rfl
  · have h1 : (aroundStack (P := P) (k := k) s e b true W).base (.inl (.inr (.inl c))) =
        (aroundStack (P := P) (k := k) s e b false W).base (.inl (.inr (.inl c))) := rfl
    have h3 : (aroundStack (P := P) (k := k) s e b true W).bits ((aroundMatch s e b W).index i)
        (.inl (.inr (.inl c))) =
          (aroundStack (P := P) (k := k) s e b false W).bits i (.inl (.inr (.inl c))) := rfl
    unfold Diagram.degrees
    erw [h1, h3, sub_self]
    exact ⟨0, rfl⟩
  · exact x.elim
  · have h1 : (aroundStack (P := P) (k := k) s e b true W).base (.inr v) = 0 := by
      simp [aroundStack, Diagram.base, strandCrossing, Vertical.stack, beside,
        Diagram.compose]; rfl
    have h2 : (aroundStack (P := P) (k := k) s e b false W).base (.inr v) = -1 := by
      simp [aroundStack, Diagram.base, strandCrossing, Vertical.stack, beside,
        Diagram.compose]; rfl
    have h3 : (aroundStack (P := P) (k := k) s e b true W).bits ((aroundMatch s e b W).index i)
        (.inr v) = !(aroundStack (P := P) (k := k) s e b false W).bits i (.inr v) := rfl
    unfold Diagram.degrees
    erw [h1, h2, h3]; rw [Int.even_iff]
    cases (aroundStack (P := P) (k := k) s e b false W).bits i (.inr v) <;> rfl

variable {B' : Type} (e' : B ≃ B' ⊕ Unit) (o : Bool) (hc : s (closedStrand e) = !o)
  (hb : s (openStrand e (closedStrand e')) = o)

/-- On the support of the removals, matched front and back resolutions give the same resolution of
the standard bigon. -/
theorem bottomState_match
    (i : (aroundStack (P := P) (k := k) s e (closedStrand e') false W).complex.X.ι)
    (h : (bottomState s e e' o false W hc hb i).1 ≠ (bottomState s e e' o false W hc hb i).2) :
    bottomState s e e' o true W hc hb ((aroundMatch s e (closedStrand e') W).index i) =
      bottomState s e e' o false W hc hb i := by
  rw [bottomState_true, bottomState_false] at *
  revert h
  change (i.2 : Bool) ≠ i.1.1 → ((!i.1.1 : Bool), (!i.2 : Bool)) = (i.2, i.1.1)
  generalize (i.2 : Bool) = l
  generalize (i.1.1 : Bool) = u
  cases l <;> cases u <;> simp

end ExoticS4.Gl2.Tangle.SweepAround
