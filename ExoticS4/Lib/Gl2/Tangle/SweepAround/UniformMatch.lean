/- Matches of diagrams which do not depend on the resolution. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.SweepWord

/-!
# Uniform matches

A match of diagrams is uniform if its bijections of arcs come from one bijection of the arcs of the
smoothings. The matches of the front and back diagrams of a word of the sweep are uniform.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle
open Equiv Vertical SweepAround
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C D : Type}

namespace Diagram.Match

/-- The bijections of arcs of a match come from the bijection `α` of the arcs of the
smoothings. -/
def Uniform {X Y : Diagram P k C} (m : X.Match Y) (α : X.smoothing.E ≃ Y.smoothing.E) : Prop :=
  ∀ i x, Y.arcs (m.index i) ((m.web i).arc x) = α (X.arcs i x)

/-- The bijections of arcs of a uniform match, in the arcs of the smoothings. -/
theorem Uniform.arc_symm {X Y : Diagram P k C} {m : X.Match Y} {α : X.smoothing.E ≃ Y.smoothing.E}
    (h : m.Uniform α) (i : X.complex.X.ι) (y : X.smoothing.E) :
    (m.web i).arc ((X.arcs i).symm y) = (Y.arcs (m.index i)).symm (α y) := by
  apply (Y.arcs (m.index i)).injective
  rw [h i, apply_symm_apply, apply_symm_apply]

theorem uniform_refl (X : Diagram P k C) : (Match.refl X).Uniform (Equiv.refl _) :=
  fun _ _ => rfl

theorem Uniform.tensor {X Y : Diagram P k C} {X' Y' : Diagram P k D} {m : X.Match Y}
    {m' : X'.Match Y'} {α : X.smoothing.E ≃ Y.smoothing.E} {α' : X'.smoothing.E ≃ Y'.smoothing.E}
    (h : m.Uniform α) (h' : m'.Uniform α') : (m.tensor m').Uniform (sumCongr α α') := by
  rintro i (x | x)
  · exact congrArg Sum.inl (h i.1 x)
  · exact congrArg Sum.inr (h' i.2 x)

theorem Uniform.reglue {X Y : Diagram P k C} {m : X.Match Y} {α : X.smoothing.E ≃ Y.smoothing.E}
    (h : m.Uniform α) (θ : Perm C) : (m.reglue θ).Uniform α := h

theorem Uniform.close {X Y : Diagram P k C} {m : X.Match Y} {α : X.smoothing.E ≃ Y.smoothing.E}
    (h : m.Uniform α) (f : D ↪ C) : (m.close f).Uniform α := h

end Diagram.Match

namespace SweepAround
variable [Fintype C] [DecidableEq C] (s : C → Bool)
open Diagram.Match

theorem uniform_strandChange {a b : C} (h : a ≠ b) :
    (strandChange (P := P) (k := k) h).Uniform (Equiv.refl C) := by
  rintro (_ | _) _ <;> rfl

/-- The arcs of the smoothings of the front and back diagrams of a crossing. -/
def SweepLetter.arcs (x : SweepLetter C) :
    (x.front (P := P) (k := k)).smoothing.E ≃ (x.back (P := P) (k := k)).smoothing.E :=
  match x with
  | ⟨_, _, _, .external _⟩ => Equiv.refl C
  | ⟨_, _, _, .internal _⟩ => Equiv.refl _

theorem SweepLetter.uniform_change (x : SweepLetter C) :
    (x.change (P := P) (k := k)).Uniform x.arcs := by
  obtain ⟨_, _, h, _ | _⟩ := x
  · exact uniform_strandChange h
  · exact uniform_refl _

omit [Fintype C] [DecidableEq C] in
theorem uniform_stackMatch {X X' Y Y' : Diagram P k C} {m : X.Match X'} {l : Y.Match Y'}
    {α : X.smoothing.E ≃ X'.smoothing.E} {β : Y.smoothing.E ≃ Y'.smoothing.E}
    (hm : m.Uniform α) (hl : l.Uniform β) : (stackMatch s m l).Uniform (sumCongr α β) :=
  ((hm.tensor hl).reglue _).close _

/-- The arcs of the smoothings of the front and back diagrams of a word. -/
def wordArcs : (w : List (SweepLetter C)) →
    (frontWord (P := P) (k := k) s w).smoothing.E ≃ (backWord (P := P) (k := k) s w).smoothing.E
  | [] => Equiv.refl _
  | x :: w => sumCongr x.arcs (wordArcs w)

theorem uniform_wordMatch : (w : List (SweepLetter C)) →
    (wordMatch (P := P) (k := k) s w).Uniform (wordArcs s w)
  | [] => uniform_refl _
  | x :: w => uniform_stackMatch s x.uniform_change (uniform_wordMatch w)

end SweepAround
end ExoticS4.Gl2.Tangle
