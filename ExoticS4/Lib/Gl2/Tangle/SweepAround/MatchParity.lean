/- The parity of the homological degree at matched resolutions. -/
module

public import ExoticS4.Lib.Gl2.Tangle.MirrorMatch
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.RecutMatch

/-!
# The parity of the homological degree at matched resolutions

Corresponding resolutions of the front and back diagrams have opposite external degrees (MWW lines
490–495). Their homological degrees have the same parity, so the Koszul signs of both diagrams
agree.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle
open CategoryTheory Equiv

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C C' : Type}

namespace Diagram.Match.SameParity

theorem refl (D : Diagram P k C) : (Diagram.Match.refl D).SameParity := fun _ => rfl

/-- The parities of diagrams side by side add. -/
theorem tensor {D D' : Diagram P k C} {E E' : Diagram P k C'} {m : D.Match D'} {l : E.Match E'}
    (hm : m.SameParity) (hl : l.SameParity) : (m.tensor l).SameParity := fun i => by
  change (D'.complex.deg (m.index i.1) + E'.complex.deg (l.index i.2)).negOnePow =
    (D.complex.deg i.1 + E.complex.deg i.2).negOnePow
  rw [Int.negOnePow_add, Int.negOnePow_add, hm, hl]

theorem reglue {D D' : Diagram P k C} {m : D.Match D'} (h : m.SameParity) (θ : Perm C) :
    (m.reglue θ).SameParity := fun i => h i

theorem close {D D' : Diagram P k C} {m : D.Match D'} (h : m.SameParity) (f : C' ↪ C) :
    (m.close f).SameParity := fun i => h i

/-- Stacks of diagrams keep the parity. -/
theorem stack (s : C → Bool) {D D' E E' : Diagram P k C} {m : D.Match D'} {l : E.Match E'}
    (hm : m.SameParity) (hl : l.SameParity) : (Vertical.stackMatch s m l).SameParity :=
  ((hm.tensor hl).reglue _).close _

/-- The mirror image has the opposite degrees. -/
theorem mirror {C : Type} : (D : Diagram P k C) → D.mirrorMatch.SameParity
  | .flat _ => fun _ => rfl
  | .positive _ _ _ _ => fun i => by cases i <;> rfl
  | .negative _ _ _ _ => fun i => by cases i <;> rfl
  | .tensor D E => fun i => ((mirror D).tensor (mirror E)) i
  | .reglue θ D => fun i => ((mirror D).reglue θ) i
  | .close f D => fun i => ((mirror D).close f) i

end Diagram.Match.SameParity

/-- Words with the same crossings and any signs have degrees of the same parity. -/
theorem ReidemeisterThree.signedWordMatch_sameParity (w p q r p' q' r' : Bool) :
    (signedWordMatch (P := P) (k := k) w p q r p' q' r').SameParity := by
  intro i
  obtain ⟨x, rfl⟩ := (sweepResolutionEquiv w p q r).surjective i
  have e : (signedWordMatch (P := P) (k := k) w p q r p' q' r').index
      (sweepResolutionEquiv w p q r x) = sweepResolutionIndex w p' q' r' x :=
    congrArg (sweepResolutionEquiv w p' q' r') ((sweepResolutionEquiv w p q r).symm_apply_apply x)
  have key (p q r : Bool) : ((signedWord (P := P) (k := k) w p q r).complex.deg
      (sweepResolutionIndex w p q r x)).negOnePow =
        ((signedWord (P := P) (k := k) w true true true).complex.deg
          (sweepResolutionIndex w true true true x)).negOnePow := by
    obtain ⟨⟨a, b⟩, c⟩ := x
    cases w <;> cases p <;> cases q <;> cases r <;> cases a <;> cases b <;> cases c <;> rfl
  rw [e]
  exact (key p' q' r').trans (key p q r).symm

end ExoticS4.Gl2.Tangle
