/- Three neighbouring crossings beside parallel strands. -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10Disk
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM5Certificate
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.Beside

/-!
# Three neighbouring crossings

An RIII move of the sweep (MWW (3.1)) involves two external crossings and one internal crossing.
Beside the other strands, these three crossings form a signed RIII word. The change of cuts has the
same entries at matched resolutions of the front and back diagrams.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv MovieTool Vertical ReidemeisterThree
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C S : Type} [Fintype S] [DecidableEq S]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- A signed RIII word as a stack of three crossings. -/
theorem signedWord_eq (w p q r : Bool) : signedWord (P := P) (k := k) w p q r =
    Vertical.stack Movie.MM10.localTop (Vertical.stack Movie.MM10.localTop
      (Movie.MM6.braidCrossing w p) (Movie.MM6.braidCrossing (!w) q))
        (Movie.MM6.braidCrossing w r) := by
  rw [← Movie.MM10.local_stack, ← Movie.MM10.local_stack]
  cases w <;> rfl

/-- The two signs of a crossing have the same resolutions, in the opposite order. -/
def crossingChange (w p : Bool) : (Movie.MM6.braidCrossing (P := P) (k := k) w p).Match
    (Movie.MM6.braidCrossing w !p) :=
  match w, p with
  | true, true => ⟨Equiv.boolNot, fun i => match i with
    | false => ⟨Equiv.refl (Fin 3), fun (x : Fin 3) => by fin_cases x <;> rfl, fun _ => rfl⟩
    | true => ⟨Equiv.refl (Fin 3), fun (x : Fin 3) => by fin_cases x <;> rfl, fun _ => rfl⟩⟩
  | true, false => ⟨Equiv.boolNot, fun i => match i with
    | false => ⟨Equiv.refl (Fin 3), fun (x : Fin 3) => by fin_cases x <;> rfl, fun _ => rfl⟩
    | true => ⟨Equiv.refl (Fin 3), fun (x : Fin 3) => by fin_cases x <;> rfl, fun _ => rfl⟩⟩
  | false, true => ⟨Equiv.boolNot, fun i => match i with
    | false => ⟨Equiv.refl (Fin 3), fun (x : Fin 3) => by fin_cases x <;> rfl, fun _ => rfl⟩
    | true => ⟨Equiv.refl (Fin 3), fun (x : Fin 3) => by fin_cases x <;> rfl, fun _ => rfl⟩⟩
  | false, false => ⟨Equiv.boolNot, fun i => match i with
    | false => ⟨Equiv.refl (Fin 3), fun (x : Fin 3) => by fin_cases x <;> rfl, fun _ => rfl⟩
    | true => ⟨Equiv.refl (Fin 3), fun (x : Fin 3) => by fin_cases x <;> rfl, fun _ => rfl⟩⟩

theorem crossingChange_sameParity (w p : Bool) :
    (crossingChange (P := P) (k := k) w p).SameParity := by
  cases w <;> cases p <;> intro i <;> cases i <;> rfl

section Stack
variable {B : Type} (e : C ≃ B ⊕ S) (q : B → Bool) (t : S → Bool)

/-- Three diagrams beside the same parallel strands can be stacked before the strands are added. -/
def besideStackThree (A₁ A₂ A₃ : Diagram P k B) :
    (Vertical.stack (Sum.elim q t ∘ e) (Vertical.stack (Sum.elim q t ∘ e) (beside e A₁)
      (beside e A₂)) (beside e A₃)).complex ≅
      (beside e (Vertical.stack q (Vertical.stack q A₁ A₂) A₃)).complex :=
  (DiagramContext.close (boundary (Sum.elim q t ∘ e)) (.reglue (sumComm C C)
    (.left .hole (beside e A₃)))).mapIso (X := Vertical.stack (Sum.elim q t ∘ e) (beside e A₁)
      (beside e A₂)) (Y := beside e (Vertical.stack q A₁ A₂)) (besideStack e q t A₁ A₂) ≪≫
    besideStack e q t (Vertical.stack q A₁ A₂) A₃

/-- Stacking three diagrams beside parallel strands has the same entries at matched resolutions. -/
theorem besideStackThree_sameEntries {A₁ A₂ A₃ A₁' A₂' A₃' : Diagram P k B} (a₁ : A₁.Match A₁')
    (a₂ : A₂.Match A₂') (a₃ : A₃.Match A₃') (h₂ : a₂.SameParity) (h₃ : a₃.SameParity) :
    SameEntries (stackMatch (Sum.elim q t ∘ e) (stackMatch (Sum.elim q t ∘ e) (besideMatch e a₁)
        (besideMatch e a₂)) (besideMatch e a₃))
      (besideMatch e (stackMatch q (stackMatch q a₁ a₂) a₃))
      (besideStackThree e q t A₁ A₂ A₃).hom.f (besideStackThree e q t A₁' A₂' A₃').hom.f :=
  ((besideStack_sameEntries e q t a₁ a₂ h₂).map (.close (boundary (Sum.elim q t ∘ e))
    (.reglue (sumComm C C) (.left .hole (besideMatch e a₃))))).comp
      (besideStack_sameEntries e q t (stackMatch q a₁ a₂) a₃ h₃)

end Stack

end ExoticS4.Gl2.Tangle.SweepAround
