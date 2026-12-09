/- Changes of cuts in the front and back diagrams which keep the weights. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.SweepWord

/-!
# Changes of cuts which keep the weights

Between the RIII moves the crossings of the sweep are regrouped, and distant crossings are
exchanged. These isomorphisms have the same entries in the front and back diagrams and keep the
weight of each resolution. They compose, have inverses, and can be placed in matched exteriors.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv MovieTool Vertical
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {B C : Type}

/-- Isomorphisms of the front and back diagrams with the same entries, which keep the weights. -/
structure SweepIso {X X' Y Y' : Diagram P k C} (m : X.Match X') (l : Y.Match Y')
    (g : X.complex.X.ι → SweepWeight) (g' : Y.complex.X.ι → SweepWeight) where
  /-- The isomorphism of the front diagrams. -/
  front : X.complex ≅ Y.complex
  /-- The isomorphism of the back diagrams. -/
  back : X'.complex ≅ Y'.complex
  same : SameEntries m l front.hom.f back.hom.f
  keeps : Preserves g g' front.hom.f

namespace SweepIso
variable {X X' Y Y' Z Z' : Diagram P k C} {m : X.Match X'} {l : Y.Match Y'} {q : Z.Match Z'}
  {g : X.complex.X.ι → SweepWeight} {g' : Y.complex.X.ι → SweepWeight}
  {g'' : Z.complex.X.ι → SweepWeight}

/-- Composition. -/
def trans (u : SweepIso m l g g') (v : SweepIso l q g' g'') : SweepIso m q g g'' :=
  ⟨u.front ≪≫ v.front, u.back ≪≫ v.back, u.same.comp v.same, u.keeps.comp v.keeps⟩

/-- The inverse. -/
def symm (u : SweepIso m l g g') : SweepIso l m g' g :=
  ⟨u.front.symm, u.back.symm, u.same.inv, iso_inv_preserves u.keeps⟩

/-- Equal weights. -/
def congr (u : SweepIso m l g g') {a : X.complex.X.ι → SweepWeight}
    {b : Y.complex.X.ι → SweepWeight} (h : ∀ i, a i = g i) (h' : ∀ i, b i = g' i) :
    SweepIso m l a b :=
  ⟨u.front, u.back, u.same, fun i j hn => (h i).trans ((u.keeps i j hn).trans (h' j).symm)⟩

/-- The isomorphisms agree in equal external degree. -/
theorem agreement (u : SweepIso m l g g') :
    SweepAgreement m l u.front.hom u.back.hom g g' := .ofSameEntries u.same u.keeps

/-- The isomorphisms in matched exteriors. -/
def place {X X' Y Y' : Diagram P k B} {m : X.Match X'} {l : Y.Match Y'}
    {g : X.complex.X.ι → SweepWeight} {g' : Y.complex.X.ι → SweepWeight} (u : SweepIso m l g g')
    {K K' : DiagramContext P k B C} (κ : K.Match K') (a : K.SpectatorState → SweepWeight) :
    SweepIso (κ.plug m) (κ.plug l) (SweepAgreement.placedWeight K X a g)
      (SweepAgreement.placedWeight K Y a g') where
  front := K.mapIso u.front
  back := K'.mapIso u.back
  same := SameEntries.map u.same κ
  keeps := fun i j hn => congrArg₂ (· + ·)
    (congrArg a (K.map_preserves_spectator u.front.hom i j hn))
    (preserves_localState u.keeps K i j hn)

/-- Conjugating maps which agree. -/
theorem conj {W W' : Diagram P k C} {n : W.Match W'} {d : W.complex.X.ι → SweepWeight}
    (u : SweepIso m l g g') (v : SweepIso n q d g'') {φ : Y.complex ⟶ Z.complex}
    {ψ : Y'.complex ⟶ Z'.complex} (h : SweepAgreement l q φ ψ g' g'') :
    SweepAgreement m n (u.front.hom ≫ φ ≫ v.front.inv) (u.back.hom ≫ ψ ≫ v.back.inv) g d :=
  SweepAgreement.comp u.agreement (SweepAgreement.comp h v.symm.agreement)

end SweepIso

section Stack
variable (s : C → Bool) {X X' Y Y' Z Z' W W' : Diagram P k C} {m : X.Match X'} {l : Y.Match Y'}
  {q : Z.Match Z'} {n : W.Match W'} {g : X.complex.X.ι → SweepWeight}
  {g' : Y.complex.X.ι → SweepWeight} {d : Z.complex.X.ι → SweepWeight}
  {d' : W.complex.X.ι → SweepWeight}

/-- The weight of a resolution of a stack. -/
def stackWeight (g : X.complex.X.ι → SweepWeight) (d : Z.complex.X.ι → SweepWeight)
    (i : (stack s X Z).complex.X.ι) : SweepWeight := g i.1 + d i.2

/-- Maps of the upper diagram of a stack which agree. -/
theorem SweepAgreement.above {φ : X.complex ⟶ Y.complex} {ψ : X'.complex ⟶ Y'.complex}
    (h : SweepAgreement m l φ ψ g g') (q : Z.Match Z') (d : Z.complex.X.ι → SweepWeight) :
    SweepAgreement (stackMatch s m q) (stackMatch s l q) ((Vertical.above s Z).map φ)
      ((Vertical.above s Z').map ψ) (stackWeight s g d) (stackWeight s g' d) := by
  have c := h.place (.close (boundary s) (.reglue (sumComm C C) (.left .hole q))) fun i => d i.2
  have e (U : Diagram P k C) (g : U.complex.X.ι → SweepWeight) : stackWeight s g d =
      SweepAgreement.placedWeight (Vertical.above s Z) U (fun i => d i.2) g :=
    funext fun _ => add_comm _ _
  rw [e, e]
  exact c

/-- Stacks of isomorphisms which keep the weights. -/
def SweepIso.stack (u : SweepIso m l g g') (v : SweepIso q n d d') :
    SweepIso (stackMatch s m q) (stackMatch s l n) (stackWeight s g d) (stackWeight s g' d') :=
  ((u.place (.close (boundary s) (.reglue (sumComm C C) (.left .hole q))) fun i => d i.2).congr
    (fun _ => add_comm _ _) (fun _ => add_comm _ _)).trans
    (v.place (.close (boundary s) (.reglue (sumComm C C) (.right l .hole))) fun i => g' i.1)

/-- Reassociation of three diagrams keeps the weights. -/
def SweepIso.assoc (m : X.Match X') (l : Y.Match Y') (q : Z.Match Z')
    (g : X.complex.X.ι → SweepWeight) (g' : Y.complex.X.ι → SweepWeight)
    (d : Z.complex.X.ι → SweepWeight) :
    SweepIso (stackMatch s (stackMatch s m l) q) (stackMatch s m (stackMatch s l q))
      (stackWeight s (stackWeight s g g') d) (stackWeight s g (stackWeight s g' d)) where
  front := (Vertical.assoc s X Y Z).iso
  back := (Vertical.assoc s X' Y' Z').iso
  same := pullback_assoc s m l q
  keeps := preserves_recut (Vertical.assoc s X Y Z) fun _ => add_assoc _ _ _

end Stack

end ExoticS4.Gl2.Tangle.SweepAround
