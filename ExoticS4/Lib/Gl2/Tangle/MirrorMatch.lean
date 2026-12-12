/- The resolutions of the mirror image of a diagram. -/
module

public import ExoticS4.Lib.Gl2.Tangle.CrossingChange
public import ExoticS4.Lib.Gl2.Tangle.MirrorStates

/-!
# The mirror image at matched resolutions

The mirror image of a diagram has the same resolutions. At matched resolutions the entries of the
mirror image of an equivalence are those of its inverse, transposed.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.Diagram
open CategoryTheory Equiv

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- The web of a resolution and of the corresponding resolution of the mirror image. -/
def mirrorWeb {C : Type} : (D : Diagram P k C) → (i : D.complex.X.ι) →
    (D.complex.X.X i).WebMatch (D.mirror.complex.X.X (D.mirrorVertex i))
  | .flat _, _ => ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl⟩
  | .positive X a b _, i => match i with
    | false => ⟨Equiv.refl _, fun x => (swap_apply_self a b (X.web.next x)).symm, fun _ => rfl⟩
    | true => ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl⟩
  | .negative X a b _, i => match i with
    | false => ⟨Equiv.refl _, fun x => (swap_apply_self a b (X.web.next x)).symm, fun _ => rfl⟩
    | true => ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl⟩
  | .tensor D E, i => (D.mirrorWeb i.1).tensor (E.mirrorWeb i.2)
  | .reglue θ D, i => (D.mirrorWeb i).reglue θ
  | .close f D, i => (D.mirrorWeb i).reindex f

/-- The mirror image has the same resolutions, with both smoothings of each crossing exchanged. -/
def mirrorMatch {C : Type} (D : Diagram P k C) : D.Match D.mirror := ⟨D.mirrorVertex, D.mirrorWeb⟩

/-- The match with the mirror image in the arcs of the first smoothings. -/
theorem mirrorWeb_arc {C : Type} : (D : Diagram P k C) → (i : D.complex.X.ι) →
    (x : (D.complex.X.X i).E) →
    D.mirror.arcs (D.mirrorVertex i) ((D.mirrorWeb i).arc x) = D.mirrorArc (D.arcs i x)
  | .flat _, _, _ => rfl
  | .positive _ _ _ _, i, _ => by cases i <;> rfl
  | .negative _ _ _ _, i, _ => by cases i <;> rfl
  | .tensor D E, i, x => by
    rcases x with x | x
    · exact congrArg Sum.inl (D.mirrorWeb_arc i.1 x)
    · exact congrArg Sum.inr (E.mirrorWeb_arc i.2 x)
  | .reglue _ D, i, x => D.mirrorWeb_arc i x
  | .close _ D, i, x => D.mirrorWeb_arc i x

/-- The entries of the mirror image of a chain map at matched resolutions are its entries,
transposed. -/
theorem mirrorMap_match {C : Type} {D E : Diagram P k C} (φ : E.complex ⟶ D.complex)
    (i : D.complex.X.ι) (j : E.complex.X.ι) (σ τ) :
    ((mirrorMap φ).f (D.mirrorMatch.index i) (E.mirrorMatch.index j)).val σ τ =
      (φ.f j i).val (τ ∘ (E.mirrorMatch.web j).arc) (σ ∘ (D.mirrorMatch.web i).arc) := by
  have key {F : Diagram P k C} (l : F.complex.X.ι)
      (ρ : (F.mirror.complex.X.X (F.mirrorVertex l)).E → Bool) : ∃ υ : F.smoothing.E → Bool,
      υ ∘ F.arcs l = ρ ∘ (F.mirrorWeb l).arc ∧
        (υ ∘ F.mirrorArc.symm) ∘ F.mirror.arcs (F.mirrorVertex l) = ρ := by
    refine ⟨(ρ ∘ (F.mirrorWeb l).arc) ∘ (F.arcs l).symm, funext fun x =>
      congrArg (ρ ∘ (F.mirrorWeb l).arc) ((F.arcs l).symm_apply_apply x), funext fun y => ?_⟩
    obtain ⟨x, rfl⟩ := (F.mirrorWeb l).arc.surjective y
    simp only [Function.comp_apply, F.mirrorWeb_arc, Equiv.symm_apply_apply]
  obtain ⟨σ', h₁, h₂⟩ := key i σ
  obtain ⟨τ', h₃, h₄⟩ := key j τ
  by_cases hσ : D.IsState i σ'
  · have h := mirrorMap_entry φ hσ j τ'
    unfold entry at h
    rw [h₁, h₂, h₃, h₄] at h
    exact h
  · have hz₁ : (φ.f j i).val (τ ∘ (E.mirrorWeb j).arc) (σ ∘ (D.mirrorWeb i).arc) = 0 :=
      by_contra fun h => hσ (by
        unfold IsState
        rw [h₁]
        exact ((φ.f j i).property.supported _ _ h).2.1)
    have hz₂ : ((mirrorMap φ).f (D.mirrorVertex i) (E.mirrorVertex j)).val σ τ = 0 :=
      by_contra fun h => hσ (by
        unfold IsState
        rw [h₁]
        exact ((D.mirrorWeb i).adm σ).mpr (((mirrorMap φ).f _ _).property.supported _ _ h).1)
    exact hz₂.trans hz₁.symm

/-- The entries of the mirror image of an equivalence at matched resolutions are those of its
inverse, transposed. -/
theorem mirrorEquiv_match {C : Type} {D E : Diagram P k C} (e : Cx.HEquiv D.complex E.complex)
    (i : D.complex.X.ι) (j : E.complex.X.ι) (σ τ) :
    ((mirrorEquiv e).hom.f (D.mirrorMatch.index i) (E.mirrorMatch.index j)).val σ τ =
      (e.inv.f j i).val (τ ∘ (E.mirrorMatch.web j).arc) (σ ∘ (D.mirrorMatch.web i).arc) :=
  mirrorMap_match e.inv i j σ τ

end ExoticS4.Gl2.Tangle.Diagram
