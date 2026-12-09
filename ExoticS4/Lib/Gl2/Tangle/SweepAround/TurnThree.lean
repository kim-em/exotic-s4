/- Turning three layers by 180 degrees, in the front and back diagrams of the sweep. -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.VerticalTurn
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.SiteState

/-!
# Turning three layers by 180 degrees

At every second position of the row of external crossings the ends at the top and at the bottom are
exchanged. Turning the three layers of an RIII move by 180 degrees restores the sides of the ends
and reverses the order of the layers. The front and back maps have the same entries at matched
resolutions, since the Koszul signs depend only on the parities of the degrees.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv MovieTool Vertical
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C : Type} (s : C → Bool)

private theorem turn_isPullback (X Y : FoamCat P k C) :
    FoamCat.IsPullback (turnTerm s X Y).iso.hom (sumComm X.E Y.E).symm := by
  intro σ τ
  refine (relabel_val (X := object s X Y) (sumComm X.E Y.E) (object_turn s X Y) σ τ).trans
    (Web.chi_congr (and_congr_right fun _ => ?_))
  exact ((sumComm X.E Y.E).eq_comp_symm τ σ).symm

private theorem turn_val (A B : Diagram P k C) (i : (stack s A B).complex.X.ι)
    (j : (stack (fun c => !s c) B A).complex.X.ι) (σ τ) :
    ((turn s A B).hom.f i j).val σ τ =
      (((turnSign s A B j : ℤˣ) : ℤ) : R) * ((turnRecut s A B).matrix i j).val σ τ := by
  have e : (turn s A B).hom.f i j = turnSign s A B j • (turnRecut s A B).matrix i j :=
    Cx.comp_signs (turnSign s A B) (turnRecut s A B).matrix i j
  refine (congrArg (fun f => f.val σ τ) e).trans ?_
  rcases Int.units_eq_one_or (turnSign s A B j) with h | h
  · rw [h, one_smul, Units.val_one, Int.cast_one, one_mul]
  · rw [h, Units.neg_smul, one_smul, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_mul]
    rfl

/-- Turning a stack has the same entries at matched resolutions. -/
theorem turn_sameEntries {A A' B B' : Diagram P k C} (a : A.Match A') (b : B.Match B')
    (ha : a.SameParity) (hb : b.SameParity) :
    SameEntries (stackMatch s a b) (stackMatch (fun c => !s c) b a) (turn s A B).hom.f
      (turn s A' B').hom.f := by
  let m := stackMatch s a b
  let l := stackMatch (fun c => !s c) b a
  refine funext fun i => funext fun j => Subtype.ext (funext fun σ => funext fun τ => ?_)
  refine (turn_val s A' B' (m.index i) (l.index j) _ _).trans
    (Eq.trans ?_ (turn_val s A B i j σ τ).symm)
  refine congrArg₂ (· * ·) (congrArg (fun u : ℤˣ => ((u : ℤ) : R))
    (negOnePow_mul_congr (ha j.2) (hb j.1))) ?_
  refine recut_entry (L := (stack (fun c => !s c) B A).complex.changeSigns (turnSign s A B))
    (L' := (stack (fun c => !s c) B' A').complex.changeSigns (turnSign s A' B'))
    m.index l.index m.web l.web (turnRecut s A B) (turnRecut s A' B') (fun _ => rfl)
    (fun _ => (sumComm _ _).symm) (fun _ => (sumComm _ _).symm) (fun _ => turn_isPullback s _ _)
    (fun i => ?_) ?_ i j σ τ
  · have e := (turnRecut s A' B').matrix_vertex (m.index i)
    exact e ▸ turn_isPullback s _ _
  · rintro i (x | x) <;> rfl

/-- Turning a stack keeps the resolutions of both diagrams. -/
theorem turn_preserves (A B : Diagram P k C) {T : Type*}
    (g : A.complex.X.ι × B.complex.X.ι → T) :
    Preserves g (fun i : B.complex.X.ι × A.complex.X.ι => g (i.2, i.1)) (turn s A B).hom.f :=
  (preserves_recut (turnRecut s A B) (fun _ => rfl)).comp
    (preserves_signs (stack (fun c => !s c) B A).complex.X (turnSign s A B)
      (fun i : B.complex.X.ι × A.complex.X.ι => g (i.2, i.1)))

/-- Turning three layers by 180 degrees reverses their order. -/
def turnThree (A₁ A₂ A₃ : Diagram P k C) :
    (stack s (stack s A₃ A₂) A₁).complex ≅
      (stack (fun c => !s c) (stack (fun c => !s c) A₁ A₂) A₃).complex :=
  (assoc s A₃ A₂ A₁).iso ≪≫
    (DiagramContext.close (boundary s) (.reglue (sumComm C C) (.right A₃ .hole))).mapIso
      (X := stack s A₂ A₁) (Y := stack (fun c => !s c) A₁ A₂) (turn s A₂ A₁) ≪≫
    turn s A₃ (stack (fun c => !s c) A₁ A₂)

/-- Turning three layers has the same entries at matched resolutions. -/
theorem turnThree_sameEntries {A₁ A₂ A₃ A₁' A₂' A₃' : Diagram P k C} (a₁ : A₁.Match A₁')
    (a₂ : A₂.Match A₂') (a₃ : A₃.Match A₃') (h₁ : a₁.SameParity) (h₂ : a₂.SameParity)
    (h₃ : a₃.SameParity) :
    SameEntries (stackMatch s (stackMatch s a₃ a₂) a₁)
      (stackMatch (fun c => !s c) (stackMatch (fun c => !s c) a₁ a₂) a₃)
      (turnThree s A₁ A₂ A₃).hom.f (turnThree s A₁' A₂' A₃').hom.f := by
  have e₁ : SameEntries _ _ (assoc s A₃ A₂ A₁).matrix (assoc s A₃' A₂' A₁').matrix :=
    pullback_assoc s a₃ a₂ a₁
  have e₂ := (turn_sameEntries s a₂ a₁ h₂ h₁).map (.close (boundary s)
    (.reglue (sumComm C C) (.right a₃ .hole)))
  exact e₁.comp (e₂.comp (turn_sameEntries s a₃ (stackMatch (fun c => !s c) a₁ a₂) h₃
    (h₁.stack _ h₂)))

/-- Turning three layers keeps the resolution of each. -/
theorem turnThree_preserves (A₁ A₂ A₃ : Diagram P k C) {T : Type*}
    (g : (A₁.complex.X.ι × A₂.complex.X.ι) × A₃.complex.X.ι → T) :
    Preserves (fun i : (A₃.complex.X.ι × A₂.complex.X.ι) × A₁.complex.X.ι =>
      g ((i.2, i.1.2), i.1.1)) g (turnThree s A₁ A₂ A₃).hom.f := by
  let H : DiagramContext P k C C := .close (boundary s) (.reglue (sumComm C C) (.right A₃ .hole))
  have h₁ := preserves_recut (assoc s A₃ A₂ A₁)
    (s := fun i : (A₃.complex.X.ι × A₂.complex.X.ι) × A₁.complex.X.ι => g ((i.2, i.1.2), i.1.1))
    (t := fun i : A₃.complex.X.ι × (A₂.complex.X.ι × A₁.complex.X.ι) =>
      g ((i.2.2, i.2.1), i.1)) fun _ => rfl
  have h₂ : Preserves (fun i : A₃.complex.X.ι × (A₂.complex.X.ι × A₁.complex.X.ι) =>
        g ((i.2.2, i.2.1), i.1))
      (fun i : A₃.complex.X.ι × (A₁.complex.X.ι × A₂.complex.X.ι) => g (i.2, i.1))
      (H.map (X := stack s A₂ A₁) (Y := stack (fun c => !s c) A₁ A₂) (turn s A₂ A₁).hom).f :=
    fun i j h => by
      have a := preserves_localState (turn_preserves s A₂ A₁ id) H i j h
      have b := H.map_preserves_spectator (X := stack s A₂ A₁)
        (Y := stack (fun c => !s c) A₁ A₂) (turn s A₂ A₁).hom i j h
      exact congrArg g (Prod.ext (congrArg Prod.swap a) (congrArg Prod.fst b))
  exact h₁.comp (h₂.comp (turn_preserves s A₃ (stack (fun c => !s c) A₁ A₂)
    (fun i : A₃.complex.X.ι × (A₁.complex.X.ι × A₂.complex.X.ι) => g (i.2, i.1))))

end ExoticS4.Gl2.Tangle.SweepAround
