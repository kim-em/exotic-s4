/- Turning a vertical composite by 180 degrees (F l.1195–1196, 1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.VerticalInterchange
import all ExoticS4.Lib.Gl2.Tangle.Movie.VerticalStack
import all ExoticS4.Lib.Gl2.Tangle.Movie.VerticalInterchange

/-!
# Turning a vertical composite

Turning a rectangle by 180 degrees exchanges the ends at the top with those at the bottom and
reverses the order of the layers. The two complexes are isomorphic, with the Koszul sign of
exchanging the two diagrams.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.Vertical
open CategoryTheory MovieTool Equiv

variable {C : Type} (s : C → Bool)

/-- Exchanging top and bottom reverses the order of two webs. -/
theorem web_turn {E F : Type} (W : Web C E) (V : Web C F) :
    (web s W V).relabel (sumComm E F) = web (fun c => !s c) V W := by
  refine Web.ext (Equiv.ext fun x => ?_) (Function.Embedding.ext fun c => ?_)
  · rcases x with p | p
    · change sumComm E F ((web s W V).next (.inr p)) = _
      by_cases hp : p ∈ Set.range V.out
      · obtain ⟨c, rfl⟩ := hp
        rw [web_next_lower, web_next_upper]
        rfl
      · rw [web_next_inr _ _ _ _ hp, web_next_inl _ _ _ _ hp]
        rfl
    · change sumComm E F ((web s W V).next (.inl p)) = _
      by_cases hp : p ∈ Set.range W.out
      · obtain ⟨c, rfl⟩ := hp
        rw [web_next_upper, web_next_lower]
        rfl
      · rw [web_next_inl _ _ _ _ hp, web_next_inr _ _ _ _ hp]
        rfl
  · change sumComm E F ((web s W V).out c) = _
    by_cases h : s c = true
    · rw [web_out_top _ _ _ h, web_out_bottom _ _ _ (by simp [h])]
      rfl
    · rw [web_out_bottom _ _ _ h, web_out_top _ _ _ (by simpa using h)]
      rfl

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}

/-- Turning preserves the quantum shift. -/
theorem object_turn (X Y : FoamCat P k C) :
    (object s X Y).relabel (sumComm X.E Y.E) = object (fun c => !s c) Y X := by
  simp only [object, FoamCat.relabel, web_turn, add_comm]

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The finite recut of one resolution exchanges the two families of arcs. -/
def turnTerm (X Y : FoamCat P k C) :
    FoamCat.WebRecut (object s X Y) (object (fun c => !s c) Y X) :=
  (FoamCat.WebRecut.relabel _ (sumComm X.E Y.E)).then (.identify (object_turn s X Y))

/-- The Koszul sign of exchanging two diagrams. -/
def turnSign (A B : Diagram P k C) (p : (stack (fun c => !s c) B A).complex.X.ι) : ℤˣ :=
  (A.complex.deg p.2 * B.complex.deg p.1).negOnePow

private theorem turn_d (A B : Diagram P k C) (a a₁ : A.complex.X.ι) (b b₁ : B.complex.X.ι)
    (σ : (A.complex.X.X a).E ⊕ (B.complex.X.X b).E → Bool)
    (τ : (A.complex.X.X a₁).E ⊕ (B.complex.X.X b₁).E → Bool)
    (h : (web s (A.complex.X.X a).web (B.complex.X.X b).web).Adm σ) :
    entry (stack s A B) (Cx.d _) (a, b) (a₁, b₁) σ τ =
      ((((A.complex.deg a * B.complex.deg b).negOnePow *
        (A.complex.deg a₁ * B.complex.deg b₁).negOnePow : ℤˣ) : ℤ) : R) *
        entry (stack (fun c => !s c) B A) (Cx.d _) (b, a) (b₁, a₁)
          (σ ∘ (sumComm _ _).symm) (τ ∘ (sumComm _ _).symm) := by
  have h' : (web (fun c => !s c) (B.complex.X.X b).web (A.complex.X.X a).web).Adm
      (σ ∘ (sumComm _ _).symm) := by
    rw [← web_turn, Web.relabel_adm, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    exact h
  refine (stack_d_entry s A B (a, b) (a₁, b₁) σ τ h).trans ?_
  refine Eq.trans ?_ (congrArg (_ * ·) (stack_d_entry (fun c => !s c) B A (b, a) (b₁, a₁)
    _ _ h').symm)
  dsimp only
  rw [sgn_entry, sgn_entry]
  change entry A A.complex.d a a₁ (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
      entry B (𝟙 _) b b₁ (σ ∘ Sum.inr) (τ ∘ Sum.inr) +
      _ * entry A (𝟙 _) a a₁ (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
      entry B B.complex.d b b₁ (σ ∘ Sum.inr) (τ ∘ Sum.inr) =
    _ * (entry B B.complex.d b b₁ (σ ∘ Sum.inr) (τ ∘ Sum.inr) *
      entry A (𝟙 _) a a₁ (σ ∘ Sum.inl) (τ ∘ Sum.inl) +
      _ * entry B (𝟙 _) b b₁ (σ ∘ Sum.inr) (τ ∘ Sum.inr) *
      entry A A.complex.d a a₁ (σ ∘ Sum.inl) (τ ∘ Sum.inl))
  have e₁ := mul_sign (x := entry A (𝟙 _) a a₁ (σ ∘ Sum.inl) (τ ∘ Sum.inl))
    (y := entry B B.complex.d b b₁ (σ ∘ Sum.inr) (τ ∘ Sum.inr))
    (m := A.complex.deg a) (n := B.complex.deg b) (m' := A.complex.deg a₁)
    (n' := B.complex.deg b₁) (l := A.complex.deg a) fun hn => by
      rw [id_entry_deg (left_ne_zero_of_mul hn), d_entry_deg (right_ne_zero_of_mul hn), mul_add,
        mul_one, ← add_assoc, Int.negOnePow_add, Int.negOnePow_even _ (Even.add_self _), one_mul]
  have e₂ := mul_sign (x := entry A A.complex.d a a₁ (σ ∘ Sum.inl) (τ ∘ Sum.inl))
    (y := entry B (𝟙 _) b b₁ (σ ∘ Sum.inr) (τ ∘ Sum.inr))
    (m := A.complex.deg a) (n := B.complex.deg b) (m' := A.complex.deg a₁)
    (n' := B.complex.deg b₁) (l := B.complex.deg b) fun hn => by
      rw [d_entry_deg (left_ne_zero_of_mul hn), id_entry_deg (right_ne_zero_of_mul hn), add_mul,
        one_mul, ← add_assoc, Int.negOnePow_add, Int.negOnePow_even _ (Even.add_self _), one_mul]
  have e₃ := negOnePow_sq (R := R) (B.complex.deg b)
  linear_combination -e₁ - (((B.complex.deg b).negOnePow : ℤ) : R) * e₂ -
    entry A A.complex.d a a₁ (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
      entry B (𝟙 _) b b₁ (σ ∘ Sum.inr) (τ ∘ Sum.inr) * e₃

/-- The relabelling commutes with every edge of the two cubes, up to the Koszul sign. -/
theorem turn_edge (A B : Diagram P k C) (a a₁ : A.complex.X.ι) (b b₁ : B.complex.X.ι) :
    (stack s A B).complex.d (a, b) (a₁, b₁) ≫
        (turnTerm s (A.complex.X.X a₁) (B.complex.X.X b₁)).iso.hom =
      (turnTerm s (A.complex.X.X a) (B.complex.X.X b)).iso.hom ≫
        ((stack (fun c => !s c) B A).complex.changeSigns (turnSign s A B)).d (b, a) (b₁, a₁) :=
  relabel_comm
    (X := object s (A.complex.X.X a) (B.complex.X.X b))
    (X' := object s (A.complex.X.X a₁) (B.complex.X.X b₁))
    (Y := object (fun c => !s c) (B.complex.X.X b) (A.complex.X.X a))
    (Y' := object (fun c => !s c) (B.complex.X.X b₁) (A.complex.X.X a₁))
    (sumComm _ _) (sumComm _ _) _ _ _ _ (relabel_val _ (object_turn s _ _))
    (relabel_val _ (object_turn s _ _)) fun σ τ h => (turn_d s A B a a₁ b b₁ σ τ h).trans (by
      rw [Cx.changeSigns_d]
      exact (units_smul_val _ _ _ _).symm)

/-- The recut turning a vertical composite, with the Koszul sign on the resolutions. -/
def turnRecut (A B : Diagram P k C) : CubeRecut (stack s A B).complex
    ((stack (fun c => !s c) B A).complex.changeSigns (turnSign s A B)) where
  vertex := Equiv.prodComm A.complex.X.ι B.complex.X.ι
  term := fun (a, b) => turnTerm s (A.complex.X.X a) (B.complex.X.X b)
  degree := fun (a, b) => add_comm (B.complex.deg b) (A.complex.deg a)
  edge := fun (a, b) (a₁, b₁) => turn_edge s A B a a₁ b b₁

/-- Turning a vertical composite by 180 degrees reverses the order of the layers. -/
def turn (A B : Diagram P k C) :
    (stack s A B).complex ≅ (stack (fun c => !s c) B A).complex :=
  (turnRecut s A B).iso ≪≫ Cx.changeSignsIso _ _

end ExoticS4.Gl2.Tangle.Vertical
