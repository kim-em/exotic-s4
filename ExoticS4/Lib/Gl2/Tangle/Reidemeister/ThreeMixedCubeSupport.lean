/- Support of actual signed R3 cube entries (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeSignedCancellation

/-!
# Signed R3 cube support

The original signed differential vanishes outside single forward bit steps.
The same statement holds after transporting to the nine-arc matrix presentation.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree

open CategoryTheory

set_option backward.isDefEq.respectTransparency false

/-- A differential edge changes one cube bit from false to true. -/
def SignedCubeStep (a b : (Bool × Bool) × Bool) : Prop :=
  (a.1.1 = false ∧ b.1.1 = true ∧ a.1.2 = b.1.2 ∧ a.2 = b.2) ∨
    (a.1.1 = b.1.1 ∧ a.1.2 = false ∧ b.1.2 = true ∧ a.2 = b.2) ∨
      (a.1.1 = b.1.1 ∧ a.1.2 = b.1.2 ∧ a.2 = false ∧ b.2 = true)

instance (a b : (Bool × Bool) × Bool) : Decidable (SignedCubeStep a b) := by
  unfold SignedCubeStep
  infer_instance

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

private theorem stack_d_zero (D E : Diagram P k (Fin 3))
    (a b : D.complex.X.ι) (c d : E.complex.X.ι)
    (hu : D.complex.d a b = 0 ∨ c ≠ d) (hl : a ≠ b ∨ E.complex.d c d = 0) :
    (stack D E).complex.d (a, c) (b, d) = 0 := by
  rw [stack_d_apply, tensor_d_apply]
  dsimp only
  have hu' : FoamCat.tensor.map (D.complex.d a b) ((𝟙 E.complex.X : _ ⟶ _) c d) = 0 := by
    rcases hu with hu | hu
    · rw [hu, Pairing.map_zero_left]
    · rw [Mat_.id_apply_of_ne _ _ _ hu, Pairing.map_zero_right]
  have hl' : FoamCat.tensor.map (D.complex.sgn a b) (E.complex.d c d) = 0 := by
    rcases hl with hl | hl
    · simp [Cx.sgn, Mat_.id_apply_of_ne _ _ _ hl, Pairing.map_zero_left]
    · rw [hl, Pairing.map_zero_right]
  rw [hu', hl', add_zero, Functor.map_zero, Functor.map_zero]

private theorem stack_three_d_zero (D E F : Diagram P k (Fin 3))
    (a b : D.complex.X.ι) (c d : E.complex.X.ι) (e f : F.complex.X.ι)
    (h₁ : D.complex.d a b = 0 ∨ c ≠ d ∨ e ≠ f)
    (h₂ : a ≠ b ∨ E.complex.d c d = 0 ∨ e ≠ f)
    (h₃ : a ≠ b ∨ c ≠ d ∨ F.complex.d e f = 0) :
    (stack (stack D E) F).complex.d ((a, c), e) ((b, d), f) = 0 := by
  apply stack_d_zero
  · by_cases h : e = f
    · left
      apply stack_d_zero
      · tauto
      · tauto
    · exact Or.inr h
  · rcases h₃ with h | h | h
    · exact Or.inl (fun he => h (congrArg Prod.fst he))
    · exact Or.inl (fun he => h (congrArg Prod.snd he))
    · exact Or.inr h

private theorem first_positive_d_of_no_step (a b : Bool)
    (h : ¬ (a = false ∧ b = true)) :
    (first (P := P) (k := k) true).complex.d a b = 0 := by
  cases a <;> cases b <;> first | exact (h ⟨rfl, rfl⟩).elim | rfl

private theorem first_negative_d_of_no_step (a b : Bool)
    (h : ¬ (a = false ∧ b = true)) :
    (first (P := P) (k := k) false).complex.d a b = 0 := by
  cases a <;> cases b <;> first | exact (h ⟨rfl, rfl⟩).elim | rfl

private theorem second_positive_d_of_no_step (a b : Bool)
    (h : ¬ (a = false ∧ b = true)) :
    (second (P := P) (k := k) true).complex.d a b = 0 := by
  cases a <;> cases b <;> first | exact (h ⟨rfl, rfl⟩).elim | rfl

private theorem second_negative_d_of_no_step (a b : Bool)
    (h : ¬ (a = false ∧ b = true)) :
    (second (P := P) (k := k) false).complex.d a b = 0 := by
  cases a <;> cases b <;> first | exact (h ⟨rfl, rfl⟩).elim | rfl

set_option maxHeartbeats 1600000 in
-- The sixteen signed diagrams have different reducible index presentations.
/-- An entry that does not raise a single crossing bit is zero in the actual signed cube. -/
theorem signedCube_zero_of_no_step (w p q r : Bool) (a b : (Bool × Bool) × Bool)
    (h : ¬ SignedCubeStep a b) :
    signedCubeMatrix (P := P) (k := k) w p q r a b = 0 := by
  have h₁ : (¬ (a.1.1 = false ∧ b.1.1 = true)) ∨ a.1.2 ≠ b.1.2 ∨ a.2 ≠ b.2 := by
    unfold SignedCubeStep at h
    tauto
  have h₂ : a.1.1 ≠ b.1.1 ∨ (¬ (a.1.2 = false ∧ b.1.2 = true)) ∨ a.2 ≠ b.2 := by
    unfold SignedCubeStep at h
    tauto
  have h₃ : a.1.1 ≠ b.1.1 ∨ a.1.2 ≠ b.1.2 ∨ ¬ (a.2 = false ∧ b.2 = true) := by
    unfold SignedCubeStep at h
    tauto
  obtain ⟨⟨a₁, a₂⟩, a₃⟩ := a
  obtain ⟨⟨b₁, b₂⟩, b₃⟩ := b
  cases w <;> cases p <;> cases q <;> cases r
  all_goals ext σ τ
  all_goals dsimp only [signedCubeMatrix, Bool.not, signedIndex, Equiv.ofBijective,
    Equiv.coe_fn_mk, signedVertex, signedWord, MovieTool.R3Input.leftSigned,
    MovieTool.R3Input.rightSigned, cond]
  all_goals rw [stack_three_d_zero]
  all_goals first
    | rfl
    | refine h₁.elim ?_ Or.inr
      intro hn
      left
      first
      | exact first_positive_d_of_no_step _ _ hn
      | exact first_negative_d_of_no_step _ _ hn
      | exact second_positive_d_of_no_step _ _ hn
      | exact second_negative_d_of_no_step _ _ hn
    | refine h₂.elim Or.inl (fun h => h.elim ?_ (fun h => Or.inr (Or.inr h)))
      intro hn
      right
      left
      first
      | exact first_positive_d_of_no_step _ _ hn
      | exact first_negative_d_of_no_step _ _ hn
      | exact second_positive_d_of_no_step _ _ hn
      | exact second_negative_d_of_no_step _ _ hn
    | refine h₃.elim Or.inl (fun h => h.elim (fun h => Or.inr (Or.inl h)) ?_)
      intro hn
      right
      right
      first
      | exact first_positive_d_of_no_step _ _ hn
      | exact first_negative_d_of_no_step _ _ hn
      | exact second_positive_d_of_no_step _ _ hn
      | exact second_negative_d_of_no_step _ _ hn

/-- Off-edge vanishing in the complementary mixed outer signs. -/
theorem mixedCube_zero_of_no_step (w p q : Bool) (a b : (Bool × Bool) × Bool)
    (h : ¬ SignedCubeStep a b) :
    signedCubeMatrix (P := P) (k := k) w p q (!p) a b = 0 :=
  signedCube_zero_of_no_step w p q (!p) a b h

/-- The zero test also holds at the original indexed vertices, before matrix transport. -/
theorem signedCube_d_zero_of_no_step (w p q r : Bool) (a b : (Bool × Bool) × Bool)
    (h : ¬ SignedCubeStep a b) :
    (signedWord (P := P) (k := k) w p q r).complex.d
      (signedIndex w p q r a) (signedIndex w p q r b) = 0 := by
  have hz : signedCubeArrow (P := P) (k := k) w p q r a b = 0 := by
    apply FoamCat.hom_ext
    rw [signedCubeArrow_val]
    exact signedCube_zero_of_no_step w p q r a b h
  calc
    _ = eqToHom (signedIndex_obj w p q r a.1.1 a.1.2 a.2) ≫
        signedCubeArrow w p q r a b ≫
          eqToHom (signedIndex_obj w p q r b.1.1 b.1.2 b.2).symm := by
      simp [signedCubeArrow]
    _ = 0 := by rw [hz, Limits.zero_comp, Limits.comp_zero]
/-- Off-edge vanishing at the indexed vertices of a mixed cube. -/
theorem mixedCube_d_zero_of_no_step (w p q : Bool) (a b : (Bool × Bool) × Bool)
    (h : ¬ SignedCubeStep a b) :
    (signedWord (P := P) (k := k) w p q (!p)).complex.d
      (signedIndex w p q (!p) a) (signedIndex w p q (!p) b) = 0 :=
  signedCube_d_zero_of_no_step w p q (!p) a b h

end ExoticS4.Gl2.Tangle.ReidemeisterThree
