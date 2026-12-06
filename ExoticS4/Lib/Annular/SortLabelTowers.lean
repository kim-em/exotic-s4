module

public import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Sorting a finite tower at a perverse cut

The octahedral axiom makes extension products associative. If a pair
of inverted cells splits, exchange it. If its connecting arrow is
invertible, its middle object is zero. Padding either side with zero
cells gives uniform bounds on the lengths (X 4214–4220).
-/

public section

namespace ExoticS4.Annular

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty
open scoped ZeroObject

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

local infixr:65 " ⋆ " => ObjectProperty.extensionProduct

variable {P Q : ObjectProperty C}

/-- On inverted cells a zero connecting map splits and an invertible one
cancels the pair (X 4217–4219). -/
theorem exchange_cells [P.ContainsZero] [Q.ContainsZero]
    (test : ∀ ⦃A B⦄, P A → Q B → ∀ e : B ⟶ A⟦(1 : ℤ)⟧, e = 0 ∨ IsIso e) :
    P ⋆ Q ≤ Q ⋆ P := by
  rintro X ⟨A, B, i, p, e, ht, ha, hb⟩
  rcases test ha hb e with he | he
  · obtain ⟨u, _, _⟩ := exists_iso_binaryBiproduct_of_distTriang _ ht he
    exact (Q ⋆ P).prop_of_iso ((biprod.braiding B A) ≪≫ u.symm)
      ⟨_, _, _, _, _, binaryBiproductTriangle_distinguished B A, hb, ha⟩
  · have hz := Triangle.isZero₂_of_isIso₃ _ ht he
    obtain ⟨Z, hZ, hP⟩ := P.exists_prop_of_containsZero
    exact (Q ⋆ P).prop_of_iso (hZ.iso hz) (le_extensionProduct_right Q _ hP)

variable [IsTriangulated C]

private theorem exchange_tower (move : P ⋆ Q ≤ Q ⋆ P) (n : ℕ) :
    P ⋆ Q.extensionProductIter n ≤ Q.extensionProductIter n ⋆ P := by
  induction n with
  | zero => exact move
  | succ n ih =>
    rw [extensionProductIter_succ, ← extensionProduct_assoc P Q, extensionProduct_assoc Q]
    exact (monotone_extensionProduct_left _ move).trans
      ((le_of_eq (extensionProduct_assoc _ _ _)).trans (monotone_extensionProduct_right _ ih))

/-- Every finite mixed tower factors at the cut with the larger shifts first.
Either side uses at most as many cells as the input tower (X 4214–4219). -/
theorem sort_tower_at_cut [P.ContainsZero] [Q.ContainsZero]
    (move : P ⋆ Q ≤ Q ⋆ P) (n : ℕ) :
    (P ⊔ Q).extensionProductIter n ≤ Q.extensionProductIter n ⋆ P.extensionProductIter n := by
  induction n with
  | zero => exact sup_le (le_extensionProduct_right Q) (le_extensionProduct_left P)
  | succ n ih =>
    rw [extensionProductIter_succ (P ⊔ Q)]
    rintro X ⟨A, B, i, p, e, ht, ha, hb⟩
    rcases ha with ha | ha
    · have h : (P ⋆ (Q.extensionProductIter n ⋆ P.extensionProductIter n)) X :=
        ⟨_, _, i, p, e, ht, ha, ih _ hb⟩
      rw [← extensionProduct_assoc] at h
      have h' := monotone_extensionProduct_left _ (exchange_tower move n) X h
      rw [extensionProduct_assoc] at h'
      rw [← extensionProductIter_succ] at h'
      exact monotone_extensionProduct_left _ (Q.monotone'_extensionProductIter (Nat.le_succ n)) X h'
    · have h : (Q ⋆ (Q.extensionProductIter n ⋆ P.extensionProductIter n)) X :=
        ⟨_, _, i, p, e, ht, ha, ih _ hb⟩
      rw [← extensionProduct_assoc] at h
      rw [← extensionProductIter_succ] at h
      exact monotone_extensionProduct_right _ (P.monotone'_extensionProductIter (Nat.le_succ n)) X h

section Shifts

variable {ι : Type*} (S : ι → C)

/-- A single allowed cohomological shift of an internally graded label.
The zero cell pads a tower when an invertible extension cancels. -/
@[expose] def ShiftCell (allowed : ℤ → Prop) : ObjectProperty C :=
  fun X => IsZero X ∨ ∃ a t, allowed t ∧ X = (S a)⟦t⟧

instance (p : ℤ → Prop) : (ShiftCell S p).ContainsZero :=
  ⟨⟨0, isZero_zero C, Or.inl (isZero_zero C)⟩⟩

variable {S}

omit [HasZeroObject C] [Pretriangulated C] [IsTriangulated C] in
private theorem shifted_crossing {X Y : C} {i j : ℤ} (lt : i < j)
    (test : ∀ n : ℤ, n ≤ 0 → ∀ f : X ⟶ Y⟦n⟧, f = 0 ∨ IsIso f)
    (e : X⟦j⟧ ⟶ Y⟦i⟧⟦(1 : ℤ)⟧) : e = 0 ∨ IsIso e := by
  let F := shiftFunctor C (-j)
  let u := (shiftFunctorCompIsoId C j (-j) (add_neg_cancel j)).app X
  let v := F.mapIso ((shiftFunctorAdd C i 1).app Y).symm ≪≫
    ((shiftFunctorAdd C (i + 1) (-j)).app Y).symm
  let g := u.inv ≫ F.map e ≫ v.hom
  have he : F.map e = u.hom ≫ g ≫ v.inv := by simp [g]
  rcases test (i + 1 + -j) (by omega) g with h | h
  · exact Or.inl (F.map_injective (by simp [he, h]))
  · have : IsIso (F.map e) := he ▸ inferInstance
    exact Or.inr (isIso_of_reflects_iso e F)

variable (neg : ∀ a b (n : ℤ), n < 0 → ∀ f : S a ⟶ (S b)⟦n⟧, f = 0)
  (schur : ∀ a b (f : S a ⟶ S b), f ≠ 0 → IsIso f)

omit [HasZeroObject C] [Pretriangulated C] [IsTriangulated C] in
include neg schur in
/-- The shifted crossing test follows from the ordinary negative-Hom and
Schur tests alone, including the boundary case of adjacent shifts. -/
theorem shiftCell_crossing {p q : ℤ → Prop} (ord : ∀ i j, p i → q j → i < j)
    {A B : C} (ha : ShiftCell S p A) (hb : ShiftCell S q B)
    (e : B ⟶ A⟦(1 : ℤ)⟧) : e = 0 ∨ IsIso e := by
  rcases ha with hz | ⟨a, i, hi, rfl⟩
  · exact Or.inl (((shiftFunctor C (1 : ℤ)).map_isZero hz).eq_of_tgt _ _)
  rcases hb with hz | ⟨b, j, hj, rfl⟩
  · exact Or.inl (hz.eq_of_src _ _)
  apply shifted_crossing (ord i j hi hj) _ e
  intro n hn f
  rcases lt_or_eq_of_le hn with hn | rfl
  · exact Or.inl (neg b a n hn f)
  · let u := (shiftFunctorZero C ℤ).app (S a)
    by_cases h : f ≫ u.hom = 0
    · exact Or.inl ((cancel_mono u.hom).1 (h.trans zero_comp.symm))
    · have := schur b a (f ≫ u.hom) h
      exact Or.inr (IsIso.of_isIso_comp_right f u.hom)

end Shifts

end ExoticS4.Annular
