/-
The unipotence lemma of paper F, l.1466-1470 and l.1479-1482 (node F.6a of
`blueprint/blueprint-F.md`), in an abstract triangulated setting.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# Nilpotence of a natural endomorphism passes through triangles

"Their ratio `u_x` is unipotent. Indeed `u_x - 1` kills maps of every degree from the actual
generators. A composite of sufficiently many maps with this property kills maps from `x`, since
`x` is built from the generators in finitely many steps by shifts, triangles and retracts"
(F l.1466-1470); "In a triangle, exponents that kill the differences from the identity on the
two end terms add to an exponent that works on the middle term" (F l.1480-1482).

`ExoticS4.Strict.natTrans_pow_eq_zero_of_distinguished` is the triangle step: for a triangulated
functor `F`, a natural endomorphism `n` of `F` and a distinguished triangle
`X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧`, if `n ^ r = 0` on `X₁⟦1⟧` and `n ^ s = 0` on `X₂` then `n ^ (r + s) = 0`
on `X₃`. No compatibility of `n` with the shift is assumed, which is why the hypothesis is on
`X₁⟦1⟧`. `natTrans_pow_eq_zero_of_retract` is the retract step.

In Route S this is applied to `n = u - 1` for the ratio `u` of two natural equivalences that
agree on tangle generators (`blueprint-F.md`, Section 5.7, decision S5).
-/

@[expose] public section

namespace ExoticS4.Strict

open CategoryTheory Category Limits Pretriangulated

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- The `r`-th power of a natural endomorphism, objectwise. -/
def natPow {F : C ⥤ D} (n : F ⟶ F) (X : C) : ℕ → (F.obj X ⟶ F.obj X)
  | 0 => 𝟙 _
  | r + 1 => n.app X ≫ natPow n X r

theorem natPow_naturality {F : C ⥤ D} (n : F ⟶ F) {X Y : C} (f : X ⟶ Y) (r : ℕ) :
    F.map f ≫ natPow n Y r = natPow n X r ≫ F.map f := by
  induction r with
  | zero => simp [natPow]
  | succ r ih => rw [natPow, natPow, ← assoc, n.naturality, assoc, ih, assoc]

theorem natPow_add {F : C ⥤ D} (n : F ⟶ F) (X : C) (r s : ℕ) :
    natPow n X (r + s) = natPow n X r ≫ natPow n X s := by
  induction r with
  | zero => simp [natPow]
  | succ r ih => rw [Nat.add_right_comm, natPow, natPow, ih, assoc]

/-- **Retract step.** Nilpotence of a natural endomorphism passes to retracts. -/
theorem natTrans_pow_eq_zero_of_retract [Preadditive D] {F : C ⥤ D} (n : F ⟶ F) {X Y : C}
    (i : X ⟶ Y) (p : Y ⟶ X) (h : i ≫ p = 𝟙 X) {r : ℕ} (hY : natPow n Y r = 0) :
    natPow n X r = 0 := by
  have : natPow n X r = F.map i ≫ natPow n Y r ≫ F.map p := by
    rw [← assoc, natPow_naturality, assoc, ← F.map_comp, h, F.map_id, comp_id]
  rw [this, hY, zero_comp, comp_zero]

variable [HasShift C ℤ] [HasShift D ℤ] [HasZeroObject C] [HasZeroObject D] [Preadditive C]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- **Triangle step** (F l.1480-1482). For a triangulated functor `F` and a natural endomorphism
`n` of `F`, exponents that kill `n` on the two end terms of a distinguished triangle add to an
exponent that kills it on the middle term. -/
theorem natTrans_pow_eq_zero_of_distinguished (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (n : F ⟶ F) (T : Triangle C) (hT : T ∈ distTriang C) {r s : ℕ}
    (h₁ : natPow n (T.obj₁⟦(1 : ℤ)⟧) r = 0) (h₂ : natPow n T.obj₂ s = 0) :
    natPow n T.obj₃ (r + s) = 0 := by
  have hFT := F.map_distinguished T hT
  have h0 : (F.mapTriangle.obj T).mor₂ ≫ natPow n T.obj₃ s = 0 := by
    change F.map T.mor₂ ≫ natPow n T.obj₃ s = 0
    rw [natPow_naturality, h₂, zero_comp]
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ hFT (natPow n T.obj₃ s) h0
  have hg' : natPow n T.obj₃ s =
      F.map T.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app T.obj₁ ≫ g := by
    rw [hg]; simp [Functor.mapTriangle]
  rw [natPow_add, hg', ← assoc, ← natPow_naturality, assoc, h₁, zero_comp, comp_zero]

end ExoticS4.Strict
