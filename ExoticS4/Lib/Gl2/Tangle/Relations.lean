/-
Bar-Natan's local relations in the colouring model: the sphere relations.
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Foam

/-!
# Local relations

The cobordism matrices of `ExoticS4.Lib.Gl2.Tangle.Foam` satisfy Bar-Natan's relations. Here:

* `Web.birthMat_mul_deathMat`: a sphere is zero;
* `Web.birthMat_mul_dotMat_mul_deathMat`: a sphere with one dot is the identity.

Together with `X² = T` (`Pigments.dot_mul_dot`) and neck cutting (not yet formalized) these give
the delooping isomorphism behind Reidemeister I.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

open Equiv

variable {C E : Type} {R : Type*} [CommRing R]

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace Web

/-- Extend a colouring to one more arc. -/
def extend (b : Bool) (σ : E → Bool) : Option E → Bool :=
  (Equiv.piOptionEquivProd (β := fun _ => Bool)).symm (b, σ)

@[simp] theorem extend_none (b : Bool) (σ : E → Bool) : extend b σ none = b := rfl

@[simp] theorem extend_comp_some (b : Bool) (σ : E → Bool) : extend b σ ∘ some = σ := rfl

variable [Fintype E] [DecidableEq E]

/-- Summing over the extensions of a colouring. -/
theorem sum_extend (σ : E → Bool) (F : (Option E → Bool) → R) :
    ∑ τ, chi (τ ∘ some = σ) * F τ = F (extend false σ) + F (extend true σ) := by
  have key : ∀ b : Bool, ∑ σ' : E → Bool, chi (extend b σ' ∘ some = σ) * F (extend b σ') =
      F (extend b σ) := by
    intro b
    rw [Finset.sum_eq_single σ]
    · rw [extend_comp_some, chi_pos rfl, one_mul]
    · intro σ' _ h
      rw [extend_comp_some, chi_neg h, zero_mul]
    · intro h
      exact (h (Finset.mem_univ σ)).elim
  rw [← (Equiv.piOptionEquivProd (β := fun _ => Bool)).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]
  exact congrArg₂ (· + ·) (key false) (key true)

variable (P : Pigments R)

theorem _root_.ExoticS4.Gl2.Pigments.inv_sq_add_inv_sq :
    (((P.r false)⁻¹ : Rˣ) : R) ^ 2 + (((P.r true)⁻¹ : Rˣ) : R) ^ 2 = 0 := by
  have ha : (P.r false : R) * ((P.r false)⁻¹ : Rˣ) - 1 = 0 := by
    rw [Units.mul_inv, sub_self]
  have hb : (P.r true : R) * ((P.r true)⁻¹ : Rˣ) - 1 = 0 := by
    rw [Units.mul_inv, sub_self]
  have h := P.sq_add_sq
  linear_combination ((((P.r false)⁻¹ : Rˣ) : R) ^ 2 * (((P.r true)⁻¹ : Rˣ) : R) ^ 2) * h -
    (((P.r false)⁻¹ : Rˣ) : R) ^ 2 * ((P.r true : R) * ((P.r true)⁻¹ : Rˣ) + 1) * hb -
    (((P.r true)⁻¹ : Rˣ) : R) ^ 2 * ((P.r false : R) * ((P.r false)⁻¹ : Rˣ) + 1) * ha

/-- A sphere is zero. -/
theorem birthMat_mul_deathMat (W : Web C E) : W.birthMat P ⬝ W.deathMat P = 0 := by
  ext σ σ'
  have h : ∀ τ : Option E → Bool, W.birthMat P σ τ * W.deathMat P τ σ' =
      chi (τ ∘ some = σ) * (chi (W.Adm σ) * chi (W.Adm σ' ∧ τ ∘ some = σ') *
        (((P.r (τ none))⁻¹ : Rˣ) : R) ^ 2) := by
    intro τ
    rw [birthMat, deathMat, ← chi_mul_chi (W.Adm σ)]
    ring
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun τ _ => h τ, sum_extend, extend_none,
    extend_none, extend_comp_some, extend_comp_some, ← mul_add, P.inv_sq_add_inv_sq, mul_zero]
  rfl

/-- A sphere with one dot is the identity. -/
theorem birthMat_mul_dotMat_mul_deathMat [Invertible (2 : R)] (W : Web C E) :
    (W.birthMat P ⬝ W.addCircle.dotMat P none) ⬝ W.deathMat P = W.proj := by
  ext σ σ'
  have h : ∀ τ : Option E → Bool,
      (W.birthMat P ⬝ W.addCircle.dotMat P none) σ τ * W.deathMat P τ σ' =
      chi (τ ∘ some = σ) * (chi (W.Adm σ) * chi (W.Adm σ' ∧ τ ∘ some = σ') *
        chi (W.addCircle.Adm τ) * ⅟2) := by
    intro τ
    have hu : (P.r (τ none) : R) ^ 2 * (((P.r (τ none))⁻¹ : Rˣ) : R) ^ 2 = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    rw [dotMat, Matrix.mul_diagonal, birthMat, deathMat, ← chi_mul_chi (W.Adm σ), Pigments.dot]
    linear_combination ((chi (W.Adm σ) : R) * chi (τ ∘ some = σ) * chi (W.addCircle.Adm τ) *
      chi (W.Adm σ' ∧ τ ∘ some = σ') * ⅟2) * hu
  have e : ∀ b, (chi (W.addCircle.Adm (extend b σ)) : R) = chi (W.Adm σ) := fun b =>
    chi_congr addCircle_adm
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun τ _ => h τ, sum_extend, extend_comp_some,
    extend_comp_some, e, e, ← mul_add, invOf_two_add_invOf_two, mul_one]
  by_cases hs : σ = σ'
  · subst hs
    rw [proj_apply_self]
    by_cases hA : W.Adm σ
    · rw [chi_pos hA, chi_pos ⟨hA, rfl⟩, one_mul, one_mul]
    · rw [chi_neg hA, zero_mul, zero_mul]
  · rw [proj_apply_ne _ hs, chi_neg (p := W.Adm σ' ∧ σ = σ') fun h => hs h.2, mul_zero, zero_mul]

end Web

end ExoticS4.Gl2.Tangle
