module

public import Mathlib.LinearAlgebra.Projectivization.Action
public import TauCeti.LinearAlgebra.Projectivization.MultipleTransitivity

/-!
# Normalizing the projective permutation attached to an automorphism of PSL₂

Left composition by an invertible matrix can fix the images of zero, one,
and infinity. The resulting permutation still intertwines the projective
special linear action, since conjugation preserves determinant one (X 1553–1555).
-/

@[expose] public section

namespace ExoticS4.Characters.ProjectiveNormalizer

open Matrix Projectivization
open scoped MatrixGroups LinearAlgebra.Projectivization OnePoint

variable {F : Type*} [Field F]

local notation "P¹" => ℙ F (Fin 2 → F)

/-- The determinant-one lift of the conjugate by a general linear matrix. -/
def conjugateSL (c : GL (Fin 2) F) (g : SL(2, F)) : SL(2, F) :=
  SpecialLinearGroup.toGLKerEquiv.symm
    ⟨c * SpecialLinearGroup.toGL g * c⁻¹, by
      simp [MonoidHom.mem_ker, map_mul, map_inv, SpecialLinearGroup.coeToGL_det]⟩

/-- The selected lift has the usual conjugation formula in the general linear group. -/
theorem conjugateSL_toGL (c : GL (Fin 2) F) (g : SL(2, F)) :
    SpecialLinearGroup.toGL (conjugateSL c g) = c * SpecialLinearGroup.toGL g * c⁻¹ :=
  Units.ext rfl

private theorem toGL_smul_point (g : SL(2, F)) (P : P¹) :
    SpecialLinearGroup.toGL g • P = g • P := by
  induction P using Projectivization.ind with | h v hv => rfl

/-- Conjugating a determinant-one lift intertwines its projective action with
left translation by the chosen frame matrix. -/
theorem conjugateSL_smul_point (c : GL (Fin 2) F) (g : SL(2, F)) (P : P¹) :
    (conjugateSL c g : PSL(2, F)) • (c • P) = c • ((g : PSL(2, F)) • P) := by
  simp only [ProjectiveSpecialLinearGroup.smul_proj_mk, ← toGL_smul_point,
    conjugateSL_toGL, mul_smul, inv_smul_smul]

/-- Postcomposition by an invertible matrix preserves the forward normalization
condition on the projective special linear action. -/
theorem postcompose_GL_intertwines (τ : Equiv.Perm P¹)
    (hτ : ∀ g : PSL(2, F), ∃ g' : PSL(2, F), ∀ P : P¹, τ (g • P) = g' • τ P)
    (c : GL (Fin 2) F) (g : PSL(2, F)) :
    ∃ g' : PSL(2, F), ∀ P : P¹, c • τ (g • P) = g' • (c • τ P) := by
  obtain ⟨g', hg'⟩ := hτ g
  obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(2, F)) g'
  exact ⟨conjugateSL c s, fun P ↦ (congrArg (c • ·) (hg' P)).trans
    (conjugateSL_smul_point c s (τ P)).symm⟩

/-- A projective-line permutation intertwining the PSL₂ action admits a GL₂
postcomposition fixing `[0:1]`, `[1:1]`, and `[1:0]` and still intertwining that action. -/
theorem exists_normalizing_frame (τ : Equiv.Perm P¹)
    (hτ : ∀ g : PSL(2, F), ∃ g' : PSL(2, F), ∀ P : P¹, τ (g • P) = g' • τ P) :
    ∃ c : GL (Fin 2) F,
      let σ := τ.trans (MulAction.toPerm c)
      σ (mk F ![0, 1] (by simp)) = mk F ![0, 1] (by simp) ∧
      σ (mk F ![1, 1] (by simp)) = mk F ![1, 1] (by simp) ∧
      σ (mk F ![1, 0] (by simp)) = mk F ![1, 0] (by simp) ∧
      ∀ g : PSL(2, F), ∃ g' : PSL(2, F), ∀ P : P¹, σ (g • P) = g' • σ P := by
  classical
  let e := OnePoint.equivProjectivization F
  have hn {x y : OnePoint F} (h : x ≠ y) : τ (e x) ≠ τ (e y) := τ.injective.ne (e.injective.ne h)
  obtain ⟨c, hinf, h₀, h₁⟩ := exists_smul_eq_zero_infty_one
    (hn (x := ∞) (y := ((0 : F) : OnePoint F)) (by simp))
    (hn (x := ∞) (y := ((1 : F) : OnePoint F)) (by simp))
    (hn (x := ((0 : F) : OnePoint F)) (y := ((1 : F) : OnePoint F)) (by simp))
  exact ⟨c, h₀, h₁, hinf, postcompose_GL_intertwines τ hτ c⟩

end ExoticS4.Characters.ProjectiveNormalizer
