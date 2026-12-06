module

public import ExoticS4.Lib.Annular.TiltingSummand
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# A pairwise comparison need not preserve stacking

A unital isomorphism of the Hom complex of a one-object dg category can
fail the composition test for a meridional gluing functor (X 3934–3937,
3982–3993). The example tests the weaker Lean interface.
-/

public noncomputable section

namespace ExoticS4.Spikes.MeridionalCoherence

open DGCat Matrix TensorProduct

local notation "A" => Matrix (Fin 2) (Fin 2) ℚ
local notation "C" => DGCat.ofAlgebra (k := ℚ) A

/-- Transposition of the ordinary matrix Hom in bidegree zero. -/
def comparison : GComplex.Hom ((C).Hom () ()) ((C).Hom () ()) :=
  Annular.ordinaryMap (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℚ ℚ).toLinearMap

theorem comparison_quasiIso : comparison.QuasiIso :=
  comparison.quasiIso_of_bijective (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℚ ℚ).bijective

theorem comparison_unit : comparison.f ((C).id ()) = (C).id () := Matrix.transpose_one

/-- The two elementary matrices give different diagonal idempotents on
the two sides of the composition square. -/
theorem comparison_fails_composition :
    ∃ f g, comparison.f ((C).compL () () () g f) ≠
      (C).compL () () () (comparison.f g) (comparison.f f) := by
  let f : A := !![0, 1; 0, 0]
  let g : A := !![0, 0; 1, 0]
  refine ⟨f, g, ?_⟩
  change (LinearMap.mul' ℚ A (g ⊗ₜ[ℚ] f))ᵀ ≠ LinearMap.mul' ℚ A (gᵀ ⊗ₜ[ℚ] fᵀ)
  rw [LinearMap.mul'_apply, LinearMap.mul'_apply]
  intro eqn
  have h := congrArg (fun m : A => m 0 0) eqn
  norm_num [Matrix.mul_apply, Fin.sum_univ_two, f, g] at h

/-- Fixing the two idempotents individually still fails to identify the
two-sided Hom corner (X 1758–1760, 3949–3951). Transposition exchanges
the source and target corners of an off-diagonal matrix. -/
theorem comparison_fails_projector_corner :
    let τ : A →ₗ[ℚ] A := comparison.f
    ∃ p q f : A, p * p = p ∧ q * q = q ∧ τ p = p ∧ τ q = q ∧
      τ (q * f * p) ≠ q * τ f * p := by
  let p : A := !![1, 0; 0, 0]
  let q : A := !![0, 0; 0, 1]
  let f : A := !![0, 0; 1, 0]
  refine ⟨p, q, f, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [p, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [q, Matrix.mul_apply, Fin.sum_univ_two]
  · change pᵀ = p
    decide
  · change qᵀ = q
    decide
  · change (q * f * p)ᵀ ≠ q * fᵀ * p
    intro eqn
    have h := congrArg (fun M : A => M 0 1) eqn
    norm_num [p, q, f, Matrix.mul_apply, Fin.sum_univ_two] at h

end ExoticS4.Spikes.MeridionalCoherence
