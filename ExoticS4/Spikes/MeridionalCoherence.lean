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

end ExoticS4.Spikes.MeridionalCoherence
