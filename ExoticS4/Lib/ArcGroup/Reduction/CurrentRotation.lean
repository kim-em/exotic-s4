/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.FiniteRotationTangent

/-!
# Rotation of positive current jets

The intrinsic differential of parameter rotation acts on each mode of the
positive current quotient by its degree, as in X Lemma 7.9 (lines 4898–4909).
-/

@[expose] public noncomputable section

open TauCeti LieAlgebra.SpecialLinear
open scoped Polynomial TensorProduct

namespace ExoticS4.ArcGroup.Reduction

open Unipotent

variable (k : Type) [Field k] (N : ℕ)

local notation "H" => SpecialLinear.coordinateHopfAlgebra k 2
local notation "Q" => TruncatedJetRing k N
local notation "A" => SL2JetKernel k N
local notation "E" => sl2JetKernelLieEquivPositiveMatrices k N
local notation "P" => positiveCurrentJetMatrixEquiv k N

private theorem sl2JetMatrix_eq_tangentMatrix (d : TangentLie k A) :
    ((E d).val : Matrix (Fin 2) (Fin 2) Q) =
      (SpecialLinear.tangentMatrix 2 (jetKernelTangentCoeffMap k H N d) :
        Matrix (Fin 2) (Fin 2) Q) := by
  change (SpecialLinear.tangentLieEquivSl 2 (jetKernelTangentCoeffMap k H N d) :
    Matrix (Fin 2) (Fin 2) Q) = _
  rw [SpecialLinear.tangentLieEquivSl_apply]

/-- On tangent matrices the differential of rotation substitutes the scaled
parameter into each entry. -/
theorem sl2JetTangentMatrix_rescale (r : k) (d : TangentLie k A) :
    ((E (derivationCompLieHom (B := k) (jetKernelRescale k H r N) d)).val :
        Matrix (Fin 2) (Fin 2) Q) =
      ((E d).val : Matrix (Fin 2) (Fin 2) Q).map (jetRescaleCoeff k N r) := by
  rw [sl2JetMatrix_eq_tangentMatrix, sl2JetMatrix_eq_tangentMatrix]
  ext i j
  rw [Matrix.map_apply]
  erw [SpecialLinear.tangentMatrix_apply, SpecialLinear.tangentMatrix_apply]
  exact jetKernelTangentCoeffMap_rescale k N H r d _

/-- The zeroth-degree quotient of any strictly positive mode vanishes. -/
theorem currentJetMode_mem_positive (m : ℕ) (hm : m ≠ 0) (z : sl (Fin 2) k) :
    currentJetProjection k (N + 1) (Polynomial.monomial m (1 : k) ⊗ₜ[k] z) ∈
      PositiveCurrentJet k N := by
  apply LieHom.mem_ker.mpr
  rw [← LieHom.comp_apply, currentJetTruncation_projection]
  change (currentJetIdeal k 1).mkQ _ = 0
  apply (currentJetIdeal k 1).mkQ_eq_zero.mpr
  exact Submodule.subset_span ⟨m, z, Nat.pos_of_ne_zero hm, rfl⟩

/-- On a positive basis mode the differential of the finite rotation acts
by multiplication by the corresponding power of the scale. -/
private theorem sl2JetTangent_rescale_positiveBasisMode (r : k) (m : ℕ) (hm : m ≠ 0) (i : Fin 3) :
    let t : PositiveCurrentJet k N :=
      ⟨currentJetProjection k (N + 1) (Polynomial.monomial m (1 : k) ⊗ₜ[k]
        slFinTwoBasis k i), currentJetMode_mem_positive k N m hm (slFinTwoBasis k i)⟩
    let d := (sl2JetKernelLieEquivPositiveCurrent k N).symm t
    derivationCompLieHom (B := k) (jetKernelRescale k H r N) d = r ^ m • d := by
  dsimp only
  let t : PositiveCurrentJet k N :=
    ⟨currentJetProjection k (N + 1) (Polynomial.monomial m (1 : k) ⊗ₜ[k]
      slFinTwoBasis k i), currentJetMode_mem_positive k N m hm (slFinTwoBasis k i)⟩
  let d := (sl2JetKernelLieEquivPositiveCurrent k N).symm t
  change derivationCompLieHom (B := k) (jetKernelRescale k H r N) d = r ^ m • d
  have h : E d = P t := by
    apply (P).symm.injective
    change sl2JetKernelLieEquivPositiveCurrent k N d = (P).symm (P t)
    rw [(P).symm_apply_apply, (sl2JetKernelLieEquivPositiveCurrent k N).apply_symm_apply]
  apply (E).injective
  apply Subtype.ext
  apply Subtype.ext
  change ((E (derivationCompLieHom (B := k) (jetKernelRescale k H r N) d)).val :
      Matrix (Fin 2) (Fin 2) Q) = ((E (r ^ m • d)).val : Matrix (Fin 2) (Fin 2) Q)
  rw [sl2JetTangentMatrix_rescale k N r d]
  have hs : E (r ^ m • d) = r ^ m • P t := (map_smul E _ _).trans (congrArg (_ • ·) h)
  rw [hs, h]
  exact currentJetMatrixEquiv_mode_rescale k N m r i

/-- A positive current mode with an arbitrary trace-zero coefficient. -/
def positiveCurrentJetMode (m : ℕ) (hm : m ≠ 0) : sl (Fin 2) k →ₗ[k] PositiveCurrentJet k N :=
  ((currentJetProjection k (N + 1)).toLinearMap.comp (TensorProduct.mk k _ _
    (Polynomial.monomial m (1 : k)))).codRestrict _ (currentJetMode_mem_positive k N m hm)

/-- Intrinsic rotation scales each positive special-linear current mode. -/
theorem sl2JetTangent_rescale_positiveMode (r : k) (m : ℕ) (hm : m ≠ 0)
    (z : sl (Fin 2) k) :
    let d := (sl2JetKernelLieEquivPositiveCurrent k N).symm (positiveCurrentJetMode k N m hm z)
    derivationCompLieHom (B := k) (jetKernelRescale k H r N) d = r ^ m • d := by
  let l := (sl2JetKernelLieEquivPositiveCurrent k N).symm.toLinearEquiv.toLinearMap.comp
    (positiveCurrentJetMode k N m hm)
  let τ := derivationCompLieHom (B := k) (jetKernelRescale k H r N)
  have h : τ.toLinearMap.comp l = (LinearMap.lsmul k (TangentLie k A) (r ^ m)).comp l := by
    apply (slFinTwoBasis k).ext
    intro i
    exact sl2JetTangent_rescale_positiveBasisMode k N r m hm i
  exact LinearMap.congr_fun h z

end ExoticS4.ArcGroup.Reduction
