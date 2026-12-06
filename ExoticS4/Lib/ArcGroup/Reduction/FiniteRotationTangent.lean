/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.FiniteRotation
public import ExoticS4.Lib.ArcGroup.Unipotent.CurrentJetTangent

/-!
# Tangent rotation of finite congruence kernels

The differential of finite rotation rescales the truncated coefficients of the
intrinsic tangent Lie algebra in X Lemma 7.9 (lines 4898–4909).
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti WithConv TrivSqZeroExt
open scoped Polynomial TensorProduct

namespace ExoticS4.ArcGroup.Reduction

open Unipotent

variable (k : Type) [CommRing k] (N : ℕ)

local notation "Q" => TruncatedJetRing k N
local notation "Qε" => TruncatedJetRing (DualNumber k) N
local notation "P" => (Polynomial.X ^ (N + 1) : k[X])
local notation "Pε" => (Polynomial.X ^ (N + 1) : (DualNumber k)[X])

/-- Dual-number base change places the truncated variable in the scalar summand. -/
theorem jetDualCoefficientEquiv_root :
    jetDualCoefficientEquiv k N (AdjoinRoot.root Pε) =
      TrivSqZeroExt.inl (AdjoinRoot.root P) := by
  let e := AdjoinRoot.tensorXPowAlgEquiv k (DualNumber k) (N + 1)
  change dualNumberAlgebraTensorAlgEquiv k k Q (e.symm (AdjoinRoot.root Pε)) = _
  rw [← AdjoinRoot.tensorXPowAlgEquiv_root_tmul_one (k := k) (R := DualNumber k),
    e.symm_apply_apply, dualNumberAlgebraTensorAlgEquiv_tmul_one]

/-- Identifying the dual-number coefficient ring maps the two coordinates
of a constant into the two coefficient summands. -/
theorem jetDualCoefficientEquiv_constant (c : DualNumber k) :
    jetDualCoefficientEquiv k N (algebraMap (DualNumber k) Qε c) =
      (⟨algebraMap k Q c.fst, algebraMap k Q c.snd⟩ : DualNumber Q) := by
  let e := AdjoinRoot.tensorXPowAlgEquiv k (DualNumber k) (N + 1)
  change dualNumberAlgebraTensorAlgEquiv k k Q (e.symm (algebraMap (DualNumber k) Qε c)) = _
  rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.tensorXPowAlgEquiv_one_tmul (k := k),
    e.symm_apply_apply]
  apply TrivSqZeroExt.ext
  · rw [dualNumberAlgebraTensorAlgEquiv_tmul_fst, one_mul]
    rfl
  · rw [dualNumberAlgebraTensorAlgEquiv_tmul_snd, one_mul]
    rfl

/-- Rotating the parameter commutes with the dual-number description of the jet algebra. -/
theorem jetDualCoefficientEquiv_rescale (r : k) (x : Qε) :
    jetDualCoefficientEquiv k N (jetRescaleCoeff (DualNumber k) N (algebraMap k _ r) x) =
      (jetRescaleCoeff k N r).dualNumberMap (jetDualCoefficientEquiv k N x) := by
  let F := jetRescaleCoeff (DualNumber k) N (algebraMap k (DualNumber k) r)
  let G := jetRescaleCoeff k N r
  let E := jetDualCoefficientEquiv k N
  have h : E.toAlgHom.comp (F.restrictScalars k) = G.dualNumberMap.comp E.toAlgHom := by
    apply AdjoinRoot.algHom_ext'
    · apply AlgHom.ext
      intro c
      change E (F (algebraMap (DualNumber k) Qε c)) =
        G.dualNumberMap (E (algebraMap (DualNumber k) Qε c))
      rw [F.commutes, jetDualCoefficientEquiv_constant]
      apply TrivSqZeroExt.ext
      · erw [AlgHom.dualNumberMap_fst]
        exact (G.commutes c.fst).symm
      · erw [AlgHom.dualNumberMap_snd]
        exact (G.commutes c.snd).symm
    · change E (F (AdjoinRoot.root Pε)) = G.dualNumberMap (E (AdjoinRoot.root Pε))
      rw [show F (AdjoinRoot.root Pε) = algebraMap k Qε r * AdjoinRoot.root Pε from
        (jetRescaleCoeff_root (DualNumber k) N (algebraMap k (DualNumber k) r)).trans
          (congrArg (· * AdjoinRoot.root Pε)
            (IsScalarTower.algebraMap_apply k (DualNumber k) Qε r).symm)]
      rw [map_mul, E.commutes, jetDualCoefficientEquiv_root,
        algebraMap_eq_inl', inl_mul_inl, AlgHom.dualNumberMap_inl]
      exact congrArg TrivSqZeroExt.inl (jetRescaleCoeff_root k N r).symm
  exact AlgHom.congr_fun h x

variable (H : Type) [CommRing H] [HopfAlgebra k H]

local notation "JetKernel" => jetKernelHopfAlgebra k H N
local notation "FullJet" => HopfAlgebra.jetHopfAlgebra k H (N + 1)

private theorem jetKernelLieEquiv_val (d : TangentLie k JetKernel) :
    (jetKernelLieEquiv k H N d).val =
      derivationCompLieHom (B := k) (jetKernelInclusion k H N) d := by
  have h := CommHopfAlgCat.kernelLieEquiv_apply_coe (B := k)
    (_root_.CommHopfAlgCat.ofHom (jetToFirst k H N)) d
  refine h.trans ?_
  change (jetKernelIdeal k H N).quotientLieHom d = _
  erw [HopfIdeal.quotientLieHom_apply, derivationCompLieHom_apply]
  rfl

/-- Under the coefficient-valued tangent identification, the differential
of the kernel rotation acts by substituting the scaled parameter in each coefficient. -/
theorem jetKernelTangentCoeffMap_rescale (r : k) (d : TangentLie k JetKernel) (a : H) :
    Bialgebra.CounitAlgebra.algEquivSelf k H Q (jetKernelTangentCoeffMap k H N
      (derivationCompLieHom (B := k) (jetKernelRescale k H r N) d) a) =
    jetRescaleCoeff k N r
      (Bialgebra.CounitAlgebra.algEquivSelf k H Q (jetKernelTangentCoeffMap k H N d a)) := by
  have h (D : TangentLie k JetKernel) :
      Bialgebra.CounitAlgebra.algEquivSelf k H Q (jetKernelTangentCoeffMap k H N D a) =
        (jetDualCoefficientEquiv k N
          ((HopfAlgebra.jetPointsMulEquiv k H (DualNumber k) (N + 1)
            (jetKernelPointsInclusion k H (DualNumber k) N
              (bareDerivationEquiv k JetKernel (Multiplicative.ofAdd D)).val)).ofConv a)).snd := by
    change Bialgebra.CounitAlgebra.algEquivSelf k H Q
      (jetTangentLieEquiv k H N (jetKernelLieEquiv k H N D).val a) = _
    rw [jetTangentLieEquiv_snd, jetKernelLieEquiv_val, bareDerivationEquiv_mapDomain,
      ← jetKernelPointsInclusion_apply]
  rw [h, h, bareDerivationEquiv_mapDomain, jetKernelRescale_points k H r N
    (CommAlgCat.of k (DualNumber k)), jetKernelPointsInclusion_rescale, jetPointsMulEquiv_rescale]
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, AlgHom.restrictScalars_apply]
  rw [jetDualCoefficientEquiv_rescale, AlgHom.dualNumberMap_snd]

section CurrentModes

open LieAlgebra.SpecialLinear

variable (F : Type) [Field F] (cutoff m : ℕ) (r : F) (i : Fin 3)

local notation "B" => TruncatedJetRing F cutoff

/-- Substitution multiplies the matrix of the degree-`m` basis current by `r^m`. -/
theorem currentJetMatrixEquiv_mode_rescale :
    let x := currentJetProjection F (cutoff + 1)
      (Polynomial.monomial m (1 : F) ⊗ₜ[F] slFinTwoBasis F i)
    let M : Matrix (Fin 2) (Fin 2) B := currentJetMatrixEquiv F cutoff x
    M.map (jetRescaleCoeff F cutoff r) = r ^ m • M := by
  dsimp only
  rw [currentJetMatrixEquiv_mode]
  ext a b
  have h : jetRescaleCoeff F cutoff r ((slFinTwoBasis B i).val a b) =
      (slFinTwoBasis B i).val a b := by
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp
  have hr (b : B) : r ^ m • b = (algebraMap F B r) ^ m * b := by
    rw [Algebra.smul_def, map_pow]
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, hr, map_mul,
    map_pow, jetRescaleCoeff_root, mul_pow, h, mul_assoc]

end CurrentModes

end ExoticS4.ArcGroup.Reduction
