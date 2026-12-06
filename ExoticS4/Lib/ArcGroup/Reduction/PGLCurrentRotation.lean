/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.EtaleRotation
public import ExoticS4.Lib.ArcGroup.Reduction.CurrentRotation

/-!
# Rotation of projective positive currents

Transport the positive-current mode rotation through the finite central
isogeny, for the characteristic-zero part of X Lemma 7.9 (lines 4830–4913).
-/

@[expose] public noncomputable section

open TauCeti LieAlgebra.SpecialLinear

namespace ExoticS4.ArcGroup.Reduction

open Unipotent

variable (k : Type) [Field k] [CharZero k] (N : ℕ)

local notation "G" => ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k
local notation "H" => SpecialLinear.coordinateHopfAlgebra k 2
local notation "E" => pgl2JetKernelEquivSL2 k N
local notation "P" => pgl2JetKernelLieEquivPositiveCurrent k N
local notation "S" => sl2JetKernelLieEquivPositiveCurrent k N
local notation "T" => derivationCompLieHom (B := k) (BialgEquiv.toBialgHom (BialgEquiv.symm E))

private theorem pgl2ToSL2_rescale (r : k) :
    (T).comp (derivationCompLieHom (B := k) (jetKernelRescale k G r N)) =
      (derivationCompLieHom (B := k) (jetKernelRescale k H r N)).comp T := by
  have h : (E).toBialgHom.comp (jetKernelRescale k G r N) =
      (jetKernelRescale k H r N).comp (E).toBialgHom :=
    etaleJetKernelEquiv_comp_rescale k G H N (SpecialLinear.conjugationMap 2 k).hom
      (sl2ConjugationMap_etale k).formallyEtale r
  rw [← derivationCompLieHom_comp, ← derivationCompLieHom_comp]
  congr 1
  calc
    (jetKernelRescale k G r N).comp (E).symm.toBialgHom =
        ((E).symm.toBialgHom.comp ((E).toBialgHom.comp (jetKernelRescale k G r N))).comp
          (E).symm.toBialgHom := by
            rw [← BialgHom.comp_assoc, (E).symm_comp, BialgHom.id_comp]
    _ = (E).symm.toBialgHom.comp (jetKernelRescale k H r N) := by
      rw [h, BialgHom.comp_assoc, BialgHom.comp_assoc, (E).comp_symm, BialgHom.comp_id]

/-- Intrinsic rotation scales each positive projective-linear current mode. -/
theorem pgl2JetTangent_rescale_positiveMode (r : k) (m : ℕ) (hm : m ≠ 0)
    (z : sl (Fin 2) k) :
    let d := (P).symm (positiveCurrentJetMode k N m hm z)
    derivationCompLieHom (B := k) (jetKernelRescale k G r N) d = r ^ m • d := by
  dsimp only
  let v := positiveCurrentJetMode k N m hm z
  let d := (P).symm v
  have h (x : TangentLie k (PGL2JetKernel k N)) : P x = S (T x) := rfl
  have hd : T d = (S).symm v := (S).injective
    ((h d).symm.trans (((P).apply_symm_apply v).trans ((S).apply_symm_apply v).symm))
  let τ := derivationCompLieHom (B := k) (jetKernelRescale k G r N)
  let σ := derivationCompLieHom (B := k) (jetKernelRescale k H r N)
  have hrot : T (τ d) = σ (T d) :=
    DFunLike.congr_fun (pgl2ToSL2_rescale k N r) d
  apply (P).injective
  change P (τ d) = P (r ^ m • d)
  have hs : T (r ^ m • d) = r ^ m • T d := map_smul T (r ^ m) d
  rw [h (τ d), h (r ^ m • d), hrot, hs, hd]
  exact congrArg S (sl2JetTangent_rescale_positiveMode k N r m hm z)

end ExoticS4.ArcGroup.Reduction
