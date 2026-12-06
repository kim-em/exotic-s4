/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.FiniteRotation
public import ExoticS4.Lib.ArcGroup.Unipotent.EtaleJetKernels

/-!
# Étale transport of finite rotation

The finite congruence kernels of the rank-two groups in X Lemma 7.9
(lines 4830–4913) are identified by the central isogeny. This comparison
commutes with substitution of the scaled parameter.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti WithConv

namespace ExoticS4.ArcGroup.Reduction

open Unipotent

variable (k H K : Type) [CommRing k] [CommRing H] [CommRing K]
  [HopfAlgebra k H] [HopfAlgebra k K] (N : ℕ) (f : H →ₐc[k] K)
  (hf : f.toAlgHom.toRingHom.FormallyEtale)

local notation "J" => jetKernelHopfAlgebra k H N
local notation "L" => jetKernelHopfAlgebra k K N
local notation "e" => etaleJetKernelEquiv k H K N f hf

private theorem etaleJetKernelEquiv_points (A : CommAlgCat k) (p : WithConv (L →ₐ[k] A)) :
    BialgHom.mapDomain (e).toBialgHom p = etaleJetKernelPointsEquiv k H K A N f hf p := by
  let F := CommHopfAlgCat.pointsFunctor (R := k)
  let E := etaleJetKernelPointsIso k H K N f hf
  have h := F.map_preimage
    (X := op (_root_.CommHopfAlgCat.of k L)) (Y := op (_root_.CommHopfAlgCat.of k J)) E.hom
  change F.map ((_root_.CommHopfAlgCat.ofHom (e).toBialgHom).op) = E.hom at h
  have h' := congrArg (fun α ↦ α.app A p) h
  exact h'

private theorem etaleJetKernelPointsEquiv_rescale (r : k) (A : CommAlgCat k)
    (x : WithConv (L →ₐ[k] A)) :
    etaleJetKernelPointsEquiv k H K A N f hf (jetKernelRescalePoints k K r A N x) =
      jetKernelRescalePoints k H r A N (etaleJetKernelPointsEquiv k H K A N f hf x) := by
  let scale := (jetRescaleCoeff A N (algebraMap k A r)).restrictScalars k
  have h (B : Type) [CommRing B] [HopfAlgebra k B]
      (p : WithConv (jetKernelHopfAlgebra k B N →ₐ[k] A)) :
      (jetKernelTruncatedEquiv k B A N (jetKernelRescalePoints k B r A N p)).val =
        AlgHom.mapValue scale (jetKernelTruncatedEquiv k B A N p).val := by
    rw [jetKernelTruncatedEquiv_val, jetKernelPointsInclusion_rescale, jetPointsMulEquiv_rescale,
      jetKernelTruncatedEquiv_val]
  apply (jetKernelTruncatedEquiv k H A N).injective
  apply Subtype.ext
  rw [jetKernelTruncatedEquiv_etaleJetKernelPointsEquiv_val, h, h,
    jetKernelTruncatedEquiv_etaleJetKernelPointsEquiv_val, BialgHom.mapDomain_mapValue_apply]

/-- The finite formally étale comparison intertwines the actual Hopf rotations. -/
theorem etaleJetKernelEquiv_comp_rescale (r : k) :
    (e).toBialgHom.comp (jetKernelRescale k H r N) =
      (jetKernelRescale k K r N).comp (e).toBialgHom := by
  let A := CommAlgCat.of k L
  let p : WithConv (L →ₐ[k] A) := toConv (AlgHom.id k L)
  have h := etaleJetKernelPointsEquiv_rescale k H K N f hf r A p
  rw [← jetKernelRescale_points k H r N A, ← jetKernelRescale_points k K r N A,
    ← etaleJetKernelEquiv_points, ← etaleJetKernelEquiv_points,
    ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp,
    ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp] at h
  apply BialgHom.coe_toAlgHom_injective
  have h' := congrArg ofConv h
  simpa only [BialgHom.mapDomain_apply, p, ofConv_toConv, AlgHom.id_comp] using h'.symm

end ExoticS4.ArcGroup.Reduction
