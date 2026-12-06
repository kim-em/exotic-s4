/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.FiniteRotation
public import ExoticS4.Lib.ArcGroup.Reduction.ComparisonNaturality

/-!
# Rotation of the finite comparison

For X Lemma 7.9 (lines 4898–4909), the tangent cochain of a weight-`w` finite
Hochschild cochain has eigenvalue `2^w` for the genuine differential of rotation.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open CategoryTheory.Limits

namespace ExoticS4.ArcGroup.Reduction

open Unipotent

variable (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FormallySmooth k H]

attribute [local instance] Comodule.trivial

local notation "ArcRotation" => fixedArcKernelCochainRescale k H 2

/-- The finite jet-to-tangent map intertwines the stabilized rotation weight
and the action of the tangent rotation on alternating forms. -/
theorem fixedJetWeight_tangentCE_rotation (N w n : ℕ) (x : (fixedJetWeightComplex k H N w).X n)
    (v : Fin n → TangentLie k (jetKernelHopfAlgebra k H N)) :
    let A := jetKernelHopfAlgebra k H N
    let i := rotationWeightInclusion ArcRotation w ≫ fixedArcKernelInclusion k H
    let j := trivialCochainComplexMap (kernelJetPullback k H N)
    let z : Comodule.Cohomology.cochains k A k n := (pullback.snd i j).f n x
    let β : TangentLie k A [⋀^Fin n]→ₗ[k] TangentScalarModule k A :=
      (hochschildToTangentCE k A).f n z
    let τ := derivationCompLieHom (B := k) (jetKernelRescale k H 2 N)
    β (τ ∘ v) = (2 : k) ^ w • β v := by
  dsimp only
  let A := jetKernelHopfAlgebra k H N
  let i := rotationWeightInclusion ArcRotation w ≫ fixedArcKernelInclusion k H
  let j := trivialCochainComplexMap (kernelJetPullback k H N)
  let z : Comodule.Cohomology.cochains k A k n := (pullback.snd i j).f n x
  let f := jetKernelRescale k H 2 N
  let β : TangentLie k A [⋀^Fin n]→ₗ[k] TangentScalarModule k A :=
      (hochschildToTangentCE k A).f n z
  let τ := derivationCompLieHom (B := k) f
  let e := TrivialLieModule.equiv k (TangentLie k A) k
  have hz : trivialCochainsMap f n z = (2 : k) ^ w • z :=
    (Module.End.mem_eigenspace_iff (f := trivialCochainsMap f n) (x := z)).mp
      (fixedJetWeight_rotation k H N w n x)
  have h := hochschildToTangentCE_pullback f n z
  have h' := congrArg (fun ω : TangentLie k A [⋀^Fin n]→ₗ[k] TangentScalarModule k A ↦ ω v) h
  let F : Comodule.Cohomology.cochains k A k n →ₗ[k]
      TangentLie k A [⋀^Fin n]→ₗ[k] TangentScalarModule k A :=
    ((hochschildToTangentCE k A).f n).hom
  change F (trivialCochainsMap f n z) v = e.symm (e (β (τ ∘ v))) at h'
  rw [hz, map_smul, smul_apply, e.symm_apply_apply] at h'
  exact h'.symm

end ExoticS4.ArcGroup.Reduction
