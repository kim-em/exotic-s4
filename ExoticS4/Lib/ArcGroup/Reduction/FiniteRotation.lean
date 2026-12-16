/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.JetWeightComparison
public import ExoticS4.Lib.ArcGroup.Unipotent.SL2JetCoordinates

/-!
# Rotation on finite congruence kernels

Truncated parameter substitution commutes with pullback from jet kernels to arcs
in the fixed-weight comparison for X Lemma 7.9 (lines 4898–4909).
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti WithConv
open scoped Polynomial PowerSeries

namespace ExoticS4.ArcGroup.Reduction

open Unipotent

section Coefficients

variable (R : Type) [CommRing R] (N : ℕ)

local notation "Q" => TruncatedJetRing R N
local notation "J" => PowerSeries.jet R (N + 1)

/-- Substitution preserves the kernel of the finite jet map. -/
theorem jet_ker_rescale (r : R) (x : R⟦X⟧)
    (hx : x ∈ RingHom.ker (J : R⟦X⟧ →+* Q)) : J (PowerSeries.rescaleAlgHom r x) = 0 := by
  apply PowerSeries.jet_eq_zero_iff.mpr
  rw [RingHom.mem_ker, RingHom.coe_coe, PowerSeries.jet_eq_zero_iff] at hx
  refine dvd_trans ?_ (map_dvd (PowerSeries.rescaleAlgHom r) hx)
  rw [map_pow]
  erw [DFunLike.congr_fun (PowerSeries.coe_rescaleAlgHom r) PowerSeries.X]
  rw [PowerSeries.rescale_X, mul_pow]
  exact dvd_mul_left _ _

/-- Rescaling the loop variable commutes with reduction to a finite quotient. -/
def jetRescaleCoeff (r : R) : Q →ₐ[R] Q :=
  (Ideal.Quotient.liftₐ (RingHom.ker (J : R⟦X⟧ →+* Q)) ((J).comp (PowerSeries.rescaleAlgHom r))
    (jet_ker_rescale R N r)).comp
    (Ideal.quotientKerAlgEquivOfSurjective (PowerSeries.jet_surjective (R := R))).symm.toAlgHom

/-- A truncated series can be rescaled before or after projecting to a jet. -/
theorem jetRescaleCoeff_jet (r : R) (x : R⟦X⟧) :
    jetRescaleCoeff R N r (J x) = J (PowerSeries.rescaleAlgHom r x) := by
  rw [jetRescaleCoeff, AlgHom.comp_apply]
  rw [← Ideal.quotientKerAlgEquivOfSurjective_mk (PowerSeries.jet_surjective (R := R)) x,
    AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
  rfl

/-- The truncated variable is multiplied by the rotation parameter. -/
theorem jetRescaleCoeff_root (r : R) :
    jetRescaleCoeff R N r (AdjoinRoot.root (Polynomial.X ^ (N + 1) : R[X])) =
      algebraMap R Q r * AdjoinRoot.root (Polynomial.X ^ (N + 1) : R[X]) := by
  rw [← PowerSeries.jet_X, jetRescaleCoeff_jet]
  erw [DFunLike.congr_fun (PowerSeries.coe_rescaleAlgHom r) PowerSeries.X]
  rw [PowerSeries.rescale_X, map_mul, PowerSeries.C_eq_algebraMap,
    AlgHom.commutes, PowerSeries.jet_X]

/-- Rotation commutes with evaluation of the constant coefficient. -/
theorem truncatedConstantCoeff_jetRescaleCoeff (r : R) (x : Q) :
    truncatedConstantCoeff R N (jetRescaleCoeff R N r x) = truncatedConstantCoeff R N x := by
  obtain ⟨f, rfl⟩ := PowerSeries.jet_surjective x
  rw [jetRescaleCoeff_jet, truncatedConstantCoeff_jet, truncatedConstantCoeff_jet]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  erw [DFunLike.congr_fun (PowerSeries.coe_rescaleAlgHom r) f]
  rw [PowerSeries.coeff_rescale, pow_zero, one_mul]

end Coefficients

section Points

variable (k H : Type) [CommRing k] [CommRing H] [HopfAlgebra k H]
variable (r : k) (R : Type) [CommRing R] [Algebra k R] (N : ℕ)

local notation "E" => HopfAlgebra.jetPointsMulEquiv k H R (N + 1)
local notation "T" => AlgHom.restrictScalars k (jetRescaleCoeff R N (algebraMap k R r))
local notation "JetKernel" => jetKernelHopfAlgebra k H N

/-- Rescaling the truncated loop parameter on finite jet group points. -/
def jetRescaleAmbient :
    WithConv (HopfAlgebra.jetHopfAlgebra k H (N + 1) →ₐ[k] R) →*
      WithConv (HopfAlgebra.jetHopfAlgebra k H (N + 1) →ₐ[k] R) :=
  ((E).symm).toMonoidHom.comp ((AlgHom.mapValue T).comp (MulEquiv.toMonoidHom E))

/-- In the coefficient-ring model the point action is postcomposition by substitution. -/
theorem jetPointsMulEquiv_rescale
    (p : WithConv (HopfAlgebra.jetHopfAlgebra k H (N + 1) →ₐ[k] R)) :
    E (jetRescaleAmbient k H r R N p) = AlgHom.mapValue T (E p) :=
  MulEquiv.apply_symm_apply E _

/-- The ambient action fixes reduction to the constant group. -/
theorem jetRescaleAmbient_reduction
    (p : WithConv (HopfAlgebra.jetHopfAlgebra k H (N + 1) →ₐ[k] R)) :
    jetReductionPoints k H R N (jetRescaleAmbient k H r R N p) =
      jetReductionPoints k H R N p := by
  apply (firstJetPointsEquiv k H R).injective
  rw [firstJetPointsEquiv_reduction, firstJetPointsEquiv_reduction,
    jetPointsMulEquiv_rescale, ← MonoidHom.comp_apply, ← AlgHom.mapValue_comp]
  congr 2
  exact AlgHom.ext (truncatedConstantCoeff_jetRescaleCoeff R N (algebraMap k R r))

set_option maxHeartbeats 800000 in
-- Elaborating the restricted monoid homomorphism unfolds the Weil-restriction carrier.
/-- Rotation acts on the finite congruence kernel over every test algebra. -/
def jetKernelRescalePoints :
    WithConv (JetKernel →ₐ[k] R) →* WithConv (JetKernel →ₐ[k] R) :=
  let e := jetKernelPointsEquiv k H R N
  let g : (jetReductionPoints k H R N).ker →* (jetReductionPoints k H R N).ker :=
    { toFun := fun p ↦ ⟨jetRescaleAmbient k H r R N p.val, by
        rw [MonoidHom.mem_ker, jetRescaleAmbient_reduction]
        exact MonoidHom.mem_ker.mp p.property⟩
      map_one' := by
        apply Subtype.ext
        exact map_one (jetRescaleAmbient k H r R N)
      map_mul' := fun p q ↦ by
        apply Subtype.ext
        exact map_mul (jetRescaleAmbient k H r R N) p.val q.val }
  e.symm.toMonoidHom.comp (g.comp e.toMonoidHom)

/-- Including the finite congruence kernel intertwines the two rotation maps. -/
theorem jetKernelPointsInclusion_rescale (p : WithConv (JetKernel →ₐ[k] R)) :
    jetKernelPointsInclusion k H R N (jetKernelRescalePoints k H r R N p) =
      jetRescaleAmbient k H r R N (jetKernelPointsInclusion k H R N p) := by
  let e := jetKernelPointsEquiv k H R N
  change (e (e.symm ⟨_, _⟩)).val = _
  rw [MulEquiv.apply_symm_apply]
  rfl

variable {S : Type} [CommRing S] [Algebra k S]

local notation "mapJet" φ =>
  AdjoinRoot.mapAlgHom φ (Polynomial.X ^ (N + 1)) (Polynomial.X ^ (N + 1)) (by simp)

/-- Rescaling the coefficient ring of finite jets is natural in the test algebra. -/
theorem jetRescaleCoeff_natural (φ : R →ₐ[k] S) (z : TruncatedJetRing R N) :
    jetRescaleCoeff S N (algebraMap k S r) ((mapJet φ) z) =
      (mapJet φ) (jetRescaleCoeff R N (algebraMap k R r) z) := by
  obtain ⟨f, rfl⟩ := PowerSeries.jet_surjective z
  have hmap (x : R⟦X⟧) :
      (mapJet φ) (PowerSeries.jet R (N + 1) x) =
        PowerSeries.jet S (N + 1) (PowerSeries.map φ.toRingHom x) :=
    PowerSeries.map_jet φ.toRingHom x
  rw [hmap, jetRescaleCoeff_jet, jetRescaleCoeff_jet, hmap]
  apply congrArg (PowerSeries.jet S (N + 1))
  erw [DFunLike.congr_fun (PowerSeries.coe_rescaleAlgHom _),
    DFunLike.congr_fun (PowerSeries.coe_rescaleAlgHom _)]
  exact PowerSeries.rescale_algebraMap_map φ r f

/-- Rotation on the ambient finite jets is natural in the test algebra. -/
theorem jetRescaleAmbient_natural (φ : R →ₐ[k] S)
    (p : WithConv (HopfAlgebra.jetHopfAlgebra k H (N + 1) →ₐ[k] R)) :
    jetRescaleAmbient k H r S N (AlgHom.mapValue φ p) =
      AlgHom.mapValue φ (jetRescaleAmbient k H r R N p) := by
  apply (HopfAlgebra.jetPointsMulEquiv k H S (N + 1)).injective
  rw [jetPointsMulEquiv_rescale, HopfAlgebra.jetPointsMulEquiv_naturality,
    HopfAlgebra.jetPointsMulEquiv_naturality, jetPointsMulEquiv_rescale,
    ← MonoidHom.comp_apply, ← AlgHom.mapValue_comp,
    ← MonoidHom.comp_apply, ← AlgHom.mapValue_comp]
  congr 2
  exact AlgHom.ext (jetRescaleCoeff_natural k r R N φ)

/-- Rotation on the finite congruence kernel is natural in the test algebra. -/
theorem jetKernelRescalePoints_natural (φ : R →ₐ[k] S) (p : WithConv (JetKernel →ₐ[k] R)) :
    jetKernelRescalePoints k H r S N (AlgHom.mapValue φ p) =
      AlgHom.mapValue φ (jetKernelRescalePoints k H r R N p) := by
  apply jetKernelPointsInclusion_injective k H S N
  rw [jetKernelPointsInclusion_rescale, jetKernelPointsInclusion_naturality,
    jetKernelPointsInclusion_naturality, jetKernelPointsInclusion_rescale]
  exact jetRescaleAmbient_natural k H r R N φ _

/-- The natural endomorphism of finite congruence group points defined by rotation. -/
def jetKernelRescalePointsMap :
    HopfAlgebra.pointsFunctor (R := k) (H := JetKernel) ⟶
      HopfAlgebra.pointsFunctor (R := k) (H := JetKernel) where
  app A := GrpCat.ofHom (jetKernelRescalePoints k H r A N)
  naturality {_A _B} f := GrpCat.ext fun p ↦ jetKernelRescalePoints_natural k H r _ N f.hom p

/-- The coordinate Hopf endomorphism obtained by rotating the finite congruence kernel. -/
def jetKernelRescale : JetKernel →ₐc[k] JetKernel :=
  (CommHopfAlgCat.homOfPointsMap (H := _root_.CommHopfAlgCat.of k JetKernel)
    (K := _root_.CommHopfAlgCat.of k JetKernel) (jetKernelRescalePointsMap k H r N)).hom

/-- The Hopf endomorphism acts on test-algebra points as finite parameter substitution. -/
theorem jetKernelRescale_points (A : CommAlgCat k) (p : WithConv (JetKernel →ₐ[k] A)) :
    BialgHom.mapDomain (jetKernelRescale k H r N) p = jetKernelRescalePoints k H r A N p := by
  have h := congrArg (fun α ↦ α.app A p)
    (CommHopfAlgCat.mapPointsFunctor_homOfPointsMap (H := _root_.CommHopfAlgCat.of k JetKernel)
      (K := _root_.CommHopfAlgCat.of k JetKernel) (jetKernelRescalePointsMap k H r N))
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at h
  rw [BialgHom.mapDomain_apply]
  exact h

/-- Truncating an arc after rotating its parameter agrees with rotating its truncated jet. -/
theorem kernelJetPoints_rescale (p : WithConv (arcKernelHopfAlgebra k H →ₐ[k] R)) :
    kernelJetPoints k H N (kernelRescalePoints k H r R p) =
      jetKernelRescalePoints k H r R N (kernelJetPoints k H N p) := by
  apply jetKernelPointsInclusion_injective k H R N
  apply MulEquiv.injective E
  rw [jetKernelPointsInclusion_rescale, jetPointsMulEquiv_rescale,
    jetKernelPointsInclusion_kernelJetPoints, jetKernelPointsInclusion_kernelJetPoints,
    HopfAlgebra.jetPointsMulEquiv_jetProjection, HopfAlgebra.jetPointsMulEquiv_jetProjection,
    kernelArc_kernelRescalePoints]
  apply ofConv_injective
  apply AlgHom.ext
  intro a
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, AlgHom.restrictScalars_apply]
  change PowerSeries.jet R (N + 1)
      (PowerSeries.rescaleAlgHom (algebraMap k R r) ((kernelArc k H p).ofConv a)) =
    jetRescaleCoeff R N (algebraMap k R r)
      (PowerSeries.jet R (N + 1) ((kernelArc k H p).ofConv a))
  exact (jetRescaleCoeff_jet R N (algebraMap k R r) ((kernelArc k H p).ofConv a)).symm

/-- Finite-jet pullback to arcs intertwines the two coordinate rotation maps. -/
theorem kernelJetPullback_comp_rescale :
    (kernelJetPullback k H N).comp (jetKernelRescale k H r N) =
      (kernelRescale k H r).comp (kernelJetPullback k H N) := by
  let J := arcKernelHopfAlgebra k H
  let A := CommAlgCat.of k J
  let p : WithConv (J →ₐ[k] J) := toConv (AlgHom.id k J)
  have h := kernelJetPoints_rescale k H r J N p
  rw [← kernelRescale_points k H r A p, ← kernelJetPullback_points k H A,
    ← jetKernelRescale_points k H r N A, ← kernelJetPullback_points k H A,
    ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp,
    ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp] at h
  apply BialgHom.coe_toAlgHom_injective
  have hh := congrArg ofConv h.symm
  simp only [BialgHom.mapDomain_apply, ofConv_toConv] at hh
  change (AlgHom.id k J).comp ((kernelJetPullback k H N).comp
      (jetKernelRescale k H r N)).toAlgHom =
    (AlgHom.id k J).comp ((kernelRescale k H r).comp (kernelJetPullback k H N)).toAlgHom at hh
  rw [AlgHom.id_comp, AlgHom.id_comp] at hh
  exact hh

end Points

section Weight

open CategoryTheory.Limits

variable (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FormallySmooth k H]

attribute [local instance] Comodule.trivial

local notation "ArcRotation" => fixedArcKernelCochainRescale k H 2

/-- The finite cochain underlying a fixed-weight jet cochain is an eigenvector for the
genuine finite Hopf rotation. This applies at any cutoff at which the cochain is given. -/
theorem fixedJetWeight_rotation (N w n : ℕ) (x : (fixedJetWeightComplex k H N w).X n) :
    let i := rotationWeightInclusion ArcRotation w ≫ fixedArcKernelInclusion k H
    let j := trivialCochainComplexMap (kernelJetPullback k H N)
    let z : Comodule.hochschildCochains k (jetKernelHopfAlgebra k H N) k n :=
      (pullback.snd i j).f n x
    z ∈ rotationWeight (trivialCochainsMap (jetKernelRescale k H 2 N) n) w := by
  dsimp only
  let i := rotationWeightInclusion ArcRotation w ≫ fixedArcKernelInclusion k H
  let j := trivialCochainComplexMap (kernelJetPullback k H N)
  let y := (pullback.fst i j).f n x
  let z : Comodule.hochschildCochains k (jetKernelHopfAlgebra k H N) k n :=
      (pullback.snd i j).f n x
  let p := trivialCochainsMap (kernelJetPullback k H N) n
  let a := trivialCochainsMap (kernelRescale k H 2) n
  let b := trivialCochainsMap (jetKernelRescale k H 2 N) n
  have hy : y.val.val = p z := DFunLike.congr_fun
    (congrArg (fun f ↦ (f.f n).hom) (pullback.condition (f := i) (g := j))) x
  have hm : p z ∈ rotationWeight a w := hy ▸
    fixedArcKernelRotationWeight_coe k H n w y.property
  have hc : p ∘ₗ b = a ∘ₗ p := by
    rw [← trivialCochainsMap_comp, ← trivialCochainsMap_comp, kernelJetPullback_comp_rescale]
  rw [Module.End.mem_eigenspace_iff] at hm
  change z ∈ Module.End.eigenspace b ((2 : k) ^ w)
  apply Module.End.mem_eigenspace_iff.mpr
  apply trivialCochainsMap_injective _ (kernelJetPullback_injective k H N) n
  change p (b z) = p ((2 : k) ^ w • z)
  exact (LinearMap.congr_fun hc z).trans (hm.trans (map_smul p _ _).symm)

end Weight

end ExoticS4.ArcGroup.Reduction
