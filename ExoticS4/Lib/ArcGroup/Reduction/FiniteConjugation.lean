/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.RotationInvariants
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct.Contraction

/-!
# Constant conjugation on the finite congruence kernels

The constant group acts on finite jets by inverse conjugation, compatibly
with the arc-kernel action used in X Lemma 7.9 (lines 4830–4913).
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti WithConv
open scoped PowerSeries TensorProduct

namespace ExoticS4.ArcGroup.Reduction

open Unipotent

variable (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H]

local notation "ArcKernel" => arcKernelHopfAlgebra k H
variable (N : ℕ) (R : Type) [CommRing R] [Algebra k R]

local notation "J" => jetKernelHopfAlgebra k H N

/-- Inclusion of constant group points into the ambient finite jets. -/
def constantJetPoints :=
  (HopfAlgebra.jetProjection k H R (N + 1)).comp (HopfAlgebra.constantPositiveLoop k H R)

variable {R}

theorem constantJetPoints_natural {S : Type} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (g : WithConv (H →ₐ[k] R)) :
    constantJetPoints k H N S (AlgHom.mapValue φ g) =
      AlgHom.mapValue φ (constantJetPoints k H N R g) := by
  change HopfAlgebra.jetProjection k H S (N + 1)
      (HopfAlgebra.constantPositiveLoop k H S (AlgHom.mapValue φ g)) =
    AlgHom.mapValue φ (HopfAlgebra.jetProjection k H R (N + 1)
      (HopfAlgebra.constantPositiveLoop k H R g))
  rw [← HopfAlgebra.jetProjection_naturality]
  congr 1
  apply ofConv_injective
  ext a
  simp [AlgHom.mapValue_apply, PowerSeries.mapAlgHom_apply, PowerSeries.map_C]

/-- Inverse conjugation by a constant preserves the kernel of jet evaluation. -/
def jetKernelConjugatePoints (g : WithConv (H →ₐ[k] R)) :
    WithConv (J →ₐ[k] R) →* WithConv (J →ₐ[k] R) :=
  let e := jetKernelPointsEquiv k H R N
  let c := constantJetPoints k H N R g
  let φ := (MulAut.conj c⁻¹).toMonoidHom
  let f := (φ.comp (jetReductionPoints k H R N).ker.subtype).codRestrict
    (jetReductionPoints k H R N).ker fun p => by
      change jetReductionPoints k H R N (c⁻¹ * p.val * c⁻¹⁻¹) = 1
      rw [map_mul, map_mul, MonoidHom.mem_ker.mp p.property, mul_one,
        map_inv (jetReductionPoints k H R N) c⁻¹, mul_inv_cancel]
  e.symm.toMonoidHom.comp (f.comp e.toMonoidHom)

/-- In the ambient jets the point action is inverse conjugation. -/
theorem jetKernelPointsInclusion_conjugate (g : WithConv (H →ₐ[k] R))
    (x : WithConv (J →ₐ[k] R)) :
    jetKernelPointsInclusion k H R N (jetKernelConjugatePoints k H N g x) =
      (constantJetPoints k H N R g)⁻¹ * jetKernelPointsInclusion k H R N x *
        constantJetPoints k H N R g := by
  let e := jetKernelPointsEquiv k H R N
  change (e (e.symm _)).val = _
  rw [MulEquiv.apply_symm_apply]
  change (constantJetPoints k H N R g)⁻¹ * jetKernelPointsInclusion k H R N x *
      (constantJetPoints k H N R g)⁻¹⁻¹ = _
  exact congrArg (fun y =>
    (constantJetPoints k H N R g)⁻¹ * jetKernelPointsInclusion k H R N x * y)
    (inv_inv (constantJetPoints k H N R g))

/-- The point action is natural in the value algebra, including nonreduced algebras. -/
theorem jetKernelConjugatePoints_natural {S : Type} [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (g : WithConv (H →ₐ[k] R)) (x : WithConv (J →ₐ[k] R)) :
    jetKernelConjugatePoints k H N (AlgHom.mapValue φ g) (AlgHom.mapValue φ x) =
      AlgHom.mapValue φ (jetKernelConjugatePoints k H N g x) := by
  apply jetKernelPointsInclusion_injective k H S N
  simp only [jetKernelPointsInclusion_conjugate, jetKernelPointsInclusion_naturality,
    constantJetPoints_natural, map_mul]
  exact congrArg (fun y => y * AlgHom.mapValue φ (jetKernelPointsInclusion k H R N x) *
    AlgHom.mapValue φ (constantJetPoints k H N R g))
    (map_inv (AlgHom.mapValue φ) (constantJetPoints k H N R g)).symm

/-- Truncation of arcs intertwines the constant action over every test algebra. -/
theorem kernelJetPoints_constantAct (A : CommAlgCat k)
    (g : WithConv (H →ₐ[k] A)) (x : WithConv (ArcKernel →ₐ[k] A)) :
    kernelJetPoints k H N (arcKernelConstantAct k H A x g) =
      jetKernelConjugatePoints k H N g (kernelJetPoints k H N x) := by
  apply jetKernelPointsInclusion_injective k H A N
  rw [jetKernelPointsInclusion_conjugate, jetKernelPointsInclusion_kernelJetPoints,
    jetKernelPointsInclusion_kernelJetPoints, kernelArc_constantAct, map_mul, map_mul, map_inv]
  rfl

/-- The coordinate map for the constant action, evaluated on the universal
finite kernel point and the universal constant group point. -/
def jetKernelConstantCoactAlgHom : J →ₐ[k] J ⊗[k] H :=
  (jetKernelConjugatePoints k H N
    (toConv (Algebra.TensorProduct.includeRight : H →ₐ[k] J ⊗[k] H))
    (toConv Algebra.TensorProduct.includeLeft)).ofConv

theorem comp_jetKernelConstantCoact (ψ : J ⊗[k] H →ₐ[k] R) :
    toConv (ψ.comp (jetKernelConstantCoactAlgHom k H N)) =
      jetKernelConjugatePoints k H N
        (toConv (ψ.comp Algebra.TensorProduct.includeRight))
        (toConv (ψ.comp Algebra.TensorProduct.includeLeft)) := by
  let x : WithConv (J →ₐ[k] J ⊗[k] H) := toConv Algebra.TensorProduct.includeLeft
  let g : WithConv (H →ₐ[k] J ⊗[k] H) := toConv Algebra.TensorProduct.includeRight
  simpa only [jetKernelConstantCoactAlgHom, AlgHom.mapValue_apply, ofConv_toConv, x, g] using
    (jetKernelConjugatePoints_natural k H N ψ g x).symm

/-- The coaction on finite kernel functions is the restriction of the arc-kernel coaction. -/
theorem kernelJetPullback_constantCoact :
    (constantKernelCoactAlgHom k H).comp (kernelJetPullback k H N).toAlgHom =
      (Algebra.TensorProduct.map (kernelJetPullback k H N).toAlgHom (AlgHom.id k H)).comp
        (jetKernelConstantCoactAlgHom k H N) := by
  let A := CommAlgCat.of k (ArcKernel ⊗[k] H)
  let x : WithConv (ArcKernel →ₐ[k] A) := toConv Algebra.TensorProduct.includeLeft
  let g : WithConv (H →ₐ[k] A) := toConv Algebra.TensorProduct.includeRight
  have h : toConv (constantKernelCoactAlgHom k H) = arcKernelConstantAct k H A x g := by
    simpa only [AlgHom.id_comp] using comp_constantKernelCoact k H A (AlgHom.id k _)
  apply toConv_injective
  rw [comp_jetKernelConstantCoact, Algebra.TensorProduct.map_comp_includeLeft,
    Algebra.TensorProduct.map_comp_includeRight, AlgHom.comp_id,
    ← BialgHom.mapDomain_apply, h]
  change BialgHom.mapDomain (kernelJetPullback k H N) (arcKernelConstantAct k H A x g) =
    jetKernelConjugatePoints k H N g (toConv (Algebra.TensorProduct.includeLeft.comp _))
  rw [kernelJetPullback_points, kernelJetPoints_constantAct]
  congr 1
  simpa only [BialgHom.mapDomain_apply, x, ofConv_toConv] using
    (kernelJetPullback_points k H A N x).symm

private theorem mapValue_algebraOfId {A B : Type} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (f : A →ₐ[k] B) (g : WithConv (H →ₐ[k] k)) :
    AlgHom.mapValue f (AlgHom.mapValue (Algebra.ofId k A) g) =
      AlgHom.mapValue (Algebra.ofId k B) g := by
  rw [← MonoidHom.comp_apply, ← AlgHom.mapValue_comp,
    show f.comp (Algebra.ofId k A) = Algebra.ofId k B from AlgHom.ext f.commutes]

/-- Conjugation by a rational constant point is natural on finite-kernel points. -/
def jetKernelConjugationPointsMap (g : WithConv (H →ₐ[k] k)) :
    HopfAlgebra.pointsFunctor (R := k) (H := J) ⟶ HopfAlgebra.pointsFunctor (R := k) (H := J) where
  app A := GrpCat.ofHom (jetKernelConjugatePoints k H N (AlgHom.mapValue (Algebra.ofId k A) g))
  naturality {A B} f := GrpCat.ext fun x => by
    change WithConv (J →ₐ[k] A) at x
    change jetKernelConjugatePoints k H N (AlgHom.mapValue (Algebra.ofId k B) g)
        (AlgHom.mapValue f.hom x) =
      AlgHom.mapValue f.hom
        (jetKernelConjugatePoints k H N (AlgHom.mapValue (Algebra.ofId k A) g) x)
    rw [← mapValue_algebraOfId k H f.hom g, jetKernelConjugatePoints_natural]

/-- Conjugation by a rational constant point, represented on finite-kernel functions. -/
def jetKernelConjugation (g : WithConv (H →ₐ[k] k)) : J →ₐc[k] J :=
  (CommHopfAlgCat.homOfPointsMap (H := _root_.CommHopfAlgCat.of k J)
    (K := _root_.CommHopfAlgCat.of k J) (jetKernelConjugationPointsMap k H N g)).hom

theorem jetKernelConjugation_points (g : WithConv (H →ₐ[k] k)) (A : CommAlgCat k)
    (x : WithConv (J →ₐ[k] A)) :
    BialgHom.mapDomain (jetKernelConjugation k H N g) x =
      jetKernelConjugatePoints k H N (AlgHom.mapValue (Algebra.ofId k A) g) x := by
  have h := congrArg (fun α => α.app A x) (CommHopfAlgCat.mapPointsFunctor_homOfPointsMap
    (H := _root_.CommHopfAlgCat.of k J) (K := _root_.CommHopfAlgCat.of k J)
    (jetKernelConjugationPointsMap k H N g))
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at h
  rw [BialgHom.mapDomain_apply]
  exact h

/-- Inverse conjugation of arc-kernel points is a group homomorphism. -/
def arcKernelConjugatePoints (A : CommAlgCat k) (g : WithConv (H →ₐ[k] A)) :
    WithConv (ArcKernel →ₐ[k] A) →* WithConv (ArcKernel →ₐ[k] A) where
  toFun x := arcKernelConstantAct k H A x g
  map_one' := by
    apply kernelArc_injective k H
    rw [kernelArc_constantAct]
    have h : kernelArc k H (1 : WithConv (ArcKernel →ₐ[k] A)) = 1 :=
      (congrArg (HopfAlgebra.positiveLoopPointsMulEquiv k H A)
        (map_one (BialgHom.mapDomain (arcKernelInclusion k H)))).trans (map_one _)
    rw [h, mul_one, inv_mul_cancel]
  map_mul' x y := by
    apply kernelArc_injective k H
    have hmul (a b : WithConv (ArcKernel →ₐ[k] A)) :
        kernelArc k H (a * b) = kernelArc k H a * kernelArc k H b := by
      simp only [kernelArc, map_mul]
    rw [kernelArc_constantAct, hmul, hmul, kernelArc_constantAct, kernelArc_constantAct]
    group

/-- Conjugation by a rational constant point is natural on the arc kernel. -/
def arcKernelConjugationPointsMap (g : WithConv (H →ₐ[k] k)) :
    HopfAlgebra.pointsFunctor (R := k) (H := ArcKernel) ⟶
      HopfAlgebra.pointsFunctor (R := k) (H := ArcKernel) where
  app A := GrpCat.ofHom
    (arcKernelConjugatePoints k H A (AlgHom.mapValue (Algebra.ofId k A) g))
  naturality {A B} f := GrpCat.ext fun x => by
    change WithConv (ArcKernel →ₐ[k] A) at x
    change arcKernelConstantAct k H B (AlgHom.mapValue f.hom x)
      (AlgHom.mapValue (Algebra.ofId k B) g) =
      AlgHom.mapValue f.hom (arcKernelConstantAct k H A x
        (AlgHom.mapValue (Algebra.ofId k A) g))
    symm
    unfold arcKernelConstantAct
    rw [SplitKernel.act_mapValue, ← BialgHom.mapDomain_mapValue_apply, mapValue_algebraOfId]

/-- Conjugation by a rational constant point, represented on arc-kernel functions. -/
def arcKernelConjugation (g : WithConv (H →ₐ[k] k)) : ArcKernel →ₐc[k] ArcKernel :=
  (CommHopfAlgCat.homOfPointsMap (H := _root_.CommHopfAlgCat.of k ArcKernel)
    (K := _root_.CommHopfAlgCat.of k ArcKernel) (arcKernelConjugationPointsMap k H g)).hom

theorem arcKernelConjugation_points (g : WithConv (H →ₐ[k] k)) (A : CommAlgCat k)
    (x : WithConv (ArcKernel →ₐ[k] A)) :
    BialgHom.mapDomain (arcKernelConjugation k H g) x =
      arcKernelConstantAct k H A x (AlgHom.mapValue (Algebra.ofId k A) g) := by
  have h := congrArg (fun α => α.app A x) (CommHopfAlgCat.mapPointsFunctor_homOfPointsMap
    (H := _root_.CommHopfAlgCat.of k ArcKernel) (K := _root_.CommHopfAlgCat.of k ArcKernel)
    (arcKernelConjugationPointsMap k H g))
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at h
  rw [BialgHom.mapDomain_apply]
  exact h

/-- Pullback from jets to arcs commutes with the Hopf endomorphisms of constant conjugation. -/
theorem kernelJetPullback_conjugation (g : WithConv (H →ₐ[k] k)) :
    (arcKernelConjugation k H g).comp (kernelJetPullback k H N) =
      (kernelJetPullback k H N).comp (jetKernelConjugation k H N g) := by
  let A := CommAlgCat.of k ArcKernel
  let x : WithConv (ArcKernel →ₐ[k] A) := toConv (AlgHom.id k ArcKernel)
  have h : BialgHom.mapDomain ((arcKernelConjugation k H g).comp (kernelJetPullback k H N)) x =
      BialgHom.mapDomain ((kernelJetPullback k H N).comp (jetKernelConjugation k H N g)) x := by
    rw [BialgHom.mapDomain_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
      MonoidHom.comp_apply, arcKernelConjugation_points, kernelJetPullback_points,
      kernelJetPullback_points, jetKernelConjugation_points, kernelJetPoints_constantAct]
  apply BialgHom.coe_toAlgHom_injective
  simpa only [x, BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.id_comp] using congrArg ofConv h

local notation "E" => arcEvaluationHom k H
local notation "S" => constantArcHom k H
local notation "HS" => arcSplitting k H

set_option maxHeartbeats 500000 in
-- Comparing the bundled arc coactions unfolds their tensor-algebra instances.
/-- Evaluating the coaction of the constant group gives rational conjugation on functions. -/
theorem arcKernelConjugation_toLinearMap (g : WithConv (H →ₐ[k] k)) :
    let := SplitInduced.conjCoaction E S HS
    (arcKernelConjugation k H g).toLinearMap =
      Comodule.coactComponent (R := k) (C := H) (M := ArcKernel) g.ofConv.toLinearMap := by
  let A := CommAlgCat.of k ArcKernel
  let ψ := Algebra.TensorProduct.productMap (AlgHom.id k ArcKernel)
    ((Algebra.ofId k ArcKernel).comp g.ofConv)
  have h := comp_constantKernelCoact k H A ψ
  rw [Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right] at h
  have hc := arcKernelConjugation_points k H g A (toConv (AlgHom.id k ArcKernel))
  rw [AlgHom.mapValue_apply] at hc
  replace hc := hc.trans h.symm
  have hc' := congrArg (fun f => f.ofConv.toLinearMap) hc
  simp only [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.id_comp,
    AlgHom.comp_toLinearMap] at hc'
  have hψ : ψ.toLinearMap = LinearMap.tensorComponent g.ofConv.toLinearMap := by
    apply TensorProduct.ext'
    intro x a
    change (Algebra.TensorProduct.productMap (AlgHom.id k ArcKernel)
      ((Algebra.ofId k ArcKernel).comp g.ofConv)) (x ⊗ₜ[k] a) = _
    rw [Algebra.TensorProduct.productMap_apply_tmul, LinearMap.tensorComponent_tmul,
      AlgHom.comp_apply, AlgHom.id_apply, AlgHom.toLinearMap_apply, Algebra.ofId_apply,
      Algebra.smul_def, mul_comm]
  let _ : Comodule k H ArcKernel := SplitInduced.conjCoaction E S HS
  apply LinearMap.ext
  intro a
  rw [Comodule.coactComponent_apply, ← hψ]
  erw [← constantKernelCoactAlgHom_toLinearMap k H]
  exact LinearMap.congr_fun hc' a

attribute [local instance] Comodule.trivial

/-- Evaluating the diagonal coaction gives tensor powers of the conjugation map. -/
theorem arcKernelCochains_conjugation (g : WithConv (H →ₐ[k] k)) (n : ℕ) :
    let := SplitInduced.kernelCochainCoaction E S HS n
    trivialCochainsMap (arcKernelConjugation k H g) n =
      Comodule.coactComponent (R := k) (C := H)
        (M := Comodule.Cohomology.cochains k ArcKernel k n) g.ofConv.toLinearMap := by
  induction n with
  | zero =>
    apply LinearMap.ext
    intro a
    simp [Comodule.coactComponent_apply]
  | succ n ih =>
    let := SplitInduced.kernelCochainCoaction E S HS n
    let := SplitInduced.conjCoaction E S HS
    apply TensorProduct.ext'
    intro x a
    rw [trivialCochainsMap_succ_tmul, ih]
    change _ ⊗ₜ[k] (arcKernelConjugation k H g).toAlgHom.toLinearMap a = _
    erw [LinearMap.congr_fun (arcKernelConjugation_toLinearMap k H g) a]
    simp only [Comodule.coactComponent_apply]
    erw [Comodule.tensor_coact, Comodule.tensorCoact_tmul]
    simpa using (Comodule.tensorComponent_tensorCombine
      (θ := g.ofConv.toLinearMap) (φ := g.ofConv.toLinearMap) (ψ := g.ofConv.toLinearMap)
      (φ' := 0) (ψ' := 0) (by simp) (Comodule.coact x) (Comodule.coact a)).symm

/-- A cochain whose arc pullback is rationally invariant is fixed by every
rational constant conjugation already at its finite level. -/
theorem jetCochains_conjugation_eq_of_fixed_pullback [Algebra.FormallySmooth k H]
    (g : WithConv (H →ₐ[k] k)) (n : ℕ)
    (z : Comodule.Cohomology.cochains k (J) k n)
    (hz : trivialCochainsMap (kernelJetPullback k H N) n z ∈
      Comodule.fixedSubcomodule k H (SplitInduced.kernelCochainTerm E S HS n)) :
    trivialCochainsMap (jetKernelConjugation k H N g) n z = z := by
  let := SplitInduced.kernelCochainCoaction E S HS n
  apply trivialCochainsMap_injective _ (kernelJetPullback_injective k H N) n
  rw [← LinearMap.comp_apply, ← trivialCochainsMap_comp, ← kernelJetPullback_conjugation,
    trivialCochainsMap_comp, LinearMap.comp_apply, arcKernelCochains_conjugation,
    Comodule.coactComponent_apply, Comodule.mem_fixedSubcomodule.mp hz]
  simp

end ExoticS4.ArcGroup.Reduction
