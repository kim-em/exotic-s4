/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.FiniteConjugation
public import ExoticS4.Lib.ArcGroup.Reduction.FiniteRotationTangent
public import ExoticS4.Lib.ArcGroup.Reduction.ComparisonNaturality
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Adjoint.Basic
public import TauCeti.Algebra.DualNumber.Convolution

/-!
# Tangent action of constant conjugation on finite arc kernels

For the characteristic-zero formalization of X Lemma 7.9 (lines 4830–4913),
constant conjugation differentiates to the ordinary adjoint action on
positive truncated currents. The projective comparison uses the same
matrix action via the étale special-linear covering.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti WithConv TrivSqZeroExt
open scoped PowerSeries Polynomial TensorProduct

namespace ExoticS4.ArcGroup.Reduction

open Unipotent

variable (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H] (N : ℕ)

local notation "J" => jetKernelHopfAlgebra k H N
local notation "W" => HopfAlgebra.jetHopfAlgebra k H (N + 1)
local notation "Q" => TruncatedJetRing k N
local notation "D" => DualNumber k
local notation "E" => jetDualCoefficientEquiv k N
local notation "C" => Bialgebra.CounitAlgebra.algEquivSelf k H Q

/-- Sending a constant jet to the coefficient algebra extends scalars on the constant point. -/
theorem jetPointsMulEquiv_constantJetPoints {R : Type} [CommRing R] [Algebra k R]
    (g : WithConv (H →ₐ[k] R)) :
    HopfAlgebra.jetPointsMulEquiv k H R (N + 1) (constantJetPoints k H N R g) =
      AlgHom.mapValue (IsScalarTower.toAlgHom k R (TruncatedJetRing R N)) g := by
  change HopfAlgebra.jetPointsMulEquiv k H R (N + 1)
    (HopfAlgebra.jetProjection k H R (N + 1) (HopfAlgebra.constantPositiveLoop k H R g)) = _
  rw [HopfAlgebra.jetPointsMulEquiv_jetProjection]
  apply ofConv_injective
  ext a
  simp [AlgHom.mapValue_apply, ← Polynomial.coe_C, PowerSeries.jet_coe, AdjoinRoot.mk_C]

private def dualJetPoint (d : TangentLie k J) : WithConv (H →ₐ[k] DualNumber Q) :=
  AlgHom.mapValue (E).toAlgHom <| HopfAlgebra.jetPointsMulEquiv k H D (N + 1) <|
    jetKernelPointsInclusion k H D N (bareDerivationEquiv k J (Multiplicative.ofAdd d)).val

private theorem dualJetPoint_snd (d : TangentLie k J) (a : H) :
    ((dualJetPoint k H N d).ofConv a).snd = C (jetKernelTangentCoeffMap k H N d a) := by
  change _ = C (jetTangentLieEquiv k H N (jetKernelLieEquiv k H N d).val a)
  have hv : (jetKernelLieEquiv k H N d).val =
      derivationCompLieHom (B := k) (jetKernelInclusion k H N) d := by
    refine (CommHopfAlgCat.kernelLieEquiv_apply_coe (B := k)
      (_root_.CommHopfAlgCat.ofHom (jetToFirst k H N)) d).trans ?_
    change (jetKernelIdeal k H N).quotientLieHom d = _
    erw [HopfIdeal.quotientLieHom_apply, derivationCompLieHom_apply]
    rfl
  rw [jetTangentLieEquiv_snd, hv, bareDerivationEquiv_mapDomain,
    ← jetKernelPointsInclusion_apply]
  simp only [dualJetPoint, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom]

private theorem coeffDualConstantJet (g : WithConv (H →ₐ[k] k)) :
    AlgHom.mapValue (E).toAlgHom (HopfAlgebra.jetPointsMulEquiv k H D (N + 1)
      (constantJetPoints k H N D (AlgHom.mapValue (Algebra.ofId k D) g))) =
      AlgHom.mapValue (inlAlgHom k Q Q) (AlgHom.mapValue (Algebra.ofId k Q) g) := by
  rw [jetPointsMulEquiv_constantJetPoints]
  apply ofConv_injective
  apply AlgHom.ext
  intro a
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  change E (algebraMap D (TruncatedJetRing D N) (algebraMap k D (g.ofConv a))) =
    inl (algebraMap k Q (g.ofConv a))
  rw [jetDualCoefficientEquiv_constant, TrivSqZeroExt.algebraMap_eq_inl']
  ext <;> simp

private theorem dualJetPoint_conjugation (g : WithConv (H →ₐ[k] k)) (d : TangentLie k J) :
    dualJetPoint k H N (derivationCompLieHom (B := k) (jetKernelConjugation k H N g) d) =
      (AlgHom.mapValue (inlAlgHom k Q Q) (AlgHom.mapValue (Algebra.ofId k Q) g))⁻¹ *
        dualJetPoint k H N d *
      AlgHom.mapValue (inlAlgHom k Q Q) (AlgHom.mapValue (Algebra.ofId k Q) g) := by
  let ψ := (AlgHom.mapValue (H := H) (E).toAlgHom).comp
    (HopfAlgebra.jetPointsMulEquiv k H D (N + 1)).toMonoidHom
  let c := constantJetPoints k H N D (AlgHom.mapValue (Algebra.ofId k D) g)
  have hc := coeffDualConstantJet k H N g
  change ψ c = _ at hc
  unfold dualJetPoint
  rw [bareDerivationEquiv_mapDomain,
    jetKernelConjugation_points k H N g (CommAlgCat.of k D),
    jetKernelPointsInclusion_conjugate]
  change ψ (c⁻¹ * jetKernelPointsInclusion k H D N _ * c) =
    (AlgHom.mapValue (inlAlgHom k Q Q) (AlgHom.mapValue (Algebra.ofId k Q) g))⁻¹ *
      ψ (jetKernelPointsInclusion k H D N _) *
      AlgHom.mapValue (inlAlgHom k Q Q) (AlgHom.mapValue (Algebra.ofId k Q) g)
  rw [map_mul ψ, map_mul ψ, map_inv ψ, hc]

/-- Constant conjugation differentiates to the ordinary adjoint action on the
coefficient-valued tangent algebra. The inverse matches the right action on arc points. -/
theorem jetKernelTangentCoeffMap_conjugation (g : WithConv (H →ₐ[k] k)) (d : TangentLie k J) :
    jetKernelTangentCoeffMap k H N
      (derivationCompLieHom (B := k) (jetKernelConjugation k H N g) d) =
      Derivation.adDerivation Q
        ((Bialgebra.CounitAlgebra.pointsMulEquiv k H Q).symm
          (AlgHom.mapValue (Algebra.ofId k Q) g⁻¹))
        (jetKernelTangentCoeffMap k H N d) := by
  let q := AlgHom.mapValue (H := H) (inlAlgHom k Q Q)
  let gQ := AlgHom.mapValue (Algebra.ofId k Q) g
  let S := (sndHom Q Q).restrictScalars k
  let F := (fstHom k Q Q).toLinearMap
  have hf (y : WithConv (H →ₐ[k] Q)) : F ∘ₗ (q y).ofConv.toLinearMap = y.ofConv.toLinearMap := by
    ext a
    simp [F, q, AlgHom.mapValue_apply]
  have hs (y : WithConv (H →ₐ[k] Q)) : S ∘ₗ (q y).ofConv.toLinearMap = 0 := by
    ext a
    simp [S, q, AlgHom.mapValue_apply]
  have hd : S ∘ₗ (dualJetPoint k H N d).ofConv.toLinearMap =
      (C).toLinearMap ∘ₗ (jetKernelTangentCoeffMap k H N d).toLinearMap :=
    LinearMap.ext (dualJetPoint_snd k H N d)
  have h := Derivation.toConv_algEquivSelf_comp_adDerivation gQ⁻¹
    (jetKernelTangentCoeffMap k H N d)
  ext a
  apply (C).injective
  rw [← dualJetPoint_snd, dualJetPoint_conjugation]
  change (S ∘ₗ ((q gQ)⁻¹ * dualJetPoint k H N d * q gQ).ofConv.toLinearMap) a = _
  rw [← map_inv]
  let u := q gQ⁻¹ * dualJetPoint k H N d * q gQ
  have hS : S ∘ₗ u.ofConv.toLinearMap =
      (toConv gQ⁻¹.ofConv.toLinearMap *
        toConv ((C).toLinearMap ∘ₗ (jetKernelTangentCoeffMap k H N d).toLinearMap) *
        toConv gQ.ofConv.toLinearMap).ofConv := by
    have hu : toConv u.ofConv.toLinearMap =
        toConv (q gQ⁻¹).ofConv.toLinearMap * toConv (dualJetPoint k H N d).ofConv.toLinearMap *
          toConv (q gQ).ofConv.toLinearMap :=
      (AlgHom.toLinearMap_convMul _ _).trans
        (congrArg (fun w => w * toConv (q gQ).ofConv.toLinearMap)
          (AlgHom.toLinearMap_convMul _ _))
    change S ∘ₗ (toConv u.ofConv.toLinearMap).ofConv = _
    rw [hu]
    dsimp only [S]
    rw [WithConv.snd_comp_convMul, WithConv.snd_comp_convMul, hs, hs, hf, hf, hd]
    simp
  change (S ∘ₗ u.ofConv.toLinearMap) a = _
  rw [hS]
  have hg : AlgHom.mapValue (Algebra.ofId k Q) g⁻¹ = gQ⁻¹ :=
    map_inv (AlgHom.mapValue (Algebra.ofId k Q)) g
  refine Eq.trans ?_ (congrArg (fun v => C (Derivation.adDerivation Q
    ((Bialgebra.CounitAlgebra.pointsMulEquiv k H Q).symm v)
    (jetKernelTangentCoeffMap k H N d) a)) hg.symm)
  simpa only [inv_inv, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, Derivation.coeFn_coe]
    using (LinearMap.congr_fun (congrArg ofConv h) a).symm

section Etale

variable (L : Type) [CommRing L] [HopfAlgebra k L]
variable (f : H →ₐc[k] L) (hf : f.toAlgHom.toRingHom.FormallyEtale)

local notation "LKernel" => jetKernelHopfAlgebra k L N

/-- The Hopf equivalence furnished by étale lifting acts on points by the
truncated-series comparison used to construct it. -/
theorem etaleJetKernelEquiv_points (A : CommAlgCat k) (x : WithConv (LKernel →ₐ[k] A)) :
    BialgHom.mapDomain (etaleJetKernelEquiv k H L N f hf).toBialgHom x =
      etaleJetKernelPointsEquiv k H L A N f hf x := by
  let F := CommHopfAlgCat.pointsFunctor (R := k)
  let e := etaleJetKernelPointsIso k H L N f hf
  let i := F.preimageIso
    (X := Opposite.op (_root_.CommHopfAlgCat.of k LKernel))
    (Y := Opposite.op (_root_.CommHopfAlgCat.of k J)) e
  have hi : F.map i.hom = e.hom := Functor.map_preimage F
    (X := Opposite.op (_root_.CommHopfAlgCat.of k LKernel))
    (Y := Opposite.op (_root_.CommHopfAlgCat.of k J)) e.hom
  have h := congrArg (fun α => α.app A x) hi
  change (CommHopfAlgCat.Hom.mapPointsFunctor i.hom.unop).app A x = _ at h
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at h
  rw [BialgHom.mapDomain_apply]
  exact h

/-- In the coefficient model the point action is conjugation by the constant
point of the truncated coefficient algebra. -/
theorem jetKernelTruncatedEquiv_conjugate (A : CommAlgCat k)
    (g : WithConv (H →ₐ[k] A)) (x : WithConv (J →ₐ[k] A)) :
    (jetKernelTruncatedEquiv k H A N (jetKernelConjugatePoints k H N g x)).val =
      (AlgHom.mapValue (IsScalarTower.toAlgHom k A (TruncatedJetRing A N)) g)⁻¹ *
        (jetKernelTruncatedEquiv k H A N x).val *
      AlgHom.mapValue (IsScalarTower.toAlgHom k A (TruncatedJetRing A N)) g := by
  rw [jetKernelTruncatedEquiv_val, jetKernelPointsInclusion_conjugate,
    map_mul, map_mul, map_inv, jetPointsMulEquiv_constantJetPoints,
    jetKernelTruncatedEquiv_val]

/-- The finite-kernel comparison for an étale morphism commutes with the
constant actions on the domain and codomain. -/
theorem etaleJetKernelEquiv_conjugation (g : WithConv (L →ₐ[k] k)) :
    (jetKernelConjugation k L N g).comp (etaleJetKernelEquiv k H L N f hf).toBialgHom =
      (etaleJetKernelEquiv k H L N f hf).toBialgHom.comp
        (jetKernelConjugation k H N (BialgHom.mapDomain f g)) := by
  let A := CommAlgCat.of k LKernel
  let x : WithConv (LKernel →ₐ[k] A) := toConv (AlgHom.id k LKernel)
  let e := (etaleJetKernelEquiv k H L N f hf).toBialgHom
  let fL := jetKernelConjugation k L N g
  let fH := jetKernelConjugation k H N (BialgHom.mapDomain f g)
  have h : BialgHom.mapDomain (fL.comp e) x = BialgHom.mapDomain (e.comp fH) x := by
    apply (jetKernelTruncatedEquiv k H A N).injective
    apply Subtype.ext
    rw [BialgHom.mapDomain_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
      MonoidHom.comp_apply, show fL = jetKernelConjugation k L N g from rfl,
      show fH = jetKernelConjugation k H N (BialgHom.mapDomain f g) from rfl,
      jetKernelConjugation_points k L N g A, show e = _ from rfl,
      etaleJetKernelEquiv_points k H N L f hf A, jetKernelConjugation_points k H N _ A,
      etaleJetKernelEquiv_points k H N L f hf A,
      jetKernelTruncatedEquiv_etaleJetKernelPointsEquiv_val,
      jetKernelTruncatedEquiv_conjugate, jetKernelTruncatedEquiv_conjugate,
      jetKernelTruncatedEquiv_etaleJetKernelPointsEquiv_val]
    simp only [map_mul, map_inv, BialgHom.mapDomain_mapValue_apply]
  apply BialgHom.coe_toAlgHom_injective
  change (fL.comp e).toAlgHom = (e.comp fH).toAlgHom
  simpa only [BialgHom.mapDomain_apply, x, ofConv_toConv, AlgHom.id_comp] using congrArg ofConv h

end Etale

attribute [local instance] Comodule.trivial

/-- The explicit comparison takes each finite cochain with invariant arc pullback
to a tangent cochain fixed by rational constant conjugation. -/
theorem jetTangentCE_conjugation_eq_of_fixed_pullback [Algebra.FormallySmooth k H]
    (g : WithConv (H →ₐ[k] k)) (n : ℕ) (z : Comodule.Cohomology.cochains k J k n)
    (hz : trivialCochainsMap (kernelJetPullback k H N) n z ∈ Comodule.fixedSubcomodule k H
      (SplitInduced.kernelCochainTerm (arcEvaluationHom k H) (constantArcHom k H)
        (arcSplitting k H) n))
    (v : Fin n → TangentLie k J) :
    let β : TangentLie k J [⋀^Fin n]→ₗ[k] TangentScalarModule k J :=
      (hochschildToTangentCE k J).f n z
    β (derivationCompLieHom (B := k) (jetKernelConjugation k H N g) ∘ v) = β v := by
  dsimp only
  let f := jetKernelConjugation k H N g
  let e := TrivialLieModule.equiv k (TangentLie k J) k
  have h := congrArg
    (fun ω : TangentLie k J [⋀^Fin n]→ₗ[k] TangentScalarModule k J => ω v)
    (hochschildToTangentCE_pullback f n z)
  let F : Comodule.Cohomology.cochains k J k n →ₗ[k]
      TangentLie k J [⋀^Fin n]→ₗ[k] TangentScalarModule k J :=
    ((hochschildToTangentCE k J).f n).hom
  change F (trivialCochainsMap f n z) v =
    e.symm (e (F z (derivationCompLieHom (B := k) f ∘ v))) at h
  rw [jetCochains_conjugation_eq_of_fixed_pullback k H N g n z hz, e.symm_apply_apply] at h
  exact h.symm

section SpecialLinear

local notation "SL" => SpecialLinear.coordinateHopfAlgebra k 2
local notation "SLKernel" => SL2JetKernel k N

/-- A tangent vector of the finite special-linear kernel is read entrywise in the
positive trace-zero matrix model. -/
theorem sl2JetKernelLieEquivPositiveMatrices_apply_matrix (d : TangentLie k SLKernel) :
    ((sl2JetKernelLieEquivPositiveMatrices k N d).val : Matrix (Fin 2) (Fin 2) Q) =
      (SpecialLinear.tangentMatrix 2 (jetKernelTangentCoeffMap k SL N d) :
        Matrix (Fin 2) (Fin 2) Q) := by
  change (SpecialLinear.tangentLieEquivSl 2 (jetKernelTangentCoeffMap k SL N d) :
    Matrix (Fin 2) (Fin 2) Q) = _
  rw [SpecialLinear.tangentLieEquivSl_apply]

/-- Constant conjugation on the finite special-linear kernel acts by ordinary
inverse conjugation on its positive current matrices. -/
theorem sl2JetKernelLieEquivPositiveMatrices_conjugation
    (g : WithConv (SL →ₐ[k] k)) (d : TangentLie k SLKernel) :
    let t := derivationCompLieHom (B := k) (jetKernelConjugation k SL N g) d
    let m := Matrix.SpecialLinearGroup.map (algebraMap k Q)
      (SpecialLinear.pointsMulEquiv (R := k) (A := k) 2 g)
    ((sl2JetKernelLieEquivPositiveMatrices k N t).val : Matrix (Fin 2) (Fin 2) Q) =
      ((m⁻¹ : Matrix.SpecialLinearGroup (Fin 2) Q) : Matrix (Fin 2) (Fin 2) Q) *
        ((sl2JetKernelLieEquivPositiveMatrices k N d).val : Matrix (Fin 2) (Fin 2) Q) * m := by
  dsimp only
  rw [sl2JetKernelLieEquivPositiveMatrices_apply_matrix, jetKernelTangentCoeffMap_conjugation,
    SpecialLinear.tangentMatrix_adDerivation_coe,
    SpecialLinear.counitPointsMulEquiv_eq_pointsMulEquiv,
    MulEquiv.apply_symm_apply, SpecialLinear.pointsMulEquiv_mapValue,
    map_inv, map_inv, inv_inv, sl2JetKernelLieEquivPositiveMatrices_apply_matrix]
  rfl

end SpecialLinear

section ProjectiveGeneralLinear

variable [CharZero k]

local notation "SL" => SpecialLinear.coordinateHopfAlgebra k 2
local notation "PGL" => ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k
local notation "projectiveQuotient" =>
  CommHopfAlgCat.Hom.hom (SpecialLinear.conjugationMap 2 k)

/-- A constant special-linear point acts on the projective congruence kernel via
its image in the projective group. In the positive matrix model its differential
is the same inverse conjugation. -/
theorem pgl2JetKernelLieEquivPositiveMatrices_conjugation
    (g : WithConv (SL →ₐ[k] k)) (d : TangentLie k (PGL2JetKernel k N)) :
    let t := derivationCompLieHom (B := k)
      (jetKernelConjugation k PGL N (BialgHom.mapDomain projectiveQuotient g)) d
    let m := Matrix.SpecialLinearGroup.map (algebraMap k Q)
      (SpecialLinear.pointsMulEquiv (R := k) (A := k) 2 g)
    ((pgl2JetKernelLieEquivPositiveMatrices k N t).val : Matrix (Fin 2) (Fin 2) Q) =
      ((m⁻¹ : Matrix.SpecialLinearGroup (Fin 2) Q) : Matrix (Fin 2) (Fin 2) Q) *
        ((pgl2JetKernelLieEquivPositiveMatrices k N d).val : Matrix (Fin 2) (Fin 2) Q) * m := by
  let e := pgl2JetKernelEquivSL2 k N
  let s := jetKernelConjugation k SL N g
  let p := jetKernelConjugation k PGL N (BialgHom.mapDomain projectiveQuotient g)
  have he : s.comp e.toBialgHom = e.toBialgHom.comp p :=
    etaleJetKernelEquiv_conjugation k PGL N SL projectiveQuotient
      (sl2ConjugationMap_etale k).formallyEtale g
  have he' : e.symm.toBialgHom.comp s = p.comp e.symm.toBialgHom := by
    ext a
    apply e.injective
    change e (e.symm (s a)) = e (p (e.symm a))
    rw [e.apply_symm_apply]
    have h := DFunLike.congr_fun he (e.symm a)
    change s (e (e.symm a)) = e (p (e.symm a)) at h
    simpa only [e.apply_symm_apply] using h
  have ht : derivationCompLieHom (B := k) e.symm.toBialgHom
      (derivationCompLieHom (B := k) p d) =
      derivationCompLieHom (B := k) s (derivationCompLieHom (B := k) e.symm.toBialgHom d) := by
    rw [← LieHom.comp_apply, ← LieHom.comp_apply, ← derivationCompLieHom_comp,
      ← derivationCompLieHom_comp, ← he']
  dsimp only
  change ((sl2JetKernelLieEquivPositiveMatrices k N
    (derivationCompLieHom (B := k) e.symm.toBialgHom (derivationCompLieHom (B := k) p d))).val :
      Matrix (Fin 2) (Fin 2) Q) = _
  rw [ht]
  exact sl2JetKernelLieEquivPositiveMatrices_conjugation k N g
    (derivationCompLieHom (B := k) e.symm.toBialgHom d)

end ProjectiveGeneralLinear

end ExoticS4.ArcGroup.Reduction
