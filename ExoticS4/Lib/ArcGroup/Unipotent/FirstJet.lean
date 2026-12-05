/-
The first congruence layer for X Lemma 7.9, step B.
-/
module

public import ExoticS4.Lib.ArcGroup.Unipotent.JetKernels
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.CounitPoints
public import TauCeti.Algebra.DualNumber.Map
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda

/-!
# The first congruence kernel is the additive tangent group

For X Lemma 7.9 (lines 4830–4913), the first layer of the unipotent jet
tower is the kernel of `J₂G → G`. This module identifies that kernel,
over every test algebra, with counit-valued derivations. This is the
additive tangent group; its group law does not encode the Lie bracket of `G`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti WithConv TrivSqZeroExt
open scoped Polynomial

namespace ExoticS4.ArcGroup.Unipotent

variable (R : Type) [CommRing R]

/-- Truncation modulo `u²` is the dual-number algebra, over any ring. -/
def secondJetCoefficientEquiv : AdjoinRoot (Polynomial.X ^ 2 : R[X]) ≃ₐ[R] DualNumber R :=
  AlgEquiv.ofAlgHom
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) DualNumber.eps (by simp))
    (DualNumber.lift ⟨(Algebra.ofId R _, AdjoinRoot.root _), by
      rw [← pow_two, ← Polynomial.aeval_X_pow (R := R)
        (AdjoinRoot.root (Polynomial.X ^ 2 : R[X])), AdjoinRoot.aeval_eq, AdjoinRoot.mk_self],
      fun _ ↦ Commute.all _ _⟩)
    (by ext <;> simp)
    (by
      apply AdjoinRoot.algHom_ext
      simp)

/-- The coefficient identification sends the root to the infinitesimal parameter. -/
@[simp] theorem secondJetCoefficientEquiv_root :
    secondJetCoefficientEquiv R (AdjoinRoot.root _) = DualNumber.eps := by
  simp [secondJetCoefficientEquiv]

/-- The scalar part of a second jet is its constant coefficient. -/
theorem secondJetCoefficientEquiv_fst (x : AdjoinRoot (Polynomial.X ^ 2 : R[X])) :
    (secondJetCoefficientEquiv R x).fst = truncatedConstantCoeff R 1 x := by
  suffices (fstHom R R R).comp (secondJetCoefficientEquiv R).toAlgHom =
      truncatedConstantCoeff R 1 from AlgHom.congr_fun this x
  apply AdjoinRoot.algHom_ext
  simp [truncatedConstantCoeff]

variable (k H : Type) [CommRing k] [CommRing H] [HopfAlgebra k H]
variable [Algebra k R]

/-- Explicit transport to the counit coefficient synonym on both dual-number components. -/
def dualNumberCounitEquiv : DualNumber R ≃ₐ[k]
    DualNumber (Bialgebra.CounitAlgebra k H R) :=
  AlgEquiv.ofAlgHom
    (Bialgebra.CounitAlgebra.algEquivSelf k H R).symm.toAlgHom.dualNumberMap
    (Bialgebra.CounitAlgebra.algEquivSelf k H R).toAlgHom.dualNumberMap
    (by rw [← AlgHom.dualNumberMap_comp, AlgEquiv.symm_comp, AlgHom.dualNumberMap_id])
    (by rw [← AlgHom.dualNumberMap_comp, AlgEquiv.comp_symm, AlgHom.dualNumberMap_id])

/-- Second-jet coefficients, with the coefficient algebra used by the tangent API. -/
def secondJetCounitCoefficientEquiv : AdjoinRoot (Polynomial.X ^ 2 : R[X]) ≃ₐ[k]
    DualNumber (Bialgebra.CounitAlgebra k H R) :=
  ((secondJetCoefficientEquiv R).restrictScalars k).trans (dualNumberCounitEquiv R k H)

/-- Second-jet points are dual-number points, including over nonreduced rings. -/
def secondJetPointsEquiv :
    WithConv (HopfAlgebra.jetHopfAlgebra k H 2 →ₐ[k] R) ≃*
      WithConv (H →ₐ[k] DualNumber (Bialgebra.CounitAlgebra k H R)) :=
  (HopfAlgebra.jetPointsMulEquiv k H R 2).trans
    (MonoidHom.toMulEquiv
      (AlgHom.mapValue (secondJetCounitCoefficientEquiv R k H).toAlgHom)
      (AlgHom.mapValue (secondJetCounitCoefficientEquiv R k H).symm.toAlgHom)
      (by rw [← AlgHom.mapValue_comp, AlgEquiv.symm_comp, AlgHom.mapValue_id])
      (by rw [← AlgHom.mapValue_comp, AlgEquiv.comp_symm, AlgHom.mapValue_id]))

/-- Pointwise evaluation of the coefficient identification. -/
theorem secondJetPointsEquiv_apply
    (f : WithConv (HopfAlgebra.jetHopfAlgebra k H 2 →ₐ[k] R)) (h : H) :
    (secondJetPointsEquiv R k H f).ofConv h =
      (secondJetCounitCoefficientEquiv R k H)
        ((HopfAlgebra.jetPointsMulEquiv k H R 2 f).ofConv h) := by
  simp only [secondJetPointsEquiv, MulEquiv.trans_apply, MonoidHom.toMulEquiv,
    MulEquiv.coe_mk, Equiv.coe_fn_mk, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom]

/-- Second-jet reduction agrees with the scalar part of a dual-number point. -/
theorem secondJetPointsEquiv_reduction
    (f : WithConv (HopfAlgebra.jetHopfAlgebra k H 2 →ₐ[k] R)) :
    (Bialgebra.CounitAlgebra.pointsMulEquiv k H R)
        (dualNumberReduction k H R (secondJetPointsEquiv R k H f)) =
      firstJetPointsEquiv k H R (jetReductionPoints k H R 1 f) := by
  rw [firstJetPointsEquiv_reduction]
  apply WithConv.ofConv_injective
  ext h
  rw [Bialgebra.CounitAlgebra.pointsMulEquiv_apply, dualNumberReduction_apply,
    secondJetPointsEquiv_apply]
  rw [secondJetCounitCoefficientEquiv, AlgEquiv.trans_apply, dualNumberCounitEquiv,
    AlgEquiv.ofAlgHom_apply, fstHom_apply, AlgHom.dualNumberMap_fst,
    AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
  simpa only [AlgEquiv.restrictScalars_apply, AlgHom.mapValue_apply, ofConv_toConv,
    AlgHom.comp_apply, AlgHom.restrictScalars_apply] using secondJetCoefficientEquiv_fst R
      ((HopfAlgebra.jetPointsMulEquiv k H R 2 f).ofConv h)

/-- Transport of the first congruence subgroup to the tangent subgroup. -/
theorem firstJetKernel_eq_map_tangent :
    (MonoidHom.ker (jetReductionPoints k H R 1)) =
      (tangentKer k H R).map (N := WithConv (HopfAlgebra.jetHopfAlgebra k H 2 →ₐ[k] R))
        ((secondJetPointsEquiv R k H).symm :
          WithConv (H →ₐ[k] DualNumber (Bialgebra.CounitAlgebra k H R)) →*
            WithConv (HopfAlgebra.jetHopfAlgebra k H 2 →ₐ[k] R)) := by
  ext f
  erw [MonoidHom.mem_ker, Subgroup.mem_map_equiv,
    MulEquiv.symm_symm, tangentKer_def, MonoidHom.mem_ker]
  rw [← (firstJetPointsEquiv k H R).injective.eq_iff,
    ← (Bialgebra.CounitAlgebra.pointsMulEquiv k H R).injective.eq_iff,
    map_one, map_one, secondJetPointsEquiv_reduction]

/-- The abstract point-kernel equivalence has the actual closed-subgroup inclusion as carrier. -/
theorem jetKernelPointsEquiv_val (N : ℕ)
    (p : WithConv (jetKernelHopfAlgebra k H N →ₐ[k] R)) :
    (jetKernelPointsEquiv k H R N p).val = jetKernelPointsInclusion k H R N p := by
  simp only [jetKernelPointsEquiv, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    MulEquiv.ofBijective, MulEquiv.coe_mk, Equiv.ofBijective, Equiv.coe_fn_mk,
    MonoidHom.coe_rangeRestrict]

/-- The first congruence kernel is the additive tangent group, on all test algebras. -/
def firstJetKernelTangentEquiv :
    WithConv (jetKernelHopfAlgebra k H 1 →ₐ[k] R) ≃* tangentKer k H R :=
  (jetKernelPointsEquiv k H R 1).trans
    ((MulEquiv.subgroupCongr (firstJetKernel_eq_map_tangent R k H)).trans
      (MulEquiv.subgroupMap (G' := WithConv (HopfAlgebra.jetHopfAlgebra k H 2 →ₐ[k] R))
        (secondJetPointsEquiv R k H).symm (tangentKer k H R)).symm)

/-- The tangent equivalence is induced by the explicit ambient second-jet equivalence. -/
theorem firstJetKernelTangentEquiv_val
    (p : WithConv (jetKernelHopfAlgebra k H 1 →ₐ[k] R)) :
    (firstJetKernelTangentEquiv R k H p).val =
      secondJetPointsEquiv R k H (jetKernelPointsInclusion k H R 1 p) := by
  rw [firstJetKernelTangentEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.subgroupMap_symm_apply]
  simpa only [MulEquiv.symm_symm, MulEquiv.subgroupCongr_apply] using
    congrArg (secondJetPointsEquiv R k H) (jetKernelPointsEquiv_val R k H 1 p)

/-- Counit-valued derivations are exactly the first congruence layer. -/
def firstJetKernelDerivationEquiv :
    WithConv (jetKernelHopfAlgebra k H 1 →ₐ[k] R) ≃*
      Multiplicative (Derivation k H (Bialgebra.CounitAlgebra k H R)) :=
  (firstJetKernelTangentEquiv R k H).trans (derivationMulEquivTangentKer k H R).symm

/-- The same identification in the coordinate-independent cotangent-dual model. -/
def firstJetKernelCotangentEquiv :
    WithConv (jetKernelHopfAlgebra k H 1 →ₐ[k] R) ≃*
      Multiplicative (Bialgebra.CotangentSpace k H →ₗ[k] R) :=
  (firstJetKernelDerivationEquiv R k H).trans
    (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := R)).toAddEquiv.toMultiplicative.symm

/-- Evaluation of the tangent vector is extraction of the linear jet coefficient. -/
theorem firstJetKernelDerivationEquiv_apply
    (p : WithConv (jetKernelHopfAlgebra k H 1 →ₐ[k] R)) (h : H) :
    Bialgebra.CounitAlgebra.algEquivSelf k H R
        ((firstJetKernelDerivationEquiv R k H p).toAdd h) =
      (secondJetCoefficientEquiv R
        ((HopfAlgebra.jetPointsMulEquiv k H R 2
          (jetKernelPointsInclusion k H R 1 p)).ofConv h)).snd := by
  rw [firstJetKernelDerivationEquiv, MulEquiv.trans_apply,
    derivationMulEquivTangentKer_symm_apply, firstJetKernelTangentEquiv_val,
    secondJetPointsEquiv_apply, secondJetCounitCoefficientEquiv, AlgEquiv.trans_apply,
    dualNumberCounitEquiv, AlgEquiv.ofAlgHom_apply, AlgHom.dualNumberMap_snd,
    AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply, AlgEquiv.restrictScalars_apply]

/-- Evaluating the inverse cotangent equivalence on a displacement recovers the derivation. -/
theorem cotangentLinearEquiv_symm_cotangentMap
    (d : Derivation k H (Bialgebra.CounitAlgebra k H R)) (h : H) :
    (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := R)).symm d
        (Bialgebra.cotangentMap k H h) = Bialgebra.CounitAlgebra.algEquivSelf k H R (d h) := by
  simpa only [Derivation.algEquivSelf_cotangentLinearEquiv_apply] using
    congrArg (fun d : Derivation k H (Bialgebra.CounitAlgebra k H R) ↦
      Bialgebra.CounitAlgebra.algEquivSelf k H R (d h))
        ((Derivation.cotangentLinearEquiv (R := k) (A := H) (B := R)).apply_symm_apply d)

/-- The cotangent description reads exactly the linear coefficient of a jet point. -/
theorem firstJetKernelCotangentEquiv_apply
    (p : WithConv (jetKernelHopfAlgebra k H 1 →ₐ[k] R)) (h : H) :
    (firstJetKernelCotangentEquiv R k H p).toAdd (Bialgebra.cotangentMap k H h) =
      (secondJetCoefficientEquiv R
        ((HopfAlgebra.jetPointsMulEquiv k H R 2
          (jetKernelPointsInclusion k H R 1 p)).ofConv h)).snd := by
  change (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := R)).symm
    (firstJetKernelDerivationEquiv R k H p).toAdd (Bialgebra.cotangentMap k H h) = _
  rw [cotangentLinearEquiv_symm_cotangentMap, firstJetKernelDerivationEquiv_apply]

variable {S : Type} [CommRing S] [Algebra k S]

/-- Identifying quadratic truncated coefficients with dual numbers is natural. -/
theorem secondJetCoefficientEquiv_naturality (φ : R →ₐ[k] S)
    (x : AdjoinRoot (Polynomial.X ^ 2 : R[X])) :
    φ.dualNumberMap (secondJetCoefficientEquiv R x) =
      secondJetCoefficientEquiv S
        (AdjoinRoot.mapAlgHom φ (Polynomial.X ^ 2) (Polynomial.X ^ 2) (by simp) x) := by
  suffices φ.dualNumberMap.comp ((secondJetCoefficientEquiv R).restrictScalars k).toAlgHom =
      ((secondJetCoefficientEquiv S).restrictScalars k).toAlgHom.comp
        (AdjoinRoot.mapAlgHom φ (Polynomial.X ^ 2) (Polynomial.X ^ 2) (by simp)) from
    AlgHom.congr_fun this x
  apply AdjoinRoot.algHom_ext'
  · ext r <;> simp [secondJetCoefficientEquiv, AdjoinRoot.mapAlgHom, algebraMap_eq_inl]
  · simp [AdjoinRoot.mapAlgHom]

/-- The first-kernel/cotangent correspondence is natural on every test algebra. -/
theorem firstJetKernelCotangentEquiv_naturality (φ : R →ₐ[k] S)
    (p : WithConv (jetKernelHopfAlgebra k H 1 →ₐ[k] R)) :
    firstJetKernelCotangentEquiv S k H (AlgHom.mapValue φ p) =
      Multiplicative.ofAdd (φ.toLinearMap.comp (firstJetKernelCotangentEquiv R k H p).toAdd) := by
  apply Multiplicative.toAdd.injective
  ext c
  obtain ⟨h, rfl⟩ := Bialgebra.cotangentMap_surjective k H c
  simp only [toAdd_ofAdd, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    firstJetKernelCotangentEquiv_apply]
  rw [jetKernelPointsInclusion_naturality, HopfAlgebra.jetPointsMulEquiv_naturality]
  simpa only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    AlgHom.dualNumberMap_snd] using
      congrArg TrivSqZeroExt.snd (secondJetCoefficientEquiv_naturality R k φ
        ((HopfAlgebra.jetPointsMulEquiv k H R 2
          (jetKernelPointsInclusion k H R 1 p)).ofConv h)).symm

/-- First-kernel points are additive-group points on the cotangent dual of `G`. -/
def firstJetKernelVectorPointsEquiv :
    WithConv (jetKernelHopfAlgebra k H 1 →ₐ[k] R) ≃*
      WithConv (SymmetricAlgebra k (Bialgebra.CotangentSpace k H) →ₐ[k] R) :=
  (firstJetKernelCotangentEquiv R k H).trans AdditiveGroup.pointsMulEquiv.symm

/-- Naturality of the vector-group description of the first congruence kernel. -/
theorem firstJetKernelVectorPointsEquiv_naturality (φ : R →ₐ[k] S)
    (p : WithConv (jetKernelHopfAlgebra k H 1 →ₐ[k] R)) :
    firstJetKernelVectorPointsEquiv S k H (AlgHom.mapValue φ p) =
      AlgHom.mapValue φ (firstJetKernelVectorPointsEquiv R k H p) := by
  simp only [firstJetKernelVectorPointsEquiv, MulEquiv.trans_apply,
    firstJetKernelCotangentEquiv_naturality, AdditiveGroup.mapValue_pointsMulEquiv_symm_apply]

/-- A natural group-functor isomorphism, retaining nonreduced test algebras. -/
def firstJetKernelVectorPointsIso :
    HopfAlgebra.pointsFunctor (R := k) (H := jetKernelHopfAlgebra k H 1) ≅
      HopfAlgebra.pointsFunctor (R := k)
        (H := SymmetricAlgebra k (Bialgebra.CotangentSpace k H)) :=
  NatIso.ofComponents (fun A ↦ (firstJetKernelVectorPointsEquiv A k H).toGrpIso)
    (by
      intro X Y f
      ext p
      exact firstJetKernelVectorPointsEquiv_naturality X k H f.hom p)

/-- The first congruence kernel is represented by the symmetric algebra of `ker ε/(ker ε)²`.
This needs no smoothness or field hypothesis. Over a field with finite cotangent space,
it is the vector group on the tangent space. -/
def firstJetKernelVectorEquiv :
    SymmetricAlgebra k (Bialgebra.CotangentSpace k H) ≃ₐc[k] jetKernelHopfAlgebra k H 1 :=
  _root_.CommHopfAlgCat.ofIso
    (((CommHopfAlgCat.pointsFunctor (R := k)).preimageIso
      (X := Opposite.op (_root_.CommHopfAlgCat.of k (jetKernelHopfAlgebra k H 1)))
      (Y := Opposite.op (_root_.CommHopfAlgCat.of k
        (SymmetricAlgebra k (Bialgebra.CotangentSpace k H))))
      (firstJetKernelVectorPointsIso k H)).unop)

end ExoticS4.ArcGroup.Unipotent
