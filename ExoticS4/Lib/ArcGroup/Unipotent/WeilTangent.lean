module

public import ExoticS4.Lib.ArcGroup.Unipotent.FirstJet
public import ExoticS4.Lib.ArcGroup.Unipotent.LowDegree
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Map
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Naturality
public import TauCeti.Algebra.DualNumber.TensorProduct

/-!
# Tangent Lie algebras of Weil restrictions and finite jets

The Weil restriction adjunction identifies the dual-number points reducing
to the identity. The differential of the universal evaluation combines
this bijection with the convolution Lie bracket. For Step B of X Lemma 7.9
(lines 4830–4913), this identifies the tangent Lie algebra of each full jet
group and identifies the congruence-kernel tangent with the subalgebra
of coefficient-valued derivations vanishing at zero.
-/

@[expose] public noncomputable section

open TauCeti WithConv
open scoped TensorProduct

namespace ExoticS4.ArcGroup.Unipotent

variable (k B H : Type) [CommRing k] [CommRing B] [CommRing H] [Algebra k B]
  [Module.Finite k B] [Module.Projective k B] [HopfAlgebra B H]

local notation "W" => Algebra.WeilRestriction k B H
local notation "u" => Algebra.WeilRestriction.universalPoint k B H

section Points

variable (T : Type) [CommRing T] [Algebra k T] [Algebra B T] [IsScalarTower k B T]

/-- Evaluation at the universal point, after base change, is a monoid morphism. -/
def weilUniversalPoints :
    WithConv (B ⊗[k] W →ₐ[B] T) →* WithConv (H →ₐ[B] T) :=
  (AlgHom.mapValue (H := H) (AlgHom.liftEquiv k B T T (AlgHom.id k T))).comp <|
    (Algebra.WeilRestriction.pointsMulEquiv k B H T).toMonoidHom.comp <|
      (AlgHom.baseChangePointsMulEquiv (k := k) (K := B) (A := W) (R := T)).symm.toMonoidHom

/-- The monoid morphism acts by precomposition with the universal point. -/
theorem weilUniversalPoints_apply (p : WithConv (B ⊗[k] W →ₐ[B] T)) :
    weilUniversalPoints k B H T p = toConv (p.ofConv.comp u) := by
  apply WithConv.ofConv_injective
  simp only [weilUniversalPoints, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    AlgHom.mapValue_apply, ofConv_toConv, Algebra.WeilRestriction.pointsMulEquiv_apply,
    Algebra.WeilRestriction.homEquiv_apply, ← AlgHom.comp_assoc]
  congr 1
  apply Algebra.TensorProduct.ext'
  intro b w
  rw [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.liftEquiv_tmul,
    AlgHom.id_apply]
  simpa only [MulEquiv.apply_symm_apply, AlgHom.id_apply] using
    (AlgHom.baseChangePointsMulEquiv_apply_tmul
      ((AlgHom.baseChangePointsMulEquiv (k := k) (K := B) (A := W) (R := T)).symm p) b w).symm

end Points

/-- The universal evaluation of the Weil restriction is a homomorphism of group schemes. -/
def weilUniversalBialgHom : H →ₐc[B] B ⊗[k] W :=
  BialgHom.ofAlgHom u
    (by
      have h := congrArg ofConv ((weilUniversalPoints k B H B).map_one)
      rw [weilUniversalPoints_apply, ofConv_toConv, Bialgebra.ofConv_one_eq_counitAlgHom,
        Bialgebra.ofConv_one_eq_counitAlgHom] at h
      exact h)
    (AlgHom.map_comp_comulAlgHom_of_mul u fun f g ↦ by
      simp only [← weilUniversalPoints_apply, map_mul])

/-- Scalar restriction of the coefficient-ring module on tangent derivations. -/
local instance weilTangentModule :
    Module k (Derivation B H (Bialgebra.CounitAlgebra B H B)) :=
  Module.compHom _ (algebraMap k B)

/-- The base and coefficient actions on tangent derivations associate. -/
local instance weilTangentIsScalarTower :
    IsScalarTower k B (Derivation B H (Bialgebra.CounitAlgebra B H B)) where
  smul_assoc c b d := by
    rw [show c • b = algebraMap k B c * b from Algebra.smul_def c b]
    exact mul_smul _ _ _

/-- The coefficient tangent Lie algebra with scalars restricted to the base. -/
local instance weilTangentLieAlgebra :
    LieAlgebra k (Derivation B H (Bialgebra.CounitAlgebra B H B)) where
  toModule := weilTangentModule k B H
  lie_smul r x y := by
    change ⁅x, (algebraMap k B r) • y⁆ = (algebraMap k B r) • ⁅x, y⁆
    exact lie_smul _ _ _

/-- The infinitesimal map from the Weil restriction to coefficient-valued tangents. -/
def weilTangentLieHom :
    Derivation k W (Bialgebra.CounitAlgebra k W k) →ₗ⁅k⁆
      Derivation B H (Bialgebra.CounitAlgebra B H B) := by
  let φ := (derivationCompLieHom (B := B) (weilUniversalBialgHom k B H)).comp
    (tangentBaseChangeLieEquiv (R := k) (K := B) (H := W)).toLieHom
  let φk : Derivation k W (Bialgebra.CounitAlgebra k W B) →ₗ⁅k⁆
      Derivation B H (Bialgebra.CounitAlgebra B H B) :=
    { toFun := φ
      map_add' := φ.map_add
      map_smul' := fun r d ↦ by
        change φ (r • d) = (algebraMap k B r) • φ d
        exact (congrArg φ (IsScalarTower.algebraMap_smul B r d).symm).trans
          (φ.map_smul (algebraMap k B r) d)
      map_lie' := fun {x y} ↦ φ.map_lie x y }
  exact φk.comp (Derivation.lieMapValue (A := W) (Algebra.ofId k B))

section DualPoints

open TrivSqZeroExt

/-- Weil restriction identifies the dual-number points on both sides of scalar extension. -/
def weilDualPointsEquiv :
    WithConv (W →ₐ[k] DualNumber k) ≃* WithConv (H →ₐ[B] DualNumber B) :=
  (Algebra.WeilRestriction.pointsMulEquiv k B H (DualNumber k)).trans
    (dualNumberAlgebraTensorAlgEquiv k B B).mapValueMulEquiv

/-- Reduction of the dual-number point is preserved by the Weil restriction equivalence. -/
theorem weilDualPointsEquiv_fst (p : WithConv (W →ₐ[k] DualNumber k)) :
    Algebra.WeilRestriction.basePointsMulEquiv k B H (AlgHom.mapValue (fstHom k k k) p) =
      AlgHom.mapValue (fstHom B B B) (weilDualPointsEquiv k B H p) := by
  have hfst :
      (Algebra.TensorProduct.rid k B B).toAlgHom.comp
        (Algebra.TensorProduct.lTensor (S := B) B (fstHom k k k)) =
      (fstHom B B B).comp (dualNumberAlgebraTensorAlgEquiv k B B).toAlgHom := by
    apply Algebra.TensorProduct.ext'
    intro b x
    simp [Algebra.TensorProduct.map_tmul, Algebra.smul_def, mul_comm]
  apply WithConv.ofConv_injective
  ext h
  rw [Algebra.WeilRestriction.basePointsMulEquiv_apply,
    Algebra.WeilRestriction.pointsMulEquiv_mapValue_apply]
  change ((Algebra.TensorProduct.rid k B B).toAlgHom.comp
    (Algebra.TensorProduct.lTensor (S := B) B (fstHom k k k)))
      ((Algebra.WeilRestriction.pointsMulEquiv k B H (DualNumber k) p).ofConv h) = _
  rw [hfst]
  simp only [weilDualPointsEquiv, MulEquiv.trans_apply, AlgEquiv.mapValueMulEquiv_apply,
    AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]

/-- Forming the kernel of dual-number reduction commutes with Weil restriction. -/
def weilBareTangentEquiv :
    { f : WithConv (W →ₐ[k] DualNumber k) // AlgHom.mapValue (fstHom k k k) f = 1 } ≃
      { f : WithConv (H →ₐ[B] DualNumber B) // AlgHom.mapValue (fstHom B B B) f = 1 } :=
  Equiv.subtypeEquiv (weilDualPointsEquiv k B H).toEquiv fun f ↦ by
    change AlgHom.mapValue (fstHom k k k) f = 1 ↔
      AlgHom.mapValue (fstHom B B B) (weilDualPointsEquiv k B H f) = 1
    rw [← weilDualPointsEquiv_fst]
    let e := Algebra.WeilRestriction.basePointsMulEquiv k B H
    exact ⟨fun hh ↦ (congrArg e hh).trans (map_one e),
      fun hh ↦ e.injective (hh.trans (map_one e).symm)⟩

end DualPoints

section BareDerivation

open TrivSqZeroExt

variable (R C : Type) [CommRing R] [CommRing C] [HopfAlgebra R C]

/-- Tangent derivations are the dual-number points of a group reducing to the identity. -/
def bareDerivationEquiv :
    Multiplicative (Derivation R C (Bialgebra.CounitAlgebra R C R)) ≃
      { f : WithConv (C →ₐ[R] DualNumber R) // AlgHom.mapValue (fstHom R R R) f = 1 } := by
  let E := AlgEquiv.mapValueMulEquiv (H := C) (dualNumberCounitEquiv R R C).symm
  let E₀ := Bialgebra.CounitAlgebra.pointsMulEquiv R C R
  have he (f : WithConv (C →ₐ[R] DualNumber (Bialgebra.CounitAlgebra R C R))) :
      AlgHom.mapValue (fstHom R R R) (E f) = E₀ (dualNumberReduction R C R f) := by
    apply WithConv.ofConv_injective
    ext h
    simp only [E, E₀, AlgEquiv.mapValueMulEquiv_apply, AlgHom.mapValue_apply, ofConv_toConv,
      AlgHom.comp_apply, fstHom_apply, Bialgebra.CounitAlgebra.pointsMulEquiv_apply,
      dualNumberReduction_apply, dualNumberCounitEquiv, AlgEquiv.ofAlgHom_symm]
    exact AlgHom.dualNumberMap_fst (Bialgebra.CounitAlgebra.algEquivSelf R C R).toAlgHom
      (f.ofConv h)
  refine (derivationMulEquivTangentKer R C R).toEquiv.trans
    (Equiv.subtypeEquiv E.toEquiv fun f ↦ ?_)
  rw [tangentKer_def, MonoidHom.mem_ker]
  change _ ↔ AlgHom.mapValue (fstHom R R R) (E f) = 1
  rw [he]
  exact ⟨fun hh ↦ (congrArg E₀ hh).trans (map_one E₀),
    fun hh ↦ E₀.injective (hh.trans (map_one E₀).symm)⟩

/-- The infinitesimal component of a dual-number point is its tangent derivation. -/
theorem bareDerivationEquiv_snd
    (d : Multiplicative (Derivation R C (Bialgebra.CounitAlgebra R C R))) (h : C) :
    ((bareDerivationEquiv R C d).val.ofConv h).snd =
      Bialgebra.CounitAlgebra.algEquivSelf R C R (d.toAdd h) := by
  change (((dualNumberCounitEquiv R R C).symm.mapValueMulEquiv
    (derivationMulEquivTangentKer R C R d).val).ofConv h).snd = _
  simp only [AlgEquiv.mapValueMulEquiv_apply, AlgHom.mapValue_apply, ofConv_toConv,
    AlgHom.comp_apply, dualNumberCounitEquiv, AlgEquiv.ofAlgHom_symm]
  exact (AlgHom.dualNumberMap_snd (Bialgebra.CounitAlgebra.algEquivSelf R C R).toAlgHom
    ((derivationMulEquivTangentKer R C R d).val.ofConv h)).trans
      (congrArg (Bialgebra.CounitAlgebra.algEquivSelf R C R)
        (derivationMulEquivTangentKer_apply_snd d h))

end BareDerivation

section TangentComparison

open TrivSqZeroExt

/-- Tangent vectors are bijective under the Weil restriction adjunction. -/
def weilTangentDerivationEquiv :
    Multiplicative (Derivation k W (Bialgebra.CounitAlgebra k W k)) ≃
      Multiplicative (Derivation B H (Bialgebra.CounitAlgebra B H B)) :=
  (bareDerivationEquiv k W).trans <|
    (weilBareTangentEquiv k B H).trans (bareDerivationEquiv B H).symm

private theorem weilTangentLieHom_snd
    (d : Derivation k W (Bialgebra.CounitAlgebra k W k)) (h : H) :
    Bialgebra.CounitAlgebra.algEquivSelf B H B (weilTangentLieHom k B H d h) =
      ((weilDualPointsEquiv k B H (bareDerivationEquiv k W (Multiplicative.ofAdd d)).val).ofConv
        h).snd := by
  let p := (bareDerivationEquiv k W (Multiplicative.ofAdd d)).val
  let dB := Derivation.lieMapValue (A := W) (Algebra.ofId k B) d
  let α := tangentBaseChangeLieEquiv (R := k) (K := B) (H := W) dB
  change Bialgebra.CounitAlgebra.algEquivSelf B H B
      (derivationCompLieHom (B := B) (weilUniversalBialgHom k B H) α h) =
    ((weilDualPointsEquiv k B H p).ofConv h).snd
  rw [derivationCompLieHom_apply, algEquivSelf_derivationComp_apply]
  have he (z : B ⊗[k] W) :
      Bialgebra.CounitAlgebra.algEquivSelf B (B ⊗[k] W) B (α z) =
      (dualNumberAlgebraTensorAlgEquiv k B B
        (Algebra.TensorProduct.lTensor (S := B) B p.ofConv z)).snd := by
    induction z using TensorProduct.inductionOn with
    | tmul b w =>
      simp only [α, tangentBaseChangeLieEquiv_tmul, AlgEquiv.apply_symm_apply,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, dualNumberAlgebraTensorAlgEquiv_tmul_snd,
        p, bareDerivationEquiv_snd, dB, Derivation.lieMapValue_apply,
        Bialgebra.CounitAlgebra.algEquivSelf_map, Algebra.ofId_apply, toAdd_ofAdd]
    | add x y hx hy =>
      simp only [map_add, snd_add, hx, hy]
  simp only [weilDualPointsEquiv, MulEquiv.trans_apply, AlgEquiv.mapValueMulEquiv_apply,
    AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    Algebra.WeilRestriction.pointsMulEquiv_apply, Algebra.WeilRestriction.homEquiv_apply]
  exact he (u h)

/-- The bijection on tangent vectors is induced by the bracket-preserving
differential of the universal evaluation. -/
theorem weilTangentLieHom_eq (d : Derivation k W (Bialgebra.CounitAlgebra k W k)) :
    weilTangentLieHom k B H d =
      (weilTangentDerivationEquiv k B H (Multiplicative.ofAdd d)).toAdd := by
  ext h
  apply (Bialgebra.CounitAlgebra.algEquivSelf B H B).injective
  rw [weilTangentLieHom_snd, ← bareDerivationEquiv_snd B H]
  change _ = ((bareDerivationEquiv B H
    ((bareDerivationEquiv B H).symm (weilBareTangentEquiv k B H
      (bareDerivationEquiv k W (Multiplicative.ofAdd d))))).val.ofConv h).snd
  rw [Equiv.apply_symm_apply]
  rfl

/-- The Lie algebra of a Weil restriction is the restriction of scalars of the Lie algebra. -/
def weilTangentLieEquiv :
    Derivation k W (Bialgebra.CounitAlgebra k W k) ≃ₗ⁅k⁆
      Derivation B H (Bialgebra.CounitAlgebra B H B) :=
  LieEquiv.ofBijective (weilTangentLieHom k B H) (by
    have h (d : Derivation k W (Bialgebra.CounitAlgebra k W k)) :=
      weilTangentLieHom_eq k B H d
    rw [show (weilTangentLieHom k B H : _ → _) =
      (weilTangentDerivationEquiv k B H : _ → _) from funext h]
    exact (weilTangentDerivationEquiv k B H).bijective)

end TangentComparison
section JetComparison

open scoped Polynomial

variable (R G : Type) [CommRing R] [CommRing G] [HopfAlgebra R G] (N : ℕ)

local notation "Q" => AdjoinRoot (Polynomial.X ^ (N + 1) : R[X])
local notation "J" => HopfAlgebra.jetHopfAlgebra R G (N + 1)

/-- The Lie algebra of the full jet group is the original coefficient-valued
Lie algebra, with coefficients in the truncated polynomial ring. -/
def jetTangentLieEquiv :
    TangentLie R J ≃ₗ⁅R⁆ Derivation R G (Bialgebra.CounitAlgebra R G Q) := by
  let e := (tangentBaseChangeLieEquiv (R := R) (K := Q) (H := G)).symm
  let eR : Derivation Q (Q ⊗[R] G)
      (Bialgebra.CounitAlgebra Q (Q ⊗[R] G) Q) ≃ₗ⁅R⁆
        Derivation R G (Bialgebra.CounitAlgebra R G Q) :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := fun r d ↦ by
        change e ((algebraMap R Q r) • d) = r • e d
        exact (e.map_smul (algebraMap R Q r) d).trans (IsScalarTower.algebraMap_smul Q r (e d))
      map_lie' := fun {x y} ↦ e.map_lie x y }
  exact (weilTangentLieEquiv R Q (Q ⊗[R] G)).trans eR

/-- The intrinsic tangent algebra of the finite congruence kernel embeds in
the truncated coefficient-valued tangent algebra of the original group. -/
def jetKernelTangentCoeffMap :
    TangentLie R (jetKernelHopfAlgebra R G N) →ₗ⁅R⁆
      Derivation R G (Bialgebra.CounitAlgebra R G Q) :=
  (jetTangentLieEquiv R G N).toLieHom.comp <|
    (LieHom.ker (derivationCompLieHom (B := R) (jetToFirst R G N))).incl.comp
      (jetKernelLieEquiv R G N).toLieHom

/-- The congruence-kernel tangent map into the coefficient-valued Lie algebra is injective. -/
theorem jetKernelTangentCoeffMap_injective :
    Function.Injective (jetKernelTangentCoeffMap R G N) :=
  (jetTangentLieEquiv R G N).injective.comp
    (Subtype.val_injective.comp (jetKernelLieEquiv R G N).injective)

end JetComparison

section BareDerivativeNaturality

open TrivSqZeroExt

variable (R C D : Type) [CommRing R] [CommRing C] [CommRing D] [HopfAlgebra R C] [HopfAlgebra R D]

/-- The scalar component of the dual-number point of a derivation is the counit. -/
theorem bareDerivationEquiv_fst
    (d : Multiplicative (TangentLie R C)) (a : C) :
    ((bareDerivationEquiv R C d).val.ofConv a).fst = Bialgebra.counitAlgHom R C a := by
  have h := congrArg WithConv.ofConv (bareDerivationEquiv R C d).property
  rw [AlgHom.mapValue_apply, ofConv_toConv, Bialgebra.ofConv_one_eq_counitAlgHom] at h
  exact AlgHom.congr_fun h a

/-- The dual-number point of the differential is precomposition of the point. -/
theorem bareDerivationEquiv_mapDomain (f : C →ₐc[R] D) (d : TangentLie R D) :
    (bareDerivationEquiv R C (Multiplicative.ofAdd (derivationCompLieHom (B := R) f d))).val =
      BialgHom.mapDomain f (bareDerivationEquiv R D (Multiplicative.ofAdd d)).val := by
  apply ofConv_injective
  apply AlgHom.ext
  intro a
  rw [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply]
  apply TrivSqZeroExt.ext
  · rw [bareDerivationEquiv_fst, bareDerivationEquiv_fst]
    exact (LinearMap.congr_fun f.counit_comp a).symm
  · rw [bareDerivationEquiv_snd, bareDerivationEquiv_snd, toAdd_ofAdd, toAdd_ofAdd,
      derivationCompLieHom_apply, algEquivSelf_derivationComp_apply]

end BareDerivativeNaturality

section FirstJetNaturality

open scoped Polynomial

variable (R G S T : Type) [CommRing R] [CommRing G] [HopfAlgebra R G]
  [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]

private theorem firstJetPointsEquiv_apply_apply
    (p : WithConv (HopfAlgebra.jetHopfAlgebra R G 1 →ₐ[R] S)) (a : G) :
    (firstJetPointsEquiv R G S p).ofConv a =
      truncatedConstantCoeff S 0 ((HopfAlgebra.jetPointsMulEquiv R G S 1 p).ofConv a) := by
  simp only [firstJetPointsEquiv, MulEquiv.trans_apply, MonoidHom.toMulEquiv,
    MulEquiv.coe_mk, Equiv.coe_fn_mk, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, AlgEquiv.restrictScalars_apply, firstJetConstantCoeffEquiv,
    AlgEquiv.ofAlgHom_apply]

private theorem firstJetPointsEquiv_mapValue (φ : S →ₐ[R] T)
    (p : WithConv (HopfAlgebra.jetHopfAlgebra R G 1 →ₐ[R] S)) :
    firstJetPointsEquiv R G T (AlgHom.mapValue φ p) =
      AlgHom.mapValue φ (firstJetPointsEquiv R G S p) := by
  have he : ((truncatedConstantCoeff T 0).restrictScalars R).comp
      (AdjoinRoot.mapAlgHom φ (Polynomial.X ^ 1) (Polynomial.X ^ 1) (by simp)) =
      φ.comp ((truncatedConstantCoeff S 0).restrictScalars R) := by
    apply AdjoinRoot.algHom_ext'
    · ext a
      simp [AdjoinRoot.mapAlgHom, truncatedConstantCoeff]
    · simp [AdjoinRoot.mapAlgHom, truncatedConstantCoeff]
  apply ofConv_injective
  ext a
  simp only [firstJetPointsEquiv_apply_apply, HopfAlgebra.jetPointsMulEquiv_naturality]
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    firstJetPointsEquiv_apply_apply]
  exact AlgHom.congr_fun he ((HopfAlgebra.jetPointsMulEquiv R G S 1 p).ofConv a)

end FirstJetNaturality

section JetTangentReduction

open scoped Polynomial
open TrivSqZeroExt

variable (R G : Type) [CommRing R] [CommRing G] [HopfAlgebra R G] (N : ℕ)

local notation "Q" => AdjoinRoot (Polynomial.X ^ (N + 1) : R[X])
local notation "Qε" => AdjoinRoot (Polynomial.X ^ (N + 1) : (DualNumber R)[X])
local notation "J" => HopfAlgebra.jetHopfAlgebra R G (N + 1)

/-- Truncated coefficients and dual-number base change commute. -/
def jetDualCoefficientEquiv : Qε ≃ₐ[R] DualNumber Q :=
  (AdjoinRoot.tensorXPowAlgEquiv R (DualNumber R) (N + 1)).symm.trans
    (dualNumberAlgebraTensorAlgEquiv R R Q)

/-- The constant-coefficient map commutes with dual-number base change. -/
theorem jetDualCoefficientEquiv_constantCoeff (y : Qε) :
    (truncatedConstantCoeff (DualNumber R) N) y =
      (truncatedConstantCoeff R N).dualNumberMap (jetDualCoefficientEquiv R N y) := by
  let e := AdjoinRoot.tensorXPowAlgEquiv R (DualNumber R) (N + 1)
  let D := dualNumberAlgebraTensorAlgEquiv R R Q
  let π := truncatedConstantCoeff R N
  let πD := truncatedConstantCoeff (DualNumber R) N
  have he : (πD.restrictScalars R).comp e.toAlgHom = π.dualNumberMap.comp D.toAlgHom := by
    apply Algebra.TensorProduct.ext
    · apply AdjoinRoot.algHom_ext
      change πD (e (AdjoinRoot.root (Polynomial.X ^ (N + 1) : R[X]) ⊗ₜ[R] 1)) =
        π.dualNumberMap (D (AdjoinRoot.root (Polynomial.X ^ (N + 1) : R[X]) ⊗ₜ[R] 1))
      rw [AdjoinRoot.tensorXPowAlgEquiv_root_tmul_one, dualNumberAlgebraTensorAlgEquiv_tmul_one]
      ext <;> simp [π, πD, truncatedConstantCoeff]
    · apply AlgHom.ext
      intro x
      change πD (e (1 ⊗ₜ[R] x)) = π.dualNumberMap (D (1 ⊗ₜ[R] x))
      rw [AdjoinRoot.tensorXPowAlgEquiv_one_tmul, ← AdjoinRoot.algebraMap_eq,
        AlgHom.commutes, Algebra.algebraMap_self_apply]
      apply TrivSqZeroExt.ext
      · simpa only [D, π, dualNumberAlgebraTensorAlgEquiv_tmul_fst, one_mul,
          AlgHom.dualNumberMap_fst, Algebra.algebraMap_self_apply] using
          ((truncatedConstantCoeff R N).commutes x.fst).symm
      · simpa only [D, π, dualNumberAlgebraTensorAlgEquiv_tmul_snd, one_mul,
          AlgHom.dualNumberMap_snd, Algebra.algebraMap_self_apply] using
          ((truncatedConstantCoeff R N).commutes x.snd).symm
  exact (congrArg πD (e.apply_symm_apply y).symm).trans (AlgHom.congr_fun he (e.symm y))

/-- The Lie comparison extracts the infinitesimal part of the actual jet point. -/
theorem jetTangentLieEquiv_snd (d : TangentLie R J) (h : G) :
    Bialgebra.CounitAlgebra.algEquivSelf R G Q (jetTangentLieEquiv R G N d h) =
      (jetDualCoefficientEquiv R N
        ((HopfAlgebra.jetPointsMulEquiv R G (DualNumber R) (N + 1)
          (bareDerivationEquiv R J (Multiplicative.ofAdd d)).val).ofConv h)).snd := by
  change Bialgebra.CounitAlgebra.algEquivSelf R G Q
      ((tangentBaseChangeLieEquiv (R := R) (K := Q) (H := G)).symm
        (weilTangentLieHom R Q (Q ⊗[R] G) d) h) = _
  rw [tangentBaseChangeLieEquiv_symm_apply, AlgEquiv.apply_symm_apply, weilTangentLieHom_snd]
  simp only [weilDualPointsEquiv, MulEquiv.trans_apply, AlgEquiv.mapValueMulEquiv_apply,
    AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    Algebra.WeilRestriction.pointsMulEquiv_apply, HopfAlgebra.jetPointsMulEquiv_apply_apply,
    jetDualCoefficientEquiv, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  generalize (Algebra.WeilRestriction.homEquiv R Q (Q ⊗[R] G) (DualNumber R)
    (bareDerivationEquiv R J (Multiplicative.ofAdd d)).val.ofConv) (1 ⊗ₜ[R] h) = z
  induction z using TensorProduct.inductionOn with
  | tmul b x => simp
  | add x y hx hy => simp only [map_add, snd_add, hx, hy]

/-- The full jet Lie equivalence intertwines evaluation at zero with reduction
at the first jet. -/
theorem jetTangentLieEquiv_constantCoeff_eq_zero_iff (d : TangentLie R J) :
    Derivation.lieMapValue (A := G) ((truncatedConstantCoeff R N).restrictScalars R)
      (jetTangentLieEquiv R G N d) = 0 ↔
      derivationCompLieHom (B := R) (jetToFirst R G N) d = 0 := by
  let U := HopfAlgebra.jetHopfAlgebra R G 1
  let p := (bareDerivationEquiv R J (Multiplicative.ofAdd d)).val
  let d₀ := derivationCompLieHom (B := R) (jetToFirst R G N) d
  let p₀ := BialgHom.mapDomain (jetToFirst R G N) p
  let E := firstJetPointsEquiv R G (DualNumber R)
  have hp₀ : (bareDerivationEquiv R U (Multiplicative.ofAdd d₀)).val = p₀ :=
    bareDerivationEquiv_mapDomain R U J (jetToFirst R G N) d
  have hscalar : AlgHom.mapValue (fstHom R R R) (E p₀) = 1 := by
    rw [← firstJetPointsEquiv_mapValue]
    dsimp only [p₀]
    rw [← BialgHom.mapDomain_mapValue_apply,
      (bareDerivationEquiv R J (Multiplicative.ofAdd d)).property, map_one, map_one]
  have hsnd (a : G) : Bialgebra.CounitAlgebra.algEquivSelf R G R
      (Derivation.lieMapValue (A := G) ((truncatedConstantCoeff R N).restrictScalars R)
        (jetTangentLieEquiv R G N d) a) = ((E p₀).ofConv a).snd := by
    rw [Derivation.lieMapValue_apply, Bialgebra.CounitAlgebra.algEquivSelf_map,
      jetTangentLieEquiv_snd]
    have hc := congrArg snd (jetDualCoefficientEquiv_constantCoeff R N
      ((HopfAlgebra.jetPointsMulEquiv R G (DualNumber R) (N + 1) p).ofConv a))
    rw [AlgHom.dualNumberMap_snd] at hc
    change _ = (WithConv.ofConv
      (firstJetPointsEquiv R G (DualNumber R) (jetReductionPoints R G (DualNumber R) N p)) a).snd
    rw [firstJetPointsEquiv_reduction, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]
    exact hc.symm
  have hzero (C : Type) [CommRing C] [HopfAlgebra R C] :
      (bareDerivationEquiv R C (Multiplicative.ofAdd (0 : TangentLie R C))).val = 1 := by
    apply ofConv_injective
    apply AlgHom.ext
    intro a
    apply TrivSqZeroExt.ext
    · simp [bareDerivationEquiv_fst, AlgHom.convOne_apply, algebraMap_eq_inl']
    · simp [bareDerivationEquiv_snd, AlgHom.convOne_apply, algebraMap_eq_inl']; rfl
  constructor
  · intro h
    have he : E p₀ = 1 := by
      apply ofConv_injective
      apply AlgHom.ext
      intro a
      apply TrivSqZeroExt.ext
      · simpa only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, fstHom_apply,
          AlgHom.convOne_apply, algebraMap_eq_inl', fst_inl] using
          AlgHom.congr_fun (congrArg ofConv hscalar) a
      · rw [← hsnd, h]
        simp [AlgHom.convOne_apply, algebraMap_eq_inl']; rfl
    have hker : p₀ = 1 := E.injective (he.trans (map_one E).symm)
    have hd : (bareDerivationEquiv R U (Multiplicative.ofAdd d₀)).val =
        (bareDerivationEquiv R U (Multiplicative.ofAdd (0 : TangentLie R U))).val :=
      hp₀.trans (hker.trans (hzero U).symm)
    exact Multiplicative.ofAdd.injective ((bareDerivationEquiv R U).injective (Subtype.ext hd))
  · intro hd
    have hker : p₀ = 1 := hp₀.symm.trans (by rw [show d₀ = 0 from hd, hzero])
    ext a
    apply (Bialgebra.CounitAlgebra.algEquivSelf R G R).injective
    rw [hsnd, hker, map_one]
    simp [AlgHom.convOne_apply, algebraMap_eq_inl']; rfl

/-- The congruence-kernel tangent Lie algebra is the kernel of coefficient evaluation at zero. -/
def jetKernelTangentPositiveEquiv :
    TangentLie R (jetKernelHopfAlgebra R G N) ≃ₗ⁅R⁆
      (Derivation.lieMapValue (A := G) ((truncatedConstantCoeff R N).restrictScalars R)).ker := by
  let E := jetTangentLieEquiv R G N
  let Eker : (derivationCompLieHom (B := R) (jetToFirst R G N)).ker ≃ₗ⁅R⁆
      (Derivation.lieMapValue (A := G) ((truncatedConstantCoeff R N).restrictScalars R)).ker :=
    { toFun x := ⟨E x.val,
        (jetTangentLieEquiv_constantCoeff_eq_zero_iff R G N x.val).2 x.property⟩
      invFun y := ⟨E.symm y.val,
        (jetTangentLieEquiv_constantCoeff_eq_zero_iff R G N (E.symm y.val)).1
          (by
            change Derivation.lieMapValue (A := G) ((truncatedConstantCoeff R N).restrictScalars R)
              (E (E.symm y.val)) = 0
            rw [E.apply_symm_apply]
            exact LieHom.mem_ker.mp y.property)⟩
      left_inv x := Subtype.ext (E.symm_apply_apply x.val)
      right_inv y := Subtype.ext (E.apply_symm_apply y.val)
      map_add' x y := Subtype.ext (E.map_add x.val y.val)
      map_smul' c x := Subtype.ext (E.map_smul c x.val)
      map_lie' := fun {x y} ↦ Subtype.ext (E.map_lie x.val y.val) }
  exact (jetKernelLieEquiv R G N).trans Eker

end JetTangentReduction

end ExoticS4.ArcGroup.Unipotent
