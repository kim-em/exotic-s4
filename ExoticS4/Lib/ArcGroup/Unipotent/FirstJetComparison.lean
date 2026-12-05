module

public import ExoticS4.Lib.ArcGroup.Unipotent.FirstJet
public import ExoticS4.Lib.ArcGroup.Unipotent.FirstCE
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType

/-!
# First rational/CE comparison for the first congruence kernel

For the characteristic-zero route to X Lemma 7.9 (lines 4830–4913), transport
actual differentiation through the vector-group presentation of `ker(J₂G → G)`.
The resulting bijectivity concerns the existing rational-to-CE map, rather than
an arbitrarily chosen equivalence of its source and target. Higher congruence
kernels and higher cohomological degrees require further comparison theorems.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

namespace ExoticS4.ArcGroup.Unipotent

variable {k A B : Type} [CommRing k] [CommRing A] [Bialgebra k A]
  [CommRing B] [Bialgebra k B]

/-- Coordinate equivalences transport primitive regular functions. -/
def coordinatePrimitiveEquiv (e : A ≃ₐc[k] B) :
    PrimitiveFunctions k A ≃ₗ[k] PrimitiveFunctions k B where
  toFun p := ⟨e p, by simpa only [map_one, PrimitiveFunctions, Coalgebra.mem_skewPrimitive,
    BialgEquiv.coe_toBialgHom] using p.property.map e.toBialgHom⟩
  invFun p := ⟨e.symm p, by simpa only [map_one, PrimitiveFunctions, Coalgebra.mem_skewPrimitive,
    BialgEquiv.coe_toBialgHom] using p.property.map e.symm.toBialgHom⟩
  left_inv p := Subtype.ext (e.symm_apply_apply p)
  right_inv p := Subtype.ext (e.apply_symm_apply p)
  map_add' p q := Subtype.ext (map_add e (p : A) (q : A))
  map_smul' r p := Subtype.ext (map_smul e r (p : A))

/-- The differential of a coordinate equivalence is an actual Lie equivalence. -/
def coordinateTangentEquiv (e : A ≃ₐc[k] B) : TangentLie k B ≃ₗ⁅k⁆ TangentLie k A where
  toFun := derivationCompLieHom (B := k) e.toBialgHom
  invFun := derivationCompLieHom (B := k) e.symm.toBialgHom
  map_add' := map_add _
  map_smul' := map_smul _
  map_lie' := (derivationCompLieHom (B := k) e.toBialgHom).map_lie _ _
  left_inv d := by
    simpa only [derivationCompLieHom_apply] using
      derivationComp_derivationComp_eq_self_of_comp_eq_id e.toBialgHom e.symm.toBialgHom
        e.comp_symm d
  right_inv d := by
    simpa only [derivationCompLieHom_apply] using
      derivationComp_derivationComp_eq_self_of_comp_eq_id e.symm.toBialgHom e.toBialgHom
        e.symm_comp d

section VectorModel
variable (k M B : Type) [Field k] [CharZero k] [AddCommGroup M] [Module k M]
  [Module.Finite k M] [CommRing B] [Bialgebra k B]

local notation "S" => SymmetricAlgebra k M
local notation "T" => TangentLie k B
local notation "V" => TrivialLieModule k T k

omit [CharZero k] [Module.Finite k M] in
/-- A vector-group coordinate presentation makes the tangent Lie algebra abelian. -/
theorem vectorModelTangentIsAbelian (e : S ≃ₐc[k] B) : IsLieAbelian T :=
  (coordinateTangentEquiv e).injective.isLieAbelian inferInstance

/-- Perfect tangent pairing in a vector-group coordinate presentation. -/
def vectorModelPairingEquiv (e : S ≃ₐc[k] B) : M ≃ₗ[k] (T →ₗ[k] V) :=
  (vectorPairingEquiv k M).trans
    (LinearEquiv.arrowCongr (coordinateTangentEquiv e).symm.toLinearEquiv
      ((TrivialLieModule.equiv k (TangentLie k S) k).trans
        (TrivialLieModule.equiv k T k).symm))

omit [CharZero k] in
/-- The transported pairing is differentiation of the corresponding linear coordinate. -/
theorem vectorModelPairingEquiv_apply (e : S ≃ₐc[k] B) (m : M) (d : T) :
    vectorModelPairingEquiv k M B e m d =
      differentiate k B (e (SymmetricAlgebra.ι k M m)) d := by
  apply (TrivialLieModule.equiv k T k).injective
  simp only [vectorModelPairingEquiv, LinearEquiv.trans_apply, LinearEquiv.arrowCongr_apply,
    LinearEquiv.apply_symm_apply, vectorPairingEquiv_apply]
  exact (differentiate_naturality k S e.toBialgHom (SymmetricAlgebra.ι k M m) d).symm

/-- The first-cocycle comparison in any finite vector-group coordinate presentation. -/
def vectorModelDifferentiationEquiv (e : S ≃ₐc[k] B) :
    PrimitiveFunctions k B ≃ₗ[k] LieModule.Cohomology.oneCocycle k T V :=
  letI := vectorModelTangentIsAbelian k M B e
  ((vectorPrimitiveEquiv k M).trans (coordinatePrimitiveEquiv e)).symm.trans
    ((vectorModelPairingEquiv k M B e).trans
      (LinearEquiv.ofTop _ (LieModule.Cohomology.oneCocycle_eq_top_of_isLieAbelian k T V)).symm)

/-- Transport through coordinates gives the existing differentiation map. -/
theorem vectorModelDifferentiationEquiv_eq (e : S ≃ₐc[k] B) :
    (vectorModelDifferentiationEquiv k M B e).toLinearMap = primitiveDifferentiation k B := by
  ext p d
  obtain ⟨m, rfl⟩ := ((vectorPrimitiveEquiv k M).trans (coordinatePrimitiveEquiv e)).surjective p
  change vectorModelPairingEquiv k M B e
      (((vectorPrimitiveEquiv k M).trans (coordinatePrimitiveEquiv e)).symm
        (((vectorPrimitiveEquiv k M).trans (coordinatePrimitiveEquiv e)) m)) d =
    differentiate k B (e (SymmetricAlgebra.ι k M m)) d
  simpa only [LinearEquiv.symm_apply_apply] using vectorModelPairingEquiv_apply k M B e m d

/-- Bijectivity is invariant under an actual vector-group coordinate presentation. -/
theorem vectorModelPrimitiveDifferentiation_bijective (e : S ≃ₐc[k] B) :
    Function.Bijective (primitiveDifferentiation k B) := by
  simpa only [← vectorModelDifferentiationEquiv_eq k M B e, LinearEquiv.coe_toLinearMap] using
    (vectorModelDifferentiationEquiv k M B e).bijective

/-- Trivial rational coefficients for a vector-group coordinate model. -/
local instance vectorModelCoefficients : Comodule k B k := Comodule.trivial

/-- Differentiation on actual first rational cohomology is bijective for a vector model. -/
theorem vectorModelFirstCohomologyDifferentiation_bijective (e : S ≃ₐc[k] B) :
    Function.Bijective (firstCohomologyDifferentiation k B) := by
  exact (Function.Bijective.comp
    ⟨firstLieCohomologyMk_injective k T V,
      LieModule.Cohomology.firstCohomologyMk_surjective k T V⟩
    (vectorModelPrimitiveDifferentiation_bijective k M B e)).comp
      (rationalFirstCohomologyIsoPrimitive k B).toLinearEquiv.bijective

/-- The vector-model comparison targets actual categorical CE cohomology. -/
theorem vectorModelFirstCohomologyCE_bijective (e : S ≃ₐc[k] B) :
    Function.Bijective (firstCohomologyCEDifferentiation k B) := by
  exact (lieFirstCohomologyEquivLowDegree k T V).symm.bijective.comp
    (vectorModelFirstCohomologyDifferentiation_bijective k M B e)

end VectorModel

section FirstJetTangent
variable (k H : Type) [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- Intrinsic tangents of the first congruence kernel are the original tangent module.
This is a linear equivalence: the source bracket is zero and the bracket of `Lie(G)`
need not be zero. It models the positive current layer `u Lie(G)/u² Lie(G)`. -/
def firstJetKernelTangentLinearEquiv :
    TangentLie k (jetKernelHopfAlgebra k H 1) ≃ₗ[k] TangentLie k H :=
  (coordinateTangentEquiv (firstJetKernelVectorEquiv k H)).toLinearEquiv.trans
    ((AdditiveGroup.tangentLinearEquiv (R := k) (M := Bialgebra.CotangentSpace k H)
      (B := k)).trans (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)))

/-- The bracket on the first congruence-kernel tangent is zero, as in the first positive layer. -/
theorem firstJetKernelTangentIsAbelian :
    IsLieAbelian (TangentLie k (jetKernelHopfAlgebra k H 1)) :=
  (coordinateTangentEquiv (firstJetKernelVectorEquiv k H)).injective.isLieAbelian inferInstance

end FirstJetTangent

section FirstJet
variable (k H : Type) [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

local notation "K" => jetKernelHopfAlgebra k H 1
/-- Trivial rational coefficients for the first congruence kernel. -/
local instance firstJetCoefficients : Comodule k K k := Comodule.trivial

/-- Differentiation of primitive functions on `ker(J₂G → G)` is bijective in characteristic zero. -/
theorem firstJetKernelPrimitiveDifferentiation_bijective :
    Function.Bijective (primitiveDifferentiation k K) :=
  vectorModelPrimitiveDifferentiation_bijective k (Bialgebra.CotangentSpace k H) K
    (firstJetKernelVectorEquiv k H)

/-- The first congruence kernel has bijective differentiation on actual rational H¹. -/
theorem firstJetKernelFirstCohomologyDifferentiation_bijective :
    Function.Bijective (firstCohomologyDifferentiation k K) :=
  vectorModelFirstCohomologyDifferentiation_bijective k (Bialgebra.CotangentSpace k H) K
    (firstJetKernelVectorEquiv k H)

/-- The first congruence-kernel comparison lands in the genuine all-degree CE complex. -/
theorem firstJetKernelFirstCohomologyCE_bijective :
    Function.Bijective (firstCohomologyCEDifferentiation k K) :=
  vectorModelFirstCohomologyCE_bijective k (Bialgebra.CotangentSpace k H) K
    (firstJetKernelVectorEquiv k H)

/-- First rational cohomology and categorical CE H¹ of the first congruence kernel agree,
via the original differentiation map. -/
def firstJetKernelFirstCohomologyCEEquiv :
    Comodule.Cohomology.cohomology k K k 1 ≃ₗ[k]
      LieModule.Cohomology.cohomology k (TangentLie k K)
        (TrivialLieModule k (TangentLie k K) k) 1 :=
  LinearEquiv.ofBijective _ (firstJetKernelFirstCohomologyCE_bijective k H)

end FirstJet

end ExoticS4.ArcGroup.Unipotent
