/-
The additive base case for X Lemma 7.9, step B.
-/
module

public import ExoticS4.Lib.ArcGroup.Unipotent.FirstComparison

/-!
# First rational/Lie comparison for vector groups

The additive base case of the characteristic-zero comparison in X Lemma 7.9
(lines 4830–4913) is evaluation of linear coordinates on tangent vectors.
Finite-dimensionality makes this pairing perfect. This proves degree-one
bijectivity for vector groups, without assuming the higher-degree comparison.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

namespace ExoticS4.ArcGroup.Unipotent

variable (k M : Type) [Field k] [CharZero k] [AddCommGroup M] [Module k M]

local notation "S" => SymmetricAlgebra k M
local notation "T" => TangentLie k S
local notation "V" => TrivialLieModule k T k

/-- Linear coordinates are primitive functions of the vector group. -/
def vectorPrimitive : M →ₗ[k] PrimitiveFunctions k S :=
  (SymmetricAlgebra.ι k M).codRestrict _ (SymmetricAlgebra.isPrimitiveElem_ι)

/-- In characteristic zero, every primitive coordinate of a vector group is linear. -/
theorem vectorPrimitive_bijective : Function.Bijective (vectorPrimitive k M) := by
  refine ⟨?_, ?_⟩
  · exact fun x y h ↦ SymmetricAlgebra.ι_injective k M (congrArg Subtype.val h)
  · intro p
    obtain ⟨m, hm⟩ := (SymmetricAlgebra.isPrimitiveElem_iff_mem_range_ι (p : S)).mp p.property
    exact ⟨m, Subtype.ext hm⟩

/-- The coordinate module is exactly the module of primitive functions. -/
def vectorPrimitiveEquiv : M ≃ₗ[k] PrimitiveFunctions k S :=
  LinearEquiv.ofBijective _ (vectorPrimitive_bijective k M)

variable [Module.Finite k M]

/-- The vector-group tangent pairing, with the trivial coefficient synonym retained. -/
def vectorPairingEquiv : M ≃ₗ[k] (T →ₗ[k] V) :=
  (Module.evalEquiv k M).trans
    (LinearEquiv.arrowCongr (AdditiveGroup.tangentLinearEquiv (R := k) (M := M) (B := k)).symm
      (TrivialLieModule.equiv k T k).symm)

omit [CharZero k] in
/-- Evaluation of a linear coordinate is its differential at the identity. -/
theorem vectorPairingEquiv_apply (m : M) (d : T) :
    vectorPairingEquiv k M m d = differentiate k S (SymmetricAlgebra.ι k M m) d := by
  change (TrivialLieModule.equiv k T k).symm
    (AdditiveGroup.tangentLinearEquiv d m) = _
  exact congrArg (TrivialLieModule.equiv k T k).symm (AdditiveGroup.tangentLinearEquiv_apply d m)

/-- The degree-one comparison equivalence for a finite-dimensional vector group. -/
def vectorDifferentiationEquiv : PrimitiveFunctions k S ≃ₗ[k]
    LieModule.Cohomology.oneCocycle k T V :=
  (vectorPrimitiveEquiv k M).symm.trans ((vectorPairingEquiv k M).trans
    (LinearEquiv.ofTop _ (LieModule.Cohomology.oneCocycle_eq_top_of_isLieAbelian k T V)).symm)

/-- The equivalence constructed from evaluation is the existing differentiation map. -/
theorem vectorDifferentiationEquiv_eq :
    (vectorDifferentiationEquiv k M).toLinearMap = primitiveDifferentiation k S := by
  ext p d
  obtain ⟨m, rfl⟩ := (vectorPrimitiveEquiv k M).surjective p
  change vectorPairingEquiv k M
    ((vectorPrimitiveEquiv k M).symm ((vectorPrimitiveEquiv k M) m)) d =
      differentiate k S (SymmetricAlgebra.ι k M m) d
  simpa only [LinearEquiv.symm_apply_apply] using vectorPairingEquiv_apply k M m d

/-- Differentiation is bijective for finite-dimensional vector groups in characteristic zero. -/
theorem vectorPrimitiveDifferentiation_bijective :
    Function.Bijective (primitiveDifferentiation k S) := by
  simpa only [← vectorDifferentiationEquiv_eq k M, LinearEquiv.coe_toLinearMap] using
    (vectorDifferentiationEquiv k M).bijective

/-- Trivial rational coefficients for the vector-group first-cohomology equivalence. -/
local instance vectorFirstTrivialComodule : Comodule k S k := Comodule.trivial

/-- The actual first rational cohomology of a vector group is linearly equivalent
to its first Lie cohomology, with the quotient of cocycles as target. -/
def vectorFirstCohomologyEquiv : Comodule.Cohomology.cohomology k S k 1 ≃ₗ[k]
    LieModule.Cohomology.firstCohomology k T V :=
  (rationalFirstCohomologyIsoPrimitive k S).toLinearEquiv.trans
    ((vectorPrimitiveEquiv k M).symm.trans ((vectorPairingEquiv k M).trans
      (LieModule.Cohomology.firstCohomologyEquivOfIsLieAbelian k T V).symm))

/-- The first-cohomology equivalence is the previously constructed differentiation map. -/
theorem vectorFirstCohomologyEquiv_eq :
    (vectorFirstCohomologyEquiv k M).toLinearMap = firstCohomologyDifferentiation k S := by
  ext x
  apply (LieModule.Cohomology.firstCohomologyEquivOfIsLieAbelian k T V).injective
  simp only [vectorFirstCohomologyEquiv, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, firstCohomologyDifferentiation,
    primitiveToFirstLieCohomology, LinearMap.comp_apply,
    LieModule.Cohomology.firstCohomologyEquivOfIsLieAbelian_apply_mk]
  ext d
  rw [CategoryTheory.Iso.toLinearEquiv_apply]
  simpa only [vectorDifferentiationEquiv, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    LinearEquiv.ofTop_symm_apply] using
    congrArg (fun f ↦ f.val d) (LinearMap.congr_fun (vectorDifferentiationEquiv_eq k M)
      ((rationalFirstCohomologyIsoPrimitive k S).hom.hom x))

/-- Bijectivity of the existing map on actual first rational cohomology. -/
theorem vectorFirstCohomologyDifferentiation_bijective :
    Function.Bijective (firstCohomologyDifferentiation k S) := by
  simpa only [← vectorFirstCohomologyEquiv_eq k M, LinearEquiv.coe_toLinearMap] using
    (vectorFirstCohomologyEquiv k M).bijective

end ExoticS4.ArcGroup.Unipotent
