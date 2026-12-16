/-
The actual CE target of the degree-one comparison for X Lemma 7.9.
-/
module

public import ExoticS4.Lib.ArcGroup.Unipotent.VectorFirst
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.Algebra.Homology.ModuleCat.HomologyOfDEqZero

/-!
# First cohomology in the all-degree Chevalley–Eilenberg complex

For step B of X Lemma 7.9 (lines 4830–4913), the degree-one differentiation map
must target the same categorical CE cohomology used in higher degrees. With
trivial coefficients, the incoming differential vanishes and the one-form
kernel is the low-degree cocycle space. This file makes both identifications,
transports differentiation to the actual CE target, proves connected-group
injectivity, and proves vector-group bijectivity. It does not assume a
higher-degree unipotent comparison or a group-side weight stabilization.
-/

@[expose] public section

noncomputable section
open CategoryTheory TauCeti TauCeti.LieModule.Cohomology
namespace ExoticS4.ArcGroup.Unipotent
variable (R L M : Type) [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- The one-form equivalence identifies the kernel of the actual CE differential with low-degree
cocycles. -/
theorem map_ker_d_one :
    (d R L M 1).ker.map (oneCochainEquiv R L M).toLinearMap = oneCocycle R L M := by
  refine Submodule.ext fun f ↦ ?_
  obtain ⟨ω, rfl⟩ := (oneCochainEquiv R L M).surjective f
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LinearMap.mem_ker,
    ← (twoCochainEquiv R L M).map_eq_zero_iff, twoCochainEquiv_d_one]
  rw [mem_oneCocycle_iff]
  rw [← Submodule.coe_eq_zero, LinearMap.ext_iff]
  simp only [LinearMap.ext_iff, LinearMap.zero_apply,
    _root_.LieModule.Cohomology.twoCochain_val_apply,
    _root_.LieModule.Cohomology.d₁₂_apply_apply, sub_eq_zero]
  exact forall_congr' fun x ↦ forall_congr' fun y ↦ eq_comm


variable [LieModule.IsTrivial L M]

/-- Trivial coefficients have zero incoming differential in degree one of the actual CE complex. -/
theorem ce_incoming_one_eq_zero : (cochainComplex R L M).d 0 1 = 0 := by
  rw [cochainComplex_d_succ]
  ext ω v
  change d R L M 0 ω v = 0
  simp only [d_zero_apply, LieModule.IsTrivial.trivial]


omit [LieModule.IsTrivial L M] in
/-- The categorical degree-one CE differential has the same kernel
under the one-form equivalence. -/
theorem map_ker_first_ce_d :
    (LinearMap.ker ((cochainComplex R L M).d 1 2).hom).map
      (oneCochainEquiv R L M).toLinearMap = oneCocycle R L M := by
  rw [cochainComplex_d_succ]
  exact map_ker_d_one R L M

/-- For trivial coefficients, the projection from cocycles to first Lie cohomology is injective. -/
theorem firstLieCohomologyMk_injective : Function.Injective (firstCohomologyMk R L M) := by
  intro f g h
  obtain ⟨m, hm⟩ := (firstCohomologyMk_eq_iff R L M f g).mp h
  apply sub_eq_zero.mp
  rw [← hm]
  apply Subtype.ext
  ext x
  simp only [d₀₁Cocycle_coe, d₀₁_apply, LieModule.IsTrivial.trivial,
    Submodule.coe_zero, LinearMap.zero_apply]

/-- Actual first CE cohomology is its cocycle space when coefficients are trivial. -/
def lieFirstCohomologyEquivCocycles :
    cohomology R L M 1 ≃ₗ[R] oneCocycle R L M :=
  (cochainComplex R L M).homologyEquivOfIncomingDEqZero (i := 0) (k := 2) (by simp) (by simp)
    (oneCochainEquiv R L M) (ce_incoming_one_eq_zero R L M) (map_ker_first_ce_d R L M)

/-- The all-degree CE complex and the low-degree quotient give the same first cohomology. -/
def lieFirstCohomologyEquivLowDegree :
    cohomology R L M 1 ≃ₗ[R] firstCohomology R L M :=
  (lieFirstCohomologyEquivCocycles R L M).trans
    (Submodule.quotEquivOfEqBot _ (oneCoboundary_eq_bot_of_isTrivial R L M)).symm


section Rational
variable (k A : Type) [CommRing k] [CommRing A] [Bialgebra k A]
/-- Trivial coefficients for rational-to-CE differentiation. -/
local instance rationalCECoefficients : Comodule k A k := Comodule.trivial

/-- Differentiation from actual rational first cohomology to actual categorical CE first
cohomology. -/
def firstCohomologyCEDifferentiation : Comodule.Cohomology.cohomology k A k 1 →ₗ[k]
    cohomology k (TangentLie k A) (TrivialLieModule k (TangentLie k A) k) 1 :=
  (lieFirstCohomologyEquivLowDegree k (TangentLie k A)
    (TrivialLieModule k (TangentLie k A) k)).symm.toLinearMap.comp
      (firstCohomologyDifferentiation k A)
end Rational

section Connected
variable (k H : Type) [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]
/-- Trivial coefficients for the connected-group first-cohomology comparison. -/
local instance connectedCECoefficients : Comodule k H k := Comodule.trivial

/-- Connected finite-type affine groups in characteristic zero have injective first-cohomology
differentiation into the low-degree quotient. -/
theorem firstCohomologyDifferentiation_injective_of_connected
    (hH : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.of k H)) :
    Function.Injective (firstCohomologyDifferentiation k H) := by
  intro x y h
  apply (rationalFirstCohomologyIsoPrimitive k H).toLinearEquiv.injective
  rw [CategoryTheory.Iso.toLinearEquiv_apply, CategoryTheory.Iso.toLinearEquiv_apply]
  apply primitiveDifferentiation_injective_of_connected k H hH
  exact firstLieCohomologyMk_injective k (TangentLie k H)
    (TrivialLieModule k (TangentLie k H) k) h

/-- Connected finite-type affine groups in characteristic zero have injective differentiation into
actual first CE cohomology. -/
theorem firstCohomologyCEDifferentiation_injective_of_connected
    (hH : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.of k H)) :
    Function.Injective (firstCohomologyCEDifferentiation k H) := by
  exact (lieFirstCohomologyEquivLowDegree k (TangentLie k H)
    (TrivialLieModule k (TangentLie k H) k)).symm.injective.comp
      (firstCohomologyDifferentiation_injective_of_connected k H hH)
end Connected

section Vector
variable (k M : Type) [Field k] [CharZero k] [AddCommGroup M] [Module k M] [Module.Finite k M]
local notation "S" => SymmetricAlgebra k M
local notation "T" => TangentLie k S
local notation "V" => TrivialLieModule k T k
/-- Trivial coefficients for the vector-group CE comparison. -/
local instance vectorCECoefficients : Comodule k S k := Comodule.trivial

/-- For finite-dimensional vector groups in characteristic zero, first-cohomology differentiation
into the actual CE complex is bijective. -/
theorem vectorFirstCohomologyCE_bijective :
    Function.Bijective (firstCohomologyCEDifferentiation k S) := by
  exact (lieFirstCohomologyEquivLowDegree k T V).symm.bijective.comp
    (vectorFirstCohomologyDifferentiation_bijective k M)

/-- The first rational/CE comparison equivalence of a finite-dimensional vector group; this is the
additive base case of step B. -/
def vectorFirstCohomologyCEEquiv : Comodule.Cohomology.cohomology k S k 1 ≃ₗ[k]
    cohomology k T V 1 :=
  LinearEquiv.ofBijective _ (vectorFirstCohomologyCE_bijective k M)
end Vector

end ExoticS4.ArcGroup.Unipotent
