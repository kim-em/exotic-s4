/-
Degree-one bijectivity foundations for X Lemma 7.9, step B.
-/
module

public import ExoticS4.Lib.ArcGroup.Unipotent.LowDegree
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Rigidity
public import TauCeti.Algebra.Bialgebra.SymmetricAlgebra.Lift
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.Basic

/-!
# Degree-one comparison foundations

For the characteristic-zero route to X Lemma 7.9 (lines 4830–4913), the first
comparison sends primitive functions to their differentials at the identity.
This file addresses injectivity and the vector-group base case; it does not
assume the general unipotent comparison or higher-degree acyclicity.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

namespace ExoticS4.ArcGroup.Unipotent

variable (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H]

/-- The additive character represented by a primitive function, on coordinate algebras.
This uses the vector-group coordinate convention of TauCeti. -/
def additiveCharacter (p : PrimitiveFunctions k H) : SymmetricAlgebra k k →ₐc[k] H :=
  SymmetricAlgebra.liftBialgHom ((LinearMap.id : k →ₗ[k] k).smulRight (p : H))
    (fun r ↦ (PrimitiveFunctions k H).smul_mem r p.property)

@[simp]
theorem additiveCharacter_ι (p : PrimitiveFunctions k H) (r : k) :
    additiveCharacter k H p (SymmetricAlgebra.ι k k r) = r • (p : H) :=
  SymmetricAlgebra.liftBialgHom_ι _ _ r

/-- Equality of differentiated primitives gives equality of differentials of their
additive characters, including the counit coefficient transport. -/
theorem additiveCharacter_differential_eq (p q : PrimitiveFunctions k H)
    (hpq : primitiveDifferentiation k H p = primitiveDifferentiation k H q) :
    derivationCompLieHom (B := k) (additiveCharacter k H p) =
      derivationCompLieHom (B := k) (additiveCharacter k H q) := by
  apply LieHom.ext fun d ↦ SymmetricAlgebra.derivation_ext fun r ↦ ?_
  apply (Bialgebra.CounitAlgebra.algEquivSelf k (SymmetricAlgebra k k) k).injective
  have h := congrArg (fun f ↦ f.val d) hpq
  have hd := (Bialgebra.CounitAlgebra.algEquivSelf k H k).injective
    ((TrivialLieModule.equiv k (TangentLie k H) k).symm.injective h)
  simp [derivationCompLieHom_apply, derivationComp_apply, hd]

variable [CharZero k] [Algebra.FiniteType k H]

/-- In characteristic zero, differentiation of additive characters is injective on
any geometrically connected finite-type affine group. This proves the injectivity
part of step B without assuming a unipotent comparison theorem. -/
theorem primitiveDifferentiation_injective_of_connected
    (hH : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.of k H)) :
    Function.Injective (primitiveDifferentiation k H) := by
  intro p q hpq
  have hf := CommHopfAlgCat.Hom.eq_of_derivationCompLieHom_eq_of_geometricallyConnected hH
    (CommHopfAlgCat.ofHom (additiveCharacter k H p))
    (CommHopfAlgCat.ofHom (additiveCharacter k H q))
    (additiveCharacter_differential_eq k H p q hpq)
  exact Subtype.ext <| by
    simpa using congrArg
      (fun (f : CommHopfAlgCat.of k (SymmetricAlgebra k k) ⟶ CommHopfAlgCat.of k H) ↦
        f.hom (SymmetricAlgebra.ι k k 1)) hf

end ExoticS4.ArcGroup.Unipotent
