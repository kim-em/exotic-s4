module

public import ExoticS4.Lib.ArcGroup.Unipotent.DeRhamResolution
public import ExoticS4.Lib.ArcGroup.Unipotent.SL2JetCoordinates

/-!
# Rational and Chevalley–Eilenberg cohomology of finite `SL₂` congruence kernels

For X Lemma 7.9 (lines 4830–4913), the explicit polynomial presentation
instantiates the all-degree comparison and degree-one differentiation theorem
on the actual congruence-kernel Hopf algebra.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace ExoticS4.ArcGroup.Unipotent

variable (k : Type) [Field k] [CharZero k] (N : ℕ)

attribute [local instance] Comodule.trivial

/-- The rational and tangent CE complexes of the finite `SL₂` congruence kernel
are homotopy equivalent in characteristic zero. -/
def sl2JetCochainHomotopyEquiv :
    HomotopyEquiv (Comodule.Cohomology.cochainComplex k (SL2JetKernel k N) k)
      (TauCeti.LieModule.Cohomology.cochainComplex k (TangentLie k (SL2JetKernel k N))
        (TangentScalarModule k (SL2JetKernel k N))) :=
  polynomialHopfCochainHomotopyEquiv k _ (sl2JetKernelPolynomialEquiv k N)

/-- Rational cohomology of the finite `SL₂` congruence kernel agrees with the
cohomology of its intrinsic tangent Lie algebra in every degree. -/
def sl2JetCohomologyCEIso (n : ℕ) :
    Comodule.Cohomology.cohomology k (SL2JetKernel k N) k n ≅
      TauCeti.LieModule.Cohomology.cohomology k (TangentLie k (SL2JetKernel k N))
        (TangentScalarModule k (SL2JetKernel k N)) n :=
  polynomialHopfCohomologyCEIso k _ (sl2JetKernelPolynomialEquiv k N) n

/-- The actual first-cohomology differentiation map for every finite `SL₂`
congruence kernel is bijective in characteristic zero. -/
theorem sl2JetFirstCohomologyCE_bijective :
    Function.Bijective (firstCohomologyCEDifferentiation k (SL2JetKernel k N)) :=
  polynomialHopfFirstCohomologyCE_bijective k _ (sl2JetKernelPolynomialEquiv k N)

end ExoticS4.ArcGroup.Unipotent
