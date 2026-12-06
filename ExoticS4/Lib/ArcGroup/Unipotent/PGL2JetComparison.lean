module

public import ExoticS4.Lib.ArcGroup.Unipotent.EtaleJetKernels
public import ExoticS4.Lib.ArcGroup.Unipotent.SL2JetComparison
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.CentralIsogeny
public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Etale
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Etale

/-!
# Rational and Chevalley–Eilenberg cohomology of finite `PGL₂` congruence kernels

The étale central isogeny from `SL₂` identifies these kernels in characteristic
zero. The polynomial presentation and rational/CE comparison then transfer
to the actual finite `PGL₂` kernels (X Lemma 7.9, lines 4830–4913).
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace ExoticS4.ArcGroup.Unipotent


variable (k : Type) [Field k] [CharZero k]

/-- The central isogeny `SL₂ → PGL₂` is étale in characteristic zero. -/
theorem sl2ConjugationMap_etale :
    (SpecialLinear.conjugationMap 2 k).hom.toAlgHom.toRingHom.Etale := by
  have h := SpecialLinear.isCentralIsogeny_conjugationMap 2 k
  exact (CommHopfAlgCat.etale_iff_algebraEtale_quotient_kernelHopfIdeal
    (SpecialLinear.conjugationMap 2 k) h.faithfullyFlat).mpr
      h.isIsogeny.algebraEtale_quotient_kernelHopfIdeal_of_charZero

variable (N : ℕ)

/-- Coordinate Hopf algebra of the finite first congruence kernel in `PGL₂` jets. -/
abbrev PGL2JetKernel :=
  jetKernelHopfAlgebra k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N

/-- The central isogeny identifies the actual finite rank-two congruence kernels. -/
def pgl2JetKernelEquivSL2 : PGL2JetKernel k N ≃ₐc[k] SL2JetKernel k N :=
  etaleJetKernelEquiv k _ _ N (SpecialLinear.conjugationMap 2 k).hom
    (sl2ConjugationMap_etale k).formallyEtale

/-- The finite `PGL₂` congruence kernel has the same finite polynomial presentation. -/
def pgl2JetKernelPolynomialEquiv :
    PGL2JetKernel k N ≃ₐ[k] MvPolynomial (Fin 3 × Fin N) k :=
  (pgl2JetKernelEquivSL2 k N).toAlgEquiv.trans (sl2JetKernelPolynomialEquiv k N)

attribute [local instance] Comodule.trivial

/-- All-degree comparison for the finite `PGL₂` congruence kernel with its actual
tangent Lie algebra. -/
def pgl2JetCohomologyCEIso (n : ℕ) :
    Comodule.Cohomology.cohomology k (PGL2JetKernel k N) k n ≅
      TauCeti.LieModule.Cohomology.cohomology k (TangentLie k (PGL2JetKernel k N))
        (TangentScalarModule k (PGL2JetKernel k N)) n :=
  polynomialHopfCohomologyCEIso k _ (pgl2JetKernelPolynomialEquiv k N) n

/-- Actual first rational cohomology differentiation for every finite `PGL₂`
congruence kernel is bijective in characteristic zero. -/
theorem pgl2JetFirstCohomologyCE_bijective :
    Function.Bijective (firstCohomologyCEDifferentiation k (PGL2JetKernel k N)) :=
  polynomialHopfFirstCohomologyCE_bijective k _ (pgl2JetKernelPolynomialEquiv k N)

end ExoticS4.ArcGroup.Unipotent
