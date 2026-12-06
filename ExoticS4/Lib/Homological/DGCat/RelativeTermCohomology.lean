module

public import ExoticS4.Lib.Homological.DGCat.CohomologyBar
public import ExoticS4.Lib.Homological.DGCat.RelativeBarSupport
public import ExoticS4.Lib.Homological.DGCat.RelativeRemainderBound

/-!
# Tested relative terms and derived diagonal cofibers

Restriction of a counit remainder compares to a suspended relative diagonal
cofiber. Iterating this comparison and testing by the right cap computes the
total cohomology of each induced term in the relative resolution (F l.3022–3041).
The comparison works for any dg functor over a field. The string decomposition
over the symbol rings of the cohomology category is a further step.
-/

public section

namespace ExoticS4.DGCat

open GComplex Strict

variable {k : Type} [Field k] {C D : DGCat k}

private noncomputable def cohomologyEquiv {X Y : GComplex k} (f : GComplex.Hom X Y)
    (hf : f.QuasiIso) : X.H ≃ₗ[k] Y.H :=
  LinearEquiv.ofBijective f.mapH hf

/-- Each restricted remainder inserts one derived relative diagonal cofiber.
This equivalence forgets the homological suspension in each step
(F l.3022–3026 and X l.8148–8152). -/
noncomputable def DGFunctor.relativeRemainderCohomology (F : DGFunctor C D) (L : D.LeftModule) :
    ∀ (n : ℕ) (M : C.RightModule),
      (barTensor M (F.restrictLeft (F.relativeRemainder L n))).H ≃ₗ[k]
        (barTensor M (F.relativeLeftTerm L n)).H
  | 0, M => LinearEquiv.refl k (barTensor M (F.restrictLeft L)).H
  | n + 1, M =>
    let Y := F.relativeRemainder L n
    let X := F.restrictLeft Y
    let P := F.relativeCofiber
    let K := LeftModule.cone (F.relativeUnit X)
    let p := F.relativeRemainderProjection Y
    let a := F.relativeDiagonalMap.tensorLeftCofiber X
    let σ := barTensorSuspend M K
    cohomologyEquiv (barMap M p)
      (barMap_quasiIso M p (F.relativeRemainderProjection_quasiIso Y)) ≪≫ₗ
      (cohomologyEquiv σ (σ.quasiIso_of_bijective (barTensorSuspend_bijective M K))).symm ≪≫ₗ
      (shiftCohomology (barTensor M K)).symm ≪≫ₗ
      (cohomologyEquiv (barMap M a)
        (barMap_quasiIso M a (F.relativeDiagonalMap.tensorLeftCofiber_quasiIso X))).symm ≪≫ₗ
      cohomologyEquiv (barModuleAssoc M P X) (barModuleAssoc_quasiIso M P X) ≪≫ₗ
      F.relativeRemainderCohomology L n (P.tensorRight M) ≪≫ₗ
      (cohomologyEquiv (barModuleAssoc M P (F.relativeLeftTerm L n))
        (barModuleAssoc_quasiIso M P (F.relativeLeftTerm L n))).symm

/-- Test the induced term on the target category and compute it by the
iterated derived relative balances on the source (F l.3022–3033). -/
noncomputable def DGFunctor.testedRelativeTermCohomology (F : DGFunctor C D)
    (M : D.RightModule) (L : D.LeftModule) (n : ℕ) :
    (barTensor M (F.induceLeft (F.restrictLeft (F.relativeRemainder L n)))).H ≃ₗ[k]
      (barTensor (F.restrictRight M) (F.relativeLeftTerm L n)).H :=
  cohomologyEquiv (F.derivedChangeOfRings M (F.restrictLeft (F.relativeRemainder L n)))
    (F.derivedChangeOfRings_quasiIso M (F.restrictLeft (F.relativeRemainder L n))) ≪≫ₗ
  F.relativeRemainderCohomology L n (F.restrictRight M)

/-- A supporting exterior prime survives on a term with iterated derived
relative balances, provided that the exterior actions respect the counit,
remainder, and term comparisons (F l.3022–3041). -/
theorem DGFunctor.exists_mem_support_relativeLeftTerm (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (M : D.RightModule) (L : D.LeftModule)
    {R : Type*} [CommRing R]
    [∀ i, Module R (barTensor M (F.relativeRemainder L i)).H]
    [∀ i, Module R (barTensor M (F.induceLeft (F.restrictLeft (F.relativeRemainder L i)))).H]
    [∀ i, Module R (barTensor (F.restrictRight M) (F.relativeLeftTerm L i)).H]
    (aug : ∀ i, (barTensor M (F.induceLeft (F.restrictLeft (F.relativeRemainder L i)))).H →ₗ[R]
      (barTensor M (F.relativeRemainder L i)).H)
    (step : ∀ i, (barTensor M (F.relativeRemainder L i)).H →ₗ[R]
      (barTensor M (F.relativeRemainder L (i + 1))).H)
    (haug : ∀ i η, aug i η = (barMap M (F.relativeAug (F.relativeRemainder L i))).mapH η)
    (hstep : ∀ i ξ, step i ξ = (barMap M (F.relativeRemainderStep L i)).mapH ξ)
    (hterm : ∀ i (s : R) ξ,
      F.testedRelativeTermCohomology M L i (s • ξ) = s • F.testedRelativeTermCohomology M L i ξ)
    (p : PrimeSpectrum R) (hp : p ∈ Module.support R (barTensor M (F.relativeRemainder L 0)).H) :
    ∃ i, p ∈ Module.support R (barTensor (F.restrictRight M) (F.relativeLeftTerm L i)).H := by
  obtain ⟨i, hi⟩ := F.exists_mem_support_relativeAug hsurj M L aug step haug hstep p hp
  let e : (barTensor M (F.induceLeft (F.restrictLeft (F.relativeRemainder L i)))).H ≃ₗ[R]
      (barTensor (F.restrictRight M) (F.relativeLeftTerm L i)).H :=
    { (F.testedRelativeTermCohomology M L i).toAddEquiv with map_smul' := hterm i }
  exact ⟨i, Module.support_subset_of_injective e.toLinearMap e.injective hi⟩

end ExoticS4.DGCat
