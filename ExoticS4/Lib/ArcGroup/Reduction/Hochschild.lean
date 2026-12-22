/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Hochschild.Cofree

/-!
# The two Hochschild complexes and cofree acyclicity

The resolution route to X Lemma 7.9 (lines 4830–4913), step A, needs acyclicity of
cofree coefficients for the complex actually used by `ArcGroup.rationalCohomology`.
Tau Ceti provides this for its cosimplicial Hochschild complex `Comodule.hochschildComplex`,
which is also the complex defining comodule cohomology, so the comparison here is the identity.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace ExoticS4.ArcGroup.Reduction

universe u v

variable (R : Type u) [CommRing R] (H : Type v) [Ring H] [Bialgebra R H]
variable (M : Type v) [AddCommGroup M] [Module R M] [TauCeti.Comodule R H M]

open TauCeti.Comodule

/-- The comparison of cochains. Tau Ceti now defines comodule cohomology directly through
`hochschildComplex`, so both sides are `hochschildCochains R H M n` and the comparison is the
identity. -/
def cochainsEquiv (n : ℕ) :
    hochschildCochains R H M n ≃ₗ[R] hochschildCochains R H M n :=
  LinearEquiv.refl R _

/-- The comparison respects every coface, including the coefficient coaction. -/
theorem cochainsEquiv_coface (n : ℕ) (i : Fin (n + 2)) :
    (cochainsEquiv R H M (n + 1)).toLinearMap ∘ₗ hochschildCoface R H M n i =
      hochschildCoface R H M n i ∘ₗ (cochainsEquiv R H M n).toLinearMap :=
  rfl

/-- The coface comparison intertwines the alternating-sum differentials. -/
theorem cochainsEquiv_d (n : ℕ) :
    (cochainsEquiv R H M (n + 1)).toLinearMap ∘ₗ hochschildDifferential R H M n =
      hochschildDifferential R H M n ∘ₗ (cochainsEquiv R H M n).toLinearMap :=
  rfl

/-- The Hochschild complex used for rational cohomology is the Hochschild complex of the
Hochschild cosimplicial module; since Tau Ceti defines comodule cohomology through
`hochschildComplex`, this is the identity isomorphism. -/
def hochschildIso : hochschildComplex R H M ≅ hochschildComplex R H M :=
  Iso.refl _

section Cofree

variable (N : Type v) [AddCommGroup N] [Module R N]

attribute [local instance] TauCeti.Comodule.cofree

/-- Cofree coefficients retract onto their cogenerators in degree zero, for the
complex used by `rationalCohomology`. No flatness assumption is needed. -/
def cofreeHomotopyEquiv :
    HomotopyEquiv (hochschildComplex R H (N ⊗[R] H))
      ((CochainComplex.single₀ (ModuleCat R)).obj (ModuleCat.of R N)) :=
  (HomotopyEquiv.ofIso (hochschildIso R H (N ⊗[R] H))).trans
    (hochschildComplexCofreeHomotopyEquiv R H N)

/-- Cofree coefficients are acyclic in positive degrees for actual Hochschild cohomology. -/
theorem exactAt_cofree (n : ℕ) :
    (hochschildComplex R H (N ⊗[R] H)).ExactAt (n + 1) :=
  (exactAt_hochschildComplex_cofree R H N n).of_iso
    (hochschildIso R H (N ⊗[R] H)).symm

/-- Positive rational cohomology of a cofree comodule vanishes. -/
theorem isZero_cohomology_cofree (n : ℕ) :
    Limits.IsZero (Cohomology.cohomology R H (N ⊗[R] H) (n + 1)) :=
  (exactAt_cofree R H N n).isZero_homology

end Cofree

section Retracts

variable {M} {N : Type v} [AddCommGroup N] [Module R N] [TauCeti.Comodule R H N]

/-- Acyclicity in any degree passes to retracts of coefficient comodules. -/
theorem isZero_cohomology_of_retract (i : Hom R H M N) (r : Hom R H N M)
    (h : r.comp i = Hom.id R H M) (n : ℕ)
    (hN : Limits.IsZero (Cohomology.cohomology R H N n)) :
    Limits.IsZero (Cohomology.cohomology R H M n) := by
  have hh : HomologicalComplex.homologyMap (Cohomology.cochainComplexMap i) n ≫
      HomologicalComplex.homologyMap (Cohomology.cochainComplexMap r) n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, ← Cohomology.cochainComplexMap_comp, h,
      Cohomology.cochainComplexMap_id, HomologicalComplex.homologyMap_id]
  exact (Limits.IsZero.iff_id_eq_zero _).mpr (hh.symm.trans (by simp [hN.eq_zero_of_tgt]))

end Retracts

end ExoticS4.ArcGroup.Reduction
