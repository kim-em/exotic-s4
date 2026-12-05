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
Tau Ceti provides this for its cosimplicial Hochschild complex; this file compares
that complex with `Comodule.Cohomology.cochainComplex`.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace ExoticS4.ArcGroup.Reduction

universe u v

variable (R : Type u) [CommRing R] (H : Type v) [Ring H] [Bialgebra R H]
variable (M : Type v) [AddCommGroup M] [Module R M] [TauCeti.Comodule R H M]

open TauCeti.Comodule

/-- The comparison adds the same tensor factor on the right in both implementations. -/
def cochainsEquiv : (n : ℕ) →
    Cohomology.cochains R H M n ≃ₗ[R] hochschildCochains R H M n
  | 0 => LinearEquiv.refl R M
  | n + 1 => TensorProduct.congr (cochainsEquiv n) (LinearEquiv.refl R H)

/-- The comparison respects every coface, including the coefficient coaction. -/
theorem cochainsEquiv_coface (n : ℕ) (i : Fin (n + 2)) :
    (cochainsEquiv R H M (n + 1)).toLinearMap ∘ₗ Cohomology.coface R H M n i =
      hochschildCoface R H M n i ∘ₗ (cochainsEquiv R H M n).toLinearMap := by
  induction n with
  | zero =>
    induction i using Fin.lastCases with
    | last =>
      ext x
      simp only [cochainsEquiv, TensorProduct.congr_refl_refl, LinearEquiv.refl_toLinearMap,
        LinearMap.id_comp, LinearMap.comp_id]
      rw [Cohomology.coface_last_apply, hochschildCoface_last_apply]
    | cast i =>
      rw [hochschildCoface_zero_castSucc, Subsingleton.elim i 0]
      simp [cochainsEquiv]
  | succ n ih =>
    induction i using Fin.lastCases with
    | last =>
      apply LinearMap.ext
      intro x
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        Cohomology.coface_last_apply R H M (n + 1) x,
        hochschildCoface_last_apply R H M (n + 1)]
      exact TensorProduct.congr_tmul _ _ _ _
    | cast i =>
      induction i using Fin.lastCases with
      | last =>
        have hc : Cohomology.coface R H M (n + 1) (Fin.last (n + 1)).castSucc =
            cofreeCoact R H (Cohomology.cochains R H M n) :=
          TensorProduct.ext' fun x h => (Cohomology.coface_succ_castSucc_last_apply
            R H M n x h).trans (cofreeCoact_tmul x h).symm
        rw [hc, hochschildCoface_succ_castSucc_last]
        exact (cofreeCoact_comp_rTensor (cochainsEquiv R H M n).toLinearMap).symm
      | cast i =>
        rw [Cohomology.coface_succ_castSucc_castSucc,
          hochschildCoface_succ_castSucc_castSucc]
        exact (LinearMap.rTensor_comp _ _ _).symm.trans
          ((congrArg (LinearMap.rTensor H) (ih i.castSucc)).trans
            (LinearMap.rTensor_comp _ _ _))

/-- The coface comparison intertwines the alternating-sum differentials. -/
theorem cochainsEquiv_d (n : ℕ) :
    (cochainsEquiv R H M (n + 1)).toLinearMap ∘ₗ Cohomology.d R H M n =
      hochschildDifferential R H M n ∘ₗ (cochainsEquiv R H M n).toLinearMap := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Cohomology.d_apply,
    hochschildDifferential_apply]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← LinearMap.comp_apply, cochainsEquiv_coface, LinearMap.comp_apply]
  norm_cast

/-- The Hochschild complex used for rational cohomology is isomorphic to the
alternating-coface complex of the Hochschild cosimplicial module. -/
def hochschildIso : Cohomology.cochainComplex R H M ≅ hochschildComplex R H M :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (cochainsEquiv R H M n).toModuleIso) (by
    rintro n _ rfl
    rw [Cohomology.cochainComplex_d_succ, hochschildComplex_d]
    exact ModuleCat.hom_ext (cochainsEquiv_d R H M n).symm)

section Cofree

variable (N : Type v) [AddCommGroup N] [Module R N]

attribute [local instance] TauCeti.Comodule.cofree

/-- Cofree coefficients retract onto their cogenerators in degree zero, for the
complex used by `rationalCohomology`. No flatness assumption is needed. -/
def cofreeHomotopyEquiv :
    HomotopyEquiv (Cohomology.cochainComplex R H (N ⊗[R] H))
      ((CochainComplex.single₀ (ModuleCat R)).obj (ModuleCat.of R N)) :=
  (HomotopyEquiv.ofIso (hochschildIso R H (N ⊗[R] H))).trans
    (hochschildComplexCofreeHomotopyEquiv R H N)

/-- Cofree coefficients are acyclic in positive degrees for actual Hochschild cohomology. -/
theorem exactAt_cofree (n : ℕ) :
    (Cohomology.cochainComplex R H (N ⊗[R] H)).ExactAt (n + 1) :=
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
