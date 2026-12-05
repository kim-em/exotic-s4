/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.Hochschild
public import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives

/-!
# Injective coefficients are Hochschild acyclic

For the resolution route to X Lemma 7.9 (lines 4830–4913), step A, the
Hochschild complex must compute the right derived functor of fixed points.
This file supplies its vanishing on injective coefficients: an injective
comodule is a retract of a cofree comodule through its coaction.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped TensorProduct

namespace ExoticS4.ArcGroup.Reduction

universe u

attribute [local instance] Comodule.cofree

variable (R : Type u) [CommRing R] (H : Type u) [Ring H] [Bialgebra R H]

/-- Injective coefficients have no positive Hochschild cohomology.
This uses the complex in `ArcGroup.rationalCohomology`, rather than an assumed
derived-functor identification. -/
theorem isZero_cohomology_of_injective (M : ComoduleCat.{u, u, u} R H)
    [Injective M] (n : ℕ) :
    Limits.IsZero (Comodule.Cohomology.cohomology R H M (n + 1)) := by
  let i : M ⟶ ComoduleCat.cofree R H (ModuleCat.of R M) :=
    Comodule.Hom.cofreeLift LinearMap.id
  have hi : Function.Injective i := by
    change Function.Injective (Comodule.Hom.cofreeLift
      (LinearMap.id : M →ₗ[R] M) : M → M ⊗[R] H)
    intro x y h
    apply Comodule.coact_injective (R := R) (C := H)
    simpa only [Comodule.Hom.cofreeLift_apply, LinearMap.rTensor_id, LinearMap.id_apply] using h
  let _ : Mono i := ConcreteCategory.mono_of_injective i hi
  let r := Injective.factorThru (𝟙 M) i
  exact isZero_cohomology_of_retract R H i r (Injective.comp_factorThru (𝟙 M) i)
    (n + 1) (isZero_cohomology_cofree R H M n)

end ExoticS4.ArcGroup.Reduction
