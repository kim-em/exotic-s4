/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.Injective
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Adjunction

/-!
# Acyclicity of induction of injective coefficients

An input to the Shapiro / acyclic-resolution route to X Lemma 7.9
(lines 4830–4913), step A: corestriction is exact on underlying vector spaces,
so its right adjoint sends injectives to injectives. Such induced coefficients
are acyclic for the actual Hochschild complex. This does not assert Shapiro
for arbitrary coefficients, which also requires exactness of induction.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace ExoticS4.ArcGroup.Reduction

universe u

variable {k : Type u} [Field k] {C D : Type u}
  [Ring C] [Bialgebra k C] [Ring D] [Bialgebra k D]

/-- Corestriction along a coalgebra map preserves monomorphisms over a field. -/
instance corestrict_preservesMonomorphisms (f : C →ₗc[k] D) :
    (ComoduleCat.corestrict.{u, u, u, u} f).PreservesMonomorphisms where
  preserves := by
    intro X Y g hg
    apply ConcreteCategory.mono_of_injective
    change Function.Injective ((forget₂ (ComoduleCat k C) (ModuleCat k)).map g).hom
    exact (ModuleCat.mono_iff_injective _).mp (inferInstance)

/-- Cotensor induction takes injective coefficients to injective comodules. -/
theorem injective_induced (f : C →ₗc[k] D) (M : ComoduleCat.{u, u, u} k D)
    [Injective M] : Injective ((ComoduleCat.inducedFunctor f).obj M) :=
  Injective.injective_of_adjoint (ComoduleCat.inducedAdjunction f) M

/-- The induction of an injective comodule has zero positive Hochschild cohomology. -/
theorem isZero_cohomology_induced_of_injective (f : C →ₗc[k] D)
    (M : ComoduleCat.{u, u, u} k D) [Injective M] (n : ℕ) :
    Limits.IsZero (Comodule.Cohomology.cohomology k C
      ((ComoduleCat.inducedFunctor f).obj M) (n + 1)) := by
  let _ := injective_induced f M
  exact isZero_cohomology_of_injective k C ((ComoduleCat.inducedFunctor f).obj M) n

end ExoticS4.ArcGroup.Reduction
