/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.Induced
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# Fixed complexes of injective resolutions

The fixed-point functor used in the alternative algebraic route to X Lemma 7.9
(lines 4830–4913). It acts on the actual fixed submodules of rational comodules.
Additivity transports comparison homotopies between genuine injective resolutions.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped TensorProduct

namespace ExoticS4.ArcGroup.Reduction

universe u

variable (k : Type u) [Field k] (H : Type u) [Ring H] [Bialgebra k H]

/-- Fixed vectors and restriction of equivariant maps to fixed vectors. -/
@[implicit_reducible] def fixedFunctor : ComoduleCat.{u, u, u} k H ⥤ ModuleCat.{u} k where
  obj M := ModuleCat.of k (Comodule.fixedSubcomodule k H M)
  map f := ModuleCat.ofHom f.fixedMap
  map_id M := by
    ext x
    simp only [ModuleCat.hom_ofHom, ModuleCat.hom_id, LinearMap.id_apply,
      Comodule.Hom.fixedMap_apply]
    exact ComoduleCat.id_apply k H M x.val
  map_comp f g := by
    ext x
    simp only [ModuleCat.hom_ofHom, ModuleCat.hom_comp, LinearMap.comp_apply,
      Comodule.Hom.fixedMap_apply]
    exact ComoduleCat.comp_apply k H f g x.val

set_option backward.isDefEq.respectTransparency false in
instance : (fixedFunctor k H).Additive where
  map_add := by
    intro M N f g
    dsimp only [fixedFunctor]
    rw [← ModuleCat.ofHom_add]
    apply ModuleCat.hom_ext
    ext x
    have hadd : (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := by
      simpa only [ModuleCat.hom_add, ComoduleCat.forget₂_moduleCat_map] using
        congrArg ModuleCat.Hom.hom
          ((forget₂ (ComoduleCat k H) (ModuleCat k)).map_add (f := f) (g := g))
    simpa only [ModuleCat.hom_ofHom, LinearMap.add_apply, AddMemClass.coe_add,
      Comodule.Hom.fixedMap_apply, Comodule.Hom.coe_toLinearMap]
      using LinearMap.congr_fun hadd x.val

/-- Fixed vectors of a complex, with its actual restricted differentials. -/
def fixedComplex (C : CochainComplex (ComoduleCat.{u, u, u} k H) ℕ) :
    CochainComplex (ModuleCat.{u} k) ℕ :=
  ((fixedFunctor k H).mapHomologicalComplex (ComplexShape.up ℕ)).obj C

/-- Comparing two injective resolutions also compares their fixed complexes,
without asserting that taking fixed vectors preserves arbitrary exact complexes. -/
def fixedResolutionHomotopyEquiv {M : ComoduleCat.{u, u, u} k H}
    (I J : InjectiveResolution M) :
    HomotopyEquiv (fixedComplex k H I.cocomplex) (fixedComplex k H J.cocomplex) :=
  (fixedFunctor k H).mapHomotopyEquiv (I.homotopyEquiv J)

end ExoticS4.ArcGroup.Reduction
