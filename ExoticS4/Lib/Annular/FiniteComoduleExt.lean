module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian
import ExoticS4.Lib.Annular.FiniteComoduleSubextension
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import TauCeti.Algebra.Homology.Ext.Efface

/-!
# Ext of finite-dimensional rational comodules

For the finite-subextension comparison in X l.4347–4349, the inclusion of finite-dimensional
comodules into all comodules over a field induces an isomorphism on Ext in every degree.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TauCeti

namespace ExoticS4.Annular

universe u v w a b

variable {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- Given a positive-degree Ext class in the category of all comodules between two
finite-dimensional comodules, its pullback along some epimorphism from a finite-dimensional
comodule is zero (X l.4347–4349). -/
theorem exists_finite_epi_mk₀_comp_eq_zero
    [HasExt.{b} (ComoduleCat.{u, v, w} k C)]
    {X Y : FGComoduleCat.{u, v, w} k C} {n : ℕ} (e : Ext.{b} X.obj Y.obj (n + 1)) :
    ∃ (Z : FGComoduleCat.{u, v, w} k C) (q : Z ⟶ X), Epi q ∧
      (Ext.mk₀ (FGComoduleCat.incl.map q)).comp e (zero_add _) = 0 := by
  obtain ⟨M, p, hp, he⟩ := e.exists_epi_mk₀_comp_eq_zero
  let S := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  have hS : S.ShortExact := { exact := ShortComplex.exact_kernel p }
  let : Module.Finite k S.X₃ := X.property
  obtain ⟨M₀, _, _, hM₀, _, hT, _⟩ := exists_finite_comodule_subextension S hS
  let Z : FGComoduleCat.{u, v, w} k C := ⟨ComoduleCat.of k C M₀, hM₀⟩
  let j : Z.obj ⟶ M := ComoduleCat.ofHom k C M₀.subtype
  let q : Z ⟶ X := ObjectProperty.homMk (j ≫ p)
  have hq : Epi (FGComoduleCat.incl.map q) := hT.epi_g
  refine ⟨Z, q, FGComoduleCat.incl.epi_of_epi_map hq, ?_⟩
  change (Ext.mk₀ (j ≫ p)).comp e _ = 0
  rw [← Ext.mk₀_comp_mk₀_assoc, he, Ext.comp_zero]

/-- Given Ext in the indicated universes for both categories, the exact inclusion of
finite-dimensional comodules into all comodules induces a bijection on Ext in every degree
(X l.4347–4349). -/
theorem finite_comodule_mapExt_bijective_of_hasExt
    [HasExt.{a} (FGComoduleCat.{u, v, w} k C)] [HasExt.{b} (ComoduleCat.{u, v, w} k C)]
    (X Y : FGComoduleCat.{u, v, w} k C) (n : ℕ) :
    Function.Bijective (FGComoduleCat.incl.mapExtAddHom.{a, b} X Y n) := by
  let F : FGComoduleCat.{u, v, w} k C ⥤ ComoduleCat.{u, v, w} k C := FGComoduleCat.incl
  change Function.Bijective (F.mapExtAddHom.{a, b} X Y n)
  induction n generalizing X with
  | zero =>
    simpa [Ext.mapExactFunctor₀] using ⟨Functor.Faithful.map_injective, Functor.Full.map_surjective⟩
  | succ n ih =>
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro e he
      obtain ⟨Z, p, hp, hp₀⟩ := e.exists_epi_mk₀_comp_eq_zero
      let S := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
      have hS : S.ShortExact := { exact := ShortComplex.exact_kernel p }
      obtain ⟨c, hc⟩ := Ext.contravariant_sequence_exact₃ hS Y e hp₀ (add_comm 1 n)
      have hc₀ : (hS.map_of_exact F).extClass.comp (F.mapExtAddHom S.X₁ Y n c)
          (add_comm 1 n) = 0 := by
        simpa only [Functor.mapExtAddHom_apply, Ext.mapExactFunctor_comp,
          Ext.mapExactFunctor_extClass] using
            (congrArg (F.mapExtAddHom S.X₃ Y (n + 1)) hc).trans he
      obtain ⟨d, hd⟩ := Ext.contravariant_sequence_exact₁ (hS.map_of_exact F) (F.obj Y)
        (F.mapExtAddHom S.X₁ Y n c) (add_comm 1 n) hc₀
      obtain ⟨d₀, hd₀⟩ := (ih S.X₂).surjective d
      have hc' : (Ext.mk₀ S.f).comp d₀ (zero_add n) = c := by
        apply (ih S.X₁).injective
        rw [Functor.mapExtAddHom_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
          ← Functor.mapExtAddHom_apply, hd₀]
        exact hd
      rw [← hc, ← hc']
      exact hS.extClass_comp_assoc d₀
    · intro e
      obtain ⟨Z, p, hp, hp₀⟩ := exists_finite_epi_mk₀_comp_eq_zero e
      let S := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
      have hS : S.ShortExact := { exact := ShortComplex.exact_kernel p }
      obtain ⟨c, hc⟩ := Ext.contravariant_sequence_exact₃ (hS.map_of_exact F) (F.obj Y)
        e hp₀ (add_comm 1 n)
      obtain ⟨c₀, hc₀⟩ := (ih S.X₁).surjective c
      refine ⟨hS.extClass.comp c₀ (add_comm 1 n), ?_⟩
      rw [Functor.mapExtAddHom_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
        ← Functor.mapExtAddHom_apply, hc₀, hc]

attribute [local instance] HasExt.standard in
/-- Given two finite-dimensional comodules over a field, the exact inclusion into all
comodules induces a bijection on Ext between them in every natural degree (X l.4347–4349). -/
theorem finite_comodule_mapExt_bijective (X Y : FGComoduleCat.{u, v, w} k C) (n : ℕ) :
    Function.Bijective (FGComoduleCat.incl.mapExtAddHom X Y n) :=
  finite_comodule_mapExt_bijective_of_hasExt X Y n

end ExoticS4.Annular
