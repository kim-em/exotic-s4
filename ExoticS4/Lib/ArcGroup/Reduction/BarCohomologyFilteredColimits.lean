/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.BarTotalizationFilteredColimits
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible

/-!
# Filtered colimits of signed rational bar cohomology

For the rational cochains in X lines 4345–4353, a common termwise lower
bound gives preservation of the coefficient colimit by signed bar
totalization. Exactness of filtered colimits of vector spaces then gives
preservation in every cohomological degree.
-/

open CategoryTheory CategoryTheory.Limits TauCeti

namespace ExoticS4.ArcGroup.Reduction.Standard

universe u

variable (k : Type u) [Field k] (H : Type u) [Ring H] [Bialgebra k H]
  {J : Type u} [SmallCategory J] [IsFiltered J]

public noncomputable section

private theorem preservesColimit_barCohomology
    {F : J ⥤ CochainComplex (ComoduleCat.{u, u, u} k H) ℤ} (b : ℤ)
    (hF : ∀ j, (F.obj j).IsStrictlyGE b) (n : ℤ) :
    PreservesColimit F
      (barTotalization k H ⋙ HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (.up ℤ) n) := by
  have := preservesColimit_barTotalization k H b hF
  have : PreservesColimitsOfShape J
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (.up ℤ) n) :=
    preservesColimitsOfShape_of_natIso
      (HomologicalComplex.homologyFunctorIso (ModuleCat.{u} k) (.up ℤ) n).symm
  infer_instance

/-- Given a small filtered diagram of coefficient complexes with a common termwise lower
bound `b`, the canonical comparison from the filtered colimit of the degree-`n` cohomologies
of the signed rational bar totalizations to the degree-`n` cohomology of the signed bar
totalization of the coefficient colimit is an isomorphism for every integer `n`
(X lines 4345–4353). -/
def barCohomologyColimitIso
    {F : J ⥤ CochainComplex (ComoduleCat.{u, u, u} k H) ℤ} (b : ℤ)
    (hF : ∀ j, (F.obj j).IsStrictlyGE b) (n : ℤ) :
    colimit (F ⋙ (barTotalization k H ⋙
      HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (.up ℤ) n)) ≅
      ((barTotalization k H).obj (colimit F)).homology n := by
  have := preservesColimit_barCohomology k H b hF n
  exact (preservesColimitIso _ F).symm

/-- Given a stage `j` of a small filtered coefficient diagram with a common termwise lower
bound `b`, the forward cohomology comparison on that stage is induced by applying signed
rational bar totalization to the coefficient colimit structure map at `j`
(X lines 4345–4353). -/
@[reassoc (attr := simp)]
theorem ι_barCohomologyColimitIso_hom
    {F : J ⥤ CochainComplex (ComoduleCat.{u, u, u} k H) ℤ} (b : ℤ)
    (hF : ∀ j, (F.obj j).IsStrictlyGE b) (n : ℤ) (j : J) :
    colimit.ι _ j ≫ (barCohomologyColimitIso k H b hF n).hom =
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (.up ℤ) n).map
        ((barTotalization k H).map (colimit.ι F j)) := by
  have := preservesColimit_barCohomology k H b hF n
  exact ι_preservesColimitIso_inv _ _ j

/-- Given a morphism between small filtered coefficient diagrams with a common termwise
lower bound `b`, the signed rational bar cohomology comparison is natural in the diagram
in every integer degree (X lines 4345–4353). -/
@[reassoc]
theorem barCohomologyColimitIso_naturality
    {F G : J ⥤ CochainComplex (ComoduleCat.{u, u, u} k H) ℤ} (α : F ⟶ G) (b : ℤ)
    (hF : ∀ j, (F.obj j).IsStrictlyGE b) (hG : ∀ j, (G.obj j).IsStrictlyGE b) (n : ℤ) :
    colimMap (Functor.whiskerRight α (barTotalization k H ⋙
      HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (.up ℤ) n)) ≫
        (barCohomologyColimitIso k H b hG n).hom =
      (barCohomologyColimitIso k H b hF n).hom ≫
        (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (.up ℤ) n).map
          ((barTotalization k H).map (colimMap α)) := by
  apply colimit.hom_ext
  intro j
  simp only [ι_colimMap_assoc, Functor.whiskerRight_app, Functor.comp_map,
    ι_barCohomologyColimitIso_hom, ι_barCohomologyColimitIso_hom_assoc,
    ← Functor.map_comp, ι_colimMap]

end

end ExoticS4.ArcGroup.Reduction.Standard
