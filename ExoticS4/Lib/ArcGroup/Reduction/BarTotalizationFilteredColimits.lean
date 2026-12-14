/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.Annular.FiniteComoduleFilteredColimits
public import ExoticS4.Lib.ArcGroup.Reduction.BarTotalization
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Colimits of bounded-below rational bar totalizations

For the rational cochains in X lines 4345–4353 and 4923–4926, a common
lower bound gives the same finite coproduct index in each total degree
throughout the diagram. Evaluation and right tensor preserve the
colimits of the summands, and the finite coproduct preserves them.
-/

open CategoryTheory CategoryTheory.Limits TauCeti

namespace ExoticS4.ArcGroup.Reduction.Standard

universe u

variable (k : Type u) [Field k] (H : Type u) [Ring H] [Bialgebra k H]

@[expose] public noncomputable section

attribute [local instance] barTotalShape

private abbrev Coefficients := CochainComplex (ComoduleCat.{u, u, u} k H) ℤ

private abbrev barCochains (p : ℕ) : ComoduleCat.{u, u, u} k H ⥤ ModuleCat.{u} k :=
  Comodule.Cohomology.cochainComplexFunctor k H ⋙ HomologicalComplex.eval _ _ p

private abbrev barBidegree (p : ℕ) (q : ℤ) : Coefficients k H ⥤ ModuleCat.{u} k :=
  HomologicalComplex.eval _ _ q ⋙ barCochains k H p

private abbrev totalDegree (n : ℤ) : Coefficients k H ⥤ ModuleCat.{u} k :=
  barTotalization k H ⋙ HomologicalComplex.eval _ _ n

set_option backward.isDefEq.respectTransparency false in
private theorem preservesColimitsOfShape_barCochains (J : Type u) [SmallCategory J] (p : ℕ) :
    PreservesColimitsOfShape J (barCochains k H p) := by
  let U := forget₂ (ComoduleCat.{u, u, u} k H) (ModuleCat.{u} k)
  have : U.IsLeftAdjoint := (ComoduleCat.cofreeAdjunction k H).isLeftAdjoint
  induction p with
  | zero =>
    let e : U ≅ barCochains k H 0 := NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro M N f
      dsimp only [Iso.refl_hom]
      rw [Category.comp_id, Category.id_comp]
      apply ModuleCat.hom_ext
      change f.toLinearMap = (((Comodule.Cohomology.cochainComplexFunctor k H).map f).f 0).hom
      simpa only [Comodule.Cohomology.cochainsMap_zero] using
        (Comodule.Cohomology.hom_cochainComplexFunctor_map_f f 0).symm)
    exact preservesColimitsOfShape_of_natIso e
  | succ p hp =>
    let e : barCochains k H p ⋙ MonoidalCategory.tensorRight (ModuleCat.of k H) ≅
        barCochains k H (p + 1) := NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro M N f
      dsimp only [Iso.refl_hom]
      rw [Category.comp_id, Category.id_comp]
      apply ModuleCat.hom_ext
      change (((Comodule.Cohomology.cochainComplexFunctor k H).map f).f p).hom.rTensor H =
        (((Comodule.Cohomology.cochainComplexFunctor k H).map f).f (p + 1)).hom
      rw [Comodule.Cohomology.hom_cochainComplexFunctor_map_f,
        Comodule.Cohomology.hom_cochainComplexFunctor_map_f, Comodule.Cohomology.cochainsMap_succ])
    have : PreservesColimitsOfShape J (MonoidalCategory.tensorRight (ModuleCat.of k H)) :=
      preservesColimitsOfShape_of_natIso
        (BraidedCategory.tensorLeftIsoTensorRight (ModuleCat.of k H))
    exact preservesColimitsOfShape_of_natIso e

private def barDiagonal (b n : ℤ) :
    Coefficients k H ⥤ Discrete (Fin (n - b + 1).toNat) ⥤ ModuleCat.{u} k where
  obj K := Discrete.functor fun p => (barBidegree k H p (n - p)).obj K
  map f := Discrete.natTrans fun p => (barBidegree k H p.as (n - p.as)).map f
  map_id K := by
    ext1
    funext p
    exact (barBidegree k H p.as (n - p.as)).map_id K
  map_comp f g := by
    ext1
    funext p
    exact (barBidegree k H p.as (n - p.as)).map_comp f g

private theorem preservesColimitsOfShape_barDiagonal (J : Type u) [SmallCategory J]
    (b n : ℤ) : PreservesColimitsOfShape J (barDiagonal k H b n ⋙ colim) := by
  have : PreservesColimitsOfShape J (barDiagonal k H b n) := by
    apply preservesColimitsOfShape_of_evaluation
    intro p
    have := preservesColimitsOfShape_barCochains k H J p.as
    change PreservesColimitsOfShape J (barBidegree k H p.as (n - p.as))
    infer_instance
  infer_instance

private abbrev barDiagonalCofan (b n : ℤ) (K : Coefficients k H) :
    Cocone ((barDiagonal k H b n).obj K) :=
  Cofan.mk ((totalDegree k H n).obj K) fun (p : Fin (n - b + 1).toNat) =>
    ((barBicomplex k H).obj K).ιTotal (.up ℤ) p (n - p) n (by
      change (p : ℕ) + (n - (p : ℕ)) = n
      omega)

private def barDiagonalInclusion (b n : ℤ) :
    barDiagonal k H b n ⋙ colim ⟶ totalDegree k H n where
  app K := colimit.desc _ (barDiagonalCofan k H b n K)
  naturality {K L} f := by
    apply colimit.hom_ext
    intro p
    change colimit.ι _ p ≫ colimMap ((barDiagonal k H b n).map f) ≫
        colimit.desc _ (barDiagonalCofan k H b n L) =
      colimit.ι _ p ≫ colimit.desc _ (barDiagonalCofan k H b n K) ≫
        (totalDegree k H n).map f
    rw [ι_colimMap_assoc, colimit.ι_desc_assoc, colimit.ι_desc]
    exact (HomologicalComplex₂.ιTotal_map _ _ ((barBicomplex k H).map f)
      (.up ℤ) p.as (n - p.as) n (by change (p.as : ℕ) + (n - (p.as : ℕ)) = n; omega)).symm

private theorem isIso_barDiagonalInclusion (K : Coefficients k H) (b n : ℤ)
    [K.IsStrictlyGE b] : IsIso ((barDiagonalInclusion k H b n).app K) := by
  change IsIso (barTotalizationDiagonalIso k H K b n).inv
  infer_instance

variable {J : Type u} [SmallCategory J]

private theorem isStrictlyGE_of_isColimit {F : J ⥤ Coefficients k H} {c : Cocone F}
    (hc : IsColimit c)
    (b : ℤ) (hF : ∀ j, (F.obj j).IsStrictlyGE b) : CochainComplex.IsStrictlyGE c.pt b := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro q hq
  rw [IsZero.iff_id_eq_zero]
  apply (isColimitOfPreserves (HomologicalComplex.eval _ _ q) hc).hom_ext
  intro j
  have := hF j
  exact ((F.obj j).isZero_of_isStrictlyGE b q hq).eq_of_src _ _

private def isColimit_totalDegree_mapCocone {F : J ⥤ Coefficients k H} {c : Cocone F}
    (hc : IsColimit c)
    (b : ℤ) (hF : ∀ j, (F.obj j).IsStrictlyGE b) (n : ℤ) :
    IsColimit ((totalDegree k H n).mapCocone c) := by
  let D := barDiagonal k H b n ⋙ colim
  let ι := barDiagonalInclusion k H b n
  letI := preservesColimitsOfShape_barDiagonal k H J b n
  let e : F ⋙ D ≅ F ⋙ totalDegree k H n :=
    NatIso.ofComponents (fun j => by
      letI := hF j
      letI := isIso_barDiagonalInclusion k H (F.obj j) b n
      exact asIso (ι.app (F.obj j))) (fun f => ι.naturality (F.map f))
  letI := isStrictlyGE_of_isColimit k H hc b hF
  letI := isIso_barDiagonalInclusion k H c.pt b n
  refine (IsColimit.equivOfNatIsoOfIso e (D.mapCocone c)
    ((totalDegree k H n).mapCocone c) ?_) (isColimitOfPreserves D hc)
  refine Cocone.ext (asIso (ι.app c.pt)) fun j => ?_
  change (e.inv.app j ≫ D.map (c.ι.app j)) ≫ ι.app c.pt =
    (totalDegree k H n).map (c.ι.app j)
  have h : D.map (c.ι.app j) ≫ ι.app c.pt =
      e.hom.app j ≫ (totalDegree k H n).map (c.ι.app j) := ι.naturality (c.ι.app j)
  rw [Category.assoc, h, Iso.inv_hom_id_app_assoc]

/-- Given a small diagram of coefficient complexes with a common lower bound `b`,
the signed rational bar totalization preserves its colimit (X lines 4345–4353 and
4923–4926). This applies in particular to small filtered diagrams. -/
theorem preservesColimit_barTotalization
    {F : J ⥤ CochainComplex (ComoduleCat.{u, u, u} k H) ℤ} (b : ℤ)
    (hF : ∀ j, (F.obj j).IsStrictlyGE b) : PreservesColimit F (barTotalization k H) :=
  ⟨fun hc => ⟨HomologicalComplex.isColimitOfEval _ _
    (isColimit_totalDegree_mapCocone k H hc b hF)⟩⟩

/-- Given a small diagram of coefficient complexes with a common lower bound `b`,
the canonical colimit comparison is an isomorphism of signed rational bar total
cochain complexes (X lines 4345–4353 and 4923–4926). -/
def barTotalizationColimitIso
    {F : J ⥤ CochainComplex (ComoduleCat.{u, u, u} k H) ℤ} (b : ℤ)
    (hF : ∀ j, (F.obj j).IsStrictlyGE b) :
    colimit (F ⋙ barTotalization k H) ≅ (barTotalization k H).obj (colimit F) := by
  have := preservesColimit_barTotalization k H b hF
  exact (preservesColimitIso (barTotalization k H) F).symm

/-- Given a small diagram of coefficient complexes with a common lower bound `b`,
the forward map of `barTotalizationColimitIso` is induced by the bar totalizations
of the coefficient colimit inclusions (X lines 4345–4353 and 4923–4926). -/
@[reassoc (attr := simp)]
theorem ι_barTotalizationColimitIso_hom
    {F : J ⥤ CochainComplex (ComoduleCat.{u, u, u} k H) ℤ} (b : ℤ)
    (hF : ∀ j, (F.obj j).IsStrictlyGE b) (j : J) :
    colimit.ι _ j ≫ (barTotalizationColimitIso k H b hF).hom =
      (barTotalization k H).map (colimit.ι F j) := by
  have := preservesColimit_barTotalization k H b hF
  exact ι_preservesColimitIso_inv _ _ j

/-- Given a morphism between two small diagrams of coefficient complexes with a
common lower bound `b`, the signed bar colimit comparison is natural in the diagram
(X lines 4345–4353 and 4923–4926). -/
@[reassoc]
theorem barTotalizationColimitIso_naturality
    {F G : J ⥤ CochainComplex (ComoduleCat.{u, u, u} k H) ℤ} (α : F ⟶ G) (b : ℤ)
    (hF : ∀ j, (F.obj j).IsStrictlyGE b) (hG : ∀ j, (G.obj j).IsStrictlyGE b) :
    colimMap (Functor.whiskerRight α (barTotalization k H)) ≫
        (barTotalizationColimitIso k H b hG).hom =
      (barTotalizationColimitIso k H b hF).hom ≫ (barTotalization k H).map (colimMap α) := by
  apply colimit.hom_ext
  intro j
  simp only [ι_colimMap_assoc, Functor.whiskerRight_app,
    ι_barTotalizationColimitIso_hom, ι_barTotalizationColimitIso_hom_assoc,
    ← CategoryTheory.Functor.map_comp, ι_colimMap]

end

end ExoticS4.ArcGroup.Reduction.Standard
