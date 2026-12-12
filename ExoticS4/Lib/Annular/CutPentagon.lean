module

public import ExoticS4.Lib.Annular.ReducedBand

/-!
# The pentagon for planar band composition

The relabelling associator of planar foam stacking satisfies the pentagon on
actual foam morphisms, and hence after reduction (X 1752–1760, 3980–3993;
F 354–374). This is a coherence statement for the cut bands; constructing
the signed annular category and its geometric excision remains separate.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Annular.PlanarStack

open CategoryTheory Gl2.Tangle
open scoped Web

variable {R : Type} [CommRing R] {P : Gl2.Pigments R}
  {k : Type} [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {A B C D E : Type}

/-- Stacking two relabelling cylinders gives their disjoint union
(X 1752–1760; F 354–374). -/
private theorem map_relabel_val
    {X X' : FoamCat P k (A ⊕ B)} {Y Y' : FoamCat P k (B ⊕ C)}
    (f : X ⟶ X') (g : Y ⟶ Y') (e : X.E ≃ X'.E) (d : Y.E ≃ Y'.E)
    (hf : f.val = X.web.relabelMat e) (hg : g.val = Y.web.relabelMat d) :
    (map f g).val = (web X.web Y.web).relabelMat (Equiv.sumCongr e d) := by
  ext σ τ
  rw [map_val_apply, hf, hg]
  by_cases hA : (web X.web Y.web).Adm σ
  · simp only [Web.relabelMat, Web.chi_pos hA, one_mul]
    rw [Web.chi_mul_chi]
    apply Web.chi_congr
    simp only [hA, web_adm_left hA, web_adm_right hA, true_and]
    simp [funext_iff, Sum.forall, Function.comp_def]
  · simp [Web.relabelMat, hA, Web.chi]

/-- The identity cylinder is the identity relabelling of its arcs
(X 1758–1760; F 354–374). -/
private theorem id_relabel_val (X : FoamCat P k A) :
    (𝟙 X : X ⟶ X).val = X.web.relabelMat (Equiv.refl X.E) := by
  classical
  ext σ τ
  by_cases h : σ = τ
  all_goals simp [FoamCat.id_val, Web.proj, Matrix.diagonal, Web.relabelMat, Web.chi, h, eq_comm]

/-- Composition of relabelling foams composes the arc bijections
(X 1752–1760; F 354–374). -/
private theorem comp_relabel_val {X Y Z : FoamCat P k A}
    (f : X ⟶ Y) (g : Y ⟶ Z) (e : X.E ≃ Y.E) (d : Y.E ≃ Z.E)
    (hf : f.val = X.web.relabelMat e) (hg : g.val = Y.web.relabelMat d) :
    (f ≫ g).val = X.web.relabelMat (e.trans d) := by
  ext σ τ
  rw [FoamCat.comp_val, hg, Web.mul_relabelMat_apply]
  by_cases hz : f.val σ (τ ∘ d) = 0
  · simpa only [hz, zero_mul, Web.relabelMat, Equiv.coe_trans, Function.comp_assoc] using
      congrFun (congrFun hf σ) (τ ∘ d)
  · rw [Web.chi_pos ((f.property.supported σ (τ ∘ d) hz).2.1), mul_one, hf]
    simp only [Web.relabelMat, Equiv.coe_trans, Function.comp_assoc]

/-- The two composites reassociating four planar bands agree as foam morphisms
(X 1752–1760, 3980–3993; F 354–374). -/
theorem objAssocIso_pentagon (X : FoamCat P k (A ⊕ B)) (Y : FoamCat P k (B ⊕ C))
    (Z : FoamCat P k (C ⊕ D)) (W : FoamCat P k (D ⊕ E)) :
    map (objAssocIso X Y Z).hom (𝟙 W) ≫ (objAssocIso X (obj Y Z) W).hom ≫
        map (𝟙 X) (objAssocIso Y Z W).hom =
      (objAssocIso (obj X Y) Z W).hom ≫ (objAssocIso X Y (obj Z W)).hom := by
  apply FoamCat.hom_ext
  have h₁ := map_relabel_val (objAssocIso X Y Z).hom (𝟙 W)
    (Equiv.sumAssoc X.E Y.E Z.E) (Equiv.refl W.E) rfl (id_relabel_val W)
  have h₃ := map_relabel_val (𝟙 X) (objAssocIso Y Z W).hom
    (Equiv.refl X.E) (Equiv.sumAssoc Y.E Z.E W.E) (id_relabel_val X) rfl
  have h₂₃ := comp_relabel_val (objAssocIso X (obj Y Z) W).hom
    (map (𝟙 X) (objAssocIso Y Z W).hom)
    (Equiv.sumAssoc X.E (Y.E ⊕ Z.E) W.E) _ rfl h₃
  rw [comp_relabel_val _ _ _ _ h₁ h₂₃,
    comp_relabel_val _ _ (Equiv.sumAssoc (X.E ⊕ Y.E) Z.E W.E)
      (Equiv.sumAssoc X.E Y.E (Z.E ⊕ W.E)) rfl rfl]
  congr 1
  ext (((x | y) | z) | w) <;> rfl

/-- The associator pentagon survives specialization to reduced foams
(X 1752–1760, 4030–4062; F 1196–1200). -/
theorem reducedAssocIso_pentagon (X : FoamCat₀ P k (A ⊕ B)) (Y : FoamCat₀ P k (B ⊕ C))
    (Z : FoamCat₀ P k (C ⊕ D)) (W : FoamCat₀ P k (D ⊕ E)) :
    reducedMap (reducedAssocIso X Y Z).hom (𝟙 W) ≫
        (reducedAssocIso X (reducedObj Y Z) W).hom ≫
        reducedMap (𝟙 X) (reducedAssocIso Y Z W).hom =
      (reducedAssocIso (reducedObj X Y) Z W).hom ≫
        (reducedAssocIso X Y (reducedObj Z W)).hom := by
  have h := congrArg (FoamCat₀.reduce P k _).map (objAssocIso_pentagon X.as Y.as Z.as W.as)
  simp only [Functor.map_comp, ← reducedMap_reduce] at h
  rw [(FoamCat₀.reduce P k _).map_id W.as, (FoamCat₀.reduce P k _).map_id X.as] at h
  exact h

/-- A raw planar band with nonempty middle boundary cannot be a strict
unit for stacking: its arc labels are retained (X 1752–1760; F 354–374). -/
theorem obj_ne_left (X : FoamCat P k (A ⊕ B)) (U : FoamCat P k (B ⊕ B)) [Nonempty B] :
    obj X U ≠ X := by
  intro h
  have hcard := congrArg (fun W : FoamCat P k (A ⊕ B) => Fintype.card W.E) h
  change Fintype.card (X.E ⊕ U.E) = Fintype.card X.E at hcard
  rw [Fintype.card_sum] at hcard
  have hpos : 0 < Fintype.card U.E := Fintype.card_pos_iff.mpr
    (Nonempty.map (fun b : B => U.web.out (.inl b)) ‹Nonempty B›)
  omega

end ExoticS4.Annular.PlanarStack
