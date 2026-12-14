import ExoticS4.Lib.Annular.PointAtlasDescent
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Prestack
import TauCeti.CategoryTheory.Sites.Descent.Action.Quotient.TwoCartesian
import TauCeti.CategoryTheory.Sites.Descent.Over
import TauCeti.CategoryTheory.Sites.Descent.Stackification.IsStack
import TauCeti.CategoryTheory.Sites.Precoverage

/-!
# The point atlas of the fpqc classifying stack

The Čech nerve through degree two of the point atlas of the classifying stack of an affine
group scheme, with the multiplication convention of `PointAtlasDescent` (X 4683–4684).
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory
open MonoidalCategory Opposite AlgebraicGeometry WithConv
open TauCeti.Stack
open scoped CategoryTheory.MonObj TensorProduct Pseudofunctor.StrongTrans

namespace ExoticS4.PointAtlas.Quotient

universe u

variable (k H : Type u) [Field k] [CommRing H] [_root_.HopfAlgebra k H]

noncomputable section

attribute [local instance] ModObj.trivialAction

private abbrev Base := Over (Spec (CommRingCat.of k))
private abbrev groupScheme := Descent.relativeSpec k (CommAlgCat.of k H)
private abbrev topology : GrothendieckTopology (Base k) :=
  Scheme.fpqcTopology.over (Spec (CommRingCat.of k))

/-- The fpqc quotient of the point by the affine group scheme (X 4683–4684). -/
abbrev classifyingStack :=
  ModObj.actionQuotient (groupScheme k H) (𝟙_ (Base k)) (topology k)

/-- The classifying quotient is a stack for the fpqc topology (X 4683–4684). -/
theorem isStack_classifyingStack : (classifyingStack k H).IsStack (topology k) := by
  refine TauCeti.Stack.isStack_stackification _ _ ?_
  intro T R hR
  have : Precoverage.Small.{u} Scheme.fpqcPrecoverage.{u} :=
    Scheme.instSmallPropQCPrecoverage (P := @Flat.{u})
  dsimp only [topology] at hR ⊢
  rw [over_toGrothendieck_eq_toGrothendieck_comap_forget] at hR ⊢
  exact Precoverage.exists_ofArrows_le_of_mem_toGrothendieck _ hR

/-- The projection from the point to the classifying stack (X 4683–4684). -/
abbrev atlas := ModObj.actionQuotient.π (topology k)
  (G := groupScheme k H) (X := 𝟙_ (Base k))

/-- The terminal object of the slice is the relative spectrum of the ground field
(X 4683–4684). -/
def affinePointIso : Descent.relativeSpec k (CommAlgCat.of k k) ≅ 𝟙_ (Base k) := by
  refine Over.isoMk (Iso.refl _) ?_
  change 𝟙 _ ≫ 𝟙 _ = Spec.map (CommRingCat.ofHom (algebraMap k k))
  rw [show CommRingCat.ofHom (algebraMap k k) = 𝟙 (CommRingCat.of k) from rfl, Spec.map_id,
    Category.comp_id]

/-- Every object of the quotient is fpqc locally in the image of the point atlas
(X 4683–4684). -/
theorem atlas_locallyEssSurj : (atlas k H).IsLocallyEssSurj (topology k) :=
  ModObj.actionQuotient.isLocallyEssSurj_π _

/-- The self-overlap of the point atlas on a test scheme (X 4683–4684). -/
abbrev Overlap (T : Base k) :=
  ModObj.actionQuotient.TwoFiberProductFiber (topology k)
    (G := groupScheme k H) (X := 𝟙_ (Base k)) T

/-- The self-overlap is the discrete category of points of the affine group (X 4683–4684). -/
def overlapEquivalence (T : Base k) :
    Discrete (T ⟶ groupScheme k H) ≌ Overlap k H T :=
  ModObj.actionQuotient.twoFiberProductFiberEquivalenceOfUnique _

/-- The group-valued point corresponding to an object of the self-overlap (X 4683–4684). -/
def overlapPoint {T : Base k} (a : Overlap k H T) : T ⟶ groupScheme k H :=
  ((overlapEquivalence k H T).inverse.obj a).as

open ModObj.actionQuotient in
/-- Pullback of an object of the self-overlap precomposes its group-valued point (X 4683–4684). -/
theorem overlapPoint_pullback {T U : Base k} (f : U ⟶ T) (a : Overlap k H T) :
    overlapPoint k H ((twoFiberProduct.map.{u + 1, u} (atlas k H) (atlas k H) f.op).obj a) =
      f ≫ overlapPoint k H a :=
  twoFiberProductLabel_map (topology k) f a

open ModObj.actionQuotient in
/-- Both atlas projections are the unique map from the test scheme to the point
(X 4683–4684). -/
theorem overlap_faces {T : Base k} (a : Overlap k H T) :
    discreteObjEquiv T a.fst = (default : T ⟶ 𝟙_ (Base k)) ∧
      discreteObjEquiv T a.snd = (default : T ⟶ 𝟙_ (Base k)) :=
  ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

open ModObj.actionQuotient in
private theorem overlapPoint_injective (T : Base k) :
    Function.Injective (overlapPoint k H (T := T)) :=
  fun _ _ h ↦ twoFiberProduct_obj_ext (topology k) (Subsingleton.elim _ _) h

/-- The object of the self-overlap associated to a group-valued point has that label
(X 4683–4684). -/
theorem overlapPoint_equivalence {T : Base k} (g : T ⟶ groupScheme k H) :
    overlapPoint k H ((overlapEquivalence k H T).functor.obj ⟨g⟩) = g :=
  congrArg Discrete.as
    (IsDiscrete.eq_of_hom ((overlapEquivalence k H T).unitIso.hom.app ⟨g⟩)).symm

/-- The comparison with the affine self-overlap commutes with pullback of test schemes
(X 4683–4684). -/
theorem overlapEquivalence_pullback {T U : Base k} (f : U ⟶ T) (g : T ⟶ groupScheme k H) :
    (twoFiberProduct.map.{u + 1, u} (atlas k H) (atlas k H) f.op).obj
        ((overlapEquivalence k H T).functor.obj ⟨g⟩) =
      (overlapEquivalence k H U).functor.obj ⟨f ≫ g⟩ := by
  apply overlapPoint_injective
  rw [overlapPoint_pullback, overlapPoint_equivalence, overlapPoint_equivalence]

private abbrev AtlasFiber (T : Base k) :=
  (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (𝟙_ (Base k)))).obj (.mk (op T))

private theorem atlasFiber_eq {T : Base k} (x y : AtlasFiber k T) : x = y :=
  (ModObj.actionQuotient.discreteObjEquiv T).injective (Subsingleton.elim _ _)

/-- The triple self-overlap, with the later arrow first in the two projections (X 4683–4684). -/
abbrev TripleOverlap (T : Base k) :=
  twoFiberProduct.Fiber.{u + 1, u}
    (twoFiberProduct.fst.{u + 1, u} (atlas k H) (atlas k H))
    (twoFiberProduct.snd.{u + 1, u} (atlas k H) (atlas k H)) (op T)

private def tripleOverlapObjects (T : Base k) :
    TripleOverlap k H T ≃ Overlap k H T × Overlap k H T where
  toFun a := (a.fst, a.snd)
  invFun p := ⟨p.1, p.2, eqToIso (atlasFiber_eq k p.1.fst p.2.snd)⟩
  left_inv := by
    rintro ⟨a, b, e⟩
    change CategoricalPullback.mk a b (eqToIso (atlasFiber_eq k a.fst b.snd)) = ⟨a, b, e⟩
    congr 1
    exact Iso.ext (Subsingleton.elim _ _)
  right_inv _ := rfl

private def overlapObjects (T : Base k) : Overlap k H T ≃ (T ⟶ groupScheme k H) :=
  (ModObj.actionQuotient.twoFiberProductObjEquiv (topology k)).trans (Equiv.prodUnique _ _)

/-- The fibre of the triple overlap is discrete on pairs of group points (X 4683–4684). -/
def tripleOverlapEquivalence (T : Base k) :
    Discrete ((T ⟶ groupScheme k H) × (T ⟶ groupScheme k H)) ≌ TripleOverlap k H T :=
  IsDiscrete.equivalenceOfEquiv
    ((tripleOverlapObjects k H T).trans
      (Equiv.prodCongr (overlapObjects k H T) (overlapObjects k H T))).symm

/-- The face omitting the middle vertex composes the two arrows (X 4683–4684). -/
def compositionFace {T : Base k} (a : TripleOverlap k H T) : Overlap k H T :=
  ⟨a.snd.fst, a.fst.snd,
    a.snd.iso ≪≫ ((atlas k H).app (.mk (op T))).toFunctor.mapIso a.iso.symm ≪≫ a.fst.iso⟩

open ModObj.actionQuotient in
private theorem overlapPoint_comp {T : Base k} (x y z : T ⟶ 𝟙_ (Base k))
    (e : ((atlas k H).app (.mk (op T))).toFunctor.obj ((discreteObjEquiv T).symm x) ≅
      ((atlas k H).app (.mk (op T))).toFunctor.obj ((discreteObjEquiv T).symm y))
    (l : ((atlas k H).app (.mk (op T))).toFunctor.obj ((discreteObjEquiv T).symm y) ≅
      ((atlas k H).app (.mk (op T))).toFunctor.obj ((discreteObjEquiv T).symm z)) :
    (πIsoEquiv (topology k) x z (e ≪≫ l)).val =
      (πIsoEquiv (topology k) y z l).val * (πIsoEquiv (topology k) x y e).val := by
  simp only [πIsoEquiv_apply, Iso.trans_hom]
  rw [← homEquiv_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

open ModObj.actionQuotient in
/-- On group points the composition face multiplies the later arrow by the earlier arrow
(X 4683–4684). -/
theorem compositionFace_point {T : Base k} (a : TripleOverlap k H T) :
    overlapPoint k H (compositionFace k H a) =
      overlapPoint k H a.fst * overlapPoint k H a.snd := by
  obtain ⟨⟨y, z, later⟩, ⟨x, y', earlier⟩, middle⟩ := a
  change y ≅ y' at middle
  have h : y' = y := atlasFiber_eq k _ _
  subst y'
  have hm : middle = Iso.refl y := Iso.ext (Subsingleton.elim _ _)
  subst middle
  let A := ((atlas k H).app (.mk (op T))).toFunctor
  have he : earlier ≪≫ A.mapIso (Iso.refl y).symm ≪≫ later = earlier ≪≫ later :=
    congrArg (earlier ≪≫ ·)
      ((congrArg (· ≪≫ later) (A.mapIso_refl y)).trans (Iso.refl_trans later))
  calc
    _ = overlapPoint k H (⟨x, z, earlier ≪≫ later⟩ : Overlap k H T) :=
      congrArg (fun i : A.obj x ≅ A.obj z ↦ overlapPoint k H ⟨x, z, i⟩) he
    _ = _ := overlapPoint_comp k H (discreteObjEquiv T x) (discreteObjEquiv T y)
      (discreteObjEquiv T z) earlier later

open ModObj.actionQuotient in
/-- The degeneracy in degree zero assigns the identity isomorphism to a point of the atlas
(X 4683–4684). -/
def identityDegeneracy {T : Base k} : Overlap k H T :=
  let x : AtlasFiber k T := (discreteObjEquiv T).symm default
  ⟨x, x, Iso.refl _⟩

open ModObj.actionQuotient in
/-- The identity degeneracy has label the unit of the group (X 4683–4684). -/
theorem identityDegeneracy_point (T : Base k) :
    overlapPoint k H (identityDegeneracy k H (T := T)) = 1 := by
  change (πIsoEquiv (topology k) (discreteObjEquiv T _) (discreteObjEquiv T _)
    (Iso.refl _)).val = 1
  simp only [πIsoEquiv_apply, Iso.refl_hom, Category.id_comp, Iso.inv_hom_id, homEquiv_id]

section Affine

private abbrev tripleScheme := Descent.relativeSpec k (CommAlgCat.of k (H ⊗[k] H))

private abbrev firstProjection : tripleScheme k H ⟶ groupScheme k H :=
  Spec.mapMulEquiv (toConv (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H))

private abbrev secondProjection : tripleScheme k H ⟶ groupScheme k H :=
  Spec.mapMulEquiv (toConv (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H))

private abbrev affineProduct : tripleScheme k H ⟶ groupScheme k H :=
  Spec.mapMulEquiv (toConv (Bialgebra.comulAlgHom k H))

private abbrev affineUnit :
    Descent.relativeSpec k (CommAlgCat.of k k) ⟶ groupScheme k H :=
  Spec.mapMulEquiv (toConv (Bialgebra.counitAlgHom k H))

/-- The projections from `Spec (H ⊗[k] H)` exhibit its points over a test scheme as pairs of
points of `Spec H` (X 4683–4684). -/
def tripleSchemePoints (T : Base k) :
    (T ⟶ tripleScheme k H) ≃ (T ⟶ groupScheme k H) × (T ⟶ groupScheme k H) := by
  let p := (groupScheme k H).hom
  let i : pullback p p ≅ (tripleScheme k H).left := pullbackSpecIso k H H
  have hl : (firstProjection k H).left = i.inv ≫ pullback.fst p p :=
    (Descent.overlap_projections k H).1
  have hr : (secondProjection k H).left = i.inv ≫ pullback.snd p p :=
    (Descent.overlap_projections k H).2
  refine
    { toFun := fun f ↦ (f ≫ firstProjection k H, f ≫ secondProjection k H)
      invFun := fun (f, g) ↦ Over.homMk
        (pullback.lift (f := p) (g := p) f.left g.left
          ((Over.w f).trans (Over.w g).symm) ≫ i.hom) ?_
      left_inv := ?_
      right_inv := ?_ }
  · rw [← Over.w (firstProjection k H), hl]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, pullback.lift_fst_assoc]
    exact Over.w _
  · intro f
    apply Over.OverMorphism.ext
    apply (cancel_mono i.inv).mp
    apply pullback.hom_ext (f := p) (g := p)
    · simp only [Over.homMk_left, Over.comp_left, Category.assoc, Iso.hom_inv_id_assoc,
        pullback.lift_fst, hl]
    · simp only [Over.homMk_left, Over.comp_left, Category.assoc, Iso.hom_inv_id_assoc,
        pullback.lift_snd, hr]
  · rintro ⟨f, g⟩
    apply Prod.ext <;> apply Over.OverMorphism.ext
    · simp only [Over.comp_left, Over.homMk_left, hl, Category.assoc, Iso.hom_inv_id_assoc,
        pullback.lift_fst]
    · simp only [Over.comp_left, Over.homMk_left, hr, Category.assoc, Iso.hom_inv_id_assoc,
        pullback.lift_snd]

/-- The triple self-overlap is the discrete category of relative points of
`Spec (H ⊗[k] H)` (X 4683–4684). -/
def affineTripleOverlapEquivalence (T : Base k) :
    Discrete (T ⟶ tripleScheme k H) ≌ TripleOverlap k H T :=
  (Discrete.equivalence (tripleSchemePoints k H T)).trans (tripleOverlapEquivalence k H T)

/-- The three faces of the triple self-overlap have affine maps given by the two tensor
inclusions and the comultiplication, with the right projection traversed first (X 4683–4684). -/
theorem affineTripleOverlap_faces {T : Base k} (f : T ⟶ tripleScheme k H) :
    let a := (affineTripleOverlapEquivalence k H T).functor.obj ⟨f⟩
    overlapPoint k H a.fst = f ≫ firstProjection k H ∧
      overlapPoint k H a.snd = f ≫ secondProjection k H ∧
      overlapPoint k H (compositionFace k H a) = f ≫ affineProduct k H := by
  intro a
  have hl : overlapPoint k H a.fst = f ≫ firstProjection k H :=
    (overlapObjects k H T).apply_symm_apply _
  have hr : overlapPoint k H a.snd = f ≫ secondProjection k H :=
    (overlapObjects k H T).apply_symm_apply _
  refine ⟨hl, hr, ?_⟩
  have hm : affineProduct k H = firstProjection k H * secondProjection k H :=
    Descent.overlap_multiplication k H
  rw [compositionFace_point, hl, hr, hm, MonObj.comp_mul]

/-- The comparison with the affine triple overlap commutes with pullback of test schemes
(X 4683–4684). -/
theorem affineTripleOverlap_pullback {T U : Base k} (f : U ⟶ T) (g : T ⟶ tripleScheme k H) :
    (twoFiberProduct.map.{u + 1, u}
      (twoFiberProduct.fst.{u + 1, u} (atlas k H) (atlas k H))
      (twoFiberProduct.snd.{u + 1, u} (atlas k H) (atlas k H)) f.op).obj
        ((affineTripleOverlapEquivalence k H T).functor.obj ⟨g⟩) =
      (affineTripleOverlapEquivalence k H U).functor.obj ⟨f ≫ g⟩ := by
  let a := (affineTripleOverlapEquivalence k H T).functor.obj ⟨g⟩
  have ha := affineTripleOverlap_faces k H g
  have hb := affineTripleOverlap_faces k H (f ≫ g)
  apply (tripleOverlapObjects k H U).injective
  apply Prod.ext
  · apply overlapPoint_injective
    exact (overlapPoint_pullback k H f (a.fst : Overlap k H T)).trans
      ((congrArg (f ≫ ·) ha.1).trans ((Category.assoc _ _ _).symm.trans hb.1.symm))
  · apply overlapPoint_injective
    exact (overlapPoint_pullback k H f (a.snd : Overlap k H T)).trans
      ((congrArg (f ≫ ·) ha.2.1).trans ((Category.assoc _ _ _).symm.trans hb.2.1.symm))
/-- The degeneracy from the affine point has affine map induced by the counit (X 4683–4684). -/
theorem affineOverlap_degeneracy :
    overlapPoint k H (identityDegeneracy k H (T := Descent.relativeSpec k (CommAlgCat.of k k))) =
      affineUnit k H :=
  (identityDegeneracy_point k H _).trans (Descent.overlap_unit k H).symm

end Affine

section Quasicoherent

open TauCeti.AlgebraicGeometry.Descent

private abbrev qcohOver := qcohPseudofunctor.over (Spec (CommRingCat.of k))

/-- Quasi-coherent modules on the fpqc classifying stack as cartesian assignments of
quasi-coherent modules to its objects (X 4683–4684). -/
abbrev Quasicoherent := classifyingStack k H ⟶ qcohOver k

/-- Evaluation of quasi-coherent modules on the point atlas (X 4683–4684). -/
def restrictToAtlas : Quasicoherent k H ⥤ (qcohOver k).obj (.mk (op (𝟙_ (Base k)))) :=
  Bicategory.precomp (qcohOver k) (atlas k H) ⋙
    Pseudofunctor.yonedaEvaluation (qcohOver k) (𝟙_ (Base k))

/-- Restriction to the point atlas is faithful on quasi-coherent modules (X 4683–4684). -/
theorem restrictToAtlas_faithful : (restrictToAtlas k H).Faithful := by
  have : (qcohOver k).IsPrestack (topology k) :=
    Pseudofunctor.isPrestack_over qcohPseudofunctor (Spec (CommRingCat.of k)) Scheme.fpqcTopology
  have := atlas_locallyEssSurj k H
  have : (Bicategory.precomp (qcohOver k) (atlas k H)).Faithful :=
    Pseudofunctor.StrongTrans.faithful_precomp (qcohOver k) (atlas k H) (topology k)
  change (Bicategory.precomp (qcohOver k) (atlas k H) ⋙
    (Pseudofunctor.yonedaEquiv (qcohOver k) (𝟙_ (Base k))).functor).Faithful
  infer_instance

/-- The transition isomorphism associated to an object of the self-overlap (X 4683–4684). -/
def overlapTransition (E : Quasicoherent k H) {T : Base k} (a : Overlap k H T) :=
  (E.app (.mk (op T))).toFunctor.mapIso a.iso

open ModObj.actionQuotient in
private def atlasPullbackIso (E : Quasicoherent k H) {T : Base k} (a : AtlasFiber k T) :
    ((qcohOver k).map (discreteObjEquiv T a).op.toLoc).toFunctor.obj
      ((restrictToAtlas k H).obj E) ≅
    (E.app (.mk (op T))).toFunctor.obj (((atlas k H).app (.mk (op T))).toFunctor.obj a) :=
  ((Cat.Hom.toNatIso
    (Pseudofunctor.yonedaUnitApp (qcohOver k) (𝟙_ (Base k)) (atlas k H ≫ E)
      (.mk (op T)))).app a).symm

open ModObj.actionQuotient in
/-- The transition of a quasi-coherent module between the two pullbacks from the atlas
(X 4683–4684). -/
def atlasTransition (E : Quasicoherent k H) {T : Base k} (a : Overlap k H T) :
    ((qcohOver k).map (discreteObjEquiv T a.fst).op.toLoc).toFunctor.obj
      ((restrictToAtlas k H).obj E) ≅
    ((qcohOver k).map (discreteObjEquiv T a.snd).op.toLoc).toFunctor.obj
      ((restrictToAtlas k H).obj E) :=
  atlasPullbackIso k H E a.fst ≪≫ overlapTransition k H E a ≪≫
    (atlasPullbackIso k H E a.snd).symm

/-- The transition at the identity degeneracy is the identity (X 4683–4684). -/
theorem atlasTransition_identity (E : Quasicoherent k H) (T : Base k) :
    atlasTransition k H E (identityDegeneracy k H (T := T)) = Iso.refl _ := by
  simp only [atlasTransition, overlapTransition, identityDegeneracy, Functor.mapIso_refl,
    Iso.refl_trans, Iso.self_symm_id]

/-- The quasi-coherent transition carries a composite to the composite of the two transitions
(X 4683–4684). -/
theorem atlasTransition_comp (E : Quasicoherent k H) (T : Base k) (x y z : AtlasFiber k T)
    (earlier : ((atlas k H).app (.mk (op T))).toFunctor.obj x ≅
      ((atlas k H).app (.mk (op T))).toFunctor.obj y)
    (later : ((atlas k H).app (.mk (op T))).toFunctor.obj y ≅
      ((atlas k H).app (.mk (op T))).toFunctor.obj z) :
    atlasTransition k H E ⟨x, z, earlier ≪≫ later⟩ =
      atlasTransition k H E ⟨x, y, earlier⟩ ≪≫ atlasTransition k H E ⟨y, z, later⟩ := by
  apply Iso.ext
  simp only [atlasTransition, overlapTransition, Iso.trans_hom, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc, Iso.symm_hom, Iso.inv_hom_id_assoc]

end Quasicoherent

end

end ExoticS4.PointAtlas.Quotient
