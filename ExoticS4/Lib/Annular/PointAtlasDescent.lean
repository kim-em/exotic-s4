import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Equivalence
import TauCeti.Algebra.Coalgebra.Comodule.Abelian
import Mathlib.CategoryTheory.Abelian.Transfer
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SchemePoints
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Basic
import TauCeti.Algebra.Coalgebra.Convolution

/-!
# Quasi-coherent descent for the point atlas

The action groupoid of the point by the affine group with coordinate Hopf algebra `H`
has affine terms with coordinate rings `k`, `H` and `H ⊗[k] H`. In these coordinates
a descent datum is a module on the point and an automorphism on the first overlap.
Its unit and cocycle equations are scalar extension along the counit, the comultiplication
and the two tensor inclusions. This gives the affine Čech descent calculation for the
point-atlas comparison in X 4345–4353 and 4683–4684.
-/

open CategoryTheory WithConv
open TauCeti
open scoped TensorProduct CategoryTheory.MonObj

namespace ExoticS4.PointAtlas

universe u

variable (k H : Type u) [Field k] [CommRing H] [_root_.HopfAlgebra k H]

noncomputable section

private abbrev overlap := CommAlgCat.of k H
private abbrev doubleOverlap := CommAlgCat.of k (H ⊗[k] H)
private abbrev counit : overlap k H ⟶ CommAlgCat.of k k :=
  CommAlgCat.ofHom (Bialgebra.counitAlgHom k H)
private abbrev comul : overlap k H ⟶ doubleOverlap k H :=
  CommAlgCat.ofHom (Bialgebra.comulAlgHom k H)
private abbrev left : overlap k H ⟶ doubleOverlap k H :=
  CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
private abbrev right : overlap k H ⟶ doubleOverlap k H :=
  CommAlgCat.ofHom Algebra.TensorProduct.includeRight

open TauCeti.GeneralLinear

/-- Quasi-coherent Čech descent for the action groupoid of the point, in affine module
coordinates (X 4345–4353, 4673–4717). The first arrow in a composable pair is the
right projection, so the composite acts by the left automorphism after the right one. -/
structure Descent extends SemimoduleCat.{u} k where
  /-- The identification between the two pullbacks to the first overlap. -/
  transition : scalarExtensionAutomorphisms (V := carrier) (overlap k H)
  /-- Restriction to the unit section is the identity. -/
  unit : mapScalarExtensionAutomorphisms (counit k H) transition = 1
  /-- Restriction along multiplication is the composite of the two restrictions. -/
  cocycle : mapScalarExtensionAutomorphisms (comul k H) transition =
    mapScalarExtensionAutomorphisms (left k H) transition *
      mapScalarExtensionAutomorphisms (right k H) transition

namespace Descent

instance : CoeSort (Descent k H) (Type u) := ⟨fun V ↦ V.toSemimoduleCat⟩
instance (V : Descent k H) : AddCommMonoid V := V.isAddCommMonoid
instance (V : Descent k H) : Module k V := V.isModule

/-- A map of descent data is a linear map on the atlas commuting with the identification on
the first overlap (X 4345–4353, 4673–4717). -/
structure Hom (V W : Descent k H) where
  /-- The map on the atlas. -/
  linear : V →ₗ[k] W
  /-- The square on the first overlap commutes. -/
  comm : linear.baseChange H ∘ₗ V.transition.val =
    W.transition.val ∘ₗ linear.baseChange H

/-- Given two morphisms of descent data with the same map on the atlas, they coincide
(X 4683–4684). -/
@[ext]
theorem Hom.ext {V W : Descent k H} {f g : Hom k H V W} (h : f.linear = g.linear) :
    f = g := by
  cases f
  cases g
  simp_all

instance : Category (Descent k H) where
  Hom := Hom k H
  id V := ⟨LinearMap.id, by simp⟩
  comp f g := ⟨g.linear.comp f.linear, by
    rw [LinearMap.baseChange_comp, LinearMap.comp_assoc, f.comm,
      ← LinearMap.comp_assoc, g.comm, LinearMap.comp_assoc]⟩
  id_comp f := Hom.ext k H (LinearMap.comp_id f.linear)
  comp_id f := Hom.ext k H (LinearMap.id_comp f.linear)
  assoc f g h := Hom.ext k H (LinearMap.comp_assoc _ _ _).symm

/-- Evaluation at the point atlas (X 4673–4717). -/
def eval : Descent k H ⥤ SemimoduleCat.{u} k where
  obj V := V.toSemimoduleCat
  map f := SemimoduleCat.ofHom f.linear

/-- The extension of a universal Čech transition to an algebra-valued point
(X 4345–4353, 4673–4717). -/
def action (V : Descent k H) {A : CommAlgCat.{u} k}
    (x : TauCeti.HopfAlgebra.points (H := H) A) :
    scalarExtensionAutomorphisms (V := V) A :=
  mapScalarExtensionAutomorphisms (CommAlgCat.ofHom x.ofConv) V.transition

private theorem action_natural (V : Descent k H) {A B : CommAlgCat.{u} k}
    (φ : A ⟶ B) (x : TauCeti.HopfAlgebra.points (H := H) A) :
    V.action k H (TauCeti.HopfAlgebra.mapPoints φ x) =
      mapScalarExtensionAutomorphisms φ (V.action k H x) := by
  unfold action
  exact ConcreteCategory.congr_hom
    (mapScalarExtensionAutomorphisms_comp (V := V) (CommAlgCat.ofHom x.ofConv) φ) _

private theorem action_one (V : Descent k H) (A : CommAlgCat.{u} k) :
    V.action k H (1 : TauCeti.HopfAlgebra.points (H := H) A) = 1 := by
  have h : (1 : WithConv (H →ₐ[k] A)).ofConv =
      (Algebra.ofId k A).comp (Bialgebra.counitAlgHom k H) := by
    rw [AlgHom.convOne_def, ofConv_toConv]
  change mapScalarExtensionAutomorphisms (CommAlgCat.ofHom
    (1 : WithConv (H →ₐ[k] A)).ofConv) V.transition = 1
  rw [h]
  change mapScalarExtensionAutomorphisms (counit k H ≫
    CommAlgCat.ofHom (Algebra.ofId k A)) V.transition = _
  rw [mapScalarExtensionAutomorphisms_comp]
  change mapScalarExtensionAutomorphisms (CommAlgCat.ofHom (Algebra.ofId k A))
    (mapScalarExtensionAutomorphisms (counit k H) V.transition) = _
  rw [V.unit, map_one]

private theorem action_mul (V : Descent k H) {A : CommAlgCat.{u} k}
    (x y : TauCeti.HopfAlgebra.points (H := H) A) :
    V.action k H (x * y) = V.action k H x * V.action k H y := by
  let φ : H ⊗[k] H →ₐ[k] A :=
    Algebra.TensorProduct.lift x.ofConv y.ofConv (fun _ _ ↦ Commute.all _ _)
  have hl : φ.comp Algebra.TensorProduct.includeLeft = x.ofConv := by
    ext a
    simp [φ]
  have hr : φ.comp Algebra.TensorProduct.includeRight = y.ofConv := by
    ext a
    simp [φ]
  have hmul := φ.toConv_comp_comulAlgHom
  rw [hl, hr, toConv_ofConv, toConv_ofConv] at hmul
  have hext (f : overlap k H ⟶ doubleOverlap k H) :
      mapScalarExtensionAutomorphisms (f ≫ CommAlgCat.ofHom φ) V.transition =
        mapScalarExtensionAutomorphisms (CommAlgCat.ofHom φ)
          (mapScalarExtensionAutomorphisms f V.transition) :=
    ConcreteCategory.congr_hom (mapScalarExtensionAutomorphisms_comp
      (V := V) f (CommAlgCat.ofHom φ)) _
  have hx : CommAlgCat.ofHom x.ofConv = left k H ≫ CommAlgCat.ofHom φ :=
    congrArg CommAlgCat.ofHom hl.symm
  have hy : CommAlgCat.ofHom y.ofConv = right k H ≫ CommAlgCat.ofHom φ :=
    congrArg CommAlgCat.ofHom hr.symm
  have hxy : CommAlgCat.ofHom (x * y).ofConv = comul k H ≫ CommAlgCat.ofHom φ :=
    congrArg (CommAlgCat.ofHom ∘ WithConv.ofConv) hmul.symm
  simp only [action, hxy, hx, hy, hext, V.cocycle, map_mul]

private def actionHom (V : Descent k H) (A : CommAlgCat.{u} k) :
    TauCeti.HopfAlgebra.points (H := H) A ⟶ scalarExtensionAutomorphisms (V := V) A :=
  GrpCat.ofHom
    { toFun := V.action k H
      map_one' := action_one k H V A
      map_mul' := action_mul k H V }

/-- The Čech transition defines a natural representation by restriction to points
(X 4345–4353, 4673–4717). -/
def representation (V : Descent k H) :
    TauCeti.HopfAlgebra.PointRepresentation (H := H) (R := k) (V := V) where
  app A := actionHom k H V A ≫ eqToHom (scalarExtensionAutomorphismsFunctor_obj A).symm
  naturality A B φ := by
    change TauCeti.HopfAlgebra.mapPoints φ ≫ actionHom k H V B ≫
      eqToHom (scalarExtensionAutomorphismsFunctor_obj B).symm =
      (actionHom k H V A ≫ eqToHom (scalarExtensionAutomorphismsFunctor_obj A).symm) ≫
        (scalarExtensionAutomorphismsFunctor (V := V)).map φ
    rw [scalarExtensionAutomorphismsFunctor_map]
    have h : TauCeti.HopfAlgebra.mapPoints φ ≫ actionHom k H V B =
        actionHom k H V A ≫ mapScalarExtensionAutomorphisms φ := by
      exact GrpCat.ext fun x ↦ action_natural k H V φ x
    rw [← Category.assoc, h]
    simp

/-- Given a descent datum and an algebra-valued point, the comparison acts at that point by
scalar extension of the Čech transition (X 4345–4353, 4683–4684). -/
@[simp]
theorem representation_action (V : Descent k H) {A : CommAlgCat.{u} k}
    (x : TauCeti.HopfAlgebra.points (H := H) A) :
    (V.representation k H).action A x = V.action k H x := by
  have h : (V.representation k H).action A = actionHom k H V A := by
    rw [TauCeti.HopfAlgebra.PointRepresentation.action_def]
    change (actionHom k H V A ≫ eqToHom (scalarExtensionAutomorphismsFunctor_obj A).symm)
      ≫ eqToHom (scalarExtensionAutomorphismsFunctor_obj A) = _
    simp
  rw [h]
  rfl

/-- The comparison from affine Čech descent to point representations, retaining the underlying
vector space and linear maps (X 4345–4353, 4673–4717). -/
def toPointRepresentation : Descent k H ⥤ PointRepresentationCat.{u, u, u} k H where
  obj V := ⟨V.toSemimoduleCat, V.representation k H⟩
  map {V W} f :=
    { toLinearMap := f.linear
      intertwines A x := by
        change f.linear.baseChange A ∘ₗ ((V.representation k H).action A x).val =
          ((W.representation k H).action A x).val ∘ₗ f.linear.baseChange A
        rw [representation_action k H V (A := A), representation_action k H W (A := A)]
        unfold action
        rw [val_mapScalarExtensionAutomorphisms (V := V),
          val_mapScalarExtensionAutomorphisms (V := W)]
        exact Module.End.baseChange_comp_mapValue x.ofConv f.linear
          V.transition.val W.transition.val f.comm }
  map_id _ := PointRepresentationCat.Hom.ext k H rfl
  map_comp _ _ := PointRepresentationCat.Hom.ext k H rfl

private abbrev universal :
    TauCeti.HopfAlgebra.points (H := H) (overlap k H) :=
  toConv (AlgHom.id k H)

/-- Given a descent datum, its action at the universal point is its Čech transition
(X 4683–4684). -/
@[simp]
theorem action_universal (V : Descent k H) :
    V.action k H (universal k H) = V.transition := by
  change mapScalarExtensionAutomorphisms (𝟙 (overlap k H)) V.transition = _
  rw [mapScalarExtensionAutomorphisms_id]
  rfl

/-- Equivariance at the universal point is equivalent to equivariance everywhere, giving full
faithfulness on the actual descent morphisms (X 4345–4353, 4673–4717). -/
def fullyFaithful : (toPointRepresentation k H).FullyFaithful where
  preimage {V W} f :=
    { linear := f.toLinearMap
      comm := by
        have hf := f.intertwines (overlap k H) (universal k H)
        change f.toLinearMap.baseChange H ∘ₗ
            ((V.representation k H).action (overlap k H) (universal k H)).val =
          ((W.representation k H).action (overlap k H) (universal k H)).val ∘ₗ
            f.toLinearMap.baseChange H at hf
        rw [representation_action k H V (A := overlap k H),
          representation_action k H W (A := overlap k H), action_universal, action_universal] at hf
        exact hf }
  map_preimage _ := PointRepresentationCat.Hom.ext k H rfl
  preimage_map _ := Hom.ext k H rfl

/-- The comparison followed by the forgetful functor is evaluation at the atlas
(X 4673–4717). -/
def evalIso :
    toPointRepresentation k H ⋙ forget₂ _ (SemimoduleCat.{u} k) ≅ eval k H :=
  Iso.refl _

/-- The transition associated to a point representation is its action at the universal
point of the first overlap. Naturality, the unit, and multiplication give the Čech identities
(X 4345–4353, 4673–4717). -/
def ofPointRepresentation (V : PointRepresentationCat.{u, u, u} k H) : Descent k H where
  toSemimoduleCat := V.toSemimoduleCat
  transition := V.representation.action (overlap k H) (universal k H)
  unit := by
    rw [V.representation.action_naturality]
    have h : TauCeti.HopfAlgebra.mapPoints (counit k H) (universal k H) = 1 :=
      TauCeti.Bialgebra.toConv_counitAlgHom
    rw [h, map_one]
  cocycle := by
    rw [V.representation.action_naturality, V.representation.action_naturality,
      V.representation.action_naturality]
    change V.representation.action (doubleOverlap k H) (toConv (Bialgebra.comulAlgHom k H)) =
      V.representation.action (doubleOverlap k H) (toConv Algebra.TensorProduct.includeLeft) *
        V.representation.action (doubleOverlap k H) (toConv Algebra.TensorProduct.includeRight)
    rw [TauCeti.Bialgebra.comulPoint_eq_include_mul, map_mul]

private theorem representation_ofPointRepresentation
    (V : PointRepresentationCat.{u, u, u} k H) :
    (ofPointRepresentation k H V).representation k H = V.representation := by
  apply TauCeti.HopfAlgebra.PointRepresentation.ext
  intro A x
  rw [representation_action k H _ (A := A)]
  change mapScalarExtensionAutomorphisms (CommAlgCat.ofHom x.ofConv)
    (V.representation.action (overlap k H) (universal k H)) = _
  rw [V.representation.action_naturality]
  rfl

instance : (toPointRepresentation k H).IsEquivalence where
  faithful := (fullyFaithful k H).faithful
  full := (fullyFaithful k H).full
  essSurj.mem_essImage V := by
    refine ⟨ofPointRepresentation k H V, Nonempty.intro ?_⟩
    exact eqToIso (by
      rcases V with ⟨M, ρ⟩
      exact congrArg (PointRepresentationCat.mk M)
        (representation_ofPointRepresentation k H ⟨M, ρ⟩))

/-- The affine Čech descent category is equivalent to the category of point representations.
The functor is the comparison `toPointRepresentation` (X 4345–4353, 4673–4717). -/
def equivalence : Descent k H ≌ PointRepresentationCat.{u, u, u} k H :=
  (toPointRepresentation k H).asEquivalence

section Abelian

open CategoryTheory.Limits

/-- The preadditive structure on point representations comes from the existing rational comodule
category (X 4345–4353). -/
local instance pointRepresentationPreadditive :
    Preadditive (PointRepresentationCat.{u, u, u} k H) :=
  Preadditive.ofFullyFaithful (pointRepresentationCategoryEquivalence k H).fullyFaithfulFunctor

/-- The abelian structure used for the target of the descent comparison (X 4345–4353). -/
local instance pointRepresentationAbelian :
    Abelian (PointRepresentationCat.{u, u, u} k H) := by
  let e := pointRepresentationCategoryEquivalence k H
  letI : HasFiniteProducts (PointRepresentationCat.{u, u, u} k H) :=
    ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  exact abelianOfEquivalence e.functor

instance : Preadditive (Descent k H) :=
  Preadditive.ofFullyFaithful (fullyFaithful k H)

instance : (toPointRepresentation k H).Additive :=
  (fullyFaithful k H).additive_ofFullyFaithful

instance : Abelian (Descent k H) := by
  letI : HasFiniteProducts (Descent k H) :=
    ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence (equivalence k H).functor⟩
  exact abelianOfEquivalence (toPointRepresentation k H)

/-- Given a short exact sequence of Čech descent data, the affine comparison sends it to a
short exact sequence of point representations (X 4345–4353, 4683–4684). -/
theorem shortExact_map {S : ShortComplex (Descent k H)} (hS : S.ShortExact) :
    (S.map (toPointRepresentation k H)).ShortExact :=
  hS.map_of_exact _

end Abelian

section AffineSchemes

open AlgebraicGeometry

/-- The affine scheme defined by an algebra, over the point (X 4673–4717). -/
abbrev relativeSpec (A : CommAlgCat.{u} k) :
    Over (Spec (CommRingCat.of k)) :=
  (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k))

/-- The projections from the scheme of composable arrows of the point action groupoid are the
spectrum maps of the two tensor inclusions (X 4673–4717). -/
theorem overlap_projections :
    let p := Spec.map (CommRingCat.ofHom (algebraMap k H))
    let i := pullbackSpecIso k H H
    (Spec.mapMulEquiv (toConv (left k H).hom)).left =
        i.inv ≫ Limits.pullback.fst p p ∧
      (Spec.mapMulEquiv (toConv (right k H).hom)).left =
        i.inv ≫ Limits.pullback.snd p p := by
  constructor
  · rw [TauCeti.CommHopfAlgCat.mapMulEquiv_left, pullbackSpecIso_inv_fst]
    rfl
  · rw [TauCeti.CommHopfAlgCat.mapMulEquiv_left, pullbackSpecIso_inv_snd]

/-- Composition in the relative scheme group is induced by comultiplication. In categorical
order the right projection is traversed first (X 4673–4717). -/
theorem overlap_multiplication :
    Spec.mapMulEquiv (toConv (comul k H).hom) =
      Spec.mapMulEquiv (toConv (left k H).hom) *
        Spec.mapMulEquiv (toConv (right k H).hom) :=
  (congrArg (Spec.mapMulEquiv (R := k)) TauCeti.Bialgebra.comulPoint_eq_include_mul).trans
    (map_mul _ _ _)

/-- The unit of the relative scheme group is induced by the counit (X 4673–4717). -/
theorem overlap_unit :
    Spec.mapMulEquiv (toConv (counit k H).hom) =
      (1 : relativeSpec k (CommAlgCat.of k k) ⟶ relativeSpec k (overlap k H)) := by
  rw [show toConv (counit k H).hom = 1 from TauCeti.Bialgebra.toConv_counitAlgHom, map_one]

private theorem universal_schemePoint :
    Spec.mapMulEquiv (universal k H) = 𝟙 (relativeSpec k (overlap k H)) :=
  Over.OverMorphism.ext <|
    (TauCeti.CommHopfAlgCat.mapMulEquiv_left _).trans (Spec.map_id _)

private abbrev atlasModule (V : Descent k H) : ModuleCat.{u} k :=
  ModuleCat.equivalenceSemimoduleCat.inverse.obj ((eval k H).obj V)

/-- The sheaf on the point associated to a Čech descent datum, functorially in the datum
(X 4673–4717). -/
def atlasSheafFunctor :
    Descent k H ⥤ TauCeti.AlgebraicGeometry.QuasicoherentSheaf (Spec (CommRingCat.of k)) :=
  (eval k H ⋙ ModuleCat.equivalenceSemimoduleCat.inverse) ⋙
    (tildeEquiv (R := CommRingCat.of k)).functor

/-- Taking sections of the atlas sheaf recovers the underlying vector space of the point
representation, naturally in maps of descent data (X 4673–4717). -/
def atlasSectionsIso :
    atlasSheafFunctor k H ⋙ (tildeEquiv (R := CommRingCat.of k)).inverse ≅
      (toPointRepresentation k H ⋙ forget₂ _ (SemimoduleCat.{u} k)) ⋙
        ModuleCat.equivalenceSemimoduleCat.inverse :=
  Functor.associator (eval k H ⋙ ModuleCat.equivalenceSemimoduleCat.inverse)
      (tildeEquiv (R := CommRingCat.of k)).functor
      (tildeEquiv (R := CommRingCat.of k)).inverse ≪≫
    Functor.isoWhiskerLeft _ (tildeEquiv (R := CommRingCat.of k)).unitIso.symm ≪≫
    Functor.rightUnitor _ ≪≫
    Functor.isoWhiskerRight (evalIso k H).symm _

/-- Pullback of the atlas sheaf to an affine scheme over the point (X 4673–4717). -/
abbrev atlasPullback (V : Descent k H) (A : CommAlgCat.{u} k) :=
  (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap k A)))).obj
    (tilde (atlasModule k H V))

/-- Pullback from the point corresponds to extension of scalars (X 4673–4717). -/
def scalarExtensionIso (M : ModuleCat.{u} k) (A : CommAlgCat.{u} k) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap k A)))).obj (tilde M) ≅
      tilde (ModuleCat.of A (A ⊗[k] M)) :=
  (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
    (CommRingCat.ofHom (algebraMap k A))).app M ≪≫
      (tilde.functor (CommRingCat.of A)).mapIso (ModuleCat.extendScalarsAlgebraMapIso M)

private def atlasPullbackIso (V : Descent k H) (A : CommAlgCat.{u} k) :
    atlasPullback k H V A ≅
      (tilde.functor (CommRingCat.of A)).obj (ModuleCat.of A (A ⊗[k] V)) :=
  scalarExtensionIso k (atlasModule k H V) A

private def sheafIso (V : Descent k H) {A : CommAlgCat.{u} k}
    (a : scalarExtensionAutomorphisms (V := V) A) :
    atlasPullback k H V A ≅ atlasPullback k H V A :=
  atlasPullbackIso k H V A ≪≫
    (tilde.functor (CommRingCat.of A)).mapIso
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv A (A ⊗[k] V) a).toModuleIso) ≪≫
    (atlasPullbackIso k H V A).symm

/-- The Čech transition on the pullback of the atlas sheaf to `Spec H`
(X 4673–4717). -/
def transitionIso (V : Descent k H) :=
  sheafIso k H V V.transition

/-- The action of a relative scheme point on the pullback of the atlas sheaf (X 4673–4717). -/
def schemeAction (V : Descent k H) {A : CommAlgCat.{u} k}
    (g : relativeSpec k A ⟶ relativeSpec k (overlap k H)) :=
  sheafIso k H V (V.action k H (Spec.mapMulEquiv.symm g))

/-- Given a descent datum, its scheme action at the universal scheme point is its Čech
transition (X 4683–4684). -/
theorem schemeAction_universal (V : Descent k H) :
    schemeAction k H V (𝟙 (relativeSpec k (overlap k H))) = transitionIso k H V := by
  rw [← universal_schemePoint k H, schemeAction, MulEquiv.symm_apply_apply, action_universal]
  rfl

/-- Given a descent datum pulled back to an affine scheme over the point, the identity arrow
acts by the identity of the pulled-back sheaf (X 4683–4684). -/
theorem schemeAction_one (V : Descent k H) (A : CommAlgCat.{u} k) :
    schemeAction k H V (1 : relativeSpec k A ⟶ relativeSpec k (overlap k H)) = Iso.refl _ := by
  rw [schemeAction, map_one, action_one]
  have h : (LinearMap.GeneralLinearGroup.generalLinearEquiv A (A ⊗[k] V) 1).toModuleIso =
      Iso.refl _ := by
    rw [map_one]
    rfl
  rw [sheafIso, h, Functor.mapIso_refl]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.refl_hom, Category.id_comp, Iso.symm_hom, Iso.hom_inv_id]

/-- Given two arrows of the action groupoid, their actions on the pulled-back sheaf compose
in the order of those arrows (X 4683–4684). -/
theorem schemeAction_mul (V : Descent k H) {A : CommAlgCat.{u} k}
    (g h : relativeSpec k A ⟶ relativeSpec k (overlap k H)) :
    schemeAction k H V (g * h) = schemeAction k H V h ≪≫ schemeAction k H V g := by
  rw [schemeAction, map_mul, action_mul]
  apply Iso.ext
  simp only [schemeAction, sheafIso, Iso.trans_hom, Category.assoc, Iso.symm_hom,
    Iso.inv_hom_id_assoc,
    Functor.mapIso_hom]
  rw [← Functor.map_comp_assoc]
  rfl

private def tensorBaseChangeIso (M : Type u) [AddCommMonoid M] [Module k M]
    {A B : CommAlgCat.{u} k}
    (φ : A ⟶ B) :
    (ModuleCat.extendScalars (φ.hom : A →+* B)).obj (ModuleCat.of A (A ⊗[k] M)) ≅
      ModuleCat.of B (B ⊗[k] M) :=
  letI : Algebra A B := φ.hom.toRingHom.toAlgebra
  letI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq' φ.hom.comp_algebraMap.symm
  ModuleCat.extendScalarsAlgebraMapIso (ModuleCat.of A (A ⊗[k] M)) ≪≫
    (TensorProduct.AlgebraTensorModule.cancelBaseChange k A B B M).toModuleIso

open scoped ChangeOfRings in
set_option backward.isDefEq.respectTransparency false in
private theorem tensorBaseChangeIso_tmul (M : Type u) [AddCommMonoid M] [Module k M]
    {A B : CommAlgCat.{u} k}
    (φ : A ⟶ B) (b : B) (z : A ⊗[k] M) :
    (tensorBaseChangeIso k M φ).hom (b ⊗ₜ[A, (φ.hom : A →+* B)] z) =
      b • scalarExtensionMap (V := M) φ z := by
  let : Algebra A B := φ.hom.toRingHom.toAlgebra
  let : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq' φ.hom.comp_algebraMap.symm
  change (tensorBaseChangeIso k M φ).hom (b ⊗ₜ[A, (φ.hom : A →+* B)] z) = _
  rw [tensorBaseChangeIso]
  erw [Iso.trans_hom, ModuleCat.comp_apply, ModuleCat.extendScalarsAlgebraMapIso_hom_tmul]
  change TensorProduct.AlgebraTensorModule.cancelBaseChange k A B B M (b ⊗ₜ[A] z) = _
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂, smul_add]
  | tmul a v =>
    rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, scalarExtensionMap_tmul]
    change (φ.hom a * b) ⊗ₜ[k] v = _
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm b]

private theorem structureMap_comp {A B : CommAlgCat.{u} k} (φ : A ⟶ B) :
    Spec.map (CommRingCat.ofHom φ.hom.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) = Spec.map (CommRingCat.ofHom (algebraMap k B)) := by
  rw [← Spec.map_comp]
  exact congrArg (fun f : k →+* B ↦ Spec.map (CommRingCat.ofHom f)) φ.hom.comp_algebraMap

open Scheme.Modules in
private def iteratedScalarExtensionIso (M : ModuleCat.{u} k) {A B : CommAlgCat.{u} k}
    (φ : A ⟶ B) :
    (pullback (Spec.map (CommRingCat.ofHom φ.hom.toRingHom))).obj (tilde (ModuleCat.of A (A ⊗[k] M))) ≅
      tilde (ModuleCat.of B (B ⊗[k] M)) :=
  (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
    (CommRingCat.ofHom φ.hom.toRingHom)).app (ModuleCat.of A (A ⊗[k] M)) ≪≫
    (tilde.functor (CommRingCat.of B)).mapIso (tensorBaseChangeIso k M φ)

section PullbackComposition

open Scheme.Modules TauCeti.AlgebraicGeometry
open scoped ChangeOfRings

set_option maxHeartbeats 800000 in
-- The adjunction and section functors have several definitionally equal presentations.
private theorem affine_pullback_comp {R : CommRingCat.{u}} {Y Z : Scheme.{u}}
    (g : Y ⟶ Spec R) (f : Z ⟶ Y) {gf : Z ⟶ Spec R} (h : f ≫ g = gf)
    (M : ModuleCat.{u} R) {N : Y.Modules} {P : Z.Modules}
    (a : (pullback g).obj (tilde M) ⟶ N) (b : (pullback f).obj N ⟶ P)
    (c : (pullback gf).obj (tilde M) ⟶ P)
    (e : ∀ m : M, b.app ⊤ (f.pullbackSections N ⊤
      (a.app ⊤ (g.pullbackSections (tilde M) ⊤ (tilde.toOpen M ⊤ m)))) =
      c.app ⊤ (gf.pullbackSections (tilde M) ⊤ (tilde.toOpen M ⊤ m))) :
    (pullbackCongr h).inv.app (tilde M) ≫ (pullbackComp f g).inv.app (tilde M) ≫
      (pullback f).map a ≫ b = c := by
  subst gf
  erw [Category.id_comp]
  apply ((pullbackPushforwardAdjunction (f ≫ g)).homEquiv (tilde M) P).injective
  refine TauCeti.AlgebraicGeometry.tilde_hom_ext (M := M) fun m ↦ ?_
  exact (pullbackComp_inv_comp_app_pullbackSections f g a b ⊤ (tilde.toOpen M ⊤ m)).trans (e m)

set_option maxHeartbeats 800000 in
-- The proof identifies the section functors for the two successive pullbacks.
/-- The comparison of affine pullback with scalar extension respects composition when the
scalar-extension maps agree on the images of the original module (X 4673–4717). -/
theorem tilde_pullback_comp {R S T : CommRingCat.{u}} (g : R ⟶ S) (f : S ⟶ T)
    (gf : R ⟶ T) (h : Spec.map f ≫ Spec.map g = Spec.map gf) (M : ModuleCat.{u} R)
    {N : ModuleCat.{u} S} {P : ModuleCat.{u} T}
    (a : (ModuleCat.extendScalars g.hom).obj M ⟶ N)
    (b : (ModuleCat.extendScalars f.hom).obj N ⟶ P)
    (c : (ModuleCat.extendScalars gf.hom).obj M ⟶ P)
    (e : ∀ m : M, b ((1 : T) ⊗ₜ[S, f.hom] a ((1 : S) ⊗ₜ[R, g.hom] m)) =
      c ((1 : T) ⊗ₜ[R, gf.hom] m)) :
    (pullbackCongr h).inv.app (tilde M) ≫ (pullbackComp (Spec.map f) (Spec.map g)).inv.app
      (tilde M) ≫
      (pullback (Spec.map f)).map ((tildeFunctorCompPullbackIso g).hom.app M ≫ tilde.map a) ≫
      (tildeFunctorCompPullbackIso f).hom.app N ≫ tilde.map b =
      (tildeFunctorCompPullbackIso gf).hom.app M ≫ tilde.map c := by
  refine affine_pullback_comp _ _ h M (N := tilde N) (P := tilde P) _ _ _ fun m ↦ ?_
  have ha := moduleSpecΓFunctor_map_comp_tilde_map g a m
  have hb := moduleSpecΓFunctor_map_comp_tilde_map f b (a ((1 : S) ⊗ₜ[R, g.hom] m))
  have hc := moduleSpecΓFunctor_map_comp_tilde_map gf c m
  rw [e m] at hb
  exact (congrArg (fun x ↦ moduleSpecΓFunctor.map
    ((tildeFunctorCompPullbackIso f).hom.app N ≫ tilde.map b)
    (moduleSpecΓFunctor.map ((pullbackPushforwardAdjunction (Spec.map f)).unit.app (tilde N)) x))
      ha).trans (hb.trans hc.symm)

end PullbackComposition

open scoped ChangeOfRings in
private theorem tensorBaseChangeIso_one_tmul (M : ModuleCat.{u} k)
    {A B : CommAlgCat.{u} k} (φ : A ⟶ B) (m : M) :
    (tensorBaseChangeIso k M φ).hom
      ((1 : B) ⊗ₜ[A, (φ.hom : A →+* B)] ((1 : A) ⊗ₜ[k] m)) = (1 : B) ⊗ₜ[k] m := by
  have h := tensorBaseChangeIso_tmul k M φ 1 ((1 : A) ⊗ₜ[k] m)
  simpa only [one_smul, scalarExtensionMap_tmul, map_one] using h

open Scheme.Modules in
set_option maxHeartbeats 400000 in
private theorem scalarExtensionIso_comp (M : ModuleCat.{u} k) {A B : CommAlgCat.{u} k}
    (φ : A ⟶ B) :
    (pullbackCongr (structureMap_comp k φ)).inv.app (tilde M) ≫
      (pullbackComp (Spec.map (CommRingCat.ofHom φ.hom.toRingHom)) (Spec.map (CommRingCat.ofHom (algebraMap k A)))).inv.app (tilde M) ≫
      (pullback (Spec.map (CommRingCat.ofHom φ.hom.toRingHom))).map (scalarExtensionIso k M A).hom ≫
      (iteratedScalarExtensionIso k M φ).hom = (scalarExtensionIso k M B).hom := by
  have h := tilde_pullback_comp (CommRingCat.ofHom (algebraMap k A))
    (CommRingCat.ofHom φ.hom.toRingHom) (CommRingCat.ofHom (algebraMap k B))
    (structureMap_comp k φ) M (ModuleCat.extendScalarsAlgebraMapIso (S := A) M).hom
    (tensorBaseChangeIso k M φ).hom (ModuleCat.extendScalarsAlgebraMapIso (S := B) M).hom
    (tensorBaseChangeIso_one_tmul k M φ)
  exact h

open scoped ChangeOfRings in
private theorem tensorBaseChangeIso_naturality
    (M : Type u) [AddCommMonoid M] [Module k M] {A B : CommAlgCat.{u} k}
    (φ : A ⟶ B) (a : scalarExtensionAutomorphisms (V := M) A) :
    (ModuleCat.extendScalars (φ.hom : A →+* B)).map (ModuleCat.ofHom a.val) ≫
        (tensorBaseChangeIso k M φ).hom =
      (tensorBaseChangeIso k M φ).hom ≫
        ModuleCat.ofHom (mapScalarExtensionAutomorphisms φ a).val := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => erw [map_add, map_add, h₁, h₂]
  | tmul b z =>
    let f : A →+* B := φ.hom
    let N := ModuleCat.of A (A ⊗[k] M)
    let ab : N ⟶ N := ModuleCat.ofHom a.val
    have hmap : (ModuleCat.extendScalars f).map ab (b ⊗ₜ[A, f] z) =
        b ⊗ₜ[A, f] a.val z := rfl
    change (tensorBaseChangeIso k M φ).hom
        ((ModuleCat.extendScalars f).map ab (b ⊗ₜ[A, f] z)) =
      (mapScalarExtensionAutomorphisms φ a).val
        ((tensorBaseChangeIso k M φ).hom (b ⊗ₜ[A, f] z))
    rw [hmap]
    have h₁ := tensorBaseChangeIso_tmul k M φ b (a.val z)
    have h₂ := tensorBaseChangeIso_tmul k M φ b z
    refine h₁.trans ?_
    refine Eq.trans ?_ (congrArg (mapScalarExtensionAutomorphisms φ a).val h₂.symm)
    let c : B := b
    exact (congrArg (c • ·)
      (mapScalarExtensionAutomorphisms_apply_scalarExtensionMap φ a z).symm).trans
        (map_smul (mapScalarExtensionAutomorphisms φ a).val c
          (scalarExtensionMap φ z)).symm

/-- The comparison of iterated pullback of the atlas sheaf with pullback to the target affine
scheme, using the affine pullback comparison and cancellation of scalar extension
(X 4673–4717). -/
def restrictAtlasIso (V : Descent k H) {A B : CommAlgCat.{u} k} (φ : A ⟶ B) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom φ.hom.toRingHom))).obj
      (atlasPullback k H V A) ≅ atlasPullback k H V B :=
  (Scheme.Modules.pullback _).mapIso (atlasPullbackIso k H V A) ≪≫
    iteratedScalarExtensionIso k (atlasModule k H V) φ ≪≫
    (atlasPullbackIso k H V B).symm

private theorem pullbackComp_eq_of_inv_comp {C D L : Type*} [Category C] [Category D] [Category L]
    (F : D ⥤ C) (G : L ⥤ D) (M : L) {X Y : L ⥤ C} {Z : D} {T : C}
    (i : G ⋙ F ≅ X) (j : X ≅ Y) (Q : G.obj M ≅ Z) (R : F.obj Z ≅ T) (c : Y.obj M ≅ T)
    (h : j.inv.app M ≫ i.inv.app M ≫ F.map Q.hom ≫ R.hom = c.hom) :
    F.mapIso Q ≪≫ R ≪≫ c.symm = i.app M ≪≫ j.app M := by
  apply Iso.ext
  have hh := (Iso.inv_comp_eq (i.app M)).mp ((Iso.inv_comp_eq (j.app M)).mp h)
  change F.map Q.hom ≫ R.hom ≫ c.inv = (i.app M).hom ≫ (j.app M).hom
  erw [← Category.assoc (F.map Q.hom), hh, Category.assoc, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

open Scheme.Modules in
private theorem restrictScalarExtensionIso_eq_pullbackComp
    (M : ModuleCat.{u} k) {A B : CommAlgCat.{u} k} (φ : A ⟶ B) :
    (pullback (Spec.map (CommRingCat.ofHom φ.hom.toRingHom))).mapIso
      (scalarExtensionIso k M A) ≪≫
      iteratedScalarExtensionIso k M φ ≪≫ (scalarExtensionIso k M B).symm =
    (pullbackComp (Spec.map (CommRingCat.ofHom φ.hom.toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap k A)))).app (tilde M) ≪≫
    (pullbackCongr (structureMap_comp k φ)).app (tilde M) :=
  pullbackComp_eq_of_inv_comp (pullback (Spec.map (CommRingCat.ofHom φ.hom.toRingHom)))
    (pullback (Spec.map (CommRingCat.ofHom (algebraMap k A)))) (tilde M)
    (pullbackComp (Spec.map (CommRingCat.ofHom φ.hom.toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap k A))))
    (pullbackCongr (structureMap_comp k φ)) (scalarExtensionIso k M A)
    (iteratedScalarExtensionIso k M φ) (scalarExtensionIso k M B)
    (scalarExtensionIso_comp k M φ)

open Scheme.Modules in
/-- Cancellation of scalar extension agrees with the canonical composition of pullback
for the point atlas sheaf (X 4673–4717). -/
theorem restrictAtlasIso_eq_pullbackComp (V : Descent k H)
    {A B : CommAlgCat.{u} k} (φ : A ⟶ B) :
    restrictAtlasIso k H V φ =
      (pullbackComp (Spec.map (CommRingCat.ofHom φ.hom.toRingHom))
        (Spec.map (CommRingCat.ofHom (algebraMap k A)))).app (tilde (atlasModule k H V)) ≪≫
      (pullbackCongr (structureMap_comp k φ)).app (tilde (atlasModule k H V)) :=
  restrictScalarExtensionIso_eq_pullbackComp k (atlasModule k H V) φ

private theorem map_conjugate_comp {C D E : Type*} [Category C] [Category D] [Category E]
    {F : C ⥤ D} {P : D ⥤ E} {G : C ⥤ E} (τ : F ⋙ P ≅ G)
    {X : C} {Y : D} {Z W : E} (e : Y ≅ F.obj X) (i : G.obj X ≅ Z) (j : W ≅ Z)
    (a : X ⟶ X) (b : Z ⟶ Z) (h : G.map a ≫ i.hom = i.hom ≫ b) :
    P.map (e.hom ≫ F.map a ≫ e.inv) ≫ (P.mapIso e ≪≫ τ.app X ≪≫ i ≪≫ j.symm).hom =
      (P.mapIso e ≪≫ τ.app X ≪≫ i ≪≫ j.symm).hom ≫ (j.hom ≫ b ≫ j.inv) := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Functor.map_comp,
    Category.assoc, ← Functor.map_comp_assoc P e.inv e.hom, Iso.inv_hom_id, Iso.inv_hom_id_assoc]
  have hn := τ.hom.naturality a
  change P.map (F.map a) ≫ τ.hom.app X = τ.hom.app X ≫ G.map a at hn
  rw [P.map_id (F.obj X), Category.id_comp, reassoc_of% hn, reassoc_of% h]

private theorem restrictAtlasIso_comm (V : Descent k H) {A B : CommAlgCat.{u} k}
    (φ : A ⟶ B) (a : scalarExtensionAutomorphisms (V := V) A) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom φ.hom.toRingHom))).map
        (sheafIso k H V a).hom ≫ (restrictAtlasIso k H V φ).hom =
      (restrictAtlasIso k H V φ).hom ≫
        (sheafIso k H V (mapScalarExtensionAutomorphisms φ a)).hom := by
  let f := CommRingCat.ofHom φ.hom.toRingHom
  let G := tilde.functor (CommRingCat.of B)
  let d : ModuleCat.of A (A ⊗[k] V) ⟶ ModuleCat.of A (A ⊗[k] V) := ModuleCat.ofHom a.val
  let d' : ModuleCat.of B (B ⊗[k] V) ⟶ ModuleCat.of B (B ⊗[k] V) :=
    ModuleCat.ofHom (mapScalarExtensionAutomorphisms φ a).val
  have hn := congrArg G.map (tensorBaseChangeIso_naturality k V φ a)
  simp only [Functor.map_comp] at hn
  exact map_conjugate_comp (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso f)
    (atlasPullbackIso k H V A) (G.mapIso (tensorBaseChangeIso k V φ))
    (atlasPullbackIso k H V B) d (G.map d') hn

/-- Given an arrow and an affine scheme map, restricting the arrow pulls back its action
on the atlas sheaf.
The comparison of the two presentations of the pullback is `restrictAtlasIso`
(X 4683–4684). -/
theorem schemeAction_restrict (V : Descent k H) {A B : CommAlgCat.{u} k}
    (φ : A ⟶ B) (g : relativeSpec k A ⟶ relativeSpec k (overlap k H)) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom φ.hom.toRingHom))).map
        (schemeAction k H V g).hom ≫ (restrictAtlasIso k H V φ).hom =
      (restrictAtlasIso k H V φ).hom ≫ (schemeAction k H V
        ((Spec.map (CommRingCat.ofHom φ.hom.toRingHom)).asOver
          (Spec (CommRingCat.of k)) ≫ g)).hom := by
  let x : TauCeti.HopfAlgebra.points (H := H) A := Spec.mapMulEquiv.symm g
  have hg : Spec.mapMulEquiv x = g := MulEquiv.apply_symm_apply _ _
  have hx := TauCeti.CommHopfAlgCat.mapMulEquiv_mapValue (CommHopfAlgCat.of k H) φ x
  rw [hg] at hx
  have hpoint : Spec.mapMulEquiv.symm
      ((Spec.map (CommRingCat.ofHom φ.hom.toRingHom)).asOver (Spec (CommRingCat.of k)) ≫ g) =
        TauCeti.HopfAlgebra.mapPoints φ x :=
    (congrArg Spec.mapMulEquiv.symm hx.symm).trans (MulEquiv.symm_apply_apply _ _)
  have haction := (congrArg (V.action k H (A := B)) hpoint).trans (action_natural k H V φ x)
  change _ ≫ _ = _ ≫ (sheafIso k H V
    (V.action k H (Spec.mapMulEquiv.symm
      ((Spec.map (CommRingCat.ofHom φ.hom.toRingHom)).asOver (Spec (CommRingCat.of k)) ≫ g)))).hom
  rw [haction]
  exact restrictAtlasIso_comm k H V φ (V.action k H x)

/-- Pullback of the universal transition along an affine scheme map to `Spec H`,
transported to the pullback of the atlas sheaf (X 4673–4717). -/
def restrictTransition (V : Descent k H) {A : CommAlgCat.{u} k} (φ : overlap k H ⟶ A) :
    atlasPullback k H V A ≅ atlasPullback k H V A :=
  (restrictAtlasIso k H V φ).symm ≪≫
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom φ.hom.toRingHom))).mapIso
      (transitionIso k H V) ≪≫
    restrictAtlasIso k H V φ

/-- Given an affine scheme map to `Spec H`, pulling back the universal transition gives
the action of the corresponding scheme point (X 4683–4684). -/
theorem restrictTransition_eq (V : Descent k H) {A : CommAlgCat.{u} k} (φ : overlap k H ⟶ A) :
    restrictTransition k H V φ = schemeAction k H V (Spec.mapMulEquiv (toConv φ.hom)) := by
  have h := schemeAction_restrict k H V φ (𝟙 (relativeSpec k (overlap k H)))
  rw [schemeAction_universal, Category.comp_id] at h
  apply Iso.ext
  simp only [restrictTransition, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Iso.inv_comp_eq, h]
  rfl

/-- Given a descent datum, restriction of its universal sheaf transition to the unit
section is the identity (X 4683–4684). -/
theorem restrictTransition_unit (V : Descent k H) :
    restrictTransition k H V (counit k H) = Iso.refl _ := by
  rw [restrictTransition_eq, overlap_unit, schemeAction_one]

/-- Given a descent datum, on the scheme of composable arrows the pullback of its universal
transition along multiplication is the composite of its two projection pullbacks
(X 4683–4684). -/
theorem restrictTransition_cocycle (V : Descent k H) :
    restrictTransition k H V (comul k H) =
      restrictTransition k H V (right k H) ≪≫ restrictTransition k H V (left k H) := by
  rw [restrictTransition_eq, restrictTransition_eq, restrictTransition_eq, overlap_multiplication,
    schemeAction_mul]

end AffineSchemes

end Descent
end
end ExoticS4.PointAtlas
