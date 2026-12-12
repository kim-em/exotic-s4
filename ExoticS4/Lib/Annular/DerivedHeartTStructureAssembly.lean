module

public import ExoticS4.Lib.Annular.DerivedModules
public import ExoticS4.Lib.Annular.DerivedYoneda
public import ExoticS4.Lib.Annular.DerivedInduction
public import ExoticS4.Lib.Annular.DerivedInductionUnit
public import ExoticS4.Lib.Annular.DerivedInductionTriangles
public import ExoticS4.Lib.Annular.DerivedAdjunction
public import ExoticS4.Lib.Annular.ExtensionTower
public import ExoticS4.Lib.Annular.ResolutionTowers
public import ExoticS4.Lib.Annular.SortLabelTowers
public import ExoticS4.Lib.Annular.TruncationRetract
public import ExoticS4.Lib.Annular.PerfectLabelTStructure
public import ExoticS4.Lib.Annular.Heart
public import ExoticS4.Lib.Annular.HeartOfPerfectTowers
public import ExoticS4.Lib.Annular.HeartRealizationDescent
public import ExoticS4.Lib.Annular.BoundedHeartRealization

/-!
# Derived right dg-modules, tower sorting, perfect-label t-structure & bounded heart assembly

Pure-library assembly unifying 15 `ExoticS4.Lib.Annular.*` leaf modules across five bridged
sections:

1. **Derived Right DG-Modules, Derived Yoneda & Induction–Restriction Adjunction**
   (`DerivedModules`, `DerivedYoneda`, `DerivedInduction`, `DerivedInductionUnit`,
   `DerivedInductionTriangles`, `DerivedAdjunction`):
   Establishes the 2-out-of-3 calculus for `rightModuleQuasiIso`, functoriality and naturality
   of `derivedYonedaEquiv` and `degreeZeroYoneda`, quasi-isomorphism reflection on representables,
   localized bar-resolution and representable-induction isomorphisms, triangle quasi-isomorphisms
   for the bar unit roof and counit, zero-object preservation under derived induction and
   restriction, and the Yoneda–adjunction bridge identifying derived morphisms out of an induced
   representable with degree-`(0, 0)` target cohomology classes.
2. **Extension Towers, Resolution Towers, Sorted Label Towers & Truncation Retracts**
   (`ExtensionTower`, `ResolutionTowers`, `SortLabelTowers`, `TruncationRetract`):
   Bridges the fully faithful `ExtensionTower.Model` with `derivedYonedaEquiv` and
   `CutTriangles.geometricCut_isHomological`, establishes monotonicity, homological-shift
   invariance, and circle-removal closure for `Cx.FiniteWebCones`, proves general double-cut
   tower sorting for shifted labels at arbitrary integer cuts, and proves uniqueness and
   orthogonality preservation for `retract_truncation` at any shifted-label cut.
3. **Perfect-Label t-Structure & Heart of Perfect Towers**
   (`PerfectLabelTStructure`, `Heart`, `HeartOfPerfectTowers`):
   Exposes the full `LabelExtensions` calculus, characterizes the heart of
   `perfectLabelTStructure` as retracts of finite `ShiftCell S (· = 0)` towers, proves heart
   orthogonality and extension closure, combines classical generation with
   `filteredCovers_of_shiftedLabels` to obtain simplicity, simple classification, and
   finite-length `LabelFiltration` on the heart, transfers fiber concentration, faithfulness,
   short-exactness, and finiteness onto the heart, and develops the `AugmentedHeart` /
   `HeartReconstruction` Yoneda-Hom, fiber-action, and moving-wire jet calculus.
4. **Heart Realization Descent & Bounded Heart Realization**
   (`HeartRealizationDescent`, `BoundedHeartRealization`):
   Proves uniqueness of cofiber comparisons and totalization vanishing under negative-Hom
   orthogonality, descends triangulated and braided realizations from thick acyclic generating
   tests, proves uniqueness and post-composition compatibility of `descend` and `boundedDescend`,
   and connects `boundedDescendSingleIso` to `AugmentedHeart` unit and positive-core recovery.
5. **Master Derived Heart & t-Structure Unifying Assembly**:
   Bundles all four packages into `DerivedHeartTStructureMasterPackage` and proves end-to-end
   master coherence and pipeline theorems uniting all 15 leaf modules.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Annular.DerivedHeartTStructureAssembly

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty CategoryTheory.Triangulated
open ExoticS4.DGCat ExoticS4.Annular
open scoped ZeroObject TensorProduct MonoidalCategory

/-! ## Section 1: Derived Right DG-Modules, Derived Yoneda & Induction–Restriction Adjunction -/

section DerivedModulesAndAdjunction

section QuasiIsoAndYoneda

variable {k : Type} [Field k] {C : DGCat k}

/-- Every identity right-module morphism is an objectwise quasi-isomorphism. -/
theorem rightModuleQuasiIso_id (M : C.RightModule) : C.rightModuleQuasiIso (𝟙 M) :=
  fun a => GComplex.Hom.quasiIso_of_bijective (GComplex.Hom.id (M.obj a)) Function.bijective_id

/-- Objectwise quasi-isomorphisms of right modules are closed under composition. -/
theorem rightModuleQuasiIso_comp {L M N : C.RightModule} {f : L ⟶ M} {g : M ⟶ N}
    (hf : C.rightModuleQuasiIso f) (hg : C.rightModuleQuasiIso g) :
    C.rightModuleQuasiIso (f ≫ g) := by
  intro a
  change ((g.app a).comp (f.app a)).QuasiIso
  rw [GComplex.Hom.QuasiIso,
    show ((g.app a).comp (f.app a)).mapH = (g.app a).mapH ∘ₗ (f.app a).mapH from
      LinearMap.ext (GComplex.Hom.mapH_comp (g.app a) (f.app a))]
  exact (hg a).comp (hf a)

/-- Every isomorphism of right dg-modules is an objectwise quasi-isomorphism. -/
theorem rightModuleQuasiIso_of_iso {M N : C.RightModule} (e : M ≅ N) :
    C.rightModuleQuasiIso e.hom := by
  intro a
  refine (e.hom.app a).quasiIso_of_bijective ?_
  refine ⟨fun x y hxy => ?_, fun y => ⟨(e.inv.app a).f y, ?_⟩⟩
  · have h1 : ((e.hom ≫ e.inv).app a).f x = ((e.hom ≫ e.inv).app a).f y :=
      congrArg (e.inv.app a).f hxy
    rw [e.hom_inv_id] at h1
    exact h1
  · change ((e.inv ≫ e.hom).app a).f y = y
    rw [e.inv_hom_id]
    rfl

/-- Left cancellation (2-out-of-3) for objectwise quasi-isomorphisms of right dg-modules. -/
theorem rightModuleQuasiIso_of_comp_left {L M N : C.RightModule} {f : L ⟶ M} {g : M ⟶ N}
    (hf : C.rightModuleQuasiIso f) (hfg : C.rightModuleQuasiIso (f ≫ g)) :
    C.rightModuleQuasiIso g := by
  intro a
  have hcomp : Function.Bijective ((g.app a).mapH ∘ (f.app a).mapH) := by
    have h : ((g.app a).comp (f.app a)).QuasiIso := hfg a
    have heq : ⇑((g.app a).comp (f.app a)).mapH = (g.app a).mapH ∘ (f.app a).mapH :=
      funext (GComplex.Hom.mapH_comp (g.app a) (f.app a))
    rwa [GComplex.Hom.QuasiIso, heq] at h
  exact (Function.Bijective.of_comp_iff (g.app a).mapH (hf a)).1 hcomp

/-- Right cancellation (2-out-of-3) for objectwise quasi-isomorphisms of right dg-modules. -/
theorem rightModuleQuasiIso_of_comp_right {L M N : C.RightModule} {f : L ⟶ M} {g : M ⟶ N}
    (hg : C.rightModuleQuasiIso g) (hfg : C.rightModuleQuasiIso (f ≫ g)) :
    C.rightModuleQuasiIso f := by
  intro a
  have hcomp : Function.Bijective ((g.app a).mapH ∘ (f.app a).mapH) := by
    have h : ((g.app a).comp (f.app a)).QuasiIso := hfg a
    have heq : ⇑((g.app a).comp (f.app a)).mapH = (g.app a).mapH ∘ (f.app a).mapH :=
      funext (GComplex.Hom.mapH_comp (g.app a) (f.app a))
    rwa [GComplex.Hom.QuasiIso, heq] at h
  exact (Function.Bijective.of_comp_iff' (hg a) (f.app a).mapH).1 hcomp

/-- Mapping a pointed cycle along the identity morphism fixes the cycle. -/
theorem imageCycle_id {M : C.RightModule} {a : C.Obj} (x : ModuleCycle M a) :
    imageCycle (𝟙 M) x = x :=
  Subtype.ext rfl

/-- Mapping a pointed cycle is functorial under composition of right-module morphisms. -/
theorem imageCycle_comp {L M N : C.RightModule} {a : C.Obj}
    (f : L ⟶ M) (g : M ⟶ N) (x : ModuleCycle L a) :
    imageCycle (f ≫ g) x = imageCycle g (imageCycle f x) :=
  Subtype.ext rfl

/-- The cohomology class of `imageCycle f x` is `(f.app a).mapH (cycleClass x)`. -/
theorem cycleClass_imageCycle {M N : C.RightModule} {a : C.Obj}
    (f : M ⟶ N) (x : ModuleCycle M a) :
    cycleClass (imageCycle f x) = (f.app a).mapH (cycleClass x) :=
  ((f.app a).mapH_cls x.val x.property.1).symm

/-- Induced map on bidegree-`(0, 0)` cohomology at `a` for a right-module morphism. -/
def mapHdegZero {M N : C.RightModule} (f : M ⟶ N) (a : C.Obj) :
    ↥((M.obj a).Hdeg 0 0) → ↥((N.obj a).Hdeg 0 0) :=
  fun u => ⟨(f.app a).mapH u.val, (f.app a).mapH_mem_Hdeg u.property⟩

/-- `mapHdegZero` on the identity morphism is the identity function. -/
theorem mapHdegZero_id (M : C.RightModule) (a : C.Obj) (u : ↥((M.obj a).Hdeg 0 0)) :
    mapHdegZero (𝟙 M) a u = u :=
  Subtype.ext (GComplex.Hom.mapH_id (M.obj a) u.val)

/-- `mapHdegZero` is functorial under composition of right-module morphisms. -/
theorem mapHdegZero_comp {L M N : C.RightModule} (f : L ⟶ M) (g : M ⟶ N) (a : C.Obj)
    (u : ↥((L.obj a).Hdeg 0 0)) :
    mapHdegZero (f ≫ g) a u = mapHdegZero g a (mapHdegZero f a u) :=
  Subtype.ext (GComplex.Hom.mapH_comp (g.app a) (f.app a) u.val)

/-- Naturality of `derivedYonedaEquiv` in the target right module `M`. -/
theorem derivedYonedaEquiv_natural {M N : C.RightModule} (a : C.Obj) (f : M ⟶ N)
    (u : ↥((M.obj a).Hdeg 0 0)) :
    derivedYonedaEquiv a M u ≫ C.rightModuleQuasiIso.Q.map f =
      derivedYonedaEquiv a N (mapHdegZero f a u) := by
  let x := readCycle (M := M) u
  have hx : derivedYonedaEquiv a M u = C.rightModuleQuasiIso.Q.map (M.fromCycle a x) := rfl
  rw [hx, ← C.rightModuleQuasiIso.Q.map_comp, fromCycle_natural]
  have hc : cycleClass (imageCycle f x) = (mapHdegZero f a u).val :=
    (cycleClass_imageCycle f x).trans (congrArg (f.app a).mapH (readCycle_spec u))
  exact (fromCycle_eq_of_class (imageCycle f x) (readCycle (mapHdegZero f a u))
    (hc.trans (readCycle_spec _).symm))

/-- Inverse of `derivedYonedaEquiv` on the localization of a strict Yoneda morphism. -/
theorem derivedYonedaEquiv_symm_fromCycle {M : C.RightModule} {a : C.Obj}
    (x : ModuleCycle M a) :
    ((derivedYonedaEquiv a M).symm (C.rightModuleQuasiIso.Q.map (M.fromCycle a x))).val =
      cycleClass x := by
  let u : ↥((M.obj a).Hdeg 0 0) :=
    ⟨cycleClass x, (M.obj a).cls_mem_Hdeg x.property.1 x.property.2⟩
  have hu : derivedYonedaEquiv a M u = C.rightModuleQuasiIso.Q.map (M.fromCycle a x) :=
    derivedYonedaEquiv_cycle x
  have h := congrArg (derivedYonedaEquiv a M).symm hu
  rw [(derivedYonedaEquiv a M).symm_apply_apply] at h
  exact congrArg Subtype.val h.symm

/-- Naturality of `(derivedYonedaEquiv a M).symm` under post-composition with a strict map. -/
theorem derivedYonedaEquiv_symm_comp_map {M N : C.RightModule} (a : C.Obj) (f : M ⟶ N)
    (φ : C.derivedRepresentable a ⟶ C.rightModuleQuasiIso.Q.obj M) :
    (derivedYonedaEquiv a N).symm (φ ≫ C.rightModuleQuasiIso.Q.map f) =
      mapHdegZero f a ((derivedYonedaEquiv a M).symm φ) := by
  apply (derivedYonedaEquiv a N).injective
  rw [Equiv.apply_symm_apply, ← derivedYonedaEquiv_natural, Equiv.apply_symm_apply]

/-- Naturality of `derivedYonedaEquiv` under precomposition by a morphism in `DegreeZero C`. -/
theorem derivedYonedaEquiv_precomp {a b : DegreeZero C} {M : C.RightModule}
    (g : a ⟶ b) (u : ↥((M.obj b).Hdeg 0 0)) :
    C.degreeZeroYoneda.map g ≫ derivedYonedaEquiv b M u =
      derivedYonedaEquiv a M
        ⟨cycleClass (imageCycle (M.fromCycle b (readCycle u))
            (readCycle (M := C.coyoneda b) g)),
          (M.obj a).cls_mem_Hdeg _ (imageCycle _ _).property.2⟩ := by
  let x := readCycle (M := C.coyoneda b) g
  let y := readCycle (M := M) u
  have hg : C.degreeZeroYoneda.map g = C.rightModuleQuasiIso.Q.map ((C.coyoneda b).fromCycle a x) :=
    rfl
  have hu : derivedYonedaEquiv b M u = C.rightModuleQuasiIso.Q.map (M.fromCycle b y) := rfl
  rw [hg, hu, ← C.rightModuleQuasiIso.Q.map_comp, fromCycle_natural]
  exact (derivedYonedaEquiv_cycle (imageCycle (M.fromCycle b y) x)).symm

/-- The degree-zero Yoneda functor reflects isomorphisms because it is fully faithful. -/
theorem degreeZeroYoneda_isIso_iff {a b : DegreeZero C} (f : a ⟶ b) :
    IsIso (C.degreeZeroYoneda.map f) ↔ IsIso f := by
  constructor
  · intro hf
    have : IsIso (C.degreeZeroYoneda.map f) := hf
    exact C.degreeZeroYonedaFullyFaithful.isIso_of_isIso_map f
  · intro hf
    have : IsIso f := hf
    infer_instance

/-- Two objects have isomorphic derived representables if and only if they are isomorphic in
`DegreeZero C`. -/
theorem derivedRepresentable_iso_iff_degreeZero {a b : DegreeZero C} :
    Nonempty (C.derivedRepresentable a ≅ C.derivedRepresentable b) ↔ Nonempty (a ≅ b) :=
  ⟨fun ⟨e⟩ => ⟨C.degreeZeroYonedaFullyFaithful.preimageIso e⟩,
    fun ⟨e⟩ => ⟨C.degreeZeroYoneda.mapIso e⟩⟩

/-- A strict Yoneda morphism `M.fromCycle a x` becomes an isomorphism in `C.DerivedRightModules`
if and only if it is an objectwise quasi-isomorphism on a generating set `S`. -/
theorem isIso_localized_fromCycle_iff_generators {S : Set C.Obj} (gen : C.Generates S)
    {M : C.RightModule} {a : C.Obj} (x : ModuleCycle M a) :
    IsIso (C.rightModuleQuasiIso.Q.map (M.fromCycle a x)) ↔
      ∀ s ∈ S, ((M.fromCycle a x).app s).QuasiIso := by
  rw [isIso_localized_iff]
  exact ⟨fun h s _ => h s, fun h => gen _ _ _ h⟩

/-- The strict zero cycle at `a` in any right module `M`. -/
def zeroCycle (M : C.RightModule) (a : C.Obj) : ModuleCycle M a :=
  ⟨0, map_zero _, zero_mem _⟩

/-- The localized Yoneda map of a degree-zero cohomology class equals that of the zero class if
and only if the class itself is zero. -/
theorem derivedYonedaEquiv_eq_zero_iff {M : C.RightModule} (a : C.Obj)
    (u : ↥((M.obj a).Hdeg 0 0)) :
    derivedYonedaEquiv a M u = derivedYonedaEquiv a M ⟨0, zero_mem _⟩ ↔ u.val = 0 := by
  constructor
  · intro h
    exact congrArg Subtype.val ((derivedYonedaEquiv a M).injective h)
  · intro h
    exact congrArg (derivedYonedaEquiv a M) (Subtype.ext h)

end QuasiIsoAndYoneda

section BarInductionAndTriangles

variable {k : Type} [Field k] {C D : DGCat k}

/-- The bar-resolution augmentation becomes an isomorphism in `C.DerivedRightModules`. -/
theorem barResolutionAug_isIso_localized (M : C.RightModule) :
    IsIso (C.rightModuleQuasiIso.Q.map M.barResolutionAug) :=
  C.rightModuleQuasiIso.Q_inverts M.barResolutionAug M.barResolutionAug_quasiIso

/-- Canonical isomorphism between a right module and its bar resolution in
`C.DerivedRightModules`. -/
def barResolutionLocalizedIso (M : C.RightModule) :
    C.rightModuleQuasiIso.Q.obj M.barResolution ≅ C.rightModuleQuasiIso.Q.obj M :=
  @asIso _ _ _ _ (C.rightModuleQuasiIso.Q.map M.barResolutionAug)
    (barResolutionAug_isIso_localized M)

/-- The co-Yoneda augmentation on an induced representable becomes an isomorphism in
`D.DerivedRightModules`. -/
theorem induceRightRepresentableAug_isIso_localized (F : DGFunctor C D) (c : C.Obj) :
    IsIso (D.rightModuleQuasiIso.Q.map (F.induceRightRepresentableAug c)) :=
  D.rightModuleQuasiIso.Q_inverts (F.induceRightRepresentableAug c)
    (F.induceRightRepresentableAug_quasiIso c)

/-- Bar induction preserves objectwise quasi-isomorphisms of right dg-modules. -/
theorem induceRightFunctor_preserves_quasiIso (F : DGFunctor C D) {M N : C.RightModule}
    (f : M ⟶ N) (hf : C.rightModuleQuasiIso f) :
    D.rightModuleQuasiIso (F.induceRightFunctor.map f) :=
  fun _ => barMapRight_quasiIso f _ hf

/-- Restriction preserves objectwise quasi-isomorphisms of right dg-modules. -/
theorem restrictRightFunctor_preserves_quasiIso (F : DGFunctor C D) {M N : D.RightModule}
    (f : M ⟶ N) (hf : D.rightModuleQuasiIso f) :
    C.rightModuleQuasiIso (F.restrictRightFunctor.map f) :=
  fun a => hf (F.obj a)

/-- Commutation square relating `F.derivedInduceRight` on localized morphisms to
`F.induceRightFunctor` via `F.derivedInduceRightFac`. -/
theorem derivedInduceRight_map_localized (F : DGFunctor C D) {M N : C.RightModule} (f : M ⟶ N) :
    F.derivedInduceRight.map (C.rightModuleQuasiIso.Q.map f) ≫
        (F.derivedInduceRightFac.hom.app N) =
      (F.derivedInduceRightFac.hom.app M) ≫
        D.rightModuleQuasiIso.Q.map (F.induceRightFunctor.map f) :=
  F.derivedInduceRightFac.hom.naturality f

/-- Commutation square relating `F.derivedRestrictRight` on localized morphisms to
`F.restrictRightFunctor` via `F.derivedRestrictRightFac`. -/
theorem derivedRestrictRight_map_localized (F : DGFunctor C D) {M N : D.RightModule} (f : M ⟶ N) :
    F.derivedRestrictRight.map (D.rightModuleQuasiIso.Q.map f) ≫
        (F.derivedRestrictRightFac.hom.app N) =
      (F.derivedRestrictRightFac.hom.app M) ≫
        C.rightModuleQuasiIso.Q.map (F.restrictRightFunctor.map f) :=
  F.derivedRestrictRightFac.hom.naturality f

/-- The unit roof `F.induceRightUnitRoof M` is natural in `M : C.RightModule`. -/
theorem induceRightUnitRoof_natural (F : DGFunctor C D) {M N : C.RightModule} (f : M ⟶ N) :
    ((Strict.Bimodule.diagonal C).tensorRightMap f) ≫ F.induceRightUnitRoof N =
      F.induceRightUnitRoof M ≫ F.restrictRightMap (F.induceRightFunctor.map f) :=
  RightModule.Hom.ext_apply fun a x =>
    (barMapRight_barMapV f false (L := C.yoneda a)
      (L' := F.restrictLeft (D.yoneda (F.obj a))) (fun c => (F.map a c).f) x).symm

/-- Naturality of the bar counit `F.induceRightCounitHom` on right-module morphisms. -/
theorem induceRightCounitHom_natural (F : DGFunctor C D) {M N : D.RightModule} (f : M ⟶ N) :
    F.induceRightFunctor.map (F.restrictRightMap f) ≫ F.induceRightCounitHom N =
      F.induceRightCounitHom M ≫ f :=
  F.induceRightCounitNatTrans.naturality f

/-- Evaluating the right-triangle composite on a length-zero pair recovers the restricted right
action on `N`. -/
theorem induceRight_triangle_restrict_pair (F : DGFunctor C D) (N : D.RightModule)
    (a b : C.Obj) (m : (N.obj (F.obj b)).V) (f : (C.Hom a b).V) :
    ((F.induceRightUnitRoof (F.restrictRight N) ≫
        F.restrictRightMap (F.induceRightCounitHom N)).app a).f
        ((barPair (F.restrictRight N) (C.yoneda a) b).f (m ⊗ₜ[k] f)) =
      N.actR (F.obj a) (F.obj b) m ((F.map a b).f f) := by
  change (F.induceRightCounitApp N (F.obj a)).f
      (((F.induceRightUnitRoof (F.restrictRight N)).app a).f
        ((barPair (F.restrictRight N) (C.yoneda a) b).f (m ⊗ₜ[k] f))) = _
  rw [F.induceRightUnitRoof_pair, F.induceRightCounitApp_pair]

/-- After localization, the right-triangle roof composite equals the localized bar-resolution
augmentation, hence is an isomorphism in `C.DerivedRightModules`. -/
theorem induceRight_triangle_restrict_localized (F : DGFunctor C D) (N : D.RightModule) :
    C.rightModuleQuasiIso.Q.map (F.induceRightUnitRoof (F.restrictRight N)) ≫
        C.rightModuleQuasiIso.Q.map (F.restrictRightMap (F.induceRightCounitHom N)) =
      C.rightModuleQuasiIso.Q.map (F.restrictRight N).barResolutionAug := by
  rw [← C.rightModuleQuasiIso.Q.map_comp, F.induceRight_triangle_restrict]

/-- The strict right-triangle composite is an objectwise quasi-isomorphism on `C.RightModule`. -/
theorem induceRight_triangle_restrict_quasiIso (F : DGFunctor C D) (N : D.RightModule) :
    C.rightModuleQuasiIso
      (F.induceRightUnitRoof (F.restrictRight N) ≫
        F.restrictRightMap (F.induceRightCounitHom N)) := by
  rw [F.induceRight_triangle_restrict]
  exact (F.restrictRight N).barResolutionAug_quasiIso

/-- The strict left-triangle composite becomes an isomorphism in `D.DerivedRightModules`. -/
theorem induceRight_triangle_induce_isIso_localized (F : DGFunctor C D) (M : C.RightModule) :
    IsIso (D.rightModuleQuasiIso.Q.map
      (F.induceRightFunctor.map (F.induceRightUnitRoof M) ≫
        F.induceRightCounitHom (F.induceRight M))) :=
  D.rightModuleQuasiIso.Q_inverts _ (F.induceRight_triangle_induce_quasiIso M)

end BarInductionAndTriangles

section AdjunctionYonedaBridge

variable {k : Type} [Field k] {C D : DGCat k}

/-- Derived induction–restriction adjunction on localized representables and target modules:
bijection between derived arrows out of `D.derivedRepresentable (F.obj a)` into `Q.obj N` and
derived arrows out of `C.derivedRepresentable a` into `Q.obj (F.restrictRight N)`. -/
def derivedInduceRightHomRepresentableEquiv (F : DGFunctor C D) (a : C.Obj)
    (N : D.RightModule) :
    (D.derivedRepresentable (F.obj a) ⟶ D.rightModuleQuasiIso.Q.obj N) ≃
      (C.derivedRepresentable a ⟶ C.rightModuleQuasiIso.Q.obj (F.restrictRight N)) :=
  (Iso.homCongr (F.derivedInduceRightRepresentable a).symm (Iso.refl _)).trans
    ((F.derivedInduceRightAdjunction.homEquiv (C.derivedRepresentable a)
        (D.rightModuleQuasiIso.Q.obj N)).trans
      (Iso.homCongr (Iso.refl _) (F.derivedRestrictRightFac.app N)))

/-- Derived Yoneda + adjunction bridge: derived morphisms out of an induced representable
`F.derivedInduceRight.obj (C.derivedRepresentable a)` into any localized target module `Q.obj N`
are canonically equivalent to bidegree-`(0, 0)` cohomology of `N` at `F.obj a`. -/
def derivedInduceRightCohomologyEquiv (F : DGFunctor C D) (a : C.Obj) (N : D.RightModule) :
    ↥((N.obj (F.obj a)).Hdeg 0 0) ≃
      (F.derivedInduceRight.obj (C.derivedRepresentable a) ⟶ D.rightModuleQuasiIso.Q.obj N) :=
  (derivedYonedaEquiv (F.obj a) N).trans
    (Iso.homCongr (F.derivedInduceRightRepresentable a).symm (Iso.refl _))

/-- Evaluating `F.derivedAdjointOnRepresentable one` at a source representable `a` identifies
derived arrows `F.derivedInduceRight.obj (C.derivedRepresentable a) ⟶ D.derivedRepresentable one`
with the degree-`(0, 0)` cohomology of the actual target Hom complex `D.Hom (F.obj a) one`. -/
def derivedAdjointOnRepresentableEvalEquiv (F : DGFunctor C D) (a : C.Obj) (one : D.Obj) :
    (F.derivedInduceRight.obj (C.derivedRepresentable a) ⟶ D.derivedRepresentable one) ≃
      ↥((D.Hom (F.obj a) one).Hdeg 0 0) :=
  ((F.derivedAdjointOnRepresentable one).app
      (Opposite.op (C.derivedRepresentable a))).toEquiv.trans
    (derivedYonedaEquiv a (F.restrictRight (D.coyoneda one))).symm

/-- Both routes from `F.derivedInduceRight.obj (C.derivedRepresentable a)` to
`D.derivedRepresentable d` witness bijections with `↥((D.Hom (F.obj a) d).Hdeg 0 0)`. -/
theorem derivedInduceRight_hom_representable_equiv_nonempty (F : DGFunctor C D)
    (a : C.Obj) (d : D.Obj) :
    Nonempty ((F.derivedInduceRight.obj (C.derivedRepresentable a) ⟶ D.derivedRepresentable d) ≃
      ↥((D.Hom (F.obj a) d).Hdeg 0 0)) :=
  ⟨derivedAdjointOnRepresentableEvalEquiv F a d⟩

/-- Derived induction sends an isomorphism `C.derivedRepresentable a ≅ C.derivedRepresentable b`
to an isomorphism `D.derivedRepresentable (F.obj a) ≅ D.derivedRepresentable (F.obj b)`. -/
def derivedInduceRightRepresentableIso (F : DGFunctor C D) {a b : C.Obj}
    (e : C.derivedRepresentable a ≅ C.derivedRepresentable b) :
    D.derivedRepresentable (F.obj a) ≅ D.derivedRepresentable (F.obj b) :=
  (F.derivedInduceRightRepresentable a).symm ≪≫
    F.derivedInduceRight.mapIso e ≪≫
    F.derivedInduceRightRepresentable b

/-- Derived induction sends `derivedZero C` to a zero object in `D.DerivedRightModules`. -/
theorem derivedInduceRight_preserves_derivedZero (F : DGFunctor C D) :
    IsZero (F.derivedInduceRight.obj (derivedZero C)) := by
  have hinit : IsInitial (F.derivedInduceRight.obj (derivedZero C)) :=
    IsInitial.ofUniqueHom
      (fun Y => (F.derivedInduceRightAdjunction.homEquiv _ Y).symm
        ((isZero_derivedZero C).to_ _))
      (fun Y f => (F.derivedInduceRightAdjunction.homEquiv _ Y).injective
        (by rw [Equiv.apply_symm_apply]; exact (isZero_derivedZero C).eq_of_src _ _))
  exact (isZero_derivedZero D).of_iso (hinit.uniqueUpToIso (isZero_derivedZero D).isInitial)

/-- Derived restriction sends `derivedZero D` to a zero object in `C.DerivedRightModules`. -/
theorem derivedRestrictRight_preserves_derivedZero (F : DGFunctor C D) :
    IsZero (F.derivedRestrictRight.obj (derivedZero D)) := by
  have hterm : IsTerminal (F.derivedRestrictRight.obj (derivedZero D)) :=
    IsTerminal.ofUniqueHom
      (fun X => (F.derivedInduceRightAdjunction.homEquiv X _)
        ((isZero_derivedZero D).from_ _))
      (fun X f => (F.derivedInduceRightAdjunction.homEquiv X _).symm.injective
        (by rw [Equiv.symm_apply_apply]; exact (isZero_derivedZero D).eq_of_tgt _ _))
  exact (isZero_derivedZero C).of_iso (hterm.uniqueUpToIso (isZero_derivedZero C).isTerminal)

/-- Bundled Section 1 package unifying `DerivedModules`, `DerivedYoneda`, `DerivedInduction`,
`DerivedInductionUnit`, `DerivedInductionTriangles`, and `DerivedAdjunction` for a dg functor
`F : DGFunctor C D`. -/
structure DerivedAdjunctionYonedaPackage (F : DGFunctor C D) where
  /-- Derived left adjoint induction ⊣ restriction adjunction. -/
  adjunction : F.derivedInduceRight ⊣ F.derivedRestrictRight
  /-- Compatibility of derived induction with localization. -/
  induceFac : C.rightModuleQuasiIso.Q ⋙ F.derivedInduceRight ≅
    F.induceRightFunctor ⋙ D.rightModuleQuasiIso.Q
  /-- Compatibility of derived restriction with localization. -/
  restrictFac : D.rightModuleQuasiIso.Q ⋙ F.derivedRestrictRight ≅
    F.restrictRightFunctor ⋙ C.rightModuleQuasiIso.Q
  /-- Induction extends `F.obj` on derived representables. -/
  representableIso : ∀ c : C.Obj,
    F.derivedInduceRight.obj (C.derivedRepresentable c) ≅ D.derivedRepresentable (F.obj c)
  /-- Full faithfulness of degree-zero Yoneda on the source dg category. -/
  sourceYonedaFF : (degreeZeroYoneda C).FullyFaithful
  /-- Full faithfulness of degree-zero Yoneda on the target dg category. -/
  targetYonedaFF : (degreeZeroYoneda D).FullyFaithful
  /-- Adjoint cohomology identification on representables. -/
  adjointEvalEquiv : ∀ (a : C.Obj) (one : D.Obj),
    (F.derivedInduceRight.obj (C.derivedRepresentable a) ⟶ D.derivedRepresentable one) ≃
      ↥((D.Hom (F.obj a) one).Hdeg 0 0)
  /-- Strict right-triangle quasi-isomorphism on bar resolutions. -/
  rightTriangleQuasiIso : ∀ N : D.RightModule,
    C.rightModuleQuasiIso
      (F.induceRightUnitRoof (F.restrictRight N) ≫
        F.restrictRightMap (F.induceRightCounitHom N))
  /-- Strict left-triangle quasi-isomorphism on induced bar resolutions. -/
  leftTriangleQuasiIso : ∀ M : C.RightModule,
    D.rightModuleQuasiIso
      (F.induceRightFunctor.map (F.induceRightUnitRoof M) ≫
        F.induceRightCounitHom (F.induceRight M))
  /-- Preservation of `derivedZero C` under derived induction. -/
  induceZero : IsZero (F.derivedInduceRight.obj (derivedZero C))
  /-- Preservation of `derivedZero D` under derived restriction. -/
  restrictZero : IsZero (F.derivedRestrictRight.obj (derivedZero D))

/-- Construct the Section 1 derived adjunction & Yoneda package for any dg functor `F`. -/
def derivedAdjunctionYonedaPackage (F : DGFunctor C D) :
    DerivedAdjunctionYonedaPackage F where
  adjunction := F.derivedInduceRightAdjunction
  induceFac := F.derivedInduceRightFac
  restrictFac := F.derivedRestrictRightFac
  representableIso := F.derivedInduceRightRepresentable
  sourceYonedaFF := degreeZeroYonedaFullyFaithful C
  targetYonedaFF := degreeZeroYonedaFullyFaithful D
  adjointEvalEquiv := derivedAdjointOnRepresentableEvalEquiv F
  rightTriangleQuasiIso := induceRight_triangle_restrict_quasiIso F
  leftTriangleQuasiIso := F.induceRight_triangle_induce_quasiIso
  induceZero := derivedInduceRight_preserves_derivedZero F
  restrictZero := derivedRestrictRight_preserves_derivedZero F

end AdjunctionYonedaBridge

end DerivedModulesAndAdjunction

/-! ## Section 2: Extension Towers, Resolution Towers, Sorted Label Towers & Truncation Retracts -/

section TowersSortingAndTruncation

section ExtensionTowerBridge

variable {k : Type} [Field k] {C : DGCat k}

/-- `ExtensionTower.inclusion C` reflects isomorphisms. -/
theorem extensionTower_inclusion_isIso_iff {X Y : ExtensionTower.Model C} (f : X ⟶ Y) :
    IsIso ((ExtensionTower.inclusion C).map f) ↔ IsIso f :=
  ⟨fun hf => by
    have : IsIso ((ExtensionTower.inclusion C).map f) := hf
    exact (ExtensionTower.fullyFaithful C).isIso_of_isIso_map f,
   fun hf => by
    have : IsIso f := hf
    infer_instance⟩

/-- Morphisms in `ExtensionTower.Model C` out of a represented cell correspond bijectively to
bidegree-`(0, 0)` cohomology classes of the target tower's strict right module. -/
def extensionTowerRepresentedHomEquiv (a : C.Obj) (b : ExtensionTower.Model C) :
    (ExtensionTower.represented C a ⟶ b) ≃ ↥(((ExtensionTower.value C b).obj a).Hdeg 0 0) :=
  ((ExtensionTower.fullyFaithful C).homEquiv (X := ExtensionTower.represented C a) (Y := b)).trans
    (derivedYonedaEquiv a (ExtensionTower.value C b)).symm

/-- `ExtensionTower.zero C` is a zero object inside `ExtensionTower.Model C` itself. -/
theorem extensionTower_zero_isZero (C : DGCat k) : IsZero (ExtensionTower.zero C) := by
  have hz : IsZero ((ExtensionTower.inclusion C).obj (ExtensionTower.zero C)) :=
    ExtensionTower.zero_realizes C
  refine ⟨fun Y => ⟨⟨⟨(ExtensionTower.fullyFaithful C).preimage
      (hz.to_ ((ExtensionTower.inclusion C).obj Y))⟩, fun f => ?_⟩⟩,
    fun Y => ⟨⟨⟨(ExtensionTower.fullyFaithful C).preimage
      (hz.from_ ((ExtensionTower.inclusion C).obj Y))⟩, fun f => ?_⟩⟩⟩
  · apply (ExtensionTower.fullyFaithful C).map_injective
    exact hz.eq_of_src _ _
  · apply (ExtensionTower.fullyFaithful C).map_injective
    exact hz.eq_of_tgt _ _

/-- A represented cell is zero in `ExtensionTower.Model C` if and only if every generating object
has acyclic Hom into it. -/
theorem extensionTower_represented_isZero_iff {S : Set C.Obj} (gen : C.Generates S) (a : C.Obj) :
    IsZero (ExtensionTower.represented C a) ↔ ∀ s ∈ S, (C.Hom s a).Acyclic := by
  rw [← represents_zero_iff gen a]
  constructor
  · intro h
    exact (ExtensionTower.zero_realizes C).of_iso
      ((ExtensionTower.inclusion C).mapIso (h.iso (extensionTower_zero_isZero C)))
  · intro h
    have e : (ExtensionTower.inclusion C).obj (ExtensionTower.represented C a) ≅
        (ExtensionTower.inclusion C).obj (ExtensionTower.zero C) :=
      h.iso (ExtensionTower.zero_realizes C)
    exact (extensionTower_zero_isZero C).of_iso ((ExtensionTower.fullyFaithful C).preimageIso e)

/-- Two represented cells are isomorphic in `ExtensionTower.Model C` if and only if the underlying
objects are isomorphic in `DegreeZero C`. -/
theorem extensionTower_represented_iso_iff (a b : DegreeZero C) :
    Nonempty (ExtensionTower.represented C a ≅ ExtensionTower.represented C b) ↔
      Nonempty (a ≅ b) :=
  ⟨fun ⟨e⟩ => ⟨(ExtensionTower.representedFullyFaithful C).preimageIso e⟩,
    fun ⟨e⟩ => ⟨(ExtensionTower.representedFunctor C).mapIso e⟩⟩

/-- Attaching a derived arrow increases the tower stage index by one. -/
theorem extensionTower_attach_stage {a : C.Obj} {b : ExtensionTower.Model C}
    (e : ExtensionTower.represented C a ⟶ b) :
    (ExtensionTower.attach e).1 = b.1 + 1 :=
  rfl

/-- Given geometric representability on a generating set `S` for zero and two-object cones, every
arrow in `ExtensionTower.Model C` admits a localized cone pair with a geometric representative. -/
theorem extensionTower_exists_represented_conePair {S : Set C.Obj} (gen : C.Generates S)
    (empty : ∃ c, ∀ s ∈ S, (C.Hom s c).Acyclic)
    (step : ∀ (a t : C.Obj) (z : ModuleCycle (C.coyoneda t) a),
      let cone := RightModule.cone ((C.coyoneda t).fromCycle a z)
      ∃ c, ∃ u : ModuleCycle cone c, ∀ s ∈ S, ((cone.fromCycle c u).app s).QuasiIso)
    {X Y : ExtensionTower.Model C} (f : X ⟶ Y) :
    ∃ (Z : ExtensionTower.Model C) (g : Y ⟶ Z) (c a : C.Obj)
      (m : C.coyoneda a ⟶ ExtensionTower.value C Y),
      Nonempty (ExtensionTower.represented C c ≅ Z) ∧
      Nonempty (ComposableArrows.mk₂ ((ExtensionTower.inclusion C).map f)
          ((ExtensionTower.inclusion C).map g) ≅
        ComposableArrows.mk₂ (C.rightModuleQuasiIso.Q.map m)
          (C.rightModuleQuasiIso.Q.map (moduleConeInclusion m))) := by
  have reps := ExtensionTower.all_represented gen empty step
  obtain ⟨Z, g, a, m, hpair⟩ := ExtensionTower.exists_conePair reps f
  obtain ⟨c, hc⟩ := reps Z
  exact ⟨Z, g, c, a, m, hc, hpair⟩

/-- Any functor `K : T ⥤ ExtensionTower.Model C` satisfying `ExtensionTower.MatchesAttachments K`
induces a homological functor `K ⋙ ExtensionTower.inclusion C ⋙ derivedCutFiber L n` for every
left dg-module `L` and every perverse cut degree `n : ℤ`. -/
theorem extensionTower_matchesAttachments_isHomological
    {T : Type*} [Category* T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
    [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
    {K : T ⥤ ExtensionTower.Model C} (hK : ExtensionTower.MatchesAttachments K)
    (L : C.LeftModule) (n : ℤ) :
    ((K ⋙ ExtensionTower.inclusion C) ⋙ derivedCutFiber L n).IsHomological :=
  geometricCut_isHomological (ExtensionTower.realizesConePairs hK) L n

/-- Full faithfulness of `ExtensionTower.fullGeometricRealization` gives a cohomology equivalence
for any full geometric subcategory `P : ObjectProperty C.DegreeZero`. -/
def extensionTowerFullGeometricHomEquiv (P : ObjectProperty C.DegreeZero)
    (X Y : P.FullSubcategory) :
    ((P.ι ⋙ ExtensionTower.representedFunctor C).obj X ⟶
      (P.ι ⋙ ExtensionTower.representedFunctor C).obj Y) ≃
      ↥((C.Hom X.obj Y.obj).Hdeg 0 0) :=
  ((ExtensionTower.fullGeometricRealization C P).homEquiv (X := X) (Y := Y)).symm.trans
    (P.fullyFaithfulι.homEquiv (X := X) (Y := Y))

end ExtensionTowerBridge

section ResolutionTowersBridge

open ExoticS4.Gl2 ExoticS4.Gl2.Tangle

/-- Monotonicity of `Cx.FiniteWebCones` with respect to the terminal web predicate. -/
theorem finiteWebCones_mono {A : Type*} [Category.{0} A] [Preadditive A]
    {S S' : A → Prop} (hSS' : ∀ W, S W → S' W) {K : Cx A}
    (hK : Cx.FiniteWebCones S K) : Cx.FiniteWebCones S' K := by
  induction hK with
  | empty K h => exact .empty K h
  | cell W n h => exact .cell W n (hSS' W h)
  | iso e _ ih => exact .iso e ih
  | cone f _ _ ih₁ ih₂ => exact .cone f ih₁ ih₂

/-- Monotonicity of `FoamCat.CircleRemoval` with respect to the terminal web predicate. -/
theorem circleRemoval_mono {R k B : Type} [CommRing R] {P : Pigments R}
    {S S' : FoamCat P k B → Prop} (hSS' : ∀ W, S W → S' W) {W : FoamCat P k B}
    (hW : FoamCat.CircleRemoval S W) : FoamCat.CircleRemoval S' W := by
  induction hW with
  | stop W h => exact .stop W (hSS' W h)
  | circle W _ _ ih₁ ih₂ => exact .circle W ih₁ ih₂

/-- Any finite foam complex `K` whose constituent webs each admit a `CircleRemoval S` belongs to
`Cx.FiniteWebCones S` (generalizing `diagram_mem_finiteWebCones` to arbitrary complexes). -/
theorem finiteWebCones_of_circleRemoval_complex {R k B : Type} [CommRing R] [Invertible (2 : R)]
    [CommRing k] [Algebra k R] {P : Pigments R}
    (S : FoamCat P k B → Prop) (K : Cx (FoamCat P k B))
    (cut : ∀ i, FoamCat.CircleRemoval S (K.X.X i)) :
    Cx.FiniteWebCones S K :=
  Cx.finiteWebCones_of_terms S K fun i => (cut i).single_mem S

/-- Homological shift preserves `Cx.FiniteWebCones S` on any complex whose terms are generated
from `S` by `CircleRemoval`. -/
theorem finiteWebCones_hShift_of_circleRemoval {R k B : Type} [CommRing R] [Invertible (2 : R)]
    [CommRing k] [Algebra k R] {P : Pigments R}
    (S : FoamCat P k B → Prop) (K : Cx (FoamCat P k B))
    (cut : ∀ i, FoamCat.CircleRemoval S (K.X.X i)) (m : ℤ) :
    Cx.FiniteWebCones S (K.hShift m) :=
  Cx.finiteWebCones_of_terms S (K.hShift m) fun i => (cut i).single_mem S

/-- Cones between two crossing diagrams whose vertices admit `CircleRemoval S` remain in
`Cx.FiniteWebCones S`. -/
theorem diagram_cone_mem_finiteWebCones {R k B : Type} [CommRing R] [Invertible (2 : R)]
    [CommRing k] [Algebra k R] {P : Pigments R}
    (S : FoamCat P k B → Prop) {D₁ D₂ : Diagram P k B}
    (cut₁ : ∀ i, FoamCat.CircleRemoval S (D₁.complex.X.X i))
    (cut₂ : ∀ i, FoamCat.CircleRemoval S (D₂.complex.X.X i))
    (f : D₁.complex ⟶ D₂.complex) :
    Cx.FiniteWebCones S (Cx.cone f) :=
  .cone f (FoamCat.diagram_mem_finiteWebCones S D₁ cut₁)
    (FoamCat.diagram_mem_finiteWebCones S D₂ cut₂)

/-- Universal elimination principle for `Cx.FiniteWebCones`: any predicate `Q` on `Cx A` closed
under empty complexes, shifted `S`-cells, chain isomorphisms, and cones contains all of
`Cx.FiniteWebCones S`. -/
theorem finiteWebCones_elim {A : Type*} [Category.{0} A] [Preadditive A]
    {S : A → Prop} {Q : Cx A → Prop}
    (hEmpty : ∀ K : Cx A, IsEmpty K.X.ι → Q K)
    (hCell : ∀ W (n : ℤ), S W → Q (Cx.single W n))
    (hIso : ∀ {K L : Cx A}, (K ≅ L) → Q K → Q L)
    (hCone : ∀ {K L : Cx A} (f : K ⟶ L), Q K → Q L → Q (Cx.cone f))
    {K : Cx A} (hK : Cx.FiniteWebCones S K) : Q K := by
  induction hK with
  | empty K h => exact hEmpty K h
  | cell W n h => exact hCell W n h
  | iso e _ ih => exact hIso e ih
  | cone f _ _ ih₁ ih₂ => exact hCone f ih₁ ih₂

/-- Bridging `ResolutionTowers.FiniteWebCones` into `PerfectLabelTStructure.LabelExtensions`:
any functor `Φ : Cx A ⥤ T` into a pretriangulated category that sends empty complexes to zero,
shifted `S`-webs to shifted labels `(L a)⟦n⟧`, and cones to distinguished triangles carries every
object of `Cx.FiniteWebCones S` into `LabelExtensions L (fun _ => True)`. -/
theorem finiteWebCones_map_mem_labelExtensions {A : Type*} [Category.{0} A] [Preadditive A]
    {T : Type*} [Category* T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
    [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
    {ι : Type*} (L : ι → T) {S : A → Prop} (Φ : Cx A ⥤ T)
    (hEmpty : ∀ K : Cx A, IsEmpty K.X.ι → IsZero (Φ.obj K))
    (hCell : ∀ W (n : ℤ), S W → ∃ a : ι, Nonempty ((L a)⟦n⟧ ≅ Φ.obj (Cx.single W n)))
    (hCone : ∀ {K M : Cx A} (f : K ⟶ M),
      ∃ (t : Triangle T), t ∈ distTriang T ∧
        Nonempty (t.obj₁ ≅ Φ.obj M) ∧ Nonempty (t.obj₂ ≅ Φ.obj (Cx.cone f)) ∧
        Nonempty (t.obj₃ ≅ Φ.obj (K.hShift 1)))
    (hShift : ∀ {K : Cx A}, LabelExtensions L (fun _ => True) (Φ.obj K) →
      LabelExtensions L (fun _ => True) (Φ.obj (K.hShift 1)))
    {K : Cx A} (hK : Cx.FiniteWebCones S K) :
    LabelExtensions L (fun _ => True) (Φ.obj K) := by
  refine finiteWebCones_elim (Q := fun X => LabelExtensions L (fun _ => True) (Φ.obj X))
    (fun X hX => .zero (hEmpty X hX))
    (fun W n hW => ?_)
    (fun e hX => .iso (Φ.mapIso e) hX)
    (fun f hK₁ hK₂ => ?_) hK
  · obtain ⟨a, ⟨e⟩⟩ := hCell W n hW
    exact .iso e (.cell a n trivial)
  · obtain ⟨t, ht, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := hCone f
    have h1 : LabelExtensions L (fun _ => True) t.obj₁ := .iso e₁.symm hK₂
    have h3 : LabelExtensions L (fun _ => True) t.obj₃ := .iso e₃.symm (hShift hK₁)
    exact .iso e₂ (.ext t ht h1 h3)

end ResolutionTowersBridge

section SortLabelTowersAndTruncation

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

local infixr:65 " ⋆ " => ObjectProperty.extensionProduct

omit [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- Monotonicity of `ShiftCell S p` in the allowed-shift predicate `p`. -/
theorem shiftCell_mono {ι : Type*} (S : ι → C) {p q : ℤ → Prop}
    (hpq : ∀ t, p t → q t) : ShiftCell S p ≤ ShiftCell S q := by
  rintro X (hz | ⟨a, t, ht, rfl⟩)
  · exact Or.inl hz
  · exact Or.inr ⟨a, t, hpq t ht, rfl⟩

omit [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- Every zero object belongs to `ShiftCell S p`. -/
theorem shiftCell_of_isZero {ι : Type*} (S : ι → C) (p : ℤ → Prop) {X : C} (hX : IsZero X) :
    ShiftCell S p X :=
  Or.inl hX

omit [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- Every allowed shifted label belongs to `ShiftCell S p`. -/
theorem shiftCell_of_label {ι : Type*} (S : ι → C) {p : ℤ → Prop} (a : ι) {t : ℤ} (ht : p t) :
    ShiftCell S p ((S a)⟦t⟧) :=
  Or.inr ⟨a, t, ht, rfl⟩

omit [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- `ShiftCell S` distributes over disjunction of shift predicates. -/
theorem shiftCell_or_eq_sup {ι : Type*} (S : ι → C) (p q : ℤ → Prop) :
    ShiftCell S (fun t => p t ∨ q t) = ShiftCell S p ⊔ ShiftCell S q := by
  ext X
  constructor
  · rintro (hz | ⟨a, t, hp | hq, rfl⟩)
    · exact Or.inl (Or.inl hz)
    · exact Or.inl (Or.inr ⟨a, t, hp, rfl⟩)
    · exact Or.inr (Or.inr ⟨a, t, hq, rfl⟩)
  · rintro ((hz | ⟨a, t, hp, rfl⟩) | (hz | ⟨a, t, hq, rfl⟩))
    · exact Or.inl hz
    · exact Or.inr ⟨a, t, Or.inl hp, rfl⟩
    · exact Or.inl hz
    · exact Or.inr ⟨a, t, Or.inr hq, rfl⟩

/-- Ordered shifted cells exchange across any cut under the negative-Hom and Schur tests. -/
theorem shiftCell_exchange {ι : Type*} (S : ι → C)
    (neg : ∀ a b (n : ℤ), n < 0 → ∀ f : S a ⟶ (S b)⟦n⟧, f = 0)
    (schur : ∀ a b (f : S a ⟶ S b), f ≠ 0 → IsIso f)
    {p q : ℤ → Prop} (ord : ∀ i j, p i → q j → i < j) :
    ShiftCell S p ⋆ ShiftCell S q ≤ ShiftCell S q ⋆ ShiftCell S p :=
  exchange_cells (fun {_ _} => shiftCell_crossing neg schur ord)

/-- Sorting any finite tower of `ShiftCell S (fun t => p t ∨ q t)` across an ordered cut
`∀ i j, p i → q j → i < j`. -/
theorem sort_shiftCell_at_cut [IsTriangulated C] {ι : Type*} (S : ι → C)
    (neg : ∀ a b (n : ℤ), n < 0 → ∀ f : S a ⟶ (S b)⟦n⟧, f = 0)
    (schur : ∀ a b (f : S a ⟶ S b), f ≠ 0 → IsIso f)
    {p q : ℤ → Prop} (ord : ∀ i j, p i → q j → i < j) (n : ℕ) :
    (ShiftCell S (fun t => p t ∨ q t)).extensionProductIter n ≤
      (ShiftCell S q).extensionProductIter n ⋆ (ShiftCell S p).extensionProductIter n := by
  rw [shiftCell_or_eq_sup]
  exact sort_tower_at_cut (shiftCell_exchange S neg schur ord) n

/-- General double-cut tower sorting: given three classes `P, Z, R` with exchange laws
`(P ⊔ Z) ⋆ R ≤ R ⋆ (P ⊔ Z)` and `P ⋆ Z ≤ Z ⋆ P`, every finite mixed tower `Y` in
`((P ⊔ Z) ⊔ R).extensionProductIter n` splits via two coupled distinguished triangles
`A ⟶ Y ⟶ B ⟶ A⟦1⟧` and `U ⟶ B ⟶ V ⟶ U⟦1⟧` with `A` in `R^n`, `U` in `Z^n`, and `V` in `P^n`. -/
theorem sort_tower_double_cut [IsTriangulated C] {P Z R : ObjectProperty C}
    [P.ContainsZero] [Z.ContainsZero] [R.ContainsZero]
    (move₁ : (P ⊔ Z) ⋆ R ≤ R ⋆ (P ⊔ Z)) (move₂ : P ⋆ Z ≤ Z ⋆ P)
    {n : ℕ} {Y : C} (hY : ((P ⊔ Z) ⊔ R).extensionProductIter n Y) :
    ∃ (A B U V : C) (i : A ⟶ Y) (p : Y ⟶ B) (e : B ⟶ A⟦(1 : ℤ)⟧)
      (j : U ⟶ B) (q : B ⟶ V) (d : V ⟶ U⟦(1 : ℤ)⟧),
      Triangle.mk i p e ∈ distTriang C ∧ Triangle.mk j q d ∈ distTriang C ∧
      R.extensionProductIter n A ∧ Z.extensionProductIter n U ∧ P.extensionProductIter n V := by
  obtain ⟨W, hW, hw⟩ := P.exists_prop_of_containsZero
  have : (P ⊔ Z).ContainsZero := ⟨⟨W, hW, Or.inl hw⟩⟩
  obtain ⟨A, B, i, p, e, ht, hA, hB⟩ := sort_tower_at_cut move₁ n Y hY
  obtain ⟨U, V, j, q, d, hs, hU, hV⟩ := sort_tower_at_cut move₂ n B hB
  exact ⟨A, B, U, V, i, p, e, j, q, d, ht, hs, hA, hU, hV⟩

/-- Double-cut sorting for shifted labels around an arbitrary integer degree `m : ℤ`: every
finite tower of shifted labels splits cleanly into shifts `> m`, `= m`, and `< m`. -/
theorem sort_shiftCell_double_cut [IsTriangulated C] {ι : Type*} (S : ι → C)
    (neg : ∀ a b (n : ℤ), n < 0 → ∀ f : S a ⟶ (S b)⟦n⟧, f = 0)
    (schur : ∀ a b (f : S a ⟶ S b), f ≠ 0 → IsIso f)
    (m : ℤ) {n : ℕ} {Y : C} (hY : (ShiftCell S (fun _ => True)).extensionProductIter n Y) :
    ∃ (A B U V : C) (i : A ⟶ Y) (p : Y ⟶ B) (e : B ⟶ A⟦(1 : ℤ)⟧)
      (j : U ⟶ B) (q : B ⟶ V) (d : V ⟶ U⟦(1 : ℤ)⟧),
      Triangle.mk i p e ∈ distTriang C ∧ Triangle.mk j q d ∈ distTriang C ∧
      (ShiftCell S (m < ·)).extensionProductIter n A ∧
      (ShiftCell S (· = m)).extensionProductIter n U ∧
      (ShiftCell S (· < m)).extensionProductIter n V := by
  let P := ShiftCell S (· < m)
  let Z := ShiftCell S (· = m)
  let R := ShiftCell S (m < ·)
  have hincl : ShiftCell S (fun _ => True) ≤ (P ⊔ Z) ⊔ R := by
    rintro _ (hz | ⟨a, t, _, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl hz))
    · rcases lt_trichotomy t m with h | h | h
      · exact Or.inl (Or.inl (Or.inr ⟨a, t, h, rfl⟩))
      · exact Or.inl (Or.inr (Or.inr ⟨a, t, h, rfl⟩))
      · exact Or.inr (Or.inr ⟨a, t, h, rfl⟩)
  obtain ⟨W, hW, hw⟩ := P.exists_prop_of_containsZero
  have : (P ⊔ Z).ContainsZero := ⟨⟨W, hW, Or.inl hw⟩⟩
  have move₁ : (P ⊔ Z) ⋆ R ≤ R ⋆ (P ⊔ Z) := exchange_cells fun {_ _} hA hB e => by
    rcases hA with h | h
    · exact shiftCell_crossing neg schur (p := (· < m)) (q := (m < ·))
        (fun _ _ => lt_trans) h hB e
    · exact shiftCell_crossing neg schur (p := (· = m)) (q := (m < ·))
        (fun _ _ he hm => he ▸ hm) h hB e
  have move₂ : P ⋆ Z ≤ Z ⋆ P :=
    shiftCell_exchange S neg schur (p := (· < m)) (q := (· = m)) (fun _ _ h he => he ▸ h)
  exact sort_tower_double_cut move₁ move₂ (monotone_extensionProductIter hincl n Y hY)

/-- Public uniqueness of lifts along the lower map of an orthogonal distinguished triangle. -/
theorem truncation_lift_unique {L W H X : C} {i : L ⟶ W} {p : W ⟶ H} {e : H ⟶ L⟦(1 : ℤ)⟧}
    (ht : Triangle.mk i p e ∈ distTriang C)
    (orthNext : ∀ f : X⟦(1 : ℤ)⟧ ⟶ H, f = 0)
    (a b : X ⟶ L) (eqn : a ≫ i = b ≫ i) : a = b := by
  have hz : (a - b) ≫ i = 0 := by simp [Preadditive.sub_comp, eqn]
  have hs := congrArg ((shiftFunctor C (1 : ℤ)).map) hz
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₁ _ ht ((a - b)⟦(1 : ℤ)⟧') (by simpa using hs)
  exact sub_eq_zero.mp ((shiftFunctor C (1 : ℤ)).map_injective (by simpa [orthNext g] using hg))

/-- Existence and uniqueness of a lift along the lower map of an orthogonal distinguished triangle
from any object orthogonal to `H` in degrees `0` and `1`. -/
theorem truncation_existsUnique_lift {L W H X : C} {i : L ⟶ W} {p : W ⟶ H} {e : H ⟶ L⟦(1 : ℤ)⟧}
    (ht : Triangle.mk i p e ∈ distTriang C)
    (orth : ∀ f : X ⟶ H, f = 0) (orthNext : ∀ f : X⟦(1 : ℤ)⟧ ⟶ H, f = 0)
    (g : X ⟶ W) : ∃! u : X ⟶ L, u ≫ i = g := by
  obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₂ _ ht g (orth (g ≫ p))
  exact ⟨u, hu.symm, fun v hv => truncation_lift_unique ht orthNext v u (hv.trans hu)⟩

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- Orthogonality descends automatically to retracts of the endpoints of a truncation triangle. -/
theorem retract_preserves_orthogonality {L L' H H' : C}
    (rL : Retract L' L) (rH : Retract H' H)
    (orth : ∀ f : L ⟶ H, f = 0) (orthNext : ∀ f : L⟦(1 : ℤ)⟧ ⟶ H, f = 0) :
    (∀ f : L' ⟶ H', f = 0) ∧ (∀ f : L'⟦(1 : ℤ)⟧ ⟶ H', f = 0) := by
  refine ⟨fun f => ?_, fun f => ?_⟩
  · have h := orth (rL.r ≫ f ≫ rH.i)
    simpa [Category.assoc, rL.retract, rH.retract] using congrArg (fun g => rL.i ≫ g ≫ rH.r) h
  · let rLs := rL.map (shiftFunctor C (1 : ℤ))
    have h := orthNext (rLs.r ≫ f ≫ rH.i)
    have h1 := congrArg (fun g => rLs.i ≫ g ≫ rH.r) h
    simpa only [Category.assoc, comp_zero, zero_comp, rH.retract, Category.comp_id,
      reassoc_of% rLs.retract] using h1

/-- Enhanced `retract_truncation` simultaneously certifying that the descended truncation triangle
inherits orthogonality in degrees `0` and `1` on the summands `L'` and `H'`. -/
theorem retract_truncation_orthogonal [IsIdempotentComplete C] {L W H X : C}
    {i : L ⟶ W} {p : W ⟶ H} {e : H ⟶ L⟦(1 : ℤ)⟧}
    (ht : Triangle.mk i p e ∈ distTriang C) (r : Retract X W)
    (orth : ∀ f : L ⟶ H, f = 0) (orthNext : ∀ f : L⟦(1 : ℤ)⟧ ⟶ H, f = 0) :
    ∃ (L' H' : C) (_ : Retract L' L) (_ : Retract H' H)
      (j : L' ⟶ X) (q : X ⟶ H') (d : H' ⟶ L'⟦(1 : ℤ)⟧),
      Triangle.mk j q d ∈ distTriang C ∧
      (∀ f : L' ⟶ H', f = 0) ∧ (∀ f : L'⟦(1 : ℤ)⟧ ⟶ H', f = 0) := by
  obtain ⟨L', H', rL, rH, j, q, d, hd⟩ := retract_truncation ht r orth orthNext
  obtain ⟨h0, h1⟩ := retract_preserves_orthogonality rL rH orth orthNext
  exact ⟨L', H', rL, rH, j, q, d, hd, h0, h1⟩

omit [HasZeroObject C] [Pretriangulated C] in
/-- Helper: negative-Hom orthogonality between individual shifted labels `(S a)⟦i⟧ ⟶ (S b)⟦j⟧`
for `j < i`. -/
theorem shiftedLabel_orthogonal {ι : Type*} {S : ι → C}
    (neg : ∀ a b (n : ℤ), n < 0 → ∀ f : S a ⟶ (S b)⟦n⟧, f = 0)
    (a b : ι) {i j : ℤ} (lt : j < i) (f : (S a)⟦i⟧ ⟶ (S b)⟦j⟧) : f = 0 := by
  let F := shiftFunctor C (-i)
  let u := (shiftFunctorCompIsoId C i (-i) (add_neg_cancel i)).app (S a)
  let v := ((shiftFunctorAdd C j (-i)).app (S b)).symm
  have h := neg a b (j + -i) (by omega) (u.inv ≫ F.map f ≫ v.hom)
  exact F.map_injective (by simpa using congrArg (fun g => u.hom ≫ g ≫ v.inv) h)

/-- Helper: negative-Hom orthogonality from an iterated tower of `ShiftCell S p` into a single
cell in `ShiftCell S q`. -/
private theorem shiftCell_tower_orthogonal_cell {ι : Type*} {S : ι → C}
    (neg : ∀ a b (n : ℤ), n < 0 → ∀ f : S a ⟶ (S b)⟦n⟧, f = 0)
    {p q : ℤ → Prop} (ord : ∀ i j, p i → q j → j < i)
    {m : ℕ} {X Y : C} (hX : (ShiftCell S p).extensionProductIter m X) (hY : ShiftCell S q Y)
    (f : X ⟶ Y) : f = 0 := by
  rcases hY with hz | ⟨b, j, hj, rfl⟩
  · exact hz.eq_of_tgt _ _
  · induction m generalizing X with
    | zero =>
      rcases hX with hz | ⟨a, i, hi, rfl⟩
      · exact hz.eq_of_src _ _
      · exact shiftedLabel_orthogonal neg a b (ord i j hi hj) f
    | succ m ihX =>
      rw [extensionProductIter_succ] at hX
      obtain ⟨A, B, i, p', e, ht, hA, hB⟩ := hX
      have hAf : i ≫ f = 0 := by
        rcases hA with hz | ⟨a, r, hr, rfl⟩
        · exact hz.eq_of_src _ _
        · exact shiftedLabel_orthogonal neg a b (ord r j hr hj) _
      obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ ht f hAf
      simpa [ihX hB g] using hg

/-- Helper: negative-Hom orthogonality extends across iterated extension products of shifted cells
whenever all shifts in the domain strictly exceed all shifts in the codomain. -/
theorem shiftCell_tower_orthogonal {ι : Type*} {S : ι → C}
    (neg : ∀ a b (n : ℤ), n < 0 → ∀ f : S a ⟶ (S b)⟦n⟧, f = 0)
    {p q : ℤ → Prop} (ord : ∀ i j, p i → q j → j < i)
    {m n : ℕ} {X Y : C}
    (hX : (ShiftCell S p).extensionProductIter m X)
    (hY : (ShiftCell S q).extensionProductIter n Y)
    (f : X ⟶ Y) : f = 0 := by
  induction n generalizing Y with
  | zero => exact shiftCell_tower_orthogonal_cell neg ord hX hY f
  | succ n ihY =>
    rw [extensionProductIter_succ] at hY
    obtain ⟨A, B, i, p', e, ht, hA, hB⟩ := hY
    have hfB : f ≫ p' = 0 := ihY hB (f ≫ p')
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ ht f hfB
    have hg0 : g = 0 := shiftCell_tower_orthogonal_cell neg ord hX hA g
    simpa [hg0] using hg

/-- Shifted-by-one orthogonality between iterated towers of shifted cells. -/
theorem shiftCell_tower_shift_orthogonal {ι : Type*} {S : ι → C}
    (neg : ∀ a b (n : ℤ), n < 0 → ∀ f : S a ⟶ (S b)⟦n⟧, f = 0)
    {p q : ℤ → Prop} (ord : ∀ i j, p i → q j → j < i + 1)
    {m n : ℕ} {X Y : C}
    (hX : (ShiftCell S p).extensionProductIter m X)
    (hY : (ShiftCell S q).extensionProductIter n Y)
    (f : X⟦(1 : ℤ)⟧ ⟶ Y) : f = 0 := by
  induction m generalizing X with
  | zero =>
    rcases hX with hz | ⟨a, i, hi, rfl⟩
    · exact ((shiftFunctor C (1 : ℤ)).map_isZero hz).eq_of_src _ _
    · let e := (shiftFunctorAdd C i 1).app (S a)
      have h0 : e.hom ≫ f = 0 :=
        shiftCell_tower_orthogonal neg (p := fun t => t = i + 1) (q := q)
          (fun _ j ht hj => ht ▸ ord i j hi hj) (m := 0) (Or.inr ⟨a, i + 1, rfl, rfl⟩) hY
          (e.hom ≫ f)
      exact (cancel_epi e.hom).1 (h0.trans comp_zero.symm)
  | succ m ih =>
    rw [extensionProductIter_succ] at hX
    obtain ⟨A, B, i, p', e, ht, hA, hB⟩ := hX
    have hts := Triangle.shift_distinguished _ ht (1 : ℤ)
    have hAf : (Triangle.mk i p' e⟦(1 : ℤ)⟧).mor₁ ≫ f = 0 := by
      rcases hA with hz | ⟨a, r, hr, rfl⟩
      · exact ((shiftFunctor C (1 : ℤ)).map_isZero hz).eq_of_src _ _
      · let u := (shiftFunctorAdd C r 1).app (S a)
        have h0 : u.hom ≫ ((Triangle.mk i p' e⟦(1 : ℤ)⟧).mor₁ ≫ f) = 0 :=
          shiftCell_tower_orthogonal neg (p := fun t => t = r + 1) (q := q)
            (fun _ j ht hj => ht ▸ ord r j hr hj) (m := 0) (Or.inr ⟨a, r + 1, rfl, rfl⟩) hY
            (u.hom ≫ ((Triangle.mk i p' e⟦(1 : ℤ)⟧).mor₁ ≫ f))
        exact (cancel_epi u.hom).1 (h0.trans comp_zero.symm)
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ hts f hAf
    simpa [ih hB g] using hg

/-- Direct bridge combining `SortLabelTowers` and `TruncationRetract` at an arbitrary integer cut
`m : ℤ`: any retract `X` of a finite shifted-label tower admits an orthogonal truncation triangle
`L' ⟶ X ⟶ H' ⟶ L'⟦1⟧` where `L'` is a retract of a `(m ≤ ·)` tower and `H'` is a retract of a
`(· < m)` tower. -/
theorem retract_truncation_at_shiftCell_cut [IsTriangulated C] [IsIdempotentComplete C]
    {ι : Type*} (S : ι → C)
    (neg : ∀ a b (n : ℤ), n < 0 → ∀ f : S a ⟶ (S b)⟦n⟧, f = 0)
    (schur : ∀ a b (f : S a ⟶ S b), f ≠ 0 → IsIso f)
    (m : ℤ) {n : ℕ} {W X : C}
    (hW : (ShiftCell S (fun _ => True)).extensionProductIter n W) (r : Retract X W) :
    ∃ (L L' H H' : C) (_ : Retract L' L) (_ : Retract H' H)
      (j : L' ⟶ X) (q : X ⟶ H') (d : H' ⟶ L'⟦(1 : ℤ)⟧),
      (ShiftCell S (m ≤ ·)).extensionProductIter n L ∧
      (ShiftCell S (· < m)).extensionProductIter n H ∧
      Triangle.mk j q d ∈ distTriang C ∧
      (∀ f : L' ⟶ H', f = 0) ∧ (∀ f : L'⟦(1 : ℤ)⟧ ⟶ H', f = 0) := by
  let P := ShiftCell S (· < m)
  let Q := ShiftCell S (m ≤ ·)
  have hincl : ShiftCell S (fun _ => True) ≤ ShiftCell S (fun t => t < m ∨ m ≤ t) :=
    shiftCell_mono S (fun t _ => lt_or_ge t m)
  obtain ⟨L, H, i, p, e, ht, hL, hH⟩ :=
    sort_shiftCell_at_cut S neg schur (p := (· < m)) (q := (m ≤ ·))
      (fun i j hi hj => lt_of_lt_of_le hi hj) n W (monotone_extensionProductIter hincl n W hW)
  have orth0 : ∀ f : L ⟶ H, f = 0 :=
    shiftCell_tower_orthogonal neg (fun i j hi hj => lt_of_lt_of_le hj hi) hL hH
  have orth1 : ∀ f : L⟦(1 : ℤ)⟧ ⟶ H, f = 0 :=
    shiftCell_tower_shift_orthogonal neg (fun i j hi hj => by omega) hL hH
  obtain ⟨L', H', rL, rH, j, q, d, hd, h0, h1⟩ := retract_truncation_orthogonal ht r orth0 orth1
  exact ⟨L, L', H, H', rL, rH, j, q, d, hL, hH, hd, h0, h1⟩

/-- Bundled Section 2 package unifying `ExtensionTower`, `SortLabelTowers`, and
`TruncationRetract` for a label family `S : ι → C` in a triangulated idempotent-complete
category. -/
structure TowerSortingTruncationPackage [IsTriangulated C] [IsIdempotentComplete C]
    {ι : Type*} (S : ι → C) where
  /-- Negative-Hom vanishing on labels. -/
  neg : ∀ a b (n : ℤ), n < 0 → ∀ f : S a ⟶ (S b)⟦n⟧, f = 0
  /-- Degree-zero Schur property on labels. -/
  schur : ∀ a b (f : S a ⟶ S b), f ≠ 0 → IsIso f
  /-- Double-cut sorting at every integer degree `m`. -/
  doubleCut : ∀ (m : ℤ) {n : ℕ} {Y : C},
    (ShiftCell S (fun _ => True)).extensionProductIter n Y →
    ∃ (A B U V : C) (i : A ⟶ Y) (p : Y ⟶ B) (e : B ⟶ A⟦(1 : ℤ)⟧)
      (j : U ⟶ B) (q : B ⟶ V) (d : V ⟶ U⟦(1 : ℤ)⟧),
      Triangle.mk i p e ∈ distTriang C ∧ Triangle.mk j q d ∈ distTriang C ∧
      (ShiftCell S (m < ·)).extensionProductIter n A ∧
      (ShiftCell S (· = m)).extensionProductIter n U ∧
      (ShiftCell S (· < m)).extensionProductIter n V
  /-- Orthogonal retract truncation at every integer cut `m`. -/
  retractCut : ∀ (m : ℤ) {n : ℕ} {W X : C},
    (ShiftCell S (fun _ => True)).extensionProductIter n W → Retract X W →
    ∃ (L L' H H' : C) (_ : Retract L' L) (_ : Retract H' H)
      (j : L' ⟶ X) (q : X ⟶ H') (d : H' ⟶ L'⟦(1 : ℤ)⟧),
      (ShiftCell S (m ≤ ·)).extensionProductIter n L ∧
      (ShiftCell S (· < m)).extensionProductIter n H ∧
      Triangle.mk j q d ∈ distTriang C ∧
      (∀ f : L' ⟶ H', f = 0) ∧ (∀ f : L'⟦(1 : ℤ)⟧ ⟶ H', f = 0)

/-- Construct the Section 2 tower-sorting & retract-truncation package from the negative-Hom and
Schur tests. -/
theorem towerSortingTruncationPackage [IsTriangulated C] [IsIdempotentComplete C]
    {ι : Type*} (S : ι → C)
    (neg : ∀ a b (n : ℤ), n < 0 → ∀ f : S a ⟶ (S b)⟦n⟧, f = 0)
    (schur : ∀ a b (f : S a ⟶ S b), f ≠ 0 → IsIso f) :
    TowerSortingTruncationPackage S where
  neg := neg
  schur := schur
  doubleCut m _ _ hY := sort_shiftCell_double_cut S neg schur m hY
  retractCut m _ _ _ hW r := retract_truncation_at_shiftCell_cut S neg schur m hW r

end SortLabelTowersAndTruncation

end TowersSortingAndTruncation

/-! ## Section 3: Perfect-Label t-Structure & Heart of Perfect Towers -/

section PerfectTStructureAndHeart

section LabelExtensionsAndTStructure

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {ι : Type*} {S : ι → C}

/-- Monotonicity of `LabelExtensions S p` in the shift predicate `p`. -/
theorem labelExtensions_mono {p q : ℤ → Prop} (pq : ∀ n, p n → q n) {X : C}
    (h : LabelExtensions S p X) : LabelExtensions S q X := by
  induction h with
  | zero hz => exact .zero hz
  | cell a n hn => exact .cell a n (pq n hn)
  | iso e _ ih => exact .iso e ih
  | ext T hT _ _ ih₁ ih₃ => exact .ext T hT ih₁ ih₃

/-- Shifting a `LabelExtensions S p` object by `m : ℤ` yields a `LabelExtensions S q` object
whenever `∀ n, p n → q (n + m)`. -/
theorem labelExtensions_shift {p q : ℤ → Prop} (m : ℤ) (pq : ∀ n, p n → q (n + m))
    {X : C} (h : LabelExtensions S p X) : LabelExtensions S q (X⟦m⟧) := by
  induction h with
  | zero hz => exact .zero ((shiftFunctor C m).map_isZero hz)
  | cell a n hn => exact .iso ((shiftFunctorAdd C n m).app (S a)) (.cell a _ (pq n hn))
  | iso e _ ih => exact .iso ((shiftFunctor C m).mapIso e) ih
  | ext T hT _ _ ih₁ ih₃ =>
    exact .ext ((Triangle.shiftFunctor C m).obj T) (Triangle.shift_distinguished T hT m) ih₁ ih₃

/-- Every iterated `ShiftCell S p` tower lies in `LabelExtensions S p`. -/
theorem labelExtensions_of_tower {p : ℤ → Prop} {X : C} {n : ℕ}
    (h : (ShiftCell S p).extensionProductIter n X) : LabelExtensions S p X := by
  induction n generalizing X with
  | zero => exact h.elim LabelExtensions.zero fun ⟨a, t, ht, e⟩ => e ▸ .cell a t ht
  | succ n ih =>
    rw [extensionProductIter_succ] at h
    obtain ⟨_, _, i, j, e, ht, ha, hb⟩ := h
    exact .ext (.mk i j e) ht
      (ha.elim LabelExtensions.zero fun ⟨a, t, ht, eqn⟩ => eqn ▸ .cell a t ht) (ih hb)

/-- Every `LabelExtensions S p` object in a triangulated category is an iterated extension
product of `ShiftCell S p`. -/
theorem tower_of_labelExtensions [IsTriangulated C] {p : ℤ → Prop} {X : C}
    (h : LabelExtensions S p X) : ∃ n, (ShiftCell S p).extensionProductIter n X := by
  let P := ShiftCell S p
  induction h with
  | zero hz => exact ⟨0, Or.inl hz⟩
  | cell a t ht => exact ⟨0, Or.inr ⟨a, t, ht, rfl⟩⟩
  | iso e _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ?_⟩
    rw [extensionProductIter_succ]
    exact (P.extensionProduct (P.extensionProductIter n)).prop_of_iso e
      (le_extensionProduct_right P _ hn)
  | ext T ht _ _ ih₁ ih₃ =>
    obtain ⟨n, hn⟩ := ih₁
    obtain ⟨m, hm⟩ := ih₃
    refine ⟨(n + 1) + m, ?_⟩
    rw [extensionProductIter_add _ (n' := n) rfl]
    exact ⟨_, _, T.mor₁, T.mor₂, T.mor₃, ht, hn, hm⟩

/-- Exact equivalence between `LabelExtensions S p` and finite `ShiftCell S p` towers in any
triangulated category. -/
theorem labelExtensions_iff_exists_tower [IsTriangulated C] {p : ℤ → Prop} {X : C} :
    LabelExtensions S p X ↔ ∃ n, (ShiftCell S p).extensionProductIter n X :=
  ⟨tower_of_labelExtensions, fun ⟨_, hn⟩ => labelExtensions_of_tower hn⟩

/-- Retract closure of `LabelExtensions S p` coincides with existence of a retract from an
iterated `ShiftCell S p` tower. -/
theorem retractClosure_labelExtensions_iff [IsTriangulated C] {p : ℤ → Prop} {X : C} :
    ObjectProperty.retractClosure (LabelExtensions S p) X ↔
      ∃ n, ((ShiftCell S p).extensionProductIter n).retractClosure X := by
  constructor
  · rintro ⟨Y, hY, r⟩
    obtain ⟨n, hn⟩ := tower_of_labelExtensions hY
    exact ⟨n, Y, hn, r⟩
  · rintro ⟨n, Y, hY, r⟩
    exact ⟨Y, labelExtensions_of_tower hY, r⟩

/-- Public orthogonality for `LabelExtensions`: negative-Hom vanishing implies every morphism from
a `LabelExtensions S p` object to a `LabelExtensions S q` object vanishes whenever all `p`-shifts
strictly exceed all `q`-shifts. -/
theorem labelExtensions_orthogonal
    (neg : ∀ a b (n : ℤ), n < 0 → ∀ f : S a ⟶ (S b)⟦n⟧, f = 0)
    {p q : ℤ → Prop} {X Y : C} (hx : LabelExtensions S p X) (hy : LabelExtensions S q Y)
    (order : ∀ i j, p i → q j → j < i) (f : X ⟶ Y) : f = 0 := by
  have fromExt : ∀ {U V : C}, LabelExtensions S p U →
      (∀ a i, p i → ∀ g : (S a)⟦i⟧ ⟶ V, g = 0) → ∀ g : U ⟶ V, g = 0 := by
    intro U V hU hv g
    induction hU with
    | zero hz => exact hz.eq_of_src _ _
    | cell a i hi => exact hv a i hi g
    | iso e _ ih => exact (cancel_epi e.hom).1 ((ih _).trans comp_zero.symm)
    | ext T ht _ _ ih₁ ih₃ =>
      obtain ⟨u, hu⟩ := T.yoneda_exact₂ ht g (ih₁ _)
      simpa [ih₃ u] using hu
  induction hy with
  | zero hz => exact hz.eq_of_tgt _ _
  | cell b j hj =>
    exact fromExt hx (fun a i hi => shiftedLabel_orthogonal neg a b (order i j hi hj)) f
  | iso e _ ih => exact (cancel_mono e.inv).1 ((ih _).trans zero_comp.symm)
  | ext T ht _ _ ih₁ ih₃ =>
    obtain ⟨u, hu⟩ := T.coyoneda_exact₂ ht f (ih₃ _)
    simpa [ih₁ u] using hu

/-- Every unconstrained `LabelExtensions S (fun _ => True)` object lies within finite lower and
upper cohomological shift bounds. -/
theorem labelExtensions_bounds {X : C} (h : LabelExtensions S (fun _ => True) X) :
    ∃ l u : ℤ, LabelExtensions S (fun t => l ≤ t) X ∧ LabelExtensions S (fun t => t ≤ u) X := by
  induction h with
  | zero hz => exact ⟨0, 0, .zero hz, .zero hz⟩
  | cell a n _ => exact ⟨n, n, .cell a n le_rfl, .cell a n le_rfl⟩
  | iso e _ ih =>
    obtain ⟨l, u, hl, hu⟩ := ih
    exact ⟨l, u, .iso e hl, .iso e hu⟩
  | ext T ht _ _ ih₁ ih₃ =>
    obtain ⟨l, u, hl, hu⟩ := ih₁
    obtain ⟨l', u', hl', hu'⟩ := ih₃
    exact ⟨min l l', max u u',
      .ext T ht (labelExtensions_mono (fun _ => le_trans (min_le_left ..)) hl)
        (labelExtensions_mono (fun _ => le_trans (min_le_right ..)) hl'),
      .ext T ht (labelExtensions_mono (fun _ h => h.trans (le_max_left ..)) hu)
        (labelExtensions_mono (fun _ h => h.trans (le_max_right ..)) hu')⟩

variable (S)
  (neg : ∀ a b (n : ℤ), n < 0 → ∀ f : S a ⟶ (S b)⟦n⟧, f = 0)
  (schur : ∀ a b (f : S a ⟶ S b), f ≠ 0 → IsIso f)
  [IsTriangulated C] [IsIdempotentComplete C] (gen : PerfectLabelGeneration S)

/-- The heart of `perfectLabelTStructure` consists precisely of retracts of finite zero-shift
`ShiftCell S (· = 0)` extension towers. -/
theorem perfectLabelTStructure_heart_iff_tower_retract (X : C) :
    (perfectLabelTStructure S neg schur gen).heart X ↔
      ∃ n, ((ShiftCell S (· = 0)).extensionProductIter n).retractClosure X := by
  rw [perfectLabelTStructure_heart, retractClosure_labelExtensions_iff]

/-- Every shifted label `(S a)⟦t⟧` lies in `le (-t)` of `perfectLabelTStructure`. -/
theorem perfectLabelTStructure_le_shiftLabel (a : ι) (t : ℤ) :
    (perfectLabelTStructure S neg schur gen).le (-t) ((S a)⟦t⟧) :=
  (perfectLabelTStructure S neg schur gen).le_shift 0 t (-t) (by omega) (S a)
    (perfectLabelTStructure_label S neg schur gen a).1

/-- Every shifted label `(S a)⟦t⟧` lies in `ge (-t)` of `perfectLabelTStructure`. -/
theorem perfectLabelTStructure_ge_shiftLabel (a : ι) (t : ℤ) :
    (perfectLabelTStructure S neg schur gen).ge (-t) ((S a)⟦t⟧) :=
  (perfectLabelTStructure S neg schur gen).ge_shift 0 t (-t) (by omega) (S a)
    (perfectLabelTStructure_label S neg schur gen a).2

/-- The heart of `perfectLabelTStructure` is closed under extensions in `C`. -/
theorem perfectLabelTStructure_heart_closed_under_ext {T : Triangle C} (ht : T ∈ distTriang C)
    (h₁ : (perfectLabelTStructure S neg schur gen).heart T.obj₁)
    (h₃ : (perfectLabelTStructure S neg schur gen).heart T.obj₃) :
    (perfectLabelTStructure S neg schur gen).heart T.obj₂ := by
  rw [perfectLabelTStructure_heart] at h₁ h₃ ⊢
  obtain ⟨Z, ⟨A, B, i, q, d, hd, ha, hb⟩, r⟩ :=
    extensionProduct_retractClosure_retractClosure_le
      (LabelExtensions S (· = 0)) (LabelExtensions S (· = 0)) T.obj₂
      ⟨_, _, T.mor₁, T.mor₂, T.mor₃, ht, h₁, h₃⟩
  exact ⟨Z, .ext (.mk i q d) hd ha hb, r⟩

/-- Negative-Hom vanishing holds on the entire heart of `perfectLabelTStructure`: for any two
objects `X, Y` in the heart and any `n < 0`, every morphism `X ⟶ Y⟦n⟧` is zero. -/
theorem perfectLabelTStructure_heart_orthogonal_neg {X Y : C}
    (hX : (perfectLabelTStructure S neg schur gen).heart X)
    (hY : (perfectLabelTStructure S neg schur gen).heart Y)
    {n : ℤ} (hn : n < 0) (f : X ⟶ Y⟦n⟧) : f = 0 := by
  rw [perfectLabelTStructure_heart] at hX hY
  obtain ⟨W, hW, ⟨r⟩⟩ := hX
  obtain ⟨Z, hZ, ⟨s⟩⟩ := hY
  have hZs : LabelExtensions S (· = n) (Z⟦n⟧) :=
    labelExtensions_shift n (fun t ht => by omega) hZ
  have h0 : r.r ≫ f ≫ s.i⟦n⟧' = 0 :=
    labelExtensions_orthogonal neg hW hZs (fun i j hi hj => by omega) _
  have h1 := congrArg (fun g => r.i ≫ g ≫ s.r⟦n⟧') h0
  let sn := s.map (shiftFunctor C n)
  simpa only [Category.assoc, comp_zero, zero_comp, reassoc_of% r.retract,
    show s.i⟦n⟧' ≫ s.r⟦n⟧' = 𝟙 (Y⟦n⟧) from sn.retract, Category.comp_id] using h1

/-- Construct the bounded perverse t-structure directly from a classical triangulated generator
`G` lying in the thick triangulated envelope `(ofObj S).triangEnvelope`. -/
def perfectLabelTStructureOfClassical (G : ObjectProperty C)
    (hGen : G.IsClassicalTriangulatedGenerator) (hG : G ≤ (ofObj S).triangEnvelope) :
    TStructure C :=
  perfectLabelTStructure S neg schur (perfectGeneration_of_classical G hGen hG)

/-- Every object is bounded for `perfectLabelTStructureOfClassical`. -/
theorem perfectLabelTStructureOfClassical_bounded (G : ObjectProperty C)
    (hGen : G.IsClassicalTriangulatedGenerator) (hG : G ≤ (ofObj S).triangEnvelope) (X : C) :
    (perfectLabelTStructureOfClassical S neg schur G hGen hG).bounded X :=
  perfectLabelTStructure_bounded S neg schur (perfectGeneration_of_classical G hGen hG) X

/-- Heart identification for `perfectLabelTStructureOfClassical`. -/
theorem perfectLabelTStructureOfClassical_heart (G : ObjectProperty C)
    (hGen : G.IsClassicalTriangulatedGenerator) (hG : G ≤ (ofObj S).triangEnvelope) :
    (perfectLabelTStructureOfClassical S neg schur G hGen hG).heart =
      ObjectProperty.retractClosure (LabelExtensions S (· = 0)) :=
  perfectLabelTStructure_heart S neg schur (perfectGeneration_of_classical G hGen hG)

/-- Every label `S a` belongs to the heart of `perfectLabelTStructureOfClassical`. -/
theorem perfectLabelTStructureOfClassical_label (G : ObjectProperty C)
    (hGen : G.IsClassicalTriangulatedGenerator) (hG : G ≤ (ofObj S).triangEnvelope) (a : ι) :
    (perfectLabelTStructureOfClassical S neg schur G hGen hG).heart (S a) :=
  perfectLabelTStructure_label S neg schur (perfectGeneration_of_classical G hGen hG) a

omit [IsIdempotentComplete C] in
/-- Classical triangulated generation by `G ≤ (ofObj S).triangEnvelope` provides an explicit
finite shifted-label tower retraction for every object `X : C`. -/
theorem exists_tower_retract_of_classical (G : ObjectProperty C)
    (hGen : G.IsClassicalTriangulatedGenerator) (hG : G ≤ (ofObj S).triangEnvelope) (X : C) :
    ∃ Y n, (ShiftCell S (fun _ => True)).extensionProductIter n Y ∧ Nonempty (Retract X Y) := by
  let E : ObjectProperty C := LabelExtensions S (fun _ => True)
  let P := E.retractClosure
  have : P.IsTriangulated :=
    { exists_zero := ⟨0, isZero_zero C, E.le_retractClosure _ (.zero (isZero_zero C))⟩
      isStableUnderShiftBy n := ⟨fun U ⟨Y, hy, ⟨r⟩⟩ =>
        ⟨_, labelExtensions_shift n (fun _ _ => trivial) hy, ⟨r.map _⟩⟩⟩
      ext₂' T ht h₁ h₃ := by
        obtain ⟨Z, ⟨A, B, i, q, d, hd, ha, hb⟩, r⟩ :=
          extensionProduct_retractClosure_retractClosure_le E E T.obj₂
            ⟨_, _, T.mor₁, T.mor₂, T.mor₃, ht, h₁, h₃⟩
        exact P.le_isoClosure _ ⟨Z, .ext (.mk i q d) hd ha hb, r⟩ }
  have labels : ofObj S ≤ P := (ofObj_le_iff ..).2 fun a =>
    E.le_retractClosure _ (.iso ((shiftFunctorZero C ℤ).app (S a)) (.cell a 0 trivial))
  have all : (⊤ : ObjectProperty C) ≤ P :=
    hGen ▸ (G.triangEnvelope_le_iff.mpr (hG.trans ((ofObj S).triangEnvelope_le_iff.mpr labels)))
  obtain ⟨Y, hy, r⟩ := all X trivial
  obtain ⟨n, hn⟩ := tower_of_labelExtensions hy
  exact ⟨Y, n, hn, r⟩

end LabelExtensionsAndTStructure

section HeartOfPerfectTowersBridge

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  {H ι : Type*} [Category* H] [Abelian H] {L : ι → H}

/-- Combining finite shifted-label tower generation with a homological functor `F : C ⥤ H`
admitting a retract section on `H` yields `HasFilteredCovers L` via
`filteredCovers_of_shiftedLabels`. -/
theorem filteredCovers_of_towerGeneration (F : C ⥤ H) [F.IsHomological] (S : ι → C)
    (gen : ∀ X : C,
      ∃ Y n, (ShiftCell S (fun _ => True)).extensionProductIter n Y ∧ Nonempty (Retract X Y))
    (sectionRetract : ∀ X : H, ∃ Y : C, Nonempty (Retract X (F.obj Y)))
    (concentrated : ∀ a (n : ℤ), n ≠ 0 → IsZero (F.obj ((S a)⟦n⟧)))
    (realizes : ∀ a, L a ≅ F.obj (S a))
    (negative : ∀ a b (n : ℤ), n < 0 → ∀ f : S a ⟶ (S b)⟦n⟧, f = 0)
    (schur : ∀ a b (f : S a ⟶ S b), f ≠ 0 → IsIso f) :
    HasFilteredCovers L := by
  refine filteredCovers_of_shiftedLabels F S concentrated realizes negative schur fun X => ?_
  obtain ⟨Y, ⟨r₁⟩⟩ := sectionRetract X
  obtain ⟨W, n, hW, ⟨r₂⟩⟩ := gen Y
  exact ⟨W, n, hW, ⟨r₁.trans (r₂.map F)⟩⟩

/-- Simplicity of all proposed heart labels `L a` from finite shifted-label tower generation,
perverse cohomology concentration, and the Hom tests. -/
theorem simple_label_of_towerGeneration (F : C ⥤ H) [F.IsHomological] (S : ι → C)
    (gen : ∀ X : C,
      ∃ Y n, (ShiftCell S (fun _ => True)).extensionProductIter n Y ∧ Nonempty (Retract X Y))
    (sectionRetract : ∀ X : H, ∃ Y : C, Nonempty (Retract X (F.obj Y)))
    (concentrated : ∀ a (n : ℤ), n ≠ 0 → IsZero (F.obj ((S a)⟦n⟧)))
    (realizes : ∀ a, L a ≅ F.obj (S a))
    (negative : ∀ a b (n : ℤ), n < 0 → ∀ f : S a ⟶ (S b)⟦n⟧, f = 0)
    (schurC : ∀ a b (f : S a ⟶ S b), f ≠ 0 → IsIso f)
    (nonzero : ∀ a, ¬IsZero (L a))
    (schurH : ∀ a b (f : L a ⟶ L b), f ≠ 0 → IsIso f) (a : ι) :
    Simple (L a) :=
  simple_label_of_covers
    (filteredCovers_of_towerGeneration F S gen sectionRetract concentrated realizes
      negative schurC)
    nonzero schurH a

/-- Complete classification of simple objects in `H`: every simple object is isomorphic to one of
the proposed labels `L a`. -/
theorem simple_classified_of_towerGeneration (F : C ⥤ H) [F.IsHomological] (S : ι → C)
    (gen : ∀ X : C,
      ∃ Y n, (ShiftCell S (fun _ => True)).extensionProductIter n Y ∧ Nonempty (Retract X Y))
    (sectionRetract : ∀ X : H, ∃ Y : C, Nonempty (Retract X (F.obj Y)))
    (concentrated : ∀ a (n : ℤ), n ≠ 0 → IsZero (F.obj ((S a)⟦n⟧)))
    (realizes : ∀ a, L a ≅ F.obj (S a))
    (negative : ∀ a b (n : ℤ), n < 0 → ∀ f : S a ⟶ (S b)⟦n⟧, f = 0)
    (schurC : ∀ a b (f : S a ⟶ S b), f ≠ 0 → IsIso f)
    (nonzero : ∀ a, ¬IsZero (L a))
    (schurH : ∀ a b (f : L a ⟶ L b), f ≠ 0 → IsIso f) (X : H) [Simple X] :
    ∃ a, Nonempty (X ≅ L a) :=
  simple_covered_of_covers
    (filteredCovers_of_towerGeneration F S gen sectionRetract concentrated realizes
      negative schurC)
    nonzero schurH X

/-- Finite-length label filtration for every object of the heart `H` from finite shifted-label
tower generation and the Hom tests. -/
theorem labelFiltration_of_towerGeneration (F : C ⥤ H) [F.IsHomological] (S : ι → C)
    (gen : ∀ X : C,
      ∃ Y n, (ShiftCell S (fun _ => True)).extensionProductIter n Y ∧ Nonempty (Retract X Y))
    (sectionRetract : ∀ X : H, ∃ Y : C, Nonempty (Retract X (F.obj Y)))
    (concentrated : ∀ a (n : ℤ), n ≠ 0 → IsZero (F.obj ((S a)⟦n⟧)))
    (realizes : ∀ a, L a ≅ F.obj (S a))
    (negative : ∀ a b (n : ℤ), n < 0 → ∀ f : S a ⟶ (S b)⟦n⟧, f = 0)
    (schurC : ∀ a b (f : S a ⟶ S b), f ≠ 0 → IsIso f)
    (nonzero : ∀ a, ¬IsZero (L a))
    (schurH : ∀ a b (f : L a ⟶ L b), f ≠ 0 → IsIso f) (X : H) :
    LabelFiltration L X :=
  labelFiltration_of_covers
    (filteredCovers_of_towerGeneration F S gen sectionRetract concentrated realizes
      negative schurC)
    nonzero schurH X

section FiberTransferOnHeart

variable [IsIdempotentComplete C] {S : ι → C}
  (neg : ∀ a b (n : ℤ), n < 0 → ∀ f : S a ⟶ (S b)⟦n⟧, f = 0)
  (schur : ∀ a b (f : S a ⟶ S b), f ≠ 0 → IsIso f)
  (gen : PerfectLabelGeneration S)

omit [IsTriangulated C] [IsIdempotentComplete C] in
/-- Helper: concentration on labels `S a` implies concentration on every `ShiftCell S (· = 0)`. -/
private theorem fiberInDegreeZero_shiftCellZero {A : Type*} [Category* A] [Abelian A]
    (G : C ⥤ A) [G.IsHomological] (hS : ∀ a, FiberInDegreeZero G (S a)) :
    ∀ ⦃X : C⦄, ShiftCell S (· = 0) X → FiberInDegreeZero G X := by
  rintro X (hz | ⟨a, t, ht, rfl⟩) n hn
  · exact G.map_isZero ((shiftFunctor C n).map_isZero hz)
  · subst ht
    exact (hS a n hn).of_iso (G.mapIso ((shiftFunctor C n).mapIso ((shiftFunctorZero C ℤ).app _)))

/-- Concentration of a homological fiber `G : C ⥤ A` on the labels `S` transfers to EVERY object
in the heart of `perfectLabelTStructure`. -/
theorem heart_fiberInDegreeZero {A : Type*} [Category* A] [Abelian A]
    (G : C ⥤ A) [G.IsHomological] (hS : ∀ a, FiberInDegreeZero G (S a))
    {X : C} (hX : (perfectLabelTStructure S neg schur gen).heart X) :
    FiberInDegreeZero G X := by
  obtain ⟨m, Y, hY, ⟨r⟩⟩ :=
    (perfectLabelTStructure_heart_iff_tower_retract S neg schur gen X).1 hX
  intro n hn
  let s := r.map (shiftFunctor C n ⋙ G)
  have hi : s.i = 0 :=
    (fiberInDegreeZero_tower G (fiberInDegreeZero_shiftCellZero G hS) hY n hn).eq_of_tgt _ _
  exact (IsZero.iff_id_eq_zero _).2 (s.retract.symm.trans (by rw [hi, zero_comp]))

/-- Every distinguished triangle in `C` whose endpoints lie in the heart of
`perfectLabelTStructure` maps under a concentrated homological fiber `G : C ⥤ A` to a short exact
sequence in `A`. -/
theorem heart_shortExact {A : Type*} [Category* A] [Abelian A]
    (G : C ⥤ A) [G.IsHomological] (hS : ∀ a, FiberInDegreeZero G (S a))
    {T : Triangle C} (ht : T ∈ distTriang C)
    (h₁ : (perfectLabelTStructure S neg schur gen).heart T.obj₁)
    (h₃ : (perfectLabelTStructure S neg schur gen).heart T.obj₃) :
    ((shortComplexOfDistTriangle T ht).map G).ShortExact :=
  fiber_shortExact G ht
    (heart_fiberInDegreeZero neg schur gen G hS h₁)
    (heart_fiberInDegreeZero neg schur gen G hS h₃)

/-- Faithfulness of a concentrated homological fiber `G : C ⥤ A` on degree-zero label morphisms
transfers to faithfulness on the entire heart `(perfectLabelTStructure S neg schur gen).heart`. -/
theorem heart_faithful_fiber {A : Type*} [Category* A] [Abelian A]
    (G : C ⥤ A) [G.IsHomological] (hS : ∀ a, FiberInDegreeZero G (S a))
    (hHom : ∀ a b (f : S a ⟶ S b), G.map f = 0 → f = 0) :
    ((perfectLabelTStructure S neg schur gen).heart.ι ⋙ G).Faithful := by
  have hCellHom : ∀ ⦃X Y : C⦄, ShiftCell S (· = 0) X → ShiftCell S (· = 0) Y →
      ∀ f : X ⟶ Y, G.map f = 0 → f = 0 := by
    rintro X Y (hz | ⟨a, s, hs, rfl⟩) hY f hf
    · exact hz.eq_of_src _ _
    · rcases hY with hz | ⟨b, t, ht, rfl⟩
      · exact hz.eq_of_tgt _ _
      · subst hs; subst ht
        let u := (shiftFunctorZero C ℤ).app (S a)
        let v := (shiftFunctorZero C ℤ).app (S b)
        have h0 : u.inv ≫ f ≫ v.hom = 0 := hHom a b _ (by
          simp only [Functor.map_comp, hf, zero_comp, comp_zero])
        have h1 := congrArg (fun g => u.hom ≫ g ≫ v.inv) h0
        simpa [Category.assoc] using h1
  refine ⟨fun {U V} f g hfg => ?_⟩
  obtain ⟨m, X, hX, ⟨u⟩⟩ :=
    (perfectLabelTStructure_heart_iff_tower_retract S neg schur gen U.obj).1 U.property
  obtain ⟨n, Y, hY, ⟨v⟩⟩ :=
    (perfectLabelTStructure_heart_iff_tower_retract S neg schur gen V.obj).1 V.property
  change G.map f.hom = G.map g.hom at hfg
  have h : u.r ≫ (f.hom - g.hom) ≫ v.i = 0 :=
    detects_tower_map G (fiberInDegreeZero_shiftCellZero G hS) hCellHom hX hY _ (by simp [hfg])
  apply ObjectProperty.hom_ext _
  exact sub_eq_zero.1 (by simpa using u.i ≫= h =≫ v.r)

/-- Finite-dimensionality of a concentrated homological fiber `G : C ⥤ ModuleCat k` on the labels
`S` transfers to every object in the heart of `perfectLabelTStructure`. -/
theorem heart_finiteFiber {k : Type*} [Field k] (G : C ⥤ ModuleCat k) [G.IsHomological]
    (hS : ∀ a, FiberInDegreeZero G (S a)) (hFin : ∀ a, Module.Finite k (G.obj (S a)))
    {X : C} (hX : (perfectLabelTStructure S neg schur gen).heart X) :
    Module.Finite k (G.obj X) := by
  have hCellFin : ∀ ⦃Y : C⦄, ShiftCell S (· = 0) Y → Module.Finite k (G.obj Y) := by
    rintro Y (hz | ⟨a, t, ht, rfl⟩)
    · have hzG : IsZero (G.obj Y) := G.map_isZero hz
      have hsub : Subsingleton (G.obj Y) := by
        refine ⟨fun x y => ?_⟩
        have hid : 𝟙 (G.obj Y) = (0 : G.obj Y ⟶ G.obj Y) := (IsZero.iff_id_eq_zero _).1 hzG
        have hx : x = 0 := by simpa using congrArg (fun f : G.obj Y ⟶ G.obj Y => f x) hid
        have hy : y = 0 := by simpa using congrArg (fun f : G.obj Y ⟶ G.obj Y => f y) hid
        exact hx.trans hy.symm
      exact ⟨⟨∅, Submodule.eq_top_iff'.2 fun x => (Subsingleton.elim x 0).symm ▸ zero_mem _⟩⟩
    · subst ht
      have : Module.Finite k (G.obj ((𝟭 C).obj (S a))) := hFin a
      exact Module.Finite.equiv
        (G.mapIso ((shiftFunctorZero C ℤ).app (S a))).symm.toLinearEquiv
  have tower : ∀ {Y : C} {m : ℕ}, (ShiftCell S (· = 0)).extensionProductIter m Y →
      Module.Finite k (G.obj Y) := by
    intro Y m hY
    induction m generalizing Y with
    | zero => exact hCellFin hY
    | succ m ih =>
      rw [ObjectProperty.extensionProductIter_succ] at hY
      obtain ⟨B, Q, i, p, e, ht, hB, hQ⟩ := hY
      have := hCellFin hB
      have := ih hQ
      exact Module.Finite.of_basis (ModuleCat.Basis.ofShortExact
        (fiber_shortExact G ht (fiberInDegreeZero_shiftCellZero G hS hB)
          (fiberInDegreeZero_tower G (fiberInDegreeZero_shiftCellZero G hS) hQ))
        (Module.Free.chooseBasis k (G.obj B)) (Module.Free.chooseBasis k (G.obj Q)))
  obtain ⟨m, Y, hY, ⟨r⟩⟩ :=
    (perfectLabelTStructure_heart_iff_tower_retract S neg schur gen X).1 hX
  have := tower hY
  exact Module.Finite.of_surjective (G.map r.r).hom
    ((ModuleCat.epi_iff_surjective _).1 (inferInstanceAs (Epi (r.map G).r)))

end FiberTransferOnHeart

end HeartOfPerfectTowersBridge

section AugmentedHeartAndWireCalculus

variable {k : Type} [Field k] {C : DGCat k} {one positive : C.Obj}

/-- Derived Yoneda + `AugmentedHeart` bridge: morphisms between any two objects `X, Y` of an
`AugmentedHeart` correspond bijectively to bidegree-`(0, 0)` cohomology classes between their
representing annular objects. -/
def augmentedHeartHomEquiv (H : AugmentedHeart C one positive) (X Y : H.Obj) :
    (X ⟶ Y) ≃ ↥((C.Hom (H.representable X).1 (H.representable Y).1).Hdeg 0 0) :=
  ((H.inclusionFullyFaithful.homEquiv (X := X) (Y := Y)).trans
    (Iso.homCongr (H.representable X).2 (H.representable Y).2)).trans
    (derivedYonedaEquiv (H.representable X).1 (C.coyoneda (H.representable Y).1)).symm

/-- Endomorphisms of the tensor unit in `AugmentedHeart` are bijective with degree-`(0, 0)`
cohomology of `C.Hom one one`. -/
def augmentedHeartUnitEndEquiv (H : AugmentedHeart C one positive) :
    (𝟙_ H.Obj ⟶ 𝟙_ H.Obj) ≃ ↥((C.Hom one one).Hdeg 0 0) :=
  ((H.inclusionFullyFaithful.homEquiv (X := 𝟙_ H.Obj) (Y := 𝟙_ H.Obj)).trans
    (Iso.homCongr H.unitIso H.unitIso)).trans
    (derivedYonedaEquiv one (C.coyoneda one)).symm

/-- Endomorphisms of the positive core in `AugmentedHeart` are bijective with degree-`(0, 0)`
cohomology of `C.Hom positive positive`. -/
def augmentedHeartCoreEndEquiv (H : AugmentedHeart C one positive) :
    (H.core ⟶ H.core) ≃ ↥((C.Hom positive positive).Hdeg 0 0) :=
  ((H.inclusionFullyFaithful.homEquiv (X := H.core) (Y := H.core)).trans
    (Iso.homCongr H.coreIso H.coreIso)).trans
    (derivedYonedaEquiv positive (C.coyoneda positive)).symm

/-- Morphisms from the tensor unit to the positive core in `AugmentedHeart` are bijective with
degree-`(0, 0)` cohomology of `C.Hom one positive`. -/
def augmentedHeartUnitToCoreEquiv (H : AugmentedHeart C one positive) :
    (𝟙_ H.Obj ⟶ H.core) ≃ ↥((C.Hom one positive).Hdeg 0 0) :=
  ((H.inclusionFullyFaithful.homEquiv (X := 𝟙_ H.Obj) (Y := H.core)).trans
    (Iso.homCongr H.unitIso H.coreIso)).trans
    (derivedYonedaEquiv one (C.coyoneda positive)).symm

/-- The identity tensor automorphism acts trivially on `A ⊗[k] H.fiber.obj a`. -/
theorem augmentedHeart_actOn_one (H : AugmentedHeart C one positive) (A : CommAlgCat k)
    (a : H.Obj) (v : A ⊗[k] H.fiber.obj a) :
    H.actOn A 1 a v = v := by
  simp [AugmentedHeart.actOn]

/-- Fiber action of a product of tensor automorphisms in `Aut (H.fiberAt A)`. -/
theorem augmentedHeart_actOn_mul (H : AugmentedHeart C one positive) (A : CommAlgCat k)
    (g₁ g₂ : Aut (H.fiberAt A)) (a : H.Obj) (v : A ⊗[k] H.fiber.obj a) :
    H.actOn A (g₁ * g₂) a v = H.actOn A g₁ a (H.actOn A g₂ a v) := by
  simp [AugmentedHeart.actOn, Aut.mul_asIso]

/-- Fiber action of the inverse tensor automorphism in `Aut (H.fiberAt A)`. -/
theorem augmentedHeart_actOn_inv (H : AugmentedHeart C one positive) (A : CommAlgCat k)
    (g : Aut (H.fiberAt A)) (a : H.Obj) (v : A ⊗[k] H.fiber.obj a) :
    H.actOn A g⁻¹ a (H.actOn A g a v) = v := by
  rw [← augmentedHeart_actOn_mul, inv_mul_cancel, augmentedHeart_actOn_one]

/-- `H.actOn A g a` is an `A`-linear automorphism of `A ⊗[k] H.fiber.obj a`. -/
def augmentedHeartActOnLinearEquiv (H : AugmentedHeart C one positive) (A : CommAlgCat k)
    (g : Aut (H.fiberAt A)) (a : H.Obj) :
    (A ⊗[k] H.fiber.obj a) ≃ₗ[A] (A ⊗[k] H.fiber.obj a) :=
  let e : (H.fiberAt A).obj a ≃ₗ[A] A ⊗[k] H.fiber.obj a :=
    (ModuleCat.extendScalarsAlgebraMapIso (H.fiber.obj a)).toLinearEquiv
  let α : (H.fiberAt A).obj a ≃ₗ[A] (H.fiberAt A).obj a :=
    LinearEquiv.ofLinearMap (g.asIso.hom.hom.app a).hom (g.asIso.inv.hom.app a).hom
      (LinearMap.ext fun x => by
        have h := congrArg (fun η : H.fiberAt A ⟶ H.fiberAt A => (η.hom.app a) x)
          g.asIso.inv_hom_id
        exact h)
      (LinearMap.ext fun x => by
        have h := congrArg (fun η : H.fiberAt A ⟶ H.fiberAt A => (η.hom.app a) x)
          g.asIso.hom_inv_id
        exact h)
  e.symm.trans (α.trans e)

/-- The `A`-linear equivalence `augmentedHeartActOnLinearEquiv` computes `H.actOn A g a`. -/
theorem augmentedHeartActOnLinearEquiv_apply (H : AugmentedHeart C one positive)
    (A : CommAlgCat k) (g : Aut (H.fiberAt A)) (a : H.Obj) (v : A ⊗[k] H.fiber.obj a) :
    augmentedHeartActOnLinearEquiv H A g a v = H.actOn A g a v :=
  rfl

/-- Every reconstructed group point fixes every unit shift `H.unitShift n`. -/
theorem heartReconstruction_act_fixes_unitShift {H : AugmentedHeart C one positive}
    (W : HeartReconstruction H) (A : CommAlgCat k) (g : W.Pi.obj A) (n : ℤ) :
    (W.act A g).asIso.hom.hom.app (H.unitShift n) = 𝟙 _ :=
  (W.act_range A (W.act A g)).1 ⟨g, rfl⟩ n

/-- Faithfulness of the reconstructed action: `W.act A g = 1 ↔ g = 1`. -/
theorem heartReconstruction_act_eq_one_iff {H : AugmentedHeart C one positive}
    (W : HeartReconstruction H) (A : CommAlgCat k) (g : W.Pi.obj A) :
    W.act A g = 1 ↔ g = 1 :=
  ⟨fun h => W.act_injective A (h.trans (W.act A).map_one.symm),
    fun h => h ▸ (W.act A).map_one⟩

/-- The augmented fiber of the order-`(s + 1)` moving wire has `k`-dimension `2 * (s + 1)`. -/
theorem heartReconstruction_wire_finrank {H : AugmentedHeart C one positive}
    (W : HeartReconstruction H) (s : ℕ) :
    Module.finrank k (H.fiber.obj (W.wire s)) = 2 * (s + 1) := by
  rw [Module.finrank_eq_card_basis (W.wireBasis s), Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

/-- The augmented fiber of the positive core `H.core` is two-dimensional over `k`. -/
theorem heartReconstruction_core_finrank {H : AugmentedHeart C one positive}
    (W : HeartReconstruction H) :
    Module.finrank k (H.fiber.obj H.core) = 2 := by
  have h0 := heartReconstruction_wire_finrank W 0
  have he : H.fiber.obj (W.wire 0) ≃ₗ[k] H.fiber.obj H.core :=
    (H.fiber.mapIso W.residueIso).toLinearEquiv
  rw [← he.finrank_eq, h0]

/-- The moving-wire reduction map `W.reduction s : W.wire (s + 1) ⟶ W.wire s` induces a
surjective linear map on fibers. -/
theorem heartReconstruction_reduction_surjective {H : AugmentedHeart C one positive}
    (W : HeartReconstruction H) (s : ℕ) :
    Function.Surjective (H.fiber.map (W.reduction s)) := by
  have hrange : LinearMap.range (H.fiber.map (W.reduction s)).hom = ⊤ := by
    rw [eq_top_iff, ← (W.wireBasis s).span_eq, Submodule.span_le]
    rintro _ ⟨⟨j, n⟩, rfl⟩
    refine ⟨W.wireBasis (s + 1) (j, ⟨n.val, by omega⟩), ?_⟩
    have hread := W.reduction_read s j ⟨n.val, by omega⟩
    have hlt : n.val < s + 1 := n.isLt
    simpa [hlt] using hread
  exact LinearMap.range_eq_top.1 hrange

/-- Block upper-triangularity of the moving-wire fiber action: for `m < n`, the `(i, m)`-entry
of the action on basis vector `(j, n)` is strictly zero. -/
theorem heartReconstruction_nu_eval_lower_zero {H : AugmentedHeart C one positive}
    (W : HeartReconstruction H) (A : CommAlgCat k) (g : W.Pi.obj A) (s : ℕ)
    (i j : Fin 2) (m n : Fin (s + 1)) (hmn : m.val < n.val) :
    (W.wireBasis s |>.baseChange A).repr
        (H.actOn A (W.act A g) (W.wire s) ((W.wireBasis s |>.baseChange A) (j, n))) (i, m) = 0 := by
  rw [W.nu_eval]
  have hnot : ¬(n.val ≤ m.val) := by omega
  simp [hnot]

/-- The reconstructed upper wire jet `W.upperJet` is strictly nontrivial (`W.upperJet ≠ 1`). -/
theorem heartReconstruction_upperJet_ne_one {H : AugmentedHeart C one positive}
    (W : HeartReconstruction H) : W.upperJet ≠ 1 := by
  intro h
  have heval := W.upperJet_eval
  rw [h, map_one, augmentedHeart_actOn_one, (W.wireBasis 1 |>.baseChange (wireDual k)).repr_self]
    at heval
  have h0 : (0 : DualNumber k) = TrivSqZeroExt.inr (1 : k) := by
    simpa using heval
  have h10 : (0 : k) = 1 := by
    simpa using congrArg TrivSqZeroExt.snd h0
  exact zero_ne_one h10

/-- The fiber tensor automorphism induced by `W.upperJet` is strictly nontrivial. -/
theorem heartReconstruction_upperJet_act_ne_one {H : AugmentedHeart C one positive}
    (W : HeartReconstruction H) : W.act (wireDual k) W.upperJet ≠ 1 :=
  fun h => heartReconstruction_upperJet_ne_one W
    ((heartReconstruction_act_eq_one_iff W (wireDual k) W.upperJet).1 h)

/-- Base-changing the fiber action of `W.upperJet` along `wireResidue k` specializes to the
identity on `k ⊗[k] H.fiber.obj a`. -/
theorem heartReconstruction_upperJet_baseChange_residue {H : AugmentedHeart C one positive}
    (W : HeartReconstruction H) (a : H.Obj) (v : (wireDual k) ⊗[k] H.fiber.obj a) :
    TensorProduct.map (CommAlgCat.Hom.hom (wireResidue k)).toLinearMap LinearMap.id
        (H.actOn (wireDual k) (W.act (wireDual k) W.upperJet) a v) =
      TensorProduct.map (wireResidue k).hom.toLinearMap LinearMap.id v := by
  rw [W.act_baseChange, W.upperJet_reduce, map_one, augmentedHeart_actOn_one]

/-- Bundled Section 3 package unifying `PerfectLabelTStructure`, `HeartOfPerfectTowers`, and
`Heart` (`AugmentedHeart` + `HeartReconstruction`). -/
structure PerfectHeartReconstructionPackage
    {TCat : Type*} [Category* TCat] [Preadditive TCat] [HasZeroObject TCat] [HasShift TCat ℤ]
    [∀ n : ℤ, (shiftFunctor TCat n).Additive] [Pretriangulated TCat]
    [IsTriangulated TCat] [IsIdempotentComplete TCat]
    {ι : Type*} (S : ι → TCat)
    {C : DGCat k} {one positive : C.Obj}
    (H : AugmentedHeart C one positive) (W : HeartReconstruction H) where
  /-- The constructed bounded perverse t-structure on `TCat`. -/
  tStructure : TStructure TCat
  /-- Every object of `TCat` is bounded with respect to `tStructure`. -/
  bounded : ∀ X : TCat, tStructure.bounded X
  /-- The heart equals `ObjectProperty.retractClosure (LabelExtensions S (· = 0))`. -/
  heartEq : tStructure.heart = ObjectProperty.retractClosure (LabelExtensions S (· = 0))
  /-- Every label `S a` belongs to the heart. -/
  labelInHeart : ∀ a : ι, tStructure.heart (S a)
  /-- Negative-Hom vanishing holds on the entire heart. -/
  heartOrthNeg : ∀ {X Y : TCat}, tStructure.heart X → tStructure.heart Y →
    ∀ {n : ℤ}, n < 0 → ∀ f : X ⟶ Y⟦n⟧, f = 0
  /-- Derived-Yoneda identification of heart morphisms with bidegree-`(0, 0)` cohomology. -/
  heartHomEquiv : ∀ X Y : H.Obj,
    (X ⟶ Y) ≃ ↥((C.Hom (H.representable X).1 (H.representable Y).1).Hdeg 0 0)
  /-- Dimension of the positive core fiber is `2`. -/
  coreFinrank : Module.finrank k (H.fiber.obj H.core) = 2
  /-- Dimension of the order-`(s + 1)` moving-wire fiber is `2 * (s + 1)`. -/
  wireFinrank : ∀ s : ℕ, Module.finrank k (H.fiber.obj (W.wire s)) = 2 * (s + 1)
  /-- Surjectivity of every moving-wire reduction on fibers. -/
  reductionSurj : ∀ s : ℕ, Function.Surjective (H.fiber.map (W.reduction s))
  /-- Moving-wire jet detection. -/
  detectsJet : DetectsWireJet W.nu.hom
  /-- Strict nontriviality of `W.upperJet`. -/
  upperJetNeOne : W.upperJet ≠ 1

/-- Construct the Section 3 perfect-label t-structure & augmented-heart reconstruction package. -/
def perfectHeartReconstructionPackage
    {TCat : Type*} [Category* TCat] [Preadditive TCat] [HasZeroObject TCat] [HasShift TCat ℤ]
    [∀ n : ℤ, (shiftFunctor TCat n).Additive] [Pretriangulated TCat]
    [IsTriangulated TCat] [IsIdempotentComplete TCat]
    {ι : Type*} (S : ι → TCat)
    (neg : ∀ a b (n : ℤ), n < 0 → ∀ f : S a ⟶ (S b)⟦n⟧, f = 0)
    (schur : ∀ a b (f : S a ⟶ S b), f ≠ 0 → IsIso f)
    (gen : PerfectLabelGeneration S)
    {C : DGCat k} {one positive : C.Obj}
    {H : AugmentedHeart C one positive} (W : HeartReconstruction H) :
    PerfectHeartReconstructionPackage S H W where
  tStructure := perfectLabelTStructure S neg schur gen
  bounded := perfectLabelTStructure_bounded S neg schur gen
  heartEq := perfectLabelTStructure_heart S neg schur gen
  labelInHeart := perfectLabelTStructure_label S neg schur gen
  heartOrthNeg := fun {_ _} hX hY {_} hn f =>
    perfectLabelTStructure_heart_orthogonal_neg S neg schur gen hX hY hn f
  heartHomEquiv := augmentedHeartHomEquiv H
  coreFinrank := heartReconstruction_core_finrank W
  wireFinrank := heartReconstruction_wire_finrank W
  reductionSurj := heartReconstruction_reduction_surjective W
  detectsJet := W.detectsWireJet
  upperJetNeOne := heartReconstruction_upperJet_ne_one W

end AugmentedHeartAndWireCalculus

end PerfectTStructureAndHeart

/-! ## Section 4: Heart Realization Descent & Bounded Heart Realization -/

section HeartDescentAndBoundedRealization

section VerdierDescentBridge

open CategoryTheory.Localization
open ExoticS4.Annular.HeartRealization

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject E] [HasShift E ℤ] [Preadditive E]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]

omit [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- Under negative-Hom vanishing `∀ a : X⟦1⟧ ⟶ Z', a = 0`, the cofiber comparison morphism
intertwining `g : Y ⟶ Z` with `g' : Y ⟶ Z'` is unique (and an isomorphism). -/
theorem cofiberComparison_unique {X Y Z Z' : E} {f : X ⟶ Y} {g : Y ⟶ Z} {g' : Y ⟶ Z'}
    {h : Z ⟶ X⟦(1 : ℤ)⟧} {h' : Z' ⟶ X⟦(1 : ℤ)⟧}
    (source : Triangle.mk f g h ∈ distTriang E) (target : Triangle.mk f g' h' ∈ distTriang E)
    (v₁ v₂ : Z ⟶ Z') (comm₁ : g ≫ v₁ = g') (comm₂ : g ≫ v₂ = g')
    (negative : ∀ a : X⟦(1 : ℤ)⟧ ⟶ Z', a = 0) :
    v₁ = v₂ ∧ IsIso v₁ ∧ IsIso v₂ := by
  have hz : g ≫ (v₁ - v₂) = 0 := by rw [Preadditive.comp_sub, comm₁, comm₂, sub_self]
  obtain ⟨a, ha⟩ := Triangle.yoneda_exact₃ _ source (v₁ - v₂) hz
  have heq : v₁ = v₂ := sub_eq_zero.mp (ha.trans ((congrArg (h ≫ ·) (negative a)).trans comp_zero))
  exact ⟨heq, cofiberComparison_isIso source target v₁ comm₁ negative,
    cofiberComparison_isIso source target v₂ comm₂ negative⟩

omit [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- Combining `cofiberComparison_isIso` and `totalization_isZero`: if two distinguished triangles
share `f : X ⟶ Y` and a morphism `v : Z ⟶ Z'` matches `g ≫ v = g'` under negative-Hom vanishing,
then any cone `K` of `v` vanishes. -/
theorem totalization_isZero_of_cofiberComparison {X Y Z Z' K : E}
    {f : X ⟶ Y} {g : Y ⟶ Z} {g' : Y ⟶ Z'} {h : Z ⟶ X⟦(1 : ℤ)⟧} {h' : Z' ⟶ X⟦(1 : ℤ)⟧}
    (source : Triangle.mk f g h ∈ distTriang E) (target : Triangle.mk f g' h' ∈ distTriang E)
    (v : Z ⟶ Z') (comm : g ≫ v = g') (negative : ∀ a : X⟦(1 : ℤ)⟧ ⟶ Z', a = 0)
    {p : Z' ⟶ K} {q : K ⟶ Z⟦(1 : ℤ)⟧} (hCone : Triangle.mk v p q ∈ distTriang E) :
    IsZero K :=
  ((Triangle.mk v p q).isZero₃_iff_isIso₁ hCone).2
    (cofiberComparison_isIso source target v comm negative)

/-- If a test predicate `tests : ObjectProperty C` generates `P` (`P ≤ tests.triangEnvelope`) and
a triangulated functor `G : C ⥤ E` kills `tests`, then `G` kills all of `P`. -/
theorem kill_of_generatingTests (P tests : ObjectProperty C) (G : C ⥤ E)
    [G.CommShift ℤ] [G.IsTriangulated]
    (hP : P ≤ tests.triangEnvelope) (killTests : ∀ K, tests K → IsZero (G.obj K)) :
    ∀ K, P K → IsZero (G.obj K) :=
  fun K hK => isZero_of_triangEnvelope G tests killTests (hP K hK)

/-- Descending a triangulated functor `G : C ⥤ E` along a Verdier localization `L : C ⥤ D`
directly from a generating family of acyclic tests `tests` with `P ≤ tests.triangEnvelope`. -/
def descendOfGeneratingTests (P tests : ObjectProperty C) (G : C ⥤ E)
    [G.CommShift ℤ] [G.IsTriangulated] (L : C ⥤ D) [L.IsLocalization P.trW]
    (hP : P ≤ tests.triangEnvelope) (killTests : ∀ K, tests K → IsZero (G.obj K)) :
    D ⥤ E :=
  descend P G L (kill_of_generatingTests P tests G hP killTests)

/-- Factorization isomorphism for `descendOfGeneratingTests`. -/
def descendOfGeneratingTestsIso (P tests : ObjectProperty C) (G : C ⥤ E)
    [G.CommShift ℤ] [G.IsTriangulated] (L : C ⥤ D) [L.IsLocalization P.trW]
    (hP : P ≤ tests.triangEnvelope) (killTests : ∀ K, tests K → IsZero (G.obj K)) :
    L ⋙ descendOfGeneratingTests P tests G L hP killTests ≅ G :=
  descendIso P G L (kill_of_generatingTests P tests G hP killTests)

/-- Uniqueness up to canonical natural isomorphism of `HeartRealization.descend`: any functor
`F : D ⥤ E` equipped with an isomorphism `e : L ⋙ F ≅ G` is canonically naturally isomorphic to
`descend P G L kill`. -/
def descendUniqueIso (P : ObjectProperty C) (G : C ⥤ E) [G.CommShift ℤ] [G.IsTriangulated]
    (L : C ⥤ D) [L.IsLocalization P.trW] (kill : ∀ K, P K → IsZero (G.obj K))
    (F : D ⥤ E) (e : L ⋙ F ≅ G) :
    F ≅ descend P G L kill :=
  letI : Lifting L P.trW G F := ⟨e⟩
  Localization.liftNatIso L P.trW G G F (descend P G L kill) (Iso.refl G)

/-- Post-composing `descend P G L kill` with a triangulated functor `K : E ⥤ E'` agrees
canonically with descending `G ⋙ K`. -/
def descendPostcompIso {E' : Type*} [Category* E'] [HasZeroObject E'] [HasShift E' ℤ]
    [Preadditive E'] [∀ n : ℤ, (shiftFunctor E' n).Additive] [Pretriangulated E']
    (P : ObjectProperty C) (G : C ⥤ E) [G.CommShift ℤ] [G.IsTriangulated]
    (L : C ⥤ D) [L.IsLocalization P.trW] (kill : ∀ K, P K → IsZero (G.obj K))
    (K : E ⥤ E') [K.CommShift ℤ] [K.IsTriangulated] :
    descend P G L kill ⋙ K ≅
      descend P (G ⋙ K) L (fun X hX => K.map_isZero (kill X hX)) :=
  descendUniqueIso P (G ⋙ K) L (fun X hX => K.map_isZero (kill X hX))
    (descend P G L kill ⋙ K)
    ((Functor.associator L (descend P G L kill) K).symm ≪≫
      Functor.isoWhiskerRight (descendIso P G L kill) K)

/-- `HeartRealization.descend` preserves zero objects when `D` is pretriangulated and `L` is
triangulated with essentially surjective arrow map. -/
theorem descend_preserves_zero [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (P : ObjectProperty C) (G : C ⥤ E) [G.CommShift ℤ] [G.IsTriangulated]
    (L : C ⥤ D) [L.IsLocalization P.trW] [L.CommShift ℤ] [L.IsTriangulated] [L.mapArrow.EssSurj]
    (kill : ∀ K, P K → IsZero (G.obj K)) {X : D} (hX : IsZero X) :
    IsZero ((descend P G L kill).obj X) := by
  let := Functor.commShiftOfLocalization L P.trW ℤ G (descend P G L kill)
  have : (descend P G L kill).IsTriangulated := descend_triangulated P G L kill
  exact (descend P G L kill).map_isZero hX

end VerdierDescentBridge

section BoundedDerivedDescentBridge

open CategoryTheory.Localization
open ExoticS4.Annular.HeartRealization

variable {H E : Type*} [Category* H] [Abelian H] [HasDerivedCategory H]
  [Category* E] [HasZeroObject E] [HasShift E ℤ] [Preadditive E]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]

local notation "Acyclic" => TauCeti.HomotopyCategory.Bounded.subcategoryAcyclic H
local notation "Qh" => TauCeti.DerivedCategory.Bounded.Qh H

omit [HasDerivedCategory H] in
/-- If a generating test class `tests` satisfies `Acyclic ≤ tests.triangEnvelope` and `G` kills
`tests`, then `G` kills every bounded acyclic complex. -/
theorem boundedKill_of_generatingTests (G : TauCeti.HomotopyCategory.Bounded H ⥤ E)
    [G.CommShift ℤ] [G.IsTriangulated]
    (tests : ObjectProperty (TauCeti.HomotopyCategory.Bounded H))
    (hAcyc : Acyclic ≤ tests.triangEnvelope)
    (killTests : ∀ K, tests K → IsZero (G.obj K)) :
    ∀ K, Acyclic K → IsZero (G.obj K) :=
  kill_of_generatingTests Acyclic tests G hAcyc killTests

/-- Bounded derived descent directly from generating acyclic tests `tests`. -/
abbrev boundedDescendOfTests (G : TauCeti.HomotopyCategory.Bounded H ⥤ E)
    [G.CommShift ℤ] [G.IsTriangulated]
    (tests : ObjectProperty (TauCeti.HomotopyCategory.Bounded H))
    (hAcyc : Acyclic ≤ tests.triangEnvelope)
    (killTests : ∀ K, tests K → IsZero (G.obj K)) :
    DerivedCategory.Bounded H ⥤ E :=
  boundedDescend G (boundedKill_of_generatingTests G tests hAcyc killTests)

/-- Uniqueness of `boundedDescend` up to canonical natural isomorphism. -/
def boundedDescendUniqueIso (G : TauCeti.HomotopyCategory.Bounded H ⥤ E)
    [G.CommShift ℤ] [G.IsTriangulated] (kill : ∀ K, Acyclic K → IsZero (G.obj K))
    (F : DerivedCategory.Bounded H ⥤ E) (e : Qh ⋙ F ≅ G) :
    F ≅ boundedDescend G kill :=
  descendUniqueIso Acyclic G Qh kill F e

/-- `boundedDescend G kill` carries every distinguished triangle of `DerivedCategory.Bounded H` to
a distinguished triangle of `E`. -/
theorem boundedDescend_map_distinguished (G : TauCeti.HomotopyCategory.Bounded H ⥤ E)
    [G.CommShift ℤ] [G.IsTriangulated] (kill : ∀ K, Acyclic K → IsZero (G.obj K))
    (T : Triangle (DerivedCategory.Bounded H))
    (hT : T ∈ distTriang (DerivedCategory.Bounded H)) :
    (boundedDescend G kill).mapTriangle.obj T ∈ distTriang E :=
  (boundedDescend G kill).map_distinguished T hT

/-- `boundedDescend G kill` preserves zero objects. -/
theorem boundedDescend_preserves_zero (G : TauCeti.HomotopyCategory.Bounded H ⥤ E)
    [G.CommShift ℤ] [G.IsTriangulated] (kill : ∀ K, Acyclic K → IsZero (G.obj K))
    {X : DerivedCategory.Bounded H} (hX : IsZero X) :
    IsZero ((boundedDescend G kill).obj X) :=
  (boundedDescend G kill).map_isZero hX

/-- Shift commutation isomorphism for `boundedDescend G kill` at any integer shift `n : ℤ`. -/
def boundedDescendShiftIso (G : TauCeti.HomotopyCategory.Bounded H ⥤ E)
    [G.CommShift ℤ] [G.IsTriangulated] (kill : ∀ K, Acyclic K → IsZero (G.obj K)) (n : ℤ) :
    shiftFunctor (DerivedCategory.Bounded H) n ⋙ boundedDescend G kill ≅
      boundedDescend G kill ⋙ shiftFunctor E n :=
  (boundedDescend G kill).commShiftIso n

/-- Degree-zero stalk comparison for `boundedDescend G kill`. -/
def boundedDescendSingleZeroIso (G : TauCeti.HomotopyCategory.Bounded H ⥤ E)
    [G.CommShift ℤ] [G.IsTriangulated] (kill : ∀ K, Acyclic K → IsZero (G.obj K)) :
    TauCeti.DerivedCategory.Bounded.singleFunctor H 0 ⋙ boundedDescend G kill ≅
      TauCeti.HomotopyCategory.Bounded.singleFunctor H 0 ⋙ G :=
  boundedDescendSingleIso G kill 0

/-- Post-composition compatibility of `boundedDescend` with any triangulated functor
`K : E ⥤ E'`. -/
def boundedDescendPostcompIso {E' : Type*} [Category* E'] [HasZeroObject E'] [HasShift E' ℤ]
    [Preadditive E'] [∀ n : ℤ, (shiftFunctor E' n).Additive] [Pretriangulated E']
    (G : TauCeti.HomotopyCategory.Bounded H ⥤ E) [G.CommShift ℤ] [G.IsTriangulated]
    (kill : ∀ K, Acyclic K → IsZero (G.obj K))
    (K : E ⥤ E') [K.CommShift ℤ] [K.IsTriangulated] :
    boundedDescend G kill ⋙ K ≅
      boundedDescend (G ⋙ K) (fun X hX => K.map_isZero (kill X hX)) :=
  descendPostcompIso Acyclic G Qh kill K

section AugmentedHeartStalkRecovery

variable {k : Type} [Field k] {C : DGCat k} {one positive : C.Obj}

/-- Bridging `BoundedHeartRealization` and `Heart.AugmentedHeart`: if a bounded realization
`G : K^b(H.Obj) ⥤ E` followed by `Φ : E ⥤ C.DerivedRightModules` recovers `H.inclusion` on
degree-zero stalks, then `boundedDescend G kill ⋙ Φ` recovers `H.inclusion` on
`DerivedCategory.Bounded.singleFunctor H.Obj 0`. -/
def boundedDescendRecoversHeartInclusion (HA : AugmentedHeart C one positive)
    [HasDerivedCategory HA.Obj]
    (G : TauCeti.HomotopyCategory.Bounded HA.Obj ⥤ E) [G.CommShift ℤ] [G.IsTriangulated]
    (kill : ∀ K, TauCeti.HomotopyCategory.Bounded.subcategoryAcyclic HA.Obj K → IsZero (G.obj K))
    (Φ : E ⥤ C.DerivedRightModules)
    (e₀ : TauCeti.HomotopyCategory.Bounded.singleFunctor HA.Obj 0 ⋙ G ⋙ Φ ≅ HA.inclusion) :
    TauCeti.DerivedCategory.Bounded.singleFunctor HA.Obj 0 ⋙ boundedDescend G kill ⋙ Φ ≅
      HA.inclusion :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (boundedDescendSingleIso G kill 0) Φ ≪≫
    Functor.associator _ _ _ ≪≫ e₀

/-- Under degree-zero stalk recovery, `boundedDescend G kill ⋙ Φ` sends the derived tensor unit
to `C.derivedRepresentable one`. -/
def boundedDescendUnitIso (HA : AugmentedHeart C one positive) [HasDerivedCategory HA.Obj]
    (G : TauCeti.HomotopyCategory.Bounded HA.Obj ⥤ E) [G.CommShift ℤ] [G.IsTriangulated]
    (kill : ∀ K, TauCeti.HomotopyCategory.Bounded.subcategoryAcyclic HA.Obj K → IsZero (G.obj K))
    (Φ : E ⥤ C.DerivedRightModules)
    (e₀ : TauCeti.HomotopyCategory.Bounded.singleFunctor HA.Obj 0 ⋙ G ⋙ Φ ≅ HA.inclusion) :
    (boundedDescend G kill ⋙ Φ).obj
        ((TauCeti.DerivedCategory.Bounded.singleFunctor HA.Obj 0).obj (𝟙_ HA.Obj)) ≅
      C.derivedRepresentable one :=
  (boundedDescendRecoversHeartInclusion HA G kill Φ e₀).app (𝟙_ HA.Obj) ≪≫ HA.unitIso

/-- Under degree-zero stalk recovery, `boundedDescend G kill ⋙ Φ` sends the derived positive core
to `C.derivedRepresentable positive`. -/
def boundedDescendCoreIso (HA : AugmentedHeart C one positive) [HasDerivedCategory HA.Obj]
    (G : TauCeti.HomotopyCategory.Bounded HA.Obj ⥤ E) [G.CommShift ℤ] [G.IsTriangulated]
    (kill : ∀ K, TauCeti.HomotopyCategory.Bounded.subcategoryAcyclic HA.Obj K → IsZero (G.obj K))
    (Φ : E ⥤ C.DerivedRightModules)
    (e₀ : TauCeti.HomotopyCategory.Bounded.singleFunctor HA.Obj 0 ⋙ G ⋙ Φ ≅ HA.inclusion) :
    (boundedDescend G kill ⋙ Φ).obj
        ((TauCeti.DerivedCategory.Bounded.singleFunctor HA.Obj 0).obj HA.core) ≅
      C.derivedRepresentable positive :=
  (boundedDescendRecoversHeartInclusion HA G kill Φ e₀).app HA.core ≪≫ HA.coreIso

end AugmentedHeartStalkRecovery

/-- Bundled Section 4 package for triangulated bounded heart realization descent
(`HeartRealizationDescent` + `BoundedHeartRealization`). -/
structure BoundedHeartDescentPackage (G : TauCeti.HomotopyCategory.Bounded H ⥤ E)
    [G.CommShift ℤ] [G.IsTriangulated] where
  /-- Vanishing of `G` on all bounded acyclic complexes. -/
  killsAcyclic : ∀ K, Acyclic K → IsZero (G.obj K)
  /-- The descended triangulated realization `D^b(H) ⥤ E`. -/
  descended : DerivedCategory.Bounded H ⥤ E
  /-- Shift commutation on `descended`. -/
  commShift : descended.CommShift ℤ
  /-- Triangulated structure on `descended`. -/
  triangulated : descended.IsTriangulated
  /-- Comparison isomorphism `Qh ⋙ descended ≅ G`. -/
  comparisonIso : Qh ⋙ descended ≅ G
  /-- Stalk identification at every degree `n : ℤ`. -/
  singleIso : ∀ n : ℤ,
    TauCeti.DerivedCategory.Bounded.singleFunctor H n ⋙ descended ≅
      TauCeti.HomotopyCategory.Bounded.singleFunctor H n ⋙ G

/-- Construct the Section 4 bounded heart descent package from a generating acyclic test family
`tests` with `Acyclic ≤ tests.triangEnvelope`. -/
def boundedHeartDescentPackage (G : TauCeti.HomotopyCategory.Bounded H ⥤ E)
    [G.CommShift ℤ] [G.IsTriangulated]
    (tests : ObjectProperty (TauCeti.HomotopyCategory.Bounded H))
    (hAcyc : Acyclic ≤ tests.triangEnvelope)
    (killTests : ∀ K, tests K → IsZero (G.obj K)) :
    BoundedHeartDescentPackage G where
  killsAcyclic := boundedKill_of_generatingTests G tests hAcyc killTests
  descended := boundedDescendOfTests G tests hAcyc killTests
  commShift := inferInstance
  triangulated := inferInstance
  comparisonIso := boundedDescendIso G (boundedKill_of_generatingTests G tests hAcyc killTests)
  singleIso := boundedDescendSingleIso G (boundedKill_of_generatingTests G tests hAcyc killTests)

/-- Bundled braided bounded heart descent package extending `BoundedHeartDescentPackage` with the
braided monoidal structure on `boundedDescend` and monoidality of `boundedDescendIso`. -/
structure BraidedBoundedHeartDescentPackage
    [MonoidalCategory (TauCeti.HomotopyCategory.Bounded H)]
    [BraidedCategory (TauCeti.HomotopyCategory.Bounded H)]
    [MonoidalCategory (DerivedCategory.Bounded H)]
    [BraidedCategory (DerivedCategory.Bounded H)]
    [MonoidalCategory E] [BraidedCategory E]
    [Functor.Braided (TauCeti.DerivedCategory.Bounded.Qh H)]
    (G : TauCeti.HomotopyCategory.Bounded H ⥤ E)
    [G.CommShift ℤ] [G.IsTriangulated] [Functor.Braided G] where
  /-- Underlying triangulated descent package. -/
  triangulatedPkg : BoundedHeartDescentPackage G
  /-- Induced monoidal structure on the descended functor. -/
  descendedMonoidal : triangulatedPkg.descended.Monoidal
  /-- Induced braided structure on the descended functor. -/
  descendedBraided :
    letI := descendedMonoidal
    triangulatedPkg.descended.Braided
  /-- Monoidality of the comparison isomorphism `Qh ⋙ descended ≅ G`. -/
  comparisonMonoidal :
    letI := descendedMonoidal
    triangulatedPkg.comparisonIso.hom.IsMonoidal

/-- Construct the braided bounded heart descent package from generating acyclic tests. -/
def braidedBoundedHeartDescentPackage
    [MonoidalCategory (TauCeti.HomotopyCategory.Bounded H)]
    [BraidedCategory (TauCeti.HomotopyCategory.Bounded H)]
    [MonoidalCategory (DerivedCategory.Bounded H)]
    [BraidedCategory (DerivedCategory.Bounded H)]
    [MonoidalCategory E] [BraidedCategory E]
    [Functor.Braided (TauCeti.DerivedCategory.Bounded.Qh H)]
    (G : TauCeti.HomotopyCategory.Bounded H ⥤ E)
    [G.CommShift ℤ] [G.IsTriangulated] [Functor.Braided G]
    (tests : ObjectProperty (TauCeti.HomotopyCategory.Bounded H))
    (hAcyc : Acyclic ≤ tests.triangEnvelope)
    (killTests : ∀ K, tests K → IsZero (G.obj K)) :
    BraidedBoundedHeartDescentPackage G where
  triangulatedPkg := boundedHeartDescentPackage G tests hAcyc killTests
  descendedMonoidal :=
    Localization.Monoidal.functorMonoidalOfComp Qh (Acyclic).trW
      (descend Acyclic G Qh (boundedKill_of_generatingTests G tests hAcyc killTests)) G
  descendedBraided :=
    boundedDescendBraided G (boundedKill_of_generatingTests G tests hAcyc killTests)
  comparisonMonoidal :=
    boundedDescendIso_monoidal G (boundedKill_of_generatingTests G tests hAcyc killTests)

end BoundedDerivedDescentBridge

end HeartDescentAndBoundedRealization

/-! ## Section 5: Master Derived Heart & t-Structure Unifying Assembly -/

section MasterAssembly

open ExoticS4.Gl2 ExoticS4.Gl2.Tangle ExoticS4.Annular.HeartRealization

/-- Master Unifying Package combining all four assemblies across all 15 `Annular` derived-heart
and t-structure leaf modules:
1. `DerivedAdjunctionYonedaPackage F` (`DerivedModules`, `DerivedYoneda`, `DerivedInduction`,
   `DerivedInductionUnit`, `DerivedInductionTriangles`, `DerivedAdjunction`),
2. `TowerSortingTruncationPackage S` (`ExtensionTower`, `ResolutionTowers`, `SortLabelTowers`,
   `TruncationRetract`),
3. `PerfectHeartReconstructionPackage S HA W` (`PerfectLabelTStructure`, `Heart`,
   `HeartOfPerfectTowers`),
4. `BoundedHeartDescentPackage G` (`HeartRealizationDescent`, `BoundedHeartRealization`). -/
structure DerivedHeartTStructureMasterPackage
    {k : Type} [Field k] {C D : DGCat k} (F : DGFunctor C D)
    {TCat : Type*} [Category* TCat] [Preadditive TCat] [HasZeroObject TCat] [HasShift TCat ℤ]
    [∀ n : ℤ, (shiftFunctor TCat n).Additive] [Pretriangulated TCat]
    [IsTriangulated TCat] [IsIdempotentComplete TCat]
    {ι : Type*} (S : ι → TCat)
    {one positive : C.Obj} (HA : AugmentedHeart C one positive) [HasDerivedCategory HA.Obj]
    (W : HeartReconstruction HA)
    {E : Type*} [Category* E] [HasZeroObject E] [HasShift E ℤ] [Preadditive E]
    [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
    (G : TauCeti.HomotopyCategory.Bounded HA.Obj ⥤ E) [G.CommShift ℤ] [G.IsTriangulated] where
  /-- Section 1: Derived induction–restriction adjunction & derived Yoneda package. -/
  adjYoneda : DerivedAdjunctionYonedaPackage F
  /-- Section 2: Double-cut tower sorting & orthogonal retract truncation package. -/
  towerSorting : TowerSortingTruncationPackage S
  /-- Section 3: Perfect-label t-structure & augmented-heart moving-wire package. -/
  perfectHeart : PerfectHeartReconstructionPackage S HA W
  /-- Section 4: Triangulated bounded heart realization descent package. -/
  boundedDescent : BoundedHeartDescentPackage G

/-- Master Assembly Constructor building `DerivedHeartTStructureMasterPackage` directly from
a dg functor `F`, a classically generated label family `S` satisfying negative-Hom and Schur
tests, a moving-wire heart reconstruction `W`, and a bounded realization `G` killing a generating
family of acyclic tests. -/
def derivedHeartTStructureMasterPackage
    {k : Type} [Field k] {C D : DGCat k} (F : DGFunctor C D)
    {TCat : Type*} [Category* TCat] [Preadditive TCat] [HasZeroObject TCat] [HasShift TCat ℤ]
    [∀ n : ℤ, (shiftFunctor TCat n).Additive] [Pretriangulated TCat]
    [IsTriangulated TCat] [IsIdempotentComplete TCat]
    {ι : Type*} (S : ι → TCat)
    (neg : ∀ a b (n : ℤ), n < 0 → ∀ f : S a ⟶ (S b)⟦n⟧, f = 0)
    (schur : ∀ a b (f : S a ⟶ S b), f ≠ 0 → IsIso f)
    (genObj : ObjectProperty TCat) (hGen : genObj.IsClassicalTriangulatedGenerator)
    (hSub : genObj ≤ (ofObj S).triangEnvelope)
    {one positive : C.Obj} {HA : AugmentedHeart C one positive} [HasDerivedCategory HA.Obj]
    (W : HeartReconstruction HA)
    {E : Type*} [Category* E] [HasZeroObject E] [HasShift E ℤ] [Preadditive E]
    [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
    (G : TauCeti.HomotopyCategory.Bounded HA.Obj ⥤ E) [G.CommShift ℤ] [G.IsTriangulated]
    (tests : ObjectProperty (TauCeti.HomotopyCategory.Bounded HA.Obj))
    (hAcyc : TauCeti.HomotopyCategory.Bounded.subcategoryAcyclic HA.Obj ≤ tests.triangEnvelope)
    (killTests : ∀ K, tests K → IsZero (G.obj K)) :
    DerivedHeartTStructureMasterPackage F S HA W G where
  adjYoneda := derivedAdjunctionYonedaPackage F
  towerSorting := towerSortingTruncationPackage S neg schur
  perfectHeart := perfectHeartReconstructionPackage S neg schur
    (perfectGeneration_of_classical genObj hGen hSub) W
  boundedDescent := boundedHeartDescentPackage G tests hAcyc killTests

/-- Master Coherence Theorem unifying all 15 `Annular` derived-heart and t-structure leaves:
simultaneously certifies
1. Derived induction–restriction adjunction with representable cohomology equivalence
   `(F.derivedInduceRight.obj (C.derivedRepresentable a) ⟶ D.derivedRepresentable d) ≃
     ↥((D.Hom (F.obj a) d).Hdeg 0 0)` and zero-object preservation,
2. Extension-tower zero reflection and cut-fiber homologicality for cone-matching functors,
   together with foam diagram `Cx.FiniteWebCones` resolution under `CircleRemoval`,
3. Boundedness, `FiniteLabelClosure` heart identification, and negative-Hom orthogonality of the
   perfect-label t-structure, together with finite-length `LabelFiltration` and simplicity on the
   heart and moving-wire jet detection (`DetectsWireJet W.nu.hom`, `W.upperJet ≠ 1`,
   `finrank (HA.fiber.obj HA.core) = 2`), and
4. Bounded derived triangulated descent recovering degree-zero stalks, tensor unit, and positive
   core. -/
theorem derivedHeartTStructure_master_coherence
    {k R B : Type} [Field k] [CommRing R] [Invertible (2 : R)] [Algebra k R] {P : Pigments R}
    {C D : DGCat k} (F : DGFunctor C D)
    {TCat : Type*} [Category* TCat] [Preadditive TCat] [HasZeroObject TCat] [HasShift TCat ℤ]
    [∀ n : ℤ, (shiftFunctor TCat n).Additive] [Pretriangulated TCat]
    [IsTriangulated TCat] [IsIdempotentComplete TCat]
    {ι : Type*} (S : ι → TCat)
    (neg : ∀ a b (n : ℤ), n < 0 → ∀ f : S a ⟶ (S b)⟦n⟧, f = 0)
    (schur : ∀ a b (f : S a ⟶ S b), f ≠ 0 → IsIso f)
    (genObj : ObjectProperty TCat) (hGen : genObj.IsClassicalTriangulatedGenerator)
    (hSub : genObj ≤ (ofObj S).triangEnvelope)
    {K : TCat ⥤ ExtensionTower.Model C} (hK : ExtensionTower.MatchesAttachments K)
    (SWeb : FoamCat P k B → Prop) (diag : Diagram P k B)
    (cut : ∀ i, FoamCat.CircleRemoval SWeb (diag.complex.X.X i))
    {one positive : C.Obj} {HA : AugmentedHeart C one positive} [HasDerivedCategory HA.Obj]
    (W : HeartReconstruction HA)
    {E : Type*} [Category* E] [HasZeroObject E] [HasShift E ℤ] [Preadditive E]
    [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
    (G : TauCeti.HomotopyCategory.Bounded HA.Obj ⥤ E) [G.CommShift ℤ] [G.IsTriangulated]
    (tests : ObjectProperty (TauCeti.HomotopyCategory.Bounded HA.Obj))
    (hAcyc : TauCeti.HomotopyCategory.Bounded.subcategoryAcyclic HA.Obj ≤ tests.triangEnvelope)
    (killTests : ∀ X, tests X → IsZero (G.obj X))
    (Φ : E ⥤ C.DerivedRightModules)
    (e₀ : TauCeti.HomotopyCategory.Bounded.singleFunctor HA.Obj 0 ⋙ G ⋙ Φ ≅ HA.inclusion) :
    (∀ (a : C.Obj) (d : D.Obj),
        Nonempty ((F.derivedInduceRight.obj (C.derivedRepresentable a) ⟶
            D.derivedRepresentable d) ≃ ↥((D.Hom (F.obj a) d).Hdeg 0 0))) ∧
      (IsZero (F.derivedInduceRight.obj (derivedZero C)) ∧
        IsZero (F.derivedRestrictRight.obj (derivedZero D))) ∧
      (IsZero (ExtensionTower.zero C) ∧
        (∀ (L : C.LeftModule) (n : ℤ),
          ((K ⋙ ExtensionTower.inclusion C) ⋙ derivedCutFiber L n).IsHomological) ∧
        Cx.FiniteWebCones SWeb diag.complex) ∧
      ((∀ X : TCat,
          (perfectLabelTStructureOfClassical S neg schur genObj hGen hSub).bounded X) ∧
        (perfectLabelTStructureOfClassical S neg schur genObj hGen hSub).heart =
          ObjectProperty.retractClosure (LabelExtensions S (· = 0)) ∧
        DetectsWireJet W.nu.hom ∧
        W.upperJet ≠ 1 ∧
        Module.finrank k (HA.fiber.obj HA.core) = 2) ∧
      (Nonempty ((boundedDescendOfTests G tests hAcyc killTests ⋙ Φ).obj
          ((TauCeti.DerivedCategory.Bounded.singleFunctor HA.Obj 0).obj (𝟙_ HA.Obj)) ≅
            C.derivedRepresentable one) ∧
        Nonempty ((boundedDescendOfTests G tests hAcyc killTests ⋙ Φ).obj
          ((TauCeti.DerivedCategory.Bounded.singleFunctor HA.Obj 0).obj HA.core) ≅
            C.derivedRepresentable positive)) := by
  let M := derivedHeartTStructureMasterPackage F S neg schur genObj hGen hSub W G tests hAcyc
    killTests
  have hKill := boundedKill_of_generatingTests G tests hAcyc killTests
  refine ⟨fun a d => ⟨M.adjYoneda.adjointEvalEquiv a d⟩,
    ⟨M.adjYoneda.induceZero, M.adjYoneda.restrictZero⟩,
    ⟨extensionTower_zero_isZero C,
      fun L n => extensionTower_matchesAttachments_isHomological hK L n,
      FoamCat.diagram_mem_finiteWebCones SWeb diag cut⟩,
    ⟨perfectLabelTStructureOfClassical_bounded S neg schur genObj hGen hSub,
      perfectLabelTStructureOfClassical_heart S neg schur genObj hGen hSub,
      M.perfectHeart.detectsJet, M.perfectHeart.upperJetNeOne, M.perfectHeart.coreFinrank⟩,
    ⟨⟨boundedDescendUnitIso HA G hKill Φ e₀⟩, ⟨boundedDescendCoreIso HA G hKill Φ e₀⟩⟩⟩

/-- End-to-End Heart Simplicity, Filtration & Fiber-Transfer Pipeline: starting from classical
triangulated generation by `S`, negative-Hom and Schur tests, perverse cohomology `Pcoh : TCat ⥤ H`
with a retract section, and a concentrated faithful finite-dimensional fiber `Fib : TCat ⥤
ModuleCat k`, simultaneously establishes:
1. Every label `L a` is simple in `H`, every simple of `H` is isomorphic to some `L a`, and every
   object of `H` has a finite `LabelFiltration L`,
2. The fiber `Fib` is faithful on the entire heart of `perfectLabelTStructureOfClassical`, sends
   every heart triangle to a short exact sequence, and assigns a finite-dimensional `k`-vector
   space to every heart object. -/
theorem derivedHeartTStructure_end_to_end_heart_pipeline
    {k : Type} [Field k]
    {TCat : Type*} [Category* TCat] [Preadditive TCat] [HasZeroObject TCat] [HasShift TCat ℤ]
    [∀ n : ℤ, (shiftFunctor TCat n).Additive] [Pretriangulated TCat]
    [IsTriangulated TCat] [IsIdempotentComplete TCat]
    {H ι : Type*} [Category* H] [Abelian H] (L : ι → H)
    (Pcoh : TCat ⥤ H) [Pcoh.IsHomological]
    (S : ι → TCat)
    (neg : ∀ a b (n : ℤ), n < 0 → ∀ f : S a ⟶ (S b)⟦n⟧, f = 0)
    (schur : ∀ a b (f : S a ⟶ S b), f ≠ 0 → IsIso f)
    (genObj : ObjectProperty TCat) (hGen : genObj.IsClassicalTriangulatedGenerator)
    (hSub : genObj ≤ (ofObj S).triangEnvelope)
    (sectionRetract : ∀ X : H, ∃ Y : TCat, Nonempty (Retract X (Pcoh.obj Y)))
    (concentrated : ∀ a (n : ℤ), n ≠ 0 → IsZero (Pcoh.obj ((S a)⟦n⟧)))
    (realizes : ∀ a, L a ≅ Pcoh.obj (S a))
    (nonzero : ∀ a, ¬IsZero (L a))
    (schurH : ∀ a b (f : L a ⟶ L b), f ≠ 0 → IsIso f)
    (Fib : TCat ⥤ ModuleCat k) [Fib.IsHomological]
    (hFibDeg : ∀ a, FiberInDegreeZero Fib (S a))
    (hFibHom : ∀ a b (f : S a ⟶ S b), Fib.map f = 0 → f = 0)
    (hFibFin : ∀ a, Module.Finite k (Fib.obj (S a))) :
    (∀ a : ι, Simple (L a)) ∧
      (∀ X : H, Simple X → ∃ a, Nonempty (X ≅ L a)) ∧
      (∀ X : H, LabelFiltration L X) ∧
      ((perfectLabelTStructureOfClassical S neg schur genObj hGen hSub).heart.ι ⋙ Fib).Faithful ∧
      (∀ {X : TCat}, (perfectLabelTStructureOfClassical S neg schur genObj hGen hSub).heart X →
        FiberInDegreeZero Fib X ∧ Module.Finite k (Fib.obj X)) := by
  have gen := perfectGeneration_of_classical genObj hGen hSub
  have towerGen := exists_tower_retract_of_classical S genObj hGen hSub
  refine ⟨fun a => simple_label_of_towerGeneration Pcoh S towerGen sectionRetract concentrated
      realizes neg schur nonzero schurH a,
    fun X hX => by
      have : Simple X := hX
      exact simple_classified_of_towerGeneration Pcoh S towerGen sectionRetract concentrated
        realizes neg schur nonzero schurH X,
    fun X => labelFiltration_of_towerGeneration Pcoh S towerGen sectionRetract concentrated
      realizes neg schur nonzero schurH X,
    heart_faithful_fiber neg schur gen Fib hFibDeg hFibHom,
    fun hX => ⟨heart_fiberInDegreeZero neg schur gen Fib hFibDeg hX,
      heart_finiteFiber neg schur gen Fib hFibDeg hFibFin hX⟩⟩

end MasterAssembly

end ExoticS4.Annular.DerivedHeartTStructureAssembly
