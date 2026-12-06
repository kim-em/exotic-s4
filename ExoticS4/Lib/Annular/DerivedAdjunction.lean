module

public import ExoticS4.Lib.Annular.DerivedInductionTriangles
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# The derived induction–restriction adjunction

The unit is a roof through the diagonal bar resolution. The counit is
evaluation of the bar of the restricted module by the target action. Together
they give the adjunction in the localized dg-module model (X l.4330–4332).
-/

public noncomputable section

namespace ExoticS4.DGCat

open CategoryTheory CategoryTheory.Functor Strict TensorProduct

set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {C D : DGCat k}

private def barResolutionFunctor (C : DGCat k) : C.RightModule ⥤ C.RightModule where
  obj M := M.barResolution
  map f := (Bimodule.diagonal C).tensorRightMap f
  map_id M := RightModule.Hom.ext_apply fun _ x =>
    barMapRight_id (𝟙 M) (fun _ _ => rfl) _ x
  map_comp f g := RightModule.Hom.ext_apply fun _ x =>
    (barMapRight_comp g f (f ≫ g) (fun _ _ => rfl) _ x).symm

private def barResolutionAugNatTrans (C : DGCat k) :
    barResolutionFunctor C ⟶ 𝟭 C.RightModule where
  app M := M.barResolutionAug
  naturality _ _ f := RightModule.Hom.ext_apply fun a x =>
    LinearMap.congr_fun (yonedaAug_mapFirst (fun c => (f.app c).f)
      (fun a b x g => f.natural a b g x) a) x

private def barResolutionAugIso (C : DGCat k) :
    barResolutionFunctor C ⋙ C.rightModuleQuasiIso.Q ≅ C.rightModuleQuasiIso.Q :=
  NatIso.ofComponents
    (fun M => @asIso _ _ _ _ (C.rightModuleQuasiIso.Q.map M.barResolutionAug)
      (C.rightModuleQuasiIso.Q_inverts _ M.barResolutionAug_quasiIso))
    (fun f => (whiskerRight (barResolutionAugNatTrans C) C.rightModuleQuasiIso.Q).naturality f)

private def DGFunctor.induceRightUnitRoofNatTrans (F : DGFunctor C D) :
    barResolutionFunctor C ⟶ F.induceRightFunctor ⋙ F.restrictRightFunctor where
  app := F.induceRightUnitRoof
  naturality _ _ f := RightModule.Hom.ext_apply fun a x =>
    (barMapRight_barMapV f false (L := C.yoneda a)
      (L' := F.restrictLeft (D.yoneda (F.obj a))) (fun c => (F.map a c).f) x).symm

/-- The scalar bar counit is natural on all right module morphisms (X 4330–4332). -/
@[expose]
def DGFunctor.induceRightCounitNatTrans (F : DGFunctor C D) :
    F.restrictRightFunctor ⋙ F.induceRightFunctor ⟶ 𝟭 D.RightModule where
  app := F.induceRightCounitHom
  naturality M N f := by
    refine RightModule.Hom.ext_apply fun a x => ?_
    let L := F.restrictLeft (D.yoneda a)
    let ea := F.induceRightCounitApp M a
    let eb := F.induceRightCounitApp N a
    let g := F.restrictRightMap f
    suffices h : eb.f ∘ₗ (barMapRight g L).f = (f.app a).f ∘ₗ ea.f from LinearMap.congr_fun h x
    refine barTensor_ext fun s y => ?_
    change eb.f ((barMapRight g L).f (barLayerIncl (F.restrictRight M) L s y)) =
      (f.app a).f (ea.f (barLayerIncl (F.restrictRight M) L s y))
    cases s with
    | zero =>
      refine LinearMap.congr_fun (layerW_ext
        (f := eb.f ∘ₗ (barMapRight g L).f ∘ₗ barLayerIncl (F.restrictRight M) L 0)
        (g := (f.app a).f ∘ₗ ea.f ∘ₗ barLayerIncl (F.restrictRight M) L 0) fun c m p => ?_) y
      exact (congrArg eb.f (barMapRight_pair g L c m p)).trans
        ((F.induceRightCounitApp_pair N a c ((g.app c).f m) p).trans
          ((f.natural a (F.obj c) p m).symm.trans
            (congrArg (f.app a).f (F.induceRightCounitApp_pair M a c m p)).symm))
    | succ s =>
      erw [barMapRight_f, barMapRV_incl g L (s + 1) y]
      exact (F.induceRightCounitApp_succ N a s _).trans
        ((congrArg (f.app a).f (F.induceRightCounitApp_succ M a s y)).trans
          (map_zero (f.app a).f)).symm

private def DGFunctor.derivedRightAdjunctionUnitRoof (F : DGFunctor C D) :
    C.rightModuleQuasiIso.Q ⟶
      (F.induceRightFunctor ⋙ F.restrictRightFunctor) ⋙ C.rightModuleQuasiIso.Q :=
  (barResolutionAugIso C).inv ≫
    whiskerRight F.induceRightUnitRoofNatTrans C.rightModuleQuasiIso.Q

private def DGFunctor.derivedRightUnitFac (F : DGFunctor C D) :
    C.rightModuleQuasiIso.Q ⋙ (F.derivedInduceRight ⋙ F.derivedRestrictRight) ≅
      (F.induceRightFunctor ⋙ F.restrictRightFunctor) ⋙ C.rightModuleQuasiIso.Q :=
  (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight F.derivedInduceRightFac _ ≪≫
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ F.derivedRestrictRightFac

private def DGFunctor.derivedRightCounitFac (F : DGFunctor C D) :
    D.rightModuleQuasiIso.Q ⋙ (F.derivedRestrictRight ⋙ F.derivedInduceRight) ≅
      (F.restrictRightFunctor ⋙ F.induceRightFunctor) ⋙ D.rightModuleQuasiIso.Q :=
  (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight F.derivedRestrictRightFac _ ≪≫
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ F.derivedInduceRightFac

/-- The unit on derived right modules (X l.4330–4332). -/
def DGFunctor.derivedInduceRightUnit (F : DGFunctor C D) :
    𝟭 C.DerivedRightModules ⟶ F.derivedInduceRight ⋙ F.derivedRestrictRight :=
  letI : Localization.Lifting C.rightModuleQuasiIso.Q C.rightModuleQuasiIso
      ((F.induceRightFunctor ⋙ F.restrictRightFunctor) ⋙ C.rightModuleQuasiIso.Q)
      (F.derivedInduceRight ⋙ F.derivedRestrictRight) := ⟨F.derivedRightUnitFac⟩
  Localization.liftNatTrans C.rightModuleQuasiIso.Q C.rightModuleQuasiIso _ _ _ _
    F.derivedRightAdjunctionUnitRoof

/-- The counit on derived right modules (X l.4330–4332). -/
def DGFunctor.derivedInduceRightCounit (F : DGFunctor C D) :
    F.derivedRestrictRight ⋙ F.derivedInduceRight ⟶ 𝟭 D.DerivedRightModules :=
  letI : Localization.Lifting D.rightModuleQuasiIso.Q D.rightModuleQuasiIso
      ((F.restrictRightFunctor ⋙ F.induceRightFunctor) ⋙ D.rightModuleQuasiIso.Q)
      (F.derivedRestrictRight ⋙ F.derivedInduceRight) := ⟨F.derivedRightCounitFac⟩
  Localization.liftNatTrans D.rightModuleQuasiIso.Q D.rightModuleQuasiIso _
    D.rightModuleQuasiIso.Q _ _
    (whiskerRight F.induceRightCounitNatTrans D.rightModuleQuasiIso.Q ≫ (leftUnitor _).hom)

private theorem DGFunctor.derivedInduceRightUnit_app (F : DGFunctor C D)
    (M : C.RightModule) :
    F.derivedInduceRightUnit.app (C.rightModuleQuasiIso.Q.obj M) =
      F.derivedRightAdjunctionUnitRoof.app M ≫
        F.derivedRestrictRightFac.inv.app (F.induceRight M) ≫
          F.derivedRestrictRight.map (F.derivedInduceRightFac.inv.app M) := by
  simp [DGFunctor.derivedInduceRightUnit, DGFunctor.derivedRightUnitFac]
  rfl

private theorem DGFunctor.derivedInduceRightCounit_app (F : DGFunctor C D)
    (N : D.RightModule) :
    F.derivedInduceRightCounit.app (D.rightModuleQuasiIso.Q.obj N) =
      F.derivedInduceRight.map (F.derivedRestrictRightFac.hom.app N) ≫
        F.derivedInduceRightFac.hom.app (F.restrictRight N) ≫
          D.rightModuleQuasiIso.Q.map (F.induceRightCounitHom N) := by
  simp [DGFunctor.derivedInduceRightCounit, DGFunctor.derivedRightCounitFac]
  rfl

private theorem DGFunctor.derivedRightAdjunctionUnitRoof_triangle (F : DGFunctor C D)
    (N : D.RightModule) :
    F.derivedRightAdjunctionUnitRoof.app (F.restrictRight N) ≫
      C.rightModuleQuasiIso.Q.map (F.restrictRightMap (F.induceRightCounitHom N)) = 𝟙 _ := by
  simp only [DGFunctor.derivedRightAdjunctionUnitRoof, NatTrans.comp_app, whiskerRight_app,
    DGFunctor.induceRightUnitRoofNatTrans]
  rw [Category.assoc, ← Functor.map_comp, F.induceRight_triangle_restrict]
  exact (barResolutionAugIso C).inv_hom_id_app _

private theorem DGFunctor.derivedInduceRight_right_triangle (F : DGFunctor C D) :
    whiskerLeft F.derivedRestrictRight F.derivedInduceRightUnit ≫
      (Functor.associator _ _ _).inv ≫
      whiskerRight F.derivedInduceRightCounit F.derivedRestrictRight =
      NatTrans.id (F.derivedRestrictRight ⋙ 𝟭 C.DerivedRightModules) := by
  apply Localization.natTrans_ext D.rightModuleQuasiIso.Q D.rightModuleQuasiIso
  intro N
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
    Functor.associator_inv_app, Category.id_comp]
  change F.derivedInduceRightUnit.app (F.derivedRestrictRight.obj (D.rightModuleQuasiIso.Q.obj N)) ≫
    F.derivedRestrictRight.map (F.derivedInduceRightCounit.app (D.rightModuleQuasiIso.Q.obj N)) = _
  erw [F.derivedInduceRightCounit_app, Functor.map_comp,
    ← F.derivedInduceRightUnit.naturality_assoc (F.derivedRestrictRightFac.hom.app N)]
  erw [F.derivedInduceRightUnit_app (F.restrictRight N)]
  simp only [Functor.id_map, Functor.map_comp, Category.assoc]
  let R := F.derivedRestrictRight
  let α := F.derivedInduceRightFac
  let β := F.derivedRestrictRightFac
  erw [← R.map_comp_assoc (α.inv.app (F.restrictRight N)) (α.hom.app (F.restrictRight N)),
    α.inv_hom_id_app, R.map_id, Category.id_comp,
    ← β.inv.naturality (F.induceRightCounitHom N)]
  change _ ≫ F.derivedRightAdjunctionUnitRoof.app (F.restrictRight N) ≫
    (C.rightModuleQuasiIso.Q.map (F.restrictRightMap (F.induceRightCounitHom N)) ≫ _) = _
  erw [← Category.assoc (F.derivedRightAdjunctionUnitRoof.app _),
    F.derivedRightAdjunctionUnitRoof_triangle, Category.id_comp, Iso.hom_inv_id_app]
  rfl

private theorem DGFunctor.derivedInduceRight_left_triangle_iso (F : DGFunctor C D)
    (M : C.RightModule) : IsIso
      (F.derivedInduceRight.map (F.derivedInduceRightUnit.app (C.rightModuleQuasiIso.Q.obj M)) ≫
        F.derivedInduceRightCounit.app
          (F.derivedInduceRight.obj (C.rightModuleQuasiIso.Q.obj M))) := by
  let α := F.derivedInduceRightFac
  have h : (F.derivedInduceRight.map (F.derivedInduceRightUnit.app
      (C.rightModuleQuasiIso.Q.obj M)) ≫ F.derivedInduceRightCounit.app
        (F.derivedInduceRight.obj (C.rightModuleQuasiIso.Q.obj M))) ≫ α.hom.app M =
      F.derivedInduceRight.map ((barResolutionAugIso C).inv.app M) ≫
        α.hom.app M.barResolution ≫
          D.rightModuleQuasiIso.Q.map
            (F.induceRightFunctor.map (F.induceRightUnitRoof M) ≫
              F.induceRightCounitHom (F.induceRight M)) := by
    erw [Category.assoc, ← F.derivedInduceRightCounit.naturality (α.hom.app M),
      F.derivedInduceRightCounit_app, F.derivedInduceRightUnit_app]
    simp only [Functor.comp_map, Functor.map_comp, Category.assoc]
    let L := F.derivedInduceRight
    let R := F.derivedRestrictRight
    let β := F.derivedRestrictRightFac
    erw [← L.map_comp_assoc (R.map (α.inv.app M)) (R.map (α.hom.app M)),
      ← R.map_comp, α.inv_hom_id_app, R.map_id, L.map_id, Category.id_comp]
    erw [← L.map_comp_assoc (β.inv.app (F.induceRight M)) (β.hom.app (F.induceRight M)),
      β.inv_hom_id_app, L.map_id, Category.id_comp]
    simp only [DGFunctor.derivedRightAdjunctionUnitRoof, NatTrans.comp_app, whiskerRight_app,
      DGFunctor.induceRightUnitRoofNatTrans, Functor.map_comp, Category.assoc]
    erw [α.hom.naturality_assoc (F.induceRightUnitRoof M)]
    rfl
  let e := F.derivedInduceRight.map (F.derivedInduceRightUnit.app
    (C.rightModuleQuasiIso.Q.obj M)) ≫ F.derivedInduceRightCounit.app
      (F.derivedInduceRight.obj (C.rightModuleQuasiIso.Q.obj M))
  have := D.rightModuleQuasiIso.Q_inverts _ (F.induceRight_triangle_induce_quasiIso M)
  have : IsIso (e ≫ α.hom.app M) := by
    erw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right e (α.hom.app M)

private theorem left_composite_idempotent {A B : Type*} [Category A] [Category B]
    (L : A ⥤ B) (R : B ⥤ A) (η : 𝟭 A ⟶ L ⋙ R) (ε : R ⋙ L ⟶ 𝟭 B)
    (hR : ∀ Y, η.app (R.obj Y) ≫ R.map (ε.app Y) = 𝟙 _) (X : A) :
    let e := L.map (η.app X) ≫ ε.app (L.obj X)
    e ≫ e = e := by
  dsimp only
  have h₁ := ε.naturality_assoc (L.map (η.app X)) (ε.app (L.obj X))
  have h₂ := (η.naturality (η.app X)).symm
  have h₃ := ε.naturality (ε.app (L.obj X))
  simp only [Functor.id_map, Functor.comp_map, Functor.id_obj, Functor.comp_obj] at h₁ h₂ h₃
  rw [Category.assoc, ← h₁, ← L.map_comp_assoc, h₂, L.map_comp, Category.assoc, ← h₃,
    ← L.map_comp_assoc (η.app (R.obj (L.obj X))) (R.map (ε.app (L.obj X))),
    hR, L.map_id, Category.id_comp]

/-- The derived two-sided bar extension is left adjoint to restriction on the
localized bigraded module categories (X l.4330–4332). -/
def DGFunctor.derivedInduceRightAdjunction (F : DGFunctor C D) :
    F.derivedInduceRight ⊣ F.derivedRestrictRight :=
  Adjunction.mkOfUnitCounit
    { unit := F.derivedInduceRightUnit
      counit := F.derivedInduceRightCounit
      right_triangle := F.derivedInduceRight_right_triangle
      left_triangle := by
        apply Localization.natTrans_ext C.rightModuleQuasiIso.Q C.rightModuleQuasiIso
        intro M
        simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
          Functor.associator_hom_app, Category.id_comp]
        have := F.derivedInduceRight_left_triangle_iso M
        have hR (Y : D.DerivedRightModules) : F.derivedInduceRightUnit.app
            (F.derivedRestrictRight.obj Y) ≫
              F.derivedRestrictRight.map (F.derivedInduceRightCounit.app Y) = 𝟙 _ := by
          simpa using NatTrans.congr_app F.derivedInduceRight_right_triangle Y
        exact (cancel_mono _).mp
          ((left_composite_idempotent _ _ _ _ hR (C.rightModuleQuasiIso.Q.obj M)).trans
            (Category.id_comp _).symm) }

instance (F : DGFunctor C D) : F.derivedInduceRight.IsLeftAdjoint :=
  F.derivedInduceRightAdjunction.isLeftAdjoint

instance (F : DGFunctor C D) : F.derivedRestrictRight.IsRightAdjoint :=
  F.derivedInduceRightAdjunction.isRightAdjoint

/-- The module representing maps into the realized unit is the localized
restriction of the target representable. Its value at `a` before localization
is the actual complex `D.Hom (F.obj a) one` (X l.4330–4332, 4342–4343). -/
def DGFunctor.derivedAdjointOnRepresentable (F : DGFunctor C D) (one : D.Obj) :
    F.derivedInduceRight.op ⋙ CategoryTheory.yoneda.obj (D.derivedRepresentable one) ≅
      CategoryTheory.yoneda.obj
        (C.rightModuleQuasiIso.Q.obj (F.restrictRight (D.coyoneda one))) :=
  (F.derivedInduceRightAdjunction.compYonedaIso.app (D.derivedRepresentable one)).symm ≪≫
    CategoryTheory.yoneda.mapIso (F.derivedRestrictRightFac.app (D.coyoneda one))

end ExoticS4.DGCat
