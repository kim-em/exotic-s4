module

public import ExoticS4.Lib.Annular.DerivedModules
public import ExoticS4.Lib.Homological.DGCat.ConeComposition
public import ExoticS4.Lib.Homological.DGCat.RestrictionBound

/-!
# Induction on the derived module model for realization

Given a dg functor, its extension to right modules is the two-sided bar with the
target diagonal restricted along that functor. The co-Yoneda augmentation
identifies the induced representable with the representable of the image
(X l.4330–4332).
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat

open CategoryTheory Strict TensorProduct

variable {k : Type} [Field k] {C D : DGCat k}

/-- Right-module maps are determined by their values. -/
theorem RightModule.Hom.ext_apply {M N : C.RightModule} {f g : M.Hom N}
    (h : ∀ a x, (f.app a).f x = (g.app a).f x) : f = g := by
  cases f
  cases g
  congr 1
  funext a
  exact GComplex.Hom.ext (LinearMap.ext (h a))

/-- Tensoring a right-module map respects the two-sided bar's exterior action
(X l.253–258, 4330–4332). -/
def _root_.ExoticS4.Strict.Bimodule.tensorRightMap (P : Bimodule D C) {M N : C.RightModule}
    (f : M.Hom N) : (P.tensorRight M).Hom (P.tensorRight N) where
  app a := barMapRight f (P.left a)
  natural a b g x := by
    change (barMapRight f (P.left a)).f
      (TensorProduct.lift (P.barActR M a b) (x ⊗ₜ g)) =
        TensorProduct.lift (P.barActR N a b) ((barMapRight f (P.left b)).f x ⊗ₜ g)
    simp only [TensorProduct.lift.tmul, Bimodule.barActR_apply]
    exact barMapRight_barMapV f false (L := P.left b) (L' := P.left a)
      (fun d => ((P.right d).actR a b).flip g) x

/-- The two-sided bar `M ⊗ᴸ_C D(-, F-)` on right modules (X l.4330–4332). -/
def DGFunctor.induceRightFunctor (F : DGFunctor C D) : C.RightModule ⥤ D.RightModule where
  obj := F.induceRight
  map f := ((Bimodule.diagonal D).restrictTarget F).tensorRightMap f
  map_id M := RightModule.Hom.ext_apply fun _ x =>
    barMapRight_id (𝟙 M) (fun _ _ => rfl) _ x
  map_comp f g := RightModule.Hom.ext_apply fun _ x =>
    (barMapRight_comp g f (f ≫ g) (fun _ _ => rfl) _ x).symm

/-- Restriction reads both the component of a map and the corresponding action at
the image object (X l.4330–4332). -/
def DGFunctor.restrictRightFunctor (F : DGFunctor C D) : D.RightModule ⥤ C.RightModule where
  obj := F.restrictRight
  map f := F.restrictRightMap f
  map_id _ := RightModule.Hom.ext_apply fun _ _ => rfl
  map_comp _ _ := RightModule.Hom.ext_apply fun _ _ => rfl

/-- Induction inverts the source quasi-isomorphisms after localization (X l.4330–4332). -/
theorem DGFunctor.induceRight_inverts (F : DGFunctor C D) :
    C.rightModuleQuasiIso.IsInvertedBy (F.induceRightFunctor ⋙ D.rightModuleQuasiIso.Q) :=
  fun _ _ f hf => D.rightModuleQuasiIso.Q_inverts (F.induceRightFunctor.map f)
    (fun _ => barMapRight_quasiIso f _ hf)

/-- Restriction inverts the target quasi-isomorphisms after localization (X l.4330–4332). -/
theorem DGFunctor.restrictRight_inverts (F : DGFunctor C D) :
    D.rightModuleQuasiIso.IsInvertedBy (F.restrictRightFunctor ⋙ C.rightModuleQuasiIso.Q) :=
  fun _ _ f hf => C.rightModuleQuasiIso.Q_inverts (F.restrictRightFunctor.map f)
    (fun a => hf (F.obj a))

/-- The bar induction on derived right modules (X l.4330–4332). -/
def DGFunctor.derivedInduceRight (F : DGFunctor C D) : C.DerivedRightModules ⥤
    D.DerivedRightModules :=
  Localization.lift _ F.induceRight_inverts C.rightModuleQuasiIso.Q

/-- Restriction on derived right modules (X l.4330–4332). -/
def DGFunctor.derivedRestrictRight (F : DGFunctor C D) : D.DerivedRightModules ⥤
    C.DerivedRightModules :=
  Localization.lift _ F.restrictRight_inverts D.rightModuleQuasiIso.Q

/-- Derived induction agrees with applying the two-sided bar before localization
(X l.4330–4332). -/
def DGFunctor.derivedInduceRight_fac (F : DGFunctor C D) :
    C.rightModuleQuasiIso.Q ⋙ F.derivedInduceRight ≅
      F.induceRightFunctor ⋙ D.rightModuleQuasiIso.Q :=
  Localization.fac _ F.induceRight_inverts C.rightModuleQuasiIso.Q

/-- Derived restriction agrees with restriction before localization (X l.4330–4332). -/
def DGFunctor.derivedRestrictRight_fac (F : DGFunctor C D) :
    D.rightModuleQuasiIso.Q ⋙ F.derivedRestrictRight ≅
      F.restrictRightFunctor ⋙ C.rightModuleQuasiIso.Q :=
  Localization.fac _ F.restrictRight_inverts D.rightModuleQuasiIso.Q

/-- Co-Yoneda evaluation of an induced representable as a right-module map
(X l.4330–4332). -/
def DGFunctor.induceRightRepresentableAug (F : DGFunctor C D) (c : C.Obj) :
    (F.induceRight (C.coyoneda c)).Hom (D.coyoneda (F.obj c)) :=
  ((Bimodule.diagonal D).restrictTarget F).rightUnitHom.right c

/-- The augmentation is an objectwise quasi-isomorphism (X l.4330–4332). -/
theorem DGFunctor.induceRightRepresentableAug_quasiIso (F : DGFunctor C D) (c : C.Obj) :
    D.rightModuleQuasiIso (F.induceRightRepresentableAug c) :=
  fun a => Bimodule.rightUnitHom_quasiIso ((Bimodule.diagonal D).restrictTarget F) a c

/-- The length-zero pairing is sent to the target composition, which fixes the
identity normalization on representable generators (X l.4330–4332). -/
theorem DGFunctor.induceRightRepresentableAug_pair (F : DGFunctor C D) (a : D.Obj)
    (b c : C.Obj) (f : (C.Hom b c).V) (g : (D.Hom a (F.obj b)).V) :
    let P := (Bimodule.diagonal D).restrictTarget F
    ((F.induceRightRepresentableAug c).app a).f
      ((barPair (C.coyoneda c) (P.left a) b).f (f ⊗ₜ[k] g)) =
        (D.comp a (F.obj b) (F.obj c)).f ((F.map b c).f f ⊗ₜ[k] g) :=
  Bimodule.rightUnitHom_pair ((Bimodule.diagonal D).restrictTarget F) a c b f g

/-- Induction extends the dg object assignment on the representing objects of the
derived module categories (X l.4330–4332). -/
def DGFunctor.derivedInduceRightRepresentable (F : DGFunctor C D) (c : C.Obj) :
    F.derivedInduceRight.obj (C.derivedRepresentable c) ≅ D.derivedRepresentable (F.obj c) :=
  let aug : F.induceRight (C.coyoneda c) ⟶ D.coyoneda (F.obj c) :=
    F.induceRightRepresentableAug c
  F.derivedInduceRight_fac.app (C.coyoneda c) ≪≫
    @asIso _ _ _ _ (D.rightModuleQuasiIso.Q.map aug)
      (D.rightModuleQuasiIso.Q_inverts aug (F.induceRightRepresentableAug_quasiIso c))

end ExoticS4.DGCat
