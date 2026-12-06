module

public import ExoticS4.Lib.Annular.DerivedModules
public import ExoticS4.Lib.Homological.DGCat.RightBarCone
public import ExoticS4.Lib.Strict.BarRightUnit
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# The perverse fiber of a cut coefficient

Given the left dg module on the geometric annulus supplied by the weight-zero
disk action, derive its pairing with right modules. On a representable the
result recovers the given coefficient, including its internal grading
(X 3934–3938, 3982–3996, 4294–4302).
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular

open CategoryTheory DGCat

variable {k : Type} [Field k] {C : DGCat k} {A B : GComplex k}

/-- Map on one perverse cohomology group, forgetting the internal grading. -/
def perverseMap (f : GComplex.Hom A B) (n : ℤ) :
    ↥(A.Hδ n) →ₗ[k] ↥(B.Hδ n) :=
  f.mapH.restrict fun _ hx => f.mapH_mem_Hδ hx

/-- Lift a homogeneous diagonal class along a quasi-isomorphism. -/
theorem perverseMap_surjective (f : GComplex.Hom A B) (hf : f.QuasiIso)
    (n : ℤ) (y : B.Hδ n) : ∃ x, perverseMap f n x = y :=
  let ⟨_x, hx⟩ := hf.2 y.val
  let ⟨z, hz, he⟩ := f.exists_mem_Hδ_of_mapH_mem (hx.symm ▸ y.property)
  ⟨⟨z, hz⟩, Subtype.ext (he.trans hx)⟩

/-- A quasi-isomorphism induces an isomorphism in each perverse degree. -/
def perverseIso (f : GComplex.Hom A B) (hf : f.QuasiIso) (n : ℤ) :
    ModuleCat.of k ↥(A.Hδ n) ≅ ModuleCat.of k ↥(B.Hδ n) :=
  (LinearEquiv.ofBijective (perverseMap f n)
    ⟨fun _ _ h => Subtype.ext (hf.1 (congrArg Subtype.val h)), perverseMap_surjective f hf n⟩
    ).toModuleIso

variable (L : C.LeftModule) (n : ℤ)

/-- The two-sided bar paired with the cut coefficient, in perverse degree `n`. -/
def cutBarFiber : C.RightModule ⥤ ModuleCat k where
  obj M := ModuleCat.of k ↥((barTensor M L).Hδ n)
  map f := ModuleCat.ofHom (perverseMap (barMapRight f L) n)
  map_id M := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
    ((GComplex.Hom.mapH_congr (ψ := GComplex.Hom.id _)
      (barMapRight_id (𝟙 M) (fun _ _ => rfl) L) x.val).trans (GComplex.Hom.mapH_id _ _)))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
    ((GComplex.Hom.mapH_congr (ψ := (barMapRight g L).comp (barMapRight f L))
      (fun z => (barMapRight_comp g f (f ≫ g) (fun _ _ => rfl) L z).symm) x.val).trans
        (GComplex.Hom.mapH_comp _ _ _)))

/-- A quasi-isomorphism of right modules is inverted by the cut pairing. -/
theorem cutBarFiber_inverts : C.rightModuleQuasiIso.IsInvertedBy (cutBarFiber L n) :=
  fun _ _ f hf => (perverseIso (barMapRight f L) (barMapRight_quasiIso f L hf) n).isIso_hom

/-- The fiber on the actual localization used by `AugmentedHeart.inclusion`. -/
def derivedCutFiber : C.DerivedRightModules ⥤ ModuleCat k :=
  Localization.lift (cutBarFiber L n) (cutBarFiber_inverts L n) C.rightModuleQuasiIso.Q

/-- Derived co-Yoneda computes the fiber of every represented label (X 4295–4296). -/
def derivedCutFiberRepresentable (a : C.Obj) :
    (derivedCutFiber L n).obj (C.derivedRepresentable a) ≅ ModuleCat.of k ↥((L.obj a).Hδ n) :=
  (Localization.fac (cutBarFiber L n) (cutBarFiber_inverts L n) C.rightModuleQuasiIso.Q).app
    (C.coyoneda a) ≪≫ perverseIso (coyonedaAug L a) (coyonedaAug_quasiIso L a) n

end ExoticS4.Annular
