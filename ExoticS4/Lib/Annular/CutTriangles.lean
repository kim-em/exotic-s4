module

public import ExoticS4.Lib.Annular.CutFiber
public import ExoticS4.Lib.Homological.Filtration
public import ExoticS4.Lib.Homological.DGCat.TensorLeftCone
public import Mathlib.Algebra.Homology.ExactSequence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Homologicality on geometric cones

The derived cut fiber is homological on a geometric perfect category as
soon as its realization carries the first two arrows of each distinguished
triangle to a localized right-module cone pair (X 4214–4222, 4294–4298).
This condition on the realization is independent of the cut coefficient.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DGCat TensorProduct

variable {k : Type} [Field k] {C : DGCat k} {M N : C.RightModule}

/-- The specified second arrow of the right-module cone triangle. -/
def moduleConeInclusion (f : M.Hom N) : N.Hom (RightModule.cone f) where
  app a := GComplex.coneIncl (f.app a)
  natural a b u x := by
    change (0, N.actR a b x u) = TensorProduct.lift (M.coneAct N a b)
      (((0, x) : (M.obj b).V × (N.obj b).V) ⊗ₜ[k] u)
    simp [RightModule.coneAct_apply, TensorProduct.lift.tmul]

/-- The bar cone comparison carries the given inclusion to the cone inclusion. -/
theorem rightBarCone_inclusion (f : M.Hom N) (L : C.LeftModule) (x : (barTensor N L).V) :
    (rightBarCone f L).f ((barMapRight (moduleConeInclusion f) L).f x) =
      (GComplex.coneIncl (barMapRight f L)).f x := by
  let i (c : C.Obj) : (N.obj c).V →ₗ[k] ((RightModule.cone f).obj c).V := LinearMap.inr k _ _
  have fst : (fun c => rightConeFst f c ∘ₗ i c) = 0 := funext fun _ => LinearMap.ext fun _ => rfl
  have snd : (fun c => rightConeSnd f c ∘ₗ i c) = fun _ => LinearMap.id := rfl
  have z : barMapFirst (M := N) (M' := M) 0 L = 0 := (barMapFirstLinear N M L).map_zero
  have hf : barMapFirst (rightConeFst f) L ∘ₗ barMapFirst i L = 0 := by
    rw [barMapFirst_comp, fst, z]
  have hs : barMapFirst (rightConeSnd f) L ∘ₗ barMapFirst i L = LinearMap.id := by
    rw [barMapFirst_comp, snd, barMapFirst_id]
  rw [Strict.Bimodule.barMapRight_first]
  exact Prod.ext (LinearMap.congr_fun hf x) (LinearMap.congr_fun hs x)

private theorem coneIncl_image_zero {A B : GComplex k} (f : GComplex.Hom A B) (x : A.H) :
    (GComplex.coneIncl f).mapH (f.mapH x) = 0 := by
  obtain ⟨u, hu, rfl⟩ := GComplex.exists_cls x
  rw [f.mapH_cls, GComplex.Hom.mapH_cls, GComplex.cls_eq_zero_iff_exists]
  exact ⟨(u, 0), by simp [hu, GComplex.coneIncl]⟩

/-- Exactness on the two actual module maps before localization, in every
perverse degree. -/
theorem cutBar_exact (f : M.Hom N) (L : C.LeftModule) (n : ℤ) :
    Function.Exact ((cutBarFiber L n).map f) ((cutBarFiber L n).map (moduleConeInclusion f)) := by
  let b := barMapRight f L
  let i := barMapRight (moduleConeInclusion f) L
  let e := rightBarCone f L
  have comp (y : (barTensor N L).H) : e.mapH (i.mapH y) = (GComplex.coneIncl b).mapH y :=
    (GComplex.Hom.mapH_comp e i y).symm.trans
      (GComplex.Hom.mapH_congr (rightBarCone_inclusion f L) y)
  intro y
  constructor
  · intro hy
    have hi : i.mapH y.val = 0 := congrArg Subtype.val hy
    obtain ⟨x, hx⟩ := GComplex.exists_mapH_eq_of_coneIncl b
      ((comp y.val).symm.trans (hi ▸ map_zero _))
    obtain ⟨z, hz, he⟩ := b.exists_mem_Hδ_of_mapH_mem (hx.symm ▸ y.property)
    exact ⟨⟨z, hz⟩, Subtype.ext (he.trans hx)⟩
  · rintro ⟨x, rfl⟩
    exact Subtype.ext ((e.quasiIso_of_bijective (rightBarCone_bijective f L)).1
      ((comp (b.mapH x.val)).trans ((coneIncl_image_zero b x.val).trans (map_zero _).symm)))

section Realization

open ComposableArrows
open scoped ZeroObject

variable {T : Type*} [Category* T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ m : ℤ, (shiftFunctor T m).Additive] [Pretriangulated T]
  (J : T ⥤ C.DerivedRightModules)

/-- Exactness input on the geometric Yoneda realization. The two squares
are in the localization and are independent of every coefficient module. -/
def RealizesConePairs : Prop :=
  ∀ (t : Triangle T), t ∈ distTriang T → ∃ (M N : C.RightModule) (f : M.Hom N),
    Nonempty (mk₂ (J.map t.mor₁) (J.map t.mor₂) ≅
      mk₂ (C.rightModuleQuasiIso.Q.map f) (C.rightModuleQuasiIso.Q.map (moduleConeInclusion f)))

variable {J} (cones : RealizesConePairs J) (L : C.LeftModule) (n : ℤ)

include cones in
private theorem cutPair_exact (t : Triangle T) (ht : t ∈ distTriang T) :
    (mk₂ ((J ⋙ derivedCutFiber L n).map t.mor₁) ((J ⋙ derivedCutFiber L n).map t.mor₂)).Exact := by
  obtain ⟨M, N, f, ⟨e⟩⟩ := cones t ht
  let F := derivedCutFiber L n
  let Q := C.rightModuleQuasiIso.Q
  let i := moduleConeInclusion f
  let d := Localization.fac (cutBarFiber L n) (cutBarFiber_inverts L n) Q
  let s : mk₂ (F.map (Q.map f)) (F.map (Q.map i)) ≅
      mk₂ ((cutBarFiber L n).map f) ((cutBarFiber L n).map i) :=
    isoMk₂ (d.app M) (d.app N) (d.app _) (d.hom.naturality f) (d.hom.naturality i)
  have h := cutBar_exact f L n
  have w : (cutBarFiber L n).map f ≫ (cutBarFiber L n).map i = 0 :=
    ModuleCat.hom_ext (LinearMap.ext fun x => (h _).2 ⟨x, rfl⟩)
  exact exact_of_iso ((F.mapComposableArrowsObjMk₂Iso _ _).symm ≪≫
    (F.mapComposableArrows 2).mapIso e ≪≫ F.mapComposableArrowsObjMk₂Iso _ _ ≪≫ s).symm
    (exact₂_mk _ w ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 h))

include cones in
/-- The homological augmentation for #842, on any geometric realization of
cone pairs, without assuming homologicality of the fiber (X 4294–4298). -/
theorem geometricCut_isHomological : (J ⋙ derivedCutFiber L n).IsHomological := by
  let F := J ⋙ derivedCutFiber L n
  have w := (cutPair_exact cones L n (contractibleTriangle (0 : T))
    (contractible_distinguished _)).toIsComplex.zero 0
  change F.map (𝟙 (0 : T)) ≫ F.map (0 : (0 : T) ⟶ 0) = 0 at w
  have z : IsZero (F.obj 0) := (IsZero.iff_id_eq_zero _).2 (by
    simpa only [← (isZero_zero T).eq_of_src (𝟙 _) 0, F.map_id, Category.id_comp] using w)
  let : F.PreservesZeroMorphisms := F.preservesZeroMorphisms_of_map_zero_object z.isoZero
  exact { exact := fun t ht =>
      (ShortComplex.exact_iff_exact_toComposableArrows _).2 (cutPair_exact cones L n t ht)
    : F.IsHomological }

end Realization

end ExoticS4.Annular
