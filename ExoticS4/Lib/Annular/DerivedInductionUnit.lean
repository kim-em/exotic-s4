module

public import ExoticS4.Lib.Annular.DerivedInduction
public import ExoticS4.Lib.Homological.DGCat.RelativeBarCounit

/-!
# The unit roof for derived induction

The arrow to the restricted induced module uses the diagonal bar resolution.
It applies the dg functor to the last factor of each word (X l.4330–4332).
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat

open CategoryTheory Strict TensorProduct

set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {C D : DGCat k}

/-- The right-module bar resolution obtained using the source diagonal
(X l.4330–4332). -/
def RightModule.barResolution (M : C.RightModule) : C.RightModule :=
  (Bimodule.diagonal C).tensorRight M

/-- Evaluation on the source diagonal is an actual right-module map
(X l.4330–4332). -/
def RightModule.barResolutionAug (M : C.RightModule) : M.barResolution ⟶ M where
  app a := yonedaAug M a
  natural a b f x := LinearMap.congr_fun (Bimodule.yonedaAug_pre M a b f) x

/-- The augmentation is a weak equivalence at every source object
(X l.4330–4332). -/
theorem RightModule.barResolutionAug_quasiIso (M : C.RightModule) :
    C.rightModuleQuasiIso M.barResolutionAug :=
  yonedaAug_quasiIso M

/-- The map on the left representable used for the unit of induction. Its
last factor is the original dg functor on all bidegrees (X l.4330–4332). -/
def DGFunctor.leftRepresentableMap (F : DGFunctor C D) (a : C.Obj) :
    (C.yoneda a).Hom (F.restrictLeft (D.yoneda (F.obj a))) where
  app b := F.map a b
  natural b c f x := F.map_comp a b c x f

/-- The map from the diagonal bar resolution to the restricted induced
module (X l.4330–4332). -/
def DGFunctor.induceRightUnitRoof (F : DGFunctor C D) (M : C.RightModule) :
    M.barResolution ⟶ F.restrictRight (F.induceRight M) where
  app a := barMap M (F.leftRepresentableMap a)
  natural a b f x := by
    let L := F.restrictLeft (D.yoneda (F.obj a))
    let L' := F.restrictLeft (D.yoneda (F.obj b))
    let pre := fun c => (C.compL a b c).flip f
    let pre' := fun c => (D.compL (F.obj a) (F.obj b) (F.obj c)).flip ((F.map a b).f f)
    change barMapV false M (L := C.yoneda a) (L' := L) (fun c => (F.map a c).f)
      (barMapV false M (L := C.yoneda b) (L' := C.yoneda a) pre x) =
        barMapV false M (L := L') (L' := L) pre'
          (barMapV false M (L := C.yoneda b) (L' := L') (fun c => (F.map b c).f) x)
    exact (barMapV_comp false false M (L := C.yoneda b) (L' := C.yoneda a) (L'' := L)
      (fun c => (F.map a c).f) pre x).trans
      ((congrArg (fun g => barMapV false M (L := C.yoneda b) (L' := L) g x)
        (funext fun c => LinearMap.ext fun y => F.map_comp a b c f y)).trans
          (barMapV_comp false false M (L := C.yoneda b) (L' := L') (L'' := L)
            pre' (fun c => (F.map b c).f) x).symm)

/-- The unit sends a length-zero word to the word with the same coefficient
and the image of its final arrow (X l.4330–4332). -/
theorem DGFunctor.induceRightUnitRoof_pair (F : DGFunctor C D) (M : C.RightModule)
    (a b : C.Obj) (m : (M.obj b).V) (f : (C.Hom a b).V) :
    ((F.induceRightUnitRoof M).app a).f ((barPair M (C.yoneda a) b).f (m ⊗ₜ[k] f)) =
      (barPair M (F.restrictLeft (D.yoneda (F.obj a))) b).f (m ⊗ₜ[k] (F.map a b).f f) :=
  barMap_pair M (F.leftRepresentableMap a) b m f

/-- Evaluate the induced restriction at one target object by pushing the bar
forward and applying its co-Yoneda augmentation (X l.4330–4332). -/
def DGFunctor.induceRightCounitApp (F : DGFunctor C D) (N : D.RightModule) (a : D.Obj) :
    GComplex.Hom ((F.induceRight (F.restrictRight N)).obj a) (N.obj a) :=
  (yonedaAug N a).comp (F.restrictedBarComparison N (D.yoneda a))

/-- The counit kills the strictly positive bar layers (X l.4330–4332). -/
theorem DGFunctor.induceRightCounitApp_succ (F : DGFunctor C D) (N : D.RightModule)
    (a : D.Obj) (s : ℕ)
    (x : (barLayer (F.restrictRight N) (F.restrictLeft (D.yoneda a)) (s + 1)).V) :
    (F.induceRightCounitApp N a).f
      (barLayerIncl (F.restrictRight N) (F.restrictLeft (D.yoneda a)) (s + 1) x) = 0 := by
  change (yonedaAug N a).f
    ((F.restrictedBarComparison N (D.yoneda a)).f
      (barLayerIncl (F.restrictRight N) (F.restrictLeft (D.yoneda a)) (s + 1) x)) = 0
  rw [DGFunctor.restrictedBarComparison, F.pushBarTensor_incl, yonedaAug_incl_succ]

/-- The counit evaluates a length-zero pair by the original right action
(X l.4330–4332). -/
theorem DGFunctor.induceRightCounitApp_pair (F : DGFunctor C D) (N : D.RightModule)
    (a : D.Obj) (b : C.Obj) (m : (N.obj (F.obj b)).V) (f : (D.Hom a (F.obj b)).V) :
    (F.induceRightCounitApp N a).f
      ((barPair (F.restrictRight N) (F.restrictLeft (D.yoneda a)) b).f (m ⊗ₜ[k] f)) =
        N.actR a (F.obj b) m f :=
  (congrArg (yonedaAug N a).f (F.restrictedBarComparison_pair N (D.yoneda a) b m f)).trans
    ((yonedaAugV_incl N a 0 _).trans (yonedaAug0_gen N a (F.obj b) m f))

/-- The bar evaluation is equivariant for every target arrow
(X l.4330–4332). -/
def DGFunctor.induceRightCounitHom (F : DGFunctor C D) (N : D.RightModule) :
    F.induceRight (F.restrictRight N) ⟶ N where
  app := F.induceRightCounitApp N
  natural a b f x := by
    let M := F.restrictRight N
    let L := F.restrictLeft (D.yoneda a)
    let L' := F.restrictLeft (D.yoneda b)
    let g := fun c => (D.compL a b (F.obj c)).flip f
    let ea := F.induceRightCounitApp N a
    let eb := F.induceRightCounitApp N b
    suffices h : ea.f ∘ₗ barMapV false M (L := L') (L' := L) g =
        (N.actR a b).flip f ∘ₗ eb.f from LinearMap.congr_fun h x
    refine barTensor_ext fun s y => ?_
    change ea.f (barMapV false M (L := L') (L' := L) g (barLayerIncl M L' s y)) =
      N.actR a b (eb.f (barLayerIncl M L' s y)) f
    erw [barMapV_incl false M (L := L') (L' := L) g s y]
    cases s with
    | zero =>
      refine LinearMap.congr_fun (layerW_ext
        (f := ea.f ∘ₗ barLayerIncl M L 0 ∘ₗ mapLayerW false M g)
        (g := (N.actR a b).flip f ∘ₗ eb.f ∘ₗ barLayerIncl M L' 0) fun c m p => ?_) y
      change ea.f (barLayerIncl M L 0 (mapLayerW false M g (layerGen M L'.obj c m p))) =
        N.actR a b (eb.f (barLayerIncl M L' 0 (layerGen M L'.obj c m p))) f
      erw [mapLayerW_gen, par_false]
      exact (F.induceRightCounitApp_pair N a c m (g c p)).trans
        ((N.actR_actR a b (F.obj c) f p m).symm.trans
          (congrArg ((N.actR a b).flip f) (F.induceRightCounitApp_pair N b c m p).symm))
    | succ s =>
      exact (F.induceRightCounitApp_succ N a s _).trans
        ((congrArg ((N.actR a b).flip f) (F.induceRightCounitApp_succ N b s y)).trans
          (map_zero ((N.actR a b).flip f))).symm

/-- The right triangle holds on the bar resolution before localization
(X l.4330–4332). -/
theorem DGFunctor.induceRight_triangle_restrict (F : DGFunctor C D) (N : D.RightModule) :
    F.induceRightUnitRoof (F.restrictRight N) ≫
        F.restrictRightMap (F.induceRightCounitHom N) =
      (F.restrictRight N).barResolutionAug := by
  refine RightModule.Hom.ext_apply fun a x => ?_
  let M := F.restrictRight N
  let L := C.yoneda a
  let L' := F.restrictLeft (D.yoneda (F.obj a))
  let η := F.leftRepresentableMap a
  let ε := F.induceRightCounitApp N (F.obj a)
  suffices h : ε.f ∘ₗ (barMap M η).f = (yonedaAug M a).f from LinearMap.congr_fun h x
  refine barTensor_ext fun s y => ?_
  change ε.f (barMapV false M (L := L) (L' := L') (fun c => (η.app c).f)
      (barLayerIncl M L s y)) = (yonedaAug M a).f (barLayerIncl M L s y)
  cases s with
  | zero =>
    refine LinearMap.congr_fun (layerW_ext
      (f := ε.f ∘ₗ (barMap M η).f ∘ₗ barLayerIncl M L 0)
      (g := (yonedaAug M a).f ∘ₗ barLayerIncl M L 0) fun b m f => ?_) y
    change ε.f ((barMap M η).f ((barPair M L b).f (m ⊗ₜ[k] f))) =
      (yonedaAug M a).f (barLayerIncl M L 0 (layerGen M L.obj b m f))
    exact (congrArg ε.f (barMap_pair M η b m f)).trans
      ((F.induceRightCounitApp_pair N (F.obj a) b m ((η.app b).f f)).trans
        ((yonedaAugV_incl M a 0 _).trans (yonedaAug0_gen M a b m f)).symm)
  | succ s =>
    erw [barMapV_incl false M (L := L) (L' := L') _ (s + 1) y]
    exact (F.induceRightCounitApp_succ N (F.obj a) s _).trans
      (yonedaAug_incl_succ M a s y).symm

end ExoticS4.DGCat
