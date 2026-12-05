/-
Naturality of the bar left unit, Route S K.0.
Paper F l.214-216, 606-662; X l.253-258.
-/
module

public import ExoticS4.Lib.Strict.BarComposeMap

/-!
# The natural left unit of bar composition

Co-Yoneda evaluation vanishes on positive bar lengths. At length zero its
external source naturality is associativity of the right action; external
target naturality is the strict interchange of the two bimodule actions.
These identities assemble the objectwise quasi-isomorphisms into a strict
bimodule map, natural in strict maps of bimodules. No restriction on arrow
degrees or on the coefficient ring is imposed.

This supplies the left-unit comparison, before constructing the associator
and proving the triangle and pentagon coherence laws.
-/

@[expose] public section
namespace ExoticS4.DGCat
open TensorProduct
variable {k : Type} [CommRing k] {C : DGCat k}

/-- The length-zero co-Yoneda evaluation is natural in its right-module factor. -/
theorem yonedaAug0_mapFirst {M M' : C.RightModule}
    (g : ∀ c, (M.obj c).V →ₗ[k] (M'.obj c).V)
    (hg : ∀ a b x f, g a (M.actR a b x f) = M'.actR a b (g b x) f) (a : C.Obj) :
    yonedaAug0 M' a ∘ₗ mapFirstLayerW g (C.yoneda a).obj = g a ∘ₗ yonedaAug0 M a := by
  refine layerW_ext fun c m f => ?_
  exact (congrArg (yonedaAug0 M' a) (mapFirstLayerW_gen g (C.yoneda a).obj c m f)).trans
    ((yonedaAug0_gen M' a c (g c m) f).trans
      ((hg a c m f).symm.trans (congrArg (g a) (yonedaAug0_gen M a c m f).symm)))

/-- Evaluation is natural in the first factor on every layer. -/
theorem yonedaAugLayer_mapFirst {M M' : C.RightModule}
    (g : ∀ c, (M.obj c).V →ₗ[k] (M'.obj c).V)
    (hg : ∀ a b x f, g a (M.actR a b x f) = M'.actR a b (g b x) f) (a : C.Obj) :
    ∀ s (x : (barLayer M (C.yoneda a) s).V),
      yonedaAugLayer M' a s (mapFirstLayerW g (barT (C.yoneda a) s) x) =
        g a (yonedaAugLayer M a s x)
  | 0, x => LinearMap.congr_fun (yonedaAug0_mapFirst g hg a) x
  | _ + 1, _ => (map_zero (g a)).symm

/-- Co-Yoneda evaluation is natural on the whole direct-sum bar, even for
first-factor maps of nonzero degree that commute with the right action. -/
theorem yonedaAug_mapFirst {M M' : C.RightModule}
    (g : ∀ c, (M.obj c).V →ₗ[k] (M'.obj c).V)
    (hg : ∀ a b x f, g a (M.actR a b x f) = M'.actR a b (g b x) f) (a : C.Obj) :
    (yonedaAug M' a).f ∘ₗ barMapFirst g (C.yoneda a) = g a ∘ₗ (yonedaAug M a).f :=
  barTensor_ext fun s x =>
    (congrArg (yonedaAug M' a).f (barMapFirst_incl g (C.yoneda a) s x)).trans
      ((yonedaAugV_incl M' a s _).trans
        ((yonedaAugLayer_mapFirst g hg a s x).trans
          (congrArg (g a) (yonedaAugV_incl M a s x).symm)))

end ExoticS4.DGCat

namespace ExoticS4.Strict.Bimodule
open TensorProduct DGCat
variable {k : Type} [CommRing k] {C D : DGCat k}

/-- Precomposing a representable commutes with length-zero co-Yoneda evaluation. -/
theorem yonedaAug0_pre (M : C.RightModule) (a b : C.Obj) (h : (C.Hom a b).V) :
    yonedaAug0 M a ∘ₗ mapLayerW false M
        (W := (C.yoneda b).obj) (W' := (C.yoneda a).obj)
        (fun d => (((diagonal C).right d).actR a b).flip h) =
      (M.actR a b).flip h ∘ₗ yonedaAug0 M b := by
  refine layerW_ext fun d m f => ?_
  exact (congrArg (yonedaAug0 M a)
    (mapLayerW_gen false M (W := (C.yoneda b).obj) (W' := (C.yoneda a).obj)
      (fun d => (((diagonal C).right d).actR a b).flip h) d m f)).trans
    ((yonedaAug0_gen M a d m (C.compL a b d f h)).trans
      ((M.actR_actR a b d h f m).symm.trans
        (congrArg ((M.actR a b).flip h) (yonedaAug0_gen M b d m f).symm)))

/-- Precomposition is compatible with evaluation on every bar layer. -/
theorem yonedaAugLayer_pre (M : C.RightModule) (a b : C.Obj) (h : (C.Hom a b).V) :
    ∀ s (x : (barLayer M (C.yoneda b) s).V),
      yonedaAugLayer M a s
        (mapLayer false M (L := C.yoneda b) (L' := C.yoneda a)
          (fun d => (((diagonal C).right d).actR a b).flip h) s x) =
        M.actR a b (yonedaAugLayer M b s x) h
  | 0, x => LinearMap.congr_fun (yonedaAug0_pre M a b h) x
  | _ + 1, _ => (map_zero ((M.actR a b).flip h)).symm

/-- Co-Yoneda evaluation is natural in the represented object, on the full bar. -/
theorem yonedaAug_pre (M : C.RightModule) (a b : C.Obj) (h : (C.Hom a b).V) :
    (yonedaAug M a).f ∘ₗ barMapV false M (L := C.yoneda b) (L' := C.yoneda a)
        (fun d => (((diagonal C).right d).actR a b).flip h) =
      (M.actR a b).flip h ∘ₗ (yonedaAug M b).f :=
  barTensor_ext fun s x =>
    (congrArg (yonedaAug M a).f
      (barMapV_incl false M (L := C.yoneda b) (L' := C.yoneda a)
        (fun d => (((diagonal C).right d).actR a b).flip h) s x)).trans
      ((yonedaAugV_incl M a s _).trans
        ((yonedaAugLayer_pre M a b h s x).trans
          (congrArg ((M.actR a b).flip h) (yonedaAugV_incl M b s x).symm)))

/-- The co-Yoneda augmentation respects the external source action. -/
theorem leftUnit_natural_right (P : Bimodule C D) (a b : C.Obj) (d : D.Obj)
    (x : (tensorObj (diagonal C) P b d).V) (h : (C.Hom a b).V) :
    (leftUnit P a d).f ((diagonal C).barActR (P.right d) a b x h) =
      (P.right d).actR a b ((leftUnit P b d).f x) h :=
  LinearMap.congr_fun (yonedaAug_pre (P.right d) a b h) x

/-- The co-Yoneda augmentation respects the external target action. -/
theorem leftUnit_natural_left (P : Bimodule C D) (c : C.Obj) (d e : D.Obj)
    (g : (D.Hom d e).V) (x : (tensorObj (diagonal C) P c d).V) :
    (leftUnit P c e).f ((diagonal C).barActL P c d e g x) =
      (P.left c).actL d e g ((leftUnit P c d).f x) :=
  LinearMap.congr_fun (yonedaAug_mapFirst (M := P.right d) (M' := P.right e)
    (fun a => (P.left a).actL d e g)
    (fun a b y h => P.commute a b d e g y h) c) x

/-- The diagonal bar augmentation as an actual bimodule map. Its components
are the co-Yoneda quasi-isomorphisms, and both exterior naturality laws hold
on all arrows, in every bidegree (F l.214-216, 662). -/
noncomputable def leftUnitHom (P : Bimodule C D) : Hom ((diagonal C).tensor P) P where
  app := leftUnit P
  natural_right a b d x h := by
    change (leftUnit P a d).f
      (TensorProduct.lift ((diagonal C).barActR (P.right d) a b) (x ⊗ₜ h)) =
        (P.right d).actR a b ((leftUnit P b d).f x) h
    erw [TensorProduct.lift.tmul]
    exact leftUnit_natural_right P a b d x h
  natural_left c d e g x := by
    change (leftUnit P c e).f
      (TensorProduct.lift ((diagonal C).barActL P c d e) (g ⊗ₜ x)) =
        (P.left c).actL d e g ((leftUnit P c d).f x)
    erw [TensorProduct.lift.tmul]
    exact leftUnit_natural_left P c d e g x

/-- The constructed bimodule unit is a quasi-isomorphism on every value. -/
theorem leftUnitHom_quasiIso (P : Bimodule C D) (c : C.Obj) (d : D.Obj) :
    ((leftUnitHom P).app c d).QuasiIso := leftUnit_quasiIso P c d

/-- The bar augmentation is a natural transformation on strict bimodule maps. -/
theorem leftUnitHom_natural {P P' : Bimodule C D} (φ : Hom P P') :
    (leftUnitHom P').comp ((Hom.id (diagonal C)).tensor φ) = φ.comp (leftUnitHom P) :=
  Hom.ext fun c d x =>
    (congrArg (fun y => (leftUnit P' c d).f
      (barMapFirst (M := P.right d) (M' := P'.right d)
        (fun a => (φ.app a d).f) ((diagonal C).left c) y))
      (barMapV_id (P.right d) (L := (diagonal C).left c) x)).trans
      (LinearMap.congr_fun (yonedaAug_mapFirst (M := P.right d) (M' := P'.right d)
        (fun a => (φ.app a d).f) (fun a b y h => φ.natural_right a b d y h) c) x)

end ExoticS4.Strict.Bimodule
