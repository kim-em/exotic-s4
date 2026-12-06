module

public import ExoticS4.Lib.Homological.DGCat.BarBalance
public import ExoticS4.Lib.Homological.DGCat.RestrictionBound
public import ExoticS4.Lib.Strict.BarPushforward

/-!
# A retained exterior arrow in vertical reduction

The two changes of index in X 3451–3455 and 3764–3774 use maps on both cap
coefficients. The middle comparison in X 3464–3472 changes only the handle
coefficient. The same signed length-one word witnesses the two end faces at
each stage.
-/

public section

namespace ExoticS4.DGCat

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- Changing the index applies the functor to the actual exterior bar letter
and the two cap maps to its ends (X 3451–3455, 3764–3774). -/
theorem DGFunctor.pushBarTensor_crossingWord (F : DGFunctor C D)
    {M : C.RightModule} {M' : D.RightModule} (φ : M.Hom (F.restrictRight M'))
    {L : C.LeftModule} {L' : D.LeftModule} (ψ : L.Hom (F.restrictLeft L'))
    {a b : C.Obj} (m : (M.obj b).V) (f : (C.Hom a b).V) (x : (L.obj a).V) :
    (F.pushBarTensor φ ψ).f (crossingWord M L m f x) =
      crossingWord M' L' ((φ.app b).f m) ((F.map a b).f f) ((ψ.app a).f x) :=
  (F.pushBarTensor_incl φ ψ 1 _).trans
    (congrArg (barLayerIncl M' L' 1)
      ((F.pushBarLayer_gen φ ψ 1 b _ _).trans
        (congrArg₂
          (fun v w => layerGen M' (barT L' 1) (F.obj b) v w)
          (show (φ.app b).f ((M.obj b).sgn m) =
              (M'.obj (F.obj b)).sgn ((φ.app b).f m) from (φ.app b).sgn_apply m)
          (F.pushBarT_gen ψ 0 b a f x))))

/-- Changing the handle coefficient via a module map leaves the signed exterior
letter and the test coefficient fixed (X 3464–3472, 3764–3774). -/
theorem barMapRight_crossingWord {M M' : C.RightModule} (φ : M.Hom M')
    (L : C.LeftModule) {a b : C.Obj} (m : (M.obj b).V) (f : (C.Hom a b).V)
    (x : (L.obj a).V) :
    (barMapRight φ L).f (crossingWord M L m f x) =
      crossingWord M' L ((φ.app b).f m) f x :=
  (barMapRV_incl φ L 1 _).trans
    (congrArg (barLayerIncl M' L 1)
      ((mapRLayerW_gen φ (barStep C L.obj) b _ _).trans
        (congrArg (fun v => layerGen M' (barStep C L.obj) b v (barGen C L.obj b a f x))
          ((φ.app b).sgn_apply m))))

end ExoticS4.DGCat

namespace ExoticS4.Strict.Bimodule

open DGCat

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- The map induced by a change of right coefficient, natural in every arrow
of the residual category (X 3447–3472). -/
noncomputable def tensorRightMap (P : Bimodule C D) {M M' : D.RightModule}
    (φ : M.Hom M') : (P.tensorRight M).Hom (P.tensorRight M') where
  app c := barMapRight φ (P.left c)
  natural a b f x :=
    barMapRight_barMapV φ false (L := P.left b) (L' := P.left a)
      (fun d => ((P.right d).actR a b).flip f) x

end ExoticS4.Strict.Bimodule

namespace ExoticS4.DGCat

open Strict

variable {k : Type} [Field k] {C D : DGCat k}

/-- Pair a coefficient map after inducing both modules along the same outer
functor. For X 3447–3472 the right map is induced by the middle diagonal and
the left input is the exterior representable times the remaining cap. -/
noncomputable def DGFunctor.pairedRightMap (i : DGFunctor C D)
    {M M' : C.RightModule} (δ : M.Hom M') (T : C.LeftModule) :
    GComplex.Hom (barTensor (i.induceRight M) (i.induceLeft T))
      (barTensor (i.induceRight M') (i.induceLeft T)) :=
  barMapRight (((Bimodule.diagonal D).restrictTarget i).tensorRightMap δ) (i.induceLeft T)

end ExoticS4.DGCat
