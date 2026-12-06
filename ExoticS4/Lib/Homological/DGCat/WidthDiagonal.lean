module

public import ExoticS4.Lib.Homological.DGCat.WidthCounit
public import ExoticS4.Lib.Homological.DGCat.ConeComparison
public import ExoticS4.Lib.Homological.DGCat.TensorLeftCone
public import ExoticS4.Lib.Homological.DGCat.RestrictionBound
public import ExoticS4.Lib.Strict.BarCoherence

/-!
# Pairing the width diagonal triangle with a cap

In X l.2224–2228, 2241–2242 the same triangle computes a Hom and a cap.
Reassociate the two bars before evaluating the interior representable.
-/

@[expose] public section

namespace ExoticS4.DGCat.DGFunctor

open Strict Strict.Bimodule Strict.Bimodule.BarReassociate TensorProduct GComplex

variable {k : Type} [Field k] {C D : DGCat k} (J : DGFunctor C D)

private theorem comp_quasiIso {A B T : GComplex k} (u : GComplex.Hom A B)
    (v : GComplex.Hom B T) (hu : u.QuasiIso) (hv : v.QuasiIso) : (v.comp u).QuasiIso :=
  show Function.Bijective (v.comp u).mapH from
    (show (v.comp u).mapH = v.mapH.comp u.mapH from
      LinearMap.ext fun x => GComplex.Hom.mapH_comp v u x) ▸ hv.comp hu

local notation "Δ" => Bimodule.diagonal D
local notation "U" => Bimodule.restrictTarget (Bimodule.diagonal D) J
local notation "V" => Bimodule.ofFunctor J

/-- Reassociate the two bars and evaluate the inner representable at its
marked object. This compares the first terms of the Hom and cap triangles
(X l.2226–2228, 2241–2242). -/
noncomputable def widthInducedComparison (L : D.LeftModule) (b : D.Obj) :
    GComplex.Hom (barTensor (((U).tensor V).right b) L)
      ((J.induceLeft (J.restrictLeft L)).obj b) :=
  (barMap ((V).right b) (J.tensorLeftAug L)).comp
    (barAssocInv L.asBimodule U V () b)

/-- Change of rings on the first terms is a quasi-isomorphism (X l.2226–2228). -/
theorem widthInducedComparison_quasiIso (L : D.LeftModule) (b : D.Obj) :
    (J.widthInducedComparison L b).QuasiIso :=
  comp_quasiIso (barAssocInv L.asBimodule U V () b) (barMap ((V).right b) (J.tensorLeftAug L))
    (barAssocInv_quasiIso L.asBimodule U V () b)
    (barMap_quasiIso ((V).right b) (J.tensorLeftAug L) (fun c => coyonedaAug_quasiIso L (J.obj c)))

private noncomputable def testedAug (L : D.LeftModule) (b : D.Obj) :=
  (coyonedaAug L b).comp (barMapRight ((J.widthCounit Δ).right b) L)

private theorem testedAug_succ (L : D.LeftModule) (b d : D.Obj) (t : ℕ) (y p) :
    (testedAug J L b).f (tensorWord L.asBimodule ((U).tensor V) () b (t + 1) d y p) = 0 :=
  (congrArg (coyonedaAug L b).f (barMapRV_incl ((J.widthCounit Δ).right b) L (t + 1) _)).trans
    (coyonedaAug_incl_succ L b t _)

private theorem testedAug_zero (L : D.LeftModule) (b d : D.Obj) (y p) :
    (testedAug J L b).f (tensorWord L.asBimodule ((U).tensor V) () b 0 d y p) =
      L.actL d b (((J.widthCounit Δ).app d b).f y) p :=
  (congrArg (coyonedaAug L b).f (barMapRight_pair ((J.widthCounit Δ).right b) L d y p)).trans
    ((coyonedaAugV_incl L b 0 _).trans (coyonedaAug0_gen L b d _ p))

private noncomputable def capAug (L : D.LeftModule) (b : D.Obj) :=
  (J.relativeAugApp L b).comp (J.widthInducedComparison L b)

private theorem capAug_succ (L : D.LeftModule) (b d : D.Obj) (t : ℕ) (c : C.Obj) (s : ℕ)
    (r q p) :
    (capAug J L b).f (tensorWord L.asBimodule ((U).tensor V) () b t d
      (tensorWord U V d b (s + 1) c r q) p) = 0 :=
  let T := (V).right b
  let φ := J.tensorLeftAug L
  (congrArg (fun z => (J.relativeAugApp L b).f ((barMap T φ).f z))
    (associatorInv_word L.asBimodule U V () b t d (s + 1) c r q p)).trans
    ((congrArg (J.relativeAugApp L b).f
      (barMapV_incl false T (L := (U).tensorLeft L) (L' := J.restrictLeft L)
        (fun e => (φ.app e).f) (s + 1) _)).trans (J.relativeAugApp_succ L b s _))

private theorem capAug_zero (L : D.LeftModule) (b d : D.Obj) (t : ℕ) (c : C.Obj) (r q p) :
    (capAug J L b).f (tensorWord L.asBimodule ((U).tensor V) () b t d
      (tensorWord U V d b 0 c r q) p) =
      L.actL (J.obj c) b r ((coyonedaAug L (J.obj c)).f (tensorWord L.asBimodule U () c t d q p)) :=
  let T := (V).right b
  let φ := J.tensorLeftAug L
  (congrArg (fun z => (J.relativeAugApp L b).f ((barMap T φ).f z))
    (associatorInv_word L.asBimodule U V () b t d 0 c r q p)).trans
    ((congrArg (J.relativeAugApp L b).f (barMap_pair T φ c r _)).trans
      (J.relativeAugApp_pair L b c r _))

private theorem aug_nested (L : D.LeftModule) (b d : D.Obj) (c : C.Obj) :
    ∀ t s r q p, (testedAug J L b).f (tensorWord L.asBimodule ((U).tensor V) () b t d
        (tensorWord U V d b s c r q) p) =
      (capAug J L b).f (tensorWord L.asBimodule ((U).tensor V) () b t d
        (tensorWord U V d b s c r q) p)
  | 0, 0, r, q, p =>
    (testedAug_zero J L b d _ p).trans
      ((congrArg (fun f => L.actL d b f p) (J.widthCounit_diagonal_pair d b c r q)).trans
        ((L.actL_actL d (J.obj c) b q r p).symm.trans
          ((congrArg (L.actL (J.obj c) b r)
            ((coyonedaAugV_incl L (J.obj c) 0 _).trans
              (coyonedaAug0_gen L (J.obj c) d q p)).symm).trans
            (capAug_zero J L b d 0 c r q p).symm)))
  | 0, s + 1, r, q, p =>
    (testedAug_zero J L b d _ p).trans
      ((congrArg ((L.actL d b).flip p) (J.relativeAugApp_succ (D.yoneda d) b s _)).trans
        ((map_zero ((L.actL d b).flip p)).trans (capAug_succ J L b d 0 c s r q p).symm))
  | t + 1, 0, r, q, p =>
    (testedAug_succ J L b d t _ p).trans
      ((capAug_zero J L b d (t + 1) c r q p).trans
        ((congrArg (L.actL (J.obj c) b r) (coyonedaAug_incl_succ L (J.obj c) t _)).trans
          (map_zero _))).symm
  | t + 1, s + 1, r, q, p =>
    (testedAug_succ J L b d t _ p).trans (capAug_succ J L b d (t + 1) c s r q p).symm

/-- The square comparing the tested composition map and the cap counit
commutes on every bar word (X l.2225–2228, 2240–2242). -/
theorem widthInducedComparison_comm (L : D.LeftModule) (b : D.Obj)
    (x : (barTensor ((U).tensor V |>.right b) L).V) :
    (coyonedaAug L b).f ((barMapRight ((J.widthCounit Δ).right b) L).f x) =
      (J.relativeAugApp L b).f ((J.widthInducedComparison L b).f x) :=
  LinearMap.congr_fun (tensorWord_ext (P := L.asBimodule) (Q := (U).tensor V)
    (c := ()) (e := b) (a := (testedAug J L b).f) (b := (capAug J L b).f) fun t d y p =>
      LinearMap.congr_fun (tensorWord_ext
        (a := (testedAug J L b).f ∘ₗ assocInsert L.asBimodule ((U).tensor V) () t d p b)
        (b := (capAug J L b).f ∘ₗ assocInsert L.asBimodule ((U).tensor V) () t d p b)
        (fun s c r q => aug_nested J L b d c t s r q p)) y) x

/-- Tensor the diagonal cofiber with the original cap. The resulting map
computes the cap cofiber at every target object (X l.2226–2228, 2241–2242). -/
noncomputable def widthDiagonalCapComparison (L : D.LeftModule) (b : D.Obj) :
    GComplex.Hom (barTensor ((J.widthCofiber Δ).right b) L) ((J.relativeRemainder L 1).obj b) :=
  (coneComparison _ (J.relativeAugApp L b) (J.widthInducedComparison L b)
    (coyonedaAug L b) (J.widthInducedComparison_comm L b)).comp
      (rightBarCone ((J.widthCounit Δ).right b) L)

/-- The cap comparison after pairing the width diagonal triangle, over a field,
without any prescribed comparison of cap cofibers (X l.2225–2228, 2241–2242). -/
theorem widthDiagonalCapComparison_quasiIso (L : D.LeftModule) (b : D.Obj) :
    (J.widthDiagonalCapComparison L b).QuasiIso :=
  comp_quasiIso (rightBarCone ((J.widthCounit Δ).right b) L)
    (coneComparison _ _ _ _ (J.widthInducedComparison_comm L b))
    ((rightBarCone ((J.widthCounit Δ).right b) L).quasiIso_of_bijective
      (rightBarCone_bijective _ _))
    (coneComparison_quasiIso _ _ _ _ (J.widthInducedComparison_comm L b)
      (J.widthInducedComparison_quasiIso L b) (coyonedaAug_quasiIso L b))

end ExoticS4.DGCat.DGFunctor
