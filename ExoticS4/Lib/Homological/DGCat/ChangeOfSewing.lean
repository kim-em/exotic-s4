module

public import ExoticS4.Lib.Homological.DGCat.WidthKanSewing
public import ExoticS4.Lib.Homological.DGCat.WidthCapMap

/-!
# Change of sewing with arbitrary caps

For X 2224–2228, resolve the right coefficient by the target Yoneda bar
before changing the middle category. Evaluating the right resolution gives
the actual restricted-bar map. Reassociating first and evaluating the left
resolution gives the tested induction counit.
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat.DGFunctor

open Strict Bimodule BarReassociate GComplex

variable {k : Type} [Field k] {C D : DGCat k}

private abbrev word {A : DGCat k} (M : A.RightModule) (L : A.LeftModule)
    (n : ℕ) (a : A.Obj) (m : (M.obj a).V) (x : (barT L n a).V) :=
  barLayerIncl M L n (layerGen M (barT L n) a m x)

private theorem push_word (J : DGFunctor C D) {M : C.RightModule} {N : D.RightModule}
    {L : C.LeftModule} {T : D.LeftModule} (r : M.Hom (J.restrictRight N))
    (l : L.Hom (J.restrictLeft T)) (n : ℕ) (c : C.Obj) (m x) :
    (J.pushBarTensor r l).f (word M L n c m x) =
      word N T n (J.obj c) ((r.app c).f m) ((J.pushBarT l n c).f x) :=
  (J.pushBarTensor_incl r l n _).trans
    (congrArg (barLayerIncl N T n) (J.pushBarLayer_gen r l n c m x))

private theorem right_word {A : DGCat k} {M N : A.RightModule} (f : M.Hom N)
    (L : A.LeftModule) (n : ℕ) (c : A.Obj) (m x) :
    (barMapRight f L).f (word M L n c m x) = word N L n c ((f.app c).f m) x :=
  (barMapRV_incl f L n _).trans
    (congrArg (barLayerIncl N L n) (mapRLayerW_gen f (barT L n) c m x))

private theorem left_word {A : DGCat k} (M : A.RightModule) {L T : A.LeftModule}
    (f : L.Hom T) (n : ℕ) (c : A.Obj) (m x) :
    (barMap M f).f (word M L n c m x) =
      word M T n c m (mapT false (fun d => (f.app d).f) n c x) :=
  (barMapV_incl false M _ n _).trans
    (congrArg (barLayerIncl M T n) (mapLayerW_gen false M _ c m x))

variable (J : DGFunctor C D) (M : D.RightModule) (L : D.LeftModule)

local notation "G" => ofFunctor J
local notation "Δ" => diagonal D
local notation "X" => J.restrictLeft L

private def sewingLeftIdentity : (J.restrictLeft L).Hom (J.restrictLeft L) :=
  ⟨fun _ => GComplex.Hom.id _, fun _ _ _ _ => rfl⟩

private def resolvedSewingRight :
    ((G).tensorRight M).Hom (J.restrictRight ((Δ).tensorRight M)) :=
  ⟨fun _ => GComplex.Hom.id _, fun _ _ _ _ => rfl⟩

/-- Change of middle category after resolving the positive cap on the larger
category. Every smaller-stage bar length and every resolution length is
retained (X 2224–2228). -/
@[no_expose] def resolvedSewingMap :
    GComplex.Hom (barTensor ((G).tensorRight M) X) (barTensor ((Δ).tensorRight M) L) :=
  J.pushBarTensor (resolvedSewingRight J M) (sewingLeftIdentity J L)

private theorem resolved_word (t : ℕ) (c : C.Obj) (m x) :
    (J.resolvedSewingMap M L).f (word ((G).tensorRight M) X t c m x) =
      word ((Δ).tensorRight M) L t (J.obj c) m ((J.pushBarT (sewingLeftIdentity J L) t c).f x) :=
  push_word J (resolvedSewingRight J M) (sewingLeftIdentity J L) t c m x

private abbrev evalRight := (leftUnitHom M.asBimodule).right ()
private abbrev evalLeft := (rightUnitHom L.asBimodule).left ()

private def rightIdentity : (J.restrictRight M).Hom (J.restrictRight M) :=
  ⟨fun _ => GComplex.Hom.id _, fun _ _ _ _ => rfl⟩

private theorem restrictTail {A : C.LeftModule} (l : A.Hom (J.restrictLeft L)) :
    ∀ n c x, (J.pushBarT (sewingLeftIdentity J L) n c).f
        (mapT false (fun d => (l.app d).f) n c x) = (J.pushBarT l n c).f x
  | 0, _, _ => rfl
  | n+1, c, x => LinearMap.congr_fun (barStep_ext
      (f := (J.pushBarT (sewingLeftIdentity J L) (n+1) c).f ∘ₗ
        mapT false (fun d => (l.app d).f) (n+1) c)
      (g := (J.pushBarT l (n+1) c).f) fun d a t => by
        change (J.pushBarT (sewingLeftIdentity J L) (n+1) c).f
          (mapStep false _ c (C.barGen _ c d a t)) = _
        rw [mapStep_gen, spar_false, J.pushBarT_gen]
        exact (congrArg (D.barGen _ (J.obj c) (J.obj d) ((J.map d c).f a))
          (restrictTail l n d t)).trans (J.pushBarT_gen l n c d a t).symm) x

/-- A change of strict cap models before the smaller-stage inclusion preserves
the change-of-sewing test (X 2224–2228). -/
theorem pushBar_quasiIso_of_restricted {N : C.RightModule} {A : C.LeftModule}
    (r : N.Hom (J.restrictRight M)) (l : A.Hom (J.restrictLeft L))
    (hr : ∀ c, (r.app c).QuasiIso) (hl : ∀ c, (l.app c).QuasiIso)
    (hj : (J.restrictedBarComparison M L).QuasiIso) : (J.pushBarTensor r l).QuasiIso :=
  let u := barMap N l
  let v := barMapRight r (J.restrictLeft L)
  let j := J.restrictedBarComparison M L
  have square (z : (barTensor N A).V) : j.f (v.f (u.f z)) = (J.pushBarTensor r l).f z :=
    LinearMap.congr_fun (tensorWord_ext (P := A.asBimodule) (Q := N.asBimodule) (c := ()) (e := ())
      (a := j.f ∘ₗ v.f ∘ₗ u.f) (b := (J.pushBarTensor r l).f) fun n c m x =>
        (congrArg (fun y => j.f (v.f y)) (left_word N l n c m x)).trans
          ((congrArg j.f (right_word r (J.restrictLeft L) n c m _)).trans
            ((push_word J (rightIdentity J M) (sewingLeftIdentity J L) n c ((r.app c).f m) _).trans
              ((congrArg (word M L n (J.obj c) ((r.app c).f m)) (restrictTail J L l n c x)).trans
                (push_word J r l n c m x).symm)))) z
  have eqH : j.mapH ∘ v.mapH ∘ u.mapH = (J.pushBarTensor r l).mapH :=
    funext fun ξ => ((congrArg j.mapH (GComplex.Hom.mapH_comp v u ξ).symm).trans
      (GComplex.Hom.mapH_comp j (v.comp u) ξ).symm).trans (GComplex.Hom.mapH_congr square ξ)
  show Function.Bijective (J.pushBarTensor r l).mapH from eqH ▸
    hj.comp ((barMapRight_quasiIso r _ hr).comp (barMap_quasiIso N l hl))

set_option maxHeartbeats 1000000 in
-- Resolving the right cap introduces an extra bar in the source and target.
private theorem rightSquare (z : (barTensor ((G).tensorRight M) X).V) :
    (barMapRight (evalRight M) L).f ((J.resolvedSewingMap M L).f z) =
      (J.restrictedBarComparison M L).f ((J.changeOfRingsAug M X).f z) :=
  LinearMap.congr_fun (tensorWord_ext (P := (X).asBimodule) (Q := ((G).tensorRight M).asBimodule)
    (c := ()) (e := ()) (a := (barMapRight (evalRight M) L).f ∘ₗ (J.resolvedSewingMap M L).f)
    (b := (J.restrictedBarComparison M L).f ∘ₗ (J.changeOfRingsAug M X).f)
    fun n c m x =>
      (congrArg (barMapRight (evalRight M) L).f
        (resolved_word J M L n c m x)).trans
      ((right_word (evalRight M) L n (J.obj c) m
          ((J.pushBarT (sewingLeftIdentity J L) n c).f x)).trans
        (((push_word J (rightIdentity J M) (sewingLeftIdentity J L) n c
          (((J.tensorRightAug M).app c).f m) x).symm).trans
          (congrArg (J.restrictedBarComparison M L).f
            (right_word (J.tensorRightAug M) X n c m x).symm)))) z

private abbrev reassoc (A : C.LeftModule) (B : Bimodule C D) :=
  barAssocInv A.asBimodule B M.asBimodule () ()

private abbrev collapse (A : C.LeftModule) (B : Bimodule C D) (f : (B.tensorLeft A).Hom L) :=
  (barMap M f).comp (reassoc M A B)

set_option maxHeartbeats 1500000 in
-- The associator uses three different scalar-module presentations of the same bar.
private theorem collapse_word (A : C.LeftModule) (B : Bimodule C D) (f : (B.tensorLeft A).Hom L)
    (t c s d m q p) :
    (collapse M L A B f).f
      (word (B.tensorRight M) A t c (word M (B.left c) s d m q) p) =
      word M L s d m (mapT false (L := B.left c) (L' := L)
        (fun e => (f.app e).f ∘ₗ assocInsert A.asBimodule B () t c p e) s d q) :=
  (congrArg (barMap M f).f (associatorInv_word A.asBimodule B M.asBimodule
    () () t c s d m q p)).trans
    ((left_word M f s d m (mapT false (L := B.left c) (L' := B.tensorLeft A)
      (assocInsert A.asBimodule B () t c p) s d q)).trans
      (congrArg (word M L s d m) (mapT_comp false false (L := B.left c)
        (L' := B.tensorLeft A) (L'' := L)
        (fun e => (f.app e).f) (assocInsert A.asBimodule B () t c p) s d q)))

private abbrev smallCollapse := collapse M L X G (J.relativeAug L)
private abbrev largeCollapse := collapse M L L Δ (evalLeft L)

private theorem collapse_nested (t : ℕ) (c : C.Obj) (s : ℕ) (d : D.Obj) (m q p) :
    (largeCollapse M L).f ((J.resolvedSewingMap M L).f
      (word ((G).tensorRight M) X t c (word M ((G).left c) s d m q) p)) =
    (smallCollapse J M L).f
      (word ((G).tensorRight M) X t c (word M ((G).left c) s d m q) p) :=
  let p' := (J.pushBarT (sewingLeftIdentity J L) t c).f p
  have eqCoeff : (fun e => ((evalLeft L).app e).f ∘ₗ
      assocInsert L.asBimodule Δ () t (J.obj c) p' e) =
      (fun e => ((J.relativeAug L).app e).f ∘ₗ assocInsert (X).asBimodule G () t c p e) :=
    funext fun e => LinearMap.ext fun g => congrArg (coyonedaAug L e).f
      (push_word J (rightIdentity J (D.coyoneda e)) (sewingLeftIdentity J L) t c g p).symm
  (congrArg (largeCollapse M L).f (resolved_word J M L t c (word M ((G).left c) s d m q) p)).trans
    ((collapse_word M L L Δ (evalLeft L) t (J.obj c) s d m q p').trans
      ((congrArg (fun u => word M L s d m (mapT false (L := (G).left c) (L' := L) u s d q))
        eqCoeff).trans (collapse_word M L X G (J.relativeAug L) t c s d m q p).symm))

set_option maxHeartbeats 1200000 in
-- The two nested extensionality steps check both bar resolutions.
private theorem leftSquare (z : (barTensor ((G).tensorRight M) X).V) :
    (largeCollapse M L).f ((J.resolvedSewingMap M L).f z) =
      (barMap M (J.relativeAug L)).f ((reassoc M X G).f z) :=
  let u := (largeCollapse M L).f ∘ₗ (J.resolvedSewingMap M L).f
  let v := (smallCollapse J M L).f
  LinearMap.congr_fun (tensorWord_ext (P := (X).asBimodule) (Q := (G).tensor M.asBimodule)
    (c := ()) (e := ()) (a := u) (b := v) fun t c y p =>
      LinearMap.congr_fun (tensorWord_ext (P := G) (Q := M.asBimodule)
        (a := u ∘ₗ assocInsert (X).asBimodule ((G).tensor M.asBimodule) () t c p ())
        (b := v ∘ₗ assocInsert (X).asBimodule ((G).tensor M.asBimodule) () t c p ())
        (fun s d m q => collapse_nested J M L t c s d m q p)) y) z

private theorem collapseQI : (largeCollapse M L).QuasiIso :=
  let u := reassoc M L Δ
  let v := barMap M (evalLeft L)
  show Function.Bijective (v.comp u).mapH from
    (show (v.comp u).mapH = v.mapH.comp u.mapH from LinearMap.ext (GComplex.Hom.mapH_comp v u)) ▸
      (barMap_quasiIso M (evalLeft L) (coyonedaAug_quasiIso L)).comp
        (barAssocInv_quasiIso L.asBimodule Δ M.asBimodule () ())

/-- The actual change-of-sewing cofiber is the width diagonal cofiber paired
with the same two arbitrary modules. Both cone comparisons come from squares
commuting on chains (X 2224–2228). -/
@[no_expose] def changeOfSewingCofiber :
    (cone (J.restrictedBarComparison M L)).H ≃ₗ[k]
      (barTensor M ((J.widthCofiber Δ).tensorLeft L)).H :=
  let h₁ := coneComparison_quasiIso (J.resolvedSewingMap M L) (J.restrictedBarComparison M L)
    (J.changeOfRingsAug M X) (barMapRight (evalRight M) L) (rightSquare J M L)
    (barMapRight_quasiIso (J.tensorRightAug M) X (J.tensorRightAug_quasiIso M))
    (barMapRight_quasiIso (evalRight M) L (yonedaAug_quasiIso M))
  let h₂ := coneComparison_quasiIso (J.resolvedSewingMap M L) (barMap M (J.relativeAug L))
    (reassoc M X G) (largeCollapse M L) (leftSquare J M L)
    (barAssocInv_quasiIso (X).asBimodule G M.asBimodule () ()) (collapseQI M L)
  (LinearEquiv.ofBijective _ h₁).symm ≪≫ₗ LinearEquiv.ofBijective _ h₂ ≪≫ₗ
    LinearEquiv.ofBijective _ (leftBarCone_quasiIso M (J.relativeAug L)) ≪≫ₗ
    (LinearEquiv.ofBijective _ (J.widthCapModule_test_quasiIso L M)).symm

end ExoticS4.DGCat.DGFunctor
