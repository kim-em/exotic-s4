/-
Associativity and units of horizontal stacking.
Route S K.9; F l.234, 254–266.
-/
module

public import ExoticS4.Lib.Strict.BarShuffleAssoc

/-! # Horizontal stacking coherence

The strict band bicategory laws identify the dg functors obtained by inserting an
identity band and by reassociating three composable bands.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.DGCat

open TensorProduct

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- Objectwise transports identifying the maps of two strict dg functors give equality. -/
theorem DGFunctor.eq_of_cast (F G : DGFunctor C D)
    (hObj : ∀ a, F.obj a = G.obj a)
    (hMap : ∀ a b (u : (C.Hom a b).V),
      (D.castHom (hObj a) (hObj b)).f ((F.map a b).f u) = (G.map a b).f u) :
    F = G := by
  rcases F with ⟨obj, map, map_id, map_comp⟩
  change ∀ a, obj a = G.obj a at hObj
  have eqObj : obj = G.obj := funext hObj
  subst obj
  have eqMap : map = G.map := by
    funext a b
    refine GComplex.Hom.ext (LinearMap.ext fun u => ?_)
    exact hMap a b u
  subst map
  cases G
  rfl

end ExoticS4.DGCat

namespace ExoticS4.Strict.DGBicat

open DGCat TensorProduct

variable {k : Type} [CommRing k]

/-- Horizontal stacking is associative after the dg tensor associator on the three
input categories (F l.234, 254–266). -/
theorem hcompFunctor_assoc (A : DGBicat k) (p q r s : A.Conf) :
    (A.hcomp p r s).compFunctor ((A.hcomp p q r).tensor (DGFunctor.id (A.Cat r s))) =
      ((A.hcomp p q s).compFunctor ((DGFunctor.id (A.Cat p q)).tensor (A.hcomp q r s))).compFunctor
        (tensorAssocFunctor (A.Cat p q) (A.Cat q r) (A.Cat r s)) := by
  let C := A.Cat p q
  let D := A.Cat q r
  let E := A.Cat r s
  let F := (A.hcomp p r s).compFunctor ((A.hcomp p q r).tensor (DGFunctor.id E))
  let G := ((A.hcomp p q s).compFunctor ((DGFunctor.id C).tensor (A.hcomp q r s))).compFunctor
    (tensorAssocFunctor C D E)
  let h (x : ((C.tensor D).tensor E).Obj) : F.obj x = G.obj x :=
    A.mul_assoc x.1.1 x.1.2 x.2
  refine DGFunctor.eq_of_cast F G h fun x y u => ?_
  suffices hm : ((A.Cat p s).castHom (h x) (h y)).f ∘ₗ (F.map x y).f = (G.map x y).f from
    LinearMap.congr_fun hm u
  refine TensorProduct.ext' fun v w => ?_
  let B := (C.Hom x.1.1 y.1.1).tensor (D.Hom x.1.2 y.1.2)
  let E' := E.Hom x.2 y.2
  let l := ((A.Cat p s).castHom (h x) (h y)).f ∘ₗ (F.map x y).f ∘ₗ
    (TensorProduct.mk k B.V E'.V).flip w
  let r' := (G.map x y).f ∘ₗ (TensorProduct.mk k B.V E'.V).flip w
  suffices hm : l = r' from LinearMap.congr_fun hm v
  exact TensorProduct.ext' fun f g =>
    A.hcomp_assoc x.1.1 y.1.1 x.1.2 y.1.2 x.2 y.2 f g w

/-- Inserting the identity band on the first side of horizontal stacking is the identity
endofunctor on the seam category (F l.569–574). -/
theorem identityBandLeft (A : DGBicat k) (p q : A.Conf) :
    (A.hcomp p p q).compFunctor (inlFunctor (A.Cat p p) (A.Cat p q) (A.idObj p)) =
      DGFunctor.id (A.Cat p q) :=
  DGFunctor.eq_of_cast _ _ A.id_mul A.id_hcomp

/-- Inserting the identity band on the second side of horizontal stacking is the identity
endofunctor on the seam category (F l.569–574). -/
theorem identityBandRight (A : DGBicat k) (p q : A.Conf) :
    (A.hcomp p q q).compFunctor (inrFunctor (A.Cat p q) (A.Cat q q) (A.idObj q)) =
      DGFunctor.id (A.Cat p q) :=
  DGFunctor.eq_of_cast _ _ A.mul_id A.hcomp_id

end ExoticS4.Strict.DGBicat
