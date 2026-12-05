/-
Strict dg bimodules for Route S, blueprint-F Section 5, node K.0.
Paper F l.205-217, 1330-1340; paper X l.243-262.
-/
module

public import ExoticS4.Lib.Homological.RelativeBound
public import ExoticS4.Lib.Homological.DGCat.BarMapRight

/-!
# Strict dg bimodules and their objectwise derived tensor product

A `Bimodule C D` has values `P(c,d)`, contravariant in `C` and covariant in `D`.
The two actions commute without a sign in `g • (x • f) = (g • x) • f`:
this equation does not interchange the ordered tensor factors `g, x, f`.

This file constructs the diagonal and the bimodule represented by a dg functor,
and the bar complex of a composable pair at each pair of external objects.
The external dg actions on that bar complex are constructed in `BarCompose`.
This file does **not** assert bar associativity or identify strict maps with
all derived 2-morphisms.
-/

@[expose] public section

namespace ExoticS4.Strict

open TensorProduct DGCat

variable {k : Type} [CommRing k]

/-- A strict `C`-`D` dg bimodule, with `P(c,d)` contravariant in `c`.
The convention makes a dg functor `F : C → D` represent `D(F -, -)`. -/
structure Bimodule (C D : DGCat k) where
  /-- The right `C`-module at each target object. -/
  right : D.Obj → C.RightModule
  /-- The left `D` action. -/
  act : ∀ c d e, GComplex.Hom ((D.Hom d e).tensor ((right d).obj c)) ((right e).obj c)
  id_act : ∀ c d (x : ((right d).obj c).V), (act c d d).f (D.id d ⊗ₜ x) = x
  act_act : ∀ c d e f (g : (D.Hom d e).V) (h : (D.Hom e f).V)
      (x : ((right d).obj c).V),
    (act c e f).f (h ⊗ₜ (act c d e).f (g ⊗ₜ x)) =
      (act c d f).f ((D.comp d e f).f (h ⊗ₜ g) ⊗ₜ x)
  commute : ∀ a b d e (g : (D.Hom d e).V) (x : ((right d).obj b).V)
      (f : (C.Hom a b).V),
    (act a d e).f (g ⊗ₜ ((right d).act a b).f (x ⊗ₜ f)) =
      ((right e).act a b).f ((act b d e).f (g ⊗ₜ x) ⊗ₜ f)

namespace Bimodule

variable {C D E : DGCat k}

/-- The value of a bimodule. -/
abbrev obj (P : Bimodule C D) (c : C.Obj) (d : D.Obj) : GComplex k :=
  (P.right d).obj c

/-- Fixing the source object gives a left module. -/
def left (P : Bimodule C D) (c : C.Obj) : D.LeftModule where
  obj := P.obj c
  act := P.act c
  id_act := P.id_act c
  act_act := P.act_act c

/-- Strict maps of bimodules. Derived 2-morphisms require a transformation tower. -/
structure Hom (P Q : Bimodule C D) where
  /-- Maps on values. -/
  app : ∀ c d, GComplex.Hom (P.obj c d) (Q.obj c d)
  natural_right : ∀ a b d (x : (P.obj b d).V) (f : (C.Hom a b).V),
    (app a d).f (((P.right d).act a b).f (x ⊗ₜ f)) =
      ((Q.right d).act a b).f ((app b d).f x ⊗ₜ f)
  natural_left : ∀ c d e (g : (D.Hom d e).V) (x : (P.obj c d).V),
    (app c e).f ((P.act c d e).f (g ⊗ₜ x)) =
      (Q.act c d e).f (g ⊗ₜ (app c d).f x)

/-- A bimodule map on its right-module slices. -/
def Hom.right {P Q : Bimodule C D} (φ : Hom P Q) (d : D.Obj) :
    (P.right d).Hom (Q.right d) where
  app c := φ.app c d
  natural a b f x := φ.natural_right a b d x f

/-- A bimodule map on its left-module slices. -/
def Hom.left {P Q : Bimodule C D} (φ : Hom P Q) (c : C.Obj) :
    (P.left c).Hom (Q.left c) where
  app := φ.app c
  natural := φ.natural_left c

/-- The identity strict bimodule map. -/
def Hom.id (P : Bimodule C D) : Hom P P where
  app c d := GComplex.Hom.id (P.obj c d)
  natural_right _ _ _ _ _ := rfl
  natural_left _ _ _ _ _ := rfl

/-- Composition of strict bimodule maps. -/
def Hom.comp {P Q R : Bimodule C D} (ψ : Hom Q R) (φ : Hom P Q) : Hom P R where
  app c d := (ψ.app c d).comp (φ.app c d)
  natural_right a b d x f :=
    (congrArg (ψ.app a d).f (φ.natural_right a b d x f)).trans
      (ψ.natural_right a b d ((φ.app b d).f x) f)
  natural_left c d e g x :=
    (congrArg (ψ.app c e).f (φ.natural_left c d e g x)).trans
      (ψ.natural_left c d e g ((φ.app c d).f x))

/-- The diagonal bimodule `C(-,-)` (F l.205-217). -/
def diagonal (C : DGCat k) : Bimodule C C where
  right := C.coyoneda
  act c d e := C.comp c d e
  id_act := C.id_comp
  act_act c d e f g h x := (C.assoc c d e f x g h).symm
  commute a b d e g x f := (C.assoc a b d e f x g).symm

/-- The representable bimodule of a dg functor, `P(c,d) = D(F c,d)`.
This is actual dg data, with both actions and their interchange proved. -/
def ofFunctor (F : DGFunctor C D) : Bimodule C D where
  right d := F.restrictRight (D.coyoneda d)
  act c d e := D.comp (F.obj c) d e
  id_act c d x := D.id_comp (F.obj c) d x
  act_act c d e f g h x := (D.assoc (F.obj c) d e f x g h).symm
  commute a b d e g x f := (D.assoc (F.obj a) (F.obj b) d e ((F.map a b).f f) x g).symm

/-- The objectwise derived composite: `Q(-,e) ⊗^L_D P(c,-)`.
The external actions are added in `BarCompose`; reassociation remains open. -/
noncomputable def tensorObj (P : Bimodule C D) (Q : Bimodule D E)
    (c : C.Obj) (e : E.Obj) : GComplex k :=
  barTensor (Q.right e) (P.left c)

/-- Co-Yoneda augmentation for a diagonal input. The augmentation is
objectwise a quasi-isomorphism, as required for one unit law of Bim. -/
noncomputable def leftUnit (P : Bimodule C D) (c : C.Obj) (d : D.Obj) :
    GComplex.Hom (tensorObj (diagonal C) P c d) (P.obj c d) :=
  yonedaAug (P.right d) c

/-- The diagonal is an objectwise left unit for derived composition.
This is an objectwise unit statement; it does not assert naturality of the
augmentation as a dg bimodule map. -/
theorem leftUnit_quasiIso (P : Bimodule C D) (c : C.Obj) (d : D.Obj) :
    (leftUnit P c d).QuasiIso := yonedaAug_quasiIso (P.right d) c

/-- Bifunctorial map between the objectwise derived composites. -/
noncomputable def tensorMap {P P' : Bimodule C D} {Q Q' : Bimodule D E}
    (φ : Hom P P') (ψ : Hom Q Q') (c : C.Obj) (e : E.Obj) :
    GComplex.Hom (tensorObj P Q c e) (tensorObj P' Q' c e) :=
  (barMapRight (ψ.right e) (P'.left c)).comp (barMap (Q.right e) (φ.left c))

/-- The two possible orders of applying the induced maps agree (H.3).
This is functoriality on the whole bar, not merely its length-zero layer. -/
theorem tensorMap_interchange {P P' : Bimodule C D} {Q Q' : Bimodule D E}
    (φ : Hom P P') (ψ : Hom Q Q') (c : C.Obj) (e : E.Obj)
    (x : (tensorObj P Q c e).V) :
    (tensorMap φ ψ c e).f x =
      (barMap (Q'.right e) (φ.left c)).f ((barMapRight (ψ.right e) (P.left c)).f x) :=
  barMapRight_barMapV (ψ.right e) false (L := P.left c) (L' := P'.left c)
    (fun d => (φ.app c d).f) x

/-- The objectwise derived tensor preserves identities. -/
theorem tensorMap_id (P : Bimodule C D) (Q : Bimodule D E) (c : C.Obj) (e : E.Obj)
    (x : (tensorObj P Q c e).V) : (tensorMap (Hom.id P) (Hom.id Q) c e).f x = x :=
  (congrArg (barMapRight ((Hom.id Q).right e) (P.left c)).f
    (barMapV_id (Q.right e) (L := P.left c) x)).trans
      (barMapRight_id ((Hom.id Q).right e) (fun _ _ => rfl) (P.left c) x)

/-- The objectwise derived tensor preserves composition in both variables. -/
theorem tensorMap_comp {P₀ P₁ P₂ : Bimodule C D} {Q₀ Q₁ Q₂ : Bimodule D E}
    (φ₁ : Hom P₀ P₁) (φ₂ : Hom P₁ P₂) (ψ₁ : Hom Q₀ Q₁) (ψ₂ : Hom Q₁ Q₂)
    (c : C.Obj) (e : E.Obj) (x : (tensorObj P₀ Q₀ c e).V) :
    (tensorMap φ₂ ψ₂ c e).f ((tensorMap φ₁ ψ₁ c e).f x) =
      (tensorMap (φ₂.comp φ₁) (ψ₂.comp ψ₁) c e).f x :=
  let y := (barMap (Q₀.right e) (φ₁.left c)).f x
  calc
    _ = (barMapRight (ψ₂.right e) (P₂.left c)).f
        ((barMapRight (ψ₁.right e) (P₂.left c)).f
          ((barMap (Q₀.right e) (φ₂.left c)).f y)) :=
      congrArg (barMapRight (ψ₂.right e) (P₂.left c)).f
        (barMapRight_barMapV (ψ₁.right e) false (L := P₁.left c) (L' := P₂.left c)
          (fun d => (φ₂.app c d).f) y).symm
    _ = (barMapRight ((ψ₂.comp ψ₁).right e) (P₂.left c)).f
        ((barMap (Q₀.right e) (φ₂.left c)).f y) :=
      barMapRight_comp (ψ₂.right e) (ψ₁.right e) ((ψ₂.comp ψ₁).right e)
        (fun _ _ => rfl) (P₂.left c) _
    _ = _ := congrArg (barMapRight ((ψ₂.comp ψ₁).right e) (P₂.left c)).f
      (barMapV_comp false false (Q₀.right e)
        (L := P₀.left c) (L' := P₁.left c) (L'' := P₂.left c)
        (fun d => (φ₂.app c d).f) (fun d => (φ₁.app c d).f) x)

/-- The gluing map on actual cut inputs is the length-zero pairing
(F l.277-279; X l.257-258). -/
theorem tensorMap_pair {P P' : Bimodule C D} {Q Q' : Bimodule D E}
    (φ : Hom P P') (ψ : Hom Q Q') (c : C.Obj) (e : E.Obj) (d : D.Obj)
    (q : (Q.obj d e).V) (p : (P.obj c d).V) :
    (tensorMap φ ψ c e).f ((barPair (Q.right e) (P.left c) d).f (q ⊗ₜ p)) =
      (barPair (Q'.right e) (P'.left c) d).f ((ψ.app d e).f q ⊗ₜ (φ.app c d).f p) :=
  (congrArg (barMapRight (ψ.right e) (P'.left c)).f
    (barMap_pair (Q.right e) (φ.left c) d q p)).trans
      (barMapRight_pair (ψ.right e) (P'.left c) d q ((φ.app c d).f p))

end Bimodule
end ExoticS4.Strict
