/-
Strict twists of dg bimodule coefficients for Route S K.9.
Blueprint-F 5.7 (S4); X l.5860-5861; F l.254-266.
-/
module

public import ExoticS4.Lib.Strict.Bimodule

/-!
# Restriction and strict twisting of bimodules

The convention for the cable-space twisted coefficient is `P(a, T b)`.
Its diagonal is `C(a, T b)`, matching `hom(z, T z)` in X l.5857-5859.
The functor bimodule `C(T a, b)` is instead the source restriction.
This is the coefficient required by the cable-space twisted trace
(X l.5860-5861). Constructing it does not construct its Hochschild differential
or the geometric half-turn functor.
-/

@[expose] public section

namespace ExoticS4.Strict.Bimodule

open TensorProduct DGCat

variable {k : Type} [CommRing k] {A C D E : DGCat k}

/-- Restrict the contravariant variable along a strict dg functor. -/
def restrictSource (P : Bimodule C D) (F : DGFunctor A C) : Bimodule A D where
  right d := F.restrictRight (P.right d)
  act a d e := P.act (F.obj a) d e
  id_act a d := P.id_act (F.obj a) d
  act_act a d e f := P.act_act (F.obj a) d e f
  commute a b d e g x f := P.commute (F.obj a) (F.obj b) d e g x ((F.map a b).f f)

/-- Restrict the covariant variable along a strict dg functor. -/
def restrictTarget (P : Bimodule C D) (F : DGFunctor E D) : Bimodule C E where
  right e := P.right (F.obj e)
  act c d e := (P.act c (F.obj d) (F.obj e)).comp
    ((F.map d e).tensorMap (GComplex.Hom.id _))
  id_act c d x := by
    change (P.act c (F.obj d) (F.obj d)).f ((F.map d d).f (E.id d) ⊗ₜ x) = x
    simpa only [F.map_id] using P.id_act c (F.obj d) x
  act_act c d e f g h x := by
    change (P.act c (F.obj e) (F.obj f)).f ((F.map e f).f h ⊗ₜ
      (P.act c (F.obj d) (F.obj e)).f ((F.map d e).f g ⊗ₜ x)) =
      (P.act c (F.obj d) (F.obj f)).f
        ((F.map d f).f ((E.comp d e f).f (h ⊗ₜ g)) ⊗ₜ x)
    simpa only [F.map_comp] using
      P.act_act c (F.obj d) (F.obj e) (F.obj f) ((F.map d e).f g) ((F.map e f).f h) x
  commute a b d e g x f := P.commute a b (F.obj d) (F.obj e) ((F.map d e).f g) x f

/-- Strict bimodule maps restrict in the source variable. -/
def Hom.restrictSource {P Q : Bimodule C D} (φ : Hom P Q) (F : DGFunctor A C) :
    Hom (P.restrictSource F) (Q.restrictSource F) where
  app a d := φ.app (F.obj a) d
  natural_right a b d x f := φ.natural_right (F.obj a) (F.obj b) d x ((F.map a b).f f)
  natural_left a d e := φ.natural_left (F.obj a) d e

/-- Strict bimodule maps restrict in the target variable. -/
def Hom.restrictTarget {P Q : Bimodule C D} (φ : Hom P Q) (F : DGFunctor E D) :
    Hom (P.restrictTarget F) (Q.restrictTarget F) where
  app c e := φ.app c (F.obj e)
  natural_right a b e := φ.natural_right a b (F.obj e)
  natural_left c d e g x := φ.natural_left c (F.obj d) (F.obj e) ((F.map d e).f g) x

/-- A twisted coefficient, with transport in the covariant variable.
Its length-zero diagonal is `P(a,T a)`, as in X l.5857-5861. -/
abbrev twist (P : Bimodule C C) (T : DGFunctor C C) : Bimodule C C :=
  P.restrictTarget T

/-- The source-restricted diagonal is the actual functor bimodule, including its dg actions. -/
theorem diagonal_restrictSource (T : DGFunctor C C) :
    (diagonal C).restrictSource T = ofFunctor T := rfl

/-- Twisting preserves the full coefficient complex, with the expected endpoints. -/
theorem twist_obj (P : Bimodule C C) (T : DGFunctor C C) (a b : C.Obj) :
    (P.twist T).obj a b = P.obj a (T.obj b) := rfl

end ExoticS4.Strict.Bimodule
