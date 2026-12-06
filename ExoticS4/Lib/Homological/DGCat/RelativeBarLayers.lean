/-
Cofiber coefficients of the normalized relative bar (X l.3806–3811, 8148–8152).
-/
module

public import ExoticS4.Lib.Strict.BimoduleTwist

/-!
# Coefficient bimodules for the normalized relative bar

The cofiber of the map of diagonals carries both source-category actions. Its
left slices and right slices are precisely the modules used to define strictness.
-/

@[expose] public section

namespace ExoticS4.Strict.Bimodule

open DGCat TensorProduct

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- The cofiber of a strict map of bimodules (X l.3806–3810). The target action
on the suspended summand uses the Koszul sign. -/
def Hom.cofiber {P Q : Bimodule C D} (φ : Hom P Q) : Bimodule C D where
  right d := RightModule.cone (φ.right d)
  act c d e := LeftModule.coneActHom (φ.left c) d e
  id_act c := (LeftModule.cone (φ.left c)).id_act
  act_act c := (LeftModule.cone (φ.left c)).act_act
  commute a b d e g p f := by
    obtain ⟨x, y⟩ := p
    change TensorProduct.lift ((P.left a).coneAct (Q.left a) d e)
        (g ⊗ₜ TensorProduct.lift ((P.right d).coneAct (Q.right d) a b) ((x, y) ⊗ₜ f)) =
      TensorProduct.lift ((P.right e).coneAct (Q.right e) a b)
        (TensorProduct.lift ((P.left b).coneAct (Q.left b) d e) (g ⊗ₜ (x, y)) ⊗ₜ f)
    erw [TensorProduct.lift.tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
      TensorProduct.lift.tmul]
    exact Prod.ext (P.commute a b d e ((D.Hom d e).sgn g) x f)
      (Q.commute a b d e g y f)

/-- Fixing the source object of the bimodule cofiber gives the left module cone. -/
theorem Hom.cofiber_left {P Q : Bimodule C D} (φ : Hom P Q) (c : C.Obj) :
    φ.cofiber.left c = LeftModule.cone (φ.left c) := rfl

/-- Fixing the target object of the bimodule cofiber gives the right module cone. -/
theorem Hom.cofiber_right {P Q : Bimodule C D} (φ : Hom P Q) (d : D.Obj) :
    φ.cofiber.right d = RightModule.cone (φ.right d) := rfl

/-- The canonical map into the bimodule cofiber (X l.3806–3810). -/
def Hom.cofiberIncl {P Q : Bimodule C D} (φ : Hom P Q) : Hom Q φ.cofiber where
  app c d := GComplex.coneIncl (φ.app c d)
  natural_right a b d x f := by
    change (0, ((Q.right d).act a b).f (x ⊗ₜ f)) =
      TensorProduct.lift ((P.right d).coneAct (Q.right d) a b) ((0, x) ⊗ₜ f)
    erw [TensorProduct.lift.tmul, RightModule.coneAct_apply]
    exact Prod.ext (by simp) rfl
  natural_left c d e g x := by
    change (0, (Q.act c d e).f (g ⊗ₜ x)) =
      TensorProduct.lift ((P.left c).coneAct (Q.left c) d e) (g ⊗ₜ (0, x))
    erw [TensorProduct.lift.tmul, LeftModule.coneAct_apply]
    exact Prod.ext (by simp) rfl

end ExoticS4.Strict.Bimodule

namespace ExoticS4.DGCat

open Strict TensorProduct

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- The arrow maps of a dg functor form a strict map from the source diagonal
to the restricted target diagonal (X l.3806, 8149). -/
def DGFunctor.relativeDiagonalMap (F : DGFunctor C D) :
    Bimodule.Hom (Bimodule.diagonal C) ((Bimodule.ofFunctor F).restrictTarget F) where
  app := F.map
  natural_right a b c g f := F.map_comp a b c f g
  natural_left a b c g f := F.map_comp a b c f g

/-- The strict source bimodule `cofib(C → D(F -, F -))` (X l.3806–3809, 8149). -/
def DGFunctor.relativeCofiber (F : DGFunctor C D) : Bimodule C C :=
  F.relativeDiagonalMap.cofiber

/-- Strictness's left-module test uses the left slice of the relative cofiber. -/
theorem DGFunctor.relativeCofiber_left (F : DGFunctor C D) (a : C.Obj) :
    F.relativeCofiber.left a = F.leftCofiber a := rfl

/-- Strictness's right-module test uses the right slice of the relative cofiber. -/
theorem DGFunctor.relativeCofiber_right (F : DGFunctor C D) (a : C.Obj) :
    F.relativeCofiber.right a = F.rightCofiber a := rfl

end ExoticS4.DGCat
