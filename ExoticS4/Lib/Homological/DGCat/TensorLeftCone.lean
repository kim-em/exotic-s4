/-
Testing bimodule cofibers in the normalized relative construction (X l.3808–3811).
-/
module

public import ExoticS4.Lib.Homological.DGCat.DerivedChangeOfRings
public import ExoticS4.Lib.Homological.DGCat.RelativeBarLayers

/-!
# The bimodule cofiber after tensoring with a left module

The right-module cone comparison is equivariant for the remaining left
action. The first projection intertwines the action twisted by the parity
of the exterior arrow, as required by the suspension in the cofiber.
-/

@[expose] public section

set_option maxSynthPendingDepth 16

namespace ExoticS4.Strict.Bimodule

open DGCat TensorProduct

variable {k : Type} [CommRing k] {C D : DGCat k} {P Q : Bimodule C D}

/-- The left action on the test is the action on the first coefficient of the bar. -/
theorem tensorLeft_actL (P : Bimodule C D) (X : C.LeftModule) (d e : D.Obj)
    (g : (D.Hom d e).V) (x : ((P.tensorLeft X).obj d).V) :
    (P.tensorLeft X).actL d e g x =
      barMapFirst (fun c => (P.left c).actL d e g) X x :=
  (BarReassociate.tensor_actL X.asBimodule P () d e g x).trans
    (X.asBimodule.barActL_apply P () d e g x)

/-- A strict right-module map acts on the first coefficient of the bar. -/
theorem barMapRight_first {M N : C.RightModule} (f : M.Hom N) (X : C.LeftModule) :
    (barMapRight f X).f = barMapFirst (fun c => (f.app c).f) X :=
  barTensor_ext fun s y => (barMapRV_incl f X s y).trans (barMapFirst_incl _ X s y).symm

private theorem barMapFirst_square {M₀ M₁ M₂ M₃ : C.RightModule} (X : C.LeftModule)
    (a : ∀ c, (M₀.obj c).V →ₗ[k] (M₁.obj c).V)
    (b : ∀ c, (M₀.obj c).V →ₗ[k] (M₂.obj c).V)
    (c' : ∀ c, (M₁.obj c).V →ₗ[k] (M₃.obj c).V)
    (d : ∀ c, (M₂.obj c).V →ₗ[k] (M₃.obj c).V)
    (h : ∀ c x, c' c (a c x) = d c (b c x)) (z : (barTensor M₀ X).V) :
    barMapFirst c' X (barMapFirst a X z) = barMapFirst d X (barMapFirst b X z) :=
  LinearMap.congr_fun ((barMapFirst_comp c' a X).trans
    ((barMapFirst_congr h X).trans (barMapFirst_comp d b X).symm)) z

/-- Tensor with a fixed left module on the level of strict bimodule maps
(X l.3808–3811). -/
noncomputable def Hom.tensorLeft (φ : Hom P Q) (X : C.LeftModule) :
    (P.tensorLeft X).Hom (Q.tensorLeft X) where
  app d := barMapRight (φ.right d) X
  natural d e g x := by
    change (barMapRight (φ.right e) X).f ((P.tensorLeft X).actL d e g x) =
      (Q.tensorLeft X).actL d e g ((barMapRight (φ.right d) X).f x)
    erw [P.tensorLeft_actL X d e g x,
      Q.tensorLeft_actL X d e g ((barMapRight (φ.right d) X).f x),
      barMapRight_first (φ.right d) X, barMapRight_first (φ.right e) X]
    exact barMapFirst_square (M₀ := P.right d) (M₁ := P.right e)
      (M₂ := Q.right d) (M₃ := Q.right e) X
      (fun c => (P.left c).actL d e g) (fun c => (φ.app c d).f)
      (fun c => (φ.app c e).f) (fun c => (Q.left c).actL d e g)
      (fun c z => φ.natural_left c d e g z) x

/-- The bar of the bimodule cofiber, evaluated on a left module, maps to the
cone of the tested map of left modules (X l.3808–3811). -/
noncomputable def Hom.tensorLeftCofiber (φ : Hom P Q) (X : C.LeftModule) :
    (φ.cofiber.tensorLeft X).Hom (LeftModule.cone (φ.tensorLeft X)) where
  app d := rightBarCone (φ.right d) X
  natural d e g x := by
    change (rightBarCone (φ.right e) X).f ((φ.cofiber.tensorLeft X).actL d e g x) =
      (LeftModule.cone (φ.tensorLeft X)).actL d e g ((rightBarCone (φ.right d) X).f x)
    erw [φ.cofiber.tensorLeft_actL X d e g x, LeftModule.cone_actL]
    have hf := barMapFirst_square (M₀ := φ.cofiber.right d) (M₁ := φ.cofiber.right e)
      (M₂ := P.right d) (M₃ := P.right e) X
      (fun c => (φ.cofiber.left c).actL d e g) (rightConeFst (φ.right d))
      (rightConeFst (φ.right e)) (fun c => (P.left c).actL d e ((D.Hom d e).sgn g))
      (fun c z => by
        obtain ⟨p, q⟩ := z
        change ((φ.cofiber.left c).actL d e g (p, q)).1 =
          (P.left c).actL d e ((D.Hom d e).sgn g) p
        exact congrArg Prod.fst (LeftModule.cone_actL (φ.left c) d e g p q)) x
    have hs := barMapFirst_square (M₀ := φ.cofiber.right d) (M₁ := φ.cofiber.right e)
      (M₂ := Q.right d) (M₃ := Q.right e) X
      (fun c => (φ.cofiber.left c).actL d e g) (rightConeSnd (φ.right d))
      (rightConeSnd (φ.right e)) (fun c => (Q.left c).actL d e g)
      (fun c z => by
        obtain ⟨p, q⟩ := z
        change ((φ.cofiber.left c).actL d e g (p, q)).2 = (Q.left c).actL d e g q
        exact congrArg Prod.snd (LeftModule.cone_actL (φ.left c) d e g p q)) x
    refine Prod.ext ?_ ?_
    · exact hf.trans (P.tensorLeft_actL X d e ((D.Hom d e).sgn g) _).symm
    · exact hs.trans (Q.tensorLeft_actL X d e g _).symm

/-- The tensor-left cofiber comparison is an objectwise quasi-isomorphism
over every commutative ring (X l.3808–3811). -/
theorem Hom.tensorLeftCofiber_quasiIso (φ : Hom P Q) (X : C.LeftModule) (d : D.Obj) :
    ((φ.tensorLeftCofiber X).app d).QuasiIso :=
  (rightBarCone (φ.right d) X).quasiIso_of_bijective (rightBarCone_bijective (φ.right d) X)

end ExoticS4.Strict.Bimodule
