/-
Composition of strict dg bimodules by the two-sided bar construction.
Route S K.0; F l.214-216, X l.253-256.
-/
module

public import ExoticS4.Lib.Strict.BarRightAction
public import ExoticS4.Lib.Strict.BarFirst

/-!
# The composite dg bimodule

The two remaining external actions on `Q(-,e) ⊗^L_D P(c,-)` act on its
first and last factors. Both are dg actions in every bidegree and they
commute strictly. This constructs a composite bimodule, before proving
bar reassociation or the bicategory coherence laws.
-/

@[expose] public section
namespace ExoticS4.Strict.Bimodule
open TensorProduct DGCat
variable {k : Type} [CommRing k] {C D E : DGCat k}

/-- The left action on the first factor, linear in its arrow. -/
def leftParam (Q : Bimodule D E) (e f : E.Obj) :
    (E.Hom e f).V →ₗ[k] (∀ d, (Q.obj d e).V →ₗ[k] (Q.obj d f).V) :=
  LinearMap.pi fun d => (Q.left d).actL e f

/-- The remaining left action on the bar complex. -/
noncomputable def barActL (P : Bimodule C D) (Q : Bimodule D E) (c : C.Obj) (e f : E.Obj) :
    (E.Hom e f).V →ₗ[k] (tensorObj P Q c e).V →ₗ[k] (tensorObj P Q c f).V :=
  (barMapFirstLinear (Q.right e) (Q.right f) (P.left c)).comp (Q.leftParam e f)

theorem barActL_apply (P : Bimodule C D) (Q : Bimodule D E) (c : C.Obj) (e f : E.Obj)
    (a : (E.Hom e f).V) (x : (tensorObj P Q c e).V) :
    P.barActL Q c e f a x = barMapFirst (fun d => (Q.left d).actL e f a) (P.left c) x := rfl

/-- Leibniz rule for the residual left action, on the entire bar. -/
theorem d_barActL (P : Bimodule C D) (Q : Bimodule D E) (c : C.Obj) (e f : E.Obj)
    (a : (E.Hom e f).V) (x : (tensorObj P Q c e).V) :
    (tensorObj P Q c f).d (P.barActL Q c e f a x) =
      P.barActL Q c e f ((E.Hom e f).d a) x +
        P.barActL Q c e f ((E.Hom e f).sgn a) ((tensorObj P Q c e).d x) :=
  LinearMap.congr_fun (barMapFirst_d
    (fun d => (Q.left d).actL e f a)
    (fun d => (Q.left d).actL e f ((E.Hom e f).d a))
    (fun d => (Q.left d).actL e f ((E.Hom e f).sgn a))
    (fun d y => (Q.left d).d_actL e f a y)
    (fun d y => ((Q.act d e f).sgn_apply (a ⊗ₜ y)).symm)
    (fun d d' y h => Q.commute d d' e f ((E.Hom e f).sgn a) y h)
    (P.left c)) x

/-- The remaining left action is unital on every bar length. -/
theorem barActL_id (P : Bimodule C D) (Q : Bimodule D E) (c : C.Obj) (e : E.Obj)
    (x : (tensorObj P Q c e).V) : P.barActL Q c e e (E.id e) x = x :=
  (LinearMap.congr_fun (barMapFirst_congr (M := Q.right e) (M' := Q.right e)
    (g := fun d => (Q.left d).actL e e (E.id e)) (g' := fun _ => LinearMap.id)
    (fun d y => Q.id_act d e y) (P.left c)) x).trans
      (LinearMap.congr_fun (barMapFirst_id (Q.right e) (P.left c)) x)

/-- The remaining left action is associative on every bar length. -/
theorem barActL_assoc (P : Bimodule C D) (Q : Bimodule D E) (c : C.Obj) (e f g : E.Obj)
    (a : (E.Hom e f).V) (b : (E.Hom f g).V) (x : (tensorObj P Q c e).V) :
    P.barActL Q c f g b (P.barActL Q c e f a x) = P.barActL Q c e g (E.compL e f g b a) x :=
  (LinearMap.congr_fun (barMapFirst_comp
    (M := Q.right e) (M' := Q.right f) (M'' := Q.right g)
    (fun d => (Q.left d).actL f g b) (fun d => (Q.left d).actL e f a) (P.left c)) x).trans
      (LinearMap.congr_fun (barMapFirst_congr (M := Q.right e) (M' := Q.right g)
        (g' := fun d => (Q.left d).actL e g (E.compL e f g b a))
        (fun d y => Q.act_act d e f g a b y) (P.left c)) x)

/-- The residual left action adds both bidegrees. -/
theorem barActL_mem (P : Bimodule C D) (Q : Bimodule D E) (c : C.Obj) (e f : E.Obj)
    {a : (E.Hom e f).V} {x : (tensorObj P Q c e).V} {h₁ q₁ h₂ q₂ h q : ℤ}
    (ha : a ∈ (E.Hom e f).deg h₁ q₁) (hx : x ∈ (tensorObj P Q c e).deg h₂ q₂)
    (hh : h₁ + h₂ = h) (hq : q₁ + q₂ = q) :
    P.barActL Q c e f a x ∈ (tensorObj P Q c f).deg h q := by
  change barMapFirst (fun d => (Q.left d).actL e f a) (P.left c) x ∈
    (barTensor (Q.right f) (P.left c)).deg h q
  simpa only [hh, hq] using
    barMapFirst_bideg (M := Q.right e) (M' := Q.right f) h₁ q₁
      (fun d => (Q.left d).actL e f a)
      (fun d _ _ y hy => (Q.left d).actL_mem e f ha hy rfl rfl) (P.left c) h₂ q₂ x hx

/-- The remaining left action as a bigraded chain map. -/
noncomputable def barActLHom (P : Bimodule C D) (Q : Bimodule D E) (c : C.Obj) (e f : E.Obj) :
    GComplex.Hom ((E.Hom e f).tensor (tensorObj P Q c e)) (tensorObj P Q c f) where
  f := TensorProduct.lift (P.barActL Q c e f)
  comm := by
    refine TensorProduct.ext' fun a x => ?_
    change TensorProduct.lift (P.barActL Q c e f)
      ((E.Hom e f).d a ⊗ₜ x + (E.Hom e f).sgn a ⊗ₜ (tensorObj P Q c e).d x) =
        (tensorObj P Q c f).d (TensorProduct.lift (P.barActL Q c e f) (a ⊗ₜ x))
    simpa only [map_add, TensorProduct.lift.tmul] using (P.d_barActL Q c e f a x).symm
  deg_le h q := GComplex.tensorDeg_le _ _ fun h₁ q₁ a x ha hx =>
    P.barActL_mem Q c e f ha hx (by omega) (by omega)

/-- The two external actions commute on the entire derived tensor product. -/
theorem barActL_barActR (P : Bimodule C D) (Q : Bimodule D E)
    (a b : C.Obj) (e f : E.Obj) (g : (E.Hom e f).V) (x : (tensorObj P Q b e).V)
    (h : (C.Hom a b).V) :
    P.barActL Q a e f g (P.barActR (Q.right e) a b x h) =
      P.barActR (Q.right f) a b (P.barActL Q b e f g x) h :=
  LinearMap.congr_fun (barMapFirst_barMapV (M := Q.right e) (M' := Q.right f)
    (fun d => (Q.left d).actL e f g) (L := P.left b) (L' := P.left a)
    (fun d => ((P.right d).actR a b).flip h)) x

/-- Composition of strict dg bimodules by the two-sided bar construction.
The object values are `tensorObj`, with both residual dg actions constructed.
Bar reassociation and the bicategory coherence laws remain separate theorems. -/
noncomputable def tensor (P : Bimodule C D) (Q : Bimodule D E) : Bimodule C E where
  right e := P.tensorRight (Q.right e)
  act := P.barActLHom Q
  id_act c e x := by
    change TensorProduct.lift (P.barActL Q c e e) (E.id e ⊗ₜ x) = x
    erw [TensorProduct.lift.tmul]
    exact P.barActL_id Q c e x
  act_act c e f g a b x := by
    change TensorProduct.lift (P.barActL Q c f g)
      (b ⊗ₜ TensorProduct.lift (P.barActL Q c e f) (a ⊗ₜ x)) =
        TensorProduct.lift (P.barActL Q c e g) (E.compL e f g b a ⊗ₜ x)
    erw [TensorProduct.lift.tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    exact P.barActL_assoc Q c e f g a b x
  commute a b e f g x h := by
    change TensorProduct.lift (P.barActL Q a e f)
      (g ⊗ₜ TensorProduct.lift (P.barActR (Q.right e) a b) (x ⊗ₜ h)) =
        TensorProduct.lift (P.barActR (Q.right f) a b)
          (TensorProduct.lift (P.barActL Q b e f) (g ⊗ₜ x) ⊗ₜ h)
    erw [TensorProduct.lift.tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
      TensorProduct.lift.tmul]
    exact P.barActL_barActR Q a b e f g x h

/-- The constructed composite has exactly the advertised bar complex at each pair of objects. -/
theorem tensor_obj (P : Bimodule C D) (Q : Bimodule D E) (c : C.Obj) (e : E.Obj) :
    (P.tensor Q).obj c e = tensorObj P Q c e := rfl

end ExoticS4.Strict.Bimodule
