/-
The residual right dg action on a bar tensor of a bimodule.
Route S K.0; F l.214-216, X l.253-256.
-/
module

public import ExoticS4.Lib.Strict.Bimodule
public import ExoticS4.Lib.Strict.BarEndpoint

/-!
# A bar tensor with a bimodule is a right dg module

For `P : Bimodule C D` and a right `D`-module `M`, the complexes
`M ⊗^L_D P(c,-)` carry the remaining right `C` action. This uses the full dg
and quantum gradings, not only closed morphisms of degree zero.
-/

@[expose] public section

namespace ExoticS4.Strict.Bimodule

open TensorProduct DGCat DGCat.BarEndpoint
variable {k : Type} [CommRing k] {C D : DGCat k}

/-- The right action on the last factor, as a family linear in the arrow. -/
def rightParam (P : Bimodule C D) (a b : C.Obj) :
    (C.Hom a b).V →ₗ[k] (∀ d, (P.obj b d).V →ₗ[k] (P.obj a d).V) :=
  LinearMap.pi fun d => ((P.right d).actR a b).flip

/-- The remaining right action on the bar complex, as a bilinear map. -/
noncomputable def barActR (P : Bimodule C D) (M : D.RightModule) (a b : C.Obj) :
    (barTensor M (P.left b)).V →ₗ[k] (C.Hom a b).V →ₗ[k] (barTensor M (P.left a)).V :=
  ((barMapLinear false M (P.left b) (P.left a)).comp (P.rightParam a b)).flip

theorem barActR_apply (P : Bimodule C D) (M : D.RightModule) (a b : C.Obj)
    (x : (barTensor M (P.left b)).V) (f : (C.Hom a b).V) :
    P.barActR M a b x f =
      barMapV false M (L := P.left b) (L' := P.left a)
        (fun d => ((P.right d).actR a b).flip f) x := rfl

/-- Differential of the remaining right action. -/
theorem d_barActR (P : Bimodule C D) (M : D.RightModule) (a b : C.Obj)
    (x : (barTensor M (P.left b)).V) (f : (C.Hom a b).V) :
    (barTensor M (P.left a)).d (P.barActR M a b x f) =
      P.barActR M a b ((barTensor M (P.left b)).d x) f +
        P.barActR M a b ((barTensor M (P.left b)).sgn x) ((C.Hom a b).d f) := by
  simpa only [barActR_apply, sg_false, one_smul, LinearMap.comp_apply] using
    sub_eq_iff_eq_add'.mp
    ((barMapV_d false M (L := P.left b) (L' := P.left a)
      (fun d => ((P.right d).actR a b).flip f)
      (fun d => ((P.right d).actR a b).flip ((C.Hom a b).d f) ∘ₗ (P.obj b d).sgn)
      (fun d e g y => (P.commute a b d e g y f).symm)
      (fun d y =>
        show (P.obj a d).d ((P.right d).actR a b y f) -
            sg false • (P.right d).actR a b ((P.obj b d).d y) f =
            (P.right d).actR a b ((P.obj b d).sgn y) ((C.Hom a b).d f) from by
          simpa only [sg_false, one_smul] using
            (congrArg (fun z => z - (P.right d).actR a b ((P.obj b d).d y) f)
              ((P.right d).d_actR a b y f)).trans (add_sub_cancel_left _ _)) x).trans
      (LinearMap.congr_fun (barMapV_parity M (L := P.left b) (L' := P.left a)
        (fun d => ((P.right d).actR a b).flip ((C.Hom a b).d f))) x))

/-- The identity exterior arrow acts as the identity on every bar length. -/
theorem barActR_id (P : Bimodule C D) (M : D.RightModule) (a : C.Obj)
    (x : (barTensor M (P.left a)).V) : P.barActR M a a x (C.id a) = x :=
  (barMapV_congr false M (L := P.left a) (L' := P.left a)
    (g := fun d => ((P.right d).actR a a).flip (C.id a))
    (g' := fun _ => LinearMap.id) (fun d y => (P.right d).actR_id a y) x).trans
      (barMapV_id M (L := P.left a) x)

/-- Associativity of the remaining right action on every bar length. -/
theorem barActR_assoc (P : Bimodule C D) (M : D.RightModule) (a b c : C.Obj)
    (f : (C.Hom a b).V) (g : (C.Hom b c).V) (x : (barTensor M (P.left c)).V) :
    P.barActR M a b (P.barActR M b c x g) f = P.barActR M a c x (C.compL a b c g f) :=
  (barMapV_comp false false M (L := P.left c) (L' := P.left b) (L'' := P.left a)
    (fun d => ((P.right d).actR a b).flip f)
    (fun d => ((P.right d).actR b c).flip g) x).trans
      (barMapV_congr false M (L := P.left c) (L' := P.left a)
        (g' := fun d => ((P.right d).actR a c).flip (C.compL a b c g f))
        (fun d y => (P.right d).actR_actR a b c f g y) x)

/-- The remaining action adds both bidegrees. -/
theorem barActR_mem (P : Bimodule C D) (M : D.RightModule) (a b : C.Obj)
    {x : (barTensor M (P.left b)).V} {f : (C.Hom a b).V} {h₁ q₁ h₂ q₂ h q : ℤ}
    (hx : x ∈ (barTensor M (P.left b)).deg h₁ q₁) (hf : f ∈ (C.Hom a b).deg h₂ q₂)
    (hh : h₁ + h₂ = h) (hq : q₁ + q₂ = q) :
    P.barActR M a b x f ∈ (barTensor M (P.left a)).deg h q := by
  simpa only [barActR_apply, hh, hq] using
    barMapV_bideg false h₂ q₂ M (L := P.left b) (L' := P.left a)
      (fun d => ((P.right d).actR a b).flip f)
      (fun d _ _ y hy => (P.right d).actR_mem a b hy hf rfl rfl) h₁ q₁ x hx

/-- The remaining right action as a bigraded chain map. -/
noncomputable def barActRHom (P : Bimodule C D) (M : D.RightModule) (a b : C.Obj) :
    GComplex.Hom ((barTensor M (P.left b)).tensor (C.Hom a b)) (barTensor M (P.left a)) where
  f := TensorProduct.lift (P.barActR M a b)
  comm := by
    refine TensorProduct.ext' fun x f => ?_
    change TensorProduct.lift (P.barActR M a b)
      (((barTensor M (P.left b)).d x) ⊗ₜ f +
        ((barTensor M (P.left b)).sgn x) ⊗ₜ (C.Hom a b).d f) =
          (barTensor M (P.left a)).d (TensorProduct.lift (P.barActR M a b) (x ⊗ₜ f))
    simpa only [map_add, TensorProduct.lift.tmul] using (P.d_barActR M a b x f).symm
  deg_le h q := GComplex.tensorDeg_le _ _ fun h₁ q₁ x f hx hf =>
    P.barActR_mem M a b hx hf (by omega) (by omega)

/-- Tensoring a right `D`-module with a `C`-`D` bimodule gives a right `C`-module.
All residual-action laws are proved, including the chain-map property. -/
noncomputable def tensorRight (P : Bimodule C D) (M : D.RightModule) : C.RightModule where
  obj c := barTensor M (P.left c)
  act := P.barActRHom M
  act_id a x := by
    change TensorProduct.lift (P.barActR M a a) (x ⊗ₜ C.id a) = x
    simpa only [TensorProduct.lift.tmul] using P.barActR_id M a x
  act_act a b c f g x := by
    change TensorProduct.lift (P.barActR M a b)
      (TensorProduct.lift (P.barActR M b c) (x ⊗ₜ g) ⊗ₜ f) =
        TensorProduct.lift (P.barActR M a c) (x ⊗ₜ C.compL a b c g f)
    simpa only [TensorProduct.lift.tmul] using P.barActR_assoc M a b c f g x

/-- The map induced by a change of right coefficient, natural in every arrow
of the residual category (X 3447–3472, 4330–4332). -/
noncomputable def tensorRightMap (P : Bimodule C D) {M M' : D.RightModule}
    (φ : M.Hom M') : (P.tensorRight M).Hom (P.tensorRight M') where
  app c := barMapRight φ (P.left c)
  natural a b f x :=
    barMapRight_barMapV φ false (L := P.left b) (L' := P.left a)
      (fun d => ((P.right d).actR a b).flip f) x

end ExoticS4.Strict.Bimodule
