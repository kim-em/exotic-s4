/-
Suspension of a left dg module and its two-sided bar (X l.255, 3810).
-/
module

public import ExoticS4.Lib.Homological.DGCat.RelativeConeComparison

/-!
# Suspension and testing

Suspension of a left module twists its action by the parity of the arrow.
On the tested bar this is precisely the odd endpoint map on the suspended
coefficients, with the sign propagated through the retained bar letters.
-/

@[expose] public section

set_option maxSynthPendingDepth 16

namespace ExoticS4.DGCat

open TensorProduct

variable {k : Type} [CommRing k] {C : DGCat k}

/-- Suspend a left module, including the Koszul sign on its left action
(X l.255, 3810). -/
def LeftModule.suspend (L : C.LeftModule) : C.LeftModule where
  obj a := (L.obj a).shift
  act a b :=
    { f := TensorProduct.lift (L.actL a b ∘ₗ (C.Hom a b).sgn)
      comm := by
        refine TensorProduct.ext' fun g (x : (L.obj a).V) => ?_
        change TensorProduct.lift (L.actL a b ∘ₗ (C.Hom a b).sgn)
            ((C.Hom a b).d g ⊗ₜ[k] x + (C.Hom a b).sgn g ⊗ₜ[k] (-(L.obj a).d x)) =
          -(L.obj b).d (TensorProduct.lift (L.actL a b ∘ₗ (C.Hom a b).sgn) (g ⊗ₜ[k] x))
        rw [map_add, TensorProduct.lift.tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
        simp only [LinearMap.comp_apply, L.d_actL, GComplex.sgn_sgn, GComplex.d_sgn, map_neg,
          LinearMap.neg_apply]
        abel
      deg_le h q := GComplex.tensorDeg_le _ _ fun hg qg g x hgd hxd => by
        change (L.obj a).V at x
        change TensorProduct.lift (L.actL a b ∘ₗ (C.Hom a b).sgn) (g ⊗ₜ[k] x) ∈
          (L.obj b).deg (h + 1) q
        erw [TensorProduct.lift.tmul, LinearMap.comp_apply]
        exact L.actL_mem a b ((C.Hom a b).sgn_mem hgd) hxd (by omega) (by omega) }
  id_act a x := by
    change TensorProduct.lift (L.actL a a ∘ₗ (C.Hom a a).sgn) (C.id a ⊗ₜ[k] x) = x
    erw [TensorProduct.lift.tmul, LinearMap.comp_apply, C.sgn_id, L.id_actL]
  act_act a b c f g x := by
    change TensorProduct.lift (L.actL b c ∘ₗ (C.Hom b c).sgn)
        (g ⊗ₜ[k] TensorProduct.lift (L.actL a b ∘ₗ (C.Hom a b).sgn) (f ⊗ₜ[k] x)) =
      TensorProduct.lift (L.actL a c ∘ₗ (C.Hom a c).sgn) (C.compL a b c g f ⊗ₜ[k] x)
    erw [TensorProduct.lift.tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    simp only [LinearMap.comp_apply, C.sgn_compL]
    exact L.actL_actL a b c ((C.Hom a b).sgn f) ((C.Hom b c).sgn g) x

/-- The suspended action is the original action twisted by the arrow's parity. -/
theorem LeftModule.suspend_actL (L : C.LeftModule) (a b : C.Obj)
    (f : (C.Hom a b).V) (x : (L.obj a).V) :
    L.suspend.actL a b f x = L.actL a b ((C.Hom a b).sgn f) x := by
  change TensorProduct.lift (L.actL a b ∘ₗ (C.Hom a b).sgn) (f ⊗ₜ[k] x) = _
  exact TensorProduct.lift.tmul f x

/-- Remainder projection of left modules, including its action on the
suspended unit cofiber (X l.3808–3811). -/
def LeftModule.remainderProjection {L P Q : C.LeftModule} (u : L.Hom P) (v : P.Hom Q) :
    (LeftModule.cone v).Hom (LeftModule.cone u).suspend where
  app c := GComplex.remainderProjection (u.app c) (v.app c)
  natural a b g p := by
    obtain ⟨x, y⟩ := p
    change (0, (P.coneAct Q a b g (x, y)).1) =
      (LeftModule.cone u).suspend.actL a b g (0, x)
    erw [LeftModule.suspend_actL (LeftModule.cone u) a b g (0, x)]
    change (0, P.actL a b ((C.Hom a b).sgn g) x) =
      TensorProduct.lift (L.coneAct P a b) ((C.Hom a b).sgn g ⊗ₜ[k] (0, x))
    erw [TensorProduct.lift.tmul, LeftModule.coneAct_apply, map_zero]

/-- The odd identity on coefficients gives a test of the suspended module
from the suspension of the original tested bar (X l.255, 3810). -/
noncomputable def barTensorSuspend (M : C.RightModule) (L : C.LeftModule) :
    GComplex.Hom (barTensor M L).shift (barTensor M L.suspend) where
  f := barMapV true M (L := L) (L' := L.suspend) (fun _ => LinearMap.id)
  comm := by
    refine LinearMap.ext fun x => ?_
    have h := barMapV_d true M (L := L) (L' := L.suspend) (fun _ => LinearMap.id)
      (fun _ => 0)
      (fun a b g z => by
        change L.actL a b g z = L.suspend.actL a b ((C.Hom a b).sgn g) z
        erw [L.suspend_actL a b ((C.Hom a b).sgn g) z, GComplex.sgn_sgn])
      (fun c z => by
        change -(L.obj c).d z - sg true • ((L.obj c).d z) = 0
        simp only [sg_true, neg_smul, one_smul, sub_self]) x
    erw [barMapV_zero false M (L := L) (L' := L.suspend) x] at h
    simp only [sg_true, neg_smul, one_smul, sub_neg_eq_add] at h
    exact (map_neg _ _).trans (eq_neg_of_add_eq_zero_left h).symm
  deg_le h q x hx := by
    have hy := barMapV_deg true (-1) M (L := L) (L' := L.suspend)
      (fun _ => LinearMap.id) (fun c a b z hz => by
        change z ∈ (L.obj c).deg (a + -1 + 1) b
        simpa only [show a + -1 + 1 = a by omega] using hz)
      (h + 1) q x hx
    change barMapV true M (L := L) (L' := L.suspend) (fun _ => LinearMap.id) x ∈
      (barTensor M L.suspend).deg h q
    rw [show h + 1 + -1 = h by omega] at hy
    exact hy

/-- The odd identity is its own inverse after exchanging the source and
target coefficient suspensions (X l.255, 3810). -/
theorem barTensorSuspend_bijective (M : C.RightModule) (L : C.LeftModule) :
    Function.Bijective (barTensorSuspend M L).f := by
  let g := barMapV true M (L := L.suspend) (L' := L) (fun _ => LinearMap.id)
  have h : Function.LeftInverse g (barTensorSuspend M L).f := fun x => by
    change barMapV true M (L := L.suspend) (L' := L) (fun _ => LinearMap.id)
      (barMapV true M (L := L) (L' := L.suspend) (fun _ => LinearMap.id) x) = x
    erw [barMapV_comp true true M]
    exact barMapV_id M (L := L) x
  have h' : Function.RightInverse g (barTensorSuspend M L).f := fun x => by
    change barMapV true M (L := L) (L' := L.suspend) (fun _ => LinearMap.id)
      (barMapV true M (L := L.suspend) (L' := L) (fun _ => LinearMap.id) x) = x
    erw [barMapV_comp true true M]
    exact barMapV_id M (L := L.suspend) x
  exact ⟨h.injective, h'.surjective⟩

end ExoticS4.DGCat
