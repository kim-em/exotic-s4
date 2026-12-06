/-
Unit augmentations under derived bar composition, Route S K.0.
Paper F lines 214–216, 299–311.
-/
module

public import ExoticS4.Lib.Strict.BarFirstCone
public import ExoticS4.Lib.Strict.BarUnit
public import ExoticS4.Lib.Strict.BarRightUnit

/-!
# Unit augmentations under bar composition

The explicit Yoneda contractions contract the cones of the unit augmentations
objectwise. Testing those cones with another bar proves the quasi-isomorphisms
needed to cancel the middle evaluations in the unit triangle.
-/

@[expose] public section

namespace ExoticS4.Strict.Bimodule

open DGCat DGCat.BarEndpoint

set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [CommRing k] {C D E : DGCat k}

private def splitConeContraction {A B : GComplex k} (f : GComplex.Hom A B)
    (s : GComplex.Hom B A) (K : A.V →ₗ[k] A.V) :
    (GComplex.cone f).V →ₗ[k] (GComplex.cone f).V :=
  ((-K ∘ₗ LinearMap.fst k A.V B.V) + (s.f ∘ₗ LinearMap.snd k A.V B.V)).prod 0

private theorem splitConeContraction_spec {A B : GComplex k} (f : GComplex.Hom A B)
    (s : GComplex.Hom B A) (K : A.V →ₗ[k] A.V)
    (hs : ∀ b, f.f (s.f b) = b) (hK : ∀ a, f.f (K a) = 0)
    (h : ∀ a, A.d (K a) + K (A.d a) = a - s.f (f.f a))
    (z : (GComplex.cone f).V) :
    (GComplex.cone f).d (splitConeContraction f s K z) +
      splitConeContraction f s K ((GComplex.cone f).d z) = z := by
  obtain ⟨a, b⟩ := z
  have hk (a : A.V) (b : B.V) : splitConeContraction f s K (a, b) = (-K a + s.f b, 0) := rfl
  rw [hk, GComplex.cone_d_apply f a b, GComplex.cone_d_apply, hk]
  refine Prod.ext ?_ ?_
  · change -A.d (-K a + s.f b) + (-K (-A.d a) + s.f (f.f a + B.d b)) = a
    simp only [map_add, map_neg, neg_neg, ← s.comm_apply]
    calc
      _ = A.d (K a) + K (A.d a) + s.f (f.f a) := by abel
      _ = a := eq_sub_iff_add_eq.mp (h a)
  · change f.f (-K a + s.f b) + B.d 0 + 0 = b
    rw [map_zero, add_zero, add_zero, map_add, map_neg, hK, neg_zero, zero_add, hs]

private theorem yonedaAug_K (M : D.RightModule) (a : D.Obj)
    (x : (barTensor M (D.yoneda a)).V) : (yonedaAug M a).f (yonedaK M a x) = 0 := by
  change ((yonedaAug M a).f ∘ₗ yonedaK M a) x = (0 : _ →ₗ[k] _) x
  exact LinearMap.congr_fun (barTensor_ext fun s z =>
    (congrArg (yonedaAug M a).f (yonedaK_incl M a s z)).trans
      (yonedaAug_incl_succ M a s _)) x

private theorem coyonedaAug_K (L : D.LeftModule) (a : D.Obj)
    (x : (barTensor (D.coyoneda a) L).V) :
    (coyonedaAug L a).f (coyonedaK L a x) = 0 := by
  change ((coyonedaAug L a).f ∘ₗ coyonedaK L a) x = (0 : _ →ₗ[k] _) x
  exact LinearMap.congr_fun (barTensor_ext fun s z =>
    (congrArg (coyonedaAug L a).f (coyonedaK_incl L a s z)).trans
      (coyonedaAug_incl_succ L a s _)) x

/-- Evaluating the intermediate right unit still gives an objectwise quasi-isomorphism
after composing with any later bar, over an arbitrary commutative ring. -/
theorem rightUnitHom_tensor_id_quasiIso (P : Bimodule C D) (Q : Bimodule D E)
    (c : C.Obj) (e : E.Obj) :
    (((rightUnitHom P).tensor (Hom.id Q)).app c e).QuasiIso := by
  let φ := (rightUnitHom P).left c
  let M := Q.right e
  have hc : (barTensor M (LeftModule.cone φ)).Acyclic :=
    barTensor_acyclic_of_contractions M (LeftModule.cone φ)
      (fun d => splitConeContraction (coyonedaAug (P.left c) d)
        (coyonedaUnit (P.left c) d) (coyonedaK (P.left c) d))
      (fun d => splitConeContraction_spec _ _ _ (coyonedaAug_unit (P.left c) d)
        (coyonedaAug_K (P.left c) d) (coyonedaK_spec (P.left c) d))
  have hf := barMap_quasiIso_of_cone M φ hc
  have hm (x) : (((rightUnitHom P).tensor (Hom.id Q)).app c e).f x = (barMap M φ).f x :=
    barMapRight_id ((Hom.id Q).right e) (fun _ _ => rfl) (P.left c) ((barMap M φ).f x)
  have he : (((rightUnitHom P).tensor (Hom.id Q)).app c e).mapH = (barMap M φ).mapH :=
    LinearMap.ext (GComplex.Hom.mapH_congr hm)
  change Function.Bijective _
  rw [he]
  exact hf

/-- Evaluating the intermediate left unit still gives an objectwise quasi-isomorphism
after composing with any earlier bar, over an arbitrary commutative ring. -/
theorem id_tensor_leftUnitHom_quasiIso (P : Bimodule C D) (Q : Bimodule D E)
    (c : C.Obj) (e : E.Obj) :
    (((Hom.id P).tensor (leftUnitHom Q)).app c e).QuasiIso := by
  let φ := (leftUnitHom Q).right e
  let L := P.left c
  let K (d : D.Obj) := splitConeContraction (yonedaAug (Q.right e) d)
    (yonedaUnit (Q.right e) d) (yonedaK (Q.right e) d)
  have hc : (barTensor (RightModule.cone φ) L).Acyclic :=
    barTensor_acyclic_of_right_contractions (RightModule.cone φ) L
      (fun d => (GComplex.cone (φ.app d)).oddPart (K d))
      (fun d => (GComplex.cone (φ.app d)).oddPart_contraction
        (splitConeContraction_spec _ _ _ (yonedaAug_unit (Q.right e) d)
          (yonedaAug_K (Q.right e) d) (yonedaK_spec (Q.right e) d)))
      (fun d => (GComplex.cone (φ.app d)).oddPart_sgn (K d))
  have hf := barMapRight_quasiIso_of_cone φ L hc
  have hm (x) : (((Hom.id P).tensor (leftUnitHom Q)).app c e).f x = (barMapRight φ L).f x :=
    congrArg (barMapRight φ L).f
      (barMapV_id (((diagonal D).tensor Q).right e) (L := L) x)
  have he : (((Hom.id P).tensor (leftUnitHom Q)).app c e).mapH = (barMapRight φ L).mapH :=
    LinearMap.ext (GComplex.Hom.mapH_congr hm)
  change Function.Bijective _
  rw [he]
  exact hf

end ExoticS4.Strict.Bimodule
