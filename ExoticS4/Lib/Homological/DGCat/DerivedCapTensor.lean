module

public import ExoticS4.Lib.Strict.BarCoherence
public import ExoticS4.Lib.Strict.BarRightUnit
public import ExoticS4.Lib.Homological.DGCat.RightBarCone

/-!
# The derived cap tensor (F l.3014–3017)

Resolve the left cap by its unnormalized free bar over the ground field. Its value
at a vertex is the bar with the right representable at that vertex. The two bar
unit maps and reassociation give the comparisons before forgetting either
exterior action. The length-zero pairing with the resolved cap presents the
balanced tensor.
-/

@[expose] public section

namespace ExoticS4.Strict.Bimodule

open DGCat TensorProduct

set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {E C F : DGCat k}

private theorem quasiIso_comp {X Y Z : GComplex k} (f : GComplex.Hom X Y)
    (g : GComplex.Hom Y Z) (hf : f.QuasiIso) (hg : g.QuasiIso) : (g.comp f).QuasiIso := by
  rw [GComplex.Hom.QuasiIso]
  rw [show (g.comp f).mapH = g.mapH.comp f.mapH from LinearMap.ext (GComplex.Hom.mapH_comp g f)]
  exact hg.comp hf

/-- The free left bar resolution of a cap, with its right exterior action
(F l.3014–3017). The bar starts with an unsuspended representable. -/
noncomputable def leftCapResolution (P : Bimodule E C) : Bimodule E C :=
  P.tensor (diagonal C)

/-- Its co-Yoneda augmentation is a bimodule map (F l.3015–3016). -/
noncomputable def leftCapResolutionAug (P : Bimodule E C) :
    Hom P.leftCapResolution P :=
  rightUnitHom P

/-- Augmenting the resolved left cap inside the field bar is a quasi-isomorphism
at each pair of exterior objects (F l.3014–3017). -/
theorem leftCapResolution_tensor_quasiIso (P : Bimodule E C) (Q : Bimodule C F)
    (a : E.Obj) (b : F.Obj) :
    (((leftCapResolutionAug P).tensor (Hom.id Q)).app a b).QuasiIso :=
  quasiIso_comp _ _
    (barMap_quasiIso (Q.right b) ((leftCapResolutionAug P).left a)
      (rightUnitHom_quasiIso P a))
    (barMapRight_quasiIso ((Hom.id Q).right b) (P.left a)
      (fun c => (GComplex.Hom.id (Q.obj c b)).quasiIso_of_bijective Function.bijective_id))

/-- The balanced tensor with the resolved cap preserves objectwise
quasi-isomorphisms of right caps. This is the homotopical flatness needed
for the derived coefficient tensor (F l.3014–3017). -/
theorem leftCapTensor_right_quasiIso (P : Bimodule E C) {Q Q' : Bimodule C F}
    (ψ : Hom Q Q') (hψ : ∀ c b, (ψ.app c b).QuasiIso) (a : E.Obj) (b : F.Obj) :
    (((Hom.id P).tensor ψ).app a b).QuasiIso :=
  quasiIso_comp _ _
    (barMap_quasiIso _ ((Hom.id P).left a)
      (fun c => (GComplex.Hom.id (P.obj a c)).quasiIso_of_bijective Function.bijective_id))
    (barMapRight_quasiIso (ψ.right b) (P.left a) (fun c => hψ c b))

/-- Evaluate the free left cap against the right cap (F l.3014–3017). This
reassociates the two bars and augments the representable on the right. -/
noncomputable def leftCapTensorComparison (P : Bimodule E C) (Q : Bimodule C F) :
    Hom (P.leftCapResolution.tensor Q) (P.tensor Q) :=
  ((Hom.id P).tensor (leftUnitHom Q)).comp (associatorHom P (diagonal C) Q)

/-- The comparison for the derived coefficient pairing is an objectwise
quasi-isomorphism and is a strict bimodule map (F l.3014–3017). -/
theorem leftCapTensorComparison_quasiIso (P : Bimodule E C) (Q : Bimodule C F)
    (a : E.Obj) (b : F.Obj) : ((leftCapTensorComparison P Q).app a b).QuasiIso :=
  quasiIso_comp _ _ (associatorHom_quasiIso P (diagonal C) Q a b)
    (leftCapTensor_right_quasiIso P (leftUnitHom Q) (leftUnitHom_quasiIso Q) a b)

/-- On the balanced tensor with the free resolution, the unsuspended outer
arrow acts on the right cap and the suspended string is retained
(F l.3014–3017). -/
theorem leftCapTensorComparison_word (P : Bimodule E C) (Q : Bimodule C F)
    (a : E.Obj) (b : F.Obj) (n : ℕ) (c d : C.Obj)
    (m : (Q.obj d b).V) (f : (C.Hom c d).V) (x : (barT (P.left a) n c).V) :
    ((leftCapTensorComparison P Q).app a b).f
      (tensorWord P.leftCapResolution Q a b 0 d m
        (tensorWord P (diagonal C) a d n c f x)) =
      tensorWord P Q a b n c ((Q.right b).actR c d m f) x := by
  let D := diagonal C
  let y := tensorWord P (D.tensor Q) a b n c (tensorWord D Q c b 0 d m f) x
  have hinv := associatorInv_word P D Q a b n c 0 d m f x
  have h := congrArg ((associatorHom P D Q).app a b).f hinv
  change ((associatorHom P D Q).app a b).f
    (((associatorInvHom P D Q).app a b).f y) = _ at h
  rw [show ((associatorHom P D Q).app a b).f
      (((associatorInvHom P D Q).app a b).f y) = y from barAssoc_inv_apply P D Q a b y] at h
  change (((Hom.id P).tensor (leftUnitHom Q)).app a b).f
    (((associatorHom P D Q).app a b).f
      (tensorWord (P.tensor D) Q a b 0 d m (tensorWord P D a d n c f x))) = _
  refine (congrArg (((Hom.id P).tensor (leftUnitHom Q)).app a b).f h.symm).trans ?_
  refine (Hom.tensor_word (Hom.id P) (leftUnitHom Q) a b n c
    (tensorWord D Q c b 0 d m f) x).trans ?_
  exact congrArg₂ (tensorWord P Q a b n c)
    ((yonedaAugV_incl (Q.right b) c 0 _).trans (yonedaAug0_gen (Q.right b) c d m f))
    (mapT_id n c x)

/-- The tensor pairing on the resolved cap (F l.3014–3017). -/
noncomputable def leftCapTensorPair (P : Bimodule E C) (Q : Bimodule C F)
    (a : E.Obj) (b : F.Obj) (d : C.Obj) :
    GComplex.Hom ((Q.obj d b).tensor (P.leftCapResolution.obj a d)) ((P.tensor Q).obj a b) :=
  ((leftCapTensorComparison P Q).app a b).comp
    (barPair (Q.right b) (P.leftCapResolution.left a) d)

private theorem resolution_act_word (P : Bimodule E C) (a : E.Obj) (c d e : C.Obj)
    (n : ℕ) (f : (C.Hom d e).V) (g : (C.Hom c d).V) (x : (barT (P.left a) n c).V) :
    (P.leftCapResolution.left a).actL d e f (tensorWord P (diagonal C) a d n c g x) =
      tensorWord P (diagonal C) a e n c (C.compL c d e f g) x := by
  change ((P.tensor (diagonal C)).left a).actL d e f _ = _
  rw [BarReassociate.tensor_actL, barActL_apply]
  erw [barMapFirst_incl, mapFirstLayerW_gen]
  rfl

/-- The pairing balances every middle arrow, including scalar multiples of
the identity in a coefficient-linear category (F l.3014–3017). -/
theorem leftCapTensorPair_balance (P : Bimodule E C) (Q : Bimodule C F)
    (a : E.Obj) (b : F.Obj) (d e : C.Obj)
    (m : (Q.obj e b).V) (f : (C.Hom d e).V) (p : (P.leftCapResolution.obj a d).V) :
    (leftCapTensorPair P Q a b d).f ((Q.right b).actR d e m f ⊗ₜ p) =
      (leftCapTensorPair P Q a b e).f (m ⊗ₜ (P.leftCapResolution.left a).actL d e f p) := by
  let u := (leftCapTensorPair P Q a b d).f ∘ₗ TensorProduct.mk k _ _ ((Q.right b).actR d e m f)
  let v := (leftCapTensorPair P Q a b e).f ∘ₗ TensorProduct.mk k _ _ m ∘ₗ
    (P.leftCapResolution.left a).actL d e f
  refine LinearMap.congr_fun (tensorWord_ext (a := u) (b := v) fun n c g x => ?_) p
  change _ = (leftCapTensorPair P Q a b e).f
    (m ⊗ₜ (P.leftCapResolution.left a).actL d e f (tensorWord P (diagonal C) a d n c g x))
  erw [resolution_act_word]
  exact (leftCapTensorComparison_word P Q a b n c d _ g x).trans
    ((congrArg (fun z => tensorWord P Q a b n c z x) ((Q.right b).actR_actR c d e g f m)).trans
      (leftCapTensorComparison_word P Q a b n c e m (C.compL c d e f g) x).symm)

open Classical DirectSum in
private noncomputable def liftBalanced (P : Bimodule E C) (Q : Bimodule C F)
    (a : E.Obj) (b : F.Obj) {V : Type} [AddCommGroup V] [Module k V]
    (β : ∀ d, (Q.obj d b).V →ₗ[k] (P.leftCapResolution.obj a d).V →ₗ[k] V) :
    ((P.tensor Q).obj a b).V →ₗ[k] V :=
  show (⨁ n : ℕ, (barLayer (Q.right b) (P.left a) n).V) →ₗ[k] V from
    DirectSum.toModule k ℕ V fun n =>
      DirectSum.toModule k C.Obj V fun c =>
        let insert : (barT (P.left a) n c).V →ₗ[k] (P.leftCapResolution.obj a c).V :=
          barLayerIncl (C.coyoneda c) (P.left a) n ∘ₗ
            layerGen (C.coyoneda c) (barT (P.left a) n) c (C.id c)
        TensorProduct.lift
          ((LinearMap.llcomp k (barT (P.left a) n c).V (P.leftCapResolution.obj a c).V V).flip
            insert |>.comp (β c))

private theorem liftBalanced_word (P : Bimodule E C) (Q : Bimodule C F)
    (a : E.Obj) (b : F.Obj) {V : Type} [AddCommGroup V] [Module k V]
    (β : ∀ d, (Q.obj d b).V →ₗ[k] (P.leftCapResolution.obj a d).V →ₗ[k] V)
    (n : ℕ) (c : C.Obj) (m : (Q.obj c b).V) (x : (barT (P.left a) n c).V) :
    liftBalanced P Q a b β (tensorWord P Q a b n c m x) =
      β c m (tensorWord P (diagonal C) a c n c (C.id c) x) := by
  classical
  unfold liftBalanced tensorWord barLayerIncl layerGen
  erw [DirectSum.toModule_lof, DirectSum.toModule_lof, TensorProduct.lift.tmul]

/-- The chain module of the field bar represents balanced pairings with the
free left resolution (F l.3014–3017). In a coefficient-linear category,
balancing the scalar arrows gives the coefficient tensor on the resolution. -/
theorem leftCapTensorPair_universal (P : Bimodule E C) (Q : Bimodule C F)
    (a : E.Obj) (b : F.Obj) {V : Type} [AddCommGroup V] [Module k V]
    (β : ∀ d, (Q.obj d b).V →ₗ[k] (P.leftCapResolution.obj a d).V →ₗ[k] V)
    (hβ : ∀ d e m f p, β d ((Q.right b).actR d e m f) p =
      β e m ((P.leftCapResolution.left a).actL d e f p)) :
    ∃! l : ((P.tensor Q).obj a b).V →ₗ[k] V,
      ∀ d m p, l ((leftCapTensorPair P Q a b d).f (m ⊗ₜ p)) = β d m p := by
  refine ⟨liftBalanced P Q a b β, ?_, ?_⟩
  · intro d m
    let l := liftBalanced P Q a b β ∘ₗ (leftCapTensorPair P Q a b d).f ∘ₗ
      TensorProduct.mk k _ _ m
    refine LinearMap.congr_fun (tensorWord_ext (a := l) (b := β d m) fun n c f x => ?_)
    change liftBalanced P Q a b β (((leftCapTensorComparison P Q).app a b).f
      (tensorWord P.leftCapResolution Q a b 0 d m (tensorWord P (diagonal C) a d n c f x))) = _
    refine (congrArg (liftBalanced P Q a b β)
      (leftCapTensorComparison_word P Q a b n c d m f x)).trans ?_
    refine (liftBalanced_word P Q a b β n c _ x).trans ?_
    rw [hβ c d, resolution_act_word]
    exact congrArg (fun g => β d m (tensorWord P (diagonal C) a d n c g x)) (C.comp_id c d f)
  · intro l hl
    refine tensorWord_ext fun n c m x => ?_
    have h := leftCapTensorComparison_word P Q a b n c c m (C.id c) x
    rw [RightModule.actR_id] at h
    exact (congrArg l h.symm).trans
      ((hl c m _).trans (liftBalanced_word P Q a b β n c m x).symm)

/-- The balanced tensor represents balanced chain maps on the resolved cap
(F l.3014–3017). Its differential and both gradings are the ones detected by
the tensor pairing. -/
theorem leftCapTensorPair_universal_hom (P : Bimodule E C) (Q : Bimodule C F)
    (a : E.Obj) (b : F.Obj) (Z : GComplex k)
    (β : ∀ d, GComplex.Hom ((Q.obj d b).tensor (P.leftCapResolution.obj a d)) Z)
    (hβ : ∀ d e m f p, (β d).f ((Q.right b).actR d e m f ⊗ₜ p) =
      (β e).f (m ⊗ₜ (P.leftCapResolution.left a).actL d e f p)) :
    ∃! l : GComplex.Hom ((P.tensor Q).obj a b) Z,
      ∀ d m p, l.f ((leftCapTensorPair P Q a b d).f (m ⊗ₜ p)) = (β d).f (m ⊗ₜ p) := by
  obtain ⟨l, hl, hunique⟩ := leftCapTensorPair_universal P Q a b
    (fun d => TensorProduct.curry (β d).f) hβ
  have h (d : C.Obj) : l ∘ₗ (leftCapTensorPair P Q a b d).f = (β d).f :=
    TensorProduct.ext' (hl d)
  have word_eq (n : ℕ) (c : C.Obj) (m : (Q.obj c b).V) (x : (barT (P.left a) n c).V) :
      (leftCapTensorPair P Q a b c).f
          (m ⊗ₜ tensorWord P (diagonal C) a c n c (C.id c) x) =
        tensorWord P Q a b n c m x :=
    (leftCapTensorComparison_word P Q a b n c c m (C.id c) x).trans
      (congrArg (fun m' => tensorWord P Q a b n c m' x) ((Q.right b).actR_id c m))
  have hcomm : l ∘ₗ ((P.tensor Q).obj a b).d = Z.d ∘ₗ l := by
    refine tensorWord_ext fun n c m x => ?_
    rw [← word_eq n c m x]
    let eval := leftCapTensorPair P Q a b c
    change l (((P.tensor Q).obj a b).d (eval.f _)) = Z.d (l (eval.f _))
    rw [← eval.comm_apply]
    exact (LinearMap.congr_fun (h c) _).trans
      (((β c).comm_apply _).trans (congrArg Z.d (LinearMap.congr_fun (h c) _).symm))
  have hdeg (i j : ℤ) : ((P.tensor Q).obj a b).deg i j ≤ (Z.deg i j).comap l := by
    refine barTensor_deg_le fun n y hy => ?_
    refine layerW_deg_le (S := ((Z.deg i j).comap l).comap
      (barLayerIncl (Q.right b) (P.left a) n)) (fun c im jm m x hm hx => ?_) hy
    change l (tensorWord P Q a b n c m x) ∈ Z.deg i j
    rw [← word_eq n c m x]
    have hx' : tensorWord P (diagonal C) a c n c (C.id c) x ∈
        (P.leftCapResolution.obj a c).deg (i - im) (j - jm) :=
      barLayerIncl_mem (C.coyoneda c) (P.left a) n
        (layerGen_mem (C.coyoneda c) (barT (P.left a) n) c (C.id_deg c) hx
          (zero_add _) (zero_add _))
    rw [hl]
    exact (β c).deg_le i j (GComplex.tmul_mem_tensorDeg _ _ hm hx' (by omega) (by omega))
  refine ⟨⟨l, hcomm, hdeg⟩, hl, fun g hg => ?_⟩
  have heq : g.f = l := hunique _ hg
  cases g
  cases heq
  rfl

/-- The comparison and the augmentation give a zigzag of quasi-isomorphisms
from the double bar through which the balanced tensor is computed. Both maps
carry the exterior actions as strict bimodule maps (F l.3014–3017). -/
theorem leftCapTensor_zigzag (P : Bimodule E C) (Q : Bimodule C F)
    (a : E.Obj) (b : F.Obj) :
    (((leftCapResolutionAug P).tensor (Hom.id Q)).app a b).QuasiIso ∧
      ((leftCapTensorComparison P Q).app a b).QuasiIso :=
  ⟨leftCapResolution_tensor_quasiIso P Q a b, leftCapTensorComparison_quasiIso P Q a b⟩

end ExoticS4.Strict.Bimodule
