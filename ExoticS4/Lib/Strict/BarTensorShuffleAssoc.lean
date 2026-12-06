/-
Associativity of the two-sided Eilenberg–Zilber shuffle.
Route S K.9; F l.254–266, 427–438.
-/
module

public import ExoticS4.Lib.Strict.BarShuffleAssoc
public import ExoticS4.Lib.Strict.BarShuffleNaturality

/-! # BarTensorShuffleAssoc

After tensor reassociation, the three-way shuffle of two-sided bars is independent
of the parenthesization.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.DGCat

open TensorProduct BarShuffle

variable {k : Type} [CommRing k]

/-- Tensor reassociation on external right coefficients. -/
def boxtimesAssocRightHom {C D E : DGCat k}
    (M : C.RightModule) (N : D.RightModule) (P : E.RightModule) :
    ((M.boxtimes N).boxtimes P).Hom
      ((tensorAssocFunctor C D E).restrictRight (M.boxtimes (N.boxtimes P))) where
  app p := GComplex.tensorAssoc (M.obj p.1.1) (N.obj p.1.2) (P.obj p.2)
  natural p q f m := by
    let X := M.obj q.1.1
    let Y := N.obj q.1.2
    let Z := P.obj q.2
    let A := C.Hom p.1.1 q.1.1
    let B := D.Hom p.1.2 q.1.2
    let J := E.Hom p.2 q.2
    let p' := (p.1.1, (p.1.2, p.2))
    let q' := (q.1.1, (q.1.2, q.2))
    let T := GComplex.tensorAssoc (M.obj p.1.1) (N.obj p.1.2) (P.obj p.2)
    let l := T.f ∘ₗ (boxtimesRightActHom (M.boxtimes N) P p q).f
    let r := (boxtimesRightActHom M (N.boxtimes P) p' q').f ∘ₗ
      TensorProduct.map (GComplex.tensorAssoc X Y Z).f (GComplex.tensorAssoc A B J).f
    suffices h : l = r from LinearMap.congr_fun h (m ⊗ₜ[k] f)
    refine GComplex.tensor_hom_ext₂ (X.tensor Y) Z (A.tensor B) J
      fun hxy qxy hz qz hab qab hj qj xy z ab j hxy_mem hz_mem hab_mem hj_mem => ?_
    refine (GComplex.tensorDeg_le X Y
      (S := LinearMap.eqLocus
        (l ∘ₗ (TensorProduct.mk k _ _).flip (ab ⊗ₜ[k] j) ∘ₗ (TensorProduct.mk k _ _).flip z)
        (r ∘ₗ (TensorProduct.mk k _ _).flip (ab ⊗ₜ[k] j) ∘ₗ (TensorProduct.mk k _ _).flip z))
      fun hx qx x y hx_mem hy_mem => ?_) hxy_mem
    refine (GComplex.tensorDeg_le A B
      (S := LinearMap.eqLocus
        (l ∘ₗ TensorProduct.mk k _ _ ((x ⊗ₜ[k] y) ⊗ₜ[k] z) ∘ₗ (TensorProduct.mk k _ _).flip j)
        (r ∘ₗ TensorProduct.mk k _ _ ((x ⊗ₜ[k] y) ⊗ₜ[k] z) ∘ₗ (TensorProduct.mk k _ _).flip j))
      fun ha qa a b ha_mem hb_mem => ?_) hab_mem
    have hab' : a ⊗ₜ[k] b ∈ (A.tensor B).deg hab qab :=
      GComplex.tmul_mem_tensorDeg _ _ ha_mem hb_mem (add_sub_cancel _ _) (add_sub_cancel _ _)
    have hyz : y ⊗ₜ[k] z ∈ (Y.tensor Z).deg (hxy - hx + hz) (qxy - qx + qz) :=
      GComplex.tmul_mem_tensorDeg _ _ hy_mem hz_mem rfl rfl
    change T.f ((boxtimesRightActHom (M.boxtimes N) P p q).f
        (((x ⊗ₜ[k] y) ⊗ₜ[k] z) ⊗ₜ[k] ((a ⊗ₜ[k] b) ⊗ₜ[k] j))) =
      (boxtimesRightActHom M (N.boxtimes P) p' q').f
        ((x ⊗ₜ[k] (y ⊗ₜ[k] z)) ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] j)))
    rw [boxtimesRightActHom_tmul _ _ p q _ j hz_mem hab', map_zsmul]
    change (Int.negOnePow (hz * hab) : ℤ) • T.f
        ((boxtimesRightActHom M N p.1 q.1).f ((x ⊗ₜ[k] y) ⊗ₜ[k] (a ⊗ₜ[k] b)) ⊗ₜ[k]
          P.actR p.2 q.2 z j) = _
    rw [boxtimesRightActHom_tmul M N p.1 q.1 x b hy_mem ha_mem,
      zsmul_tmul'', map_zsmul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
      boxtimesRightActHom_tmul M (N.boxtimes P) p' q' x (b ⊗ₜ[k] j) hyz ha_mem]
    change _ = (Int.negOnePow ((hxy - hx + hz) * ha) : ℤ) •
      (M.actR p.1.1 q.1.1 x a ⊗ₜ[k] (boxtimesRightActHom N P p'.2 q'.2).f
        ((y ⊗ₜ[k] z) ⊗ₜ[k] (b ⊗ₜ[k] j)))
    rw [boxtimesRightActHom_tmul N P p'.2 q'.2 y j hz_mem hb_mem,
      tmul_zsmul'', smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    have hsign : hz * hab + (hxy - hx) * ha =
        (hxy - hx + hz) * ha + hz * (hab - ha) := by ring
    rw [hsign]
    rfl

/-- Apply the tensor associator to the band category and its right and left coefficients. -/
def barTensorAssoc {C D E : DGCat k}
    (M : C.RightModule) (N : D.RightModule) (P : E.RightModule)
    (L : C.LeftModule) (K : D.LeftModule) (J : E.LeftModule) :
    GComplex.Hom (barTensor ((M.boxtimes N).boxtimes P) ((L.boxtimes K).boxtimes J))
      (barTensor (M.boxtimes (N.boxtimes P)) (L.boxtimes (K.boxtimes J))) :=
  (tensorAssocFunctor C D E).pushBarTensor
    (boxtimesAssocRightHom M N P) (boxtimesAssocLeftHom L K J)

theorem barTensorAssoc_embed {C D E : DGCat k}
    (M : C.RightModule) (N : D.RightModule) (P : E.RightModule)
    (L : C.LeftModule) (K : D.LeftModule) (J : E.LeftModule)
    (a : C.Obj) (b : D.Obj) (c : E.Obj) (m : (M.obj a).V) (n : (N.obj b).V) (p : (P.obj c).V)
    (z : (barTailInternal ((L.boxtimes K).boxtimes J) ((a, b), c)).V) :
    (barTensorAssoc M N P L K J).f
        (barTailEmbed ((M.boxtimes N).boxtimes P) ((L.boxtimes K).boxtimes J) ((a, b), c)
          ((m ⊗ₜ[k] n) ⊗ₜ[k] p) z) =
      barTailEmbed (M.boxtimes (N.boxtimes P)) (L.boxtimes (K.boxtimes J)) (a, (b, c))
        (m ⊗ₜ[k] (n ⊗ₜ[k] p)) ((pushTailAssoc L K J a b c).f z) := by
  let M₁ := (M.boxtimes N).boxtimes P
  let L₁ := (L.boxtimes K).boxtimes J
  let M₂ := M.boxtimes (N.boxtimes P)
  let L₂ := L.boxtimes (K.boxtimes J)
  let f := (barTensorAssoc M N P L K J).f ∘ₗ barTailEmbed M₁ L₁ ((a, b), c) ((m ⊗ₜ[k] n) ⊗ₜ[k] p)
  let g := barTailEmbed M₂ L₂ (a, (b, c)) (m ⊗ₜ[k] (n ⊗ₜ[k] p)) ∘ₗ (pushTailAssoc L K J a b c).f
  suffices h : f = g from LinearMap.congr_fun h z
  refine GComplex.sum_ext (A := fun i => barT L₁ i ((a, b), c)) fun i w => ?_
  change (barTensorAssoc M N P L K J).f
        (barTailEmbed M₁ L₁ ((a, b), c) ((m ⊗ₜ[k] n) ⊗ₜ[k] p) (barTailIncl L₁ ((a, b), c) i w)) =
    barTailEmbed M₂ L₂ (a, (b, c)) (m ⊗ₜ[k] (n ⊗ₜ[k] p))
      ((pushTailAssoc L K J a b c).f (barTailIncl L₁ ((a, b), c) i w))
  rw [barTailEmbed_incl, pushTailAssoc_incl, barTailEmbed_incl, ← barLayerIncl_eq M₁ L₁]
  change ((tensorAssocFunctor C D E).pushBarTensor
    (boxtimesAssocRightHom M N P) (boxtimesAssocLeftHom L K J)).f _ = _
  rw [DGFunctor.pushBarTensor_incl, DGFunctor.pushBarLayer_gen, barLayerIncl_eq]
  rfl

/-- Associativity of the two-sided shuffle on homogeneous embedded coefficients. -/
theorem barTensorShuffle_assoc_embed {C D E : DGCat k}
    (M : C.RightModule) (N : D.RightModule) (P : E.RightModule)
    (L : C.LeftModule) (K : D.LeftModule) (J : E.LeftModule)
    (a : C.Obj) (b : D.Obj) (c : E.Obj) (m : (M.obj a).V) {n : (N.obj b).V} {p : (P.obj c).V}
    {u : (barTailInternal L a).V} {v : (barTailInternal K b).V} (w : (barTailInternal J c).V)
    {hn qn hp qp hu qu hv qv : ℤ}
    (hn_mem : n ∈ (N.obj b).deg hn qn) (hp_mem : p ∈ (P.obj c).deg hp qp)
    (hu_mem : u ∈ (barTailInternal L a).deg hu qu) (hv_mem : v ∈ (barTailInternal K b).deg hv qv) :
    (barTensorAssoc M N P L K J).f
        ((barTensorShuffle (M.boxtimes N) P (L.boxtimes K) J).f
          ((barTensorShuffle M N L K).f (barTailEmbed M L a m u ⊗ₜ[k] barTailEmbed N K b n v) ⊗ₜ[k]
            barTailEmbed P J c p w)) =
      (barTensorShuffle M (N.boxtimes P) L (K.boxtimes J)).f
        (barTailEmbed M L a m u ⊗ₜ[k]
          (barTensorShuffle N P K J).f (barTailEmbed N K b n v ⊗ₜ[k] barTailEmbed P J c p w)) := by
  have h_uv : ezTotal L K a b u v ∈
      (barTailInternal (L.boxtimes K) (a, b)).deg (hu + hv) (qu + qv) :=
    (ezTotalInternalHom L K a b).deg_le _ _
      (GComplex.tmul_mem_tensorDeg _ _ hu_mem hv_mem rfl rfl)
  have h_np : n ⊗ₜ[k] p ∈ ((N.boxtimes P).obj (b, c)).deg (hn + hp) (qn + qp) :=
    GComplex.tmul_mem_tensorDeg (N.obj b) (P.obj c) hn_mem hp_mem rfl rfl
  change (barTensorAssoc M N P L K J).f
      ((barShuffleInternal (M.boxtimes N) P (L.boxtimes K) J).f
        ((barShuffleInternal M N L K).f (barTailEmbed M L a m u ⊗ₜ[k] barTailEmbed N K b n v) ⊗ₜ[k]
          barTailEmbed P J c p w)) =
    (barShuffleInternal M (N.boxtimes P) L (K.boxtimes J)).f
      (barTailEmbed M L a m u ⊗ₜ[k]
        (barShuffleInternal N P K J).f (barTailEmbed N K b n v ⊗ₜ[k] barTailEmbed P J c p w))
  rw [barShuffleInternal_embed M N L K a b m v hu_mem hn_mem, zsmul_tmul'', map_zsmul, map_zsmul,
    barShuffleInternal_embed (M.boxtimes N) P (L.boxtimes K) J (a, b) c _ w h_uv hp_mem,
    map_zsmul, barTensorAssoc_embed, ezTotal_assoc,
    barShuffleInternal_embed N P K J b c n w hv_mem hp_mem, tmul_zsmul'', map_zsmul,
    barShuffleInternal_embed M (N.boxtimes P) L (K.boxtimes J) a (b, c) _ _ hu_mem h_np]
  simp only [smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  have hs : hu * hn + (hu + hv) * hp = hv * hp + hu * (hn + hp) := by ring
  rw [hs]

/-- The two-sided shuffle is strictly associative under the canonical tensor reassociation
and its bar pushforward (F l.254–266, 427–438). -/
theorem barTensorShuffle_assoc {C D E : DGCat k}
    (M : C.RightModule) (N : D.RightModule) (P : E.RightModule)
    (L : C.LeftModule) (K : D.LeftModule) (J : E.LeftModule)
    (u : (barTensor M L).V) (v : (barTensor N K).V) (w : (barTensor P J).V) :
    (barTensorAssoc M N P L K J).f
        ((barTensorShuffle (M.boxtimes N) P (L.boxtimes K) J).f
          ((barTensorShuffle M N L K).f (u ⊗ₜ[k] v) ⊗ₜ[k] w)) =
      (barTensorShuffle M (N.boxtimes P) L (K.boxtimes J)).f
        (u ⊗ₜ[k] (barTensorShuffle N P K J).f (v ⊗ₜ[k] w)) := by
  let U := barTensor M L
  let V := barTensor N K
  let W := barTensor P J
  let l := (barTensorAssoc M N P L K J).f ∘ₗ
    (barTensorShuffle (M.boxtimes N) P (L.boxtimes K) J).f ∘ₗ
      TensorProduct.map (barTensorShuffle M N L K).f (LinearMap.id : W.V →ₗ[k] W.V)
  let r := (barTensorShuffle M (N.boxtimes P) L (K.boxtimes J)).f ∘ₗ
    TensorProduct.map (LinearMap.id : U.V →ₗ[k] U.V) (barTensorShuffle N P K J).f ∘ₗ
      (GComplex.tensorAssoc U V W).f
  suffices h : l = r from LinearMap.congr_fun h ((u ⊗ₜ[k] v) ⊗ₜ[k] w)
  refine TensorProduct.ext' fun x w' => ?_
  let law (H : ((U.tensor V).tensor W).V →ₗ[k]
      (barTensor (M.boxtimes (N.boxtimes P)) (L.boxtimes (K.boxtimes J))).V) :=
    H ∘ₗ (TensorProduct.mk k (U.tensor V).V W.V).flip w'
  suffices h : law l = law r from LinearMap.congr_fun h x
  refine TensorProduct.ext' fun u' v' => ?_
  let f := law l ∘ₗ (TensorProduct.mk k U.V V.V).flip v'
  let g := law r ∘ₗ (TensorProduct.mk k U.V V.V).flip v'
  suffices h : f = g from LinearMap.congr_fun h u'
  refine barSum_embed_ext (M := M) (L := L) fun a m y hm qm hy qy hm_mem hy_mem => ?_
  let f' := law l ∘ₗ TensorProduct.mk k U.V V.V (barTailEmbed M L a m y)
  let g' := law r ∘ₗ TensorProduct.mk k U.V V.V (barTailEmbed M L a m y)
  suffices h : f' = g' from LinearMap.congr_fun h v'
  refine barSum_embed_ext (M := N) (L := K) fun b n z hn qn hz qz hn_mem hz_mem => ?_
  let f'' := l ∘ₗ TensorProduct.mk k (U.tensor V).V W.V
    (barTailEmbed M L a m y ⊗ₜ[k] barTailEmbed N K b n z)
  let g'' := r ∘ₗ TensorProduct.mk k (U.tensor V).V W.V
    (barTailEmbed M L a m y ⊗ₜ[k] barTailEmbed N K b n z)
  suffices h : f'' = g'' from LinearMap.congr_fun h w'
  refine barSum_embed_ext (M := P) (L := J) fun c p t hp qp ht qt hp_mem ht_mem => ?_
  exact barTensorShuffle_assoc_embed M N P L K J a b c m t hn_mem hp_mem hy_mem hz_mem

end ExoticS4.DGCat
