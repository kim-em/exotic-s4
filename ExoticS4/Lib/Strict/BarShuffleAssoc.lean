/-
Associativity of external tensor products and bar-tail shuffles.
Route S K.9; F l.205, 254–266.
-/
module

public import ExoticS4.Lib.Strict.BarShuffle

/-! # BarShuffleAssoc

The associator of external tensor products reindexes the three-coordinate shuffle of bar tails.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.DGCat

open TensorProduct BarShuffle

variable {k : Type} [CommRing k]

/-- Reassociate tensor products of dg categories (F l.205, 254–266). -/
def tensorAssocFunctor (C D E : DGCat k) :
    DGFunctor ((C.tensor D).tensor E) (C.tensor (D.tensor E)) where
  obj p := (p.1.1, (p.1.2, p.2))
  map p q := GComplex.tensorAssoc (C.Hom p.1.1 q.1.1) (D.Hom p.1.2 q.1.2) (E.Hom p.2 q.2)
  map_id _ := rfl
  map_comp p q r f g := by
    let X₁ := C.Hom q.1.1 r.1.1
    let Y₁ := D.Hom q.1.2 r.1.2
    let Z₁ := E.Hom q.2 r.2
    let X₂ := C.Hom p.1.1 q.1.1
    let Y₂ := D.Hom p.1.2 q.1.2
    let Z₂ := E.Hom p.2 q.2
    let p' := (p.1.1, (p.1.2, p.2))
    let q' := (q.1.1, (q.1.2, q.2))
    let r' := (r.1.1, (r.1.2, r.2))
    let l := (GComplex.tensorAssoc (C.Hom p.1.1 r.1.1) (D.Hom p.1.2 r.1.2) (E.Hom p.2 r.2)).f ∘ₗ
      (tensorCompHom (C.tensor D) E p q r).f
    let h := (tensorCompHom C (D.tensor E) p' q' r').f ∘ₗ
      TensorProduct.map (GComplex.tensorAssoc X₁ Y₁ Z₁).f (GComplex.tensorAssoc X₂ Y₂ Z₂).f
    suffices eq : l = h from LinearMap.congr_fun eq (g ⊗ₜ[k] f)
    refine GComplex.tensor_hom_ext₂ (X₁.tensor Y₁) Z₁ (X₂.tensor Y₂) Z₂
      fun h₁ j₁ a₁ b₁ h₂ j₂ a₂ b₂ u z₁ v z₂ hu hz₁ hv hz₂ => ?_
    let l' := l ∘ₗ (TensorProduct.mk k _ _).flip (v ⊗ₜ[k] z₂) ∘ₗ
      (TensorProduct.mk k (X₁.tensor Y₁).V Z₁.V).flip z₁
    let h' := h ∘ₗ (TensorProduct.mk k _ _).flip (v ⊗ₜ[k] z₂) ∘ₗ
      (TensorProduct.mk k (X₁.tensor Y₁).V Z₁.V).flip z₁
    refine (GComplex.tensorDeg_le X₁ Y₁ (S := LinearMap.eqLocus l' h')
      fun hx₁ qx₁ x₁ y₁ hx₁_mem hy₁_mem => ?_) hu
    let l'' := l ∘ₗ TensorProduct.mk k _ _ ((x₁ ⊗ₜ[k] y₁) ⊗ₜ[k] z₁) ∘ₗ
      (TensorProduct.mk k (X₂.tensor Y₂).V Z₂.V).flip z₂
    let h'' := h ∘ₗ TensorProduct.mk k _ _ ((x₁ ⊗ₜ[k] y₁) ⊗ₜ[k] z₁) ∘ₗ
      (TensorProduct.mk k (X₂.tensor Y₂).V Z₂.V).flip z₂
    refine (GComplex.tensorDeg_le X₂ Y₂ (S := LinearMap.eqLocus l'' h'')
      fun hx₂ qx₂ x₂ y₂ hx₂_mem hy₂_mem => ?_) hv
    have hm₂ : x₂ ⊗ₜ[k] y₂ ∈ (X₂.tensor Y₂).deg h₂ j₂ :=
      GComplex.tmul_mem_tensorDeg _ _ hx₂_mem hy₂_mem (add_sub_cancel _ _) (add_sub_cancel _ _)
    have hm₁ : y₁ ⊗ₜ[k] z₁ ∈ (Y₁.tensor Z₁).deg (h₁ - hx₁ + a₁) (j₁ - qx₁ + b₁) :=
      GComplex.tmul_mem_tensorDeg _ _ hy₁_mem hz₁ rfl rfl
    let P := GComplex.tensorAssoc (C.Hom p.1.1 r.1.1) (D.Hom p.1.2 r.1.2) (E.Hom p.2 r.2)
    change P.f ((tensorCompHom (C.tensor D) E p q r).f
        (((x₁ ⊗ₜ[k] y₁) ⊗ₜ[k] z₁) ⊗ₜ[k] ((x₂ ⊗ₜ[k] y₂) ⊗ₜ[k] z₂))) =
      (tensorCompHom C (D.tensor E) p' q' r').f
        ((x₁ ⊗ₜ[k] (y₁ ⊗ₜ[k] z₁)) ⊗ₜ[k] (x₂ ⊗ₜ[k] (y₂ ⊗ₜ[k] z₂)))
    rw [tensorCompHom_tmul _ _ p q r _ z₂ hz₁ hm₂, map_zsmul]
    change (Int.negOnePow (a₁ * h₂) : ℤ) • P.f
        ((tensorCompHom C D p.1 q.1 r.1).f ((x₁ ⊗ₜ[k] y₁) ⊗ₜ[k] (x₂ ⊗ₜ[k] y₂)) ⊗ₜ[k]
          E.compL p.2 q.2 r.2 z₁ z₂) = _
    rw [tensorCompHom_tmul C D p.1 q.1 r.1 x₁ y₂ hy₁_mem hx₂_mem,
      zsmul_tmul'', map_zsmul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
      tensorCompHom_tmul C (D.tensor E) p' q' r' x₁ (y₂ ⊗ₜ[k] z₂) hm₁ hx₂_mem]
    change _ = (Int.negOnePow ((h₁ - hx₁ + a₁) * hx₂) : ℤ) •
        (C.compL p.1.1 q.1.1 r.1.1 x₁ x₂ ⊗ₜ[k] (tensorCompHom D E p'.2 q'.2 r'.2).f
          ((y₁ ⊗ₜ[k] z₁) ⊗ₜ[k] (y₂ ⊗ₜ[k] z₂)))
    rw [tensorCompHom_tmul D E p'.2 q'.2 r'.2 y₁ z₂ hz₁ hy₂_mem,
      tmul_zsmul'', smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    have hsign : a₁ * h₂ + (h₁ - hx₁) * hx₂ =
        (h₁ - hx₁ + a₁) * hx₂ + a₁ * (h₂ - hx₂) := by ring
    rw [hsign]
    rfl

/-- Reassociate the external product of three left modules (F l.205, 254–266). -/
def boxtimesAssocLeftHom {C₁ C₂ C₃ : DGCat k}
    (L₁ : C₁.LeftModule) (L₂ : C₂.LeftModule) (L₃ : C₃.LeftModule) :
    ((L₁.boxtimes L₂).boxtimes L₃).Hom
      ((tensorAssocFunctor C₁ C₂ C₃).restrictLeft (L₁.boxtimes (L₂.boxtimes L₃))) where
  app p := GComplex.tensorAssoc (L₁.obj p.1.1) (L₂.obj p.1.2) (L₃.obj p.2)
  natural p q u z := by
    let A := C₁.Hom p.1.1 q.1.1
    let B := C₂.Hom p.1.2 q.1.2
    let E := C₃.Hom p.2 q.2
    let lhsMap : ((A.tensor B).tensor E).V →ₗ[k]
        (((L₁.obj p.1.1).tensor (L₂.obj p.1.2)).tensor (L₃.obj p.2)).V →ₗ[k]
        (L₁.obj q.1.1).V ⊗[k] ((L₂.obj q.1.2).V ⊗[k] (L₃.obj q.2).V) :=
      LinearMap.compr₂ (TensorProduct.mk k _ _)
        ((GComplex.tensorAssoc _ _ _).f ∘ₗ
          (boxtimesActHom (L₁.boxtimes L₂) L₃ p q).f)
    let rhsMap : ((A.tensor B).tensor E).V →ₗ[k]
        (((L₁.obj p.1.1).tensor (L₂.obj p.1.2)).tensor (L₃.obj p.2)).V →ₗ[k]
        (L₁.obj q.1.1).V ⊗[k] ((L₂.obj q.1.2).V ⊗[k] (L₃.obj q.2).V) :=
      LinearMap.compr₂ (TensorProduct.mk k _ _)
        ((boxtimesActHom L₁ (L₂.boxtimes L₃) (p.1.1, (p.1.2, p.2)) (q.1.1, (q.1.2, q.2))).f ∘ₗ
          TensorProduct.map (GComplex.tensorAssoc _ _ _).f (GComplex.tensorAssoc _ _ _).f)
    suffices heq : lhsMap = rhsMap from LinearMap.congr_fun (LinearMap.congr_fun heq u) z
    refine GComplex.tensor_hom_ext (A.tensor B) E fun hab qab he qe fg e hfg he_mem => ?_
    refine (GComplex.tensorDeg_le A B
      (S := LinearMap.eqLocus (lhsMap ∘ₗ (TensorProduct.mk k _ _).flip e)
        (rhsMap ∘ₗ (TensorProduct.mk k _ _).flip e))
      fun ha qa f g hf hg => ?_) hfg
    refine GComplex.tensor_hom_ext ((L₁.obj p.1.1).tensor (L₂.obj p.1.2)) (L₃.obj p.2)
      fun hxy qxy hw qw xy w hxy_mem hw_mem => ?_
    refine (GComplex.tensorDeg_le (L₁.obj p.1.1) (L₂.obj p.1.2)
      (S := LinearMap.eqLocus
        (lhsMap ((f ⊗ₜ g) ⊗ₜ e) ∘ₗ (TensorProduct.mk k _ _).flip w)
        (rhsMap ((f ⊗ₜ g) ⊗ₜ e) ∘ₗ (TensorProduct.mk k _ _).flip w))
      fun hx qx x y hx_mem hy_mem => ?_) hxy_mem
    have hxy_tot := GComplex.tmul_mem_tensorDeg (L₁.obj p.1.1) (L₂.obj p.1.2) hx_mem hy_mem
      (add_sub_cancel hx hxy) (add_sub_cancel qx qxy)
    have hge_tot := GComplex.tmul_mem_tensorDeg B E hg he_mem rfl rfl
    change lhsMap ((f ⊗ₜ g) ⊗ₜ e) ((x ⊗ₜ y) ⊗ₜ w) = rhsMap ((f ⊗ₜ g) ⊗ₜ e) ((x ⊗ₜ y) ⊗ₜ w)
    have hL : lhsMap ((f ⊗ₜ g) ⊗ₜ e) ((x ⊗ₜ y) ⊗ₜ w) =
        (Int.negOnePow (he * hxy + (hab - ha) * hx) : ℤ) •
          ((L₁.act p.1.1 q.1.1).f (f ⊗ₜ x) ⊗ₜ
            ((L₂.act p.1.2 q.1.2).f (g ⊗ₜ y) ⊗ₜ (L₃.act p.2 q.2).f (e ⊗ₜ w))) := by
      change (GComplex.tensorAssoc _ _ _).f
        ((boxtimesActHom (L₁.boxtimes L₂) L₃ p q).f (((f ⊗ₜ g) ⊗ₜ e) ⊗ₜ ((x ⊗ₜ y) ⊗ₜ w))) = _
      refine (congrArg (GComplex.tensorAssoc _ _ _).f
        ((boxtimesActHom_tmul (L₁.boxtimes L₂) L₃ p q (f ⊗ₜ g) w he_mem hxy_tot).trans
          (congrArg ((Int.negOnePow (he * hxy) : ℤ) • ·)
            (congrArg (· ⊗ₜ[k] (L₃.act p.2 q.2).f (e ⊗ₜ w))
              (boxtimesActHom_tmul L₁ L₂ p.1 q.1 f y hg hx_mem))))).trans ?_
      rw [zsmul_tmul'', smul_smul, ← Units.val_mul, ← Int.negOnePow_add, map_zsmul]
      rfl
    have hR : rhsMap ((f ⊗ₜ g) ⊗ₜ e) ((x ⊗ₜ y) ⊗ₜ w) =
        (Int.negOnePow (((hab - ha) + he) * hx + he * (hxy - hx)) : ℤ) •
          ((L₁.act p.1.1 q.1.1).f (f ⊗ₜ x) ⊗ₜ
            ((L₂.act p.1.2 q.1.2).f (g ⊗ₜ y) ⊗ₜ (L₃.act p.2 q.2).f (e ⊗ₜ w))) := by
      change (boxtimesActHom L₁ (L₂.boxtimes L₃) (p.1.1, (p.1.2, p.2)) (q.1.1, (q.1.2, q.2))).f
        ((f ⊗ₜ (g ⊗ₜ e)) ⊗ₜ (x ⊗ₜ (y ⊗ₜ w))) = _
      refine (boxtimesActHom_tmul L₁ (L₂.boxtimes L₃) (p.1.1, (p.1.2, p.2)) (q.1.1, (q.1.2, q.2))
        f (y ⊗ₜ w) hge_tot hx_mem).trans ?_
      change (Int.negOnePow (((hab - ha) + he) * hx) : ℤ) •
        ((L₁.act p.1.1 q.1.1).f (f ⊗ₜ[k] x) ⊗ₜ[k]
          (boxtimesActHom L₂ L₃ (p.1.2, p.2) (q.1.2, q.2)).f
            ((g ⊗ₜ[k] e) ⊗ₜ[k] (y ⊗ₜ[k] w))) = _
      rw [boxtimesActHom_tmul L₂ L₃ (p.1.2, p.2) (q.1.2, q.2) g w he_mem hy_mem, tmul_zsmul'']
      change (Int.negOnePow (((hab - ha) + he) * hx) : ℤ) •
          ((Int.negOnePow (he * (hxy - hx)) : ℤ) •
            ((L₁.act p.1.1 q.1.1).f (f ⊗ₜ[k] x) ⊗ₜ[k]
              ((L₂.act p.1.2 q.1.2).f (g ⊗ₜ[k] y) ⊗ₜ[k] (L₃.act p.2 q.2).f (e ⊗ₜ[k] w)))) = _
      rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    have hexp : he * hxy + (hab - ha) * hx = ((hab - ha) + he) * hx + he * (hxy - hx) := by ring
    exact hL.trans ((congrArg (· • _) (by rw [hexp])).trans hR.symm)

/-- Push forward `barTailInternal ((L₁ ⊠ L₂) ⊠ L₃)` to `barTailInternal (L₁ ⊠ (L₂ ⊠ L₃))`. -/
def pushTailAssoc {C₁ C₂ C₃ : DGCat k}
    (L₁ : C₁.LeftModule) (L₂ : C₂.LeftModule) (L₃ : C₃.LeftModule)
    (a : C₁.Obj) (b : C₂.Obj) (c : C₃.Obj) :
    GComplex.Hom (barTailInternal ((L₁.boxtimes L₂).boxtimes L₃) ((a, b), c))
      (barTailInternal (L₁.boxtimes (L₂.boxtimes L₃)) (a, (b, c))) :=
  GComplex.sumLiftHom fun n =>
    (GComplex.sumInclHom (fun m => barT (L₁.boxtimes (L₂.boxtimes L₃)) m (a, (b, c))) n).comp
      ((tensorAssocFunctor C₁ C₂ C₃).pushBarT (boxtimesAssocLeftHom L₁ L₂ L₃) n ((a, b), c))

theorem pushTailAssoc_incl {C₁ C₂ C₃ : DGCat k}
    (L₁ : C₁.LeftModule) (L₂ : C₂.LeftModule) (L₃ : C₃.LeftModule)
    (a : C₁.Obj) (b : C₂.Obj) (c : C₃.Obj) (n : ℕ)
    (w : (barT ((L₁.boxtimes L₂).boxtimes L₃) n ((a, b), c)).V) :
    (pushTailAssoc L₁ L₂ L₃ a b c).f
        (barTailIncl ((L₁.boxtimes L₂).boxtimes L₃) ((a, b), c) n w) =
      barTailIncl (L₁.boxtimes (L₂.boxtimes L₃)) (a, (b, c)) n
        (((tensorAssocFunctor C₁ C₂ C₃).pushBarT
          (boxtimesAssocLeftHom L₁ L₂ L₃) n ((a, b), c)).f w) :=
  GComplex.sumLiftHom_incl (A := fun i => barT ((L₁.boxtimes L₂).boxtimes L₃) i ((a, b), c)) _ n w

theorem pushTailAssoc_prepend {C₁ C₂ C₃ : DGCat k}
    (L₁ : C₁.LeftModule) (L₂ : C₂.LeftModule) (L₃ : C₃.LeftModule)
    (a a' : C₁.Obj) (b b' : C₂.Obj) (c c' : C₃.Obj)
    (u : (((C₁.tensor C₂).tensor C₃).Hom ((a', b'), c') ((a, b), c)).V)
    (w : (barTailInternal ((L₁.boxtimes L₂).boxtimes L₃) ((a', b'), c')).V) :
    (pushTailAssoc L₁ L₂ L₃ a b c).f
        (tailPrepend ((L₁.boxtimes L₂).boxtimes L₃) ((a, b), c) ((a', b'), c') u w) =
      tailPrepend (L₁.boxtimes (L₂.boxtimes L₃)) (a, (b, c)) (a', (b', c'))
        ((GComplex.tensorAssoc _ _ _).f u) ((pushTailAssoc L₁ L₂ L₃ a' b' c').f w) := by
  suffices h : (pushTailAssoc L₁ L₂ L₃ a b c).f ∘ₗ
      tailPrepend ((L₁.boxtimes L₂).boxtimes L₃) ((a, b), c) ((a', b'), c') u =
      tailPrepend (L₁.boxtimes (L₂.boxtimes L₃)) (a, (b, c)) (a', (b', c'))
        ((GComplex.tensorAssoc _ _ _).f u) ∘ₗ (pushTailAssoc L₁ L₂ L₃ a' b' c').f from
    LinearMap.congr_fun h w
  refine GComplex.sum_ext fun n y => ?_
  change (pushTailAssoc L₁ L₂ L₃ a b c).f
      (tailPrepend ((L₁.boxtimes L₂).boxtimes L₃) ((a, b), c) ((a', b'), c') u
        (barTailIncl ((L₁.boxtimes L₂).boxtimes L₃) ((a', b'), c') n y)) =
    tailPrepend (L₁.boxtimes (L₂.boxtimes L₃)) (a, (b, c)) (a', (b', c'))
      ((GComplex.tensorAssoc _ _ _).f u)
      ((pushTailAssoc L₁ L₂ L₃ a' b' c').f
        (barTailIncl ((L₁.boxtimes L₂).boxtimes L₃) ((a', b'), c') n y))
  rw [tailPrepend_incl, pushTailAssoc_incl, pushTailAssoc_incl, DGFunctor.pushBarT_gen,
    tailPrepend_incl]
  rfl

theorem ezZeroPart_ezLeftPart_left {C₁ C₂ C₃ : DGCat k}
    (L₁ : C₁.LeftModule) (L₂ : C₂.LeftModule) (L₃ : C₃.LeftModule)
    (a : C₁.Obj) (b : C₂.Obj) (c : C₃.Obj)
    (z₁ : (barTailInternal L₁ a).V) (z₂ : (barTailInternal L₂ b).V)
    (z₃ : (barTailInternal L₃ c).V) :
    ezZeroPart (L₁.boxtimes L₂) L₃ (a, b) c (ezLeftPart L₁ L₂ a b z₁ z₂) z₃ = 0 := by
  let fM : (barTailInternal L₁ a).V →ₗ[k] _ :=
    ((ezZeroPart (L₁.boxtimes L₂) L₃ (a, b) c).flip z₃) ∘ₗ (ezLeftPart L₁ L₂ a b).flip z₂
  refine LinearMap.congr_fun (GComplex.sum_ext (f := fM) (g := 0) fun r t₁ => ?_) z₁
  rcases r with _ | r
  · change ezZeroPart (L₁.boxtimes L₂) L₃ (a, b) c
      (ezLeftPart L₁ L₂ a b (barTailIncl L₁ a 0 t₁) z₂) z₃ = 0
    rw [ezLeftPart_incl_zero, map_zero, LinearMap.zero_apply]
  · refine LinearMap.congr_fun
      (barStep_ext (f := fM ∘ₗ barTailIncl L₁ a (r + 1)) (g := 0) fun a' g u => ?_) t₁
    change ezZeroPart (L₁.boxtimes L₂) L₃ (a, b) c
      (ezLeftPart L₁ L₂ a b (barTailIncl L₁ a (r + 1) (barGen C₁ (barT L₁ r) a a' g u)) z₂) z₃ = 0
    rw [← tailPrepend_incl, ezLeftPart_prepend, ezZeroPart_prepend_left]

theorem ezZeroPart_ezRightPart_left {C₁ C₂ C₃ : DGCat k}
    (L₁ : C₁.LeftModule) (L₂ : C₂.LeftModule) (L₃ : C₃.LeftModule)
    (a : C₁.Obj) (b : C₂.Obj) (c : C₃.Obj)
    (z₁ : (barTailInternal L₁ a).V) (z₂ : (barTailInternal L₂ b).V)
    (z₃ : (barTailInternal L₃ c).V) :
    ezZeroPart (L₁.boxtimes L₂) L₃ (a, b) c (ezRightPart L₁ L₂ a b z₁ z₂) z₃ = 0 := by
  let fM : (barTailInternal L₂ b).V →ₗ[k] _ :=
    ((ezZeroPart (L₁.boxtimes L₂) L₃ (a, b) c).flip z₃) ∘ₗ ezRightPart L₁ L₂ a b z₁
  refine LinearMap.congr_fun (GComplex.sum_ext (f := fM) (g := 0) fun s t₂ => ?_) z₂
  rcases s with _ | s
  · change ezZeroPart (L₁.boxtimes L₂) L₃ (a, b) c
      (ezRightPart L₁ L₂ a b z₁ (barTailIncl L₂ b 0 t₂)) z₃ = 0
    rw [ezRightPart_incl_zero, map_zero, LinearMap.zero_apply]
  · refine LinearMap.congr_fun
      ((barT L₂ (s + 1) b).hom_ext (f := fM ∘ₗ barTailIncl L₂ b (s + 1)) (g := 0)
        fun hs qs t₂' ht₂' => ?_) t₂
    refine (barStep_deg_le (W := barT L₂ s) (c := b) (h := hs) (q := qs)
      (S := LinearMap.eqLocus (fM ∘ₗ barTailIncl L₂ b (s + 1)) 0)
      fun b' hf_s qf f v hf _ => ?_) ht₂'
    let zM : (barTailInternal L₁ a).V →ₗ[k] _ :=
      ((ezZeroPart (L₁.boxtimes L₂) L₃ (a, b) c).flip z₃) ∘ₗ
        (ezRightPart L₁ L₂ a b).flip (tailPrepend L₂ b b' f (barTailIncl L₂ b' s v))
    change ezZeroPart (L₁.boxtimes L₂) L₃ (a, b) c
      (ezRightPart L₁ L₂ a b z₁
        (barTailIncl L₂ b (s + 1) (barGen C₂ (barT L₂ s) b b' f v))) z₃ = 0
    rw [← tailPrepend_incl]
    change zM z₁ = 0
    refine LinearMap.congr_fun
      ((barTailInternal L₁ a).hom_ext (f := zM) (g := 0) fun hz₁ qz₁ w₁ hw₁ => ?_) z₁
    change ezZeroPart (L₁.boxtimes L₂) L₃ (a, b) c
      (ezRightPart L₁ L₂ a b w₁ (tailPrepend L₂ b b' f (barTailIncl L₂ b' s v))) z₃ = 0
    rw [ezRightPart_prepend L₁ L₂ a b b' _ hw₁ hf, map_zsmul, LinearMap.smul_apply,
      ezZeroPart_prepend_left, smul_zero]

theorem ezZeroPart_ezLeftPart_right {C₁ C₂ C₃ : DGCat k}
    (L₁ : C₁.LeftModule) (L₂ : C₂.LeftModule) (L₃ : C₃.LeftModule)
    (a : C₁.Obj) (b : C₂.Obj) (c : C₃.Obj)
    (z₁ : (barTailInternal L₁ a).V) (z₂ : (barTailInternal L₂ b).V)
    (z₃ : (barTailInternal L₃ c).V) :
    ezZeroPart L₁ (L₂.boxtimes L₃) a (b, c) z₁ (ezLeftPart L₂ L₃ b c z₂ z₃) = 0 := by
  let fM : (barTailInternal L₂ b).V →ₗ[k] _ :=
    ezZeroPart L₁ (L₂.boxtimes L₃) a (b, c) z₁ ∘ₗ (ezLeftPart L₂ L₃ b c).flip z₃
  refine LinearMap.congr_fun (GComplex.sum_ext (f := fM) (g := 0) fun s t₂ => ?_) z₂
  rcases s with _ | s
  · change ezZeroPart L₁ (L₂.boxtimes L₃) a (b, c) z₁
      (ezLeftPart L₂ L₃ b c (barTailIncl L₂ b 0 t₂) z₃) = 0
    rw [ezLeftPart_incl_zero, map_zero]
  · refine LinearMap.congr_fun
      (barStep_ext (f := fM ∘ₗ barTailIncl L₂ b (s + 1)) (g := 0) fun b' f v => ?_) t₂
    change ezZeroPart L₁ (L₂.boxtimes L₃) a (b, c) z₁
      (ezLeftPart L₂ L₃ b c (barTailIncl L₂ b (s + 1) (barGen C₂ (barT L₂ s) b b' f v)) z₃) = 0
    rw [← tailPrepend_incl, ezLeftPart_prepend, ezZeroPart_prepend_right]

theorem ezZeroPart_ezRightPart_right {C₁ C₂ C₃ : DGCat k}
    (L₁ : C₁.LeftModule) (L₂ : C₂.LeftModule) (L₃ : C₃.LeftModule)
    (a : C₁.Obj) (b : C₂.Obj) (c : C₃.Obj)
    (z₁ : (barTailInternal L₁ a).V) (z₂ : (barTailInternal L₂ b).V)
    (z₃ : (barTailInternal L₃ c).V) :
    ezZeroPart L₁ (L₂.boxtimes L₃) a (b, c) z₁ (ezRightPart L₂ L₃ b c z₂ z₃) = 0 := by
  let fM : (barTailInternal L₃ c).V →ₗ[k] _ :=
    ezZeroPart L₁ (L₂.boxtimes L₃) a (b, c) z₁ ∘ₗ ezRightPart L₂ L₃ b c z₂
  refine LinearMap.congr_fun (GComplex.sum_ext (f := fM) (g := 0) fun t t₃ => ?_) z₃
  rcases t with _ | t
  · change ezZeroPart L₁ (L₂.boxtimes L₃) a (b, c) z₁
      (ezRightPart L₂ L₃ b c z₂ (barTailIncl L₃ c 0 t₃)) = 0
    rw [ezRightPart_incl_zero, map_zero]
  · refine LinearMap.congr_fun
      ((barT L₃ (t + 1) c).hom_ext (f := fM ∘ₗ barTailIncl L₃ c (t + 1)) (g := 0)
        fun ht qt t₃' ht₃' => ?_) t₃
    refine (barStep_deg_le (W := barT L₃ t) (c := c) (h := ht) (q := qt)
      (S := LinearMap.eqLocus (fM ∘ₗ barTailIncl L₃ c (t + 1)) 0)
      fun c' he_s qe e w he _ => ?_) ht₃'
    let zM : (barTailInternal L₂ b).V →ₗ[k] _ :=
      ezZeroPart L₁ (L₂.boxtimes L₃) a (b, c) z₁ ∘ₗ
        (ezRightPart L₂ L₃ b c).flip (tailPrepend L₃ c c' e (barTailIncl L₃ c' t w))
    change ezZeroPart L₁ (L₂.boxtimes L₃) a (b, c) z₁
      (ezRightPart L₂ L₃ b c z₂
        (barTailIncl L₃ c (t + 1) (barGen C₃ (barT L₃ t) c c' e w))) = 0
    rw [← tailPrepend_incl]
    change zM z₂ = 0
    refine LinearMap.congr_fun
      ((barTailInternal L₂ b).hom_ext (f := zM) (g := 0) fun hz₂ qz₂ w₂ hw₂ => ?_) z₂
    change ezZeroPart L₁ (L₂.boxtimes L₃) a (b, c) z₁
      (ezRightPart L₂ L₃ b c w₂ (tailPrepend L₃ c c' e (barTailIncl L₃ c' t w))) = 0
    rw [ezRightPart_prepend L₂ L₃ b c c' _ hw₂ he, map_zsmul, ezZeroPart_prepend_right, smul_zero]

theorem ezLeftPart_ezZeroPart {C₁ C₂ C₃ : DGCat k}
    (L₁ : C₁.LeftModule) (L₂ : C₂.LeftModule) (L₃ : C₃.LeftModule)
    (a : C₁.Obj) (b : C₂.Obj) (c : C₃.Obj)
    (z₁ : (barTailInternal L₁ a).V) (z₂ : (barTailInternal L₂ b).V)
    (z₃ : (barTailInternal L₃ c).V) :
    ezLeftPart (L₁.boxtimes L₂) L₃ (a, b) c (ezZeroPart L₁ L₂ a b z₁ z₂) z₃ = 0 := by
  let fM : (barTailInternal L₁ a).V →ₗ[k] (barTailInternal L₂ b).V →ₗ[k] _ :=
    LinearMap.compr₂ (ezZeroPart L₁ L₂ a b)
      ((ezLeftPart (L₁.boxtimes L₂) L₃ (a, b) c).flip z₃)
  refine LinearMap.congr_fun (LinearMap.congr_fun
    (GComplex.sum_ext (f := fM) (g := 0) fun r t₁ =>
      GComplex.sum_ext fun s t₂ => ?_) z₁) z₂
  change ezLeftPart (L₁.boxtimes L₂) L₃ (a, b) c
    (ezZeroPart L₁ L₂ a b (barTailIncl L₁ a r t₁) (barTailIncl L₂ b s t₂)) z₃ = 0
  rw [ezZeroPart_incl]
  rcases r with _ | r
  · rcases s with _ | s
    · exact ezLeftPart_incl_zero (L₁.boxtimes L₂) L₃ (a, b) c (t₁ ⊗ₜ[k] t₂) z₃
    · rw [map_zero, LinearMap.zero_apply]
  · rw [map_zero, LinearMap.zero_apply]

set_option maxHeartbeats 1600000 in
-- The length induction verifies all three leading-arrow choices on homogeneous generators.
/-- Strict associativity of the Eilenberg–Zilber shuffle on three bar tails. -/
theorem ezInternal_assoc {C₁ C₂ C₃ : DGCat k}
    (L₁ : C₁.LeftModule) (L₂ : C₂.LeftModule) (L₃ : C₃.LeftModule) :
    ∀ (n : ℕ) {r s t : ℕ}, r + s + t = n → ∀ (a : C₁.Obj) (b : C₂.Obj) (c : C₃.Obj)
      (t₁ : (barT L₁ r a).V) (t₂ : (barT L₂ s b).V) (t₃ : (barT L₃ t c).V),
      (pushTailAssoc L₁ L₂ L₃ a b c).f
        (ezTotal (L₁.boxtimes L₂) L₃ (a, b) c
          (ezTotal L₁ L₂ a b (barTailIncl L₁ a r t₁) (barTailIncl L₂ b s t₂))
          (barTailIncl L₃ c t t₃)) =
      ezTotal L₁ (L₂.boxtimes L₃) a (b, c)
        (barTailIncl L₁ a r t₁)
        (ezTotal L₂ L₃ b c (barTailIncl L₂ b s t₂) (barTailIncl L₃ c t t₃))
  | 0, r, s, t, hrst, a, b, c, t₁, t₂, t₃ => by
    obtain ⟨rfl, rfl, rfl⟩ : r = 0 ∧ s = 0 ∧ t = 0 := by omega
    rw [ezTotal_incl, ezTotal_incl, ezInternalHom, ezInternalHom]
    change (pushTailAssoc L₁ L₂ L₃ a b c).f
        (ezTotal (L₁.boxtimes L₂) L₃ (a, b) c
          (barTailIncl (L₁.boxtimes L₂) (a, b) 0 (t₁ ⊗ₜ[k] t₂)) (barTailIncl L₃ c 0 t₃)) =
      ezTotal L₁ (L₂.boxtimes L₃) a (b, c)
        (barTailIncl L₁ a 0 t₁) (barTailIncl (L₂.boxtimes L₃) (b, c) 0 (t₂ ⊗ₜ[k] t₃))
    rw [ezTotal_incl, ezTotal_incl, ezInternalHom, ezInternalHom]
    exact GComplex.sumLiftHom_incl
      (A := fun m => barT ((L₁.boxtimes L₂).boxtimes L₃) m ((a, b), c))
      _ 0 ((t₁ ⊗ₜ[k] t₂) ⊗ₜ[k] t₃)
  | n + 1, r, s, t, hrst, a, b, c, t₁, t₂, t₃ => by
    let lhsMap : (((barT L₁ r a).tensor (barT L₂ s b)).tensor (barT L₃ t c)).V →ₗ[k]
        (barTailInternal (L₁.boxtimes (L₂.boxtimes L₃)) (a, (b, c))).V :=
      (pushTailAssoc L₁ L₂ L₃ a b c).f ∘ₗ
        TensorProduct.lift (ezTotal (L₁.boxtimes L₂) L₃ (a, b) c) ∘ₗ
        TensorProduct.map
          (TensorProduct.lift (ezTotal L₁ L₂ a b) ∘ₗ
            TensorProduct.map (barTailIncl L₁ a r) (barTailIncl L₂ b s))
          (barTailIncl L₃ c t)
    let rhsMap : (((barT L₁ r a).tensor (barT L₂ s b)).tensor (barT L₃ t c)).V →ₗ[k]
        (barTailInternal (L₁.boxtimes (L₂.boxtimes L₃)) (a, (b, c))).V :=
      TensorProduct.lift (ezTotal L₁ (L₂.boxtimes L₃) a (b, c)) ∘ₗ
        TensorProduct.map (barTailIncl L₁ a r)
          (TensorProduct.lift (ezTotal L₂ L₃ b c) ∘ₗ
            TensorProduct.map (barTailIncl L₂ b s) (barTailIncl L₃ c t)) ∘ₗ
        (GComplex.tensorAssoc (barT L₁ r a) (barT L₂ s b) (barT L₃ t c)).f
    suffices heq : lhsMap = rhsMap from LinearMap.congr_fun heq ((t₁ ⊗ₜ[k] t₂) ⊗ₜ[k] t₃)
    refine GComplex.tensor_hom_ext ((barT L₁ r a).tensor (barT L₂ s b)) (barT L₃ t c)
      fun h₁₂ q₁₂ h₃ q₃ u₁₂ u₃ hu₁₂ hu₃ => ?_
    refine (GComplex.tensorDeg_le (barT L₁ r a) (barT L₂ s b)
      (S := LinearMap.eqLocus (lhsMap ∘ₗ (TensorProduct.mk k _ _).flip u₃)
        (rhsMap ∘ₗ (TensorProduct.mk k _ _).flip u₃))
      fun h₁ q₁ u₁ u₂ hu₁ hu₂ => ?_) hu₁₂
    let z₁ := barTailIncl L₁ a r u₁
    let z₂ := barTailIncl L₂ b s u₂
    let z₃ := barTailIncl L₃ c t u₃
    change (pushTailAssoc L₁ L₂ L₃ a b c).f
        (ezTotal (L₁.boxtimes L₂) L₃ (a, b) c (ezTotal L₁ L₂ a b z₁ z₂) z₃) =
      ezTotal L₁ (L₂.boxtimes L₃) a (b, c) z₁ (ezTotal L₂ L₃ b c z₂ z₃)
    have hz₁_mem := GComplex.sumIncl_mem (fun m => barT L₁ m a) r hu₁
    have hz₂_mem := GComplex.sumIncl_mem (fun m => barT L₂ m b) s hu₂
    have hz₃_mem := GComplex.sumIncl_mem (fun m => barT L₃ m c) t hu₃
    have hez₁₂_mem : ezTotal L₁ L₂ a b z₁ z₂ ∈
        (barTailInternal (L₁.boxtimes L₂) (a, b)).deg h₁₂ q₁₂ :=
      (ezTotalInternalHom L₁ L₂ a b).deg_le h₁₂ q₁₂
        (GComplex.tmul_mem_tensorDeg _ _ hz₁_mem hz₂_mem
          (add_sub_cancel h₁ h₁₂) (add_sub_cancel q₁ q₁₂))
    have hZ_L : ezZeroPart (L₁.boxtimes L₂) L₃ (a, b) c (ezTotal L₁ L₂ a b z₁ z₂) z₃ = 0 := by
      rw [ezTotal_apply_parts L₁ L₂ a b z₁ z₂, map_add, map_add, LinearMap.add_apply,
        LinearMap.add_apply, ezZeroPart_ezLeftPart_left, ezZeroPart_ezRightPart_left,
        add_zero, add_zero]
      rcases r with _ | r
      · rcases s with _ | s
        · rcases t with _ | t
          · omega
          · rw [ezZeroPart_incl]
            exact ezZeroPart_right_succ (L₁.boxtimes L₂) L₃ t (a, b) c
              (barTailIncl (L₁.boxtimes L₂) (a, b) 0 (u₁ ⊗ₜ[k] u₂)) u₃
        · rw [ezZeroPart_incl, map_zero, LinearMap.zero_apply]
      · rw [ezZeroPart_incl, map_zero, LinearMap.zero_apply]
    have hZ_R : ezZeroPart L₁ (L₂.boxtimes L₃) a (b, c) z₁ (ezTotal L₂ L₃ b c z₂ z₃) = 0 := by
      rw [ezTotal_apply_parts L₂ L₃ b c z₂ z₃, map_add, map_add,
        ezZeroPart_ezLeftPart_right, ezZeroPart_ezRightPart_right, add_zero, add_zero]
      rcases r with _ | r
      · rcases s with _ | s
        · rcases t with _ | t
          · omega
          · rw [ezZeroPart_incl, map_zero]
        · rw [ezZeroPart_incl, map_zero]
      · exact ezZeroPart_left_succ L₁ (L₂.boxtimes L₃) r a (b, c) u₁ _
    have hB₁ : (pushTailAssoc L₁ L₂ L₃ a b c).f
        (ezLeftPart (L₁.boxtimes L₂) L₃ (a, b) c (ezLeftPart L₁ L₂ a b z₁ z₂) z₃) =
        ezLeftPart L₁ (L₂.boxtimes L₃) a (b, c) z₁ (ezTotal L₂ L₃ b c z₂ z₃) := by
      rcases r with _ | r
      · dsimp only [z₁]
        rw [ezLeftPart_incl_zero, map_zero, LinearMap.zero_apply, map_zero, ezLeftPart_incl_zero]
      · let fM : (barT L₁ (r + 1) a).V →ₗ[k] _ :=
          (pushTailAssoc L₁ L₂ L₃ a b c).f ∘ₗ
            (ezLeftPart (L₁.boxtimes L₂) L₃ (a, b) c).flip z₃ ∘ₗ
            (ezLeftPart L₁ L₂ a b).flip z₂ ∘ₗ barTailIncl L₁ a (r + 1)
        let gM : (barT L₁ (r + 1) a).V →ₗ[k] _ :=
          (ezLeftPart L₁ (L₂.boxtimes L₃) a (b, c)).flip (ezTotal L₂ L₃ b c z₂ z₃) ∘ₗ
            barTailIncl L₁ a (r + 1)
        refine LinearMap.congr_fun (barStep_ext (f := fM) (g := gM) fun a' g w₁ => ?_) u₁
        change (pushTailAssoc L₁ L₂ L₃ a b c).f
            (ezLeftPart (L₁.boxtimes L₂) L₃ (a, b) c
              (ezLeftPart L₁ L₂ a b
                (barTailIncl L₁ a (r + 1) (barGen C₁ (barT L₁ r) a a' g w₁)) z₂) z₃) =
          ezLeftPart L₁ (L₂.boxtimes L₃) a (b, c)
            (barTailIncl L₁ a (r + 1) (barGen C₁ (barT L₁ r) a a' g w₁))
            (ezTotal L₂ L₃ b c z₂ z₃)
        rw [← tailPrepend_incl, ezLeftPart_prepend, ezLeftPart_prepend, pushTailAssoc_prepend,
          ezLeftPart_prepend]
        exact congrArg (tailPrepend (L₁.boxtimes (L₂.boxtimes L₃)) (a, (b, c)) (a', (b, c))
          (g ⊗ₜ[k] (C₂.id b ⊗ₜ[k] C₃.id c)))
          (ezInternal_assoc L₁ L₂ L₃ n (by omega) a' b c w₁ u₂ u₃)
    have hB₂ : (pushTailAssoc L₁ L₂ L₃ a b c).f
        (ezLeftPart (L₁.boxtimes L₂) L₃ (a, b) c (ezRightPart L₁ L₂ a b z₁ z₂) z₃) =
        ezRightPart L₁ (L₂.boxtimes L₃) a (b, c) z₁ (ezLeftPart L₂ L₃ b c z₂ z₃) := by
      rcases s with _ | s
      · dsimp only [z₂]
        rw [ezRightPart_incl_zero, map_zero, LinearMap.zero_apply, map_zero,
          ezLeftPart_incl_zero, map_zero]
      · let fM : (barT L₂ (s + 1) b).V →ₗ[k] _ :=
          (pushTailAssoc L₁ L₂ L₃ a b c).f ∘ₗ
            (ezLeftPart (L₁.boxtimes L₂) L₃ (a, b) c).flip z₃ ∘ₗ
            ezRightPart L₁ L₂ a b z₁ ∘ₗ barTailIncl L₂ b (s + 1)
        let gM : (barT L₂ (s + 1) b).V →ₗ[k] _ :=
          ezRightPart L₁ (L₂.boxtimes L₃) a (b, c) z₁ ∘ₗ
            (ezLeftPart L₂ L₃ b c).flip z₃ ∘ₗ barTailIncl L₂ b (s + 1)
        refine (barStep_deg_le (W := barT L₂ s) (c := b) (h := h₁₂ - h₁) (q := q₁₂ - q₁)
          (S := LinearMap.eqLocus fM gM) fun b' hf_s qf f w₂ hf _ => ?_) hu₂
        change (pushTailAssoc L₁ L₂ L₃ a b c).f
            (ezLeftPart (L₁.boxtimes L₂) L₃ (a, b) c
              (ezRightPart L₁ L₂ a b z₁
                (barTailIncl L₂ b (s + 1) (barGen C₂ (barT L₂ s) b b' f w₂))) z₃) =
          ezRightPart L₁ (L₂.boxtimes L₃) a (b, c) z₁
            (ezLeftPart L₂ L₃ b c
              (barTailIncl L₂ b (s + 1) (barGen C₂ (barT L₂ s) b b' f w₂)) z₃)
        have hfc_mem : f ⊗ₜ[k] C₃.id c ∈ ((C₂.tensor C₃).Hom (b', c) (b, c)).deg (hf_s + 1) qf :=
          GComplex.tmul_mem_tensorDeg _ _ hf (C₃.id_deg c) (add_zero _) (add_zero _)
        rw [← tailPrepend_incl, ezRightPart_prepend L₁ L₂ a b b' _ hz₁_mem hf, map_zsmul,
          LinearMap.smul_apply, map_zsmul, ezLeftPart_prepend, pushTailAssoc_prepend,
          ezLeftPart_prepend, ezRightPart_prepend L₁ (L₂.boxtimes L₃) a (b, c) (b', c) _
            hz₁_mem hfc_mem]
        exact congrArg ((Int.negOnePow (h₁ * (hf_s + 1 - 1)) : ℤ) •
          tailPrepend (L₁.boxtimes (L₂.boxtimes L₃)) (a, (b, c)) (a, (b', c))
            (C₁.id a ⊗ₜ[k] (f ⊗ₜ[k] C₃.id c)) ·)
          (ezInternal_assoc L₁ L₂ L₃ n (by omega) a b' c u₁ w₂ u₃)
    have hB₃ : (pushTailAssoc L₁ L₂ L₃ a b c).f
        (ezRightPart (L₁.boxtimes L₂) L₃ (a, b) c (ezTotal L₁ L₂ a b z₁ z₂) z₃) =
        ezRightPart L₁ (L₂.boxtimes L₃) a (b, c) z₁
          (ezZeroPart L₂ L₃ b c z₂ z₃ + ezRightPart L₂ L₃ b c z₂ z₃) := by
      rcases t with _ | t
      · dsimp only [z₃]
        rw [ezRightPart_incl_zero, map_zero, ezRightPart_incl_zero, add_zero]
        rcases s with _ | s
        · dsimp only [z₂]
          rw [ezZeroPart_incl, ezRightPart_incl_zero]
        · dsimp only [z₂]
          rw [ezZeroPart_incl, map_zero]
      · dsimp only [z₃]
        rw [ezZeroPart_right_succ, zero_add]
        let fM : (barT L₃ (t + 1) c).V →ₗ[k] _ :=
          (pushTailAssoc L₁ L₂ L₃ a b c).f ∘ₗ
            ezRightPart (L₁.boxtimes L₂) L₃ (a, b) c (ezTotal L₁ L₂ a b z₁ z₂) ∘ₗ
            barTailIncl L₃ c (t + 1)
        let gM : (barT L₃ (t + 1) c).V →ₗ[k] _ :=
          ezRightPart L₁ (L₂.boxtimes L₃) a (b, c) z₁ ∘ₗ
            ezRightPart L₂ L₃ b c z₂ ∘ₗ barTailIncl L₃ c (t + 1)
        refine (barStep_deg_le (W := barT L₃ t) (c := c) (h := h₃) (q := q₃)
          (S := LinearMap.eqLocus fM gM) fun c' he_s qe e w₃ he _ => ?_) hu₃
        change (pushTailAssoc L₁ L₂ L₃ a b c).f
            (ezRightPart (L₁.boxtimes L₂) L₃ (a, b) c (ezTotal L₁ L₂ a b z₁ z₂)
              (barTailIncl L₃ c (t + 1) (barGen C₃ (barT L₃ t) c c' e w₃))) =
          ezRightPart L₁ (L₂.boxtimes L₃) a (b, c) z₁
            (ezRightPart L₂ L₃ b c z₂
              (barTailIncl L₃ c (t + 1) (barGen C₃ (barT L₃ t) c c' e w₃)))
        have h₁e_mem : C₂.id b ⊗ₜ[k] e ∈
            ((C₂.tensor C₃).Hom (b, c') (b, c)).deg (he_s + 1) qe :=
          GComplex.tmul_mem_tensorDeg _ _ (C₂.id_deg b) he (zero_add _) (zero_add _)
        rw [← tailPrepend_incl,
          ezRightPart_prepend (L₁.boxtimes L₂) L₃ (a, b) c c' _ hez₁₂_mem he,
          map_zsmul, pushTailAssoc_prepend,
          ezRightPart_prepend L₂ L₃ b c c' _ hz₂_mem he, map_zsmul,
          ezRightPart_prepend L₁ (L₂.boxtimes L₃) a (b, c) (b, c') _ hz₁_mem h₁e_mem,
          smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
        have hexp : h₁₂ * (he_s + 1 - 1) =
            (h₁₂ - h₁) * (he_s + 1 - 1) + h₁ * (he_s + 1 - 1) := by ring
        rw [hexp]
        exact congrArg ((Int.negOnePow _ : ℤ) •
          tailPrepend (L₁.boxtimes (L₂.boxtimes L₃)) (a, (b, c)) (a, (b, c'))
            (C₁.id a ⊗ₜ[k] (C₂.id b ⊗ₜ[k] e)) ·)
          (ezInternal_assoc L₁ L₂ L₃ n (by omega) a b c' u₁ u₂ w₃)
    rw [ezTotal_apply_parts (L₁.boxtimes L₂) L₃ (a, b) c _ z₃, hZ_L, zero_add, map_add,
      ezTotal_apply_parts L₁ L₂ a b z₁ z₂, map_add, map_add, LinearMap.add_apply,
      LinearMap.add_apply, ezLeftPart_ezZeroPart, zero_add, map_add, hB₁, hB₂,
      ← ezTotal_apply_parts L₁ L₂ a b z₁ z₂, hB₃,
      ezTotal_apply_parts L₁ (L₂.boxtimes L₃) a (b, c) z₁ _, hZ_R, zero_add,
      ezTotal_apply_parts L₂ L₃ b c z₂ z₃,
      show ezZeroPart L₂ L₃ b c z₂ z₃ + ezLeftPart L₂ L₃ b c z₂ z₃ +
          ezRightPart L₂ L₃ b c z₂ z₃ =
        ezLeftPart L₂ L₃ b c z₂ z₃ +
          (ezZeroPart L₂ L₃ b c z₂ z₃ + ezRightPart L₂ L₃ b c z₂ z₃) by abel,
      map_add]
    simp only [map_add]
    abel

/-- Total associativity of `ezTotal`. -/
theorem ezTotal_assoc {C₁ C₂ C₃ : DGCat k}
    (L₁ : C₁.LeftModule) (L₂ : C₂.LeftModule) (L₃ : C₃.LeftModule)
    (a : C₁.Obj) (b : C₂.Obj) (c : C₃.Obj)
    (z₁ : (barTailInternal L₁ a).V) (z₂ : (barTailInternal L₂ b).V)
    (z₃ : (barTailInternal L₃ c).V) :
    (pushTailAssoc L₁ L₂ L₃ a b c).f
      (ezTotal (L₁.boxtimes L₂) L₃ (a, b) c (ezTotal L₁ L₂ a b z₁ z₂) z₃) =
      ezTotal L₁ (L₂.boxtimes L₃) a (b, c) z₁ (ezTotal L₂ L₃ b c z₂ z₃) := by
  refine LinearMap.congr_fun
    (GComplex.sum_ext
      (f := (pushTailAssoc L₁ L₂ L₃ a b c).f ∘ₗ
        ((ezTotal (L₁.boxtimes L₂) L₃ (a, b) c).flip z₃) ∘ₗ (ezTotal L₁ L₂ a b).flip z₂)
      (g := (ezTotal L₁ (L₂.boxtimes L₃) a (b, c)).flip (ezTotal L₂ L₃ b c z₂ z₃))
      fun r t₁ => ?_) z₁
  refine LinearMap.congr_fun
    (GComplex.sum_ext
      (f := (pushTailAssoc L₁ L₂ L₃ a b c).f ∘ₗ
        ((ezTotal (L₁.boxtimes L₂) L₃ (a, b) c).flip z₃) ∘ₗ
        ezTotal L₁ L₂ a b (barTailIncl L₁ a r t₁))
      (g := ezTotal L₁ (L₂.boxtimes L₃) a (b, c) (barTailIncl L₁ a r t₁) ∘ₗ
        (ezTotal L₂ L₃ b c).flip z₃)
      fun s t₂ => ?_) z₂
  refine LinearMap.congr_fun
    (GComplex.sum_ext
      (f := (pushTailAssoc L₁ L₂ L₃ a b c).f ∘ₗ
        ezTotal (L₁.boxtimes L₂) L₃ (a, b) c
          (ezTotal L₁ L₂ a b (barTailIncl L₁ a r t₁) (barTailIncl L₂ b s t₂)))
      (g := ezTotal L₁ (L₂.boxtimes L₃) a (b, c) (barTailIncl L₁ a r t₁) ∘ₗ
        ezTotal L₂ L₃ b c (barTailIncl L₂ b s t₂))
      fun t t₃ => ?_) z₃
  exact ezInternal_assoc L₁ L₂ L₃ (r + s + t) rfl a b c t₁ t₂ t₃

end ExoticS4.DGCat
