/-
Unit laws for the Eilenberg–Zilber bar-tail shuffle.
Route S K.9; F l.254–266, 569–574.
-/
module

public import ExoticS4.Lib.Strict.BarShuffleCore

/-! # Unit laws for bar-tail shuffles

A shuffle with a closed bidegree-`(0,0)` element at bar length zero is the
pushforward along the corresponding coordinate embedding.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.DGCat

open TensorProduct

variable {k : Type} [CommRing k]

/-- Left-module map `L₂ → (inlFunctor C D a).restrictLeft (L₁.boxtimes L₂)` for a closed
degree-`(0, 0)` element `x ∈ L₁(a)`. -/
def inlBoxtimesLeftHom {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (a : C.Obj) (x : (L₁.obj a).V) (hx_deg : x ∈ (L₁.obj a).deg 0 0)
    (hx_d : (L₁.obj a).d x = 0) :
    L₂.Hom ((inlFunctor C D a).restrictLeft (L₁.boxtimes L₂)) where
  app b :=
    { f := TensorProduct.mk k (L₁.obj a).V (L₂.obj b).V x
      comm := LinearMap.ext fun y => by
        change x ⊗ₜ[k] (L₂.obj b).d y = ((L₁.obj a).tensor (L₂.obj b)).d (x ⊗ₜ[k] y)
        rw [GComplex.tensor_d_tmul, hx_d, zero_tmul, zero_add,
          (L₁.obj a).sgn_deg 0 0 x hx_deg, Int.negOnePow_zero, Units.val_one, one_smul]
      deg_le := fun h q _ hy =>
        GComplex.tmul_mem_tensorDeg _ _ hx_deg hy (zero_add h) (zero_add q) }
  natural b₁ b₂ f y := by
    have hmap : (boxtimesActHom L₁ L₂ (a, b₁) (a, b₂)).f ∘ₗ
        TensorProduct.map (inlIdHom C D a b₁ b₂).f
          (TensorProduct.mk k (L₁.obj a).V (L₂.obj b₁).V x) =
        TensorProduct.mk k (L₁.obj a).V (L₂.obj b₂).V x ∘ₗ (L₂.act b₁ b₂).f := by
      refine GComplex.tensor_hom_ext (D.Hom b₁ b₂) (L₂.obj b₁)
        fun hf qf hy qy u v hu _ => ?_
      change (boxtimesActHom L₁ L₂ (a, b₁) (a, b₂)).f ((C.id a ⊗ₜ[k] u) ⊗ₜ[k] (x ⊗ₜ[k] v)) =
        x ⊗ₜ[k] (L₂.act b₁ b₂).f (u ⊗ₜ[k] v)
      refine (boxtimesActHom_tmul L₁ L₂ (a, b₁) (a, b₂) (C.id a) v hu hx_deg).trans ?_
      simp only [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul, L₁.id_act]
    exact (LinearMap.congr_fun hmap (f ⊗ₜ[k] y)).symm

/-- Right-module slice `L₁ → (inrFunctor C D b).restrictLeft (L₁.boxtimes L₂)` for a closed
degree-`(0, 0)` element `y ∈ L₂(b)`. -/
def inrBoxtimesLeftHom {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (b : D.Obj) (y : (L₂.obj b).V) (hy_deg : y ∈ (L₂.obj b).deg 0 0)
    (hy_d : (L₂.obj b).d y = 0) :
    L₁.Hom ((inrFunctor C D b).restrictLeft (L₁.boxtimes L₂)) where
  app a :=
    { f := (TensorProduct.mk k (L₁.obj a).V (L₂.obj b).V).flip y
      comm := LinearMap.ext fun x => by
        change (L₁.obj a).d x ⊗ₜ[k] y = ((L₁.obj a).tensor (L₂.obj b)).d (x ⊗ₜ[k] y)
        rw [GComplex.tensor_d_tmul, hy_d, tmul_zero, add_zero]
      deg_le := fun h q _ hx =>
        GComplex.tmul_mem_tensorDeg _ _ hx hy_deg (add_zero h) (add_zero q) }
  natural a₁ a₂ g x := by
    have hmap : (boxtimesActHom L₁ L₂ (a₁, b) (a₂, b)).f ∘ₗ
        TensorProduct.map (inrIdHom C D a₁ a₂ b).f
          ((TensorProduct.mk k (L₁.obj a₁).V (L₂.obj b).V).flip y) =
        (TensorProduct.mk k (L₁.obj a₂).V (L₂.obj b).V).flip y ∘ₗ (L₁.act a₁ a₂).f := by
      refine GComplex.tensor_hom_ext (C.Hom a₁ a₂) (L₁.obj a₁)
        fun hg qg hx qx u v _ hv => ?_
      change (boxtimesActHom L₁ L₂ (a₁, b) (a₂, b)).f ((u ⊗ₜ[k] D.id b) ⊗ₜ[k] (v ⊗ₜ[k] y)) =
        (L₁.act a₁ a₂).f (u ⊗ₜ[k] v) ⊗ₜ[k] y
      refine (boxtimesActHom_tmul L₁ L₂ (a₁, b) (a₂, b) u y (D.id_deg b) hv).trans ?_
      simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, L₂.id_act]
    exact (LinearMap.congr_fun hmap (g ⊗ₜ[k] x)).symm

/-- Left unit law for `ezInternalHom`: at `r = 0` with `x ∈ deg 0 0`, `(0, s)`-shuffle is
functorial pushforward along `inlFunctor C D a`. -/
theorem ezInternal_zero_left {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (a : C.Obj) (x : (L₁.obj a).V) (hx_deg : x ∈ (L₁.obj a).deg 0 0)
    (hx_d : (L₁.obj a).d x = 0) :
    ∀ (s : ℕ) (b : D.Obj) (t₂ : (barT L₂ s b).V),
      (ezInternalHom L₁ L₂ 0 s a b).f (x ⊗ₜ[k] t₂) =
        barTailIncl (L₁.boxtimes L₂) (a, b) s
          (((inlFunctor C D a).pushBarT (inlBoxtimesLeftHom L₁ L₂ a x hx_deg hx_d) s b).f t₂)
  | 0, _, _ => by
    rw [ezInternalHom]
    rfl
  | s + 1, b, t₂ => by
    let φL := inlBoxtimesLeftHom L₁ L₂ a x hx_deg hx_d
    let lhsM : (barT L₂ (s + 1) b).V →ₗ[k] (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
      (ezInternalHom L₁ L₂ 0 (s + 1) a b).f ∘ₗ TensorProduct.mk k (L₁.obj a).V _ x
    let rhsM : (barT L₂ (s + 1) b).V →ₗ[k] (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
      barTailIncl (L₁.boxtimes L₂) (a, b) (s + 1) ∘ₗ ((inlFunctor C D a).pushBarT φL (s + 1) b).f
    suffices h : lhsM = rhsM from LinearMap.congr_fun h t₂
    refine (barT L₂ (s + 1) b).hom_ext fun hs qs t₂' ht₂' => ?_
    refine (barStep_deg_le (W := barT L₂ s) (c := b) (h := hs) (q := qs)
      (S := LinearMap.eqLocus lhsM rhsM) fun b' hf_s qf f v hf _ => ?_) ht₂'
    change (ezInternalHom L₁ L₂ 0 (s + 1) a b).f
        (x ⊗ₜ[k] barGen D (barT L₂ s) b b' f v) =
      barTailIncl (L₁.boxtimes L₂) (a, b) (s + 1)
        (((inlFunctor C D a).pushBarT φL (s + 1) b).f (barGen D (barT L₂ s) b b' f v))
    rw [ezInternalHom, ezStepR_tmul L₁ L₂ 0 s a b b' _ v hx_deg hf, zero_mul, Int.negOnePow_zero,
      Units.val_one, one_smul, ezInternal_zero_left L₁ L₂ a x hx_deg hx_d s b' v,
      tailPrepend_incl, (inlFunctor C D a).pushBarT_gen φL s b b' f v]
    rfl

/-- Right unit law for `ezInternalHom`: at `s = 0` with `y ∈ deg 0 0`, `(r, 0)`-shuffle is
functorial pushforward along `inrFunctor C D b`. -/
theorem ezInternal_zero_right {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (b : D.Obj) (y : (L₂.obj b).V) (hy_deg : y ∈ (L₂.obj b).deg 0 0)
    (hy_d : (L₂.obj b).d y = 0) :
    ∀ (r : ℕ) (a : C.Obj) (t₁ : (barT L₁ r a).V),
      (ezInternalHom L₁ L₂ r 0 a b).f (t₁ ⊗ₜ[k] y) =
        barTailIncl (L₁.boxtimes L₂) (a, b) r
          (((inrFunctor C D b).pushBarT (inrBoxtimesLeftHom L₁ L₂ b y hy_deg hy_d) r a).f t₁)
  | 0, _, _ => by
    rw [ezInternalHom]
    rfl
  | r + 1, a, t₁ => by
    let φL := inrBoxtimesLeftHom L₁ L₂ b y hy_deg hy_d
    let lhsM : (barT L₁ (r + 1) a).V →ₗ[k] (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
      (ezInternalHom L₁ L₂ (r + 1) 0 a b).f ∘ₗ (TensorProduct.mk k _ (L₂.obj b).V).flip y
    let rhsM : (barT L₁ (r + 1) a).V →ₗ[k] (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
      barTailIncl (L₁.boxtimes L₂) (a, b) (r + 1) ∘ₗ ((inrFunctor C D b).pushBarT φL (r + 1) a).f
    suffices h : lhsM = rhsM from LinearMap.congr_fun h t₁
    refine barStep_ext fun a' g u => ?_
    change (ezInternalHom L₁ L₂ (r + 1) 0 a b).f
        (barGen C (barT L₁ r) a a' g u ⊗ₜ[k] y) =
      barTailIncl (L₁.boxtimes L₂) (a, b) (r + 1)
        (((inrFunctor C D b).pushBarT φL (r + 1) a).f (barGen C (barT L₁ r) a a' g u))
    rw [ezInternalHom, ezStepL_tmul, ezInternal_zero_right L₁ L₂ b y hy_deg hy_d r a' u,
      tailPrepend_incl, (inrFunctor C D b).pushBarT_gen φL r a a' g u]
    rfl

end ExoticS4.DGCat
