/-
Recursive bar shuffle
Blueprint-F 5.3 (K.9); F l.254–266, 427–438; X l.253–258.
-/
module

public import ExoticS4.Lib.Strict.BarPushforward

/-! # Recursive bar shuffle

Constructs the Koszul-signed shuffle of two internally graded bar tails.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.DGCat

open TensorProduct DirectSum

variable {k : Type} [CommRing k]

namespace BarShuffle

theorem zsmul_tmul'' {M N : Type} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (n : ℤ) (x : M) (y : N) :
    (n • x) ⊗ₜ[k] y = n • (x ⊗ₜ[k] y) :=
  map_zsmul ((TensorProduct.mk k M N).flip y) n x

theorem tmul_zsmul'' {M N : Type} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (n : ℤ) (x : M) (y : N) :
    x ⊗ₜ[k] (n • y) = n • (x ⊗ₜ[k] y) :=
  map_zsmul (TensorProduct.mk k M N x) n y

theorem negOnePow_congr_even' (u v m : ℤ) (h : u = v + 2 * m) :
    (Int.negOnePow u : ℤ) = (Int.negOnePow v : ℤ) := by
  have hu : Int.negOnePow u = Int.negOnePow v := by
    rw [h, Int.negOnePow_add, Int.negOnePow_even (2 * m) (even_two_mul m), mul_one]
  exact congrArg Units.val hu

theorem negOnePow_congr_odd' (u v m : ℤ) (h : u = v + 1 + 2 * m) :
    (Int.negOnePow u : ℤ) = -(Int.negOnePow v : ℤ) := by
  have hu : Int.negOnePow u = -Int.negOnePow v := by
    rw [h, Int.negOnePow_add, Int.negOnePow_even (2 * m) (even_two_mul m), mul_one,
      Int.negOnePow_succ]
  exact (congrArg Units.val hu).trans (Units.val_neg _)

end BarShuffle

open BarShuffle

/-! ### Coordinate embeddings and associator on `DGCat.tensor` -/

/-- Right-identity arrow embedding `g ↦ g ⊗ₜ D.id b` as a chain map. -/
def inrIdHom (C D : DGCat k) (a' a : C.Obj) (b : D.Obj) :
    GComplex.Hom (C.Hom a' a) ((C.tensor D).Hom (a', b) (a, b)) where
  f := (TensorProduct.mk k (C.Hom a' a).V (D.Hom b b).V).flip (D.id b)
  comm := LinearMap.ext fun g => by
    change (C.Hom a' a).d g ⊗ₜ[k] D.id b =
      ((C.Hom a' a).tensor (D.Hom b b)).d (g ⊗ₜ[k] D.id b)
    rw [GComplex.tensor_d_tmul, D.id_closed b, tmul_zero, add_zero]
  deg_le h q _ hg := GComplex.tmul_mem_tensorDeg _ _ hg (D.id_deg b) (add_zero h) (add_zero q)

/-- Left-identity arrow embedding `f ↦ C.id a ⊗ₜ f` as a chain map. -/
def inlIdHom (C D : DGCat k) (a : C.Obj) (b' b : D.Obj) :
    GComplex.Hom (D.Hom b' b) ((C.tensor D).Hom (a, b') (a, b)) where
  f := TensorProduct.mk k (C.Hom a a).V (D.Hom b' b).V (C.id a)
  comm := LinearMap.ext fun f => by
    change C.id a ⊗ₜ[k] (D.Hom b' b).d f =
      ((C.Hom a a).tensor (D.Hom b' b)).d (C.id a ⊗ₜ[k] f)
    rw [GComplex.tensor_d_tmul, C.id_closed a, zero_tmul, zero_add, C.sgn_id a]
  deg_le h q _ hf := GComplex.tmul_mem_tensorDeg _ _ (C.id_deg a) hf (zero_add h) (zero_add q)

/-- Slice dg functor `C → C ⊗ D` fixing `b : D.Obj`. -/
def inrFunctor (C D : DGCat k) (b : D.Obj) : DGFunctor C (C.tensor D) where
  obj a := (a, b)
  map a' a := inrIdHom C D a' a b
  map_id _ := rfl
  map_comp a₁ a₂ a₃ f g := by
    have hmap : ((C.tensor D).comp (a₁, b) (a₂, b) (a₃, b)).f ∘ₗ
        TensorProduct.map (inrIdHom C D a₂ a₃ b).f (inrIdHom C D a₁ a₂ b).f =
        (inrIdHom C D a₁ a₃ b).f ∘ₗ (C.comp a₁ a₂ a₃).f := by
      refine GComplex.tensor_hom_ext (C.Hom a₂ a₃) (C.Hom a₁ a₂)
        fun h₂ q₂ h₁ q₁ u₂ u₁ _ hu₁ => ?_
      change (tensorCompHom C D (a₁, b) (a₂, b) (a₃, b)).f
        ((u₂ ⊗ₜ[k] D.id b) ⊗ₜ[k] (u₁ ⊗ₜ[k] D.id b)) =
        (C.comp a₁ a₂ a₃).f (u₂ ⊗ₜ[k] u₁) ⊗ₜ[k] D.id b
      refine (tensorCompHom_tmul C D (a₁, b) (a₂, b) (a₃, b) u₂ (D.id b)
        (D.id_deg b) hu₁).trans ?_
      simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, D.id_comp]
    exact (LinearMap.congr_fun hmap (g ⊗ₜ[k] f)).symm

/-- Slice dg functor `D → C ⊗ D` fixing `a : C.Obj`. -/
def inlFunctor (C D : DGCat k) (a : C.Obj) : DGFunctor D (C.tensor D) where
  obj b := (a, b)
  map b' b := inlIdHom C D a b' b
  map_id _ := rfl
  map_comp b₁ b₂ b₃ f g := by
    have hmap : ((C.tensor D).comp (a, b₁) (a, b₂) (a, b₃)).f ∘ₗ
        TensorProduct.map (inlIdHom C D a b₂ b₃).f (inlIdHom C D a b₁ b₂).f =
        (inlIdHom C D a b₁ b₃).f ∘ₗ (D.comp b₁ b₂ b₃).f := by
      refine GComplex.tensor_hom_ext (D.Hom b₂ b₃) (D.Hom b₁ b₂)
        fun h₂ q₂ h₁ q₁ u₂ u₁ hu₂ _ => ?_
      change (tensorCompHom C D (a, b₁) (a, b₂) (a, b₃)).f
        ((C.id a ⊗ₜ[k] u₂) ⊗ₜ[k] (C.id a ⊗ₜ[k] u₁)) =
        C.id a ⊗ₜ[k] (D.comp b₁ b₂ b₃).f (u₂ ⊗ₜ[k] u₁)
      refine (tensorCompHom_tmul C D (a, b₁) (a, b₂) (a, b₃) (C.id a) u₁
        hu₂ (C.id_deg a)).trans ?_
      simp only [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul, C.id_comp]
    exact (LinearMap.congr_fun hmap (g ⊗ₜ[k] f)).symm

theorem barStep_sgn_gen {C : DGCat k} (W : C.Obj → GComplex k) (c c' : C.Obj)
    (a : (C.Hom c' c).V) (t : (W c').V) :
    (barStep C W c).sgn (barGen C W c c' a t) =
      -barGen C W c c' ((C.Hom c' c).sgn a) ((W c').sgn t) := by
  classical
  have h := GComplex.sum_sgn_incl (fun c' => ((C.Hom c' c).shift).tensor (W c')) c' (a ⊗ₜ[k] t)
  refine h.trans ?_
  change DirectSum.lof k C.Obj (fun c' => (C.Hom c' c).V ⊗[k] (W c').V) c'
      ((-(C.Hom c' c).sgn a) ⊗ₜ[k] (W c').sgn t) =
    -DirectSum.lof k C.Obj (fun c' => (C.Hom c' c).V ⊗[k] (W c').V) c'
      ((C.Hom c' c).sgn a ⊗ₜ[k] (W c').sgn t)
  rw [TensorProduct.neg_tmul, map_neg]

theorem tailPrepend_sgn {C : DGCat k} (L : C.LeftModule) (c c' : C.Obj)
    (f : (C.Hom c' c).V) (u : (barTailInternal L c').V) :
    (barTailInternal L c).sgn (tailPrepend L c c' f u) =
      -tailPrepend L c c' ((C.Hom c' c).sgn f) ((barTailInternal L c').sgn u) := by
  suffices h : (barTailInternal L c).sgn ∘ₗ tailPrepend L c c' f =
      -(tailPrepend L c c' ((C.Hom c' c).sgn f) ∘ₗ (barTailInternal L c').sgn) from
    LinearMap.congr_fun h u
  refine GComplex.sum_ext fun r y => ?_
  change (barTailInternal L c).sgn (tailPrepend L c c' f (barTailIncl L c' r y)) =
    -tailPrepend L c c' ((C.Hom c' c).sgn f)
      ((barTailInternal L c').sgn (barTailIncl L c' r y))
  rw [tailPrepend_incl, GComplex.sum_sgn_incl]
  have h := barStep_sgn_gen (barT L r) c c' f y
  refine (congrArg (barTailIncl L c (r + 1)) h).trans ?_
  rw [map_neg, GComplex.sum_sgn_incl, tailPrepend_incl]

/-! ### Recursive Eilenberg-Zilber shuffle on `barT` and `barTailInternal` -/

/-- Left shuffle step: take the leading arrow from `C`. -/
def ezStepL {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (r s : ℕ) (a : C.Obj) (b : D.Obj)
    (ih : ∀ a', GComplex.Hom ((barT L₁ r a').tensor (barT L₂ s b))
      (barTailInternal (L₁.boxtimes L₂) (a', b))) :
    GComplex.Hom ((barT L₁ (r + 1) a).tensor (barT L₂ s b))
      (barTailInternal (L₁.boxtimes L₂) (a, b)) :=
  (GComplex.sumLiftHom fun a' =>
    (tailPrependHom (L₁.boxtimes L₂) (a, b) (a', b)).comp
      ((((inrIdHom C D a' a b).shiftMap).tensorMap (ih a')).comp
        (GComplex.tensorAssoc ((C.Hom a' a).shift) (barT L₁ r a') (barT L₂ s b)))).comp
    (GComplex.tensorSumLeftHom
      (fun a' => ((C.Hom a' a).shift).tensor (barT L₁ r a')) (barT L₂ s b))

theorem ezStepL_tmul {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (r s : ℕ) (a a' : C.Obj) (b : D.Obj)
    (ih : ∀ a', GComplex.Hom ((barT L₁ r a').tensor (barT L₂ s b))
      (barTailInternal (L₁.boxtimes L₂) (a', b)))
    (g : (C.Hom a' a).V) (u : (barT L₁ r a').V) (t₂ : (barT L₂ s b).V) :
    (ezStepL L₁ L₂ r s a b ih).f (barGen C (barT L₁ r) a a' g u ⊗ₜ[k] t₂) =
      tailPrepend (L₁.boxtimes L₂) (a, b) (a', b) (g ⊗ₜ[k] D.id b)
        ((ih a').f (u ⊗ₜ[k] t₂)) := by
  let part (i : C.Obj) :=
    (tailPrependHom (L₁.boxtimes L₂) (a, b) (i, b)).comp
      ((((inrIdHom C D i a b).shiftMap).tensorMap (ih i)).comp
        (GComplex.tensorAssoc (C.Hom i a).shift (barT L₁ r i) (barT L₂ s b)))
  let layers (i : C.Obj) := (C.Hom i a).shift.tensor (barT L₁ r i)
  change (GComplex.sumLiftHom part).f
      (GComplex.tensorSumLeft layers (barT L₂ s b)
        (GComplex.sumIncl layers a' (g ⊗ₜ[k] u) ⊗ₜ[k] t₂)) = _
  rw [GComplex.tensorSumLeft_incl_tmul, GComplex.sumLiftHom_incl]
  rfl

/-- Right shuffle step: move the leading shifted arrow of `D` past `barT L₁ r a` via `koszul`. -/
def ezStepR {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (r s : ℕ) (a : C.Obj) (b : D.Obj)
    (ih : ∀ b', GComplex.Hom ((barT L₁ r a).tensor (barT L₂ s b'))
      (barTailInternal (L₁.boxtimes L₂) (a, b'))) :
    GComplex.Hom ((barT L₁ r a).tensor (barT L₂ (s + 1) b))
      (barTailInternal (L₁.boxtimes L₂) (a, b)) :=
  (GComplex.sumLiftHom fun b' =>
    (tailPrependHom (L₁.boxtimes L₂) (a, b) (a, b')).comp
      ((((inlIdHom C D a b' b).shiftMap).tensorMap (ih b')).comp
        ((GComplex.tensorAssoc ((D.Hom b' b).shift) (barT L₁ r a) (barT L₂ s b')).comp
          (((GComplex.koszulHom (barT L₁ r a) ((D.Hom b' b).shift)).tensorMap
            (GComplex.Hom.id (barT L₂ s b'))).comp
            (GComplex.tensorAssocInv (barT L₁ r a) ((D.Hom b' b).shift) (barT L₂ s b')))))).comp
    (GComplex.tensorSumRightHom (barT L₁ r a)
      (fun b' => ((D.Hom b' b).shift).tensor (barT L₂ s b')))

theorem ezStepR_tmul {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (r s : ℕ) (a : C.Obj) (b b' : D.Obj)
    (ih : ∀ b', GComplex.Hom ((barT L₁ r a).tensor (barT L₂ s b'))
      (barTailInternal (L₁.boxtimes L₂) (a, b')))
    {t₁ : (barT L₁ r a).V} {f : (D.Hom b' b).V} (v : (barT L₂ s b').V)
    {ht₁ qt₁ hf qf : ℤ} (ht₁_mem : t₁ ∈ (barT L₁ r a).deg ht₁ qt₁)
    (hf_mem : f ∈ (D.Hom b' b).deg hf qf) :
    (ezStepR L₁ L₂ r s a b ih).f (t₁ ⊗ₜ[k] barGen D (barT L₂ s) b b' f v) =
      (Int.negOnePow (ht₁ * (hf - 1)) : ℤ) •
        tailPrepend (L₁.boxtimes L₂) (a, b) (a, b') (C.id a ⊗ₜ[k] f)
          ((ih b').f (t₁ ⊗ₜ[k] v)) := by
  have hf_shift : f ∈ ((D.Hom b' b).shift).deg (hf - 1) qf := by
    change f ∈ (D.Hom b' b).deg ((hf - 1) + 1) qf
    rwa [sub_add_cancel]
  let part (i : D.Obj) :=
    (tailPrependHom (L₁.boxtimes L₂) (a, b) (a, i)).comp
      ((((inlIdHom C D a i b).shiftMap).tensorMap (ih i)).comp
        ((GComplex.tensorAssoc (D.Hom i b).shift (barT L₁ r a) (barT L₂ s i)).comp
          (((GComplex.koszulHom (barT L₁ r a) (D.Hom i b).shift).tensorMap
            (GComplex.Hom.id (barT L₂ s i))).comp
            (GComplex.tensorAssocInv (barT L₁ r a) (D.Hom i b).shift (barT L₂ s i)))))
  let layers (i : D.Obj) := (D.Hom i b).shift.tensor (barT L₂ s i)
  change (GComplex.sumLiftHom part).f
      (GComplex.tensorSumRight (barT L₁ r a) layers
        (t₁ ⊗ₜ[k] GComplex.sumIncl layers b' (f ⊗ₜ[k] v))) = _
  rw [GComplex.tensorSumRight_tmul_incl, GComplex.sumLiftHom_incl]
  let ψ : ((D.Hom b' b).shift).V ⊗[k] (barT L₁ r a).V →ₗ[k]
      (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
    (tailPrependHom (L₁.boxtimes L₂) (a, b) (a, b')).f ∘ₗ
      TensorProduct.map (inlIdHom C D a b' b).f (ih b').f ∘ₗ
      (GComplex.tensorAssoc ((D.Hom b' b).shift) (barT L₁ r a) (barT L₂ s b')).f ∘ₗ
      (TensorProduct.mk k _ (barT L₂ s b').V).flip v
  have h₁ : (((tailPrependHom (L₁.boxtimes L₂) (a, b) (a, b')).comp
      ((((inlIdHom C D a b' b).shiftMap).tensorMap (ih b')).comp
        ((GComplex.tensorAssoc ((D.Hom b' b).shift) (barT L₁ r a) (barT L₂ s b')).comp
          (((GComplex.koszulHom (barT L₁ r a) ((D.Hom b' b).shift)).tensorMap
            (GComplex.Hom.id (barT L₂ s b'))).comp
            (GComplex.tensorAssocInv (barT L₁ r a) ((D.Hom b' b).shift)
              (barT L₂ s b')))))).f (t₁ ⊗ₜ[k] (f ⊗ₜ[k] v))) =
      ψ (GComplex.koszul (barT L₁ r a) ((D.Hom b' b).shift) (t₁ ⊗ₜ[k] f)) := rfl
  exact h₁.trans ((congrArg ψ
    (GComplex.koszul_tmul (barT L₁ r a) ((D.Hom b' b).shift) ht₁_mem hf_shift)).trans
    (map_zsmul ψ _ _))

/-- Eilenberg-Zilber shuffle on `(barT L₁ r a) ⊗ (barT L₂ s b)` as an internal chain map. -/
def ezInternalHom {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule) :
    ∀ (r s : ℕ) (a : C.Obj) (b : D.Obj),
      GComplex.Hom ((barT L₁ r a).tensor (barT L₂ s b))
        (barTailInternal (L₁.boxtimes L₂) (a, b))
  | 0, 0, a, b => GComplex.sumInclHom (fun n => barT (L₁.boxtimes L₂) n (a, b)) 0
  | r + 1, 0, a, b => ezStepL L₁ L₂ r 0 a b (fun a' => ezInternalHom L₁ L₂ r 0 a' b)
  | 0, s + 1, a, b => ezStepR L₁ L₂ 0 s a b (fun b' => ezInternalHom L₁ L₂ 0 s a b')
  | r + 1, s + 1, a, b =>
      (ezStepL L₁ L₂ r (s + 1) a b (fun a' => ezInternalHom L₁ L₂ r (s + 1) a' b)).add
        (ezStepR L₁ L₂ (r + 1) s a b (fun b' => ezInternalHom L₁ L₂ (r + 1) s a b'))

/-- Total Eilenberg-Zilber shuffle on `(barTailInternal L₁ a) ⊗ (barTailInternal L₂ b)`. -/
def ezTotalInternalHom {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (a : C.Obj) (b : D.Obj) :
    GComplex.Hom ((barTailInternal L₁ a).tensor (barTailInternal L₂ b))
      (barTailInternal (L₁.boxtimes L₂) (a, b)) :=
  (GComplex.sumLiftHom fun r =>
    (GComplex.sumLiftHom fun s => ezInternalHom L₁ L₂ r s a b).comp
      (GComplex.tensorSumRightHom (barT L₁ r a) (fun s => barT L₂ s b))).comp
    (GComplex.tensorSumLeftHom (fun r => barT L₁ r a) (barTailInternal L₂ b))

/-- Bilinear wrapper for `ezTotalInternalHom`. -/
def ezTotal {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule) (a : C.Obj) (b : D.Obj) :
    (barTailInternal L₁ a).V →ₗ[k] (barTailInternal L₂ b).V →ₗ[k]
      (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
  LinearMap.compr₂ (TensorProduct.mk k _ _) (ezTotalInternalHom L₁ L₂ a b).f

theorem ezTotal_incl {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (r s : ℕ) (a : C.Obj) (b : D.Obj) (t₁ : (barT L₁ r a).V) (t₂ : (barT L₂ s b).V) :
    ezTotal L₁ L₂ a b (barTailIncl L₁ a r t₁) (barTailIncl L₂ b s t₂) =
      (ezInternalHom L₁ L₂ r s a b).f (t₁ ⊗ₜ[k] t₂) := by
  let part (i : ℕ) :=
    (GComplex.sumLiftHom fun j => ezInternalHom L₁ L₂ i j a b).comp
      (GComplex.tensorSumRightHom (barT L₁ i a) (fun j => barT L₂ j b))
  change (GComplex.sumLiftHom part).f
      (GComplex.tensorSumLeft (fun i => barT L₁ i a) (barTailInternal L₂ b)
        (barTailIncl L₁ a r t₁ ⊗ₜ[k] barTailIncl L₂ b s t₂)) = _
  rw [GComplex.tensorSumLeft_incl_tmul, GComplex.sumLiftHom_incl]
  change (GComplex.sumLiftHom (fun j => ezInternalHom L₁ L₂ r j a b)).f
      (GComplex.tensorSumRight (barT L₁ r a) (fun j => barT L₂ j b)
        (t₁ ⊗ₜ[k] barTailIncl L₂ b s t₂)) = _
  rw [GComplex.tensorSumRight_tmul_incl, GComplex.sumLiftHom_incl]

/-! ### Three-part decomposition `ezZeroPart + ezLeftPart + ezRightPart` -/

/-- Lift compatible length-indexed bilinear maps to the two direct sums of bar tails. -/
def tailLift₂ {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (a : C.Obj) (b : D.Obj) {V : Type} [AddCommGroup V] [Module k V]
    (f : ∀ r s, (barT L₁ r a).V →ₗ[k] (barT L₂ s b).V →ₗ[k] V) :
    (barTailInternal L₁ a).V →ₗ[k] (barTailInternal L₂ b).V →ₗ[k] V :=
  DirectSum.toModule k ℕ _ fun r =>
    (DirectSum.toModule k ℕ ((barT L₁ r a).V →ₗ[k] V) fun s => (f r s).flip).flip

theorem tailLift₂_incl {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (a : C.Obj) (b : D.Obj) {V : Type} [AddCommGroup V] [Module k V]
    (f : ∀ r s, (barT L₁ r a).V →ₗ[k] (barT L₂ s b).V →ₗ[k] V)
    (r s : ℕ) (x : (barT L₁ r a).V) (y : (barT L₂ s b).V) :
    tailLift₂ L₁ L₂ a b f (barTailIncl L₁ a r x) (barTailIncl L₂ b s y) = f r s x y := by
  have hx := lof_dec_irrel (k := k) (N := fun i => (barT L₁ i a).V)
    (fun i j => Classical.propDecidable (i = j)) instDecidableEqNat r x
  have hy := lof_dec_irrel (k := k) (N := fun i => (barT L₂ i b).V)
    (fun i j => Classical.propDecidable (i = j)) instDecidableEqNat s y
  rw [show barTailIncl L₁ a r x = DirectSum.lof k ℕ (fun i => (barT L₁ i a).V) r x from hx,
    show barTailIncl L₂ b s y = DirectSum.lof k ℕ (fun i => (barT L₂ i b).V) s y from hy]
  change (DirectSum.toModule k ℕ _ (fun i =>
      (DirectSum.toModule k ℕ ((barT L₁ i a).V →ₗ[k] V) fun j => (f i j).flip).flip)
        (DirectSum.lof k ℕ (fun i => (barT L₁ i a).V) r x))
      (DirectSum.lof k ℕ (fun j => (barT L₂ j b).V) s y) = _
  rw [DirectSum.toModule_lof]
  change DirectSum.toModule k ℕ ((barT L₁ r a).V →ₗ[k] V)
    (fun j => (f r j).flip) (DirectSum.lof k ℕ (fun j => (barT L₂ j b).V) s y) x = _
  rw [DirectSum.toModule_lof]
  rfl

/-- Summand-`(0, 0)` projection of `ezTotal`. -/
def ezZeroPart {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (a : C.Obj) (b : D.Obj) :
    (barTailInternal L₁ a).V →ₗ[k] (barTailInternal L₂ b).V →ₗ[k]
      (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
  tailLift₂ L₁ L₂ a b fun
    | 0, 0 => LinearMap.compr₂ (TensorProduct.mk k _ _)
        (barTailIncl (L₁.boxtimes L₂) (a, b) 0)
    | 0, _ + 1 | _ + 1, _ => 0

/-- Left-step part of `ezTotal` (active whenever `r ≥ 1`). -/
def ezLeftPart {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (a : C.Obj) (b : D.Obj) :
    (barTailInternal L₁ a).V →ₗ[k] (barTailInternal L₂ b).V →ₗ[k]
      (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
  tailLift₂ L₁ L₂ a b fun
    | 0, _ => 0
    | r + 1, s => LinearMap.compr₂ (TensorProduct.mk k _ _)
        (ezStepL L₁ L₂ r s a b (fun a' => ezInternalHom L₁ L₂ r s a' b)).f

/-- Right-step part of `ezTotal` (active whenever `s ≥ 1`). -/
def ezRightPart {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (a : C.Obj) (b : D.Obj) :
    (barTailInternal L₁ a).V →ₗ[k] (barTailInternal L₂ b).V →ₗ[k]
      (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
  tailLift₂ L₁ L₂ a b fun
    | _, 0 => 0
    | r, s + 1 => LinearMap.compr₂ (TensorProduct.mk k _ _)
        (ezStepR L₁ L₂ r s a b (fun b' => ezInternalHom L₁ L₂ r s a b')).f

theorem ezZeroPart_incl {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (r s : ℕ) (a : C.Obj) (b : D.Obj) (t₁ : (barT L₁ r a).V) (t₂ : (barT L₂ s b).V) :
    ezZeroPart L₁ L₂ a b (barTailIncl L₁ a r t₁) (barTailIncl L₂ b s t₂) =
      match r, s with
      | 0, 0 => barTailIncl (L₁.boxtimes L₂) (a, b) 0 (t₁ ⊗ₜ[k] t₂)
      | 0, _ + 1 => 0
      | _ + 1, _ => 0 := by
  rw [ezZeroPart, tailLift₂_incl]
  cases r <;> cases s <;> rfl

theorem ezZeroPart_left_succ {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (r : ℕ) (a : C.Obj) (b : D.Obj) (t₁ : (barT L₁ (r + 1) a).V)
    (z₂ : (barTailInternal L₂ b).V) :
    ezZeroPart L₁ L₂ a b (barTailIncl L₁ a (r + 1) t₁) z₂ = 0 := by
  refine LinearMap.congr_fun
    (GComplex.sum_ext (A := fun s => barT L₂ s b)
      (f := ezZeroPart L₁ L₂ a b (barTailIncl L₁ a (r + 1) t₁)) (g := 0) fun s t₂ => ?_) z₂
  change ezZeroPart L₁ L₂ a b (barTailIncl L₁ a (r + 1) t₁) (barTailIncl L₂ b s t₂) = 0
  rw [ezZeroPart_incl]

theorem ezZeroPart_right_succ {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (s : ℕ) (a : C.Obj) (b : D.Obj) (z₁ : (barTailInternal L₁ a).V)
    (t₂ : (barT L₂ (s + 1) b).V) :
    ezZeroPart L₁ L₂ a b z₁ (barTailIncl L₂ b (s + 1) t₂) = 0 := by
  refine LinearMap.congr_fun
    (GComplex.sum_ext (A := fun r => barT L₁ r a)
      (f := (ezZeroPart L₁ L₂ a b).flip (barTailIncl L₂ b (s + 1) t₂)) (g := 0) fun r t₁ => ?_) z₁
  change ezZeroPart L₁ L₂ a b (barTailIncl L₁ a r t₁) (barTailIncl L₂ b (s + 1) t₂) = 0
  rw [ezZeroPart_incl]; rcases r <;> rfl

theorem ezZeroPart_prepend_left {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (a a' : C.Obj) (b : D.Obj) (g : (C.Hom a' a).V)
    (u : (barTailInternal L₁ a').V) (z₂ : (barTailInternal L₂ b).V) :
    ezZeroPart L₁ L₂ a b (tailPrepend L₁ a a' g u) z₂ = 0 := by
  suffices h : ((ezZeroPart L₁ L₂ a b).flip z₂) ∘ₗ tailPrepend L₁ a a' g = 0 from
    LinearMap.congr_fun h u
  refine GComplex.sum_ext (A := fun r => barT L₁ r a') fun r t₁ => ?_
  change ezZeroPart L₁ L₂ a b (tailPrepend L₁ a a' g (barTailIncl L₁ a' r t₁)) z₂ = 0
  rw [tailPrepend_incl, ezZeroPart_left_succ]

theorem ezZeroPart_prepend_right {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (a : C.Obj) (b b' : D.Obj) (z₁ : (barTailInternal L₁ a).V)
    (f : (D.Hom b' b).V) (v : (barTailInternal L₂ b').V) :
    ezZeroPart L₁ L₂ a b z₁ (tailPrepend L₂ b b' f v) = 0 := by
  suffices h : ezZeroPart L₁ L₂ a b z₁ ∘ₗ tailPrepend L₂ b b' f = 0 from
    LinearMap.congr_fun h v
  refine GComplex.sum_ext (A := fun s => barT L₂ s b') fun s t₂ => ?_
  change ezZeroPart L₁ L₂ a b z₁ (tailPrepend L₂ b b' f (barTailIncl L₂ b' s t₂)) = 0
  rw [tailPrepend_incl, ezZeroPart_right_succ]

theorem ezLeftPart_incl_zero {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (a : C.Obj) (b : D.Obj) (x : (L₁.obj a).V) (z₂ : (barTailInternal L₂ b).V) :
    ezLeftPart L₁ L₂ a b (barTailIncl L₁ a 0 x) z₂ = 0 := by
  refine LinearMap.congr_fun
    (GComplex.sum_ext (A := fun s => barT L₂ s b)
      (f := ezLeftPart L₁ L₂ a b (barTailIncl L₁ a 0 x)) (g := 0) fun s t₂ => ?_) z₂
  simp only [ezLeftPart, tailLift₂_incl, LinearMap.zero_apply]

theorem ezLeftPart_prepend {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (a a' : C.Obj) (b : D.Obj) (g : (C.Hom a' a).V)
    (u : (barTailInternal L₁ a').V) (z₂ : (barTailInternal L₂ b).V) :
    ezLeftPart L₁ L₂ a b (tailPrepend L₁ a a' g u) z₂ =
      tailPrepend (L₁.boxtimes L₂) (a, b) (a', b) (g ⊗ₜ[k] D.id b)
        (ezTotal L₁ L₂ a' b u z₂) := by
  let lhsM : (barTailInternal L₁ a').V →ₗ[k] (barTailInternal L₂ b).V →ₗ[k]
      (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
    ezLeftPart L₁ L₂ a b ∘ₗ tailPrepend L₁ a a' g
  let rhsM : (barTailInternal L₁ a').V →ₗ[k] (barTailInternal L₂ b).V →ₗ[k]
      (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
    LinearMap.compr₂ (ezTotal L₁ L₂ a' b)
      (tailPrepend (L₁.boxtimes L₂) (a, b) (a', b) (g ⊗ₜ[k] D.id b))
  suffices h : lhsM = rhsM from LinearMap.congr_fun (LinearMap.congr_fun h u) z₂
  refine GComplex.sum_ext (A := fun r => barT L₁ r a') fun r t₁ =>
    GComplex.sum_ext (A := fun s => barT L₂ s b) fun s t₂ => ?_
  change ezLeftPart L₁ L₂ a b (tailPrepend L₁ a a' g (barTailIncl L₁ a' r t₁))
      (barTailIncl L₂ b s t₂) =
    tailPrepend (L₁.boxtimes L₂) (a, b) (a', b) (g ⊗ₜ[k] D.id b)
      (ezTotal L₁ L₂ a' b (barTailIncl L₁ a' r t₁) (barTailIncl L₂ b s t₂))
  rw [tailPrepend_incl, ezTotal_incl]
  rw [ezLeftPart, tailLift₂_incl]
  exact ezStepL_tmul L₁ L₂ r s a a' b (fun a'' => ezInternalHom L₁ L₂ r s a'' b) g t₁ t₂

theorem ezRightPart_incl_zero {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (a : C.Obj) (b : D.Obj) (z₁ : (barTailInternal L₁ a).V) (y : (L₂.obj b).V) :
    ezRightPart L₁ L₂ a b z₁ (barTailIncl L₂ b 0 y) = 0 := by
  suffices h : (ezRightPart L₁ L₂ a b).flip (barTailIncl L₂ b 0 y) = 0 from
    LinearMap.congr_fun h z₁
  refine GComplex.sum_ext fun r t₁ => ?_
  change ezRightPart L₁ L₂ a b (barTailIncl L₁ a r t₁) (barTailIncl L₂ b 0 y) = 0
  simp only [ezRightPart, tailLift₂_incl, LinearMap.zero_apply]

theorem ezRightPart_prepend {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (a : C.Obj) (b b' : D.Obj) {z₁ : (barTailInternal L₁ a).V} {f : (D.Hom b' b).V}
    (v : (barTailInternal L₂ b').V) {hz₁ qz₁ hf qf : ℤ}
    (hz₁_mem : z₁ ∈ (barTailInternal L₁ a).deg hz₁ qz₁)
    (hf_mem : f ∈ (D.Hom b' b).deg hf qf) :
    ezRightPart L₁ L₂ a b z₁ (tailPrepend L₂ b b' f v) =
      (Int.negOnePow (hz₁ * (hf - 1)) : ℤ) •
        tailPrepend (L₁.boxtimes L₂) (a, b) (a, b') (C.id a ⊗ₜ[k] f)
          (ezTotal L₁ L₂ a b' z₁ v) := by
  let lhsZ : (barTailInternal L₁ a).V →ₗ[k] (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
    (ezRightPart L₁ L₂ a b).flip (tailPrepend L₂ b b' f v)
  let rhsZ : (barTailInternal L₁ a).V →ₗ[k] (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
    ((Int.negOnePow (hz₁ * (hf - 1)) : ℤ) : k) •
      (tailPrepend (L₁.boxtimes L₂) (a, b) (a, b') (C.id a ⊗ₜ[k] f) ∘ₗ
        (ezTotal L₁ L₂ a b').flip v)
  suffices hmem : z₁ ∈ LinearMap.eqLocus lhsZ rhsZ by
    exact hmem.trans (Int.cast_smul_eq_zsmul k _ _)
  refine (GComplex.sum_deg_le (A := fun r => barT L₁ r a) (h := hz₁) (q := qz₁)
    (S := LinearMap.eqLocus lhsZ rhsZ) fun r t₁ ht₁ => ?_) hz₁_mem
  change ezRightPart L₁ L₂ a b (barTailIncl L₁ a r t₁) (tailPrepend L₂ b b' f v) =
    (((Int.negOnePow (hz₁ * (hf - 1)) : ℤ) : k) •
      tailPrepend (L₁.boxtimes L₂) (a, b) (a, b') (C.id a ⊗ₜ[k] f)
        (ezTotal L₁ L₂ a b' (barTailIncl L₁ a r t₁) v))
  rw [Int.cast_smul_eq_zsmul]
  let lhsV : (barTailInternal L₂ b').V →ₗ[k] (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
    ezRightPart L₁ L₂ a b (barTailIncl L₁ a r t₁) ∘ₗ tailPrepend L₂ b b' f
  let rhsV : (barTailInternal L₂ b').V →ₗ[k] (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
    ((Int.negOnePow (hz₁ * (hf - 1)) : ℤ) : k) •
      (tailPrepend (L₁.boxtimes L₂) (a, b) (a, b') (C.id a ⊗ₜ[k] f) ∘ₗ
        ezTotal L₁ L₂ a b' (barTailIncl L₁ a r t₁))
  have hv_eq : lhsV v = rhsV v := by
    refine LinearMap.congr_fun (GComplex.sum_ext (A := fun s => barT L₂ s b')
      (f := lhsV) (g := rhsV) fun s t₂ => ?_) v
    change ezRightPart L₁ L₂ a b (barTailIncl L₁ a r t₁)
        (tailPrepend L₂ b b' f (barTailIncl L₂ b' s t₂)) =
      (((Int.negOnePow (hz₁ * (hf - 1)) : ℤ) : k) •
        tailPrepend (L₁.boxtimes L₂) (a, b) (a, b') (C.id a ⊗ₜ[k] f)
          (ezTotal L₁ L₂ a b' (barTailIncl L₁ a r t₁) (barTailIncl L₂ b' s t₂)))
    rw [tailPrepend_incl, ezTotal_incl, Int.cast_smul_eq_zsmul]
    rw [ezRightPart, tailLift₂_incl]
    exact ezStepR_tmul L₁ L₂ r s a b b' (fun b'' => ezInternalHom L₁ L₂ r s a b'')
      t₂ ht₁ hf_mem
  exact hv_eq.trans (Int.cast_smul_eq_zsmul k _ _)

/-- Master decomposition: `ezTotal = ezZeroPart + ezLeftPart + ezRightPart` in every length. -/
theorem ezTotal_eq_parts {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (a : C.Obj) (b : D.Obj) :
    ezTotal L₁ L₂ a b = ezZeroPart L₁ L₂ a b + ezLeftPart L₁ L₂ a b + ezRightPart L₁ L₂ a b := by
  refine GComplex.sum_ext (A := fun r => barT L₁ r a) fun r t₁ =>
    GComplex.sum_ext (A := fun s => barT L₂ s b) fun s t₂ => ?_
  change ezTotal L₁ L₂ a b (barTailIncl L₁ a r t₁) (barTailIncl L₂ b s t₂) =
    ezZeroPart L₁ L₂ a b (barTailIncl L₁ a r t₁) (barTailIncl L₂ b s t₂) +
      ezLeftPart L₁ L₂ a b (barTailIncl L₁ a r t₁) (barTailIncl L₂ b s t₂) +
      ezRightPart L₁ L₂ a b (barTailIncl L₁ a r t₁) (barTailIncl L₂ b s t₂)
  rw [ezTotal_incl, ezZeroPart_incl]
  rw [ezLeftPart, ezRightPart, tailLift₂_incl, tailLift₂_incl]
  cases r <;> cases s <;> simp [ezInternalHom, GComplex.Hom.add] <;> rfl

theorem ezTotal_apply_parts {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (a : C.Obj) (b : D.Obj) (z₁ : (barTailInternal L₁ a).V) (z₂ : (barTailInternal L₂ b).V) :
    ezTotal L₁ L₂ a b z₁ z₂ =
      ezZeroPart L₁ L₂ a b z₁ z₂ + ezLeftPart L₁ L₂ a b z₁ z₂ + ezRightPart L₁ L₂ a b z₁ z₂ :=
  LinearMap.congr_fun (LinearMap.congr_fun (ezTotal_eq_parts L₁ L₂ a b) z₁) z₂

end ExoticS4.DGCat
