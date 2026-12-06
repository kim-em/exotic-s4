/-
Eilenberg–Zilber shuffle on bar tails
Blueprint-F 5.3 (K.9); F l.254–266, 427–438; X l.253–258.
-/
module

public import ExoticS4.Lib.Strict.BarShuffleCore

/-! # Eilenberg–Zilber shuffle on bar tails

Proves the bar-face Leibniz rule and packages the shuffle as a bigraded chain map.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.DGCat

open TensorProduct DirectSum

variable {k : Type} [CommRing k]

open BarShuffle

private theorem sgn_inr {C D : DGCat k} (a' a : C.Obj) (b : D.Obj) (g : (C.Hom a' a).V) :
    ((C.tensor D).Hom (a', b) (a, b)).sgn (g ⊗ₜ[k] D.id b) =
      (C.Hom a' a).sgn g ⊗ₜ[k] D.id b :=
  ((inrIdHom C D a' a b).sgn_apply g).symm

private theorem sgn_inl {C D : DGCat k} (a : C.Obj) (b' b : D.Obj) (f : (D.Hom b' b).V) :
    ((C.tensor D).Hom (a, b') (a, b)).sgn (C.id a ⊗ₜ[k] f) =
      C.id a ⊗ₜ[k] (D.Hom b' b).sgn f :=
  ((inlIdHom C D a b' b).sgn_apply f).symm

theorem tailMulAct_inr_ez {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (a a' : C.Obj) (b : D.Obj) (g : (C.Hom a' a).V) (u : (barTailInternal L₁ a').V)
    (z₂ : (barTailInternal L₂ b).V) :
    tailMulAct (L₁.boxtimes L₂) (a, b) (a', b) (g ⊗ₜ[k] D.id b)
        (ezZeroPart L₁ L₂ a' b u z₂ + ezLeftPart L₁ L₂ a' b u z₂) =
      ezZeroPart L₁ L₂ a b (tailMulAct L₁ a a' g u) z₂ +
        ezLeftPart L₁ L₂ a b (tailMulAct L₁ a a' g u) z₂ := by
  let lhsM : (barTailInternal L₁ a').V →ₗ[k] (barTailInternal L₂ b).V →ₗ[k]
      (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
    LinearMap.compr₂ (ezZeroPart L₁ L₂ a' b + ezLeftPart L₁ L₂ a' b)
      (tailMulAct (L₁.boxtimes L₂) (a, b) (a', b) (g ⊗ₜ[k] D.id b))
  let rhsM : (barTailInternal L₁ a').V →ₗ[k] (barTailInternal L₂ b).V →ₗ[k]
      (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
    (ezZeroPart L₁ L₂ a b + ezLeftPart L₁ L₂ a b) ∘ₗ tailMulAct L₁ a a' g
  suffices h : lhsM = rhsM from LinearMap.congr_fun (LinearMap.congr_fun h u) z₂
  refine GComplex.sum_ext fun r t₁ => GComplex.sum_ext fun s t₂ => ?_
  change tailMulAct (L₁.boxtimes L₂) (a, b) (a', b) (g ⊗ₜ[k] D.id b)
      (ezZeroPart L₁ L₂ a' b (barTailIncl L₁ a' r t₁) (barTailIncl L₂ b s t₂) +
        ezLeftPart L₁ L₂ a' b (barTailIncl L₁ a' r t₁) (barTailIncl L₂ b s t₂)) =
    ezZeroPart L₁ L₂ a b (tailMulAct L₁ a a' g (barTailIncl L₁ a' r t₁)) (barTailIncl L₂ b s t₂) +
      ezLeftPart L₁ L₂ a b (tailMulAct L₁ a a' g (barTailIncl L₁ a' r t₁)) (barTailIncl L₂ b s t₂)
  rcases r with _ | r
  · rw [ezLeftPart_incl_zero, add_zero, tailMulAct_incl_zero, ezLeftPart_incl_zero, add_zero,
      ezZeroPart_incl, ezZeroPart_incl]
    rcases s with _ | s
    · rw [tailMulAct_incl_zero]
      refine congrArg (barTailIncl (L₁.boxtimes L₂) (a, b) 0) ?_
      have hact : (boxtimesActHom L₁ L₂ (a', b) (a, b)).f ∘ₗ
          TensorProduct.mk k _ _ (g ⊗ₜ[k] D.id b) =
          TensorProduct.map (L₁.act a' a).f LinearMap.id ∘ₗ
          TensorProduct.map (TensorProduct.mk k _ _ g) LinearMap.id := by
        refine GComplex.tensor_hom_ext (L₁.obj a') (L₂.obj b) fun hx qx hy qy x y hx_mem _ => ?_
        change (boxtimesActHom L₁ L₂ (a', b) (a, b)).f ((g ⊗ₜ[k] D.id b) ⊗ₜ[k] (x ⊗ₜ[k] y)) =
          (L₁.act a' a).f (g ⊗ₜ[k] x) ⊗ₜ[k] y
        refine (boxtimesActHom_tmul L₁ L₂ (a', b) (a, b) g y (D.id_deg b) hx_mem).trans ?_
        simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, L₂.id_act]
      exact LinearMap.congr_fun hact (t₁ ⊗ₜ[k] t₂)
    · exact map_zero _
  · let fMap : (barT L₁ (r + 1) a').V →ₗ[k] (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
      tailMulAct (L₁.boxtimes L₂) (a, b) (a', b) (g ⊗ₜ[k] D.id b) ∘ₗ
        ((ezZeroPart L₁ L₂ a' b + ezLeftPart L₁ L₂ a' b).flip (barTailIncl L₂ b s t₂)) ∘ₗ
        barTailIncl L₁ a' (r + 1)
    let gMap : (barT L₁ (r + 1) a').V →ₗ[k] (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
      ((ezZeroPart L₁ L₂ a b + ezLeftPart L₁ L₂ a b).flip (barTailIncl L₂ b s t₂)) ∘ₗ
        tailMulAct L₁ a a' g ∘ₗ barTailIncl L₁ a' (r + 1)
    refine LinearMap.congr_fun (barStep_ext (f := fMap) (g := gMap) fun a'' g' u' => ?_) t₁
    change tailMulAct (L₁.boxtimes L₂) (a, b) (a', b) (g ⊗ₜ[k] D.id b)
        (ezZeroPart L₁ L₂ a' b (barTailIncl L₁ a' (r + 1) (barGen C (barT L₁ r) a' a'' g' u'))
            (barTailIncl L₂ b s t₂) +
          ezLeftPart L₁ L₂ a' b (barTailIncl L₁ a' (r + 1) (barGen C (barT L₁ r) a' a'' g' u'))
            (barTailIncl L₂ b s t₂)) =
      ezZeroPart L₁ L₂ a b
          (tailMulAct L₁ a a' g (barTailIncl L₁ a' (r + 1) (barGen C (barT L₁ r) a' a'' g' u')))
          (barTailIncl L₂ b s t₂) +
        ezLeftPart L₁ L₂ a b
          (tailMulAct L₁ a a' g (barTailIncl L₁ a' (r + 1) (barGen C (barT L₁ r) a' a'' g' u')))
          (barTailIncl L₂ b s t₂)
    rw [ezZeroPart_left_succ, zero_add, ← tailPrepend_incl, ezLeftPart_prepend, tailMulAct_prepend,
      tailMulAct_prepend, ezZeroPart_prepend_left, zero_add, ezLeftPart_prepend]
    refine congrArg (fun w => tailPrepend (L₁.boxtimes L₂) (a, b) (a'', b) w _) ?_
    rw [sgn_inr]
    exact ((inrFunctor C D b).map_comp a'' a' a g' ((C.Hom a' a).sgn g)).symm

theorem tailMulAct_inl_ez {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (a : C.Obj) (b b' : D.Obj) {z₁ : (barTailInternal L₁ a).V} {f : (D.Hom b' b).V}
    (v : (barTailInternal L₂ b').V) {hz₁ qz₁ hf qf : ℤ}
    (hz₁_mem : z₁ ∈ (barTailInternal L₁ a).deg hz₁ qz₁)
    (hf_mem : f ∈ (D.Hom b' b).deg hf qf) :
    (Int.negOnePow (hz₁ * (hf - 1)) : ℤ) •
      tailMulAct (L₁.boxtimes L₂) (a, b) (a, b') (C.id a ⊗ₜ[k] f)
        (ezZeroPart L₁ L₂ a b' z₁ v + ezRightPart L₁ L₂ a b' z₁ v) =
      ezZeroPart L₁ L₂ a b ((barTailInternal L₁ a).sgn z₁) (tailMulAct L₂ b b' f v) +
        ezRightPart L₁ L₂ a b ((barTailInternal L₁ a).sgn z₁) (tailMulAct L₂ b b' f v) := by
  let lhsV : (barTailInternal L₂ b').V →ₗ[k] (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
    ((Int.negOnePow (hz₁ * (hf - 1)) : ℤ) : k) •
      (tailMulAct (L₁.boxtimes L₂) (a, b) (a, b') (C.id a ⊗ₜ[k] f) ∘ₗ
        (ezZeroPart L₁ L₂ a b' z₁ + ezRightPart L₁ L₂ a b' z₁))
  let rhsV : (barTailInternal L₂ b').V →ₗ[k] (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
    (ezZeroPart L₁ L₂ a b ((barTailInternal L₁ a).sgn z₁) +
      ezRightPart L₁ L₂ a b ((barTailInternal L₁ a).sgn z₁)) ∘ₗ tailMulAct L₂ b b' f
  suffices hv : lhsV v = rhsV v by
    exact (Int.cast_smul_eq_zsmul k _ _).symm.trans hv
  refine LinearMap.congr_fun (GComplex.sum_ext fun s t₂ => ?_) v
  rcases s with _ | s
  · change (((Int.negOnePow (hz₁ * (hf - 1)) : ℤ) : k) •
        tailMulAct (L₁.boxtimes L₂) (a, b) (a, b') (C.id a ⊗ₜ[k] f)
          (ezZeroPart L₁ L₂ a b' z₁ (barTailIncl L₂ b' 0 t₂) +
            ezRightPart L₁ L₂ a b' z₁ (barTailIncl L₂ b' 0 t₂))) =
      ezZeroPart L₁ L₂ a b ((barTailInternal L₁ a).sgn z₁)
          (tailMulAct L₂ b b' f (barTailIncl L₂ b' 0 t₂)) +
        ezRightPart L₁ L₂ a b ((barTailInternal L₁ a).sgn z₁)
          (tailMulAct L₂ b b' f (barTailIncl L₂ b' 0 t₂))
    rw [ezRightPart_incl_zero, add_zero, tailMulAct_incl_zero, ezRightPart_incl_zero, add_zero,
      Int.cast_smul_eq_zsmul]
    let zLhs : (barTailInternal L₁ a).V →ₗ[k] (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
      ((Int.negOnePow (hz₁ * (hf - 1)) : ℤ) : k) •
        (tailMulAct (L₁.boxtimes L₂) (a, b) (a, b') (C.id a ⊗ₜ[k] f) ∘ₗ
          (ezZeroPart L₁ L₂ a b').flip (barTailIncl L₂ b' 0 t₂))
    let zRhs : (barTailInternal L₁ a).V →ₗ[k] (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
      (ezZeroPart L₁ L₂ a b).flip (barTailIncl L₂ b 0 (L₂.actL b' b f t₂)) ∘ₗ
        (barTailInternal L₁ a).sgn
    have hz : z₁ ∈ LinearMap.eqLocus zLhs zRhs := by
      refine (GComplex.sum_deg_le (A := fun r => barT L₁ r a) (h := hz₁) (q := qz₁)
        (S := LinearMap.eqLocus zLhs zRhs) fun r t₁ ht₁ => ?_) hz₁_mem
      change (((Int.negOnePow (hz₁ * (hf - 1)) : ℤ) : k) •
          tailMulAct (L₁.boxtimes L₂) (a, b) (a, b') (C.id a ⊗ₜ[k] f)
            (ezZeroPart L₁ L₂ a b' (barTailIncl L₁ a r t₁) (barTailIncl L₂ b' 0 t₂))) =
        ezZeroPart L₁ L₂ a b ((barTailInternal L₁ a).sgn (barTailIncl L₁ a r t₁))
          (barTailIncl L₂ b 0 (L₂.actL b' b f t₂))
      rw [Int.cast_smul_eq_zsmul, GComplex.sum_sgn_incl, ezZeroPart_incl, ezZeroPart_incl]
      rcases r with _ | r
      · change _ = barTailIncl (L₁.boxtimes L₂) (a, b) 0
            ((L₁.obj a).sgn t₁ ⊗ₜ[k] L₂.actL b' b f t₂)
        rw [tailMulAct_incl_zero, (L₁.obj a).sgn_deg hz₁ qz₁ t₁ ht₁, zsmul_tmul'', map_zsmul]
        change (Int.negOnePow (hz₁ * (hf - 1)) : ℤ) •
            barTailIncl (L₁.boxtimes L₂) (a, b) 0
              ((boxtimesActHom L₁ L₂ (a, b') (a, b)).f ((C.id a ⊗ₜ[k] f) ⊗ₜ[k] (t₁ ⊗ₜ[k] t₂))) = _
        rw [boxtimesActHom_tmul L₁ L₂ (a, b') (a, b) (C.id a) t₂ hf_mem ht₁, L₁.id_act,
          map_zsmul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
        exact congrArg (· • _) (negOnePow_congr_even'
          (hz₁ * (hf - 1) + hf * hz₁) hz₁ (hz₁ * (hf - 1)) (by ring))
      · rw [map_zero, smul_zero]
    exact (Int.cast_smul_eq_zsmul k _ _).symm.trans hz
  · let fMap : (barT L₂ (s + 1) b').V →ₗ[k] (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
      lhsV ∘ₗ barTailIncl L₂ b' (s + 1)
    let gMap : (barT L₂ (s + 1) b').V →ₗ[k] (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
      rhsV ∘ₗ barTailIncl L₂ b' (s + 1)
    refine LinearMap.congr_fun
      ((barT L₂ (s + 1) b').hom_ext (f := fMap) (g := gMap) fun hs qs t₂' ht₂' => ?_) t₂
    refine (barStep_deg_le (W := barT L₂ s) (c := b') (h := hs) (q := qs)
      (S := LinearMap.eqLocus fMap gMap) fun b'' hf'_shift qf' f' v' hf' _ => ?_) ht₂'
    change (((Int.negOnePow (hz₁ * (hf - 1)) : ℤ) : k) •
        tailMulAct (L₁.boxtimes L₂) (a, b) (a, b') (C.id a ⊗ₜ[k] f)
          (ezZeroPart L₁ L₂ a b' z₁
              (barTailIncl L₂ b' (s + 1) (barGen D (barT L₂ s) b' b'' f' v')) +
            ezRightPart L₁ L₂ a b' z₁
              (barTailIncl L₂ b' (s + 1) (barGen D (barT L₂ s) b' b'' f' v')))) =
      ezZeroPart L₁ L₂ a b ((barTailInternal L₁ a).sgn z₁)
          (tailMulAct L₂ b b' f (barTailIncl L₂ b' (s + 1) (barGen D (barT L₂ s) b' b'' f' v'))) +
        ezRightPart L₁ L₂ a b ((barTailInternal L₁ a).sgn z₁)
          (tailMulAct L₂ b b' f (barTailIncl L₂ b' (s + 1) (barGen D (barT L₂ s) b' b'' f' v')))
    rw [Int.cast_smul_eq_zsmul, ezZeroPart_right_succ, zero_add, ← tailPrepend_incl,
      ezRightPart_prepend L₁ L₂ a b' b'' _ hz₁_mem hf', map_zsmul, tailMulAct_prepend,
      tailMulAct_prepend, ezZeroPart_prepend_right, zero_add]
    have hcomp_deg : D.compL b'' b' b ((D.Hom b' b).sgn f) f' ∈
        (D.Hom b'' b).deg (hf + (hf'_shift + 1)) (qf + qf') :=
      D.compL_mem b'' b' b ((D.Hom b' b).sgn_mem hf_mem) hf' rfl rfl
    rw [(barTailInternal L₁ a).sgn_deg hz₁ qz₁ z₁ hz₁_mem, map_zsmul, LinearMap.smul_apply,
      ezRightPart_prepend L₁ L₂ a b b'' _ hz₁_mem hcomp_deg, smul_smul, smul_smul,
      ← Units.val_mul, ← Int.negOnePow_add, ← Units.val_mul, ← Int.negOnePow_add]
    have hcomp_id : (C.tensor D).compL (a, b'') (a, b') (a, b)
        (((C.tensor D).Hom (a, b') (a, b)).sgn (C.id a ⊗ₜ[k] f)) (C.id a ⊗ₜ[k] f') =
        C.id a ⊗ₜ[k] D.compL b'' b' b ((D.Hom b' b).sgn f) f' := by
      rw [sgn_inl]
      exact ((inlFunctor C D a).map_comp b'' b' b f' ((D.Hom b' b).sgn f)).symm
    rw [hcomp_id]
    exact congrArg (· • _) (negOnePow_congr_even'
      (hz₁ * (hf - 1) + hz₁ * (hf'_shift + 1 - 1))
      (hz₁ + hz₁ * (hf + (hf'_shift + 1) - 1)) (-hz₁) (by ring))

/-- Diagonal composition faces from `ezLeftPart` and `ezRightPart` cancel. -/
theorem ez_diag_cancel {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (a a' : C.Obj) (b b' : D.Obj) {g : (C.Hom a' a).V} {u : (barTailInternal L₁ a').V}
    {f : (D.Hom b' b).V} (v : (barTailInternal L₂ b').V)
    {hg qg hu qu hf qf : ℤ}
    (hg_mem : g ∈ (C.Hom a' a).deg hg qg)
    (hu_mem : u ∈ (barTailInternal L₁ a').deg hu qu)
    (hf_mem : f ∈ (D.Hom b' b).deg hf qf) :
    tailMulAct (L₁.boxtimes L₂) (a, b) (a', b) (g ⊗ₜ[k] D.id b)
        (ezRightPart L₁ L₂ a' b u (tailPrepend L₂ b b' f v)) +
      (Int.negOnePow ((hg - 1 + hu) * (hf - 1)) : ℤ) •
        tailMulAct (L₁.boxtimes L₂) (a, b) (a, b') (C.id a ⊗ₜ[k] f)
          (ezLeftPart L₁ L₂ a b' (tailPrepend L₁ a a' g u) v) = 0 := by
  rw [ezRightPart_prepend L₁ L₂ a' b b' v hu_mem hf_mem, map_zsmul, tailMulAct_prepend,
    ezLeftPart_prepend, tailMulAct_prepend]
  have hsgn₁ : ((C.tensor D).Hom (a', b) (a, b)).sgn (g ⊗ₜ[k] D.id b) =
      (Int.negOnePow hg : ℤ) • (g ⊗ₜ[k] D.id b) := by
    rw [sgn_inr, (C.Hom a' a).sgn_deg hg qg g hg_mem, zsmul_tmul'']
  have hsgn₂ : ((C.tensor D).Hom (a, b') (a, b)).sgn (C.id a ⊗ₜ[k] f) =
      (Int.negOnePow hf : ℤ) • (C.id a ⊗ₜ[k] f) := by
    rw [sgn_inl, (D.Hom b' b).sgn_deg hf qf f hf_mem, tmul_zsmul'']
  have hc₁ : (C.tensor D).compL (a', b') (a', b) (a, b)
      (((C.tensor D).Hom (a', b) (a, b)).sgn (g ⊗ₜ[k] D.id b)) (C.id a' ⊗ₜ[k] f) =
      (Int.negOnePow hg : ℤ) • (g ⊗ₜ[k] f) := by
    rw [hsgn₁, map_zsmul, LinearMap.smul_apply]
    refine congrArg ((Int.negOnePow hg : ℤ) • ·) ?_
    refine (tensorCompHom_tmul C D (a', b') (a', b) (a, b) g f (D.id_deg b) (C.id_deg a')).trans ?_
    simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, C.comp_id, D.id_comp]
  have hc₂ : (C.tensor D).compL (a', b') (a, b') (a, b)
      (((C.tensor D).Hom (a, b') (a, b)).sgn (C.id a ⊗ₜ[k] f)) (g ⊗ₜ[k] D.id b') =
      (Int.negOnePow (hf + hf * hg) : ℤ) • (g ⊗ₜ[k] f) := by
    rw [hsgn₂, map_zsmul, LinearMap.smul_apply]
    have hc := tensorCompHom_tmul C D (a', b') (a, b') (a, b) (C.id a) (D.id b')
      hf_mem hg_mem
    rw [C.id_comp, D.comp_id] at hc
    change (Int.negOnePow hf : ℤ) • (tensorCompHom C D (a', b') (a, b') (a, b)).f
      ((C.id a ⊗ₜ[k] f) ⊗ₜ[k] (g ⊗ₜ[k] D.id b')) = _
    rw [hc, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  rw [hc₁, hc₂, map_zsmul, LinearMap.smul_apply, map_zsmul, LinearMap.smul_apply,
    smul_smul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
    ← Units.val_mul, ← Int.negOnePow_add]
  have hodd := negOnePow_congr_odd'
    ((hg - 1 + hu) * (hf - 1) + (hf + hf * hg))
    (hu * (hf - 1) + hg) (hg * hf - hg) (by ring)
  rw [hodd, neg_smul, add_neg_cancel]

/-- Bar-face step on `ezLeftPart`, uniform in `s`. -/
theorem barTailFace_ezLeftPart {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (r s : ℕ) (a a' : C.Obj) (b : D.Obj) (g : (C.Hom a' a).V)
    (u : (barT L₁ r a').V) (t₂ : (barT L₂ s b).V)
    (ih : barTailFace (L₁.boxtimes L₂) (a', b)
        (ezTotal L₁ L₂ a' b (barTailIncl L₁ a' r u) (barTailIncl L₂ b s t₂)) =
      ezTotal L₁ L₂ a' b (barTailFace L₁ a' (barTailIncl L₁ a' r u)) (barTailIncl L₂ b s t₂) +
        ezTotal L₁ L₂ a' b ((barTailInternal L₁ a').sgn (barTailIncl L₁ a' r u))
          (barTailFace L₂ b (barTailIncl L₂ b s t₂))) :
    barTailFace (L₁.boxtimes L₂) (a, b)
        (ezLeftPart L₁ L₂ a b (tailPrepend L₁ a a' g (barTailIncl L₁ a' r u))
          (barTailIncl L₂ b s t₂)) =
      ezZeroPart L₁ L₂ a b (barTailFace L₁ a (tailPrepend L₁ a a' g (barTailIncl L₁ a' r u)))
          (barTailIncl L₂ b s t₂) +
        ezLeftPart L₁ L₂ a b (barTailFace L₁ a (tailPrepend L₁ a a' g (barTailIncl L₁ a' r u)))
          (barTailIncl L₂ b s t₂) +
        ezLeftPart L₁ L₂ a b
          ((barTailInternal L₁ a).sgn (tailPrepend L₁ a a' g (barTailIncl L₁ a' r u)))
          (barTailFace L₂ b (barTailIncl L₂ b s t₂)) +
        tailMulAct (L₁.boxtimes L₂) (a, b) (a', b) (g ⊗ₜ[k] D.id b)
          (ezRightPart L₁ L₂ a' b (barTailIncl L₁ a' r u) (barTailIncl L₂ b s t₂)) := by
  let u' := barTailIncl L₁ a' r u
  let z₂ := barTailIncl L₂ b s t₂
  rw [ezLeftPart_prepend, barTailFace_prepend, ih,
    ezTotal_apply_parts L₁ L₂ a' b u' z₂, map_add,
    tailMulAct_inr_ez L₁ L₂ a a' b g u' z₂,
    sgn_inr, map_add,
    ← ezLeftPart_prepend, ← ezLeftPart_prepend,
    barTailFace_prepend L₁ a a' g u', map_sub, LinearMap.sub_apply,
    ezZeroPart_prepend_left, sub_zero,
    map_sub, LinearMap.sub_apply, tailPrepend_sgn, map_neg, LinearMap.neg_apply]
  abel

/-- Bar-face step on `ezRightPart`, uniform in `r`. -/
theorem barTailFace_ezRightPart {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (r s : ℕ) (a : C.Obj) (b b' : D.Obj) {t₁ : (barT L₁ r a).V} {f : (D.Hom b' b).V}
    (v : (barT L₂ s b').V) {ht₁ qt₁ hf qf : ℤ}
    (ht₁_mem : t₁ ∈ (barT L₁ r a).deg ht₁ qt₁)
    (hf_mem : f ∈ (D.Hom b' b).deg hf qf)
    (ih : barTailFace (L₁.boxtimes L₂) (a, b')
        (ezTotal L₁ L₂ a b' (barTailIncl L₁ a r t₁) (barTailIncl L₂ b' s v)) =
      ezTotal L₁ L₂ a b' (barTailFace L₁ a (barTailIncl L₁ a r t₁)) (barTailIncl L₂ b' s v) +
        ezTotal L₁ L₂ a b' ((barTailInternal L₁ a).sgn (barTailIncl L₁ a r t₁))
          (barTailFace L₂ b' (barTailIncl L₂ b' s v))) :
    barTailFace (L₁.boxtimes L₂) (a, b)
        (ezRightPart L₁ L₂ a b (barTailIncl L₁ a r t₁)
          (tailPrepend L₂ b b' f (barTailIncl L₂ b' s v))) =
      ezRightPart L₁ L₂ a b (barTailFace L₁ a (barTailIncl L₁ a r t₁))
          (tailPrepend L₂ b b' f (barTailIncl L₂ b' s v)) +
        ezZeroPart L₁ L₂ a b ((barTailInternal L₁ a).sgn (barTailIncl L₁ a r t₁))
          (barTailFace L₂ b (tailPrepend L₂ b b' f (barTailIncl L₂ b' s v))) +
        ezRightPart L₁ L₂ a b ((barTailInternal L₁ a).sgn (barTailIncl L₁ a r t₁))
          (barTailFace L₂ b (tailPrepend L₂ b b' f (barTailIncl L₂ b' s v))) +
        (Int.negOnePow (ht₁ * (hf - 1)) : ℤ) •
          tailMulAct (L₁.boxtimes L₂) (a, b) (a, b') (C.id a ⊗ₜ[k] f)
            (ezLeftPart L₁ L₂ a b' (barTailIncl L₁ a r t₁) (barTailIncl L₂ b' s v)) := by
  let z₁ := barTailIncl L₁ a r t₁
  let v' := barTailIncl L₂ b' s v
  have hz₁_mem : z₁ ∈ (barTailInternal L₁ a).deg ht₁ qt₁ :=
    GComplex.sumIncl_mem (fun m => barT L₁ m a) r ht₁_mem
  have hface_mem : barTailFace L₁ a z₁ ∈ (barTailInternal L₁ a).deg (ht₁ + 1) qt₁ :=
    barTailFace_mem L₁ a hz₁_mem
  have hsgn_mem : (barTailInternal L₁ a).sgn z₁ ∈ (barTailInternal L₁ a).deg ht₁ qt₁ :=
    (barTailInternal L₁ a).sgn_mem hz₁_mem
  have hf_sgn : (D.Hom b' b).sgn f ∈ (D.Hom b' b).deg hf qf :=
    (D.Hom b' b).sgn_mem hf_mem
  rw [ezRightPart_prepend L₁ L₂ a b b' v' hz₁_mem hf_mem, map_zsmul, barTailFace_prepend,
    ih, ezTotal_apply_parts L₁ L₂ a b' z₁ v',
    show ezZeroPart L₁ L₂ a b' z₁ v' + ezLeftPart L₁ L₂ a b' z₁ v' + ezRightPart L₁ L₂ a b' z₁ v' =
      (ezZeroPart L₁ L₂ a b' z₁ v' + ezRightPart L₁ L₂ a b' z₁ v') + ezLeftPart L₁ L₂ a b' z₁ v'
      by abel,
    map_add, smul_sub, smul_add, tailMulAct_inl_ez L₁ L₂ a b b' v' hz₁_mem hf_mem,
    sgn_inl, map_add, smul_add]
  have hF₁ : -((Int.negOnePow (ht₁ * (hf - 1)) : ℤ) •
      tailPrepend (L₁.boxtimes L₂) (a, b) (a, b') (C.id a ⊗ₜ[k] (D.Hom b' b).sgn f)
        (ezTotal L₁ L₂ a b' (barTailFace L₁ a z₁) v')) =
      ezRightPart L₁ L₂ a b (barTailFace L₁ a z₁) (tailPrepend L₂ b b' f v') := by
    rw [ezRightPart_prepend L₁ L₂ a b b' v' hface_mem hf_mem,
      (D.Hom b' b).sgn_deg hf qf f hf_mem, tmul_zsmul'', map_zsmul, LinearMap.smul_apply,
      smul_smul, ← Units.val_mul, ← Int.negOnePow_add, ← neg_smul]
    refine congrArg (· • _) ?_
    exact (congrArg Neg.neg
      (negOnePow_congr_odd' (ht₁ * (hf - 1) + hf) ((ht₁ + 1) * (hf - 1)) 0 (by ring))).trans
      (neg_neg _)
  have hF₂ : (Int.negOnePow (ht₁ * (hf - 1)) : ℤ) •
      tailPrepend (L₁.boxtimes L₂) (a, b) (a, b') (C.id a ⊗ₜ[k] (D.Hom b' b).sgn f)
        (ezTotal L₁ L₂ a b' ((barTailInternal L₁ a).sgn z₁) (barTailFace L₂ b' v')) =
      ezRightPart L₁ L₂ a b ((barTailInternal L₁ a).sgn z₁)
        (tailPrepend L₂ b b' ((D.Hom b' b).sgn f) (barTailFace L₂ b' v')) :=
    (ezRightPart_prepend L₁ L₂ a b b' (barTailFace L₂ b' v') hsgn_mem hf_sgn).symm
  rw [barTailFace_prepend L₂ b b' f v', map_sub, ezZeroPart_prepend_right, sub_zero, map_sub]
  dsimp only [z₁, v'] at hF₁ hF₂ ⊢
  simp only [sub_eq_add_neg, neg_add_rev] at hF₁ hF₂ ⊢
  rw [hF₁, hF₂]
  abel

set_option maxHeartbeats 850000 in
-- The induction expands both coordinate shuffles on pairs of homogeneous bar generators.
/-- Noncyclic bar faces satisfy the Leibniz rule across `ezInternalHom`. -/
theorem ezInternal_face {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule) :
    ∀ (n : ℕ) {r s : ℕ}, r + s = n → ∀ (a : C.Obj) (b : D.Obj)
      (t₁ : (barT L₁ r a).V) (t₂ : (barT L₂ s b).V),
      barTailFace (L₁.boxtimes L₂) (a, b) ((ezInternalHom L₁ L₂ r s a b).f (t₁ ⊗ₜ[k] t₂)) =
        ezTotal L₁ L₂ a b (barTailFace L₁ a (barTailIncl L₁ a r t₁)) (barTailIncl L₂ b s t₂) +
          ezTotal L₁ L₂ a b ((barTailInternal L₁ a).sgn (barTailIncl L₁ a r t₁))
            (barTailFace L₂ b (barTailIncl L₂ b s t₂))
  | 0, r, s, hrs, a, b, t₁, t₂ => by
    obtain ⟨rfl, rfl⟩ : r = 0 ∧ s = 0 := by omega
    rw [ezInternalHom]
    change barTailFace (L₁.boxtimes L₂) (a, b)
        (barTailIncl (L₁.boxtimes L₂) (a, b) 0 (t₁ ⊗ₜ[k] t₂)) = _
    rw [barTailFace_incl_zero, barTailFace_incl_zero, barTailFace_incl_zero,
      map_zero, LinearMap.zero_apply, map_zero, add_zero]
  | n + 1, r, s, hrs, a, b, t₁, t₂ => by
    have ih_tot : ∀ {r' s' : ℕ}, r' + s' = n → ∀ (a₁ : C.Obj) (b₁ : D.Obj)
        (u₁ : (barT L₁ r' a₁).V) (u₂ : (barT L₂ s' b₁).V),
        barTailFace (L₁.boxtimes L₂) (a₁, b₁)
          (ezTotal L₁ L₂ a₁ b₁ (barTailIncl L₁ a₁ r' u₁) (barTailIncl L₂ b₁ s' u₂)) =
        ezTotal L₁ L₂ a₁ b₁ (barTailFace L₁ a₁ (barTailIncl L₁ a₁ r' u₁))
            (barTailIncl L₂ b₁ s' u₂) +
          ezTotal L₁ L₂ a₁ b₁ ((barTailInternal L₁ a₁).sgn (barTailIncl L₁ a₁ r' u₁))
            (barTailFace L₂ b₁ (barTailIncl L₂ b₁ s' u₂)) := by
      intro r' s' h' a₁ b₁ u₁ u₂
      rw [ezTotal_incl]
      exact ezInternal_face L₁ L₂ n h' a₁ b₁ u₁ u₂
    let lhsMap : ((barT L₁ r a).tensor (barT L₂ s b)).V →ₗ[k]
        (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
      barTailFace (L₁.boxtimes L₂) (a, b) ∘ₗ (ezInternalHom L₁ L₂ r s a b).f
    let rhsMap : ((barT L₁ r a).tensor (barT L₂ s b)).V →ₗ[k]
        (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
      TensorProduct.lift (ezTotal L₁ L₂ a b) ∘ₗ
        (TensorProduct.map (barTailFace L₁ a ∘ₗ barTailIncl L₁ a r) (barTailIncl L₂ b s) +
          TensorProduct.map ((barTailInternal L₁ a).sgn ∘ₗ barTailIncl L₁ a r)
            (barTailFace L₂ b ∘ₗ barTailIncl L₂ b s))
    suffices heq : lhsMap = rhsMap from LinearMap.congr_fun heq (t₁ ⊗ₜ[k] t₂)
    refine GComplex.tensor_hom_ext (barT L₁ r a) (barT L₂ s b)
      fun ht₁ qt₁ ht₂ qt₂ u₁ u₂ hu₁ hu₂ => ?_
    change barTailFace (L₁.boxtimes L₂) (a, b) ((ezInternalHom L₁ L₂ r s a b).f (u₁ ⊗ₜ[k] u₂)) =
      ezTotal L₁ L₂ a b (barTailFace L₁ a (barTailIncl L₁ a r u₁)) (barTailIncl L₂ b s u₂) +
        ezTotal L₁ L₂ a b ((barTailInternal L₁ a).sgn (barTailIncl L₁ a r u₁))
          (barTailFace L₂ b (barTailIncl L₂ b s u₂))
    rw [← ezTotal_incl]
    rcases r with _ | r
    · rcases s with _ | s
      · omega
      · let fMap : (barT L₂ (s + 1) b).V →ₗ[k] (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
          barTailFace (L₁.boxtimes L₂) (a, b) ∘ₗ ezTotal L₁ L₂ a b (barTailIncl L₁ a 0 u₁) ∘ₗ
            barTailIncl L₂ b (s + 1)
        let gMap : (barT L₂ (s + 1) b).V →ₗ[k] (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
          (ezTotal L₁ L₂ a b (barTailFace L₁ a (barTailIncl L₁ a 0 u₁)) ∘ₗ
              barTailIncl L₂ b (s + 1)) +
            (ezTotal L₁ L₂ a b ((barTailInternal L₁ a).sgn (barTailIncl L₁ a 0 u₁)) ∘ₗ
              barTailFace L₂ b ∘ₗ barTailIncl L₂ b (s + 1))
        refine (barStep_deg_le (W := barT L₂ s) (c := b) (h := ht₂) (q := qt₂)
          (S := LinearMap.eqLocus fMap gMap) fun b' hf_s qf f v hf _ => ?_) hu₂
        change barTailFace (L₁.boxtimes L₂) (a, b)
            (ezTotal L₁ L₂ a b (barTailIncl L₁ a 0 u₁)
              (barTailIncl L₂ b (s + 1) (barGen D (barT L₂ s) b b' f v))) =
          ezTotal L₁ L₂ a b (barTailFace L₁ a (barTailIncl L₁ a 0 u₁))
              (barTailIncl L₂ b (s + 1) (barGen D (barT L₂ s) b b' f v)) +
            ezTotal L₁ L₂ a b ((barTailInternal L₁ a).sgn (barTailIncl L₁ a 0 u₁))
              (barTailFace L₂ b (barTailIncl L₂ b (s + 1) (barGen D (barT L₂ s) b b' f v)))
        rw [ezTotal_apply_parts, ezZeroPart_right_succ, ezLeftPart_incl_zero, add_zero, zero_add,
          ← tailPrepend_incl,
          barTailFace_ezRightPart L₁ L₂ 0 s a b b' v hu₁ hf (ih_tot (by omega) a b' u₁ v),
          ezLeftPart_incl_zero, map_zero, smul_zero, add_zero,
          barTailFace_incl_zero, map_zero, LinearMap.zero_apply, zero_add,
          GComplex.sum_sgn_incl]
        simp only [map_zero, LinearMap.zero_apply, zero_add]
        rw [ezTotal_apply_parts, ezLeftPart_incl_zero, add_zero]
    · rcases s with _ | s
      · let fMap : (barT L₁ (r + 1) a).V →ₗ[k] (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
          barTailFace (L₁.boxtimes L₂) (a, b) ∘ₗ
            (ezTotal L₁ L₂ a b).flip (barTailIncl L₂ b 0 u₂) ∘ₗ barTailIncl L₁ a (r + 1)
        let gMap : (barT L₁ (r + 1) a).V →ₗ[k] (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
          ((ezTotal L₁ L₂ a b).flip (barTailIncl L₂ b 0 u₂) ∘ₗ
              barTailFace L₁ a ∘ₗ barTailIncl L₁ a (r + 1)) +
            ((ezTotal L₁ L₂ a b).flip (barTailFace L₂ b (barTailIncl L₂ b 0 u₂)) ∘ₗ
              (barTailInternal L₁ a).sgn ∘ₗ barTailIncl L₁ a (r + 1))
        refine LinearMap.congr_fun (barStep_ext (f := fMap) (g := gMap) fun a' g u => ?_) u₁
        change barTailFace (L₁.boxtimes L₂) (a, b)
            (ezTotal L₁ L₂ a b (barTailIncl L₁ a (r + 1) (barGen C (barT L₁ r) a a' g u))
              (barTailIncl L₂ b 0 u₂)) =
          ezTotal L₁ L₂ a b
              (barTailFace L₁ a (barTailIncl L₁ a (r + 1) (barGen C (barT L₁ r) a a' g u)))
              (barTailIncl L₂ b 0 u₂) +
            ezTotal L₁ L₂ a b
              ((barTailInternal L₁ a).sgn
                (barTailIncl L₁ a (r + 1) (barGen C (barT L₁ r) a a' g u)))
              (barTailFace L₂ b (barTailIncl L₂ b 0 u₂))
        rw [ezTotal_apply_parts, ezZeroPart_left_succ, ezRightPart_incl_zero, zero_add, add_zero,
          ← tailPrepend_incl,
          barTailFace_ezLeftPart L₁ L₂ r 0 a a' b g u u₂ (ih_tot (by omega) a' b u u₂),
          ezRightPart_incl_zero, map_zero, add_zero, barTailFace_incl_zero, map_zero, add_zero,
          ezTotal_apply_parts, ezRightPart_incl_zero, add_zero]
        rw [map_zero, add_zero]
      · let fMap₁ : (barT L₁ (r + 1) a).V →ₗ[k] (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
          barTailFace (L₁.boxtimes L₂) (a, b) ∘ₗ
            (ezTotal L₁ L₂ a b).flip (barTailIncl L₂ b (s + 1) u₂) ∘ₗ barTailIncl L₁ a (r + 1)
        let gMap₁ : (barT L₁ (r + 1) a).V →ₗ[k] (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
          ((ezTotal L₁ L₂ a b).flip (barTailIncl L₂ b (s + 1) u₂) ∘ₗ
              barTailFace L₁ a ∘ₗ barTailIncl L₁ a (r + 1)) +
            ((ezTotal L₁ L₂ a b).flip (barTailFace L₂ b (barTailIncl L₂ b (s + 1) u₂)) ∘ₗ
              (barTailInternal L₁ a).sgn ∘ₗ barTailIncl L₁ a (r + 1))
        refine (barStep_deg_le (W := barT L₁ r) (c := a) (h := ht₁) (q := qt₁)
          (S := LinearMap.eqLocus fMap₁ gMap₁) fun a' hg_s qg g u hg hu => ?_) hu₁
        let fMap₂ : (barT L₂ (s + 1) b).V →ₗ[k] (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
          barTailFace (L₁.boxtimes L₂) (a, b) ∘ₗ
            ezTotal L₁ L₂ a b (barTailIncl L₁ a (r + 1) (barGen C (barT L₁ r) a a' g u)) ∘ₗ
            barTailIncl L₂ b (s + 1)
        let gMap₂ : (barT L₂ (s + 1) b).V →ₗ[k] (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
          (ezTotal L₁ L₂ a b
              (barTailFace L₁ a (barTailIncl L₁ a (r + 1) (barGen C (barT L₁ r) a a' g u))) ∘ₗ
            barTailIncl L₂ b (s + 1)) +
          (ezTotal L₁ L₂ a b
              ((barTailInternal L₁ a).sgn
                (barTailIncl L₁ a (r + 1) (barGen C (barT L₁ r) a a' g u))) ∘ₗ
            barTailFace L₂ b ∘ₗ barTailIncl L₂ b (s + 1))
        refine (barStep_deg_le (W := barT L₂ s) (c := b) (h := ht₂) (q := qt₂)
          (S := LinearMap.eqLocus fMap₂ gMap₂) fun b' hf_s qf f v hf _ => ?_) hu₂
        have ht₁_gen : barGen C (barT L₁ r) a a' g u ∈
            (barT L₁ (r + 1) a).deg (hg_s + 1 - 1 + (ht₁ - hg_s)) (qg + (qt₁ - qg)) :=
          barGen_mem (barT L₁ r) a a' hg hu (by ring) (by ring)
        have hu_tot := GComplex.sumIncl_mem (fun m => barT L₁ m a') r hu
        change barTailFace (L₁.boxtimes L₂) (a, b)
            (ezTotal L₁ L₂ a b (barTailIncl L₁ a (r + 1) (barGen C (barT L₁ r) a a' g u))
              (barTailIncl L₂ b (s + 1) (barGen D (barT L₂ s) b b' f v))) =
          ezTotal L₁ L₂ a b
              (barTailFace L₁ a (barTailIncl L₁ a (r + 1) (barGen C (barT L₁ r) a a' g u)))
              (barTailIncl L₂ b (s + 1) (barGen D (barT L₂ s) b b' f v)) +
            ezTotal L₁ L₂ a b
              ((barTailInternal L₁ a).sgn
                (barTailIncl L₁ a (r + 1) (barGen C (barT L₁ r) a a' g u)))
              (barTailFace L₂ b (barTailIncl L₂ b (s + 1) (barGen D (barT L₂ s) b b' f v)))
        rw [ezTotal_apply_parts, ezZeroPart_left_succ, zero_add, map_add,
          ← tailPrepend_incl L₁ a a' g r u,
          barTailFace_ezLeftPart L₁ L₂ r (s + 1) a a' b g u
            (barGen D (barT L₂ s) b b' f v)
            (ih_tot (r' := r) (s' := s + 1) (by omega) a' b u (barGen D (barT L₂ s) b b' f v)),
          tailPrepend_incl L₁ a a' g r u,
          ← tailPrepend_incl L₂ b b' f s v,
          barTailFace_ezRightPart L₁ L₂ (r + 1) s a b b' v ht₁_gen hf
            (ih_tot (r' := r + 1) (s' := s) (by omega) a b' (barGen C (barT L₁ r) a a' g u) v),
          ← tailPrepend_incl L₁ a a' g r u]
        have hdiag := ez_diag_cancel L₁ L₂ a a' b b' (barTailIncl L₂ b' s v) hg hu_tot hf
        have hexp_eq : hg_s + 1 - 1 + (ht₁ - hg_s) = (hg_s + 1) - 1 + (ht₁ - hg_s) := rfl
        rw [ezTotal_apply_parts L₁ L₂ a b
            (barTailFace L₁ a (tailPrepend L₁ a a' g (barTailIncl L₁ a' r u))) _,
          ezTotal_apply_parts L₁ L₂ a b
            ((barTailInternal L₁ a).sgn (tailPrepend L₁ a a' g (barTailIncl L₁ a' r u))) _]
        calc
          _ = (ezZeroPart L₁ L₂ a b
                  (barTailFace L₁ a (tailPrepend L₁ a a' g (barTailIncl L₁ a' r u)))
                  (tailPrepend L₂ b b' f (barTailIncl L₂ b' s v)) +
                ezLeftPart L₁ L₂ a b
                  (barTailFace L₁ a (tailPrepend L₁ a a' g (barTailIncl L₁ a' r u)))
                  (tailPrepend L₂ b b' f (barTailIncl L₂ b' s v)) +
                ezRightPart L₁ L₂ a b
                  (barTailFace L₁ a (tailPrepend L₁ a a' g (barTailIncl L₁ a' r u)))
                  (tailPrepend L₂ b b' f (barTailIncl L₂ b' s v))) +
              (ezZeroPart L₁ L₂ a b
                  ((barTailInternal L₁ a).sgn (tailPrepend L₁ a a' g (barTailIncl L₁ a' r u)))
                  (barTailFace L₂ b (tailPrepend L₂ b b' f (barTailIncl L₂ b' s v))) +
                ezLeftPart L₁ L₂ a b
                  ((barTailInternal L₁ a).sgn (tailPrepend L₁ a a' g (barTailIncl L₁ a' r u)))
                  (barTailFace L₂ b (tailPrepend L₂ b b' f (barTailIncl L₂ b' s v))) +
                ezRightPart L₁ L₂ a b
                  ((barTailInternal L₁ a).sgn (tailPrepend L₁ a a' g (barTailIncl L₁ a' r u)))
                  (barTailFace L₂ b (tailPrepend L₂ b b' f (barTailIncl L₂ b' s v)))) +
              (tailMulAct (L₁.boxtimes L₂) (a, b) (a', b) (g ⊗ₜ[k] D.id b)
                  (ezRightPart L₁ L₂ a' b (barTailIncl L₁ a' r u)
                    (tailPrepend L₂ b b' f (barTailIncl L₂ b' s v))) +
                (Int.negOnePow ((hg_s + 1 - 1 + (ht₁ - hg_s)) * (hf_s + 1 - 1)) : ℤ) •
                  tailMulAct (L₁.boxtimes L₂) (a, b) (a, b') (C.id a ⊗ₜ[k] f)
                    (ezLeftPart L₁ L₂ a b' (tailPrepend L₁ a a' g (barTailIncl L₁ a' r u))
                      (barTailIncl L₂ b' s v))) := by abel
          _ = _ := by rw [hdiag, add_zero]

/-- Noncyclic bar faces satisfy the Leibniz rule on `ezTotal`. -/
theorem ezTotal_face {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (a : C.Obj) (b : D.Obj) (z₁ : (barTailInternal L₁ a).V) (z₂ : (barTailInternal L₂ b).V) :
    barTailFace (L₁.boxtimes L₂) (a, b) (ezTotal L₁ L₂ a b z₁ z₂) =
      ezTotal L₁ L₂ a b (barTailFace L₁ a z₁) z₂ +
        ezTotal L₁ L₂ a b ((barTailInternal L₁ a).sgn z₁) (barTailFace L₂ b z₂) := by
  let lhsM : (barTailInternal L₁ a).V →ₗ[k] (barTailInternal L₂ b).V →ₗ[k]
      (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
    LinearMap.compr₂ (ezTotal L₁ L₂ a b) (barTailFace (L₁.boxtimes L₂) (a, b))
  let rhsM : (barTailInternal L₁ a).V →ₗ[k] (barTailInternal L₂ b).V →ₗ[k]
      (barTailInternal (L₁.boxtimes L₂) (a, b)).V :=
    (ezTotal L₁ L₂ a b ∘ₗ barTailFace L₁ a) +
      ((ezTotal L₁ L₂ a b).flip ∘ₗ barTailFace L₂ b).flip ∘ₗ (barTailInternal L₁ a).sgn
  suffices h : lhsM = rhsM from LinearMap.congr_fun (LinearMap.congr_fun h z₁) z₂
  refine GComplex.sum_ext fun r t₁ => GComplex.sum_ext fun s t₂ => ?_
  change barTailFace (L₁.boxtimes L₂) (a, b)
      (ezTotal L₁ L₂ a b (barTailIncl L₁ a r t₁) (barTailIncl L₂ b s t₂)) = _
  rw [ezTotal_incl]
  exact ezInternal_face L₁ L₂ (r + s) rfl a b t₁ t₂

/-- Eilenberg-Zilber shuffle as a total chain map on `barTailTotal`. -/
def ezTotalHom {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (a : C.Obj) (b : D.Obj) :
    GComplex.Hom ((barTailTotal L₁ a).tensor (barTailTotal L₂ b))
      (barTailTotal (L₁.boxtimes L₂) (a, b)) where
  f := (ezTotalInternalHom L₁ L₂ a b).f
  comm := by
    refine TensorProduct.ext' fun (z₁ : (barTailInternal L₁ a).V)
      (z₂ : (barTailInternal L₂ b).V) => ?_
    have hint := (ezTotalInternalHom L₁ L₂ a b).comm_apply (z₁ ⊗ₜ[k] z₂)
    change (ezTotalInternalHom L₁ L₂ a b).f
        (((barTailInternal L₁ a).d z₁ + barTailFace L₁ a z₁) ⊗ₜ[k] z₂ +
          (barTailInternal L₁ a).sgn z₁ ⊗ₜ[k]
            ((barTailInternal L₂ b).d z₂ + barTailFace L₂ b z₂)) =
      (barTailInternal (L₁.boxtimes L₂) (a, b)).d (ezTotal L₁ L₂ a b z₁ z₂) +
        barTailFace (L₁.boxtimes L₂) (a, b) (ezTotal L₁ L₂ a b z₁ z₂)
    have hsplit : ((barTailInternal L₁ a).d z₁ + barTailFace L₁ a z₁) ⊗ₜ[k] z₂ +
        (barTailInternal L₁ a).sgn z₁ ⊗ₜ[k]
          ((barTailInternal L₂ b).d z₂ + barTailFace L₂ b z₂) =
        (show (barTailInternal L₁ a).V ⊗[k] (barTailInternal L₂ b).V from
          ((barTailInternal L₁ a).tensor (barTailInternal L₂ b)).d (z₁ ⊗ₜ[k] z₂)) +
          (barTailFace L₁ a z₁ ⊗ₜ[k] z₂ +
            (barTailInternal L₁ a).sgn z₁ ⊗ₜ[k] barTailFace L₂ b z₂) := by
      change _ = ((barTailInternal L₁ a).d z₁ ⊗ₜ[k] z₂ +
          (barTailInternal L₁ a).sgn z₁ ⊗ₜ[k] (barTailInternal L₂ b).d z₂) + _
      simp only [add_tmul, tmul_add]
      abel
    rw [hsplit, map_add, hint, ezTotal_face, map_add]
    rfl
  deg_le h q z hz := (ezTotalInternalHom L₁ L₂ a b).deg_le h q hz

end ExoticS4.DGCat
