/-
The bar faces of the two-sided bar construction of a dg category, and the proof that its total
differential squares to zero (paper F l.214-216, paper X l.253-258).
-/
module

public import ExoticS4.Lib.Homological.DGCat.Basic

/-!
# The bar faces

"In length `s` the bar sums over all composable strings of `s` arrows, with homological shift
`-s`. Internal differentials, compositions and the two module actions give its total
differential" (X l.253-256).

Sign conventions. Write `σ = sgn` for the parity operator and `sa` for `a` regarded in the
shifted complex. On `sA^{⊗ s} ⊗ L` the bar face is
`β(sa ⊗ sb ⊗ ⋯) = (σa ∘ b) ⊗ ⋯ - σa ⊗ β(sb ⊗ ⋯)`, `β(sa ⊗ x) = a • x`, and on
`M ⊗ sA^{⊗ s} ⊗ L` the total differential is
`D(m ⊗ t) = dm ⊗ t + σm ⊗ (d t + β t) - ((σm) • a) ⊗ t'` for `t = sa ⊗ t'`.

This file checks these conventions: `barTotal_sq` is `D ∘ D = 0` and `barTotal_deg` says that
`D` has bidegree `(1, 0)`. The proof is by induction on the bar length, for a general family of
complexes `W` with a map `b : Φ W → W`, where `Φ W c = ⨁_{c'} Hom(c', c)[1] ⊗ W c'`:

* `barFaceStep_anti`: if `b` anticommutes with the differentials, so does the next face;
* `barFaceStep_sq`: if `b ∘ (next face of b) = 0`, the same holds one step up;
* `barOuterW_anti`, `barOuterW_sq`: the corresponding statements for the outer faces of
  `⨁_c M c ⊗ W c`.

All computations are done on the generators `barGen` (`sa ⊗ t`) and `layerGen` (`m ⊗ t`).
-/

@[expose] public section

namespace ExoticS4

open TensorProduct DirectSum

variable {k : Type} [CommRing k]

namespace DGCat

variable {C : DGCat k}

/-! ### The bar construction -/

open Classical in
/-- One bar step: `Φ W c = ⨁_{c'} Hom(c', c)[1] ⊗ W c'`. -/
noncomputable def barStep (C : DGCat k) (W : C.Obj → GComplex k) : C.Obj → GComplex k :=
  fun c => GComplex.sum C.Obj (fun c' => ((C.Hom c' c).shift).tensor (W c'))

/-- `barT L s c = ⨁ Hom(c₁, c)[1] ⊗ ⋯ ⊗ Hom(c_s, c_{s-1})[1] ⊗ L c_s`. -/
noncomputable def barT (L : C.LeftModule) : ℕ → C.Obj → GComplex k
  | 0 => L.obj
  | s + 1 => barStep C (barT L s)

/-- The underlying module of `barStep C W c`, spelled out. -/
abbrev BarStepV (C : DGCat k) (W : C.Obj → GComplex k) (c : C.Obj) : Type :=
  ⨁ c' : C.Obj, (C.Hom c' c).V ⊗[k] (W c').V

open Classical in
/-- The part of the bar face that composes the first two arrows:
`sa ⊗ (sb ⊗ y) ↦ s((sgn a) ∘ b) ⊗ y`. -/
noncomputable def barMul (C : DGCat k) (W : C.Obj → GComplex k) (c c' : C.Obj) :
    (C.Hom c' c).V ⊗[k] BarStepV C W c' →ₗ[k] BarStepV C W c :=
  (DirectSum.toModule k C.Obj (BarStepV C W c) (fun c'' =>
      (DirectSum.lof k C.Obj (fun c'' => (C.Hom c'' c).V ⊗[k] (W c'').V) c'') ∘ₗ
        TensorProduct.map (C.comp c'' c' c).f LinearMap.id ∘ₗ
          (TensorProduct.assoc k (C.Hom c' c).V (C.Hom c'' c').V (W c'').V).symm.toLinearMap ∘ₗ
            TensorProduct.map (C.Hom c' c).sgn LinearMap.id)) ∘ₗ
    (TensorProduct.directSumRight k k (C.Hom c' c).V
      (fun c'' => (C.Hom c'' c').V ⊗[k] (W c'').V)).toLinearMap

open Classical in
/-- The inductive step for the bar face: from `b : Φ W → W` build `Φ (Φ W) → Φ W`,
`sa ⊗ t ↦ barMul (sa ⊗ t) - (sgn a) ⊗ b t`. -/
noncomputable def barFaceStepAux (C : DGCat k) (W : C.Obj → GComplex k)
    (b : ∀ c, BarStepV C W c →ₗ[k] (W c).V) (c : C.Obj) :
    (⨁ c' : C.Obj, (C.Hom c' c).V ⊗[k] BarStepV C W c') →ₗ[k] BarStepV C W c :=
  DirectSum.toModule k C.Obj (BarStepV C W c) (fun c' =>
    barMul C W c c' +
      (DirectSum.lof k C.Obj (fun c' => (C.Hom c' c).V ⊗[k] (W c').V) c') ∘ₗ
        TensorProduct.map (-(C.Hom c' c).sgn) (b c'))

/-- `barFaceStepAux` with the types of the bar construction. -/
noncomputable def barFaceStep (C : DGCat k) (W : C.Obj → GComplex k)
    (b : ∀ c, (barStep C W c).V →ₗ[k] (W c).V) (c : C.Obj) :
    (barStep C (barStep C W) c).V →ₗ[k] (barStep C W c).V :=
  barFaceStepAux C W b c

open Classical in
/-- The last bar face, the action on the module: `sa ⊗ x ↦ a • x`. -/
noncomputable def barFaceZeroAux (L : C.LeftModule) (c : C.Obj) :
    BarStepV C L.obj c →ₗ[k] (L.obj c).V :=
  DirectSum.toModule k C.Obj (L.obj c).V (fun c' => (L.act c' c).f)

/-- `barFaceZeroAux` with the types of the bar construction. -/
noncomputable def barFaceZero (L : C.LeftModule) (c : C.Obj) :
    (barStep C L.obj c).V →ₗ[k] (L.obj c).V :=
  barFaceZeroAux L c

/-- The bar face `β : barT L (s+1) c → barT L s c`. -/
noncomputable def barFace (L : C.LeftModule) : ∀ (s : ℕ) (c : C.Obj),
    (barT L (s + 1) c).V →ₗ[k] (barT L s c).V
  | 0 => barFaceZero L
  | s + 1 => barFaceStep C (barT L s) (barFace L s)

/-- The underlying module of the length-`s` layer, spelled out. -/
abbrev BarLayerV (M : C.RightModule) (W : C.Obj → GComplex k) : Type :=
  ⨁ c : C.Obj, (M.obj c).V ⊗[k] (W c).V

/-- The length-`s` layer `⨁_c M c ⊗ barT L s c` of the two-sided bar construction. -/
noncomputable def barLayer (M : C.RightModule) (L : C.LeftModule) (s : ℕ) : GComplex k :=
  GComplex.sum C.Obj (fun c => (M.obj c).tensor (barT L s c))

/-- The two-sided bar construction without the bar faces: `⨁_s barLayer M L s`. -/
noncomputable def barSum (M : C.RightModule) (L : C.LeftModule) : GComplex k :=
  GComplex.sum ℕ (barLayer M L)

open Classical in
/-- The right-module face: `m ⊗ (sa ⊗ t) ↦ ((sgn m) • a) ⊗ t`. -/
noncomputable def barActRight (M : C.RightModule) (W : C.Obj → GComplex k) (c : C.Obj) :
    (M.obj c).V ⊗[k] BarStepV C W c →ₗ[k] BarLayerV M W :=
  (DirectSum.toModule k C.Obj (BarLayerV M W) (fun c' =>
      (DirectSum.lof k C.Obj (fun c' => (M.obj c').V ⊗[k] (W c').V) c') ∘ₗ
        TensorProduct.map (M.act c' c).f LinearMap.id ∘ₗ
          (TensorProduct.assoc k (M.obj c).V (C.Hom c' c).V (W c').V).symm.toLinearMap ∘ₗ
            TensorProduct.map (M.obj c).sgn LinearMap.id)) ∘ₗ
    (TensorProduct.directSumRight k k (M.obj c).V
      (fun c' => (C.Hom c' c).V ⊗[k] (W c').V)).toLinearMap

open Classical in
/-- The sum of the two outer faces on a layer: for `b : Φ W → W`,
`m ⊗ t ↦ (sgn m) ⊗ b t - barActRight (m ⊗ t)`. -/
noncomputable def barOuterAux (M : C.RightModule) (W : C.Obj → GComplex k)
    (b : ∀ c, BarStepV C W c →ₗ[k] (W c).V) :
    (⨁ c : C.Obj, (M.obj c).V ⊗[k] BarStepV C W c) →ₗ[k] BarLayerV M W :=
  DirectSum.toModule k C.Obj (BarLayerV M W) (fun c =>
    (DirectSum.lof k C.Obj (fun c => (M.obj c).V ⊗[k] (W c).V) c) ∘ₗ
        TensorProduct.map (M.obj c).sgn (b c) -
      barActRight M W c)

/-- `barOuterAux` with the types of the bar construction: the bar faces
`barLayer M L (s+1) → barLayer M L s`. -/
noncomputable def barOuter (M : C.RightModule) (L : C.LeftModule) (s : ℕ) :
    (barLayer M L (s + 1)).V →ₗ[k] (barLayer M L s).V :=
  barOuterAux M (barT L s) (barFace L s)

open Classical in
/-- The sum of the bar faces on the layer of length `s`, with values in the total sum. -/
noncomputable def barFaceLayer (M : C.RightModule) (L : C.LeftModule) :
    ∀ s : ℕ, (barLayer M L s).V →ₗ[k] (⨁ s : ℕ, (barLayer M L s).V)
  | 0 => 0
  | s + 1 => (DirectSum.lof k ℕ (fun s => (barLayer M L s).V) s) ∘ₗ barOuter M L s

open Classical in
/-- All bar faces, as an endomorphism of the total sum. -/
noncomputable def barFaceTotalAux (M : C.RightModule) (L : C.LeftModule) :
    (⨁ s : ℕ, (barLayer M L s).V) →ₗ[k] (⨁ s : ℕ, (barLayer M L s).V) :=
  DirectSum.toModule k ℕ _ (barFaceLayer M L)

/-- `barFaceTotalAux` as an endomorphism of `barSum M L`. -/
noncomputable def barFaceTotal (M : C.RightModule) (L : C.LeftModule) :
    (barSum M L).V →ₗ[k] (barSum M L).V :=
  barFaceTotalAux M L

/-! ### Generators of one bar step -/

variable (C)

open Classical in
/-- The generator `sa ⊗ t` of `Φ W c`, for `a : c' → c` and `t ∈ W c'`. -/
noncomputable def barGen (W : C.Obj → GComplex k) (c c' : C.Obj) :
    (C.Hom c' c).V →ₗ[k] (W c').V →ₗ[k] (barStep C W c).V :=
  LinearMap.compr₂ (TensorProduct.mk k (C.Hom c' c).V (W c').V)
    (show (C.Hom c' c).V ⊗[k] (W c').V →ₗ[k] BarStepV C W c from
      DirectSum.lof k C.Obj (fun c' => (C.Hom c' c).V ⊗[k] (W c').V) c')

open Classical in
theorem barGen_apply (W : C.Obj → GComplex k) (c c' : C.Obj) (a : (C.Hom c' c).V)
    (t : (W c').V) :
    barGen C W c c' a t =
      (DirectSum.lof k C.Obj (fun c' => (C.Hom c' c).V ⊗[k] (W c').V) c' (a ⊗ₜ[k] t) :
        BarStepV C W c) := rfl

/-- The composition part of the bar face, as a bilinear map: `sa ⊗ (sb ⊗ y) ↦ s(σa ∘ b) ⊗ y`. -/
noncomputable def barMulL (W : C.Obj → GComplex k) (c c' : C.Obj) :
    (C.Hom c' c).V →ₗ[k] (barStep C W c').V →ₗ[k] (barStep C W c).V :=
  LinearMap.compr₂ (TensorProduct.mk k (C.Hom c' c).V (BarStepV C W c')) (barMul C W c c')

variable {C}

theorem barStep_ext {W : C.Obj → GComplex k} {c : C.Obj} {P : Type} [AddCommGroup P]
    [Module k P] {f g : (barStep C W c).V →ₗ[k] P}
    (h : ∀ c' a t, f (barGen C W c c' a t) = g (barGen C W c c' a t)) : f = g := by
  classical
  refine DirectSum.linearMap_ext k (M := fun c' => (C.Hom c' c).V ⊗[k] (W c').V)
    (fun c' => TensorProduct.ext' fun a t => ?_)
  exact h c' a t

theorem barStep_d_gen (W : C.Obj → GComplex k) (c c' : C.Obj) (a : (C.Hom c' c).V)
    (t : (W c').V) :
    (barStep C W c).d (barGen C W c c' a t) =
      -barGen C W c c' ((C.Hom c' c).d a) t -
        barGen C W c c' ((C.Hom c' c).sgn a) ((W c').d t) := by
  classical
  have h := GComplex.sum_d_incl (fun c' => ((C.Hom c' c).shift).tensor (W c')) c' (a ⊗ₜ[k] t)
  refine h.trans ?_
  change DirectSum.lof k C.Obj (fun c' => (C.Hom c' c).V ⊗[k] (W c').V) c'
      ((-(C.Hom c' c).d a) ⊗ₜ[k] t + (-(C.Hom c' c).sgn a) ⊗ₜ[k] (W c').d t) =
    -DirectSum.lof k C.Obj (fun c' => (C.Hom c' c).V ⊗[k] (W c').V) c'
        ((C.Hom c' c).d a ⊗ₜ[k] t) -
      DirectSum.lof k C.Obj (fun c' => (C.Hom c' c).V ⊗[k] (W c').V) c'
        ((C.Hom c' c).sgn a ⊗ₜ[k] (W c').d t)
  simp [TensorProduct.neg_tmul, sub_eq_add_neg]

theorem barMulL_gen (W : C.Obj → GComplex k) (c c' c'' : C.Obj) (a : (C.Hom c' c).V)
    (b : (C.Hom c'' c').V) (y : (W c'').V) :
    barMulL C W c c' a (barGen C W c' c'' b y) =
      barGen C W c c'' (C.compL c'' c' c ((C.Hom c' c).sgn a) b) y := by
  classical
  change barMul C W c c' (a ⊗ₜ[k]
      (DirectSum.lof k C.Obj (fun c'' => (C.Hom c'' c').V ⊗[k] (W c'').V) c'' (b ⊗ₜ[k] y))) =
    DirectSum.lof k C.Obj (fun c'' => (C.Hom c'' c).V ⊗[k] (W c'').V) c''
      ((C.comp c'' c' c).f ((C.Hom c' c).sgn a ⊗ₜ[k] b) ⊗ₜ[k] y)
  simp only [barMul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.directSumRight_tmul_lof, DirectSum.toModule_lof]
  rfl

theorem barFaceStep_gen (W : C.Obj → GComplex k) (b : ∀ c, (barStep C W c).V →ₗ[k] (W c).V)
    (c c' : C.Obj) (a : (C.Hom c' c).V) (t : (barStep C W c').V) :
    barFaceStep C W b c (barGen C (barStep C W) c c' a t) =
      barMulL C W c c' a t - barGen C W c c' ((C.Hom c' c).sgn a) (b c' t) := by
  classical
  change barFaceStepAux C W b c
      (DirectSum.lof k C.Obj (fun c' => (C.Hom c' c).V ⊗[k] BarStepV C W c') c'
        (a ⊗ₜ[k] (t : BarStepV C W c'))) =
    barMul C W c c' (a ⊗ₜ[k] (t : BarStepV C W c')) -
      DirectSum.lof k C.Obj (fun c' => (C.Hom c' c).V ⊗[k] (W c').V) c'
        ((C.Hom c' c).sgn a ⊗ₜ[k] b c' t)
  simp only [barFaceStepAux, DirectSum.toModule_lof, LinearMap.add_apply, LinearMap.comp_apply,
    sub_eq_add_neg]
  refine congrArg₂ (· + ·) rfl ?_
  rw [← map_neg, ← TensorProduct.neg_tmul]
  rfl

theorem barFaceZero_gen (L : C.LeftModule) (c c' : C.Obj) (a : (C.Hom c' c).V)
    (x : (L.obj c').V) :
    barFaceZero L c (barGen C L.obj c c' a x) = L.actL c' c a x := by
  classical
  change barFaceZeroAux L c
      (DirectSum.lof k C.Obj (fun c' => (C.Hom c' c).V ⊗[k] (L.obj c').V) c' (a ⊗ₜ[k] x)) =
    (L.act c' c).f (a ⊗ₜ[k] x)
  unfold barFaceZeroAux
  erw [DirectSum.toModule_lof]
  rfl

theorem barStep_ext₂ {W : C.Obj → GComplex k} {c : C.Obj} {P : Type} [AddCommGroup P]
    [Module k P] {f g : (barStep C (barStep C W) c).V →ₗ[k] P}
    (h : ∀ c' c'' a b y, f (barGen C (barStep C W) c c' a (barGen C W c' c'' b y)) =
      g (barGen C (barStep C W) c c' a (barGen C W c' c'' b y))) : f = g := by
  refine barStep_ext fun c' a t => ?_
  have := barStep_ext (f := f ∘ₗ barGen C (barStep C W) c c' a)
    (g := g ∘ₗ barGen C (barStep C W) c c' a) (fun c'' b y => h c' c'' a b y)
  exact LinearMap.congr_fun this t

theorem barStep_ext₃ {W : C.Obj → GComplex k} {c : C.Obj} {P : Type} [AddCommGroup P]
    [Module k P] {f g : (barStep C (barStep C (barStep C W)) c).V →ₗ[k] P}
    (h : ∀ c₁ c₂ c₃ a b e y,
      f (barGen C (barStep C (barStep C W)) c c₁ a
        (barGen C (barStep C W) c₁ c₂ b (barGen C W c₂ c₃ e y))) =
      g (barGen C (barStep C (barStep C W)) c c₁ a
        (barGen C (barStep C W) c₁ c₂ b (barGen C W c₂ c₃ e y)))) : f = g := by
  refine barStep_ext fun c₁ a t => ?_
  have := barStep_ext₂ (f := f ∘ₗ barGen C (barStep C (barStep C W)) c c₁ a)
    (g := g ∘ₗ barGen C (barStep C (barStep C W)) c c₁ a) (fun c₂ c₃ b e y => h c₁ c₂ c₃ a b e y)
  exact LinearMap.congr_fun this t

/-- If `b` anticommutes with the differentials, so does the next bar face. -/
theorem barFaceStep_anti (W : C.Obj → GComplex k) (b : ∀ c, (barStep C W c).V →ₗ[k] (W c).V)
    (hb : ∀ c t, (W c).d (b c t) = -b c ((barStep C W c).d t)) (c : C.Obj)
    (t : (barStep C (barStep C W) c).V) :
    (barStep C W c).d (barFaceStep C W b c t) =
      -barFaceStep C W b c ((barStep C (barStep C W) c).d t) := by
  suffices h : (barStep C W c).d ∘ₗ barFaceStep C W b c =
      -(barFaceStep C W b c ∘ₗ (barStep C (barStep C W) c).d) from LinearMap.congr_fun h t
  refine barStep_ext₂ fun c' c'' a b' y => ?_
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, barFaceStep_gen, barStep_d_gen,
    barMulL_gen, map_sub, map_neg, hb, C.d_compL, C.sgn_compL, GComplex.d_sgn, GComplex.sgn_sgn,
    map_add, LinearMap.add_apply, neg_neg]
  abel

theorem barFaceStep_sq (W : C.Obj → GComplex k) (b : ∀ c, (barStep C W c).V →ₗ[k] (W c).V)
    (hb : ∀ c t, b c (barFaceStep C W b c t) = 0) (c : C.Obj)
    (t : (barStep C (barStep C (barStep C W)) c).V) :
    barFaceStep C W b c (barFaceStep C (barStep C W) (barFaceStep C W b) c t) = 0 := by
  suffices h : barFaceStep C W b c ∘ₗ barFaceStep C (barStep C W) (barFaceStep C W b) c = 0 from
    LinearMap.congr_fun h t
  refine barStep_ext₃ fun c₁ c₂ c₃ a b' e y => ?_
  have h := hb c₁ (barGen C (barStep C W) c₁ c₂ b' (barGen C W c₂ c₃ e y))
  simp only [barFaceStep_gen, barMulL_gen, map_sub, sub_eq_zero] at h
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, barFaceStep_gen, barMulL_gen, map_sub,
    C.sgn_compL, GComplex.sgn_sgn, C.compL_assoc, h]
  abel

theorem barFaceZero_anti (L : C.LeftModule) (c : C.Obj) (t : (barStep C L.obj c).V) :
    (L.obj c).d (barFaceZero L c t) = -barFaceZero L c ((barStep C L.obj c).d t) := by
  suffices h : (L.obj c).d ∘ₗ barFaceZero L c =
      -(barFaceZero L c ∘ₗ (barStep C L.obj c).d) from LinearMap.congr_fun h t
  refine barStep_ext fun c' a x => ?_
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, barFaceZero_gen, barStep_d_gen,
    map_sub, map_neg, L.d_actL]
  abel

theorem barFaceZero_sq (L : C.LeftModule) (c : C.Obj) (t : (barStep C (barStep C L.obj) c).V) :
    barFaceZero L c (barFaceStep C L.obj (barFaceZero L) c t) = 0 := by
  suffices h : barFaceZero L c ∘ₗ barFaceStep C L.obj (barFaceZero L) c = 0 from
    LinearMap.congr_fun h t
  refine barStep_ext₂ fun c' c'' a b x => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, barFaceStep_gen, barMulL_gen, map_sub,
    barFaceZero_gen, L.actL_actL, sub_self]

/-- The bar faces anticommute with the internal differentials. -/
theorem barFace_anti (L : C.LeftModule) : ∀ (s : ℕ) (c : C.Obj) (t : (barT L (s + 1) c).V),
    (barT L s c).d (barFace L s c t) = -barFace L s c ((barT L (s + 1) c).d t)
  | 0 => barFaceZero_anti L
  | s + 1 => barFaceStep_anti (barT L s) (barFace L s) (barFace_anti L s)

/-- Consecutive bar faces compose to zero. -/
theorem barFace_sq (L : C.LeftModule) : ∀ (s : ℕ) (c : C.Obj) (t : (barT L (s + 2) c).V),
    barFace L s c (barFace L (s + 1) c t) = 0
  | 0 => barFaceZero_sq L
  | s + 1 => barFaceStep_sq (barT L s) (barFace L s) (barFace_sq L s)

/-! ### The two-sided layers -/

/-- The layer `⨁_c M c ⊗ W c`. -/
noncomputable def layerW (M : C.RightModule) (W : C.Obj → GComplex k) : GComplex k :=
  GComplex.sum C.Obj (fun c => (M.obj c).tensor (W c))

open Classical in
/-- The generator `m ⊗ t` of a layer. -/
noncomputable def layerGen (M : C.RightModule) (W : C.Obj → GComplex k) (c : C.Obj) :
    (M.obj c).V →ₗ[k] (W c).V →ₗ[k] (layerW M W).V :=
  LinearMap.compr₂ (TensorProduct.mk k (M.obj c).V (W c).V)
    (show (M.obj c).V ⊗[k] (W c).V →ₗ[k] BarLayerV M W from
      DirectSum.lof k C.Obj (fun c => (M.obj c).V ⊗[k] (W c).V) c)

/-- The right-module face as a bilinear map. -/
noncomputable def barActRightL (M : C.RightModule) (W : C.Obj → GComplex k) (c : C.Obj) :
    (M.obj c).V →ₗ[k] (barStep C W c).V →ₗ[k] (layerW M W).V :=
  LinearMap.compr₂ (TensorProduct.mk k (M.obj c).V (BarStepV C W c)) (barActRight M W c)

/-- The outer faces of a layer, for a general `W` and `b : Φ W → W`. -/
noncomputable def barOuterW (M : C.RightModule) (W : C.Obj → GComplex k)
    (b : ∀ c, (barStep C W c).V →ₗ[k] (W c).V) :
    (layerW M (barStep C W)).V →ₗ[k] (layerW M W).V :=
  barOuterAux M W b

theorem layerW_ext {M : C.RightModule} {W : C.Obj → GComplex k} {P : Type} [AddCommGroup P]
    [Module k P] {f g : (layerW M W).V →ₗ[k] P}
    (h : ∀ c m t, f (layerGen M W c m t) = g (layerGen M W c m t)) : f = g := by
  classical
  refine DirectSum.linearMap_ext k (M := fun c => (M.obj c).V ⊗[k] (W c).V)
    (fun c => TensorProduct.ext' fun m t => ?_)
  exact h c m t

theorem layerW_ext₂ {M : C.RightModule} {W : C.Obj → GComplex k} {P : Type} [AddCommGroup P]
    [Module k P] {f g : (layerW M (barStep C W)).V →ₗ[k] P}
    (h : ∀ c c' m a t, f (layerGen M (barStep C W) c m (barGen C W c c' a t)) =
      g (layerGen M (barStep C W) c m (barGen C W c c' a t))) : f = g := by
  refine layerW_ext fun c m t => ?_
  have := barStep_ext (f := f ∘ₗ layerGen M (barStep C W) c m)
    (g := g ∘ₗ layerGen M (barStep C W) c m) (fun c' a t => h c c' m a t)
  exact LinearMap.congr_fun this t

theorem layerW_ext₃ {M : C.RightModule} {W : C.Obj → GComplex k} {P : Type} [AddCommGroup P]
    [Module k P] {f g : (layerW M (barStep C (barStep C W))).V →ₗ[k] P}
    (h : ∀ c c' c'' m a b y,
      f (layerGen M (barStep C (barStep C W)) c m
        (barGen C (barStep C W) c c' a (barGen C W c' c'' b y))) =
      g (layerGen M (barStep C (barStep C W)) c m
        (barGen C (barStep C W) c c' a (barGen C W c' c'' b y)))) : f = g := by
  refine layerW_ext fun c m t => ?_
  have := barStep_ext₂ (f := f ∘ₗ layerGen M (barStep C (barStep C W)) c m)
    (g := g ∘ₗ layerGen M (barStep C (barStep C W)) c m) (fun c' c'' a b y => h c c' c'' m a b y)
  exact LinearMap.congr_fun this t

theorem layerW_d_gen (M : C.RightModule) (W : C.Obj → GComplex k) (c : C.Obj)
    (m : (M.obj c).V) (t : (W c).V) :
    (layerW M W).d (layerGen M W c m t) =
      layerGen M W c ((M.obj c).d m) t + layerGen M W c ((M.obj c).sgn m) ((W c).d t) := by
  classical
  have h := GComplex.sum_d_incl (fun c => (M.obj c).tensor (W c)) c (m ⊗ₜ[k] t)
  refine h.trans ?_
  exact map_add (DirectSum.lof k C.Obj (fun c => (M.obj c).V ⊗[k] (W c).V) c) _ _

theorem barActRightL_gen (M : C.RightModule) (W : C.Obj → GComplex k) (c c' : C.Obj)
    (m : (M.obj c).V) (a : (C.Hom c' c).V) (t : (W c').V) :
    barActRightL M W c m (barGen C W c c' a t) =
      layerGen M W c' (M.actR c' c ((M.obj c).sgn m) a) t := by
  classical
  change barActRight M W c (m ⊗ₜ[k]
      (DirectSum.lof k C.Obj (fun c' => (C.Hom c' c).V ⊗[k] (W c').V) c' (a ⊗ₜ[k] t))) =
    DirectSum.lof k C.Obj (fun c' => (M.obj c').V ⊗[k] (W c').V) c'
      ((M.act c' c).f ((M.obj c).sgn m ⊗ₜ[k] a) ⊗ₜ[k] t)
  simp only [barActRight, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.directSumRight_tmul_lof, DirectSum.toModule_lof]
  rfl

theorem barOuterW_gen (M : C.RightModule) (W : C.Obj → GComplex k)
    (b : ∀ c, (barStep C W c).V →ₗ[k] (W c).V) (c : C.Obj) (m : (M.obj c).V)
    (t : (barStep C W c).V) :
    barOuterW M W b (layerGen M (barStep C W) c m t) =
      layerGen M W c ((M.obj c).sgn m) (b c t) - barActRightL M W c m t := by
  classical
  change barOuterAux M W b
      (DirectSum.lof k C.Obj (fun c => (M.obj c).V ⊗[k] BarStepV C W c) c
        (m ⊗ₜ[k] (t : BarStepV C W c))) =
    DirectSum.lof k C.Obj (fun c => (M.obj c).V ⊗[k] (W c).V) c
        ((M.obj c).sgn m ⊗ₜ[k] b c t) -
      barActRight M W c (m ⊗ₜ[k] (t : BarStepV C W c))
  simp only [barOuterAux, DirectSum.toModule_lof, LinearMap.sub_apply, LinearMap.comp_apply]
  rfl

theorem barOuterW_anti (M : C.RightModule) (W : C.Obj → GComplex k)
    (b : ∀ c, (barStep C W c).V →ₗ[k] (W c).V)
    (hb : ∀ c t, (W c).d (b c t) = -b c ((barStep C W c).d t))
    (t : (layerW M (barStep C W)).V) :
    (layerW M W).d (barOuterW M W b t) = -barOuterW M W b ((layerW M (barStep C W)).d t) := by
  suffices h : (layerW M W).d ∘ₗ barOuterW M W b =
      -(barOuterW M W b ∘ₗ (layerW M (barStep C W)).d) from LinearMap.congr_fun h t
  refine layerW_ext₂ fun c c' m a t => ?_
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, barOuterW_gen, layerW_d_gen,
    barStep_d_gen, barActRightL_gen, map_sub, map_neg, map_add, hb, M.d_actR, M.sgn_actR,
    GComplex.d_sgn, GComplex.sgn_sgn, LinearMap.add_apply, LinearMap.neg_apply]
  abel

theorem barOuterW_sq (M : C.RightModule) (W : C.Obj → GComplex k)
    (b : ∀ c, (barStep C W c).V →ₗ[k] (W c).V)
    (hb : ∀ c t, b c (barFaceStep C W b c t) = 0)
    (t : (layerW M (barStep C (barStep C W))).V) :
    barOuterW M W b (barOuterW M (barStep C W) (barFaceStep C W b) t) = 0 := by
  suffices h : barOuterW M W b ∘ₗ barOuterW M (barStep C W) (barFaceStep C W b) = 0 from
    LinearMap.congr_fun h t
  refine layerW_ext₃ fun c c' c'' m a b' y => ?_
  have h := hb c (barGen C (barStep C W) c c' a (barGen C W c' c'' b' y))
  simp only [barFaceStep_gen, barMulL_gen, map_sub, sub_eq_zero] at h
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, barOuterW_gen, barFaceStep_gen,
    barMulL_gen, barActRightL_gen, map_sub, M.sgn_actR, GComplex.sgn_sgn, M.actR_actR, h]
  abel

/-! ### Degrees -/

theorem compL_mem (C : DGCat k) (a b c : C.Obj) {g : (C.Hom b c).V} {f : (C.Hom a b).V}
    {h₁ q₁ h₂ q₂ h q : ℤ} (hg : g ∈ (C.Hom b c).deg h₁ q₁) (hf : f ∈ (C.Hom a b).deg h₂ q₂)
    (hh : h₁ + h₂ = h) (hq : q₁ + q₂ = q) : C.compL a b c g f ∈ (C.Hom a c).deg h q :=
  (C.comp a b c).deg_le h q (GComplex.tmul_mem_tensorDeg _ _ hg hf hh hq)

theorem LeftModule.actL_mem (L : C.LeftModule) (a b : C.Obj) {f : (C.Hom a b).V}
    {x : (L.obj a).V} {h₁ q₁ h₂ q₂ h q : ℤ} (hf : f ∈ (C.Hom a b).deg h₁ q₁)
    (hx : x ∈ (L.obj a).deg h₂ q₂) (hh : h₁ + h₂ = h) (hq : q₁ + q₂ = q) :
    L.actL a b f x ∈ (L.obj b).deg h q :=
  (L.act a b).deg_le h q (GComplex.tmul_mem_tensorDeg _ _ hf hx hh hq)

theorem RightModule.actR_mem (M : C.RightModule) (a b : C.Obj) {x : (M.obj b).V}
    {f : (C.Hom a b).V} {h₁ q₁ h₂ q₂ h q : ℤ} (hx : x ∈ (M.obj b).deg h₁ q₁)
    (hf : f ∈ (C.Hom a b).deg h₂ q₂) (hh : h₁ + h₂ = h) (hq : q₁ + q₂ = q) :
    M.actR a b x f ∈ (M.obj a).deg h q :=
  (M.act a b).deg_le h q (GComplex.tmul_mem_tensorDeg _ _ hx hf hh hq)

theorem barGen_mem (W : C.Obj → GComplex k) (c c' : C.Obj) {a : (C.Hom c' c).V} {t : (W c').V}
    {h₁ q₁ h₂ q₂ h q : ℤ} (ha : a ∈ (C.Hom c' c).deg (h₁ + 1) q₁) (ht : t ∈ (W c').deg h₂ q₂)
    (hh : h₁ + h₂ = h) (hq : q₁ + q₂ = q) : barGen C W c c' a t ∈ (barStep C W c).deg h q := by
  classical
  exact GComplex.lof_mem_sumDeg (fun c' => ((C.Hom c' c).shift).tensor (W c')) c'
    (GComplex.tmul_mem_tensorDeg (C.Hom c' c).shift (W c') ha ht hh hq)

theorem barStep_deg_le {W : C.Obj → GComplex k} {c : C.Obj} {h q : ℤ}
    {S : Submodule k (barStep C W c).V}
    (hS : ∀ c' h₁ q₁ (a : (C.Hom c' c).V) (t : (W c').V), a ∈ (C.Hom c' c).deg (h₁ + 1) q₁ →
      t ∈ (W c').deg (h - h₁) (q - q₁) → barGen C W c c' a t ∈ S) :
    (barStep C W c).deg h q ≤ S := by
  classical
  refine GComplex.sumDeg_le (fun c' => ((C.Hom c' c).shift).tensor (W c')) fun c' x hx => ?_
  exact GComplex.tensorDeg_le (C.Hom c' c).shift (W c')
    (S := S.comap (DirectSum.lof k C.Obj (fun c' => (C.Hom c' c).V ⊗[k] (W c').V) c'))
    (fun h₁ q₁ a t ha ht => hS c' h₁ q₁ a t ha ht) hx

theorem layerGen_mem (M : C.RightModule) (W : C.Obj → GComplex k) (c : C.Obj)
    {m : (M.obj c).V} {t : (W c).V} {h₁ q₁ h₂ q₂ h q : ℤ} (hm : m ∈ (M.obj c).deg h₁ q₁)
    (ht : t ∈ (W c).deg h₂ q₂) (hh : h₁ + h₂ = h) (hq : q₁ + q₂ = q) :
    layerGen M W c m t ∈ (layerW M W).deg h q := by
  classical
  exact GComplex.lof_mem_sumDeg (fun c => (M.obj c).tensor (W c)) c
    (GComplex.tmul_mem_tensorDeg (M.obj c) (W c) hm ht hh hq)

theorem layerW_deg_le {M : C.RightModule} {W : C.Obj → GComplex k} {h q : ℤ}
    {S : Submodule k (layerW M W).V}
    (hS : ∀ c h₁ q₁ (m : (M.obj c).V) (t : (W c).V), m ∈ (M.obj c).deg h₁ q₁ →
      t ∈ (W c).deg (h - h₁) (q - q₁) → layerGen M W c m t ∈ S) :
    (layerW M W).deg h q ≤ S := by
  classical
  refine GComplex.sumDeg_le (fun c => (M.obj c).tensor (W c)) fun c x hx => ?_
  exact GComplex.tensorDeg_le (M.obj c) (W c)
    (S := S.comap (DirectSum.lof k C.Obj (fun c => (M.obj c).V ⊗[k] (W c).V) c))
    (fun h₁ q₁ m t hm ht => hS c h₁ q₁ m t hm ht) hx

theorem barMulL_mem (W : C.Obj → GComplex k) (c c' : C.Obj) {a : (C.Hom c' c).V}
    {t : (barStep C W c').V} {h₁ q₁ h₂ q₂ h q : ℤ} (ha : a ∈ (C.Hom c' c).deg (h₁ + 1) q₁)
    (ht : t ∈ (barStep C W c').deg h₂ q₂) (hh : h₁ + h₂ + 1 = h) (hq : q₁ + q₂ = q) :
    barMulL C W c c' a t ∈ (barStep C W c).deg h q := by
  refine barStep_deg_le (S := ((barStep C W c).deg h q).comap (barMulL C W c c' a))
    (fun c'' h₃ q₃ b y hb hy => ?_) ht
  rw [Submodule.mem_comap, barMulL_gen]
  exact barGen_mem W c c'' (h₁ := h₁ + h₃ + 1) (q₁ := q₁ + q₃)
    (C.compL_mem c'' c' c ((C.Hom c' c).sgn_mem ha) hb (by ring) rfl) hy (by omega) (by omega)

theorem barFaceStep_deg (W : C.Obj → GComplex k) (b : ∀ c, (barStep C W c).V →ₗ[k] (W c).V)
    (hb : ∀ c h q t, t ∈ (barStep C W c).deg h q → b c t ∈ (W c).deg (h + 1) q) (c : C.Obj)
    (h q : ℤ) (t : (barStep C (barStep C W) c).V) (ht : t ∈ (barStep C (barStep C W) c).deg h q) :
    barFaceStep C W b c t ∈ (barStep C W c).deg (h + 1) q := by
  refine barStep_deg_le (S := ((barStep C W c).deg (h + 1) q).comap (barFaceStep C W b c))
    (fun c' h₁ q₁ a t ha ht => ?_) ht
  rw [Submodule.mem_comap, barFaceStep_gen]
  exact sub_mem (barMulL_mem W c c' ha ht (by omega) (by omega))
    (barGen_mem W c c' ((C.Hom c' c).sgn_mem ha) (hb c' _ _ t ht) (by omega) (by omega))

theorem barFaceZero_deg (L : C.LeftModule) (c : C.Obj) (h q : ℤ) (t : (barStep C L.obj c).V)
    (ht : t ∈ (barStep C L.obj c).deg h q) : barFaceZero L c t ∈ (L.obj c).deg (h + 1) q := by
  refine barStep_deg_le (S := ((L.obj c).deg (h + 1) q).comap (barFaceZero L c))
    (fun c' h₁ q₁ a x ha hx => ?_) ht
  rw [Submodule.mem_comap, barFaceZero_gen]
  exact L.actL_mem c' c ha hx (by omega) (by omega)

/-- The bar faces have bidegree `(1, 0)`. -/
theorem barFace_deg (L : C.LeftModule) :
    ∀ (s : ℕ) (c : C.Obj) (h q : ℤ) (t : (barT L (s + 1) c).V),
    t ∈ (barT L (s + 1) c).deg h q → barFace L s c t ∈ (barT L s c).deg (h + 1) q
  | 0 => barFaceZero_deg L
  | s + 1 => barFaceStep_deg (barT L s) (barFace L s) (barFace_deg L s)

theorem barOuterW_deg (M : C.RightModule) (W : C.Obj → GComplex k)
    (b : ∀ c, (barStep C W c).V →ₗ[k] (W c).V)
    (hb : ∀ c h q t, t ∈ (barStep C W c).deg h q → b c t ∈ (W c).deg (h + 1) q)
    (h q : ℤ) (t : (layerW M (barStep C W)).V) (ht : t ∈ (layerW M (barStep C W)).deg h q) :
    barOuterW M W b t ∈ (layerW M W).deg (h + 1) q := by
  refine layerW_deg_le (S := ((layerW M W).deg (h + 1) q).comap (barOuterW M W b))
    (fun c h₁ q₁ m t hm ht => ?_) ht
  rw [Submodule.mem_comap, barOuterW_gen]
  refine sub_mem (layerGen_mem M W c ((M.obj c).sgn_mem hm) (hb c _ _ t ht) (by omega)
    (by omega)) ?_
  refine barStep_deg_le (S := ((layerW M W).deg (h + 1) q).comap (barActRightL M W c m))
    (fun c' h₂ q₂ a y ha hy => ?_) ht
  rw [Submodule.mem_comap, barActRightL_gen]
  exact layerGen_mem M W c' (M.actR_mem c' c ((M.obj c).sgn_mem hm) ha rfl rfl) hy (by omega)
    (by omega)

/-! ### The total differential -/

theorem barOuter_anti (M : C.RightModule) (L : C.LeftModule) (s : ℕ)
    (x : (barLayer M L (s + 1)).V) :
    (barLayer M L s).d (barOuter M L s x) = -barOuter M L s ((barLayer M L (s + 1)).d x) :=
  barOuterW_anti M (barT L s) (barFace L s) (barFace_anti L s) x

theorem barOuter_sq (M : C.RightModule) (L : C.LeftModule) (s : ℕ)
    (x : (barLayer M L (s + 2)).V) : barOuter M L s (barOuter M L (s + 1) x) = 0 :=
  barOuterW_sq M (barT L s) (barFace L s) (barFace_sq L s) x

theorem barOuter_deg (M : C.RightModule) (L : C.LeftModule) (s : ℕ) (h q : ℤ)
    (x : (barLayer M L (s + 1)).V) (hx : x ∈ (barLayer M L (s + 1)).deg h q) :
    barOuter M L s x ∈ (barLayer M L s).deg (h + 1) q :=
  barOuterW_deg M (barT L s) (barFace L s) (barFace_deg L s) h q x hx

/-- The inclusion of the layer of length `s` into `barSum M L`. -/
noncomputable def barSumIncl (M : C.RightModule) (L : C.LeftModule) (s : ℕ) :
    (barLayer M L s).V →ₗ[k] (barSum M L).V :=
  GComplex.sumIncl (barLayer M L) s

theorem barSum_ext {M : C.RightModule} {L : C.LeftModule} {P : Type} [AddCommGroup P]
    [Module k P] {f g : (barSum M L).V →ₗ[k] P}
    (h : ∀ s x, f (barSumIncl M L s x) = g (barSumIncl M L s x)) : f = g :=
  GComplex.sum_ext h

theorem barSum_d_incl (M : C.RightModule) (L : C.LeftModule) (s : ℕ) (x : (barLayer M L s).V) :
    (barSum M L).d (barSumIncl M L s x) = barSumIncl M L s ((barLayer M L s).d x) :=
  GComplex.sum_d_incl (barLayer M L) s x

/-- `barFaceTotalAux` on a summand, for any decidability instance used to form the summand
inclusion. (`GComplex.sum` uses the classical instance, `barFaceLayer` the one of `ℕ`.) -/
theorem barFaceTotalAux_lof_zero [dec : DecidableEq ℕ] (M : C.RightModule) (L : C.LeftModule)
    (x : (barLayer M L 0).V) :
    barFaceTotalAux M L (DirectSum.lof k ℕ (fun s => (barLayer M L s).V) 0 x) = 0 := by
  obtain rfl : dec = instDecidableEqNat := Subsingleton.elim _ _
  simp [barFaceTotalAux, barFaceLayer]

theorem barFaceTotalAux_lof_succ [dec : DecidableEq ℕ] (M : C.RightModule) (L : C.LeftModule)
    (s : ℕ) (x : (barLayer M L (s + 1)).V) :
    barFaceTotalAux M L (DirectSum.lof k ℕ (fun s => (barLayer M L s).V) (s + 1) x) =
      DirectSum.lof k ℕ (fun s => (barLayer M L s).V) s (barOuter M L s x) := by
  obtain rfl : dec = instDecidableEqNat := Subsingleton.elim _ _
  simp [barFaceTotalAux, barFaceLayer]

theorem barFaceTotal_incl_zero (M : C.RightModule) (L : C.LeftModule) (x : (barLayer M L 0).V) :
    barFaceTotal M L (barSumIncl M L 0 x) = 0 := by
  exact barFaceTotalAux_lof_zero (dec := fun a b => Classical.propDecidable (a = b)) M L x

theorem barFaceTotal_incl_succ (M : C.RightModule) (L : C.LeftModule) (s : ℕ)
    (x : (barLayer M L (s + 1)).V) :
    barFaceTotal M L (barSumIncl M L (s + 1) x) = barSumIncl M L s (barOuter M L s x) := by
  exact barFaceTotalAux_lof_succ (dec := fun a b => Classical.propDecidable (a = b)) M L s x

/-- The total differential of the two-sided bar construction squares to zero. -/
theorem barTotal_sq (M : C.RightModule) (L : C.LeftModule) :
    ((barSum M L).d + barFaceTotal M L) ∘ₗ ((barSum M L).d + barFaceTotal M L) = 0 := by
  refine barSum_ext fun s x => ?_
  rcases s with _ | _ | s
  · simp only [LinearMap.comp_apply, LinearMap.add_apply, barSum_d_incl, barFaceTotal_incl_zero,
      add_zero, GComplex.d_d, map_zero, LinearMap.zero_apply]
  · simp only [LinearMap.comp_apply, LinearMap.add_apply, barSum_d_incl, barFaceTotal_incl_zero,
      barFaceTotal_incl_succ, map_add, add_zero, GComplex.d_d, map_zero, LinearMap.zero_apply,
      barOuter_anti, map_neg, zero_add, add_neg_cancel]
  · simp only [LinearMap.comp_apply, LinearMap.add_apply, barSum_d_incl,
      barFaceTotal_incl_succ, map_add, GComplex.d_d, map_zero, LinearMap.zero_apply,
      barOuter_anti, barOuter_sq, map_neg, zero_add, add_zero, add_neg_cancel]

/-- The total differential of the two-sided bar construction has bidegree `(1, 0)`. -/
theorem barTotal_deg (M : C.RightModule) (L : C.LeftModule) (h q : ℤ) (x : (barSum M L).V)
    (hx : x ∈ (barSum M L).deg h q) :
    ((barSum M L).d + barFaceTotal M L) x ∈ (barSum M L).deg (h + 1) q := by
  refine add_mem ((barSum M L).d_deg h q x hx) ?_
  refine GComplex.sum_deg_le (A := barLayer M L)
    (S := ((barSum M L).deg (h + 1) q).comap (barFaceTotal M L)) (fun s y hy => ?_) hx
  change barFaceTotal M L (barSumIncl M L s y) ∈ (barSum M L).deg (h + 1) q
  rcases s with _ | s
  · rw [barFaceTotal_incl_zero]
    exact zero_mem _
  · rw [barFaceTotal_incl_succ]
    exact GComplex.sumIncl_mem (barLayer M L) s (barOuter_deg M L s h q y hy)

end DGCat

end ExoticS4
