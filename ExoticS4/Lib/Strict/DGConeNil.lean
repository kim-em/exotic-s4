/-
Nilpotency of the cone perturbation (node K.3m.nil of `PLAN.md`, towards node K.3m of
`blueprint/blueprint-F.md`; paper F, l.1328-1340).
-/
module

public import ExoticS4.Lib.Strict.DGConeTwist

/-!
# Cones over a dg source: the perturbation is nilpotent

The perturbation `h ∘ L` of `DGCoeff.cone_cohomology_bijective_of_nil` (`h` the homotopy of
the even splittings, `L` the vertical defect of the twist by `e = iy ∘ f ∘ px`) is nilpotent on
every column, which makes that theorem unconditional.

The argument counts labels. The projections `p_j ∘ i_j` of the splittings (`DGLinCat.Cone.proj`)
label both ends of every arrow and the target of the value; on the cone the labels are `x`
and `y`, on the generators there is one label. An incoming `x` and an outgoing `y` have weight
`1`, all other labels weight `0`, so a labelled `s`-step cochain has weight at most `2 s + 2`.

* `DGLinCat.Cone.zsub`, `DGCoeff.ysub`: cochains vanishing on all labellings of weight `< r`.
  For `r = 2 s + 3` they vanish (`DGCoeff.ysub_eq_zero`), as the labels sum to the identity.
* `DGCoeff.dIter_sub_twist`: the defect inserts `e` once, through `ad e` on an argument, `e ·` on
  the value, or `· e` at the source. As `e = p_y e p_x`, each insertion turns an incoming `x`
  into a `y` or an outgoing `y` into an `x`, so `L` raises the filtration by one
  (`DGCoeff.coneDefect_ysub`).
* `DGLinCat.Cone.zsub_mix`, `DGCoeff.htpyCol_ysub`: the homotopy preserves the filtration.
* `DGCoeff.cone_nil`: hence `(h L)^{2 s + 3} = 0` on column `s`, and
  `DGCoeff.cone_cohomology_bijective` is Morita invariance for one cone.
-/

@[expose] public section

namespace ExoticS4.Strict

open Finset Fam Morita

variable {k : Type} [CommRing k] {I : Type}

/-! ### The vertical defect of a twist -/

namespace DGLinCat

variable {C : DGLinCat k} {W : Fam C.toLinCat}

/-- One step of the action of a twist on cochains, with arrows acting from the right:
`(adStep λ φ)(f) = λ (φ (ε f)) + φ (ε (ad f))`. -/
def adStep (e : ∀ a, C.Hom a a) (d : Fam.Hom W W) : Fam.Hom W.cofree W.cofree := fun a =>
  { toFun := fun φ a' =>
      (d a') ∘ₗ (φ a') ∘ₗ (C.sgn a a') + (φ a') ∘ₗ (C.sgn a a' ∘ₗ ad e a a')
    map_add' := fun φ ψ => by
      funext a'; ext f
      change d a' ((φ a' + ψ a') (C.sgn a a' f)) + (φ a' + ψ a') (C.sgn a a' (ad e a a' f)) =
        (d a' (φ a' (C.sgn a a' f)) + φ a' (C.sgn a a' (ad e a a' f))) +
          (d a' (ψ a' (C.sgn a a' f)) + ψ a' (C.sgn a a' (ad e a a' f)))
      simp only [LinearMap.add_apply, map_add]
      abel
    map_smul' := fun c φ => by
      funext a'; ext f
      change d a' ((c • φ a') (C.sgn a a' f)) + (c • φ a') (C.sgn a a' (ad e a a' f)) =
        c • (d a' (φ a' (C.sgn a a' f)) + φ a' (C.sgn a a' (ad e a a' f)))
      simp only [LinearMap.smul_apply, map_smul, smul_add] }

/-- The action of a twist on `s`-step cochains: `λ` on values and `ad e` on arguments. -/
def adIter (e : ∀ a, C.Hom a a) (d : Fam.Hom W W) : ∀ s, Fam.Hom (W.iter s) (W.iter s)
  | 0 => d
  | s + 1 => adStep e (adIter e d s)

theorem adIter_succ_apply (e : ∀ a, C.Hom a a) (d : Fam.Hom W W) (s : ℕ) {a a' : C.Obj}
    (φ : (W.iter (s + 1)).X a) (f : C.Hom a a') :
    adIter e d (s + 1) a φ a' f =
      adIter e d s a' (φ a' (C.sgn a a' f)) + φ a' (C.sgn a a' (ad e a a' f)) := rfl

end DGLinCat

namespace DGCoeff

open DGLinCat

variable {C : DGLinCat k} (M : DGCoeff C) {e : ∀ a, C.Hom a a}

/-- The left action of the twisting element on values. -/
def lamL (e : ∀ a, C.Hom a a) (a : C.Obj) : Fam.Hom (M.B a) (M.B a) := fun b => M.l a (e b)

/-- **The vertical defect of a twist**: the Hom differential minus the twisted one is
`ad e` on arguments with `e ·` on values, minus the right action of `e` with the sign. -/
theorem dIter_sub_twist (he : IsTwist e) (a : C.Obj) : ∀ s b (x : ((M.B a).iter s).X b),
    dIter (M.d a) s b x - dIter (C := C.twist e he) ((M.twist e he).d a) s b x =
      adIter e (M.lamL e a) s b x - iterMap (M.rho (e a)) s b (sgnIter (M.sgn a) s b x)
  | 0 => fun b x => by
    change M.d a b x - (M.d a b x - M.lam e a b x) = M.l a (e b) x - M.r b (e a) (M.sgn a b x)
    exact (sub_sub_cancel _ _).trans rfl
  | s + 1 => fun b x => by
    funext b'; ext f : 1
    have ih := dIter_sub_twist he a s b' (x b' (C.sgn b b' f))
    change (dIter (M.d a) s b' (x b' (C.sgn b b' f)) + x b' (C.sgn b b' (C.dH b b' f))) -
        (dIter (C := C.twist e he) ((M.twist e he).d a) s b' (x b' (C.sgn b b' f)) +
          x b' (C.sgn b b' (C.dH b b' f - ad e b b' f))) =
      (adIter e (M.lamL e a) s b' (x b' (C.sgn b b' f)) + x b' (C.sgn b b' (ad e b b' f))) -
        iterMap (M.rho (e a)) s b' (sgnIter (M.sgn a) s b' (x b' (C.sgn b b' f)))
    rw [map_sub, map_sub]
    linear_combination (norm := module) ih

end DGCoeff

/-! ### Labels at the occurrences of the cone -/

namespace DGLinCat.Cone

variable {C : DGLinCat k} {u : C.toLinCat.Units} {ι : I → C.Obj} {c : C.Obj} {i₁ i₂ : I}
  (H : C.Cone u (ι i₁) (ι i₂) c)

-- The full subcategory on `ι` and the cone.
set_option hygiene false in
local notation "𝒞" => C.full (Cone.obj c ι)

/-- The projection onto the summand `j` of the splitting: `p_j ∘ i_j`. On the cone `true` is
the label `x` (`ix ∘ px`) and `false` the label `y` (`iy ∘ py`). -/
def proj (o : Option I) (j : (H.splitOption o).J) : (𝒞).Hom o o :=
  (𝒞).comp o (some ((H.splitOption o).g j)) o ((H.splitOption o).p j) ((H.splitOption o).i j)

/-- The weight of an incoming label: `1` for the label `x` on the cone. -/
def inw : ∀ o, (H.splitOption o).J → ℕ
  | none, b => cond b 1 0
  | some _, _ => 0

/-- The weight of an outgoing label: `1` for the label `y` on the cone. -/
def outw : ∀ o, (H.splitOption o).J → ℕ
  | none, b => cond b 0 1
  | some _, _ => 0

theorem inw_le (o : Option I) (j : (H.splitOption o).J) : H.inw o j ≤ 1 := by
  cases o with
  | none => cases j <;> simp [inw]
  | some _ => exact Nat.zero_le _

theorem outw_le (o : Option I) (j : (H.splitOption o).J) : H.outw o j ≤ 1 := by
  cases o with
  | none => cases j <;> simp [outw]
  | some _ => exact Nat.zero_le _

theorem i_p (o : Option I) (j : (H.splitOption o).J) :
    (𝒞).comp _ o _ ((H.splitOption o).i j) ((H.splitOption o).p j) =
      (u.full (Cone.obj c ι)).one _ := by
  cases o with
  | none =>
    cases j
    · exact H.py_iy
    · exact H.px_ix
  | some i => exact (u.full (Cone.obj c ι)).one_comp _

theorem i_p_ne (o : Option I) (j j' : (H.splitOption o).J) (h : j ≠ j') :
    (𝒞).comp _ o _ ((H.splitOption o).i j) ((H.splitOption o).p j') = 0 := by
  cases o with
  | none =>
    cases j <;> cases j'
    · exact absurd rfl h
    · exact H.py_ix
    · exact H.px_iy
    · exact absurd rfl h
  | some i => exact absurd rfl h

theorem proj_sum (o : Option I) : ∑ j, H.proj o j = (u.full (Cone.obj c ι)).one o :=
  (H.splitOption o).sum

theorem proj_odd (o : Option I) (j : (H.splitOption o).J) : (𝒞).odd o o (H.proj o j) = 0 := by
  rw [proj, odd_comp_left (H.splitOption_even.p_odd o j), H.splitOption_even.i_odd o j,
    map_zero]

theorem proj_sgn (o : Option I) (j : (H.splitOption o).J) :
    (𝒞).sgn o o (H.proj o j) = H.proj o j :=
  sgn_of_odd_eq (H.proj_odd o j)

theorem proj_p (o : Option I) (j : (H.splitOption o).J) :
    (𝒞).comp _ o o (H.proj o j) ((H.splitOption o).p j) = (H.splitOption o).p j := by
  rw [proj, (𝒞).assoc, H.i_p, (u.full (Cone.obj c ι)).comp_one]

theorem proj_proj (o : Option I) (j : (H.splitOption o).J) :
    (𝒞).comp o o o (H.proj o j) (H.proj o j) = H.proj o j := by
  rw [proj, (𝒞).assoc, ← (𝒞).assoc
    ((H.splitOption o).i j) ((H.splitOption o).p j) ((H.splitOption o).i j), H.i_p,
    (u.full (Cone.obj c ι)).one_comp]

theorem twist_proj_x :
    (𝒞).comp none none none (H.twistArrow none) (H.proj none true) = H.twistArrow none := by
  change C.comp c c c (C.comp c (ι i₂) c H.iy (C.comp c (ι i₁) (ι i₂) H.f H.px))
    (C.comp c (ι i₁) c H.ix H.px) =
      C.comp c (ι i₂) c H.iy (C.comp c (ι i₁) (ι i₂) H.f H.px)
  simp only [C.assoc]
  rw [← C.assoc H.px H.ix H.px, H.px_ix, u.one_comp]

theorem twist_proj_y : (𝒞).comp none none none (H.twistArrow none) (H.proj none false) = 0 := by
  change C.comp c c c (C.comp c (ι i₂) c H.iy (C.comp c (ι i₁) (ι i₂) H.f H.px))
    (C.comp c (ι i₂) c H.iy H.py) = 0
  simp only [C.assoc]
  rw [← C.assoc H.py H.iy H.px, H.px_iy]
  simp

theorem proj_x_twist : (𝒞).comp none none none (H.proj none true) (H.twistArrow none) = 0 := by
  change C.comp c c c (C.comp c (ι i₁) c H.ix H.px)
    (C.comp c (ι i₂) c H.iy (C.comp c (ι i₁) (ι i₂) H.f H.px)) = 0
  simp only [C.assoc]
  rw [← C.assoc _ H.iy H.px, H.px_iy]
  simp

theorem proj_y_twist :
    (𝒞).comp none none none (H.proj none false) (H.twistArrow none) = H.twistArrow none := by
  change C.comp c c c (C.comp c (ι i₂) c H.iy H.py)
    (C.comp c (ι i₂) c H.iy (C.comp c (ι i₁) (ι i₂) H.f H.px)) =
      C.comp c (ι i₂) c H.iy (C.comp c (ι i₁) (ι i₂) H.f H.px)
  simp only [C.assoc]
  rw [← C.assoc _ H.iy H.py, H.py_iy, u.one_comp]

/-! ### The label filtration on cochains -/

variable {W : Fam (𝒞).toLinCat}
  (lW : ∀ {b b' : Option I}, (𝒞).Hom b b' →ₗ[k] W.X b →ₗ[k] W.X b')

/-- Evaluation of a one-step cochain at an arrow. -/
def evalAt {V : Fam (𝒞).toLinCat} {a a' : Option I} (g : (𝒞).Hom a a') :
    V.cofree.X a →ₗ[k] V.X a' where
  toFun φ := φ a' g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The label filtration**: `s`-step cochains which vanish on every choice of labels of
total weight `< r`. A label is chosen at both ends of every arrow by the projections `proj`;
outgoing labels are read from the left action `lW` on values. The weight counts incoming `x`
and outgoing `y`. -/
def zsub : ℕ → ∀ (s : ℕ) (a : Option I), Submodule k ((W.iter s).X a)
  | r, 0, b => ⨅ (j : (H.splitOption b).J) (_ : H.outw b j < r), LinearMap.ker (lW (H.proj b j))
  | r, s + 1, a => ⨅ (jo : (H.splitOption a).J) (a' : Option I) (ji : (H.splitOption a').J)
      (g : (𝒞).Hom a a') (_ : (𝒞).comp a a' a' (H.proj a' ji) g = g)
      (_ : (𝒞).comp a a a' g (H.proj a jo) = g),
      (zsub (r - (H.outw a jo + H.inw a' ji)) s a').comap (evalAt g)

theorem mem_zsub_zero {r : ℕ} {b : Option I} {x : W.X b} :
    x ∈ H.zsub lW r 0 b ↔ ∀ j, H.outw b j < r → lW (H.proj b j) x = 0 := by
  change x ∈ (⨅ (j : (H.splitOption b).J) (_ : H.outw b j < r),
    LinearMap.ker (lW (H.proj b j)) : Submodule k (W.X b)) ↔ _
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]

theorem mem_zsub_succ {r s : ℕ} {a : Option I} {φ : (W.iter (s + 1)).X a} :
    φ ∈ H.zsub lW r (s + 1) a ↔ ∀ jo a' ji (g : (𝒞).Hom a a'),
      (𝒞).comp a a' a' (H.proj a' ji) g = g → (𝒞).comp a a a' g (H.proj a jo) = g →
        φ a' g ∈ H.zsub lW (r - (H.outw a jo + H.inw a' ji)) s a' := by
  rw [zsub]
  simp only [Submodule.mem_iInf]
  rfl

theorem zsub_mono : ∀ {r r' : ℕ} (s : ℕ) (a : Option I), r' ≤ r →
    H.zsub lW r s a ≤ H.zsub lW r' s a
  | r, r', 0, b, h => fun x hx => (H.mem_zsub_zero lW).2 fun j hj =>
      (H.mem_zsub_zero lW).1 hx j (by omega)
  | r, r', s + 1, a, h => fun φ hφ => (H.mem_zsub_succ lW).2 fun jo a' ji g h1 h2 =>
      zsub_mono s a' (by omega) ((H.mem_zsub_succ lW).1 hφ jo a' ji g h1 h2)

theorem zsub_zero_top : ∀ (s : ℕ) (a : Option I) (x : (W.iter s).X a), x ∈ H.zsub lW 0 s a
  | 0, b, x => (H.mem_zsub_zero lW).2 fun j hj => absurd hj (Nat.not_lt_zero _)
  | s + 1, a, φ => (H.mem_zsub_succ lW).2 fun jo a' ji g _ _ => by
      rw [Nat.zero_sub]
      exact zsub_zero_top s a' _

/-- Pure arrows decompose a general one. -/
theorem sum_proj_comp {a a' : Option I} (g : (𝒞).Hom a a') :
    g = ∑ ji, ∑ jo,
      (𝒞).comp a a' a' (H.proj a' ji) ((𝒞).comp a a a' g (H.proj a jo)) := by
  conv_lhs => rw [← (u.full (Cone.obj c ι)).one_comp g, ← (u.full (Cone.obj c ι)).comp_one g,
    ← H.proj_sum a', ← H.proj_sum a]
  simp only [map_sum, LinearMap.sum_apply]
  exact Finset.sum_comm

theorem pure_left {a a' : Option I} (ji : (H.splitOption a').J) (g : (𝒞).Hom a a') :
    (𝒞).comp a a' a' (H.proj a' ji) ((𝒞).comp a a' a' (H.proj a' ji) g) =
      (𝒞).comp a a' a' (H.proj a' ji) g := by
  rw [← (𝒞).assoc, H.proj_proj]

theorem pure_right {a a' : Option I} (jo : (H.splitOption a).J) (g : (𝒞).Hom a a') :
    (𝒞).comp a a a' ((𝒞).comp a a a' g (H.proj a jo)) (H.proj a jo) =
      (𝒞).comp a a a' g (H.proj a jo) := by
  rw [(𝒞).assoc, H.proj_proj]

theorem eq_zero_of_mem_zsub_zero
    (hl : ∀ b (x : W.X b), lW ((u.full (Cone.obj c ι)).one b) x = x) {b : Option I} (x : W.X b)
    (hx : x ∈ H.zsub lW 2 0 b) : x = 0 := by
  rw [← hl b x, ← H.proj_sum b, map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun j _ =>
    (H.mem_zsub_zero lW).1 hx j (by have := H.outw_le b j; omega)

/-- Cochains vanishing on all labels of weight `< 2 s + 2` vanish. -/
theorem eq_zero_of_mem_zsub (hl : ∀ b (x : W.X b), lW ((u.full (Cone.obj c ι)).one b) x = x) :
    ∀ (s : ℕ) (a : Option I) (x : (W.iter s).X a), x ∈ H.zsub lW (2 * s + 2) s a → x = 0
  | 0, b, x, hx => H.eq_zero_of_mem_zsub_zero lW hl x hx
  | s + 1, a, φ, hφ => by
    funext a'; ext g : 1
    change φ a' g = 0
    rw [H.sum_proj_comp g, map_sum]
    refine Finset.sum_eq_zero fun ji _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun jo _ => ?_
    have h := (H.mem_zsub_succ lW).1 hφ jo a' ji
      ((𝒞).comp a a' a' (H.proj a' ji)
        ((𝒞).comp a a a' g (H.proj a jo))) (H.pure_left ji _) (by
      rw [(𝒞).assoc, H.pure_right])
    refine eq_zero_of_mem_zsub hl s a' _ (H.zsub_mono lW s a' ?_ h)
    have := H.outw_le a jo
    have := H.inw_le a' ji
    omega

/-! ### Operations on the label filtration -/

theorem proj_some (i : I) (j : (H.splitOption (some i)).J) :
    H.proj (some i) j = (u.full (Cone.obj c ι)).one (some i) :=
  (u.full (Cone.obj c ι)).one_comp _

theorem pure_sgn_left {a a' : Option I} {ji : (H.splitOption a').J} {g : (𝒞).Hom a a'}
    (h : (𝒞).comp a a' a' (H.proj a' ji) g = g) :
    (𝒞).comp a a' a' (H.proj a' ji) ((𝒞).sgn a a' g) =
      (𝒞).sgn a a' g := by
  conv_lhs => rw [← H.proj_sgn a' ji]
  rw [← sgn_comp, h]

theorem pure_sgn_right {a a' : Option I} {jo : (H.splitOption a).J} {g : (𝒞).Hom a a'}
    (h : (𝒞).comp a a a' g (H.proj a jo) = g) :
    (𝒞).comp a a a' ((𝒞).sgn a a' g) (H.proj a jo) =
      (𝒞).sgn a a' g := by
  conv_lhs => rw [← H.proj_sgn a jo]
  rw [← sgn_comp, h]

/-- Maps of values commuting with the labels preserve the filtration. -/
theorem zsub_iterMap {W' : Fam (𝒞).toLinCat}
    (lW' : ∀ {b b' : Option I}, (𝒞).Hom b b' →ₗ[k] W'.X b →ₗ[k] W'.X b')
    (R : Fam.Hom W W') (hR : ∀ b j x, R b (lW (H.proj b j) x) = lW' (H.proj b j) (R b x)) :
    ∀ r s a x, x ∈ H.zsub lW r s a → iterMap R s a x ∈ H.zsub lW' r s a
  | _, 0, b, x, hx => (H.mem_zsub_zero lW').2 fun j hj =>
      (hR b j x).symm.trans ((congrArg (R b) ((H.mem_zsub_zero lW).1 hx j hj)).trans (map_zero _))
  | _, s + 1, _, _, hφ => (H.mem_zsub_succ lW').2 fun jo a' ji g h1 h2 =>
      zsub_iterMap lW' R hR _ s a' _ ((H.mem_zsub_succ lW).1 hφ jo a' ji g h1 h2)

/-- Sign involutions commuting with the labels preserve the filtration. -/
theorem zsub_sgnIter (e : Fam.Hom W W)
    (he : ∀ b j x, e b (lW (H.proj b j) x) = lW (H.proj b j) (e b x)) :
    ∀ r s a x, x ∈ H.zsub lW r s a → sgnIter e s a x ∈ H.zsub lW r s a
  | r, 0, b, x, hx => H.zsub_iterMap lW lW e he r 0 b x hx
  | _, s + 1, _, _, hφ => (H.mem_zsub_succ lW).2 fun jo a' ji _ h1 h2 =>
      zsub_sgnIter e he _ s a' _ ((H.mem_zsub_succ lW).1 hφ jo a' ji _ (H.pure_sgn_left h1)
        (H.pure_sgn_right h2))

theorem twist_left_zero (o : Option I) (j : (H.splitOption o).J) (h : H.inw o j = 0) :
    (𝒞).comp o o o (H.twistArrow o) (H.proj o j) = 0 := by
  cases o with
  | none =>
    cases j
    · exact H.twist_proj_y
    · exact absurd h (by simp [inw])
  | some i =>
    rw [show H.twistArrow (some i) = 0 from rfl, map_zero, LinearMap.zero_apply]

theorem twist_right_zero (o : Option I) (j : (H.splitOption o).J) (h : H.outw o j = 0) :
    (𝒞).comp o o o (H.proj o j) (H.twistArrow o) = 0 := by
  cases o with
  | none =>
    cases j
    · exact absurd h (by simp [outw])
    · exact H.proj_x_twist
  | some i => exact map_zero _

theorem twist_left_label (o : Option I) : ∃ j : (H.splitOption o).J, H.inw o j = 0 ∧
    (𝒞).comp o o o (H.proj o j) (H.twistArrow o) = H.twistArrow o := by
  cases o with
  | none => exact ⟨false, rfl, H.proj_y_twist⟩
  | some i => exact ⟨(), rfl, map_zero _⟩

theorem twist_right_label (o : Option I) : ∃ j : (H.splitOption o).J, H.outw o j = 0 ∧
    (𝒞).comp o o o (H.twistArrow o) (H.proj o j) = H.twistArrow o := by
  cases o with
  | none => exact ⟨true, rfl, H.twist_proj_x⟩
  | some i => exact ⟨(), rfl, by
      rw [show H.twistArrow (some i) = 0 from rfl, map_zero, LinearMap.zero_apply]⟩

/-- The left action of the twisting element raises the filtration on values. -/
theorem zsub_lamL
    (hl : ∀ {b b' b'' : Option I} (g : (𝒞).Hom b b')
      (g' : (𝒞).Hom b' b'') (x : W.X b),
      lW g' (lW g x) = lW ((𝒞).comp b b' b'' g' g) x)
    (r : ℕ) (b : Option I) (x : W.X b) (hx : x ∈ H.zsub lW r 0 b) :
    lW (H.twistArrow b) x ∈ H.zsub lW (r + 1) 0 b := by
  refine (H.mem_zsub_zero lW).2 fun j hj => ?_
  rw [hl]
  by_cases h0 : H.outw b j = 0
  · rw [H.twist_right_zero b j h0, map_zero, LinearMap.zero_apply]
  obtain ⟨j', hj', he⟩ := H.twist_right_label b
  rw [← he, ← (𝒞).assoc, ← hl, (H.mem_zsub_zero lW).1 hx j' (by
    have := H.outw_le b j; omega), map_zero]

/-- **One insertion of the twisting element raises the filtration**, on arguments through
`ad e` and on values through `d`. -/
theorem zsub_adIter (d : Fam.Hom W W)
    (hd : ∀ r b (x : W.X b), x ∈ H.zsub lW r 0 b → d b x ∈ H.zsub lW (r + 1) 0 b) :
    ∀ r s a x, x ∈ H.zsub lW r s a → adIter H.twistArrow d s a x ∈ H.zsub lW (r + 1) s a
  | r, 0, b, x, hx => hd r b x hx
  | r, s + 1, a, φ, hφ => (H.mem_zsub_succ lW).2 fun jo a' ji g h1 h2 => by
    have hm := (H.mem_zsub_succ lW).1 hφ
    change adIter H.twistArrow d s a' (φ a' ((𝒞).sgn a a' g)) +
      φ a' ((𝒞).sgn a a' (ad H.twistArrow a a' g)) ∈ _
    refine add_mem (H.zsub_mono lW s a' (by omega) (zsub_adIter d hd _ s a' _
      (hm jo a' ji _ (H.pure_sgn_left h1) (H.pure_sgn_right h2)))) ?_
    rw [ad_apply, map_sub, map_sub]
    refine sub_mem ?_ ?_
    · by_cases h0 : H.inw a' ji = 0
      · rw [← h1, ← (𝒞).assoc, H.twist_left_zero a' ji h0, map_zero,
          LinearMap.zero_apply, map_zero, map_zero]
        exact zero_mem _
      obtain ⟨j', hj', he⟩ := H.twist_left_label a'
      have := hm jo a' j' _ (H.pure_sgn_left (g := (𝒞).comp a a' a'
        (H.twistArrow a') g) (by rw [← (𝒞).assoc, he]))
        (H.pure_sgn_right (by rw [(𝒞).assoc, h2]))
      exact H.zsub_mono lW s a' (by have := H.inw_le a' ji; omega) this
    · by_cases h0 : H.outw a jo = 0
      · rw [← pure_sgn_right H h2, (𝒞).assoc, H.twist_right_zero a jo h0,
          map_zero, map_zero, map_zero]
        exact zero_mem _
      obtain ⟨j', hj', he⟩ := H.twist_right_label a
      have := hm j' a' ji _ (H.pure_sgn_left (g := (𝒞).comp a a a'
        ((𝒞).sgn a a' g) (H.twistArrow a))
          (by rw [← (𝒞).assoc, H.pure_sgn_left h1]))
        (H.pure_sgn_right (by rw [(𝒞).assoc, he]))
      exact H.zsub_mono lW s a' (by have := H.outw_le a jo; omega) this

/-- The mixed operator of the homotopy loses at most the incoming label at the source. -/
theorem zsub_mix : ∀ r s (a : Option I) (j : (H.splitOption a).J)
    (ψ : (W.iter (s + 1)).X (some ((H.splitOption a).g j))),
    ψ ∈ H.zsub lW r (s + 1) (some ((H.splitOption a).g j)) →
      mix H.splitOption W s a j ψ ∈ H.zsub lW (r - H.inw a j) s a := by
  have hp : ∀ r s (a : Option I) (j : (H.splitOption a).J)
      (ψ : (W.iter (s + 1)).X (some ((H.splitOption a).g j))),
      ψ ∈ H.zsub lW r (s + 1) (some ((H.splitOption a).g j)) →
        ψ a ((H.splitOption a).p j) ∈ H.zsub lW (r - H.inw a j) s a := by
    intro r s a j ψ hψ
    have : Unique (H.splitOption (some ((H.splitOption a).g j))).J := inferInstanceAs (Unique Unit)
    have h := (H.mem_zsub_succ lW).1 hψ default a j _ (H.proj_p a j) (by
      rw [H.proj_some, (u.full (Cone.obj c ι)).comp_one])
    exact H.zsub_mono lW s a (by
      have : H.outw (some ((H.splitOption a).g j)) default = 0 := rfl
      omega) h
  intro r s
  induction s generalizing r with
  | zero => exact hp r 0
  | succ s ih =>
    intro a j ψ hψ
    refine (H.mem_zsub_succ lW).2 fun jo a' ji g h1 h2 => ?_
    rw [Coeff.mix_succ_apply]
    refine sub_mem ((H.mem_zsub_succ lW).1 (hp r (s + 1) a j ψ hψ) jo a' ji g h1 h2)
      (Submodule.sum_mem _ fun j' _ => ?_)
    by_cases hne : j' = ji
    · subst hne
      have : Unique (H.splitOption (some ((H.splitOption a).g j))).J :=
        inferInstanceAs (Unique Unit)
      have : Unique (H.splitOption (some ((H.splitOption a').g j'))).J :=
        inferInstanceAs (Unique Unit)
      have h := (H.mem_zsub_succ lW).1 hψ default _ default (arr H.splitOption j j' g)
        (by rw [H.proj_some, (u.full (Cone.obj c ι)).one_comp])
        (by rw [H.proj_some, (u.full (Cone.obj c ι)).comp_one])
      have h3 : H.outw (some ((H.splitOption a).g j)) default = 0 := rfl
      have h4 : H.inw (some ((H.splitOption a').g j')) default = 0 := rfl
      exact H.zsub_mono lW s a' (by omega) (ih _ a' j' _ h)
    · have h0 : arr H.splitOption j j' g = 0 := by
        rw [arr_apply, ← h1, proj, (𝒞).assoc,
          (𝒞).assoc, ← (𝒞).assoc _
            ((H.splitOption a').p ji) ((H.splitOption a').i j'), H.i_p_ne a' j' ji hne,
          map_zero, LinearMap.zero_apply]
      rw [h0, map_zero, map_zero]
      exact zero_mem _

end DGLinCat.Cone

namespace DGLinCat

theorem adIter_iterMap {C : DGLinCat k} {W W' : Fam C.toLinCat} (e : ∀ a, C.Hom a a)
    (d : Fam.Hom W W) (d' : Fam.Hom W' W') (R : Fam.Hom W W')
    (h : ∀ b x, R b (d b x) = d' b (R b x)) :
    ∀ s b x, iterMap R s b (adIter e d s b x) = adIter e d' s b (iterMap R s b x)
  | 0 => h
  | s + 1 => fun b x => by
    funext b'; ext f : 1
    change iterMap R s b' (adIter e d s b' (x b' (C.sgn b b' f)) +
        x b' (C.sgn b b' (ad e b b' f))) =
      adIter e d' s b' (iterMap R s b' (x b' (C.sgn b b' f))) +
        iterMap R s b' (x b' (C.sgn b b' (ad e b b' f)))
    rw [map_add, adIter_iterMap e d d' R h s]

end DGLinCat

/-! ### The perturbation of a cone is nilpotent -/

namespace DGCoeff

open DGLinCat

variable {C : DGLinCat k} (M : DGCoeff C) {u : C.toLinCat.Units} {ι : I → C.Obj} {c : C.Obj}
  {i₁ i₂ : I} (H : C.Cone u (ι i₁) (ι i₂) c)

/-- **The label filtration on columns**: cochains `φ` such that `φ a · p_j ∘ i_j` vanishes on
every choice of labels of total weight `< r`, the label `j` at the source counted as incoming. -/
def ysub (r s : ℕ) : Submodule k ((M.restrict (Cone.obj c ι)).Col s) :=
  ⨅ (a : Option I) (j : (H.splitOption a).J),
    (H.zsub ((M.restrict (Cone.obj c ι)).l a) (r - H.inw a j) s a).comap
      (iterMap ((M.restrict (Cone.obj c ι)).rho (H.proj a j)) s a ∘ₗ LinearMap.proj a)

theorem mem_ysub {r s : ℕ} {φ : (M.restrict (Cone.obj c ι)).Col s} :
    φ ∈ M.ysub H r s ↔
      ∀ a j, iterMap ((M.restrict (Cone.obj c ι)).rho (H.proj a j)) s a (φ a) ∈
      H.zsub ((M.restrict (Cone.obj c ι)).l a) (r - H.inw a j) s a := by
  simp only [ysub, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

theorem zsub_rho {a a' : Option I} (f : (C.full (Cone.obj c ι)).Hom a a') {r s : ℕ}
    {b : Option I} {x : (((M.restrict (Cone.obj c ι)).B a').iter s).X b}
    (hx : x ∈ H.zsub ((M.restrict (Cone.obj c ι)).l a') r s b) :
    iterMap ((M.restrict (Cone.obj c ι)).rho f) s b x ∈
      H.zsub ((M.restrict (Cone.obj c ι)).l a) r s b :=
  H.zsub_iterMap _ _ ((M.restrict (Cone.obj c ι)).rho f)
    (fun b j x => ((M.restrict (Cone.obj c ι)).l_r f (H.proj b j) x).symm) r s b x hx

theorem zsub_sgn {a : Option I} {r s : ℕ} {b : Option I}
    {x : (((M.restrict (Cone.obj c ι)).B a).iter s).X b}
    (hx : x ∈ H.zsub ((M.restrict (Cone.obj c ι)).l a) r s b) :
    sgnIter ((M.restrict (Cone.obj c ι)).sgn a) s b x ∈
      H.zsub ((M.restrict (Cone.obj c ι)).l a) r s b :=
  H.zsub_sgnIter _ ((M.restrict (Cone.obj c ι)).sgn a)
    (fun b j x => ((M.restrict (Cone.obj c ι)).sgn_l a (H.proj b j) x).trans (by
      rw [H.proj_sgn])) r s b x hx

theorem iterMap_rho_zero_apply {a a' : C.Obj} (s : ℕ) (b : C.Obj) (x : ((M.B a').iter s).X b) :
    iterMap (M.rho (0 : C.Hom a a')) s b x = 0 := by
  rw [M.rho_zero, iterMap_zero]
  rfl

/-- The homotopy preserves the label filtration. -/
theorem htpyCol_ysub (hu : M.Unital u) {r s : ℕ} (φ : (M.restrict (Cone.obj c ι)).Col (s + 1))
    (hφ : φ ∈ M.ysub H r (s + 1)) :
    (M.restrict (Cone.obj c ι)).htpyCol H.splitOption s φ ∈ M.ysub H r s := by
  refine (M.mem_ysub H).2 fun a j => ?_
  rw [htpyCol_apply, map_sum]
  refine Submodule.sum_mem _ fun j' _ => ?_
  rw [(M.restrict (Cone.obj c ι)).iterMap_rho_rho]
  by_cases hj : j' = j
  · subst hj
    rw [show (C.full (Cone.obj c ι)).comp a a _ ((H.splitOption a).i j') (H.proj a j') =
        (H.splitOption a).i j' by
      rw [Cone.proj, ← (C.full (Cone.obj c ι)).assoc, H.i_p, (u.full (Cone.obj c ι)).one_comp]]
    have : Unique (H.splitOption (some ((H.splitOption a).g j'))).J :=
      inferInstanceAs (Unique Unit)
    have h := (M.mem_ysub H).1 hφ (some ((H.splitOption a).g j')) default
    rw [H.proj_some, iterMap_rho_one (Unital.restrict hu)] at h
    exact M.zsub_rho H _ (H.zsub_mix _ r s a j' _ h)
  · rw [show (C.full (Cone.obj c ι)).comp a a _ ((H.splitOption a).i j') (H.proj a j) = 0 by
      rw [Cone.proj, ← (C.full (Cone.obj c ι)).assoc, H.i_p_ne a j' j hj, map_zero,
        LinearMap.zero_apply], iterMap_rho_zero_apply]
    exact zero_mem _

/-- The vertical defect of a cone raises the label filtration. -/
theorem coneDefect_ysub {r s : ℕ} (φ : (M.restrict (Cone.obj c ι)).Col s)
    (hφ : φ ∈ M.ysub H r s) : M.coneDefect H s φ ∈ M.ysub H (r + 1) s := by
  refine (M.mem_ysub H).2 fun a j => ?_
  have e : M.coneDefect H s φ a =
      adIter H.twistArrow ((M.restrict (Cone.obj c ι)).lamL H.twistArrow a) s a (φ a) -
        iterMap ((M.restrict (Cone.obj c ι)).rho (H.twistArrow a)) s a
          (sgnIter ((M.restrict (Cone.obj c ι)).sgn a) s a (φ a)) :=
    (M.restrict (Cone.obj c ι)).dIter_sub_twist H.isTwist a s a (φ a)
  rw [e, map_sub, adIter_iterMap H.twistArrow ((M.restrict (Cone.obj c ι)).lamL H.twistArrow a)
    ((M.restrict (Cone.obj c ι)).lamL H.twistArrow a)
    ((M.restrict (Cone.obj c ι)).rho (H.proj a j))
    (fun b x => ((M.restrict (Cone.obj c ι)).l_r (H.proj a j) (H.twistArrow b) x).symm),
    (M.restrict (Cone.obj c ι)).iterMap_rho_rho]
  have hx := (M.mem_ysub H).1 hφ a j
  refine sub_mem (H.zsub_mono _ s a (by omega) (H.zsub_adIter _ _ (fun r b x hx =>
    H.zsub_lamL _ (fun g g' x => (M.restrict (Cone.obj c ι)).l_l a g g' x) r b x hx) _ s a _ hx))
    ?_
  by_cases h0 : H.inw a j = 0
  · rw [H.twist_left_zero a j h0, iterMap_rho_zero_apply]
    exact zero_mem _
  obtain ⟨j', hj', he⟩ := H.twist_left_label a
  rw [← he, ← (M.restrict (Cone.obj c ι)).iterMap_rho_rho,
    ← (M.restrict (Cone.obj c ι)).iterMap_rho_rho, ← H.proj_sgn a j', ← sgnIter_rho]
  have := (M.mem_ysub H).1 hφ a j'
  exact H.zsub_mono _ s a (by have := H.inw_le a j; omega)
    (M.zsub_rho H _ (M.zsub_rho H _ (M.zsub_sgn H this)))

/-- The images of the perturbation series lie in the label filtration. -/
theorem pertImage_le_ysub (hu : M.Unital u) : ∀ m s,
    (M.restrict (Cone.obj c ι)).tower.pertImage
      ((M.restrict (Cone.obj c ι)).htpyCol H.splitOption)
      (M.coneDefect H) m s ≤ M.ysub H m s
  | 0, s => fun φ _ => (M.mem_ysub H).2 fun a j => by
      rw [Nat.zero_sub]
      exact H.zsub_zero_top _ s a _
  | m + 1, s => Submodule.map_le_iff_le_comap.2 fun φ hφ =>
      M.htpyCol_ysub H hu _ (M.coneDefect_ysub H _ (pertImage_le_ysub hu m (s + 1) hφ))

theorem ysub_eq_zero (hu : M.Unital u) (s : ℕ) (φ : (M.restrict (Cone.obj c ι)).Col s)
    (hφ : φ ∈ M.ysub H (2 * s + 3) s) : φ = 0 := by
  funext a
  change φ a = 0
  rw [← iterMap_rho_one (Unital.restrict hu) a s a (φ a), ← H.proj_sum a,
    ← (M.restrict (Cone.obj c ι)).iterMap_rho_sum]
  exact Finset.sum_eq_zero fun j _ => H.eq_zero_of_mem_zsub _
    (fun b x => (Unital.restrict hu).l_one a b x) s a _
    (H.zsub_mono _ s a (by have := H.inw_le a j; omega) ((M.mem_ysub H).1 hφ a j))

/-- **The perturbation of a cone is nilpotent**: `(h L)^{2 s + 3}` vanishes on column `s`. -/
theorem cone_nil (hu : M.Unital u) (s : ℕ) :
    ∃ N, (M.restrict (Cone.obj c ι)).tower.pertImage
      ((M.restrict (Cone.obj c ι)).htpyCol H.splitOption) (M.coneDefect H) N s = ⊥ :=
  ⟨2 * s + 3, eq_bot_iff.2 fun φ hφ =>
    (Submodule.mem_bot k).2 (M.ysub_eq_zero H hu s φ (M.pertImage_le_ysub H hu _ s hφ))⟩

variable {M} in
/-- **Morita invariance for a cone**: the cohomology of the Hochschild complex over the full
subcategory on `ι` and the cone `c` agrees with that over `ι`. -/
theorem cone_cohomology_bijective (H : C.Cone u (ι i₁) (ι i₂) c) (hu : M.Unital u)
    (hone : ∀ a, u.one a ∈ C.degH a a 0) (n : ℤ) :
    Function.Bijective (((M.restrict (Cone.obj c ι)).restrictMap some).cohomology n) :=
  cone_cohomology_bijective_of_nil H hu hone (M.cone_nil H hu) n

end DGCoeff

end ExoticS4.Strict
