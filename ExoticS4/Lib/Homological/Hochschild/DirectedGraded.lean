/-
Relative normalized Hochschild homology for finite idempotent-split nonnegatively graded
algebras: length ≤ weight, idempotent corner cycle vanishing, directed (triangular) algebras,
and weight-zero concentration (Paper X Prop. 7.2(1) / l. 1761–1768 & 3982–4007).
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Relative normalized Hochschild homology of graded idempotent-split algebras

We model a finite idempotent-split nonnegatively graded `k`-algebra `A` (`IdempotentSplitAlg k ι`)
as a nonnegatively graded `k`-linear category on object set `ι` whose weight-0 endomorphisms are
`k` (`A_0(i, i) ≃ₗ[k] k`) and whose weight-0 off-diagonal morphism spaces vanish
(`Subsingleton (A_0(i, j))` for `i ≠ j`).

For each homological degree `p : ℕ` and internal weight `q : ℕ`, we construct the relative
normalized Hochschild chain module `Chains A p q` (cyclic `(p + 1)`-tuples `a₀ ⊗ a₁ ⊗ … ⊗ a_p`
of total weight `q` with `wt a_r ≥ 1` for all `r ≥ 1`), the weight-preserving Hochschild boundary
`b A p q : Chains A (p + 1) q →ₗ[k] Chains A p q`, and the resulting homology `HH A p q`.

## Main results

* `boundary_comp_boundary`: `b A p q ∘ₗ b A (p + 1) q = 0`.
* `chains_subsingleton_of_weight_lt_length`: `q < p → Subsingleton (Chains A p q)`
  (length ≤ weight, Paper X l. 3982–3988, `blueprint/notes-B-sec6-7.md` §C.3(b)).
* `no_top_length_cycles_of_hh_zero`, `cornerIncl_injective`,
  `corner_subcomplex_no_top_length_cycles`, `corner_hh_top_subsingleton`:
  if `HH_{m+1}(A)_{m+1} = 0`, then `A` and every idempotent corner `corner A S` have no nonzero
  length-`(m + 1)` cycles in weight `m + 1`, so `HH_{m+1}(corner A S)_{m+1} = 0` (§C.3(b)).
* `directed_positive_chains_subsingleton`, `directed_zero_pos_chains_subsingleton`,
  `directedHHEquiv`: for a directed algebra, all chains outside `(p, q) = (0, 0)` vanish and
  `HH_0(A)_0 ≃ₗ[k] (ι → k)` (§C.3(c)).
* `weight_zero_positive_chains_subsingleton`, `weightZeroHHEquiv`: for any idempotent-split
  nonnegatively graded algebra `A`, weight-0 chains vanish for `p ≥ 1` and
  `HH_0(A)_0 ≃ₗ[k] (ι → k)` (Paper X l. 1761–1768, `blueprint/notes-A-sec4-5.md` §C4).
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Hochschild.DirectedGraded

universe u v w

/-! ### Finite idempotent-split nonnegatively graded algebras -/

/-- A nonnegatively graded `k`-linear category on object set `ι` modeling an idempotent-split
graded `k`-algebra `A` with `A_0 ≃ ∏_{i ∈ ι} k · e_i`. -/
structure IdempotentSplitAlg (k : Type u) [CommRing k] (ι : Type v) where
  /-- Homogeneous morphism space `A_q(i, j) = e_i A_q e_j` of weight `q : ℕ`. -/
  hom : ι → ι → ℕ → Type w
  /-- Additive group structure on each homogeneous morphism space. -/
  addCommGroup : ∀ i j q, AddCommGroup (hom i j q)
  /-- `k`-module structure on each homogeneous morphism space. -/
  module : ∀ i j q, Module k (hom i j q)
  /-- Graded `k`-bilinear composition `A_{q₁}(i, j) × A_{q₂}(j, l) → A_{q₁ + q₂}(i, l)`. -/
  comp : ∀ {i j l q₁ q₂}, hom i j q₁ →ₗ[k] hom j l q₂ →ₗ[k] hom i l (q₁ + q₂)
  /-- Associativity of composition up to `(q₁ + q₂) + q₃ = q₁ + (q₂ + q₃)`. -/
  comp_assoc : ∀ {i j l m q₁ q₂ q₃}
    (f : hom i j q₁) (g : hom j l q₂) (h : hom l m q₃),
    comp (comp f g) h ≍ comp f (comp g h)
  /-- Weight-0 endomorphisms of each object are canonically `k`. -/
  weightZeroDiag : ∀ i, hom i i 0 ≃ₗ[k] k
  /-- Weight-0 morphisms between distinct objects vanish. -/
  weightZeroOff : ∀ {i j}, i ≠ j → Subsingleton (hom i j 0)

attribute [instance] IdempotentSplitAlg.addCommGroup IdempotentSplitAlg.module

variable {k : Type u} [CommRing k] {ι : Type v}

namespace IdempotentSplitAlg

variable (A : IdempotentSplitAlg k ι)

/-- Transport a homogeneous morphism along equalities of endpoints and weight. -/
def castHom {i i' j j' q q'} (hi : i = i') (hj : j = j') (hq : q = q')
    (f : A.hom i j q) : A.hom i' j' q' := by
  subst hi hj hq; exact f

theorem castHom_heq {i i' j j' q q'} (hi : i = i') (hj : j = j') (hq : q = q')
    (f : A.hom i j q) : A.castHom hi hj hq f ≍ f := by
  subst hi hj hq; rfl

theorem castHom_add {i i' j j' q q'} (hi : i = i') (hj : j = j') (hq : q = q')
    (f g : A.hom i j q) :
    A.castHom hi hj hq (f + g) = A.castHom hi hj hq f + A.castHom hi hj hq g := by
  subst hi hj hq; rfl

theorem castHom_smul {i i' j j' q q'} (hi : i = i') (hj : j = j') (hq : q = q')
    (c : k) (f : A.hom i j q) :
    A.castHom hi hj hq (c • f) = c • A.castHom hi hj hq f := by
  subst hi hj hq; rfl

theorem comp_heq {i i' j j' l l' q₁ q₁' q₂ q₂'}
    (hi : i = i') (hj : j = j') (hl : l = l') (hq₁ : q₁ = q₁') (hq₂ : q₂ = q₂')
    {f : A.hom i j q₁} {f' : A.hom i' j' q₁'}
    {g : A.hom j l q₂} {g' : A.hom j' l' q₂'}
    (hf : f ≍ f') (hg : g ≍ g') :
    A.comp f g ≍ A.comp f' g' := by
  subst hi hj hl hq₁ hq₂
  rw [eq_of_heq hf, eq_of_heq hg]

end IdempotentSplitAlg

/-! ### Cyclic index combinatorics -/

/-- Cyclic successor on `Fin n`. -/
def next {n : ℕ} (r : Fin n) : Fin n :=
  if h : r.val + 1 < n then ⟨r.val + 1, h⟩ else ⟨0, Fin.pos r⟩

theorem next_val {n : ℕ} (r : Fin n) :
    (next r).val = if r.val + 1 < n then r.val + 1 else 0 := by
  unfold next; split_ifs <;> rfl

theorem next_ne_self {n : ℕ} (r : Fin (n + 2)) : next r ≠ r := by
  intro h
  have hv := congrArg Fin.val h
  rw [next_val] at hv
  have hr := r.isLt
  split_ifs at hv <;> omega

/-- Index map `Fin (p + 1) → Fin (p + 2)` associated to the `r`-th cyclic face map. -/
def faceIdx {p : ℕ} (r : Fin (p + 2)) (t : Fin (p + 1)) : Fin (p + 2) :=
  if r.val = p + 1 then
    if t.val = 0 then Fin.last (p + 1) else t.castSucc
  else
    if t.val ≤ r.val then t.castSucc else t.succ

/-- Slot in `Fin (p + 1)` receiving the multiplied arrow under the `r`-th cyclic face map. -/
def mergeSlot {p : ℕ} (r : Fin (p + 2)) : Fin (p + 1) :=
  if h : r.val = p + 1 then 0 else ⟨r.val, by have := r.isLt; omega⟩

theorem faceIdx_val {p : ℕ} (r : Fin (p + 2)) (t : Fin (p + 1)) :
    (faceIdx r t).val =
      if r.val = p + 1 then (if t.val = 0 then p + 1 else t.val)
      else (if t.val ≤ r.val then t.val else t.val + 1) := by
  unfold faceIdx; split_ifs <;> rfl

theorem mergeSlot_val {p : ℕ} (r : Fin (p + 2)) :
    (mergeSlot r).val = if r.val = p + 1 then 0 else r.val := by
  unfold mergeSlot; split_ifs <;> rfl

theorem faceIdx_mergeSlot_next {p : ℕ} (r : Fin (p + 2)) :
    faceIdx r (next (mergeSlot r)) = next (next (faceIdx r (mergeSlot r))) := by
  have hr := r.isLt
  ext
  by_cases hlast : r.val = p + 1
  · simp only [faceIdx_val, next_val, mergeSlot_val, hlast, ↓reduceIte]
    split_ifs at * <;> omega
  · simp only [faceIdx_val, next_val, mergeSlot_val, hlast, ↓reduceIte]
    split_ifs at * <;> omega

theorem faceIdx_next_of_ne {p : ℕ} (r : Fin (p + 2)) {t : Fin (p + 1)}
    (ht : t ≠ mergeSlot r) :
    faceIdx r (next t) = next (faceIdx r t) := by
  have htv : t.val ≠ (mergeSlot r).val := fun h => ht (Fin.ext h)
  have hr := r.isLt; have htlt := t.isLt
  ext
  by_cases hlast : r.val = p + 1
  · simp only [mergeSlot_val, hlast, ↓reduceIte] at htv
    simp only [faceIdx_val, next_val, hlast, ↓reduceIte]
    split_ifs at * <;> omega
  · simp only [mergeSlot_val, hlast, ↓reduceIte] at htv
    simp only [faceIdx_val, next_val, hlast, ↓reduceIte]
    split_ifs at * <;> omega

theorem faceIdx_injective {p : ℕ} (r : Fin (p + 2)) :
    Function.Injective (faceIdx r) := by
  intro t₁ t₂ h
  have hv := congrArg Fin.val h
  have ht1 := t₁.isLt; have ht2 := t₂.isLt
  ext
  by_cases hlast : r.val = p + 1
  · simp only [faceIdx_val, hlast, ↓reduceIte] at hv
    split_ifs at hv <;> omega
  · simp only [faceIdx_val, hlast, ↓reduceIte] at hv
    split_ifs at hv <;> omega

theorem next_faceIdx_mergeSlot_not_mem_range {p : ℕ} (r : Fin (p + 2)) (t : Fin (p + 1)) :
    faceIdx r t ≠ next (faceIdx r (mergeSlot r)) := by
  intro h
  have hv := congrArg Fin.val h
  have hr := r.isLt; have ht := t.isLt
  by_cases hlast : r.val = p + 1
  · simp only [faceIdx_val, next_val, mergeSlot_val, hlast, ↓reduceIte] at hv
    split_ifs at hv <;> omega
  · simp only [faceIdx_val, next_val, mergeSlot_val, hlast, ↓reduceIte] at hv
    split_ifs at hv <;> omega

theorem faceIdx_succ_ne_zero {p : ℕ} (r : Fin (p + 2)) (t : Fin p) :
    faceIdx r t.succ ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp only [faceIdx_val, Fin.val_zero, Fin.val_succ] at hv
  split_ifs at hv

theorem faceIdx_eq_or_next {p : ℕ} (r : Fin (p + 2)) (u : Fin (p + 2)) :
    u = next (faceIdx r (mergeSlot r)) ∨ ∃ t : Fin (p + 1), faceIdx r t = u := by
  by_cases hu : u = next (faceIdx r (mergeSlot r))
  · exact Or.inl hu
  · refine Or.inr ?_
    have huv : u.val ≠ (next (faceIdx r (mergeSlot r))).val := fun h => hu (Fin.ext h)
    have hr := r.isLt; have hult := u.isLt
    by_cases hlast : r.val = p + 1
    · simp only [next_val, faceIdx_val, mergeSlot_val, hlast, ↓reduceIte] at huv
      by_cases hu_last : u.val = p + 1
      · exact ⟨0, Fin.ext (by simp [faceIdx_val, hlast, hu_last])⟩
      · refine ⟨⟨u.val, by omega⟩, Fin.ext ?_⟩
        simp only [faceIdx_val, hlast, ↓reduceIte]
        split_ifs at huv ⊢ <;> omega
    · simp only [next_val, faceIdx_val, mergeSlot_val, hlast, ↓reduceIte] at huv
      by_cases hle : u.val ≤ r.val
      · refine ⟨⟨u.val, by omega⟩, Fin.ext ?_⟩
        simp only [faceIdx_val, hlast, ↓reduceIte]
        split_ifs
        omega
      · refine ⟨⟨u.val - 1, by omega⟩, Fin.ext ?_⟩
        simp only [faceIdx_val, hlast, ↓reduceIte]
        split_ifs at huv ⊢ <;> omega

theorem faceIdx_comp_faceIdx {p : ℕ} {i k : Fin (p + 2)} (hik : i ≤ k) (t : Fin (p + 1)) :
    faceIdx k.succ (faceIdx i t) = faceIdx i.castSucc (faceIdx k t) := by
  have hikv : i.val ≤ k.val := hik
  have hi := i.isLt; have hk := k.isLt; have ht := t.isLt
  have hine : i.val ≠ p + 2 := by omega
  ext
  by_cases hkl : k.val = p + 1
  · by_cases hil : i.val = p + 1
    · simp only [faceIdx_val, Fin.val_succ, Fin.val_castSucc, hkl, hil, ↓reduceIte]
      split_ifs at * <;> omega
    · simp only [faceIdx_val, Fin.val_succ, Fin.val_castSucc, hkl, hil, hine, ↓reduceIte]
      split_ifs at * <;> omega
  · have hk1 : k.val + 1 ≠ p + 2 := by omega
    have hil : i.val ≠ p + 1 := by omega
    simp only [faceIdx_val, Fin.val_succ, Fin.val_castSucc, hkl, hk1, hil, hine, ↓reduceIte]
    split_ifs at * <;> omega

/-- Number of arrows merged at slot `t` under the double face `face r₁ (face r₂ w)`. -/
private def faceMult {p : ℕ} (r₁ : Fin (p + 2)) (r₂ : Fin (p + 3)) (t : Fin (p + 1)) : ℕ :=
  1 + (if t = mergeSlot r₁ then 1 else 0) +
    (if faceIdx r₁ t = mergeSlot r₂ then 1 else 0) +
    (if t = mergeSlot r₁ ∧ next (faceIdx r₁ t) = mergeSlot r₂ then 1 else 0)

private theorem faceMult_eq {p : ℕ} {i k : Fin (p + 2)} (hik : i ≤ k) (t : Fin (p + 1)) :
    faceMult i k.succ t = faceMult k i.castSucc t := by
  have hikv : i.val ≤ k.val := hik
  have hi := i.isLt; have hk := k.isLt; have ht := t.isLt
  have h1 : ∀ a b : Fin (p + 1), a = b ↔ a.val = b.val := fun _ _ => Fin.ext_iff
  have h2 : ∀ a b : Fin (p + 2), a = b ↔ a.val = b.val := fun _ _ => Fin.ext_iff
  unfold faceMult
  simp only [h1, h2, mergeSlot_val, faceIdx_val, next_val, Fin.val_succ, Fin.val_castSucc]
  by_cases hkl : k.val = p + 1
  · by_cases hil : i.val = p + 1
    · by_cases ht0 : t.val = 0
      · simp [hkl, hil, ht0]
      · simp [hkl, hil, ht0, show ¬ t.val = p + 1 by omega]
    · by_cases ht0 : t.val = 0
      · by_cases hi0 : i.val = 0
        · simp [hkl, ht0, hi0]
        · simp [hkl, hil, ht0, show ¬ (0 : ℕ) = i.val by omega,
            show ¬ i.val = p + 2 by omega]; omega
      · by_cases hti : t.val = i.val
        · simp [hkl, hil, hti, show i ≠ 0 from fun h => ht0 (by simp [hti, h]),
            show ¬ p + 1 ≤ i.val by omega, show ¬ i.val = p + 2 by omega]
        · by_cases htle : t.val ≤ i.val
          · simp [hkl, hil, ht0, hti, htle, show ¬ i.val = p + 2 by omega]
          · simp [hkl, hil, ht0, hti, htle, show ¬ i.val = p + 2 by omega]
  · have hil : i.val ≠ p + 1 := by omega
    have hine : i.val ≠ p + 2 := by omega
    by_cases hti : t.val = i.val
    · by_cases hik' : i.val = k.val
      · simp [hkl, hti, hik', show k.val < p + 1 by omega, show ¬ k.val = p + 1 + 1 by omega]
      · simp [hkl, hil, hine, hti, hik', show i.val ≤ k.val by omega,
          show ¬ i.val = k.val + 1 by omega]; split_ifs <;> omega
    · by_cases htk : t.val = k.val
      · have hnotle : ¬ k.val ≤ i.val := by omega
        simp [hkl, hil, hine, htk, hnotle, show ¬ k.val = i.val by omega,
          show ¬ k.val + 1 = i.val by omega, show k.val + 1 < p + 2 by omega]
      · by_cases htlei : t.val ≤ i.val
        · have htlek : t.val ≤ k.val := by omega
          simp [hkl, hil, hine, hti, htk, htlei, htlek, show ¬ t.val = k.val + 1 by omega]
        · by_cases htlek : t.val ≤ k.val
          · simp [hkl, hil, hine, hti, htk, htlei, htlek]
          · simp [hkl, hil, hine, hti, htk, htlei, htlek, show ¬ t.val + 1 = i.val by omega]

/-! ### Cyclic words and relative normalized Hochschild chains -/

/-- A cyclic relative normalized Hochschild word of bar length `p` and total weight `q`:
a cyclic tuple of `p + 1` morphisms `a_0, a_1, …, a_p` with `wt a_r ≥ 1` for `r ≥ 1`
and `∑ wt a_r = q`. -/
structure Word (A : IdempotentSplitAlg k ι) (p q : ℕ) where
  /-- Cyclic sequence of objects `i_0, …, i_p`. -/
  obj : Fin (p + 1) → ι
  /-- Internal weight of each slot. -/
  wt : Fin (p + 1) → ℕ
  /-- Every internal bar slot (`r ≥ 1`) has strictly positive weight. -/
  wt_pos : ∀ r : Fin p, 0 < wt r.succ
  /-- Total internal weight equals `q`. -/
  wt_sum : ∑ r : Fin (p + 1), wt r = q
  /-- Homogeneous morphism `a_r : obj r → obj (next r)` of weight `wt r`. -/
  arrow : ∀ r : Fin (p + 1), A.hom (obj r) (obj (next r)) (wt r)

namespace Word

variable {A : IdempotentSplitAlg k ι} {p q : ℕ}

@[ext]
theorem ext {w₁ w₂ : Word A p q}
    (hobj : w₁.obj = w₂.obj) (hwt : w₁.wt = w₂.wt)
    (harrow : ∀ r, w₁.arrow r ≍ w₂.arrow r) : w₁ = w₂ := by
  cases w₁; cases w₂
  simp only at hobj hwt harrow
  subst hobj hwt
  congr
  funext r
  exact eq_of_heq (harrow r)

/-- Replace the arrow in slot `s` while keeping all objects, weights, and other arrows fixed. -/
def update (w : Word A p q) (s : Fin (p + 1))
    (f : A.hom (w.obj s) (w.obj (next s)) (w.wt s)) : Word A p q where
  obj := w.obj
  wt := w.wt
  wt_pos := w.wt_pos
  wt_sum := w.wt_sum
  arrow r := if h : r = s then h ▸ f else w.arrow r

theorem update_self (w : Word A p q) (s : Fin (p + 1)) :
    w.update s (w.arrow s) = w := by
  refine Word.ext rfl rfl (fun r => ?_)
  dsimp [update]
  split_ifs with h
  · subst h; rfl
  · rfl

theorem update_arrow_eq (w : Word A p q) (s : Fin (p + 1))
    (f : A.hom (w.obj s) (w.obj (next s)) (w.wt s)) :
    (w.update s f).arrow s = f := by
  simp [update]

theorem update_arrow_ne (w : Word A p q) {s r : Fin (p + 1)} (h : r ≠ s)
    (f : A.hom (w.obj s) (w.obj (next s)) (w.wt s)) :
    (w.update s f).arrow r = w.arrow r := by
  simp [update, h]

/-- The `r`-th cyclic face map `d_r : Word A (p + 1) q → Word A p q` multiplying the two
adjacent arrows at `faceIdx r (mergeSlot r)` and `next (faceIdx r (mergeSlot r))`. -/
def face (r : Fin (p + 2)) (w : Word A (p + 1) q) : Word A p q where
  obj t := w.obj (faceIdx r t)
  wt t :=
    if t = mergeSlot r then
      w.wt (faceIdx r t) + w.wt (next (faceIdx r t))
    else
      w.wt (faceIdx r t)
  wt_pos t := by
    have hne : faceIdx r t.succ ≠ 0 := faceIdx_succ_ne_zero r t
    have hpos : 0 < w.wt (faceIdx r t.succ) := by
      obtain ⟨u, hu⟩ := Fin.exists_succ_eq.mpr hne
      rw [← hu]
      exact w.wt_pos u
    split_ifs <;> omega
  wt_sum := by
    have hsplit :
        (∑ t : Fin (p + 1),
            if t = mergeSlot r then w.wt (faceIdx r t) + w.wt (next (faceIdx r t))
            else w.wt (faceIdx r t)) =
          w.wt (next (faceIdx r (mergeSlot r))) + ∑ t : Fin (p + 1), w.wt (faceIdx r t) := by
      have h1 : ∀ t : Fin (p + 1),
          (if t = mergeSlot r then w.wt (faceIdx r t) + w.wt (next (faceIdx r t))
           else w.wt (faceIdx r t)) =
          w.wt (faceIdx r t) +
            if t = mergeSlot r then w.wt (next (faceIdx r (mergeSlot r))) else 0 := by
        intro t; split_ifs with h <;> subst_vars <;> omega
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      omega
    rw [hsplit]
    let x := next (faceIdx r (mergeSlot r))
    have hx : x ∉ Finset.univ.image (faceIdx r) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact next_faceIdx_mergeSlot_not_mem_range r
    have huniv : insert x (Finset.univ.image (faceIdx r)) = Finset.univ := by
      ext u
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact faceIdx_eq_or_next r u
    have hsum : ∑ u : Fin (p + 2), w.wt u =
        w.wt x + ∑ t : Fin (p + 1), w.wt (faceIdx r t) := by
      rw [← huniv, Finset.sum_insert hx,
        Finset.sum_image (fun a _ b _ hab => faceIdx_injective r hab)]
    rw [← hsum, w.wt_sum]
  arrow t :=
    if ht : t = mergeSlot r then
      A.castHom rfl
        (congrArg w.obj (by rw [ht, faceIdx_mergeSlot_next]))
        (by simp [ht])
        (A.comp (w.arrow (faceIdx r t)) (w.arrow (next (faceIdx r t))))
    else
      A.castHom rfl
        (congrArg w.obj (faceIdx_next_of_ne r ht).symm)
        (by simp [ht])
        (w.arrow (faceIdx r t))

theorem face_arrow_eq (r : Fin (p + 2)) (w : Word A (p + 1) q) {t : Fin (p + 1)}
    (ht : t = mergeSlot r) :
    (face r w).arrow t ≍ A.comp (w.arrow (faceIdx r t)) (w.arrow (next (faceIdx r t))) := by
  dsimp [face]
  simp only [ht, ↓reduceDIte]
  exact A.castHom_heq _ _ _ _

theorem face_arrow_ne (r : Fin (p + 2)) (w : Word A (p + 1) q) {t : Fin (p + 1)}
    (ht : t ≠ mergeSlot r) :
    (face r w).arrow t ≍ w.arrow (faceIdx r t) := by
  dsimp [face]
  simp only [ht, ↓reduceDIte]
  exact A.castHom_heq _ _ _ _

theorem face_wt_eq (r : Fin (p + 2)) (w : Word A (p + 1) q) {t : Fin (p + 1)}
    (ht : t = mergeSlot r) :
    (face r w).wt t = w.wt (faceIdx r t) + w.wt (next (faceIdx r t)) := by
  dsimp [face]; split_ifs; rfl

theorem face_wt_ne (r : Fin (p + 2)) (w : Word A (p + 1) q) {t : Fin (p + 1)}
    (ht : t ≠ mergeSlot r) :
    (face r w).wt t = w.wt (faceIdx r t) := by
  simp only [face, ht, ↓reduceIte]

/-- Canonical description of the weight and arrow at slot `t` of a double face
`face r₁ (face r₂ w)` in terms of `u = faceIdx r₂ (faceIdx r₁ t)` and `faceMult r₁ r₂ t`. -/
private theorem face_face_eval (w : Word A (p + 2) q)
    (r₁ : Fin (p + 2)) (r₂ : Fin (p + 3)) (t : Fin (p + 1)) :
    let u := faceIdx r₂ (faceIdx r₁ t)
    ((faceMult r₁ r₂ t = 1 ∧
        (face r₁ (face r₂ w)).wt t = w.wt u ∧
        (face r₁ (face r₂ w)).arrow t ≍ w.arrow u) ∨
     (faceMult r₁ r₂ t = 2 ∧
        (face r₁ (face r₂ w)).wt t = w.wt u + w.wt (next u) ∧
        (face r₁ (face r₂ w)).arrow t ≍ A.comp (w.arrow u) (w.arrow (next u))) ∨
     (faceMult r₁ r₂ t = 3 ∧
        (face r₁ (face r₂ w)).wt t = w.wt u + w.wt (next u) + w.wt (next (next u)) ∧
        (face r₁ (face r₂ w)).arrow t ≍
          A.comp (A.comp (w.arrow u) (w.arrow (next u))) (w.arrow (next (next u))))) := by
  intro u
  have arr_eq : ∀ {a b : Fin (p + 3)}, a = b → w.arrow a ≍ w.arrow b := fun h => by rw [h]
  by_cases h1 : t = mergeSlot r₁
  · by_cases h2 : faceIdx r₁ t = mergeSlot r₂
    · have h3 : next (faceIdx r₁ t) ≠ mergeSlot r₂ := by rw [← h2]; exact next_ne_self _
      have hm : faceMult r₁ r₂ t = 3 := by unfold faceMult; split_ifs <;> omega
      have hn : faceIdx r₂ (next (faceIdx r₁ t)) = next (next u) := by
        dsimp only [u]; rw [h2, faceIdx_mergeSlot_next]
      refine Or.inr (Or.inr ⟨hm, ?_, ?_⟩)
      · rw [face_wt_eq r₁ _ h1, face_wt_eq r₂ _ h2, face_wt_ne r₂ _ h3, hn]
      · refine (face_arrow_eq r₁ (face r₂ w) h1).trans
          (A.comp_heq rfl (congrArg w.obj hn) ?_ (face_wt_eq r₂ _ h2) ?_
            (face_arrow_eq r₂ w h2) ((face_arrow_ne r₂ w h3).trans (arr_eq hn)))
        · dsimp [face]; rw [faceIdx_next_of_ne r₂ h3, hn]
        · rw [face_wt_ne r₂ _ h3, hn]
    · by_cases h3 : next (faceIdx r₁ t) = mergeSlot r₂
      · have hm : faceMult r₁ r₂ t = 3 := by unfold faceMult; split_ifs <;> omega
        have hn : faceIdx r₂ (next (faceIdx r₁ t)) = next u := faceIdx_next_of_ne r₂ h2
        refine Or.inr (Or.inr ⟨hm, ?_, ?_⟩)
        · rw [face_wt_eq r₁ _ h1, face_wt_ne r₂ _ h2, face_wt_eq r₂ _ h3, hn]
          dsimp only [u]; omega
        · have ha3' : (face r₂ w).arrow (next (faceIdx r₁ t)) ≍
              A.comp (w.arrow (next u)) (w.arrow (next (next u))) := by
            refine (face_arrow_eq r₂ w h3).trans ?_; rw [hn]
          have hR : (face r₁ (face r₂ w)).arrow t ≍
              A.comp (w.arrow u) (A.comp (w.arrow (next u)) (w.arrow (next (next u)))) := by
            refine (face_arrow_eq r₁ (face r₂ w) h1).trans
              (A.comp_heq rfl (congrArg w.obj hn) ?_ (face_wt_ne r₂ _ h2) ?_
                (face_arrow_ne r₂ w h2) ha3')
            · dsimp [face]; rw [h3, faceIdx_mergeSlot_next, ← h3, hn]
            · rw [face_wt_eq r₂ _ h3, hn]
          exact hR.trans (A.comp_assoc _ _ _).symm
      · have hm : faceMult r₁ r₂ t = 2 := by unfold faceMult; split_ifs <;> omega
        have hn : faceIdx r₂ (next (faceIdx r₁ t)) = next u := faceIdx_next_of_ne r₂ h2
        refine Or.inr (Or.inl ⟨hm, ?_, ?_⟩)
        · rw [face_wt_eq r₁ _ h1, face_wt_ne r₂ _ h2, face_wt_ne r₂ _ h3, hn]
        · refine (face_arrow_eq r₁ (face r₂ w) h1).trans
            (A.comp_heq rfl (congrArg w.obj hn) ?_ (face_wt_ne r₂ _ h2) ?_
              (face_arrow_ne r₂ w h2) ((face_arrow_ne r₂ w h3).trans (arr_eq hn)))
          · dsimp [face]; rw [faceIdx_next_of_ne r₂ h3, hn]
          · rw [face_wt_ne r₂ _ h3, hn]
  · by_cases h2 : faceIdx r₁ t = mergeSlot r₂
    · have hm : faceMult r₁ r₂ t = 2 := by unfold faceMult; split_ifs <;> omega
      refine Or.inr (Or.inl ⟨hm, ?_, ?_⟩)
      · rw [face_wt_ne r₁ _ h1, face_wt_eq r₂ _ h2]
      · exact (face_arrow_ne r₁ (face r₂ w) h1).trans (face_arrow_eq r₂ w h2)
    · have hm : faceMult r₁ r₂ t = 1 := by unfold faceMult; split_ifs <;> omega
      refine Or.inl ⟨hm, ?_, ?_⟩
      · rw [face_wt_ne r₁ _ h1, face_wt_ne r₂ _ h2]
      · exact (face_arrow_ne r₁ (face r₂ w) h1).trans (face_arrow_ne r₂ w h2)

/-- Simplicial identity `d_i ∘ d_{k+1} = d_k ∘ d_i` for `i ≤ k` on cyclic words. -/
theorem face_face (w : Word A (p + 2) q) {i k : Fin (p + 2)} (hik : i ≤ k) :
    face i (face k.succ w) = face k (face i.castSucc w) := by
  have hidx : ∀ t, faceIdx k.succ (faceIdx i t) = faceIdx i.castSucc (faceIdx k t) :=
    faceIdx_comp_faceIdx hik
  have hpair : ∀ t : Fin (p + 1),
      (face i (face k.succ w)).wt t = (face k (face i.castSucc w)).wt t ∧
      (face i (face k.succ w)).arrow t ≍ (face k (face i.castSucc w)).arrow t := by
    intro t
    have hm := faceMult_eq hik t
    have hu := hidx t
    rcases face_face_eval w i k.succ t with ⟨hmL, hwL, haL⟩ | ⟨hmL, hwL, haL⟩ | ⟨hmL, hwL, haL⟩ <;>
    rcases face_face_eval w k i.castSucc t with
      ⟨hmR, hwR, haR⟩ | ⟨hmR, hwR, haR⟩ | ⟨hmR, hwR, haR⟩
    · exact ⟨by rw [hwL, hwR, hu], haL.trans (by rw [hu]; exact haR.symm)⟩
    · omega
    · omega
    · omega
    · exact ⟨by rw [hwL, hwR, hu], haL.trans (by rw [hu]; exact haR.symm)⟩
    · omega
    · omega
    · omega
    · exact ⟨by rw [hwL, hwR, hu], haL.trans (by rw [hu]; exact haR.symm)⟩
  exact Word.ext (funext fun t => congrArg w.obj (hidx t))
    (funext fun t => (hpair t).left) (fun t => (hpair t).right)

end Word

/-- Multilinearity relations in each slot of a cyclic Hochschild word. -/
inductive Rel (A : IdempotentSplitAlg k ι) (p q : ℕ) : (Word A p q →₀ k) → Prop
  | add (w : Word A p q) (s : Fin (p + 1))
      (f g : A.hom (w.obj s) (w.obj (next s)) (w.wt s)) :
      Rel A p q (Finsupp.single (w.update s (f + g)) 1 -
        Finsupp.single (w.update s f) 1 - Finsupp.single (w.update s g) 1)
  | smul (w : Word A p q) (s : Fin (p + 1)) (c : k)
      (f : A.hom (w.obj s) (w.obj (next s)) (w.wt s)) :
      Rel A p q (Finsupp.single (w.update s (c • f)) 1 -
        c • Finsupp.single (w.update s f) 1)

/-- The submodule of multilinearity relations in `(p, q)`. -/
def relations (A : IdempotentSplitAlg k ι) (p q : ℕ) : Submodule k (Word A p q →₀ k) :=
  Submodule.span k {x | Rel A p q x}

/-- Relative normalized Hochschild chain module `C_p(A)_q` of bar length `p` and weight `q`. -/
abbrev Chains (A : IdempotentSplitAlg k ι) (p q : ℕ) :=
  (Word A p q →₀ k) ⧸ relations A p q

/-- The elementary tensor `a₀ ⊗ a₁ ⊗ … ⊗ a_p ∈ Chains A p q` of a cyclic word `w`. -/
def tensor (A : IdempotentSplitAlg k ι) {p q : ℕ} (w : Word A p q) : Chains A p q :=
  (relations A p q).mkQ (Finsupp.single w 1)

theorem tensor_update_add (A : IdempotentSplitAlg k ι) {p q : ℕ} (w : Word A p q)
    (s : Fin (p + 1)) (f g : A.hom (w.obj s) (w.obj (next s)) (w.wt s)) :
    tensor A (w.update s (f + g)) = tensor A (w.update s f) + tensor A (w.update s g) := by
  have h : (relations A p q).mkQ (Finsupp.single (w.update s (f + g)) 1 -
      Finsupp.single (w.update s f) 1 - Finsupp.single (w.update s g) 1) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Rel.add w s f g))
  simp only [map_sub] at h
  change tensor A (w.update s (f + g)) - tensor A (w.update s f) -
    tensor A (w.update s g) = 0 at h
  rw [sub_eq_zero, sub_eq_iff_eq_add] at h
  rw [h, add_comm]

theorem tensor_update_smul (A : IdempotentSplitAlg k ι) {p q : ℕ} (w : Word A p q)
    (s : Fin (p + 1)) (c : k) (f : A.hom (w.obj s) (w.obj (next s)) (w.wt s)) :
    tensor A (w.update s (c • f)) = c • tensor A (w.update s f) := by
  have h : (relations A p q).mkQ (Finsupp.single (w.update s (c • f)) 1 -
      c • Finsupp.single (w.update s f) 1) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Rel.smul w s c f))
  simp only [map_sub, map_smul, sub_eq_zero] at h
  exact h

theorem tensor_eq_zero_of_arrow_zero (A : IdempotentSplitAlg k ι) {p q : ℕ}
    (w : Word A p q) (s : Fin (p + 1)) (h0 : w.arrow s = 0) :
    tensor A w = 0 := by
  have hw : w = w.update s ((0 : k) • w.arrow s) := by
    rw [zero_smul, ← h0, w.update_self]
  rw [hw, tensor_update_smul, zero_smul]

/-- Universal property of `Chains A p q`: a `k`-linear map out of `Chains A p q` is given by
a function on words that is linear in every slot. -/
def liftChains (A : IdempotentSplitAlg k ι) {p q : ℕ}
    {M : Type*} [AddCommGroup M] [Module k M]
    (φ : Word A p q → M)
    (hadd : ∀ (w : Word A p q) (s : Fin (p + 1)) (f g),
      φ (w.update s (f + g)) = φ (w.update s f) + φ (w.update s g))
    (hsmul : ∀ (w : Word A p q) (s : Fin (p + 1)) (c : k) (f),
      φ (w.update s (c • f)) = c • φ (w.update s f)) :
    Chains A p q →ₗ[k] M :=
  (relations A p q).liftQ (Finsupp.linearCombination k φ) <| by
    refine Submodule.span_le.2 ?_
    rintro x (⟨w, s, f, g⟩ | ⟨w, s, c, f⟩)
    · simp [LinearMap.mem_ker, hadd, sub_sub]
    · simp [LinearMap.mem_ker, hsmul]

@[simp]
theorem liftChains_tensor (A : IdempotentSplitAlg k ι) {p q : ℕ}
    {M : Type*} [AddCommGroup M] [Module k M]
    (φ : Word A p q → M) (hadd) (hsmul) (w : Word A p q) :
    liftChains A φ hadd hsmul (tensor A w) = φ w := by
  simp [liftChains, tensor]

theorem chains_linearMap_ext (A : IdempotentSplitAlg k ι) {p q : ℕ}
    {M : Type*} [AddCommGroup M] [Module k M]
    {f g : Chains A p q →ₗ[k] M}
    (h : ∀ w : Word A p q, f (tensor A w) = g (tensor A w)) : f = g := by
  apply Submodule.linearMap_qext
  apply Finsupp.lhom_ext'
  intro w
  apply LinearMap.ext_ring
  exact h w

theorem chains_subsingleton_of_forall_tensor_zero (A : IdempotentSplitAlg k ι) {p q : ℕ}
    (h : ∀ w : Word A p q, tensor A w = 0) : Subsingleton (Chains A p q) := by
  have hid : (LinearMap.id : Chains A p q →ₗ[k] Chains A p q) = 0 :=
    chains_linearMap_ext A (fun w => by simpa using h w)
  refine ⟨fun x y => ?_⟩
  have hx : x = 0 := by simpa using LinearMap.congr_fun hid x
  have hy : y = 0 := by simpa using LinearMap.congr_fun hid y
  rw [hx, hy]

/-! ### Face maps and the Hochschild boundary `b` -/

/-- Action of `Word.face r` on an updated word `w.update u f`: it updates a single slot of
`Word.face r w` linearly in `f`. -/
private theorem face_update_eq (A : IdempotentSplitAlg k ι) {p q : ℕ}
    (r : Fin (p + 2)) (w : Word A (p + 1) q) (u : Fin (p + 2)) :
    ∃ (t : Fin (p + 1))
      (L : A.hom (w.obj u) (w.obj (next u)) (w.wt u) →ₗ[k]
        A.hom ((Word.face r w).obj t) ((Word.face r w).obj (next t)) ((Word.face r w).wt t)),
      ∀ f, Word.face r (w.update u f) = (Word.face r w).update t (L f) := by
  rcases faceIdx_eq_or_next r u with rfl | ⟨t, rfl⟩
  · let s := mergeSlot r
    have hi : w.obj (faceIdx r s) = (Word.face r w).obj s := rfl
    have hj : w.obj (next (next (faceIdx r s))) = (Word.face r w).obj (next s) :=
      congrArg w.obj (faceIdx_mergeSlot_next r).symm
    have hq : w.wt (faceIdx r s) + w.wt (next (faceIdx r s)) = (Word.face r w).wt s :=
      (Word.face_wt_eq r w rfl).symm
    let L : A.hom (w.obj (next (faceIdx r s))) (w.obj (next (next (faceIdx r s))))
          (w.wt (next (faceIdx r s))) →ₗ[k]
        A.hom ((Word.face r w).obj s) ((Word.face r w).obj (next s)) ((Word.face r w).wt s) :=
      { toFun := fun f => A.castHom hi hj hq (A.comp (w.arrow (faceIdx r s)) f)
        map_add' := fun f g => by rw [map_add, A.castHom_add]
        map_smul' := fun c f => by rw [map_smul, A.castHom_smul]; rfl }
    refine ⟨s, L, fun f => Word.ext rfl rfl (fun j => ?_)⟩
    by_cases hjs : j = s
    · subst hjs
      rw [Word.update_arrow_eq]
      refine (Word.face_arrow_eq r (w.update _ f) rfl).trans ?_
      refine (A.comp_heq rfl rfl rfl rfl rfl ?_ ?_).trans (A.castHom_heq hi hj hq _).symm
      · rw [Word.update_arrow_ne _ (next_ne_self _).symm]; rfl
      · rw [Word.update_arrow_eq]; rfl
    · rw [Word.update_arrow_ne _ hjs]
      refine (Word.face_arrow_ne r (w.update _ f) hjs).trans ?_
      rw [Word.update_arrow_ne _ (next_faceIdx_mergeSlot_not_mem_range r j)]
      exact (Word.face_arrow_ne r w hjs).symm
  · by_cases hts : t = mergeSlot r
    · subst hts
      let s := mergeSlot r
      have hi : w.obj (faceIdx r s) = (Word.face r w).obj s := rfl
      have hj : w.obj (next (next (faceIdx r s))) = (Word.face r w).obj (next s) :=
        congrArg w.obj (faceIdx_mergeSlot_next r).symm
      have hq : w.wt (faceIdx r s) + w.wt (next (faceIdx r s)) = (Word.face r w).wt s :=
        (Word.face_wt_eq r w rfl).symm
      let L : A.hom (w.obj (faceIdx r s)) (w.obj (next (faceIdx r s))) (w.wt (faceIdx r s)) →ₗ[k]
          A.hom ((Word.face r w).obj s) ((Word.face r w).obj (next s)) ((Word.face r w).wt s) :=
        { toFun := fun f => A.castHom hi hj hq (A.comp f (w.arrow (next (faceIdx r s))))
          map_add' := fun f g => by rw [map_add, LinearMap.add_apply, A.castHom_add]
          map_smul' := fun c f => by rw [map_smul, LinearMap.smul_apply, A.castHom_smul]; rfl }
      refine ⟨s, L, fun f => Word.ext rfl rfl (fun j => ?_)⟩
      by_cases hjs : j = s
      · subst hjs
        rw [Word.update_arrow_eq]
        refine (Word.face_arrow_eq r (w.update _ f) rfl).trans ?_
        refine (A.comp_heq rfl rfl rfl rfl rfl ?_ ?_).trans (A.castHom_heq hi hj hq _).symm
        · rw [Word.update_arrow_eq]; rfl
        · rw [Word.update_arrow_ne _ (next_ne_self _)]; rfl
      · rw [Word.update_arrow_ne _ hjs]
        refine (Word.face_arrow_ne r (w.update _ f) hjs).trans ?_
        rw [Word.update_arrow_ne _ (fun h => hjs (faceIdx_injective r h))]
        exact (Word.face_arrow_ne r w hjs).symm
    · have hi : w.obj (faceIdx r t) = (Word.face r w).obj t := rfl
      have hj : w.obj (next (faceIdx r t)) = (Word.face r w).obj (next t) :=
        congrArg w.obj (faceIdx_next_of_ne r hts).symm
      have hq : w.wt (faceIdx r t) = (Word.face r w).wt t := (Word.face_wt_ne r w hts).symm
      let L : A.hom (w.obj (faceIdx r t)) (w.obj (next (faceIdx r t))) (w.wt (faceIdx r t)) →ₗ[k]
          A.hom ((Word.face r w).obj t) ((Word.face r w).obj (next t)) ((Word.face r w).wt t) :=
        { toFun := fun f => A.castHom hi hj hq f
          map_add' := fun f g => A.castHom_add hi hj hq f g
          map_smul' := fun c f => A.castHom_smul hi hj hq c f }
      refine ⟨t, L, fun f => Word.ext rfl rfl (fun j => ?_)⟩
      by_cases hjt : j = t
      · subst hjt
        rw [Word.update_arrow_eq]
        refine (Word.face_arrow_ne r (w.update _ f) hts).trans ?_
        rw [Word.update_arrow_eq]
        exact (A.castHom_heq hi hj hq f).symm
      · rw [Word.update_arrow_ne _ hjt]
        by_cases hjs : j = mergeSlot r
        · refine (Word.face_arrow_eq r (w.update _ f) hjs).trans ?_
          refine (A.comp_heq rfl rfl rfl rfl rfl ?_ ?_).trans (Word.face_arrow_eq r w hjs).symm
          · rw [Word.update_arrow_ne _ (fun h => hjt (faceIdx_injective r h))]; rfl
          · rw [Word.update_arrow_ne _ (fun h => next_faceIdx_mergeSlot_not_mem_range r t
              (by rw [← hjs, ← h]))]; rfl
        · refine (Word.face_arrow_ne r (w.update _ f) hjs).trans ?_
          rw [Word.update_arrow_ne _ (fun h => hjt (faceIdx_injective r h))]
          exact (Word.face_arrow_ne r w hjs).symm

/-- The `r`-th cyclic face map `d_r : Chains A (p + 1) q →ₗ[k] Chains A p q`. -/
def faceMap (A : IdempotentSplitAlg k ι) (p q : ℕ) (r : Fin (p + 2)) :
    Chains A (p + 1) q →ₗ[k] Chains A p q :=
  liftChains A (fun w => tensor A (Word.face r w))
    (fun w u f g => by
      obtain ⟨t, L, hL⟩ := face_update_eq A r w u
      rw [hL (f + g), hL f, hL g, map_add, tensor_update_add])
    (fun w u c f => by
      obtain ⟨t, L, hL⟩ := face_update_eq A r w u
      rw [hL (c • f), hL f, map_smul, tensor_update_smul])

@[simp]
theorem faceMap_tensor (A : IdempotentSplitAlg k ι) (p q : ℕ) (r : Fin (p + 2))
    (w : Word A (p + 1) q) :
    faceMap A p q r (tensor A w) = tensor A (Word.face r w) :=
  liftChains_tensor A _ _ _ w

/-- The relative normalized Hochschild boundary `b p q : Chains A (p + 1) q →ₗ[k] Chains A p q`,
given by `∑ r : Fin (p + 2), (-1)^r • d_r`. -/
def b (A : IdempotentSplitAlg k ι) (p q : ℕ) :
    Chains A (p + 1) q →ₗ[k] Chains A p q :=
  ∑ r : Fin (p + 2), ((-1 : k) ^ (r : ℕ)) • faceMap A p q r

theorem b_tensor (A : IdempotentSplitAlg k ι) (p q : ℕ) (w : Word A (p + 1) q) :
    b A p q (tensor A w) = ∑ r : Fin (p + 2), ((-1 : k) ^ (r : ℕ)) • tensor A (Word.face r w) := by
  simp [b]

/-- **Theorem 1 (`b² = 0`)**: The relative normalized Hochschild boundary squares to zero in every
internal weight `q`. -/
theorem boundary_comp_boundary (A : IdempotentSplitAlg k ι) (p q : ℕ) :
    b A p q ∘ₗ b A (p + 1) q = 0 := by
  refine chains_linearMap_ext A (fun w => ?_)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, b_tensor, map_sum, map_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hsplit : ∀ (f : Fin (p + 2) → Fin (p + 3) → Chains A p q),
      (∑ i : Fin (p + 2), ∑ j : Fin (p + 3), f i j) =
        (∑ i : Fin (p + 2), ∑ j : Fin (p + 2), if i ≤ j then f i j.succ else 0) +
        (∑ j : Fin (p + 2), ∑ i : Fin (p + 2), if i ≤ j then f j i.castSucc else 0) := by
    intro f
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h1 : (∑ j : Fin (p + 3), f i j) =
        (∑ j : Fin (p + 3), if i.val < j.val then f i j else 0) +
        (∑ j : Fin (p + 3), if j.val ≤ i.val then f i j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases h : i.val < j.val
      · simp [h, show ¬ j.val ≤ i.val by omega]
      · simp [h, show j.val ≤ i.val by omega]
    rw [h1]
    congr 1
    · rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, zero_add, Fin.val_succ]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [Fin.le_def, Nat.lt_succ_iff]
    · rw [Fin.sum_univ_castSucc]
      have hlast : ¬ (Fin.last (p + 2)).val ≤ i.val := by
        have := i.isLt; simp only [Fin.val_last]; omega
      simp only [hlast, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [Fin.val_castSucc, Fin.le_def]
  rw [hsplit]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (j i : Fin (p + 2)) =>
      if i ≤ j then ((-1 : k) ^ (i.castSucc : ℕ) * (-1 : k) ^ (j : ℕ)) •
        tensor A (Word.face j (Word.face i.castSucc w)) else 0)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  split_ifs with hij
  · rw [Word.face_face w hij, ← add_smul]
    have hsign : (-1 : k) ^ (j.succ : ℕ) * (-1 : k) ^ (i : ℕ) +
        (-1 : k) ^ (i.castSucc : ℕ) * (-1 : k) ^ (j : ℕ) = 0 := by
      simp only [Fin.val_succ, Fin.val_castSucc, pow_succ, mul_neg, mul_one, neg_mul]
      rw [mul_comm ((-1 : k) ^ (j : ℕ)), neg_add_cancel]
    rw [hsign, zero_smul]
  · simp

/-! ### Length ≤ weight and Hochschild homology `HH` -/

private theorem sum_fin_ge_of_pos : ∀ {n : ℕ} (f : Fin n → ℕ), (∀ r, 0 < f r) → n ≤ ∑ r, f r
  | 0, _, _ => Nat.zero_le _
  | n + 1, f, hf => by
    rw [Fin.sum_univ_succ]
    have h0 := hf 0
    have ih := sum_fin_ge_of_pos (fun r : Fin n => f r.succ) (fun r => hf r.succ)
    omega

/-- **Theorem 2 (Length ≤ weight, §C.3(b))**: If internal weight `q` is strictly less than bar
length `p`, there are no cyclic words and `Chains A p q` is subsingleton. -/
theorem chains_subsingleton_of_weight_lt_length (A : IdempotentSplitAlg k ι) {p q : ℕ}
    (h : q < p) : Subsingleton (Chains A p q) := by
  refine chains_subsingleton_of_forall_tensor_zero A (fun w => ?_)
  exfalso
  have hge : p ≤ ∑ r : Fin (p + 1), w.wt r := by
    rw [Fin.sum_univ_succ]
    have hpos := sum_fin_ge_of_pos (fun r : Fin p => w.wt r.succ) w.wt_pos
    omega
  rw [w.wt_sum] at hge
  omega

/-- The `p`-cycles of weight `q`: all of `Chains A 0 q` for `p = 0`, and `ker (b (p - 1) q)`
for `p ≥ 1`. -/
def cycles (A : IdempotentSplitAlg k ι) : (p q : ℕ) → Submodule k (Chains A p q)
  | 0, _ => ⊤
  | p + 1, q => LinearMap.ker (b A p q)

/-- Every boundary `b p q x` is a `p`-cycle. -/
theorem range_b_le_cycles (A : IdempotentSplitAlg k ι) (p q : ℕ) :
    LinearMap.range (b A p q) ≤ cycles A p q := by
  cases p with
  | zero => exact le_top
  | succ m =>
    rintro _ ⟨x, rfl⟩
    exact LinearMap.congr_fun (boundary_comp_boundary A m q) x

/-- The submodule of `p`-boundaries inside `cycles A p q`. -/
def boundaries (A : IdempotentSplitAlg k ι) (p q : ℕ) : Submodule k (cycles A p q) :=
  (LinearMap.range (b A p q)).comap (cycles A p q).subtype

/-- Relative normalized Hochschild homology `HH_p(A)_q` in homological degree `p`
and internal weight `q`. -/
abbrev HH (A : IdempotentSplitAlg k ι) (p q : ℕ) :=
  cycles A p q ⧸ boundaries A p q

theorem hh_subsingleton_of_chains_subsingleton (A : IdempotentSplitAlg k ι) (p q : ℕ)
    [Subsingleton (Chains A p q)] : Subsingleton (HH A p q) :=
  inferInstance

/-- When `Chains A (p + 1) q` is subsingleton, there are no nonzero `p`-boundaries, so
`HH_p(A)_q ≃ₗ[k] cycles A p q`. -/
def hhEquivCyclesOfSubsingleton (A : IdempotentSplitAlg k ι) (p q : ℕ)
    [Subsingleton (Chains A (p + 1) q)] :
    HH A p q ≃ₗ[k] cycles A p q :=
  Submodule.quotEquivOfEqBot (boundaries A p q) <| by
    rw [Submodule.eq_bot_iff]
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    ext
    have hy0 : y = 0 := Subsingleton.elim y 0
    subst hy0
    simpa using hy.symm

/-- At top bar length `p = q = m + 1`, `Chains A (m + 2) (m + 1) = 0`, so
`HH_{m+1}(A)_{m+1} ≃ₗ[k] ker (b m (m + 1))`. -/
def hhTopEquivKer (A : IdempotentSplitAlg k ι) (m : ℕ) :
    HH A (m + 1) (m + 1) ≃ₗ[k] LinearMap.ker (b A m (m + 1)) :=
  have : Subsingleton (Chains A (m + 2) (m + 1)) :=
    chains_subsingleton_of_weight_lt_length A (Nat.lt_succ_self (m + 1))
  hhEquivCyclesOfSubsingleton A (m + 1) (m + 1)

/-- **Theorem 3a (No top-length cycles from vanishing `HH`, §C.3(b))**:
If `HH_{m+1}(A)_{m+1}` is subsingleton, then `ker (b m (m + 1)) = ⊥`. -/
theorem no_top_length_cycles_of_hh_zero (A : IdempotentSplitAlg k ι) (m : ℕ)
    [Subsingleton (HH A (m + 1) (m + 1))] :
    LinearMap.ker (b A m (m + 1)) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have h0 : (⟨x, hx⟩ : LinearMap.ker (b A m (m + 1))) = 0 := by
    apply (hhTopEquivKer A m).symm.injective
    exact Subsingleton.elim _ _
  exact congrArg Subtype.val h0

/-! ### Idempotent corner algebras and corner cycle vanishing -/

/-- The idempotent corner algebra `e_S A e_S` supported on a subset `S : Finset ι`. -/
def corner (A : IdempotentSplitAlg k ι) (S : Finset ι) :
    IdempotentSplitAlg k {i : ι // i ∈ S} where
  hom i j q := A.hom i.val j.val q
  addCommGroup i j q := A.addCommGroup i.val j.val q
  module i j q := A.module i.val j.val q
  comp := A.comp
  comp_assoc := A.comp_assoc
  weightZeroDiag i := A.weightZeroDiag i.val
  weightZeroOff h := A.weightZeroOff (fun h' => h (Subtype.ext h'))

/-- Inclusion of a corner word into the ambient algebra `A`. -/
def cornerWordIncl (A : IdempotentSplitAlg k ι) (S : Finset ι) {p q : ℕ}
    (w : Word (corner A S) p q) : Word A p q where
  obj r := (w.obj r).val
  wt := w.wt
  wt_pos := w.wt_pos
  wt_sum := w.wt_sum
  arrow := w.arrow

/-- Restriction of a word whose objects all lie in `S` to a corner word. -/
def cornerWordProj (A : IdempotentSplitAlg k ι) (S : Finset ι) {p q : ℕ}
    (w : Word A p q) (h : ∀ r, w.obj r ∈ S) : Word (corner A S) p q where
  obj r := ⟨w.obj r, h r⟩
  wt := w.wt
  wt_pos := w.wt_pos
  wt_sum := w.wt_sum
  arrow := w.arrow

theorem cornerWordIncl_face (A : IdempotentSplitAlg k ι) (S : Finset ι) {p q : ℕ}
    (r : Fin (p + 2)) (w : Word (corner A S) (p + 1) q) :
    cornerWordIncl A S (Word.face r w) = Word.face r (cornerWordIncl A S w) := by
  refine Word.ext rfl rfl (fun t => ?_)
  by_cases ht : t = mergeSlot r
  · exact (Word.face_arrow_eq r w ht).trans (Word.face_arrow_eq r (cornerWordIncl A S w) ht).symm
  · exact (Word.face_arrow_ne r w ht).trans (Word.face_arrow_ne r (cornerWordIncl A S w) ht).symm

/-- Chain-map inclusion `Chains (corner A S) p q →ₗ[k] Chains A p q`. -/
def cornerIncl (A : IdempotentSplitAlg k ι) (S : Finset ι) (p q : ℕ) :
    Chains (corner A S) p q →ₗ[k] Chains A p q :=
  liftChains (corner A S) (fun w => tensor A (cornerWordIncl A S w))
    (fun w s f g => tensor_update_add A (cornerWordIncl A S w) s f g)
    (fun w s c f => tensor_update_smul A (cornerWordIncl A S w) s c f)

@[simp]
theorem cornerIncl_tensor (A : IdempotentSplitAlg k ι) (S : Finset ι) {p q : ℕ}
    (w : Word (corner A S) p q) :
    cornerIncl A S p q (tensor (corner A S) w) = tensor A (cornerWordIncl A S w) :=
  liftChains_tensor (corner A S) _ _ _ w

/-- Linear retraction `Chains A p q →ₗ[k] Chains (corner A S) p q` projecting onto words
all of whose objects lie in `S`. -/
def cornerProj (A : IdempotentSplitAlg k ι) (S : Finset ι) (p q : ℕ) :
    Chains A p q →ₗ[k] Chains (corner A S) p q := by
  classical
  exact liftChains A
    (fun w => if h : ∀ r, w.obj r ∈ S then tensor (corner A S) (cornerWordProj A S w h) else 0)
    (fun w s f g => by
      by_cases h : ∀ r, w.obj r ∈ S
      · split_ifs
        · exact tensor_update_add (corner A S) (cornerWordProj A S w h) s f g
        all_goals contradiction
      · split_ifs
        · exact (h ‹_›).elim
        · exact (h ‹_›).elim
        · exact (h ‹_›).elim
        · exact (h ‹_›).elim
        · exact (h ‹_›).elim
        · exact (h ‹_›).elim
        · exact (h ‹_›).elim
        · exact (add_zero 0).symm)
    (fun w s c f => by
      by_cases h : ∀ r, w.obj r ∈ S
      · split_ifs
        · exact tensor_update_smul (corner A S) (cornerWordProj A S w h) s c f
        all_goals contradiction
      · split_ifs
        · exact (h ‹_›).elim
        · exact (h ‹_›).elim
        · exact (h ‹_›).elim
        · exact (smul_zero c).symm)

theorem cornerProj_comp_cornerIncl (A : IdempotentSplitAlg k ι) (S : Finset ι) (p q : ℕ) :
    cornerProj A S p q ∘ₗ cornerIncl A S p q = LinearMap.id := by
  refine chains_linearMap_ext (corner A S) (fun w => ?_)
  have hmem : ∀ r, (cornerWordIncl A S w).obj r ∈ S := fun r => (w.obj r).prop
  simp only [LinearMap.comp_apply, LinearMap.id_apply, cornerIncl_tensor, cornerProj,
    liftChains_tensor]
  split_ifs
  exact congrArg (tensor (corner A S)) (Word.ext (funext fun _ => rfl) rfl (fun _ => HEq.rfl))

/-- The corner inclusion `cornerIncl A S p q` is injective. -/
theorem cornerIncl_injective (A : IdempotentSplitAlg k ι) (S : Finset ι) (p q : ℕ) :
    Function.Injective (cornerIncl A S p q) :=
  Function.LeftInverse.injective (LinearMap.congr_fun (cornerProj_comp_cornerIncl A S p q))

/-- `cornerIncl` commutes with the Hochschild boundary `b`. -/
theorem b_comp_cornerIncl (A : IdempotentSplitAlg k ι) (S : Finset ι) (p q : ℕ) :
    b A p q ∘ₗ cornerIncl A S (p + 1) q = cornerIncl A S p q ∘ₗ b (corner A S) p q := by
  refine chains_linearMap_ext (corner A S) (fun w => ?_)
  simp only [LinearMap.comp_apply, cornerIncl_tensor, b_tensor, map_sum, map_smul,
    cornerWordIncl_face]

/-- **Theorem 3b (Corner cycle vanishing, Prop. 7.2(1) / §C.3(b))**:
If `A` has no nonzero `p`-cycles of weight `q` (in particular, if `HH_{m+1}(A)_{m+1} = 0` at
`p = m, q = m + 1`), then every idempotent corner `corner A S` also has no nonzero cycles. -/
theorem corner_ker_b_eq_bot (A : IdempotentSplitAlg k ι) (S : Finset ι) (p q : ℕ)
    (hker : LinearMap.ker (b A p q) = ⊥) :
    LinearMap.ker (b (corner A S) p q) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  apply cornerIncl_injective A S (p + 1) q
  rw [map_zero]
  have hmem : cornerIncl A S (p + 1) q x ∈ LinearMap.ker (b A p q) := by
    rw [LinearMap.mem_ker]
    have hcomm := LinearMap.congr_fun (b_comp_cornerIncl A S p q) x
    simp only [LinearMap.comp_apply] at hcomm
    rw [hcomm, LinearMap.mem_ker.mp hx, map_zero]
  rw [hker] at hmem
  exact hmem

theorem corner_subcomplex_no_top_length_cycles (A : IdempotentSplitAlg k ι) (S : Finset ι) (m : ℕ)
    [Subsingleton (HH A (m + 1) (m + 1))] :
    LinearMap.ker (b (corner A S) m (m + 1)) = ⊥ :=
  corner_ker_b_eq_bot A S m (m + 1) (no_top_length_cycles_of_hh_zero A m)

/-- Corollary: if `HH_{m+1}(A)_{m+1} = 0`, then `HH_{m+1}(e_S A e_S)_{m+1} = 0` for every
idempotent corner `S : Finset ι`. -/
theorem corner_hh_top_subsingleton (A : IdempotentSplitAlg k ι) (S : Finset ι) (m : ℕ)
    [Subsingleton (HH A (m + 1) (m + 1))] :
    Subsingleton (HH (corner A S) (m + 1) (m + 1)) := by
  have hker := corner_subcomplex_no_top_length_cycles A S m
  refine ⟨fun x y => (hhTopEquivKer (corner A S) m).injective ?_⟩
  apply Subtype.ext
  have hx : ((hhTopEquivKer (corner A S) m) x).val = 0 := by
    simpa [hker] using ((hhTopEquivKer (corner A S) m) x).prop
  have hy : ((hhTopEquivKer (corner A S) m) y).val = 0 := by
    simpa [hker] using ((hhTopEquivKer (corner A S) m) y).prop
  rw [hx, hy]

/-! ### Weight-zero concentration (Paper X l. 1761–1768, §C4) -/

/-- The canonical weight-0 length-0 cyclic word supported at `i : ι` with scalar arrow `1`. -/
def wordZeroZero (A : IdempotentSplitAlg k ι) (i : ι) : Word A 0 0 where
  obj _ := i
  wt _ := 0
  wt_pos r := Fin.elim0 r
  wt_sum := by simp
  arrow _ := (A.weightZeroDiag i).symm 1

/-- Evaluate a weight-0 length-0 word in `ι →₀ k` via `A.weightZeroDiag`. -/
def evalZeroZero (A : IdempotentSplitAlg k ι) (w : Word A 0 0) : ι →₀ k :=
  Finsupp.single (w.obj 0)
    (A.weightZeroDiag (w.obj 0)
      (A.castHom rfl (congrArg w.obj (Fin.eq_zero (next 0))) (by simpa using w.wt_sum) (w.arrow 0)))

private theorem evalZeroZero_update (A : IdempotentSplitAlg k ι) (w : Word A 0 0)
    (f : A.hom (w.obj 0) (w.obj (next 0)) (w.wt 0)) :
    evalZeroZero A (w.update 0 f) =
      Finsupp.single (w.obj 0)
        (A.weightZeroDiag (w.obj 0)
          (A.castHom rfl (congrArg w.obj (Fin.eq_zero (next 0)))
            (by simpa using w.wt_sum) f)) := by
  dsimp only [evalZeroZero]
  refine congrArg (Finsupp.single (w.obj 0)) (congrArg (A.weightZeroDiag (w.obj 0)) ?_)
  refine eq_of_heq ((A.castHom_heq _ _ _ _).trans ?_)
  rw [Word.update_arrow_eq]
  exact (A.castHom_heq _ _ _ _).symm

/-- Explicit `k`-linear equivalence `Chains A 0 0 ≃ₗ[k] (ι →₀ k)`. -/
def chainsZeroZeroEquivFinsupp (A : IdempotentSplitAlg k ι) :
    Chains A 0 0 ≃ₗ[k] (ι →₀ k) := by
  let toFun : Chains A 0 0 →ₗ[k] (ι →₀ k) :=
    liftChains A (evalZeroZero A)
      (fun w s f g => by
        obtain rfl : s = 0 := Fin.eq_zero s
        rw [evalZeroZero_update, evalZeroZero_update, evalZeroZero_update,
          A.castHom_add, map_add, Finsupp.single_add])
      (fun w s c f => by
        obtain rfl : s = 0 := Fin.eq_zero s
        rw [evalZeroZero_update, evalZeroZero_update,
          A.castHom_smul, map_smul, Finsupp.smul_single])
  let invFun : (ι →₀ k) →ₗ[k] Chains A 0 0 :=
    Finsupp.linearCombination k (fun i => tensor A (wordZeroZero A i))
  refine LinearEquiv.ofLinearMap toFun invFun ?_ ?_
  · apply Finsupp.lhom_ext'
    intro i
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply, invFun,
      Finsupp.linearCombination_single, one_smul, toFun, liftChains_tensor, evalZeroZero]
    refine congrArg (Finsupp.single i) ?_
    have hcast : A.castHom rfl (congrArg (wordZeroZero A i).obj (Fin.eq_zero (next 0)))
        (by simpa using (wordZeroZero A i).wt_sum) ((wordZeroZero A i).arrow 0) =
        (A.weightZeroDiag i).symm 1 :=
      eq_of_heq (A.castHom_heq _ _ _ _)
    dsimp only [wordZeroZero] at hcast ⊢
    rw [hcast]
    exact (A.weightZeroDiag i).apply_symm_apply 1
  · refine chains_linearMap_ext A (fun w => ?_)
    let i := w.obj 0
    have hwt0 : w.wt 0 = 0 := by simpa using w.wt_sum
    let c : k := A.weightZeroDiag i
      (A.castHom rfl (congrArg w.obj (Fin.eq_zero (next 0))) hwt0 (w.arrow 0))
    have hw : w = (wordZeroZero A i).update 0 (c • (wordZeroZero A i).arrow 0) := by
      refine Word.ext (funext fun r => by rw [Fin.eq_zero r]; rfl)
        (funext fun r => by rw [Fin.eq_zero r]; exact hwt0)
        (fun r => ?_)
      rw [Fin.eq_zero r, Word.update_arrow_eq]
      have hcast := A.castHom_heq rfl (congrArg w.obj (Fin.eq_zero (next 0))) hwt0 (w.arrow 0)
      have heq : A.castHom rfl (congrArg w.obj (Fin.eq_zero (next 0))) hwt0 (w.arrow 0) =
          c • (A.weightZeroDiag i).symm 1 := by
        apply (A.weightZeroDiag i).injective
        rw [map_smul]
        simp [c]
      exact hcast.symm.trans (heq_of_eq heq)
    simp only [LinearMap.comp_apply, LinearMap.id_apply, toFun, invFun, liftChains_tensor,
      evalZeroZero, Finsupp.linearCombination_single]
    conv_rhs => rw [hw]
    rw [tensor_update_smul, Word.update_self]

/-- **Theorem 5 (Weight-zero concentration, A-C4, Paper X l. 1761–1768)**:
For any finite idempotent-split nonnegatively graded algebra `A` (with no directedness hypothesis),
all positive-length weight-0 chains vanish and `HH_0(A)_0 ≃ₗ[k] (ι → k)`. -/
theorem weight_zero_positive_chains_subsingleton (A : IdempotentSplitAlg k ι)
    {p : ℕ} (hp : 1 ≤ p) : Subsingleton (Chains A p 0) :=
  chains_subsingleton_of_weight_lt_length A hp

theorem weight_zero_positive_hh_subsingleton (A : IdempotentSplitAlg k ι)
    {p : ℕ} (hp : 1 ≤ p) : Subsingleton (HH A p 0) :=
  have : Subsingleton (Chains A p 0) := weight_zero_positive_chains_subsingleton A hp
  inferInstance

/-- Explicit `k`-linear equivalence `HH_0(A)_0 ≃ₗ[k] (ι → k)` for any finite idempotent-split
nonnegatively graded algebra `A`. -/
def weightZeroHHEquiv (A : IdempotentSplitAlg k ι) [Fintype ι] :
    HH A 0 0 ≃ₗ[k] (ι → k) :=
  have : Subsingleton (Chains A 1 0) := weight_zero_positive_chains_subsingleton A (le_refl 1)
  (hhEquivCyclesOfSubsingleton A 0 0).trans <|
    (Submodule.topEquiv (R := k) (M := Chains A 0 0)).trans <|
      (chainsZeroZeroEquivFinsupp A).trans (Finsupp.linearEquivFunOnFinite k k ι)

/-! ### Directed (triangular) algebras (§C.3(c)) -/

/-- `A` is directed with respect to a strict partial order `lt` on `ι` if every positive-weight
morphism space `A_q(i, j)` (`q ≥ 1`) vanishes unless `lt i j`. -/
structure IsDirected (A : IdempotentSplitAlg k ι) (lt : ι → ι → Prop) : Prop where
  /-- `lt` is irreflexive. -/
  irrefl : ∀ i, ¬ lt i i
  /-- `lt` is transitive. -/
  trans : ∀ {i j l}, lt i j → lt j l → lt i l
  /-- Positive-weight morphisms vanish outside `lt`. -/
  hom_subsingleton : ∀ {i j q}, 0 < q → ¬ lt i j → Subsingleton (A.hom i j q)

/-- Chain transitivity helper for a strict order `lt`: if `lt (f m) (f (m + 1))` holds for all
steps `a ≤ m < b`, then `lt (f a) (f b)` whenever `a < b`. -/
private theorem directed_chain_lt (lt : ι → ι → Prop)
    (htrans : ∀ {i j l}, lt i j → lt j l → lt i l)
    (f : ℕ → ι) {a b : ℕ} (hab : a < b)
    (hstep : ∀ m, a ≤ m → m < b → lt (f m) (f (m + 1))) :
    lt (f a) (f b) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases heq : a = b
    · subst heq; exact hstep a (le_refl a) (Nat.lt_succ_self a)
    · have hab' : a < b := by omega
      exact htrans (ih hab' (fun m h1 h2 => hstep m h1 (Nat.lt_succ_of_lt h2)))
        (hstep b (le_of_lt hab') (Nat.lt_succ_self b))

/-- **Theorem 4a (Directed algebras, §C.3(c))**: For a directed algebra `A`, no nonzero cyclic
relative normalized Hochschild chain of positive bar length `p ≥ 1` exists in any weight `q`. -/
theorem directed_positive_chains_subsingleton (A : IdempotentSplitAlg k ι)
    {lt : ι → ι → Prop} (hdir : IsDirected A lt) {p : ℕ} (hp : 1 ≤ p) (q : ℕ) :
    Subsingleton (Chains A p q) := by
  refine chains_subsingleton_of_forall_tensor_zero A (fun w => ?_)
  by_contra hne
  have hlt_of_pos : ∀ r : Fin (p + 1), 0 < w.wt r → lt (w.obj r) (w.obj (next r)) := by
    intro r hr
    by_contra hnot
    have : Subsingleton (A.hom (w.obj r) (w.obj (next r)) (w.wt r)) :=
      hdir.hom_subsingleton hr hnot
    exact hne (tensor_eq_zero_of_arrow_zero A w r (Subsingleton.elim _ _))
  let f : ℕ → ι := fun m => if h : m < p + 1 then w.obj ⟨m, h⟩ else w.obj 0
  have hf_step : ∀ m, 1 ≤ m → m < p + 1 → lt (f m) (f (m + 1)) := by
    intro m hm1 hmp
    have hpos : 0 < w.wt ⟨m, hmp⟩ := by
      have hm' : m - 1 < p := by omega
      have hsucc : (⟨m - 1, hm'⟩ : Fin p).succ = ⟨m, hmp⟩ := by ext; simp; omega
      rw [← hsucc]
      exact w.wt_pos ⟨m - 1, hm'⟩
    have hlt := hlt_of_pos ⟨m, hmp⟩ hpos
    have hfm : f m = w.obj ⟨m, hmp⟩ := by simp [f, hmp]
    have hfm1 : f (m + 1) = w.obj (next ⟨m, hmp⟩) := by
      by_cases hlt' : m + 1 < p + 1
      · simp [f, hlt', next]
      · simp [f, hlt', next]
    rw [hfm, hfm1]
    exact hlt
  have h1_lt_0 : lt (w.obj ⟨1, by omega⟩) (w.obj 0) := by
    have hchain := directed_chain_lt lt hdir.trans f (a := 1) (b := p + 1) (by omega) hf_step
    have h1 : f 1 = w.obj ⟨1, by omega⟩ := by simp [f, show 1 < p + 1 by omega]
    have h2 : f (p + 1) = w.obj 0 := by simp [f]
    rw [h1, h2] at hchain
    exact hchain
  have hnext0 : next (0 : Fin (p + 1)) = ⟨1, by omega⟩ := by
    ext; simp [next_val, show 1 < p + 1 by omega]
  by_cases hw0 : 0 < w.wt 0
  · have h01 : lt (w.obj 0) (w.obj ⟨1, by omega⟩) := by
      rw [← hnext0]; exact hlt_of_pos 0 hw0
    exact hdir.irrefl (w.obj 0) (hdir.trans h01 h1_lt_0)
  · have hw0eq : w.wt 0 = 0 := Nat.eq_zero_of_not_pos hw0
    by_cases hobj : w.obj 0 = w.obj ⟨1, by omega⟩
    · rw [← hobj] at h1_lt_0
      exact hdir.irrefl (w.obj 0) h1_lt_0
    · have hne0 : w.obj 0 ≠ w.obj (next 0) := by rw [hnext0]; exact hobj
      have : Subsingleton (A.hom (w.obj 0) (w.obj (next 0)) (w.wt 0)) := by
        rw [hw0eq]; exact A.weightZeroOff hne0
      exact hne (tensor_eq_zero_of_arrow_zero A w 0 (Subsingleton.elim _ _))

/-- For a directed algebra `A`, positive-weight chains of bar length `0` also vanish since `a_0`
is a positive-weight loop `i → i` and `¬ lt i i`. -/
theorem directed_zero_pos_chains_subsingleton (A : IdempotentSplitAlg k ι)
    {lt : ι → ι → Prop} (hdir : IsDirected A lt) {q : ℕ} (hq : 1 ≤ q) :
    Subsingleton (Chains A 0 q) := by
  refine chains_subsingleton_of_forall_tensor_zero A (fun w => ?_)
  have hwt0 : w.wt 0 = q := by simpa using w.wt_sum
  have hnext0 : next (0 : Fin 1) = 0 := Fin.eq_zero _
  have : Subsingleton (A.hom (w.obj 0) (w.obj (next 0)) (w.wt 0)) := by
    rw [hnext0, hwt0]
    exact hdir.hom_subsingleton hq (hdir.irrefl (w.obj 0))
  exact tensor_eq_zero_of_arrow_zero A w 0 (Subsingleton.elim _ _)

/-- **Theorem 4b (Directed `HH` vanishing and equivalence, §C.3(c))**: For a directed algebra `A`,
`HH_p(A)_q` vanishes for all `(p, q) ≠ (0, 0)`, and `HH_0(A)_0 ≃ₗ[k] (ι → k)`. -/
theorem directed_positive_hh_subsingleton (A : IdempotentSplitAlg k ι)
    {lt : ι → ι → Prop} (hdir : IsDirected A lt) {p : ℕ} (hp : 1 ≤ p) (q : ℕ) :
    Subsingleton (HH A p q) :=
  have : Subsingleton (Chains A p q) := directed_positive_chains_subsingleton A hdir hp q
  inferInstance

theorem directed_zero_pos_hh_subsingleton (A : IdempotentSplitAlg k ι)
    {lt : ι → ι → Prop} (hdir : IsDirected A lt) {q : ℕ} (hq : 1 ≤ q) :
    Subsingleton (HH A 0 q) :=
  have : Subsingleton (Chains A 0 q) := directed_zero_pos_chains_subsingleton A hdir hq
  inferInstance

theorem directed_hh_subsingleton_of_ne_zero (A : IdempotentSplitAlg k ι)
    {lt : ι → ι → Prop} (hdir : IsDirected A lt) {p q : ℕ} (h : p ≠ 0 ∨ q ≠ 0) :
    Subsingleton (HH A p q) := by
  rcases h with hp | hq
  · exact directed_positive_hh_subsingleton A hdir (Nat.pos_of_ne_zero hp) q
  · cases p with
    | zero => exact directed_zero_pos_hh_subsingleton A hdir (Nat.pos_of_ne_zero hq)
    | succ m => exact directed_positive_hh_subsingleton A hdir (Nat.succ_pos m) q

/-- For a directed finite idempotent-split algebra `A`, `HH_0(A)_0 ≃ₗ[k] (ι → k)`. -/
def directedHHEquiv (A : IdempotentSplitAlg k ι) [Fintype ι]
    {lt : ι → ι → Prop} (_hdir : IsDirected A lt) :
    HH A 0 0 ≃ₗ[k] (ι → k) :=
  weightZeroHHEquiv A

end ExoticS4.Hochschild.DirectedGraded
