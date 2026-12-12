/-
Simplex morphisms and the universal Eilenberg–Zilber / Alexander–Whitney /
contracting-homotopy algebra over `ℤ`.
Route S K.9; F l.254–266, 562–576; X l.4115–4127.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# Universal simplicial Eilenberg–Zilber and Alexander–Whitney algebra

This file develops the finite-ordinal simplex category `SimplexHom m n`
(`Fin (m + 1) →o Fin (n + 1)`) with its coface/codegeneracy identities, canonical
epi–mono factorization, and the universal `ℤ`-linear operators:
- `Univ.univEZ r s`: universal Eilenberg–Zilber shuffle;
- `Univ.awCompose r s` / `Univ.awPost p q`: universal Alexander–Whitney front/back splitting;
- `Univ.univHomotopy n`: universal Eilenberg–MacLane contracting homotopy
  satisfying `∂ h + h ∂ = id - EZ ∘ AW` and preserving degenerate simplices.
-/

@[expose] public section
noncomputable section

namespace ExoticS4.Strict.Simplicial

/-! ### Order-preserving maps of finite simplices -/

/-- Morphisms in the simplex category: monotone maps `Fin (m + 1) →o Fin (n + 1)`. -/
abbrev SimplexHom (m n : ℕ) : Type := Fin (m + 1) →o Fin (n + 1)

namespace SimplexHom

/-- Identity simplex morphism. -/
def id (n : ℕ) : SimplexHom n n := OrderHom.id

/-- Cast simplex morphism along an equality of dimensions. -/
def cast {m n : ℕ} (h : m = n) : SimplexHom m n where
  toFun x := ⟨x.val, by omega⟩
  monotone' _ _ hab := hab

/-- Composition of simplex morphisms. -/
def comp {l m n : ℕ} (β : SimplexHom m n) (α : SimplexHom l m) : SimplexHom l n :=
  OrderHom.comp β α

@[simp] theorem id_apply {n : ℕ} (x : Fin (n + 1)) : id n x = x := rfl

@[simp] theorem cast_val {m n : ℕ} (h : m = n) (x : Fin (m + 1)) : (cast h x).val = x.val := rfl

@[simp] theorem comp_apply {l m n : ℕ} (β : SimplexHom m n) (α : SimplexHom l m)
    (x : Fin (l + 1)) : (β.comp α) x = β (α x) := rfl

@[simp] theorem id_comp {m n : ℕ} (α : SimplexHom m n) : (id n).comp α = α := by
  ext x; rfl

@[simp] theorem comp_id {m n : ℕ} (α : SimplexHom m n) : α.comp (id m) = α := by
  ext x; rfl

theorem comp_assoc {a b c d : ℕ} (γ : SimplexHom c d) (β : SimplexHom b c)
    (α : SimplexHom a b) : (γ.comp β).comp α = γ.comp (β.comp α) := by
  ext x; rfl

@[simp] theorem cast_refl (n : ℕ) : cast (rfl : n = n) = id n := by
  ext x; rfl

@[simp] theorem cast_comp_cast {a b c : ℕ} (h₂ : b = c) (h₁ : a = b) :
    (cast h₂).comp (cast h₁) = cast (h₁.trans h₂) := by
  ext x; rfl

/-- The `i`-th coface map `[n] → [n + 1]`, omitting `i`. -/
def coface (n : ℕ) (i : Fin (n + 2)) : SimplexHom n (n + 1) where
  toFun x := ⟨if x.val < i.val then x.val else x.val + 1, by split_ifs <;> omega⟩
  monotone' a b hab := by
    change (if a.val < i.val then a.val else a.val + 1) ≤
      (if b.val < i.val then b.val else b.val + 1)
    have : a.val ≤ b.val := hab
    split_ifs <;> omega

/-- The `j`-th codegeneracy map `[n + 1] → [n]`, collapsing `j` and `j + 1`. -/
def codegen (n : ℕ) (j : Fin (n + 1)) : SimplexHom (n + 1) n where
  toFun x := ⟨if x.val ≤ j.val then x.val else x.val - 1, by split_ifs <;> omega⟩
  monotone' a b hab := by
    change (if a.val ≤ j.val then a.val else a.val - 1) ≤
      (if b.val ≤ j.val then b.val else b.val - 1)
    have : a.val ≤ b.val := hab
    split_ifs <;> omega

theorem coface_val (n : ℕ) (i : Fin (n + 2)) (x : Fin (n + 1)) :
    (coface n i x).val = if x.val < i.val then x.val else x.val + 1 := rfl

theorem codegen_val (n : ℕ) (j : Fin (n + 1)) (x : Fin (n + 2)) :
    (codegen n j x).val = if x.val ≤ j.val then x.val else x.val - 1 := rfl

theorem coface_injective (n : ℕ) (i : Fin (n + 2)) : Function.Injective (coface n i) := by
  intro a b hab
  have h := congrArg Fin.val hab
  rw [coface_val, coface_val] at h
  apply Fin.ext; split_ifs at h <;> omega

theorem coface_ne (n : ℕ) (i : Fin (n + 2)) (x : Fin (n + 1)) : coface n i x ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [coface_val] at hv
  split_ifs at hv <;> omega

theorem codegen_surjective (n : ℕ) (j : Fin (n + 1)) : Function.Surjective (codegen n j) := by
  intro y
  by_cases hy : y.val ≤ j.val
  · refine ⟨⟨y.val, by omega⟩, Fin.ext ?_⟩
    rw [codegen_val, ite_eq_left_iff.2 (by dsimp; omega)]
  · refine ⟨⟨y.val + 1, by omega⟩, Fin.ext ?_⟩
    rw [codegen_val, ite_eq_right_iff.2 (by dsimp; omega)]; dsimp

theorem coface_comp_coface {n : ℕ} {i j : Fin (n + 2)} (h : i ≤ j) :
    (coface (n + 1) j.succ).comp (coface n i) = (coface (n + 1) i.castSucc).comp (coface n j) := by
  ext x
  have hij : i.val ≤ j.val := h
  simp only [comp_apply, coface_val, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> omega

theorem codegen_comp_coface_le {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (h : i ≤ j.castSucc) :
    (codegen (n + 1) j.succ).comp (coface (n + 1) i.castSucc) =
      (coface n i).comp (codegen n j) := by
  ext x
  have hij : i.val ≤ j.val := h
  simp only [comp_apply, coface_val, codegen_val, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> omega

theorem codegen_comp_coface_self {n : ℕ} (j : Fin (n + 1)) :
    (codegen n j).comp (coface n j.castSucc) = id n := by
  ext x; simp only [comp_apply, id_apply, coface_val, codegen_val, Fin.val_castSucc]
  split_ifs <;> omega

theorem codegen_comp_coface_succ {n : ℕ} (j : Fin (n + 1)) :
    (codegen n j).comp (coface n j.succ) = id n := by
  ext x; simp only [comp_apply, id_apply, coface_val, codegen_val, Fin.val_succ]
  split_ifs <;> omega

theorem codegen_comp_coface_gt {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (h : j.castSucc < i) :
    (codegen (n + 1) j.castSucc).comp (coface (n + 1) i.succ) =
      (coface n i).comp (codegen n j) := by
  ext x
  have hij : j.val < i.val := h
  simp only [comp_apply, coface_val, codegen_val, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> omega

theorem codegen_comp_codegen {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    (codegen n i).comp (codegen (n + 1) j.succ) =
      (codegen n j).comp (codegen (n + 1) i.castSucc) := by
  ext x
  have hij : i.val ≤ j.val := h
  simp only [comp_apply, codegen_val, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> omega

/-- Front `r`-face inclusion `[r] → [n]` (for `r + s = n`), `x ↦ x`. -/
def front (r s n : ℕ) (h : r + s = n) : SimplexHom r n where
  toFun x := ⟨x.val, by omega⟩
  monotone' _ _ hab := hab

/-- Back `s`-face inclusion `[s] → [n]` (for `r + s = n`), `x ↦ r + x`. -/
def back (r s n : ℕ) (h : r + s = n) : SimplexHom s n where
  toFun x := ⟨r + x.val, by omega⟩
  monotone' _ _ hab := Nat.add_le_add_left hab r

@[simp] theorem front_val (r s n : ℕ) (h : r + s = n) (x : Fin (r + 1)) :
    (front r s n h x).val = x.val := rfl

@[simp] theorem back_val (r s n : ℕ) (h : r + s = n) (x : Fin (s + 1)) :
    (back r s n h x).val = r + x.val := rfl

/-- Cone operator prepending `0`: `cone α : [k + 1] → [n]`. -/
def cone {k n : ℕ} (α : SimplexHom k n) : SimplexHom (k + 1) n where
  toFun x := if h : x.val = 0 then 0 else α ⟨x.val - 1, by omega⟩
  monotone' a b hab := by
    change (if h : a.val = 0 then 0 else α ⟨a.val - 1, by omega⟩) ≤
      (if h : b.val = 0 then 0 else α ⟨b.val - 1, by omega⟩)
    split_ifs with ha hb
    · exact le_rfl
    · exact Fin.zero_le _
    · exfalso; have : a.val ≤ b.val := hab; omega
    · exact α.monotone' (show a.val - 1 ≤ b.val - 1 by have : a.val ≤ b.val := hab; omega)

/-- Shift operator fixing `0` and incrementing the rest: `lift0 α : [k + 1] → [n + 1]`. -/
def lift0 {k n : ℕ} (α : SimplexHom k n) : SimplexHom (k + 1) (n + 1) where
  toFun x := if h : x.val = 0 then 0 else (α ⟨x.val - 1, by omega⟩).succ
  monotone' a b hab := by
    change (if h : a.val = 0 then 0 else (α ⟨a.val - 1, by omega⟩).succ) ≤
      (if h : b.val = 0 then 0 else (α ⟨b.val - 1, by omega⟩).succ)
    split_ifs with ha hb
    · exact le_rfl
    · exact Fin.zero_le _
    · exfalso; have : a.val ≤ b.val := hab; omega
    · exact Fin.succ_le_succ_iff.2
        (α.monotone' (show a.val - 1 ≤ b.val - 1 by have : a.val ≤ b.val := hab; omega))

theorem cone_apply_zero {k n : ℕ} (α : SimplexHom k n) : cone α 0 = 0 := rfl

theorem cone_apply_succ {k n : ℕ} (α : SimplexHom k n) (x : Fin (k + 1)) :
    cone α x.succ = α x := by
  change (if h : x.val + 1 = 0 then 0 else α ⟨x.val + 1 - 1, by omega⟩) = α x
  simp

theorem lift0_apply_zero {k n : ℕ} (α : SimplexHom k n) : lift0 α 0 = 0 := rfl

theorem lift0_apply_succ {k n : ℕ} (α : SimplexHom k n) (x : Fin (k + 1)) :
    lift0 α x.succ = (α x).succ := by
  change (if h : x.val + 1 = 0 then 0 else (α ⟨x.val + 1 - 1, by omega⟩).succ) = (α x).succ
  simp

theorem cone_comp_coface_zero {k n : ℕ} (α : SimplexHom k n) :
    (cone α).comp (coface k 0) = α := by
  ext x
  have h : coface k 0 x = x.succ := Fin.ext (by rw [coface_val]; simp)
  rw [comp_apply, h, cone_apply_succ]

theorem cone_comp_coface_succ {k n : ℕ} (α : SimplexHom (k + 1) n) (i : Fin (k + 2)) :
    (cone α).comp (coface (k + 1) i.succ) = cone (α.comp (coface k i)) := by
  ext x
  refine Fin.cases ?_ (fun y => ?_) x
  · have h : coface (k + 1) i.succ 0 = 0 := Fin.ext (by rw [coface_val]; simp)
    rw [comp_apply, h, cone_apply_zero, cone_apply_zero]
  · have h : coface (k + 1) i.succ y.succ = (coface k i y).succ := by
      apply Fin.ext; simp only [coface_val, Fin.val_succ]; split_ifs <;> omega
    rw [comp_apply, h, cone_apply_succ, cone_apply_succ, comp_apply]

theorem codegen_comp_cone {k n : ℕ} (j : Fin (n + 1)) (α : SimplexHom k (n + 1)) :
    (codegen n j).comp (cone α) = cone ((codegen n j).comp α) := by
  ext x
  refine Fin.cases ?_ (fun y => ?_) x
  · rw [comp_apply, cone_apply_zero, cone_apply_zero, codegen_val]; simp
  · rw [comp_apply, cone_apply_succ, cone_apply_succ, comp_apply]

theorem lift0_id (n : ℕ) : lift0 (id n) = id (n + 1) := by
  ext x
  refine Fin.cases ?_ (fun y => ?_) x
  · rfl
  · rw [lift0_apply_succ, id_apply, id_apply]

theorem lift0_comp {l m n : ℕ} (β : SimplexHom m n) (α : SimplexHom l m) :
    lift0 (β.comp α) = (lift0 β).comp (lift0 α) := by
  ext x
  refine Fin.cases ?_ (fun y => ?_) x
  · rfl
  · rw [comp_apply, lift0_apply_succ, lift0_apply_succ, lift0_apply_succ, comp_apply]

theorem lift0_cast {m n : ℕ} (h : m = n) :
    lift0 (cast h) = cast (congrArg (· + 1) h) := by
  ext x
  refine Fin.cases ?_ (fun y => ?_) x
  · rfl
  · simp [lift0_apply_succ]

theorem lift0_coface {n : ℕ} (i : Fin (n + 2)) :
    lift0 (coface n i) = coface (n + 1) i.succ := by
  ext x
  refine Fin.cases ?_ (fun y => ?_) x
  · rw [lift0_apply_zero, coface_val]; simp
  · simp only [lift0_apply_succ, coface_val, Fin.val_succ]; split_ifs <;> omega

theorem lift0_codegen {n : ℕ} (j : Fin (n + 1)) :
    lift0 (codegen n j) = codegen (n + 1) j.succ := by
  ext x
  refine Fin.cases ?_ (fun y => ?_) x
  · rw [lift0_apply_zero, codegen_val]; simp
  · simp only [lift0_apply_succ, codegen_val, Fin.val_succ]; split_ifs <;> omega

theorem lift0_comp_coface_zero {k n : ℕ} (α : SimplexHom k n) :
    (lift0 α).comp (coface k 0) = (coface n 0).comp α := by
  ext x
  have h1 : coface k 0 x = x.succ := Fin.ext (by rw [coface_val]; simp)
  have h2 : coface n 0 (α x) = (α x).succ := Fin.ext (by rw [coface_val]; simp)
  rw [comp_apply, comp_apply, h1, lift0_apply_succ, h2]

theorem lift0_comp_coface_one_lift0 {k n : ℕ} (α : SimplexHom k n) :
    (lift0 (lift0 α)).comp (coface (k + 1) (0 : Fin (k + 2)).succ) =
      (coface (n + 1) (0 : Fin (n + 2)).succ).comp (lift0 α) := by
  ext x
  refine Fin.cases ?_ (fun y => ?_) x
  · have h1 : coface (k + 1) (0 : Fin (k + 2)).succ 0 = 0 := Fin.ext (by rw [coface_val]; simp)
    have h2 : coface (n + 1) (0 : Fin (n + 2)).succ 0 = 0 := Fin.ext (by rw [coface_val]; simp)
    rw [comp_apply, comp_apply, h1, lift0_apply_zero, lift0_apply_zero, h2]
  · have h1 : coface (k + 1) (0 : Fin (k + 2)).succ y.succ = y.succ.succ := Fin.ext (by
      rw [coface_val]; split_ifs <;> simp_all)
    have h2 : coface (n + 1) (0 : Fin (n + 2)).succ (α y).succ = (α y).succ.succ := Fin.ext (by
      rw [coface_val]; split_ifs <;> simp_all)
    rw [comp_apply, comp_apply, h1, lift0_apply_succ, lift0_apply_succ, h2]

theorem lift0_comp_codegen_zero_comp_coface_one {k n : ℕ} (α : SimplexHom k n) :
    (lift0 (α.comp (codegen k 0))).comp (coface (k + 1) (0 : Fin (k + 2)).succ) = lift0 α := by
  ext x
  refine Fin.cases ?_ (fun y => ?_) x
  · have h1 : coface (k + 1) (0 : Fin (k + 2)).succ 0 = 0 := Fin.ext (by rw [coface_val]; simp)
    rw [comp_apply, h1, lift0_apply_zero, lift0_apply_zero]
  · have h1 : coface (k + 1) (0 : Fin (k + 2)).succ y.succ = y.succ.succ := Fin.ext (by
      rw [coface_val]; split_ifs <;> simp_all)
    have h2 : codegen k 0 y.succ = y := Fin.ext (by
      rw [codegen_val]; split_ifs <;> simp_all)
    rw [comp_apply, h1, lift0_apply_succ, comp_apply, h2, lift0_apply_succ]

theorem codegen_zero_comp_coface_zero (n : ℕ) :
    (codegen n 0).comp (coface n 0) = id n :=
  codegen_comp_coface_self 0

theorem codegen_zero_comp_coface_one (n : ℕ) :
    (codegen n 0).comp (coface n (0 : Fin (n + 1)).succ) = id n :=
  codegen_comp_coface_succ 0

theorem codegen_zero_comp_coface_succ_succ {n : ℕ} (i : Fin (n + 1)) :
    (codegen (n + 1) 0).comp (coface (n + 1) i.succ.succ) =
      (coface n i.succ).comp (codegen n 0) :=
  codegen_comp_coface_gt (i := i.succ) (j := 0) (Fin.succ_pos i)

theorem cast_comp_coface {m n : ℕ} (h : m = n) (i : Fin (m + 2)) :
    (cast (congrArg (· + 1) h)).comp (coface m i) =
      (coface n (Fin.cast (congrArg (· + 2) h) i)).comp (cast h) := by
  subst h; ext x; rfl

theorem cast_comp_codegen {m n : ℕ} (h : m = n) (j : Fin (m + 1)) :
    (cast h).comp (codegen m j) =
      (codegen n (Fin.cast (congrArg (· + 1) h) j)).comp (cast (congrArg (· + 1) h)) := by
  subst h; ext x; rfl

theorem front_comp_coface_le {r s n : ℕ} (h : r + s = n) (i : Fin (r + 1)) :
    (front (r + 1) s (n + 1) (by omega)).comp (coface r i.castSucc) =
      (coface n ⟨i.val, by omega⟩).comp (front r s n h) := by
  ext x
  rw [comp_apply, comp_apply, front_val, coface_val, coface_val, front_val]
  split_ifs <;> simp_all

theorem back_eq_coface_le_comp_back {r s n : ℕ} (h : r + s = n) (i : Fin (r + 1)) :
    back (r + 1) s (n + 1) (by omega) = (coface n ⟨i.val, by omega⟩).comp (back r s n h) := by
  ext x
  rw [comp_apply, back_val, coface_val, back_val]
  split_ifs <;> simp_all <;> omega

theorem front_comp_coface_last {r s n : ℕ} (h : r + s = n) :
    (front (r + 1) s (n + 1) (by omega)).comp (coface r (Fin.last (r + 1))) =
      front r (s + 1) (n + 1) (by omega) := by
  ext x
  rw [comp_apply, front_val, coface_val, front_val]
  split_ifs; · rfl
  · simp_all; omega

theorem back_comp_coface_zero {r s n : ℕ} (h : r + s = n) :
    (back r (s + 1) (n + 1) (by omega)).comp (coface s 0) =
      back (r + 1) s (n + 1) (by omega) := by
  ext x
  rw [comp_apply, back_val, coface_val, back_val]
  split_ifs; · simp_all
  · omega

theorem back_comp_coface_succ {r s n : ℕ} (h : r + s = n) (k : Fin (s + 1)) :
    (back r (s + 1) (n + 1) (by omega)).comp (coface s k.succ) =
      (coface n ⟨r + k.val + 1, by omega⟩).comp (back r s n h) := by
  ext x
  rw [comp_apply, comp_apply, back_val, coface_val, coface_val, back_val]
  split_ifs <;> simp_all <;> omega

theorem front_eq_coface_gt_comp_front {r s n : ℕ} (h : r + s = n) (k : Fin (s + 1)) :
    front r (s + 1) (n + 1) (by omega) =
      (coface n ⟨r + k.val + 1, by omega⟩).comp (front r s n h) := by
  ext x
  rw [comp_apply, front_val, coface_val, front_val]
  split_ifs; · rfl
  · simp_all; omega

theorem lift0_front {r s n : ℕ} (h : r + s = n) :
    lift0 (front r s n h) = front (r + 1) s (n + 1) (by omega) := by
  ext x
  refine Fin.cases ?_ (fun y => ?_) x
  · rfl
  · simp [lift0_apply_succ]

theorem codegen_zero_comp_back {r s n : ℕ} (h : r + s = n) :
    (codegen n 0).comp (back (r + 1) s (n + 1) (by omega)) = back r s n h := by
  ext x
  rw [comp_apply, codegen_val, back_val, back_val]
  split_ifs <;> simp_all

theorem back_zero (s : ℕ) : back 0 s s (zero_add s) = id s := by
  ext x; simp

theorem front_zero (r : ℕ) : front r 0 r (add_zero r) = id r := by
  ext x; simp

/-- A simplex morphism is degenerate if it identifies two adjacent vertices. -/
def IsDegenerate {k n : ℕ} (α : SimplexHom k n) : Prop :=
  ∃ j : Fin k, α j.castSucc = α j.succ

/-- A pair of simplex morphisms is jointly degenerate if both identify the same adjacent pair. -/
def IsDegeneratePair {k n : ℕ} (p : SimplexHom k n × SimplexHom k n) : Prop :=
  ∃ j : Fin k, p.1 j.castSucc = p.1 j.succ ∧ p.2 j.castSucc = p.2 j.succ

theorem isDegenerate_of_gt {k n : ℕ} (α : SimplexHom k n) (h : n < k) : IsDegenerate α := by
  by_contra hnot
  have hlt : ∀ j : Fin k, (α j.castSucc).val < (α j.succ).val := fun j =>
    lt_of_le_of_ne (α.monotone' (Nat.le_succ j.val)) (fun heq => hnot ⟨j, Fin.ext heq⟩)
  have hge : ∀ m (hm : m ≤ k), m ≤ (α ⟨m, by omega⟩).val := by
    intro m hm
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have h1 := ih (by omega)
      have h2 := hlt ⟨m, by omega⟩
      change (α ⟨m, by omega⟩).val < (α ⟨m + 1, by omega⟩).val at h2
      omega
  have := hge k le_rfl
  have := (α ⟨k, by omega⟩).isLt
  omega

theorem exists_common_repeat_of_sum_lt {m a b : ℕ} (α : SimplexHom m a) (β : SimplexHom m b)
    (h : a + b < m) : ∃ j : Fin m, α j.castSucc = α j.succ ∧ β j.castSucc = β j.succ := by
  by_contra hnot
  have hlt : ∀ j : Fin m, (α j.castSucc).val + (β j.castSucc).val <
      (α j.succ).val + (β j.succ).val := by
    intro j
    have ha : (α j.castSucc).val ≤ (α j.succ).val := α.monotone' (Nat.le_succ j.val)
    have hb : (β j.castSucc).val ≤ (β j.succ).val := β.monotone' (Nat.le_succ j.val)
    by_contra hle
    exact hnot ⟨j, Fin.ext (by omega), Fin.ext (by omega)⟩
  have hge : ∀ r (hr : r ≤ m), r ≤ (α ⟨r, by omega⟩).val + (β ⟨r, by omega⟩).val := by
    intro r hr
    induction r with
    | zero => exact Nat.zero_le _
    | succ r ih =>
      have h1 := ih (by omega)
      have h2 := hlt ⟨r, by omega⟩
      change (α ⟨r, by omega⟩).val + (β ⟨r, by omega⟩).val <
        (α ⟨r + 1, by omega⟩).val + (β ⟨r + 1, by omega⟩).val at h2
      omega
  have := hge m le_rfl
  have := (α ⟨m, by omega⟩).isLt
  have := (β ⟨m, by omega⟩).isLt
  omega

theorem isDegeneratePair_comp_left {k m n : ℕ} (γ : SimplexHom m n)
    {p : SimplexHom k m × SimplexHom k m} (hp : IsDegeneratePair p) :
    IsDegeneratePair (γ.comp p.1, γ.comp p.2) := by
  obtain ⟨j, h1, h2⟩ := hp
  exact ⟨j, congrArg γ h1, congrArg γ h2⟩

theorem isDegeneratePair_cone {k n : ℕ} {p : SimplexHom k n × SimplexHom k n}
    (hp : IsDegeneratePair p) : IsDegeneratePair (cone p.1, cone p.2) := by
  obtain ⟨j, h1, h2⟩ := hp
  refine ⟨j.succ, ?_, ?_⟩
  · change cone p.1 j.castSucc.succ = cone p.1 j.succ.succ
    rw [cone_apply_succ, cone_apply_succ, h1]
  · change cone p.2 j.castSucc.succ = cone p.2 j.succ.succ
    rw [cone_apply_succ, cone_apply_succ, h2]

theorem isDegenerate_comp_left {k m n : ℕ} (γ : SimplexHom m n)
    {α : SimplexHom k m} (hα : IsDegenerate α) : IsDegenerate (γ.comp α) := by
  obtain ⟨j, hj⟩ := hα
  exact ⟨j, congrArg γ hj⟩

theorem isDegenerate_lift0 {k n : ℕ} {α : SimplexHom k n} (hα : IsDegenerate α) :
    IsDegenerate (lift0 α) := by
  obtain ⟨j, hj⟩ := hα
  refine ⟨j.succ, ?_⟩
  change lift0 α j.castSucc.succ = lift0 α j.succ.succ
  rw [lift0_apply_succ, lift0_apply_succ, hj]

theorem factor_codegen {k n : ℕ} (α : SimplexHom (k + 1) n) (j : Fin (k + 1))
    (hj : α j.castSucc = α j.succ) :
    (α.comp (coface k j.castSucc)).comp (codegen k j) = α := by
  ext x
  rw [comp_apply, comp_apply]
  by_cases hx : x.val ≤ j.val
  · by_cases hlt : x.val < j.val
    · have h1 : coface k j.castSucc (codegen k j x) = x := by
        apply Fin.ext; simp only [coface_val, codegen_val, Fin.val_castSucc]; split_ifs <;> omega
      rw [h1]
    · have hxj : x = j.castSucc := Fin.ext (by simp only [Fin.val_castSucc]; omega)
      have h1 : coface k j.castSucc (codegen k j x) = j.succ := by
        apply Fin.ext; simp only [coface_val, codegen_val, Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> omega
      rw [h1, hxj, hj]
  · have h1 : coface k j.castSucc (codegen k j x) = x := by
      apply Fin.ext; simp only [coface_val, codegen_val, Fin.val_castSucc]; split_ifs <;> omega
    rw [h1]

/-- Remove a missed target value `i` from a simplex map. -/
def unface {k n : ℕ} (i : Fin (n + 2)) (α : SimplexHom k (n + 1))
    (hi : ∀ x, α x ≠ i) : SimplexHom k n where
  toFun x := ⟨if (α x).val < i.val then (α x).val else (α x).val - 1, by
    have := (α x).isLt
    have hne : (α x).val ≠ i.val := fun h => hi x (Fin.ext h)
    split_ifs <;> omega⟩
  monotone' a b hab := by
    have h : (α a).val ≤ (α b).val := α.monotone' hab
    have hna : (α a).val ≠ i.val := fun e => hi a (Fin.ext e)
    have hnb : (α b).val ≠ i.val := fun e => hi b (Fin.ext e)
    change (if (α a).val < i.val then (α a).val else (α a).val - 1) ≤
      (if (α b).val < i.val then (α b).val else (α b).val - 1)
    split_ifs <;> omega

theorem unface_val {k n : ℕ} (i : Fin (n + 2)) (α : SimplexHom k (n + 1))
    (hi : ∀ x, α x ≠ i) (x : Fin (k + 1)) :
    (unface i α hi x).val = if (α x).val < i.val then (α x).val else (α x).val - 1 := rfl

theorem coface_comp_unface {k n : ℕ} (i : Fin (n + 2)) (α : SimplexHom k (n + 1))
    (hi : ∀ x, α x ≠ i) : (coface n i).comp (unface i α hi) = α := by
  ext x
  have hne : (α x).val ≠ i.val := fun e => hi x (Fin.ext e)
  rw [comp_apply, coface_val, unface_val]
  split_ifs <;> omega

theorem unface_injective {k n : ℕ} (i : Fin (n + 2)) (α : SimplexHom k (n + 1))
    (hi : ∀ x, α x ≠ i) (hinj : Function.Injective α) :
    Function.Injective (unface i α hi) := by
  intro a b hab
  apply hinj
  rw [← coface_comp_unface i α hi]
  exact congrArg (coface n i) hab

theorem injective_eq_id {n : ℕ} (α : SimplexHom n n) (hinj : Function.Injective α) :
    α = id n := by
  have hlt : ∀ j : Fin n, (α j.castSucc).val < (α j.succ).val := fun j =>
    lt_of_le_of_ne (α.monotone' (Nat.le_succ j.val))
      (fun h => absurd (hinj (Fin.ext h)) (by simp [Fin.ext_iff]))
  have hge : ∀ m (hm : m ≤ n), m ≤ (α ⟨m, by omega⟩).val := by
    intro m hm
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have h1 := ih (by omega)
      have h2 := hlt ⟨m, by omega⟩
      change (α ⟨m, by omega⟩).val < (α ⟨m + 1, by omega⟩).val at h2
      omega
  have hle : ∀ m (hm : m ≤ n), (α ⟨n - m, by omega⟩).val ≤ n - m := by
    intro m hm
    induction m with
    | zero => have := (α ⟨n - 0, by omega⟩).isLt; omega
    | succ m ih =>
      have h1 := ih (by omega)
      have h2 := hlt ⟨n - (m + 1), by omega⟩
      have heq1 : (⟨n - (m + 1), by omega⟩ : Fin n).castSucc = ⟨n - (m + 1), by omega⟩ := rfl
      have heq2 : (⟨n - (m + 1), by omega⟩ : Fin n).succ = ⟨n - m, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq1, heq2] at h2
      omega
  ext x
  have h1 : x.val ≤ (α x).val := by
    have := hge x.val (by omega)
    exact this
  have h2 : (α x).val ≤ x.val := by
    have := hle (n - x.val) (by omega)
    have hx : (⟨n - (n - x.val), by omega⟩ : Fin (n + 1)) = x := Fin.ext (by dsimp; omega)
    rw [hx] at this
    omega
  rw [id_apply]
  omega

theorem surjective_eq_id {n : ℕ} (α : SimplexHom n n) (hsurj : Function.Surjective α) :
    α = id n :=
  injective_eq_id α (Finite.injective_iff_surjective.2 hsurj)

theorem le_of_injective {k n : ℕ} (α : SimplexHom k n) (hinj : Function.Injective α) : k ≤ n := by
  by_contra h
  obtain ⟨j, hj⟩ := isDegenerate_of_gt α (by omega)
  exact absurd (hinj hj) (by simp [Fin.ext_iff])

theorem le_of_surjective {m k : ℕ} (α : SimplexHom m k) (hsurj : Function.Surjective α) :
    k ≤ m := by
  have := Fintype.card_le_of_surjective α hsurj
  simp only [Fintype.card_fin] at this
  omega

/-- Canonical epi–mono middle dimension: image cardinality minus one. -/
def imagePred {m n : ℕ} (α : SimplexHom m n) : ℕ :=
  (Finset.image α Finset.univ).card - 1

theorem imagePred_succ {m n : ℕ} (α : SimplexHom m n) :
    imagePred α + 1 = (Finset.image α Finset.univ).card := by
  have hne : (Finset.image α Finset.univ).Nonempty :=
    ⟨α 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  have hpos := Finset.card_pos.2 hne
  dsimp [imagePred]
  omega

/-- The order-isomorphism between `Fin (imagePred α + 1)` and the image of `α`. -/
def imageEquiv {m n : ℕ} (α : SimplexHom m n) :
    Fin (imagePred α + 1) ≃o ↥(Finset.image α Finset.univ) :=
  Finset.orderIsoOfFin (Finset.image α Finset.univ) (imagePred_succ α).symm

/-- The monic factor of `α`. -/
def monoPart {m n : ℕ} (α : SimplexHom m n) : SimplexHom (imagePred α) n where
  toFun x := (imageEquiv α x).val
  monotone' _ _ h := (imageEquiv α).monotone h

/-- The epic factor of `α`. -/
def epiPart {m n : ℕ} (α : SimplexHom m n) : SimplexHom m (imagePred α) where
  toFun x := (imageEquiv α).symm ⟨α x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
  monotone' _ _ h := (imageEquiv α).symm.monotone (α.monotone h)

theorem monoPart_injective {m n : ℕ} (α : SimplexHom m n) : Function.Injective (monoPart α) :=
  fun _ _ h => (imageEquiv α).injective (Subtype.ext h)

theorem epiPart_surjective {m n : ℕ} (α : SimplexHom m n) : Function.Surjective (epiPart α) := by
  intro y
  obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (imageEquiv α y).property
  refine ⟨x, ?_⟩
  apply (imageEquiv α).injective
  apply Subtype.ext
  change (imageEquiv α ((imageEquiv α).symm ⟨α x, _⟩)).val = (imageEquiv α y).val
  rw [OrderIso.apply_symm_apply]
  exact hx

theorem monoPart_comp_epiPart {m n : ℕ} (α : SimplexHom m n) :
    (monoPart α).comp (epiPart α) = α := by
  ext x
  change ((imageEquiv α ((imageEquiv α).symm ⟨α x, _⟩)).val).val = (α x).val
  rw [OrderIso.apply_symm_apply]

end SimplexHom

/-! ### Universal simplicial algebra for Eilenberg–Zilber, Alexander–Whitney, and homotopy -/

/-- Formal `ℤ`-linear combinations of pairs of simplex morphisms `[m] → [n]`. -/
abbrev UnivPair (m n : ℕ) : Type := (SimplexHom m n × SimplexHom m n) →₀ ℤ

/-- Formal `ℤ`-linear combinations of pairs `([a] → [r], [b] → [s])`. -/
abbrev UnivBipair (a b r s : ℕ) : Type := (SimplexHom a r × SimplexHom b s) →₀ ℤ

namespace Univ

/-- Lift any pair-mapping function `f` linearly to `Finsupp`. -/
def mapPairs {α β : Type*} (f : α → β) (u : α →₀ ℤ) : β →₀ ℤ :=
  u.sum fun p c => Finsupp.single (f p) c

theorem mapPairs_zero {α β : Type*} (f : α → β) : mapPairs f 0 = 0 :=
  Finsupp.sum_zero_index

theorem mapPairs_add {α β : Type*} (f : α → β) (u v : α →₀ ℤ) :
    mapPairs f (u + v) = mapPairs f u + mapPairs f v :=
  Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by rw [Finsupp.single_add]

theorem mapPairs_neg {α β : Type*} (f : α → β) (u : α →₀ ℤ) :
    mapPairs f (-u) = -mapPairs f u := by
  have h := mapPairs_add f u (-u)
  rw [add_neg_cancel, mapPairs_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem mapPairs_sub {α β : Type*} (f : α → β) (u v : α →₀ ℤ) :
    mapPairs f (u - v) = mapPairs f u - mapPairs f v := by
  rw [sub_eq_add_neg, mapPairs_add, mapPairs_neg, ← sub_eq_add_neg]

theorem mapPairs_single {α β : Type*} (f : α → β) (p : α) (c : ℤ) :
    mapPairs f (Finsupp.single p c) = Finsupp.single (f p) c :=
  Finsupp.sum_single_index (by simp)

theorem mapPairs_zsmul {α β : Type*} (f : α → β) (a : ℤ) (u : α →₀ ℤ) :
    mapPairs f (a • u) = a • mapPairs f u := by
  induction u using Finsupp.induction_linear with
  | zero => rw [smul_zero, mapPairs_zero, smul_zero]
  | add u v hu hv => rw [smul_add, mapPairs_add, mapPairs_add, smul_add, hu, hv]
  | single p c => rw [Finsupp.smul_single, mapPairs_single, mapPairs_single, Finsupp.smul_single]

theorem mapPairs_sum {ι α β : Type*} (f : α → β) (s : Finset ι) (g : ι → α →₀ ℤ) :
    mapPairs f (∑ i ∈ s, g i) = ∑ i ∈ s, mapPairs f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mapPairs_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, mapPairs_add, ih, Finset.sum_insert ha]

theorem mapPairs_id {α : Type*} (u : α →₀ ℤ) : mapPairs _root_.id u = u := by
  induction u using Finsupp.induction_linear with
  | zero => exact mapPairs_zero _
  | add a b ha hb => rw [mapPairs_add, ha, hb]
  | single p c => exact mapPairs_single _ _ _

theorem mapPairs_comp {α β γ : Type*} (g : β → γ) (f : α → β) (u : α →₀ ℤ) :
    mapPairs g (mapPairs f u) = mapPairs (g ∘ f) u := by
  induction u using Finsupp.induction_linear with
  | zero => simp [mapPairs_zero]
  | add u v hu hv => rw [mapPairs_add, mapPairs_add, mapPairs_add, hu, hv]
  | single p c => simp [mapPairs_single]

theorem mapPairs_mem_support {α β : Type*} (f : α → β) (u : α →₀ ℤ) {q : β}
    (hq : q ∈ (mapPairs f u).support) : ∃ p ∈ u.support, f p = q := by
  classical
  by_contra hnot
  push Not at hnot
  have hval : mapPairs f u q = 0 := by
    change (u.sum fun p c => Finsupp.single (f p) c) q = 0
    rw [Finsupp.sum_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    exact Finsupp.single_eq_of_ne (hnot p hp).symm
  exact (Finsupp.mem_support_iff.1 hq) hval

theorem mem_support_finset_sum {ι α : Type*} (s : Finset ι) (f : ι → α →₀ ℤ) {x : α}
    (hx : x ∈ (∑ i ∈ s, f i).support) : ∃ i ∈ s, x ∈ (f i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hx
    rcases Finset.mem_union.1 (Finsupp.support_add hx) with h | h
    · exact ⟨a, Finset.mem_insert_self a s, h⟩
    · obtain ⟨i, hi, hxi⟩ := ih h
      exact ⟨i, Finset.mem_insert_of_mem hi, hxi⟩

/-- Cast domain dimension of a `UnivBipair` via `SimplexHom.cast` (no dependent `▸`). -/
def castDom {m m' r s : ℕ} (h : m = m') (u : UnivBipair m m r s) : UnivBipair m' m' r s :=
  mapPairs (fun p => (p.1.comp (SimplexHom.cast h.symm), p.2.comp (SimplexHom.cast h.symm))) u

theorem castDom_refl {m r s : ℕ} (u : UnivBipair m m r s) : castDom rfl u = u := by
  unfold castDom
  have hf : (fun p : SimplexHom m r × SimplexHom m s =>
      (p.1.comp (SimplexHom.cast rfl), p.2.comp (SimplexHom.cast rfl))) = _root_.id := by
    funext p; simp
  rw [hf, mapPairs_id]

theorem castDom_comp {a b c r s : ℕ} (h₂ : b = c) (h₁ : a = b) (u : UnivBipair a a r s) :
    castDom h₂ (castDom h₁ u) = castDom (h₁.trans h₂) u := by
  unfold castDom
  rw [mapPairs_comp]; rfl

/-- Postcomposition with the positive simplicial boundary `∑ (-1)^i δ_i`. -/
def postBoundary {m n : ℕ} (u : UnivPair (m + 1) n) : UnivPair m n :=
  ∑ i : Fin (m + 2), (Int.negOnePow i.val : ℤ) •
    mapPairs (fun p => (p.1.comp (SimplexHom.coface m i), p.2.comp (SimplexHom.coface m i))) u

/-- Precomposition with the positive simplicial boundary `∑ (-1)^i δ_i`. -/
def preBoundary {m n : ℕ} (u : UnivPair m n) : UnivPair m (n + 1) :=
  ∑ i : Fin (n + 2), (Int.negOnePow i.val : ℤ) •
    mapPairs (fun p => ((SimplexHom.coface n i).comp p.1, (SimplexHom.coface n i).comp p.2)) u

/-- Universal cone operator on pairs. -/
def conePair {m n : ℕ} (u : UnivPair m n) : UnivPair (m + 1) n :=
  mapPairs (fun p => (SimplexHom.cone p.1, SimplexHom.cone p.2)) u

/-- Left composition with a single simplex morphism on both coordinates. -/
def preComp {m a b : ℕ} (γ : SimplexHom a b) (u : UnivPair m a) : UnivPair m b :=
  mapPairs (fun p => (γ.comp p.1, γ.comp p.2)) u

theorem postBoundary_zero {m n : ℕ} : postBoundary (0 : UnivPair (m + 1) n) = 0 := by
  simp [postBoundary, mapPairs_zero]

theorem postBoundary_add {m n : ℕ} (u v : UnivPair (m + 1) n) :
    postBoundary (u + v) = postBoundary u + postBoundary v := by
  simp only [postBoundary, mapPairs_add, smul_add, Finset.sum_add_distrib]

theorem postBoundary_neg {m n : ℕ} (u : UnivPair (m + 1) n) :
    postBoundary (-u) = -postBoundary u := by
  simp only [postBoundary, mapPairs_neg, smul_neg, Finset.sum_neg_distrib]

theorem postBoundary_sub {m n : ℕ} (u v : UnivPair (m + 1) n) :
    postBoundary (u - v) = postBoundary u - postBoundary v := by
  rw [sub_eq_add_neg, postBoundary_add, postBoundary_neg, ← sub_eq_add_neg]

theorem postBoundary_sum {ι : Type*} {m n : ℕ} (s : Finset ι) (f : ι → UnivPair (m + 1) n) :
    postBoundary (∑ i ∈ s, f i) = ∑ i ∈ s, postBoundary (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [postBoundary_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, postBoundary_add, ih, Finset.sum_insert ha]

theorem preBoundary_zero {m n : ℕ} : preBoundary (0 : UnivPair m n) = 0 := by
  simp [preBoundary, mapPairs_zero]

theorem preBoundary_add {m n : ℕ} (u v : UnivPair m n) :
    preBoundary (u + v) = preBoundary u + preBoundary v := by
  simp only [preBoundary, mapPairs_add, smul_add, Finset.sum_add_distrib]

theorem preBoundary_neg {m n : ℕ} (u : UnivPair m n) :
    preBoundary (-u) = -preBoundary u := by
  simp only [preBoundary, mapPairs_neg, smul_neg, Finset.sum_neg_distrib]

theorem preBoundary_sub {m n : ℕ} (u v : UnivPair m n) :
    preBoundary (u - v) = preBoundary u - preBoundary v := by
  rw [sub_eq_add_neg, preBoundary_add, preBoundary_neg, ← sub_eq_add_neg]

theorem preBoundary_sum {ι : Type*} {m n : ℕ} (s : Finset ι) (f : ι → UnivPair m n) :
    preBoundary (∑ i ∈ s, f i) = ∑ i ∈ s, preBoundary (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [preBoundary_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, preBoundary_add, ih, Finset.sum_insert ha]

theorem postBoundary_preBoundary {m n : ℕ} (u : UnivPair (m + 1) n) :
    postBoundary (preBoundary u) = preBoundary (postBoundary u) := by
  unfold postBoundary preBoundary
  simp only [mapPairs_sum, mapPairs_zsmul, mapPairs_comp, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm]; rfl

private theorem alternating_coface_sum_zero {α : Type*} [AddCommGroup α] (n : ℕ)
    (F : Fin (n + 3) → Fin (n + 2) → α)
    (hF : ∀ (i j : Fin (n + 2)), i ≤ j → F j.succ i = F i.castSucc j) :
    ∑ i : Fin (n + 2), ∑ j : Fin (n + 3),
      ((Int.negOnePow (i.val + j.val) : ℤ) • F j i) = 0 := by
  let P : Fin (n + 2) × Fin (n + 3) → Prop := fun p => p.1.castSucc < p.2
  classical
  rw [← Finset.sum_product', Finset.univ_product_univ]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := P)]
  have hbij : ∑ p ∈ Finset.univ.filter P, ((Int.negOnePow (p.1.val + p.2.val) : ℤ) • F p.2 p.1) =
      - ∑ p ∈ Finset.univ.filter (fun p => ¬ P p),
          ((Int.negOnePow (p.1.val + p.2.val) : ℤ) • F p.2 p.1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun p hp => (⟨p.2.val - 1, by have := (Finset.mem_filter.1 hp).2; dsimp [P] at this; omega⟩,
        p.1.castSucc))
      ?_ ?_ ?_ ?_
    · intro p hp
      have hlt : p.1.val < p.2.val := (Finset.mem_filter.1 hp).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, not_lt]
      change p.1.val ≤ p.2.val - 1; omega
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1.val < p₁.2.val := (Finset.mem_filter.1 hp₁).2
      have h2 : p₂.1.val < p₂.2.val := (Finset.mem_filter.1 hp₂).2
      have hf1 := congrArg (fun x => x.1.val) heq
      have hf2 := congrArg (fun x => x.2.val) heq
      dsimp at hf1 hf2
      exact Prod.ext (Fin.ext hf2) (Fin.ext (by omega))
    · intro q hq
      have hle : q.2.val ≤ q.1.val := not_lt.1 (Finset.mem_filter.1 hq).2
      refine ⟨(⟨q.2.val, by omega⟩, q.1.succ), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
        change q.2.val < q.1.val + 1; omega
      · exact Prod.ext (Fin.ext (by dsimp)) (Fin.ext rfl)
    · intro p hp
      have hlt : p.1.val < p.2.val := (Finset.mem_filter.1 hp).2
      let j : Fin (n + 2) := ⟨p.2.val - 1, by omega⟩
      have hj : j.succ = p.2 := Fin.ext (by dsimp [j]; omega)
      have hij : p.1 ≤ j := by change p.1.val ≤ p.2.val - 1; omega
      have hFv : F p.2 p.1 = F p.1.castSucc j := hj ▸ hF p.1 j hij
      rw [hFv, ← neg_smul]
      congr 1
      have hexp : (p.1.val : ℤ) + (p.2.val : ℤ) =
          ((⟨p.2.val - 1, by omega⟩ : Fin (n + 2)).val : ℤ) + (p.1.castSucc.val : ℤ) + 1 := by
        dsimp; omega
      rw [hexp, Int.negOnePow_succ, Units.val_neg]
  rw [hbij, neg_add_cancel]

theorem preBoundary_preBoundary {m n : ℕ} (u : UnivPair m n) :
    preBoundary (preBoundary u) = 0 := by
  unfold preBoundary
  simp only [mapPairs_sum, mapPairs_zsmul, mapPairs_comp, Finset.smul_sum]
  rw [Finset.sum_comm]
  have hrew : ∀ (i : Fin (n + 2)) (j : Fin (n + 3)),
      (Int.negOnePow j.val : ℤ) • (Int.negOnePow i.val : ℤ) •
        mapPairs ((fun p => ((SimplexHom.coface (n + 1) j).comp p.1,
            (SimplexHom.coface (n + 1) j).comp p.2)) ∘
          (fun p => ((SimplexHom.coface n i).comp p.1, (SimplexHom.coface n i).comp p.2))) u =
      (Int.negOnePow ((i.val : ℤ) + (j.val : ℤ)) : ℤ) •
        mapPairs (fun p => (((SimplexHom.coface (n + 1) j).comp (SimplexHom.coface n i)).comp p.1,
          ((SimplexHom.coface (n + 1) j).comp (SimplexHom.coface n i)).comp p.2)) u := by
    intro i j
    rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add, add_comm (j.val : ℤ)]
    rfl
  simp_rw [hrew]
  let F : Fin (n + 3) → Fin (n + 2) → UnivPair m (n + 2) := fun j i =>
    mapPairs (fun p =>
      (((SimplexHom.coface (n + 1) j).comp (SimplexHom.coface n i)).comp p.1,
       ((SimplexHom.coface (n + 1) j).comp (SimplexHom.coface n i)).comp p.2)) u
  exact alternating_coface_sum_zero n F
    (fun i j hij => by dsimp only [F]; congr 1; funext p; rw [SimplexHom.coface_comp_coface hij])

theorem postBoundary_conePair {m n : ℕ} (u : UnivPair (m + 1) n) :
    postBoundary (conePair u) + conePair (postBoundary u) = u := by
  unfold postBoundary conePair
  rw [Fin.sum_univ_succ, mapPairs_sum]
  simp only [Fin.val_zero, Fin.val_succ, Nat.cast_zero, Int.negOnePow_zero, Units.val_one,
    one_smul, mapPairs_zsmul, mapPairs_comp]
  have h0 : mapPairs ((fun p => (p.1.comp (SimplexHom.coface (m + 1) 0),
      p.2.comp (SimplexHom.coface (m + 1) 0))) ∘
      (fun p => (SimplexHom.cone p.1, SimplexHom.cone p.2))) u = u := by
    have hfun : ((fun p : SimplexHom (m + 2) n × SimplexHom (m + 2) n =>
        (p.1.comp (SimplexHom.coface (m + 1) 0), p.2.comp (SimplexHom.coface (m + 1) 0))) ∘
        (fun p : SimplexHom (m + 1) n × SimplexHom (m + 1) n =>
          (SimplexHom.cone p.1, SimplexHom.cone p.2))) = _root_.id := by
      funext p
      exact Prod.ext (SimplexHom.cone_comp_coface_zero p.1) (SimplexHom.cone_comp_coface_zero p.2)
    rw [hfun, mapPairs_id]
  rw [h0, add_assoc]
  have hcancel :
      (∑ x : Fin (m + 2), (Int.negOnePow ((x.val + 1 : ℕ) : ℤ) : ℤ) •
        mapPairs ((fun p => (p.1.comp (SimplexHom.coface (m + 1) x.succ),
            p.2.comp (SimplexHom.coface (m + 1) x.succ))) ∘
          (fun p => (SimplexHom.cone p.1, SimplexHom.cone p.2))) u) +
      (∑ x : Fin (m + 2), (Int.negOnePow (x.val : ℤ) : ℤ) •
        mapPairs ((fun p => (SimplexHom.cone p.1, SimplexHom.cone p.2)) ∘
          (fun p => (p.1.comp (SimplexHom.coface m x),
            p.2.comp (SimplexHom.coface m x)))) u) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hf : ((fun p : SimplexHom (m + 2) n × SimplexHom (m + 2) n =>
        (p.1.comp (SimplexHom.coface (m + 1) x.succ),
          p.2.comp (SimplexHom.coface (m + 1) x.succ))) ∘
        (fun p : SimplexHom (m + 1) n × SimplexHom (m + 1) n =>
          (SimplexHom.cone p.1, SimplexHom.cone p.2))) =
      ((fun p : SimplexHom m n × SimplexHom m n => (SimplexHom.cone p.1, SimplexHom.cone p.2)) ∘
        (fun p : SimplexHom (m + 1) n × SimplexHom (m + 1) n =>
          (p.1.comp (SimplexHom.coface m x), p.2.comp (SimplexHom.coface m x)))) := by
      funext p
      exact Prod.ext (SimplexHom.cone_comp_coface_succ p.1 x)
        (SimplexHom.cone_comp_coface_succ p.2 x)
    rw [hf, Nat.cast_add, Nat.cast_one, Int.negOnePow_succ, Units.val_neg, neg_smul, neg_add_cancel]
  rw [hcancel, add_zero]

/-! ### Universal Eilenberg–Zilber shuffle and its chain-map identity -/

/-- Left shuffle step: lift first coordinate, insert `σ₀` in second. -/
def ezLeftStep {m r s : ℕ} (u : UnivBipair m m r s) : UnivBipair (m + 1) (m + 1) (r + 1) s :=
  mapPairs (fun p => (SimplexHom.lift0 p.1, p.2.comp (SimplexHom.codegen m 0))) u

/-- Right shuffle step: insert `σ₀` in first coordinate, lift second. -/
def ezRightStep {m r s : ℕ} (u : UnivBipair m m r s) : UnivBipair (m + 1) (m + 1) r (s + 1) :=
  mapPairs (fun p => (p.1.comp (SimplexHom.codegen m 0), SimplexHom.lift0 p.2)) u

/-- Universal Eilenberg–Zilber shuffle `univEZ r s : [r + s] → ([r], [s])`. -/
def univEZ : ∀ (r s : ℕ), UnivBipair (r + s) (r + s) r s
  | 0, 0 => Finsupp.single (SimplexHom.id 0, SimplexHom.id 0) 1
  | r + 1, 0 => castDom (by omega) (ezLeftStep (univEZ r 0))
  | 0, s + 1 => castDom (by omega) (ezRightStep (univEZ 0 s))
  | r + 1, s + 1 =>
    castDom (by omega) (ezLeftStep (univEZ r (s + 1))) +
      ((Int.negOnePow (r + 1 : ℕ) : ℤ) • ezRightStep (univEZ (r + 1) s))

/-- Postcomposition boundary on `UnivBipair`. -/
def bipairPostBoundary {m r s : ℕ} (u : UnivBipair (m + 1) (m + 1) r s) : UnivBipair m m r s :=
  ∑ i : Fin (m + 2), (Int.negOnePow i.val : ℤ) •
    mapPairs (fun p => (p.1.comp (SimplexHom.coface m i), p.2.comp (SimplexHom.coface m i))) u

/-- Left precomposition boundary on `UnivBipair`. -/
def bipairPreBoundaryL {m r s : ℕ} (u : UnivBipair m m r s) : UnivBipair m m (r + 1) s :=
  ∑ i : Fin (r + 2), (Int.negOnePow i.val : ℤ) •
    mapPairs (fun p => ((SimplexHom.coface r i).comp p.1, p.2)) u

/-- Right precomposition boundary on `UnivBipair`. -/
def bipairPreBoundaryR {m r s : ℕ} (u : UnivBipair m m r s) : UnivBipair m m r (s + 1) :=
  ∑ i : Fin (s + 2), (Int.negOnePow i.val : ℤ) •
    mapPairs (fun p => (p.1, (SimplexHom.coface s i).comp p.2)) u

private abbrev postF0 {m r s : ℕ} (u : UnivBipair (m + 1) (m + 1) r s) : UnivBipair m m r s :=
  mapPairs (fun p => (p.1.comp (SimplexHom.coface m 0), p.2.comp (SimplexHom.coface m 0))) u

private abbrev preF0L {m r s : ℕ} (u : UnivBipair m m r s) : UnivBipair m m (r + 1) s :=
  mapPairs (fun p => ((SimplexHom.coface r 0).comp p.1, p.2)) u

private abbrev preF0R {m r s : ℕ} (u : UnivBipair m m r s) : UnivBipair m m r (s + 1) :=
  mapPairs (fun p => (p.1, (SimplexHom.coface s 0).comp p.2)) u

private theorem ezLeftStep_add {m r s : ℕ} (u v : UnivBipair m m r s) :
    ezLeftStep (u + v) = ezLeftStep u + ezLeftStep v := mapPairs_add _ u v

private theorem ezLeftStep_sub {m r s : ℕ} (u v : UnivBipair m m r s) :
    ezLeftStep (u - v) = ezLeftStep u - ezLeftStep v := mapPairs_sub _ u v

private theorem ezLeftStep_neg {m r s : ℕ} (u : UnivBipair m m r s) :
    ezLeftStep (-u) = -ezLeftStep u := mapPairs_neg _ u

private theorem ezLeftStep_zsmul {m r s : ℕ} (a : ℤ) (u : UnivBipair m m r s) :
    ezLeftStep (a • u) = a • ezLeftStep u := mapPairs_zsmul _ a u

private theorem ezRightStep_add {m r s : ℕ} (u v : UnivBipair m m r s) :
    ezRightStep (u + v) = ezRightStep u + ezRightStep v := mapPairs_add _ u v

private theorem ezRightStep_sub {m r s : ℕ} (u v : UnivBipair m m r s) :
    ezRightStep (u - v) = ezRightStep u - ezRightStep v := mapPairs_sub _ u v

private theorem ezRightStep_neg {m r s : ℕ} (u : UnivBipair m m r s) :
    ezRightStep (-u) = -ezRightStep u := mapPairs_neg _ u

private theorem ezRightStep_zsmul {m r s : ℕ} (a : ℤ) (u : UnivBipair m m r s) :
    ezRightStep (a • u) = a • ezRightStep u := mapPairs_zsmul _ a u

private abbrev postF1L {m r s : ℕ} (u : UnivBipair (m + 1) (m + 1) r s) :
    UnivBipair (m + 1) (m + 1) (r + 1) s :=
  mapPairs (fun p => ((SimplexHom.lift0 p.1).comp
    (SimplexHom.coface (m + 1) (0 : Fin (m + 2)).succ), p.2)) u

private abbrev postF1R {m r s : ℕ} (u : UnivBipair (m + 1) (m + 1) r s) :
    UnivBipair (m + 1) (m + 1) r (s + 1) :=
  mapPairs (fun p => (p.1, (SimplexHom.lift0 p.2).comp
    (SimplexHom.coface (m + 1) (0 : Fin (m + 2)).succ))) u

private theorem postF0_add {m r s : ℕ} (u v : UnivBipair (m + 1) (m + 1) r s) :
    postF0 (u + v) = postF0 u + postF0 v := mapPairs_add _ u v

private theorem postF0_neg {m r s : ℕ} (u : UnivBipair (m + 1) (m + 1) r s) :
    postF0 (-u) = -postF0 u := mapPairs_neg _ u

private theorem postF0_zsmul {m r s : ℕ} (a : ℤ) (u : UnivBipair (m + 1) (m + 1) r s) :
    postF0 (a • u) = a • postF0 u := mapPairs_zsmul _ a u

private theorem preF0L_add {m r s : ℕ} (u v : UnivBipair m m r s) :
    preF0L (u + v) = preF0L u + preF0L v := mapPairs_add _ u v

private theorem preF0L_neg {m r s : ℕ} (u : UnivBipair m m r s) :
    preF0L (-u) = -preF0L u := mapPairs_neg _ u

private theorem preF0L_zsmul {m r s : ℕ} (a : ℤ) (u : UnivBipair m m r s) :
    preF0L (a • u) = a • preF0L u := mapPairs_zsmul _ a u

private theorem preF0R_add {m r s : ℕ} (u v : UnivBipair m m r s) :
    preF0R (u + v) = preF0R u + preF0R v := mapPairs_add _ u v

private theorem preF0R_neg {m r s : ℕ} (u : UnivBipair m m r s) :
    preF0R (-u) = -preF0R u := mapPairs_neg _ u

private theorem preF0R_zsmul {m r s : ℕ} (a : ℤ) (u : UnivBipair m m r s) :
    preF0R (a • u) = a • preF0R u := mapPairs_zsmul _ a u

private theorem postF1L_add {m r s : ℕ} (u v : UnivBipair (m + 1) (m + 1) r s) :
    postF1L (u + v) = postF1L u + postF1L v := mapPairs_add _ u v

private theorem postF1L_neg {m r s : ℕ} (u : UnivBipair (m + 1) (m + 1) r s) :
    postF1L (-u) = -postF1L u := mapPairs_neg _ u

private theorem postF1L_zsmul {m r s : ℕ} (a : ℤ) (u : UnivBipair (m + 1) (m + 1) r s) :
    postF1L (a • u) = a • postF1L u := mapPairs_zsmul _ a u

private theorem postF1R_add {m r s : ℕ} (u v : UnivBipair (m + 1) (m + 1) r s) :
    postF1R (u + v) = postF1R u + postF1R v := mapPairs_add _ u v

private theorem postF1R_neg {m r s : ℕ} (u : UnivBipair (m + 1) (m + 1) r s) :
    postF1R (-u) = -postF1R u := mapPairs_neg _ u

private theorem postF1R_zsmul {m r s : ℕ} (a : ℤ) (u : UnivBipair (m + 1) (m + 1) r s) :
    postF1R (a • u) = a • postF1R u := mapPairs_zsmul _ a u

private theorem bipairPreBoundaryL_neg {m r s : ℕ} (u : UnivBipair m m r s) :
    bipairPreBoundaryL (-u) = -bipairPreBoundaryL u := by
  simp only [bipairPreBoundaryL, mapPairs_neg, smul_neg, Finset.sum_neg_distrib]

private theorem bipairPreBoundaryR_neg {m r s : ℕ} (u : UnivBipair m m r s) :
    bipairPreBoundaryR (-u) = -bipairPreBoundaryR u := by
  simp only [bipairPreBoundaryR, mapPairs_neg, smul_neg, Finset.sum_neg_distrib]

private theorem bipairPostBoundary_castDom {m m' r s : ℕ} (h : m = m')
    (u : UnivBipair (m + 1) (m + 1) r s) :
    bipairPostBoundary (castDom (congrArg (· + 1) h) u) = castDom h (bipairPostBoundary u) := by
  subst h; rw [castDom_refl, castDom_refl]

private theorem ezLeftStep_castDom {m m' r s : ℕ} (h : m = m') (u : UnivBipair m m r s) :
    ezLeftStep (castDom h u) = castDom (congrArg (· + 1) h) (ezLeftStep u) := by
  subst h; rw [castDom_refl, castDom_refl]

private theorem ezRightStep_castDom {m m' r s : ℕ} (h : m = m') (u : UnivBipair m m r s) :
    ezRightStep (castDom h u) = castDom (congrArg (· + 1) h) (ezRightStep u) := by
  subst h; rw [castDom_refl, castDom_refl]

private theorem bipairPreBoundaryL_castDom {m m' r s : ℕ} (h : m = m') (u : UnivBipair m m r s) :
    bipairPreBoundaryL (castDom h u) = castDom h (bipairPreBoundaryL u) := by
  subst h; rw [castDom_refl, castDom_refl]

private theorem bipairPreBoundaryR_castDom {m m' r s : ℕ} (h : m = m') (u : UnivBipair m m r s) :
    bipairPreBoundaryR (castDom h u) = castDom h (bipairPreBoundaryR u) := by
  subst h; rw [castDom_refl, castDom_refl]

private theorem bipairPostBoundary_add {m r s : ℕ} (u v : UnivBipair (m + 1) (m + 1) r s) :
    bipairPostBoundary (u + v) = bipairPostBoundary u + bipairPostBoundary v := by
  simp only [bipairPostBoundary, mapPairs_add, smul_add, Finset.sum_add_distrib]

private theorem bipairPostBoundary_zsmul {m r s : ℕ} (a : ℤ)
    (u : UnivBipair (m + 1) (m + 1) r s) :
    bipairPostBoundary (a • u) = a • bipairPostBoundary u := by
  simp only [bipairPostBoundary, mapPairs_zsmul, Finset.smul_sum, smul_comm a]

private theorem bipairPreBoundaryL_add {m r s : ℕ} (u v : UnivBipair m m r s) :
    bipairPreBoundaryL (u + v) = bipairPreBoundaryL u + bipairPreBoundaryL v := by
  simp only [bipairPreBoundaryL, mapPairs_add, smul_add, Finset.sum_add_distrib]

private theorem bipairPreBoundaryL_zsmul {m r s : ℕ} (a : ℤ) (u : UnivBipair m m r s) :
    bipairPreBoundaryL (a • u) = a • bipairPreBoundaryL u := by
  simp only [bipairPreBoundaryL, mapPairs_zsmul, Finset.smul_sum, smul_comm a]

private theorem bipairPreBoundaryR_add {m r s : ℕ} (u v : UnivBipair m m r s) :
    bipairPreBoundaryR (u + v) = bipairPreBoundaryR u + bipairPreBoundaryR v := by
  simp only [bipairPreBoundaryR, mapPairs_add, smul_add, Finset.sum_add_distrib]

private theorem bipairPreBoundaryR_zsmul {m r s : ℕ} (a : ℤ) (u : UnivBipair m m r s) :
    bipairPreBoundaryR (a • u) = a • bipairPreBoundaryR u := by
  simp only [bipairPreBoundaryR, mapPairs_zsmul, Finset.smul_sum, smul_comm a]

private theorem bipairPostBoundary_ezLeftStep {m r s : ℕ}
    (u : UnivBipair (m + 1) (m + 1) r s) :
    bipairPostBoundary (ezLeftStep u) =
      preF0L u - postF1L u - ezLeftStep (bipairPostBoundary u - postF0 u) := by
  unfold bipairPostBoundary ezLeftStep preF0L postF1L postF0
  conv_lhs => rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, Nat.cast_zero, Int.negOnePow_zero, Units.val_one,
    one_smul, zero_add, Nat.cast_one, Int.negOnePow_one, Units.val_neg, neg_smul,
    add_sub_cancel_left, mapPairs_sum, mapPairs_zsmul, mapPairs_comp]
  have h0 : mapPairs ((fun p => (p.1.comp (SimplexHom.coface (m + 1) 0),
      p.2.comp (SimplexHom.coface (m + 1) 0))) ∘
      (fun p => (SimplexHom.lift0 p.1, p.2.comp (SimplexHom.codegen (m + 1) 0)))) u =
      mapPairs (fun p => ((SimplexHom.coface r 0).comp p.1, p.2)) u := by
    congr 1
  have h1 : mapPairs ((fun p => (p.1.comp (SimplexHom.coface (m + 1) (0 : Fin (m + 2)).succ),
      p.2.comp (SimplexHom.coface (m + 1) (0 : Fin (m + 2)).succ))) ∘
      (fun p => (SimplexHom.lift0 p.1, p.2.comp (SimplexHom.codegen (m + 1) 0)))) u =
      mapPairs (fun p => ((SimplexHom.lift0 p.1).comp
        (SimplexHom.coface (m + 1) (0 : Fin (m + 2)).succ), p.2)) u := by
    congr 1; funext p; dsimp only [Function.comp_apply]; exact Prod.ext rfl
      (by rw [SimplexHom.comp_assoc, SimplexHom.codegen_zero_comp_coface_one, SimplexHom.comp_id])
  have htail : ∑ i : Fin (m + 1), (Int.negOnePow ((i.val + 1 + 1 : ℕ) : ℤ) : ℤ) •
      mapPairs ((fun p => (p.1.comp (SimplexHom.coface (m + 1) i.succ.succ),
          p.2.comp (SimplexHom.coface (m + 1) i.succ.succ))) ∘
        (fun p => (SimplexHom.lift0 p.1, p.2.comp (SimplexHom.codegen (m + 1) 0)))) u =
      - ∑ i : Fin (m + 1), (Int.negOnePow ((i.val + 1 : ℕ) : ℤ) : ℤ) •
        mapPairs ((fun p => (SimplexHom.lift0 p.1, p.2.comp (SimplexHom.codegen m 0))) ∘
          (fun p => (p.1.comp (SimplexHom.coface m i.succ),
            p.2.comp (SimplexHom.coface m i.succ)))) u := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hf : ((fun p : SimplexHom (m + 2) (r + 1) × SimplexHom (m + 2) s =>
        (p.1.comp (SimplexHom.coface (m + 1) i.succ.succ),
          p.2.comp (SimplexHom.coface (m + 1) i.succ.succ))) ∘
        (fun p : SimplexHom (m + 1) r × SimplexHom (m + 1) s =>
          (SimplexHom.lift0 p.1, p.2.comp (SimplexHom.codegen (m + 1) 0)))) =
      ((fun p : SimplexHom m r × SimplexHom m s =>
        (SimplexHom.lift0 p.1, p.2.comp (SimplexHom.codegen m 0))) ∘
        (fun p : SimplexHom (m + 1) r × SimplexHom (m + 1) s =>
          (p.1.comp (SimplexHom.coface m i.succ), p.2.comp (SimplexHom.coface m i.succ)))) := by
      funext p; dsimp only [Function.comp_apply]
      exact Prod.ext (by rw [← SimplexHom.lift0_coface, ← SimplexHom.lift0_comp])
        (by rw [SimplexHom.comp_assoc, SimplexHom.codegen_zero_comp_coface_succ_succ,
            ← SimplexHom.comp_assoc])
    rw [hf, Nat.cast_add, Nat.cast_one, Int.negOnePow_succ, Units.val_neg, neg_smul]
  rw [h0, h1, htail]; abel

private theorem bipairPostBoundary_ezRightStep {m r s : ℕ}
    (u : UnivBipair (m + 1) (m + 1) r s) :
    bipairPostBoundary (ezRightStep u) =
      preF0R u - postF1R u - ezRightStep (bipairPostBoundary u - postF0 u) := by
  unfold bipairPostBoundary ezRightStep preF0R postF1R postF0
  conv_lhs => rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, Nat.cast_zero, Int.negOnePow_zero, Units.val_one,
    one_smul, zero_add, Nat.cast_one, Int.negOnePow_one, Units.val_neg, neg_smul,
    add_sub_cancel_left, mapPairs_sum, mapPairs_zsmul, mapPairs_comp]
  have h0 : mapPairs ((fun p => (p.1.comp (SimplexHom.coface (m + 1) 0),
      p.2.comp (SimplexHom.coface (m + 1) 0))) ∘
      (fun p => (p.1.comp (SimplexHom.codegen (m + 1) 0), SimplexHom.lift0 p.2))) u =
      mapPairs (fun p => (p.1, (SimplexHom.coface s 0).comp p.2)) u := by
    congr 1
  have h1 : mapPairs ((fun p => (p.1.comp (SimplexHom.coface (m + 1) (0 : Fin (m + 2)).succ),
      p.2.comp (SimplexHom.coface (m + 1) (0 : Fin (m + 2)).succ))) ∘
      (fun p => (p.1.comp (SimplexHom.codegen (m + 1) 0), SimplexHom.lift0 p.2))) u =
      mapPairs (fun p => (p.1, (SimplexHom.lift0 p.2).comp
        (SimplexHom.coface (m + 1) (0 : Fin (m + 2)).succ))) u := by
    congr 1; funext p; dsimp only [Function.comp_apply]; exact Prod.ext
      (by rw [SimplexHom.comp_assoc, SimplexHom.codegen_zero_comp_coface_one, SimplexHom.comp_id])
      rfl
  have htail : ∑ i : Fin (m + 1), (Int.negOnePow ((i.val + 1 + 1 : ℕ) : ℤ) : ℤ) •
      mapPairs ((fun p => (p.1.comp (SimplexHom.coface (m + 1) i.succ.succ),
          p.2.comp (SimplexHom.coface (m + 1) i.succ.succ))) ∘
        (fun p => (p.1.comp (SimplexHom.codegen (m + 1) 0), SimplexHom.lift0 p.2))) u =
      - ∑ i : Fin (m + 1), (Int.negOnePow ((i.val + 1 : ℕ) : ℤ) : ℤ) •
        mapPairs ((fun p => (p.1.comp (SimplexHom.codegen m 0), SimplexHom.lift0 p.2)) ∘
          (fun p => (p.1.comp (SimplexHom.coface m i.succ),
            p.2.comp (SimplexHom.coface m i.succ)))) u := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hf : ((fun p : SimplexHom (m + 2) r × SimplexHom (m + 2) (s + 1) =>
        (p.1.comp (SimplexHom.coface (m + 1) i.succ.succ),
          p.2.comp (SimplexHom.coface (m + 1) i.succ.succ))) ∘
        (fun p : SimplexHom (m + 1) r × SimplexHom (m + 1) s =>
          (p.1.comp (SimplexHom.codegen (m + 1) 0), SimplexHom.lift0 p.2))) =
      ((fun p : SimplexHom m r × SimplexHom m s =>
        (p.1.comp (SimplexHom.codegen m 0), SimplexHom.lift0 p.2)) ∘
        (fun p : SimplexHom (m + 1) r × SimplexHom (m + 1) s =>
          (p.1.comp (SimplexHom.coface m i.succ), p.2.comp (SimplexHom.coface m i.succ)))) := by
      funext p; dsimp only [Function.comp_apply]
      exact Prod.ext
        (by rw [SimplexHom.comp_assoc, SimplexHom.codegen_zero_comp_coface_succ_succ,
            ← SimplexHom.comp_assoc])
        (by rw [← SimplexHom.lift0_coface, ← SimplexHom.lift0_comp])
    rw [hf, Nat.cast_add, Nat.cast_one, Int.negOnePow_succ, Units.val_neg, neg_smul]
  rw [h0, h1, htail]; abel

private theorem bipairPreBoundaryL_ezLeftStep {m r s : ℕ} (u : UnivBipair m m r s) :
    bipairPreBoundaryL (ezLeftStep u) =
      preF0L (ezLeftStep u) -
        mapPairs (fun p => ((SimplexHom.coface (r + 1) 1).comp (SimplexHom.lift0 p.1),
          p.2.comp (SimplexHom.codegen m 0))) u -
        ezLeftStep (bipairPreBoundaryL u - preF0L u) := by
  unfold bipairPreBoundaryL ezLeftStep preF0L
  conv_lhs => rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, Nat.cast_zero, Int.negOnePow_zero, Units.val_one,
    one_smul, zero_add, Nat.cast_one, Int.negOnePow_one, Units.val_neg, neg_smul,
    add_sub_cancel_left, mapPairs_sum, mapPairs_zsmul, mapPairs_comp]
  have h1 : mapPairs ((fun p => ((SimplexHom.coface (r + 1) (Fin.succ 0)).comp p.1, p.2)) ∘
      (fun p => (SimplexHom.lift0 p.1, p.2.comp (SimplexHom.codegen m 0)))) u =
      mapPairs (fun p => ((SimplexHom.coface (r + 1) 1).comp (SimplexHom.lift0 p.1),
        p.2.comp (SimplexHom.codegen m 0))) u := rfl
  have htail : ∑ i : Fin (r + 1), (Int.negOnePow ((i.val + 1 + 1 : ℕ) : ℤ) : ℤ) •
      mapPairs ((fun p => ((SimplexHom.coface (r + 1) i.succ.succ).comp p.1, p.2)) ∘
        (fun p => (SimplexHom.lift0 p.1, p.2.comp (SimplexHom.codegen m 0)))) u =
      - ∑ i : Fin (r + 1), (Int.negOnePow ((i.val + 1 : ℕ) : ℤ) : ℤ) •
        mapPairs ((fun p => (SimplexHom.lift0 p.1, p.2.comp (SimplexHom.codegen m 0))) ∘
          (fun p => ((SimplexHom.coface r i.succ).comp p.1, p.2))) u := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hf : ((fun p : SimplexHom (m + 1) (r + 1) × SimplexHom (m + 1) s =>
        ((SimplexHom.coface (r + 1) i.succ.succ).comp p.1, p.2)) ∘
        (fun p : SimplexHom m r × SimplexHom m s =>
          (SimplexHom.lift0 p.1, p.2.comp (SimplexHom.codegen m 0)))) =
      ((fun p : SimplexHom m (r + 1) × SimplexHom m s =>
        (SimplexHom.lift0 p.1, p.2.comp (SimplexHom.codegen m 0))) ∘
        (fun p : SimplexHom m r × SimplexHom m s =>
          ((SimplexHom.coface r i.succ).comp p.1, p.2))) := by
      funext p; dsimp only [Function.comp_apply]
      exact Prod.ext (by rw [← SimplexHom.lift0_coface, ← SimplexHom.lift0_comp]) rfl
    rw [hf, Nat.cast_add, Nat.cast_one, Int.negOnePow_succ, Units.val_neg, neg_smul]
  rw [h1, htail]; abel

private theorem bipairPreBoundaryR_ezRightStep {m r s : ℕ} (u : UnivBipair m m r s) :
    bipairPreBoundaryR (ezRightStep u) =
      preF0R (ezRightStep u) -
        mapPairs (fun p => (p.1.comp (SimplexHom.codegen m 0),
          (SimplexHom.coface (s + 1) 1).comp (SimplexHom.lift0 p.2))) u -
        ezRightStep (bipairPreBoundaryR u - preF0R u) := by
  unfold bipairPreBoundaryR ezRightStep preF0R
  conv_lhs => rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, Nat.cast_zero, Int.negOnePow_zero, Units.val_one,
    one_smul, zero_add, Nat.cast_one, Int.negOnePow_one, Units.val_neg, neg_smul,
    add_sub_cancel_left, mapPairs_sum, mapPairs_zsmul, mapPairs_comp]
  have h1 : mapPairs ((fun p => (p.1, (SimplexHom.coface (s + 1) (Fin.succ 0)).comp p.2)) ∘
      (fun p => (p.1.comp (SimplexHom.codegen m 0), SimplexHom.lift0 p.2))) u =
      mapPairs (fun p => (p.1.comp (SimplexHom.codegen m 0),
        (SimplexHom.coface (s + 1) 1).comp (SimplexHom.lift0 p.2))) u := rfl
  have htail : ∑ i : Fin (s + 1), (Int.negOnePow ((i.val + 1 + 1 : ℕ) : ℤ) : ℤ) •
      mapPairs ((fun p => (p.1, (SimplexHom.coface (s + 1) i.succ.succ).comp p.2)) ∘
        (fun p => (p.1.comp (SimplexHom.codegen m 0), SimplexHom.lift0 p.2))) u =
      - ∑ i : Fin (s + 1), (Int.negOnePow ((i.val + 1 : ℕ) : ℤ) : ℤ) •
        mapPairs ((fun p => (p.1.comp (SimplexHom.codegen m 0), SimplexHom.lift0 p.2)) ∘
          (fun p => (p.1, (SimplexHom.coface s i.succ).comp p.2))) u := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hf : ((fun p : SimplexHom (m + 1) r × SimplexHom (m + 1) (s + 1) =>
        (p.1, (SimplexHom.coface (s + 1) i.succ.succ).comp p.2)) ∘
        (fun p : SimplexHom m r × SimplexHom m s =>
          (p.1.comp (SimplexHom.codegen m 0), SimplexHom.lift0 p.2))) =
      ((fun p : SimplexHom m r × SimplexHom m (s + 1) =>
        (p.1.comp (SimplexHom.codegen m 0), SimplexHom.lift0 p.2)) ∘
        (fun p : SimplexHom m r × SimplexHom m s =>
          (p.1, (SimplexHom.coface s i.succ).comp p.2))) := by
      funext p; dsimp only [Function.comp_apply]
      exact Prod.ext rfl (by rw [← SimplexHom.lift0_coface, ← SimplexHom.lift0_comp])
    rw [hf, Nat.cast_add, Nat.cast_one, Int.negOnePow_succ, Units.val_neg, neg_smul]
  rw [h1, htail]; abel

private theorem bipairPreBoundaryL_ezRightStep {m r s : ℕ} (u : UnivBipair m m r s) :
    bipairPreBoundaryL (ezRightStep u) = ezRightStep (bipairPreBoundaryL u) := by
  unfold bipairPreBoundaryL ezRightStep
  simp only [mapPairs_sum, mapPairs_zsmul, mapPairs_comp]
  rfl

private theorem bipairPreBoundaryR_ezLeftStep {m r s : ℕ} (u : UnivBipair m m r s) :
    bipairPreBoundaryR (ezLeftStep u) = ezLeftStep (bipairPreBoundaryR u) := by
  unfold bipairPreBoundaryR ezLeftStep
  simp only [mapPairs_sum, mapPairs_zsmul, mapPairs_comp]
  rfl

private theorem preF0L_ezRightStep {m r s : ℕ} (u : UnivBipair m m r s) :
    preF0L (ezRightStep u) = ezRightStep (preF0L u) := by
  unfold preF0L ezRightStep; rw [mapPairs_comp, mapPairs_comp]; rfl

private theorem preF0R_ezLeftStep {m r s : ℕ} (u : UnivBipair m m r s) :
    preF0R (ezLeftStep u) = ezLeftStep (preF0R u) := by
  unfold preF0R ezLeftStep; rw [mapPairs_comp, mapPairs_comp]; rfl

private theorem postF0_ezLeftStep {m r s : ℕ} (u : UnivBipair m m r s) :
    postF0 (ezLeftStep u) = preF0L u := by
  unfold postF0 ezLeftStep preF0L
  rw [mapPairs_comp]; congr 1

private theorem postF0_ezRightStep {m r s : ℕ} (u : UnivBipair m m r s) :
    postF0 (ezRightStep u) = preF0R u := by
  unfold postF0 ezRightStep preF0R
  rw [mapPairs_comp]; congr 1

private theorem postF1L_ezLeftStep {m r s : ℕ} (u : UnivBipair m m r s) :
    postF1L (ezLeftStep u) =
      mapPairs (fun p => ((SimplexHom.coface (r + 1) 1).comp (SimplexHom.lift0 p.1),
        p.2.comp (SimplexHom.codegen m 0))) u := by
  unfold postF1L ezLeftStep
  rw [mapPairs_comp]; congr 1; funext p
  exact Prod.ext (SimplexHom.lift0_comp_coface_one_lift0 p.1) rfl

private theorem postF1R_ezRightStep {m r s : ℕ} (u : UnivBipair m m r s) :
    postF1R (ezRightStep u) =
      mapPairs (fun p => (p.1.comp (SimplexHom.codegen m 0),
        (SimplexHom.coface (s + 1) 1).comp (SimplexHom.lift0 p.2))) u := by
  unfold postF1R ezRightStep
  rw [mapPairs_comp]; congr 1; funext p
  exact Prod.ext rfl (SimplexHom.lift0_comp_coface_one_lift0 p.2)

private theorem postF1L_ezRightStep_eq_postF1R_ezLeftStep {m r s : ℕ} (u : UnivBipair m m r s) :
    postF1L (ezRightStep u) = postF1R (ezLeftStep u) := by
  unfold postF1L postF1R ezLeftStep ezRightStep
  rw [mapPairs_comp, mapPairs_comp]; congr 1; funext p
  exact Prod.ext (SimplexHom.lift0_comp_codegen_zero_comp_coface_one p.1)
    (SimplexHom.lift0_comp_codegen_zero_comp_coface_one p.2).symm

/-- Universal Eilenberg–Zilber shuffle with explicit total degree `n`. -/
def univEZAt (n r s : ℕ) (h : r + s = n) : UnivBipair n n r s :=
  castDom h (univEZ r s)

theorem univEZAt_zero_succ (s : ℕ) :
    univEZAt (s + 1) 0 (s + 1) (zero_add (s + 1)) =
      ezRightStep (univEZAt s 0 s (zero_add s)) := by
  conv_lhs => unfold univEZAt univEZ
  unfold univEZAt
  rw [castDom_comp, ezRightStep_castDom]

theorem univEZAt_succ_zero (r : ℕ) :
    univEZAt (r + 1) (r + 1) 0 (add_zero (r + 1)) =
      ezLeftStep (univEZAt r r 0 (add_zero r)) := by
  conv_lhs => unfold univEZAt univEZ
  unfold univEZAt
  rw [castDom_comp, ezLeftStep_castDom]

theorem univEZAt_succ_succ (n r s : ℕ) (h : r + 1 + (s + 1) = n + 1) :
    univEZAt (n + 1) (r + 1) (s + 1) h =
      ezLeftStep (univEZAt n r (s + 1) (by omega)) +
      ((Int.negOnePow ((r + 1 : ℕ) : ℤ) : ℤ) • ezRightStep (univEZAt n (r + 1) s (by omega))) := by
  conv_lhs => unfold univEZAt univEZ
  unfold univEZAt
  have hadd : ∀ u v : UnivBipair (r + 1 + (s + 1)) (r + 1 + (s + 1)) (r + 1) (s + 1),
      castDom h (u + v) = castDom h u + castDom h v := fun u v => mapPairs_add _ u v
  have hsmul : ∀ (a : ℤ) (u : UnivBipair (r + 1 + (s + 1)) (r + 1 + (s + 1)) (r + 1) (s + 1)),
      castDom h (a • u) = a • castDom h u := fun a u => mapPairs_zsmul _ a u
  rw [hadd, hsmul, castDom_comp, ezLeftStep_castDom, ezRightStep_castDom]

/-- Left precomposition boundary term for `univEZAt (n + 1) r s`. -/
def ezPreBoundaryL (n r s : ℕ) (hrs : r + s = n + 1) : UnivBipair n n r s :=
  match r, hrs with
  | 0, _ => 0
  | r' + 1, _ => bipairPreBoundaryL (univEZAt n r' s (by omega))

/-- Right precomposition boundary term for `univEZAt (n + 1) r s`. -/
def ezPreBoundaryR (n r s : ℕ) (hrs : r + s = n + 1) : UnivBipair n n r s :=
  match s, hrs with
  | 0, _ => 0
  | s' + 1, _ => (Int.negOnePow (r : ℤ) : ℤ) • bipairPreBoundaryR (univEZAt n r s' (by omega))

theorem ezPreBoundaryL_zero (n s : ℕ) (h : 0 + s = n + 1) : ezPreBoundaryL n 0 s h = 0 := rfl

theorem ezPreBoundaryL_succ (n r s : ℕ) (h : r + 1 + s = n + 1) :
    ezPreBoundaryL n (r + 1) s h = bipairPreBoundaryL (univEZAt n r s (by omega)) := rfl

theorem ezPreBoundaryR_zero (n r : ℕ) (h : r + 0 = n + 1) : ezPreBoundaryR n r 0 h = 0 := rfl

theorem ezPreBoundaryR_succ (n r s : ℕ) (h : r + (s + 1) = n + 1) :
    ezPreBoundaryR n r (s + 1) h =
      (Int.negOnePow (r : ℤ) : ℤ) • bipairPreBoundaryR (univEZAt n r s (by omega)) := rfl

/-- Inductive step helper for `bipairPostBoundary_univEZAt` in the interior `(r + 1, s + 1)`. -/
private theorem bipairPostBoundary_univEZAt_succ_succ (r s m : ℕ) (hm : r + s = m)
    (ihL : bipairPostBoundary (univEZAt (m + 1) r (s + 1) (by omega)) =
      ezPreBoundaryL m r (s + 1) (by omega) +
      (Int.negOnePow (r : ℤ) : ℤ) • bipairPreBoundaryR (univEZAt m r s (by omega)))
    (ihR : bipairPostBoundary (univEZAt (m + 1) (r + 1) s (by omega)) =
      bipairPreBoundaryL (univEZAt m r s (by omega)) +
      ezPreBoundaryR m (r + 1) s (by omega)) :
    bipairPostBoundary (univEZAt (m + 2) (r + 1) (s + 1) (by omega)) =
      bipairPreBoundaryL (univEZAt (m + 1) r (s + 1) (by omega)) +
      (Int.negOnePow ((r + 1 : ℕ) : ℤ) : ℤ) •
        bipairPreBoundaryR (univEZAt (m + 1) (r + 1) s (by omega)) := by
  rw [univEZAt_succ_succ (m + 1) r s (by omega), bipairPostBoundary_add,
    bipairPostBoundary_zsmul, bipairPostBoundary_ezLeftStep, bipairPostBoundary_ezRightStep,
    ihL, ihR]
  rcases r with _ | r <;> rcases s with _ | s
  · -- `(1, 1)`
    obtain rfl : m = 0 := by omega
    rw [univEZAt_zero_succ 0, univEZAt_succ_zero 0, ezPreBoundaryL_zero, ezPreBoundaryR_zero]
    simp only [Nat.cast_zero, Int.negOnePow_zero, Units.val_one, one_smul,
      Nat.cast_one, Int.negOnePow_one, Units.val_neg, neg_smul, zero_add, add_zero,
      postF0_ezRightStep, postF0_ezLeftStep, postF1L_ezRightStep_eq_postF1R_ezLeftStep,
      bipairPreBoundaryL_ezRightStep, bipairPreBoundaryR_ezLeftStep,
      ezLeftStep_sub, ezRightStep_sub, preF0L_ezRightStep, preF0R_ezLeftStep]
    abel
  · -- `(1, s + 2)`
    obtain rfl : m = s + 1 := by omega
    rw [univEZAt_zero_succ (s + 1), univEZAt_succ_succ (s + 1) 0 s (by omega),
      ezPreBoundaryL_zero, ezPreBoundaryR_succ]
    simp only [Nat.cast_zero, Int.negOnePow_zero, Units.val_one, one_smul,
      Nat.cast_one, Int.negOnePow_one, Units.val_neg, neg_smul, zero_add,
      ezLeftStep_sub, ezRightStep_add, ezRightStep_sub, ezRightStep_neg,
      postF0_add, postF0_neg, preF0R_add, preF0R_neg, postF1R_add, postF1R_neg,
      postF0_ezRightStep, postF0_ezLeftStep, postF1L_ezRightStep_eq_postF1R_ezLeftStep,
      postF1R_ezRightStep, bipairPreBoundaryL_ezRightStep, bipairPreBoundaryR_add,
      bipairPreBoundaryR_neg, bipairPreBoundaryR_ezLeftStep,
      bipairPreBoundaryR_ezRightStep, preF0L_ezRightStep, preF0R_ezLeftStep]
    abel
  · -- `(r + 2, 1)`
    obtain rfl : m = r + 1 := by omega
    rw [univEZAt_succ_zero (r + 1), univEZAt_succ_succ (r + 1) r 0 (by omega),
      ezPreBoundaryL_succ, ezPreBoundaryR_zero]
    simp only [add_zero, Nat.cast_add, Nat.cast_one, Int.negOnePow_succ, Units.val_neg, neg_smul,
      ezLeftStep_add, ezLeftStep_sub, ezLeftStep_neg, ezLeftStep_zsmul,
      ezRightStep_sub, postF0_add, postF0_neg, postF0_zsmul, preF0L_add, preF0L_neg, preF0L_zsmul,
      postF1L_add, postF1L_neg, postF1L_zsmul,
      postF0_ezLeftStep, postF0_ezRightStep, postF1L_ezLeftStep,
      postF1L_ezRightStep_eq_postF1R_ezLeftStep, bipairPreBoundaryL_add,
      bipairPreBoundaryL_neg, bipairPreBoundaryL_zsmul, bipairPreBoundaryL_ezLeftStep,
      bipairPreBoundaryL_ezRightStep, bipairPreBoundaryR_ezLeftStep, preF0L_ezRightStep,
      preF0R_ezLeftStep, smul_sub, neg_neg]
    abel
  · -- `(r + 2, s + 2)`
    rw [univEZAt_succ_succ m r (s + 1) (by omega), univEZAt_succ_succ m (r + 1) s (by omega),
      ezPreBoundaryL_succ, ezPreBoundaryR_succ]
    simp only [ezLeftStep_add, ezLeftStep_sub, ezLeftStep_neg, ezLeftStep_zsmul,
      ezRightStep_add, ezRightStep_sub, ezRightStep_zsmul,
      postF0_add, postF0_neg, postF0_zsmul, preF0L_add, preF0L_neg, preF0L_zsmul,
      preF0R_add, preF0R_zsmul, postF1L_add, postF1L_neg, postF1L_zsmul,
      postF1R_add, postF1R_zsmul,
      postF0_ezLeftStep, postF0_ezRightStep, postF1L_ezLeftStep,
      postF1L_ezRightStep_eq_postF1R_ezLeftStep, postF1R_ezRightStep,
      bipairPreBoundaryL_add, bipairPreBoundaryL_neg, bipairPreBoundaryL_zsmul,
      bipairPreBoundaryL_ezLeftStep, bipairPreBoundaryL_ezRightStep,
      bipairPreBoundaryR_add, bipairPreBoundaryR_zsmul,
      bipairPreBoundaryR_ezLeftStep, bipairPreBoundaryR_ezRightStep,
      preF0L_ezRightStep, preF0R_ezLeftStep, Nat.cast_add, Nat.cast_one, Int.negOnePow_succ,
      Units.val_neg, neg_smul, smul_add, smul_sub, smul_smul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_smul, neg_neg]
    abel

/-- Universal Eilenberg–Zilber shuffle is a chain map. -/
theorem bipairPostBoundary_univEZAt :
    ∀ (n r s : ℕ) (hrs : r + s = n + 1),
      bipairPostBoundary (univEZAt (n + 1) r s hrs) =
        ezPreBoundaryL n r s hrs + ezPreBoundaryR n r s hrs := by
  intro n
  induction n with
  | zero =>
    intro r s hrs
    rcases r with _ | r <;> rcases s with _ | s
    · omega
    · obtain rfl : s = 0 := by omega
      have h1 : univEZAt 1 0 1 hrs = ezRightStep (univEZ 0 0) := by
        rw [univEZAt_zero_succ 0]; unfold univEZAt; rw [castDom_refl]
      have h0 : univEZAt 0 0 0 (by omega) = univEZ 0 0 := castDom_refl _
      have hc1 : (SimplexHom.codegen 0 0).comp (SimplexHom.coface 0 1) = SimplexHom.id 0 :=
        SimplexHom.codegen_comp_coface_succ 0
      rw [ezPreBoundaryL_zero, ezPreBoundaryR_succ, h1, h0]
      simp [univEZ, ezRightStep, bipairPostBoundary, bipairPreBoundaryR, Fin.sum_univ_two,
        mapPairs_single, SimplexHom.lift0_id, SimplexHom.codegen_zero_comp_coface_zero, hc1]
    · obtain rfl : r = 0 := by omega
      have h1 : univEZAt 1 1 0 hrs = ezLeftStep (univEZ 0 0) := by
        rw [univEZAt_succ_zero 0]; unfold univEZAt; rw [castDom_refl]
      have h0 : univEZAt 0 0 0 (by omega) = univEZ 0 0 := castDom_refl _
      have hc1 : (SimplexHom.codegen 0 0).comp (SimplexHom.coface 0 1) = SimplexHom.id 0 :=
        SimplexHom.codegen_comp_coface_succ 0
      rw [ezPreBoundaryL_succ, ezPreBoundaryR_zero, h1, h0]
      simp [univEZ, ezLeftStep, bipairPostBoundary, bipairPreBoundaryL, Fin.sum_univ_two,
        mapPairs_single, SimplexHom.lift0_id, SimplexHom.codegen_zero_comp_coface_zero, hc1]
    · omega
  | succ m ih =>
    intro r s hrs
    rcases r with _ | r <;> rcases s with _ | s
    · omega
    · obtain rfl : s = m + 1 := by omega
      have hih := ih 0 (m + 1) (by omega)
      rw [ezPreBoundaryL_zero, ezPreBoundaryR_succ] at hih ⊢
      simp only [zero_add, Nat.cast_zero, Int.negOnePow_zero, Units.val_one, one_smul] at hih ⊢
      rw [univEZAt_zero_succ (m + 1), bipairPostBoundary_ezRightStep, hih,
        univEZAt_zero_succ m, postF0_ezRightStep, postF1R_ezRightStep,
        bipairPreBoundaryR_ezRightStep]
    · obtain rfl : r = m + 1 := by omega
      have hih := ih (m + 1) 0 (by omega)
      rw [ezPreBoundaryL_succ, ezPreBoundaryR_zero] at hih ⊢
      simp only [add_zero] at hih ⊢
      rw [univEZAt_succ_zero (m + 1), bipairPostBoundary_ezLeftStep, hih,
        univEZAt_succ_zero m, postF0_ezLeftStep, postF1L_ezLeftStep,
        bipairPreBoundaryL_ezLeftStep]
    · rw [ezPreBoundaryL_succ, ezPreBoundaryR_succ]
      have hL := ih r (s + 1) (by omega)
      rw [ezPreBoundaryR_succ] at hL
      have hR := ih (r + 1) s (by omega)
      rw [ezPreBoundaryL_succ] at hR
      exact bipairPostBoundary_univEZAt_succ_succ r s m (by omega) hL hR

/-! ### Universal `EZ ∘ AW` chain-map property, homotopy, and `AW ∘ EZ` section -/

/-- Compose a bipair `[m] → ([r], [s])` on the left with `(front r s n h, back r s n h)`. -/
def awCompose {m : ℕ} (r s n : ℕ) (h : r + s = n) (u : UnivBipair m m r s) : UnivPair m n :=
  mapPairs (fun p => ((SimplexHom.front r s n h).comp p.1,
    (SimplexHom.back r s n h).comp p.2)) u

/-- Universal composite `EZ ∘ AW` at simplicial degree `n`. -/
def univEZAW (n : ℕ) : UnivPair n n :=
  ∑ r : Fin (n + 1),
    awCompose r.val (n - r.val) n (by omega) (univEZAt n r.val (n - r.val) (by omega))

theorem postBoundary_awCompose {m r s n : ℕ} (h : r + s = n)
    (u : UnivBipair (m + 1) (m + 1) r s) :
    postBoundary (awCompose r s n h u) = awCompose r s n h (bipairPostBoundary u) := by
  unfold postBoundary awCompose bipairPostBoundary
  simp only [mapPairs_sum, mapPairs_zsmul, mapPairs_comp]
  rfl

private theorem awCompose_leibniz (r s n : ℕ) (h : r + s = n) (u : UnivBipair n n r s) :
    awCompose (r + 1) s (n + 1) (by omega) (bipairPreBoundaryL u) +
      (Int.negOnePow (r : ℤ) : ℤ) • awCompose r (s + 1) (n + 1) (by omega) (bipairPreBoundaryR u) =
      preBoundary (awCompose r s n h u) := by
  have hL : awCompose (r + 1) s (n + 1) (by omega) (bipairPreBoundaryL u) =
      (∑ i : Fin (r + 1), (Int.negOnePow (i.val : ℤ) : ℤ) •
        mapPairs (fun p => ((SimplexHom.coface n ⟨i.val, by omega⟩).comp p.1,
          (SimplexHom.coface n ⟨i.val, by omega⟩).comp p.2)) (awCompose r s n h u)) +
      (Int.negOnePow ((r + 1 : ℕ) : ℤ) : ℤ) •
        awCompose r (s + 1) (n + 1) (by omega) (preF0R u) := by
    unfold bipairPreBoundaryL awCompose preF0R
    rw [Fin.sum_univ_castSucc, mapPairs_add, mapPairs_sum, mapPairs_zsmul]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [mapPairs_zsmul, mapPairs_comp, mapPairs_comp]
      congr 2; funext p; dsimp only [Function.comp_apply]
      exact Prod.ext
        (by
          rw [← SimplexHom.comp_assoc, SimplexHom.front_comp_coface_le h i, SimplexHom.comp_assoc])
        (by rw [SimplexHom.back_eq_coface_le_comp_back h i, SimplexHom.comp_assoc])
    · rw [Fin.val_last, mapPairs_comp, mapPairs_comp]
      congr 2; funext p; dsimp only [Function.comp_apply]
      exact Prod.ext
        (by dsimp only; rw [← SimplexHom.comp_assoc, SimplexHom.front_comp_coface_last h])
        (by dsimp only; rw [← SimplexHom.comp_assoc, SimplexHom.back_comp_coface_zero h])
  have hR : (Int.negOnePow (r : ℤ) : ℤ) •
        awCompose r (s + 1) (n + 1) (by omega) (bipairPreBoundaryR u) =
      (Int.negOnePow (r : ℤ) : ℤ) • awCompose r (s + 1) (n + 1) (by omega) (preF0R u) +
      ∑ k : Fin (s + 1), (Int.negOnePow ((r + k.val + 1 : ℕ) : ℤ) : ℤ) •
        mapPairs (fun p => ((SimplexHom.coface n ⟨r + k.val + 1, by omega⟩).comp p.1,
          (SimplexHom.coface n ⟨r + k.val + 1, by omega⟩).comp p.2)) (awCompose r s n h u) := by
    unfold bipairPreBoundaryR awCompose preF0R
    rw [Fin.sum_univ_succ, mapPairs_add, mapPairs_sum, smul_add, Finset.smul_sum]
    simp only [Fin.val_zero, Fin.val_succ, Nat.cast_zero, Int.negOnePow_zero, Units.val_one,
      one_smul, mapPairs_zsmul, mapPairs_comp]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
      show (r : ℤ) + ((k.val + 1 : ℕ) : ℤ) = ((r + k.val + 1 : ℕ) : ℤ) by push_cast; ring]
    congr 2; funext p; dsimp only [Function.comp_apply]
    exact Prod.ext
      (by rw [SimplexHom.front_eq_coface_gt_comp_front h k, SimplexHom.comp_assoc])
      (by rw [← SimplexHom.comp_assoc, SimplexHom.back_comp_coface_succ h k, SimplexHom.comp_assoc])
  have hsplit : preBoundary (awCompose r s n h u) =
      (∑ i : Fin (r + 1), (Int.negOnePow (i.val : ℤ) : ℤ) •
        mapPairs (fun p => ((SimplexHom.coface n ⟨i.val, by omega⟩).comp p.1,
          (SimplexHom.coface n ⟨i.val, by omega⟩).comp p.2)) (awCompose r s n h u)) +
      (∑ k : Fin (s + 1), (Int.negOnePow ((r + k.val + 1 : ℕ) : ℤ) : ℤ) •
        mapPairs (fun p => ((SimplexHom.coface n ⟨r + k.val + 1, by omega⟩).comp p.1,
          (SimplexHom.coface n ⟨r + k.val + 1, by omega⟩).comp p.2)) (awCompose r s n h u)) := by
    unfold preBoundary
    let e : Fin (r + 1) ⊕ Fin (s + 1) ≃ Fin (n + 2) :=
      finSumFinEquiv.trans (finCongr (by omega))
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have he : e (Sum.inr k) = ⟨r + k.val + 1, by omega⟩ := Fin.ext (by simp [e]; omega)
    rw [he]
  have hcancel :
      (Int.negOnePow ((r + 1 : ℕ) : ℤ) : ℤ) • awCompose r (s + 1) (n + 1) (by omega) (preF0R u) +
      (Int.negOnePow (r : ℤ) : ℤ) • awCompose r (s + 1) (n + 1) (by omega) (preF0R u) = 0 := by
    rw [Nat.cast_add, Nat.cast_one, Int.negOnePow_succ, Units.val_neg, neg_smul, neg_add_cancel]
  rw [hL, hR, hsplit]
  calc _ = (∑ i : Fin (r + 1), (Int.negOnePow (i.val : ℤ) : ℤ) •
            mapPairs (fun p => ((SimplexHom.coface n ⟨i.val, by omega⟩).comp p.1,
              (SimplexHom.coface n ⟨i.val, by omega⟩).comp p.2)) (awCompose r s n h u)) +
          (∑ k : Fin (s + 1), (Int.negOnePow ((r + k.val + 1 : ℕ) : ℤ) : ℤ) •
            mapPairs (fun p => ((SimplexHom.coface n ⟨r + k.val + 1, by omega⟩).comp p.1,
              (SimplexHom.coface n ⟨r + k.val + 1, by omega⟩).comp p.2)) (awCompose r s n h u)) +
          ((Int.negOnePow ((r + 1 : ℕ) : ℤ) : ℤ) •
              awCompose r (s + 1) (n + 1) (by omega) (preF0R u) +
            (Int.negOnePow (r : ℤ) : ℤ) •
              awCompose r (s + 1) (n + 1) (by omega) (preF0R u)) := by abel
    _ = _ := by rw [hcancel, add_zero]

private theorem awCompose_ezPreBoundaryL_congr {n r r' s s' : ℕ}
    (hr : r = r') (hs : s = s') (h : r + s = n + 1) (h' : r' + s' = n + 1) :
    awCompose r s (n + 1) h (ezPreBoundaryL n r s h) =
    awCompose r' s' (n + 1) h' (ezPreBoundaryL n r' s' h') := by
  subst hr; subst hs; rfl

private theorem awCompose_ezPreBoundaryR_congr {n r r' s s' : ℕ}
    (hr : r = r') (hs : s = s') (h : r + s = n + 1) (h' : r' + s' = n + 1) :
    awCompose r s (n + 1) h (ezPreBoundaryR n r s h) =
    awCompose r' s' (n + 1) h' (ezPreBoundaryR n r' s' h') := by
  subst hr; subst hs; rfl

/-- Universal `EZ ∘ AW` commutes with the simplicial boundary. -/
theorem postBoundary_univEZAW (n : ℕ) :
    postBoundary (univEZAW (n + 1)) = preBoundary (univEZAW n) := by
  unfold univEZAW
  rw [postBoundary_sum, preBoundary_sum]
  have haw_add : ∀ {m r s N : ℕ} (h : r + s = N) (u v : UnivBipair m m r s),
      awCompose r s N h (u + v) = awCompose r s N h u + awCompose r s N h v :=
    fun _ u v => mapPairs_add _ u v
  have haw_zero : ∀ {m r s N : ℕ} (h : r + s = N),
      awCompose (m := m) r s N h 0 = 0 := fun _ => mapPairs_zero _
  have haw_zsmul : ∀ {m r s N : ℕ} (h : r + s = N) (a : ℤ) (u : UnivBipair m m r s),
      awCompose r s N h (a • u) = a • awCompose r s N h u := fun _ a u => mapPairs_zsmul _ a u
  have hterm : ∀ r : Fin (n + 2),
      postBoundary (awCompose r.val (n + 1 - r.val) (n + 1) (by omega)
        (univEZAt (n + 1) r.val (n + 1 - r.val) (by omega))) =
      awCompose r.val (n + 1 - r.val) (n + 1) (by omega)
        (ezPreBoundaryL n r.val (n + 1 - r.val) (by omega)) +
      awCompose r.val (n + 1 - r.val) (n + 1) (by omega)
        (ezPreBoundaryR n r.val (n + 1 - r.val) (by omega)) := by
    intro r
    rw [postBoundary_awCompose, bipairPostBoundary_univEZAt, haw_add]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Fin.sum_univ_succ (n := n + 1), Fin.sum_univ_castSucc (n := n + 1)]
  have h0L : awCompose (0 : Fin (n + 2)).val (n + 1 - (0 : Fin (n + 2)).val) (n + 1) (by omega)
      (ezPreBoundaryL n (0 : Fin (n + 2)).val (n + 1 - (0 : Fin (n + 2)).val) (by omega)) = 0 := by
    refine (awCompose_ezPreBoundaryL_congr (r' := 0) (s' := n + 1)
      (Fin.val_zero (n + 2)) (by simp) _ (by omega)).trans ?_
    rw [ezPreBoundaryL_zero, haw_zero]
  have hlastR : awCompose (Fin.last (n + 1)).val (n + 1 - (Fin.last (n + 1)).val) (n + 1) (by omega)
      (ezPreBoundaryR n (Fin.last (n + 1)).val
        (n + 1 - (Fin.last (n + 1)).val) (by omega)) = 0 := by
    refine (awCompose_ezPreBoundaryR_congr (r' := n + 1) (s' := 0)
      (Fin.val_last (n + 1)) (by simp) _ (by omega)).trans ?_
    rw [ezPreBoundaryR_zero, haw_zero]
  rw [h0L, hlastR, zero_add, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hL : awCompose r.succ.val (n + 1 - r.succ.val) (n + 1) (by omega)
      (ezPreBoundaryL n r.succ.val (n + 1 - r.succ.val) (by omega)) =
      awCompose (r.val + 1) (n - r.val) (n + 1) (by omega)
      (bipairPreBoundaryL (univEZAt n r.val (n - r.val) (by omega))) := by
    refine (awCompose_ezPreBoundaryL_congr (r' := r.val + 1) (s' := n - r.val)
      (Fin.val_succ r) (by simp) _ (by omega)).trans ?_
    rw [ezPreBoundaryL_succ]
  have hR : awCompose r.castSucc.val (n + 1 - r.castSucc.val) (n + 1) (by omega)
      (ezPreBoundaryR n r.castSucc.val (n + 1 - r.castSucc.val) (by omega)) =
      (Int.negOnePow (r.val : ℤ) : ℤ) • awCompose r.val (n - r.val + 1) (n + 1) (by omega)
      (bipairPreBoundaryR (univEZAt n r.val (n - r.val) (by omega))) := by
    refine (awCompose_ezPreBoundaryR_congr (r' := r.val) (s' := n - r.val + 1)
      (Fin.val_castSucc r) (by simp; omega) _ (by omega)).trans ?_
    rw [ezPreBoundaryR_succ, haw_zsmul]
  rw [hL, hR]
  exact awCompose_leibniz r.val (n - r.val) n (by omega) (univEZAt n r.val (n - r.val) (by omega))

/-! ### Universal Eilenberg–MacLane contracting homotopy -/

/-- Universal contracting homotopy `univHomotopy n : [n + 1] → [n]` between `id` and `EZ ∘ AW`. -/
def univHomotopy : (n : ℕ) → UnivPair (n + 1) n
  | 0 => 0
  | n + 1 =>
    conePair (Finsupp.single (SimplexHom.id (n + 1), SimplexHom.id (n + 1)) 1 -
      univEZAW (n + 1) - preBoundary (univHomotopy n))

theorem univEZAW_zero :
    univEZAW 0 = Finsupp.single (SimplexHom.id 0, SimplexHom.id 0) 1 := by
  unfold univEZAW
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, Nat.sub_zero, univEZAt, castDom_refl, univEZ, awCompose,
    mapPairs_single, SimplexHom.front_zero, SimplexHom.back_zero, SimplexHom.id_comp]

theorem univHomotopy_contract_zero :
    postBoundary (univHomotopy 0) =
      Finsupp.single (SimplexHom.id 0, SimplexHom.id 0) 1 - univEZAW 0 := by
  rw [univHomotopy, postBoundary_zero, univEZAW_zero, sub_self]

/-- Master universal homotopy identity: `∂ h_{n+1} + h_n ∂ = id - EZ ∘ AW`. -/
theorem univHomotopy_contract : ∀ n : ℕ,
    postBoundary (univHomotopy (n + 1)) + preBoundary (univHomotopy n) =
      Finsupp.single (SimplexHom.id (n + 1), SimplexHom.id (n + 1)) 1 - univEZAW (n + 1)
  | 0 => by
    have hid : postBoundary (Finsupp.single (SimplexHom.id 1, SimplexHom.id 1) 1) =
        preBoundary (Finsupp.single (SimplexHom.id 0, SimplexHom.id 0) 1) := by
      unfold postBoundary preBoundary
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mapPairs_single, SimplexHom.id_comp, SimplexHom.comp_id]
    have h0 : postBoundary (Finsupp.single (SimplexHom.id 1, SimplexHom.id 1) 1 -
        univEZAW 1 - preBoundary (univHomotopy 0)) = 0 := by
      rw [postBoundary_sub, postBoundary_sub, hid, postBoundary_univEZAW,
        postBoundary_preBoundary, univHomotopy_contract_zero, preBoundary_sub, univEZAW_zero]
      simp
    have hc := postBoundary_conePair
      (Finsupp.single (SimplexHom.id 1, SimplexHom.id 1) 1 - univEZAW 1 -
        preBoundary (univHomotopy 0))
    have hcz : conePair (0 : UnivPair 0 1) = 0 := mapPairs_zero _
    rw [h0, hcz, add_zero] at hc
    change postBoundary (conePair _) + preBoundary (univHomotopy 0) = _
    rw [hc, sub_add_cancel]
  | n + 1 => by
    have ih := univHomotopy_contract n
    have hid : postBoundary (Finsupp.single (SimplexHom.id (n + 2), SimplexHom.id (n + 2)) 1) =
        preBoundary (Finsupp.single (SimplexHom.id (n + 1), SimplexHom.id (n + 1)) 1) := by
      unfold postBoundary preBoundary
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mapPairs_single, SimplexHom.id_comp, SimplexHom.comp_id]
    have hclosed : postBoundary
        (Finsupp.single (SimplexHom.id (n + 2), SimplexHom.id (n + 2)) 1 -
          univEZAW (n + 2) - preBoundary (univHomotopy (n + 1))) = 0 := by
      rw [postBoundary_sub, postBoundary_sub, hid, postBoundary_univEZAW,
        postBoundary_preBoundary, eq_sub_of_add_eq ih, preBoundary_sub, preBoundary_sub,
        preBoundary_preBoundary, sub_zero, sub_self]
    have hc := postBoundary_conePair
      (Finsupp.single (SimplexHom.id (n + 2), SimplexHom.id (n + 2)) 1 -
        univEZAW (n + 2) - preBoundary (univHomotopy (n + 1)))
    have hcz : conePair (0 : UnivPair (n + 1) (n + 2)) = 0 := mapPairs_zero _
    rw [hclosed, hcz, add_zero] at hc
    change postBoundary (conePair _) + preBoundary (univHomotopy (n + 1)) = _
    rw [hc, sub_add_cancel]

/-! ### Degeneracy preservation for `EZ ∘ AW` and `univHomotopy` -/

theorem preComp_codegen_preBoundary_zero {m : ℕ} (j : Fin 1) (u : UnivPair m 0) :
    preComp (SimplexHom.codegen 0 j) (preBoundary u) = 0 := by
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  unfold preComp preBoundary
  rw [mapPairs_sum, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Int.negOnePow_zero, Units.val_one,
    one_smul, Nat.cast_one, Int.negOnePow_one, Units.val_neg, neg_smul, mapPairs_comp]
  have h0 : ((fun p : SimplexHom m 1 × SimplexHom m 1 =>
      ((SimplexHom.codegen 0 0).comp p.1, (SimplexHom.codegen 0 0).comp p.2)) ∘
      (fun p : SimplexHom m 0 × SimplexHom m 0 =>
        ((SimplexHom.coface 0 0).comp p.1, (SimplexHom.coface 0 0).comp p.2))) =
    ((fun p : SimplexHom m 1 × SimplexHom m 1 =>
      ((SimplexHom.codegen 0 0).comp p.1, (SimplexHom.codegen 0 0).comp p.2)) ∘
      (fun p : SimplexHom m 0 × SimplexHom m 0 =>
        ((SimplexHom.coface 0 1).comp p.1, (SimplexHom.coface 0 1).comp p.2))) := by
    funext p; dsimp only [Function.comp_apply]
    have hc0 : (SimplexHom.codegen 0 0).comp (SimplexHom.coface 0 0) = SimplexHom.id 0 :=
      SimplexHom.codegen_comp_coface_self 0
    have hc1 : (SimplexHom.codegen 0 0).comp (SimplexHom.coface 0 1) = SimplexHom.id 0 :=
      SimplexHom.codegen_comp_coface_succ 0
    exact Prod.ext
      (by dsimp only; rw [← SimplexHom.comp_assoc, hc0, ← SimplexHom.comp_assoc, hc1])
      (by dsimp only; rw [← SimplexHom.comp_assoc, hc0, ← SimplexHom.comp_assoc, hc1])
  rw [mapPairs_neg, mapPairs_comp, h0, add_neg_cancel]

theorem preComp_codegen_preBoundary_succ {m n : ℕ} (j : Fin (n + 2)) (u : UnivPair m (n + 1)) :
    preComp (SimplexHom.codegen (n + 1) j) (preBoundary u) =
      (∑ i : Fin (n + 2), if hi : i.val < j.val then
          (Int.negOnePow (i.val : ℤ) : ℤ) •
            preComp (SimplexHom.coface n ⟨i.val, by omega⟩)
              (preComp (SimplexHom.codegen n ⟨j.val - 1, by omega⟩) u)
        else 0) +
      (∑ i : Fin (n + 2), if hi : j.val < i.val then
          (Int.negOnePow ((i.val + 1 : ℕ) : ℤ) : ℤ) •
            preComp (SimplexHom.coface n ⟨i.val, by omega⟩)
              (preComp (SimplexHom.codegen n ⟨j.val, by omega⟩) u)
        else 0) := by
  unfold preComp preBoundary
  rw [mapPairs_sum]
  simp only [mapPairs_zsmul, mapPairs_comp]
  have hterm : ∀ i : Fin (n + 3),
      (Int.negOnePow (i.val : ℤ) : ℤ) •
        mapPairs ((fun p => ((SimplexHom.codegen (n + 1) j).comp p.1,
            (SimplexHom.codegen (n + 1) j).comp p.2)) ∘
          (fun p => ((SimplexHom.coface (n + 1) i).comp p.1,
            (SimplexHom.coface (n + 1) i).comp p.2))) u =
      if h1 : i.val < j.val then
        (Int.negOnePow (i.val : ℤ) : ℤ) •
          mapPairs ((fun p => ((SimplexHom.coface n ⟨i.val, by omega⟩).comp p.1,
              (SimplexHom.coface n ⟨i.val, by omega⟩).comp p.2)) ∘
            (fun p => ((SimplexHom.codegen n ⟨j.val - 1, by omega⟩).comp p.1,
              (SimplexHom.codegen n ⟨j.val - 1, by omega⟩).comp p.2))) u
      else if h2 : i.val = j.val then
        (Int.negOnePow (j.val : ℤ) : ℤ) • u
      else if h3 : i.val = j.val + 1 then
        -(Int.negOnePow (j.val : ℤ) : ℤ) • u
      else
        (Int.negOnePow (i.val : ℤ) : ℤ) •
          mapPairs ((fun p => ((SimplexHom.coface n ⟨i.val - 1, by omega⟩).comp p.1,
              (SimplexHom.coface n ⟨i.val - 1, by omega⟩).comp p.2)) ∘
            (fun p => ((SimplexHom.codegen n ⟨j.val, by omega⟩).comp p.1,
              (SimplexHom.codegen n ⟨j.val, by omega⟩).comp p.2))) u := by
    intro i
    split_ifs with h1 h2 h3
    · congr 2; funext p; dsimp only [Function.comp_apply]
      let i' : Fin (n + 2) := ⟨i.val, by omega⟩
      let j' : Fin (n + 1) := ⟨j.val - 1, by omega⟩
      have hi' : i'.castSucc = i := Fin.ext rfl
      have hj' : j'.succ = j := Fin.ext (by dsimp [j']; omega)
      have hij : i' ≤ j'.castSucc := by change i.val ≤ j.val - 1; omega
      have hcomm : (SimplexHom.codegen (n + 1) j).comp (SimplexHom.coface (n + 1) i) =
          (SimplexHom.coface n i').comp (SimplexHom.codegen n j') := by
        rw [← hi', ← hj', SimplexHom.codegen_comp_coface_le hij]
      exact Prod.ext
        (by dsimp only; rw [← SimplexHom.comp_assoc, hcomm, SimplexHom.comp_assoc])
        (by dsimp only; rw [← SimplexHom.comp_assoc, hcomm, SimplexHom.comp_assoc])
    · have hij : i = j.castSucc := Fin.ext h2
      rw [hij, Fin.val_castSucc]; congr 1
      have hf : ((fun p : SimplexHom m (n + 2) × SimplexHom m (n + 2) =>
          ((SimplexHom.codegen (n + 1) j).comp p.1, (SimplexHom.codegen (n + 1) j).comp p.2)) ∘
          (fun p : SimplexHom m (n + 1) × SimplexHom m (n + 1) =>
            ((SimplexHom.coface (n + 1) j.castSucc).comp p.1,
              (SimplexHom.coface (n + 1) j.castSucc).comp p.2))) = _root_.id := by
        funext p; dsimp only [Function.comp_apply, _root_.id]
        exact Prod.ext
          (by
            dsimp only
            rw [← SimplexHom.comp_assoc, SimplexHom.codegen_comp_coface_self, SimplexHom.id_comp])
          (by
            dsimp only
            rw [← SimplexHom.comp_assoc, SimplexHom.codegen_comp_coface_self, SimplexHom.id_comp])
      rw [hf, mapPairs_id]
    · have hij : i = j.succ := Fin.ext h3
      rw [hij, Fin.val_succ, Nat.cast_add, Nat.cast_one, Int.negOnePow_succ, Units.val_neg,
        neg_smul, ← neg_smul]; congr 2
      have hf : ((fun p : SimplexHom m (n + 2) × SimplexHom m (n + 2) =>
          ((SimplexHom.codegen (n + 1) j).comp p.1, (SimplexHom.codegen (n + 1) j).comp p.2)) ∘
          (fun p : SimplexHom m (n + 1) × SimplexHom m (n + 1) =>
            ((SimplexHom.coface (n + 1) j.succ).comp p.1,
              (SimplexHom.coface (n + 1) j.succ).comp p.2))) = _root_.id := by
        funext p; dsimp only [Function.comp_apply, _root_.id]
        exact Prod.ext
          (by
            dsimp only
            rw [← SimplexHom.comp_assoc, SimplexHom.codegen_comp_coface_succ, SimplexHom.id_comp])
          (by
            dsimp only
            rw [← SimplexHom.comp_assoc, SimplexHom.codegen_comp_coface_succ, SimplexHom.id_comp])
      rw [hf, mapPairs_id]
    · congr 2; funext p; dsimp only [Function.comp_apply]
      let i' : Fin (n + 2) := ⟨i.val - 1, by omega⟩
      let j' : Fin (n + 1) := ⟨j.val, by omega⟩
      have hi' : i'.succ = i := Fin.ext (by dsimp [i']; omega)
      have hj' : j'.castSucc = j := Fin.ext rfl
      have hij : j'.castSucc < i' := by change j.val < i.val - 1; omega
      have hcomm : (SimplexHom.codegen (n + 1) j).comp (SimplexHom.coface (n + 1) i) =
          (SimplexHom.coface n i').comp (SimplexHom.codegen n j') := by
        rw [← hi', ← hj', SimplexHom.codegen_comp_coface_gt hij]
      exact Prod.ext
        (by dsimp only; rw [← SimplexHom.comp_assoc, hcomm, SimplexHom.comp_assoc])
        (by dsimp only; rw [← SimplexHom.comp_assoc, hcomm, SimplexHom.comp_assoc])
  simp_rw [hterm]
  classical
  have hpart : ∀ (f : Fin (n + 3) → UnivPair m (n + 1)),
      ∑ i : Fin (n + 3), f i =
        (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 3) => i.val < j.val), f i) +
        (f j.castSucc + f j.succ) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 3) => j.val + 1 < i.val), f i) := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n + 3) => i.val < j.val),
      add_assoc]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : Fin (n + 3) => j.val + 1 < i.val)]
    rw [add_comm (∑ x ∈ _ with j.val + 1 < x.val, f x)]
    congr 1
    · have hpair : (Finset.univ.filter (fun i : Fin (n + 3) => ¬ i.val < j.val)).filter
          (fun i => ¬ j.val + 1 < i.val) = {j.castSucc, j.succ} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
        omega
      rw [hpair, Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]
    · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  let F : Fin (n + 3) → UnivPair m (n + 1) := fun i =>
    if h1 : i.val < j.val then
      (Int.negOnePow (i.val : ℤ) : ℤ) •
        mapPairs ((fun p => ((SimplexHom.coface n ⟨i.val, by omega⟩).comp p.1,
            (SimplexHom.coface n ⟨i.val, by omega⟩).comp p.2)) ∘
          (fun p => ((SimplexHom.codegen n ⟨j.val - 1, by omega⟩).comp p.1,
            (SimplexHom.codegen n ⟨j.val - 1, by omega⟩).comp p.2))) u
    else if h2 : i.val = j.val then
      (Int.negOnePow (j.val : ℤ) : ℤ) • u
    else if h3 : i.val = j.val + 1 then
      -(Int.negOnePow (j.val : ℤ) : ℤ) • u
    else
      (Int.negOnePow (i.val : ℤ) : ℤ) •
        mapPairs ((fun p => ((SimplexHom.coface n ⟨i.val - 1, by omega⟩).comp p.1,
            (SimplexHom.coface n ⟨i.val - 1, by omega⟩).comp p.2)) ∘
          (fun p => ((SimplexHom.codegen n ⟨j.val, by omega⟩).comp p.1,
            (SimplexHom.codegen n ⟨j.val, by omega⟩).comp p.2))) u
  change ∑ i, F i = _
  rw [hpart F]
  have hmid : F j.castSucc + F j.succ = 0 := by simp [F]
  rw [hmid, add_zero]
  congr 1
  · have hzero : ∑ x ∈ Finset.univ.filter (fun x : Fin (n + 2) => ¬ x.val < j.val),
        (if h : x.val < j.val then
          (Int.negOnePow (x.val : ℤ) : ℤ) •
            mapPairs ((fun p => ((SimplexHom.coface n ⟨x.val, by omega⟩).comp p.1,
                (SimplexHom.coface n ⟨x.val, by omega⟩).comp p.2)) ∘
              (fun p => ((SimplexHom.codegen n ⟨j.val - 1, by omega⟩).comp p.1,
                (SimplexHom.codegen n ⟨j.val - 1, by omega⟩).comp p.2))) u
        else 0) = 0 := Finset.sum_eq_zero fun x hx => by
      have hnot : ¬ x.val < j.val := (Finset.mem_filter.1 hx).2
      simp [hnot]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin (n + 2) => x.val < j.val),
      hzero, add_zero]
    refine Finset.sum_bij (fun i hi => ⟨i.val, by have := (Finset.mem_filter.1 hi).2; omega⟩)
      (fun i hi => by
        have hlt : i.val < j.val := (Finset.mem_filter.1 hi).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hlt)
      (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin (n + 2) → ℕ) h))
      (fun i hi => ⟨⟨i.val, by omega⟩, by
        have hlt : i.val < j.val := (Finset.mem_filter.1 hi).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hlt,
        Fin.ext rfl⟩)
      (fun i hi => by
        have hlt : i.val < j.val := (Finset.mem_filter.1 hi).2
        simp [F, hlt])
  · have hzero : ∑ x ∈ Finset.univ.filter (fun x : Fin (n + 2) => ¬ j.val < x.val),
        (if h : j.val < x.val then
          (Int.negOnePow ((x.val + 1 : ℕ) : ℤ) : ℤ) •
            mapPairs ((fun p => ((SimplexHom.coface n ⟨x.val, by omega⟩).comp p.1,
                (SimplexHom.coface n ⟨x.val, by omega⟩).comp p.2)) ∘
              (fun p => ((SimplexHom.codegen n ⟨j.val, by omega⟩).comp p.1,
                (SimplexHom.codegen n ⟨j.val, by omega⟩).comp p.2))) u
        else 0) = 0 := Finset.sum_eq_zero fun x hx => by
      have hnot : ¬ j.val < x.val := (Finset.mem_filter.1 hx).2
      simp [hnot]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin (n + 2) => j.val < x.val),
      hzero, add_zero]
    refine Finset.sum_bij (fun i hi => ⟨i.val - 1, by have := (Finset.mem_filter.1 hi).2; omega⟩)
      (fun i hi => by
        have hgt : j.val + 1 < i.val := (Finset.mem_filter.1 hi).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun a ha b hb h => by
        have ha' : j.val + 1 < a.val := (Finset.mem_filter.1 ha).2
        have hb' : j.val + 1 < b.val := (Finset.mem_filter.1 hb).2
        have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
      (fun i hi => by
        have hgt : j.val < i.val := (Finset.mem_filter.1 hi).2
        exact ⟨⟨i.val + 1, by omega⟩,
          by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
          Fin.ext (by dsimp)⟩)
      (fun i hi => by
        have hgt : j.val + 1 < i.val := (Finset.mem_filter.1 hi).2
        have h1 : ¬ i.val < j.val := by omega
        have h2 : ¬ i.val = j.val := by omega
        have h3 : ¬ i.val = j.val + 1 := by omega
        have hgt' : j.val < i.val - 1 := by omega
        have hi_eq : (i.val - 1) + 1 = i.val := by omega
        simp [F, h1, h2, h3, hgt', hi_eq])

theorem preComp_codegen_univEZAW_degen (n : ℕ) (j : Fin (n + 1)) :
    ∀ p ∈ (preComp (SimplexHom.codegen n j) (univEZAW (n + 1))).support,
      SimplexHom.IsDegeneratePair p := by
  intro p hp
  unfold univEZAW preComp at hp
  rw [mapPairs_sum] at hp
  obtain ⟨r, -, hrp⟩ := mem_support_finset_sum Finset.univ _ hp
  obtain ⟨q, hq_mem, rfl⟩ := mapPairs_mem_support _ _ hrp
  obtain ⟨q', -, hq'⟩ := mapPairs_mem_support _ _ hq_mem
  rw [← hq', ← SimplexHom.comp_assoc, ← SimplexHom.comp_assoc]
  by_cases hjr : j.val < r.val
  · let r' := r.val - 1
    have hr : r.val = r' + 1 := by omega
    let j₁ : Fin (r' + 1) := ⟨j.val, by omega⟩
    have hfac : (SimplexHom.codegen n j).comp
          (SimplexHom.front r.val (n + 1 - r.val) (n + 1) (by omega)) =
        ((SimplexHom.codegen n j).comp
          ((SimplexHom.front r.val (n + 1 - r.val) (n + 1) (by omega)).comp
            ((SimplexHom.cast hr.symm).comp (SimplexHom.coface r' j₁.castSucc)))).comp
          ((SimplexHom.codegen r' j₁).comp (SimplexHom.cast hr)) := by
      ext x
      have hcol : ∀ y : Fin (r' + 2),
          SimplexHom.codegen n j (SimplexHom.front r.val (n + 1 - r.val) (n + 1) (by omega)
            (SimplexHom.cast hr.symm y)) =
          SimplexHom.codegen n j (SimplexHom.front r.val (n + 1 - r.val) (n + 1) (by omega)
            (SimplexHom.cast hr.symm
              (SimplexHom.coface r' j₁.castSucc (SimplexHom.codegen r' j₁ y)))) := by
        intro y
        have hjj : ((SimplexHom.codegen n j).comp
            ((SimplexHom.front r.val (n + 1 - r.val) (n + 1) (by omega)).comp
              (SimplexHom.cast hr.symm))) j₁.castSucc =
          ((SimplexHom.codegen n j).comp
            ((SimplexHom.front r.val (n + 1 - r.val) (n + 1) (by omega)).comp
              (SimplexHom.cast hr.symm))) j₁.succ := by
          apply Fin.ext
          rw [SimplexHom.comp_apply, SimplexHom.comp_apply, SimplexHom.comp_apply,
            SimplexHom.comp_apply, SimplexHom.codegen_val, SimplexHom.codegen_val]
          split_ifs <;> simp_all [j₁]
        exact (congrFun (congrArg DFunLike.coe (SimplexHom.factor_codegen _ j₁ hjj)) y).symm
      exact congrArg Fin.val (hcol (SimplexHom.cast hr x))
    rw [hfac, SimplexHom.comp_assoc]
    have hdeg := SimplexHom.exists_common_repeat_of_sum_lt
      (((SimplexHom.codegen r' j₁).comp (SimplexHom.cast hr)).comp q'.1) q'.2 (by omega)
    obtain ⟨k, hk1, hk2⟩ := hdeg
    exact ⟨k,
      congrArg ((SimplexHom.codegen n j).comp
        ((SimplexHom.front r.val (n + 1 - r.val) (n + 1) (by omega)).comp
          ((SimplexHom.cast hr.symm).comp (SimplexHom.coface r' j₁.castSucc)))) hk1,
      congrArg ((SimplexHom.codegen n j).comp
        (SimplexHom.back r.val (n + 1 - r.val) (n + 1) (by omega))) hk2⟩
  · let s' := n + 1 - r.val - 1
    have hs : n + 1 - r.val = s' + 1 := by omega
    let j₂ : Fin (s' + 1) := ⟨j.val - r.val, by omega⟩
    have hfac : (SimplexHom.codegen n j).comp
          (SimplexHom.back r.val (n + 1 - r.val) (n + 1) (by omega)) =
        ((SimplexHom.codegen n j).comp
          ((SimplexHom.back r.val (n + 1 - r.val) (n + 1) (by omega)).comp
            ((SimplexHom.cast hs.symm).comp (SimplexHom.coface s' j₂.castSucc)))).comp
          ((SimplexHom.codegen s' j₂).comp (SimplexHom.cast hs)) := by
      ext x
      have hcol : ∀ y : Fin (s' + 2),
          SimplexHom.codegen n j (SimplexHom.back r.val (n + 1 - r.val) (n + 1) (by omega)
            (SimplexHom.cast hs.symm y)) =
          SimplexHom.codegen n j (SimplexHom.back r.val (n + 1 - r.val) (n + 1) (by omega)
            (SimplexHom.cast hs.symm
              (SimplexHom.coface s' j₂.castSucc (SimplexHom.codegen s' j₂ y)))) := by
        intro y
        have hjj : ((SimplexHom.codegen n j).comp
            ((SimplexHom.back r.val (n + 1 - r.val) (n + 1) (by omega)).comp
              (SimplexHom.cast hs.symm))) j₂.castSucc =
          ((SimplexHom.codegen n j).comp
            ((SimplexHom.back r.val (n + 1 - r.val) (n + 1) (by omega)).comp
              (SimplexHom.cast hs.symm))) j₂.succ := by
          apply Fin.ext
          rw [SimplexHom.comp_apply, SimplexHom.comp_apply, SimplexHom.comp_apply,
            SimplexHom.comp_apply, SimplexHom.codegen_val, SimplexHom.codegen_val]
          split_ifs
          · simp_all [j₂]; omega
          · simp_all [j₂]
          · simp_all [j₂]; omega
          · simp_all [j₂]; omega
        exact (congrFun (congrArg DFunLike.coe (SimplexHom.factor_codegen _ j₂ hjj)) y).symm
      exact congrArg Fin.val (hcol (SimplexHom.cast hs x))
    rw [hfac, SimplexHom.comp_assoc]
    have hdeg := SimplexHom.exists_common_repeat_of_sum_lt
      q'.1 (((SimplexHom.codegen s' j₂).comp (SimplexHom.cast hs)).comp q'.2) (by omega)
    obtain ⟨k, hk1, hk2⟩ := hdeg
    exact ⟨k,
      congrArg ((SimplexHom.codegen n j).comp
        (SimplexHom.front r.val (n + 1 - r.val) (n + 1) (by omega))) hk1,
      congrArg ((SimplexHom.codegen n j).comp
        ((SimplexHom.back r.val (n + 1 - r.val) (n + 1) (by omega)).comp
          ((SimplexHom.cast hs.symm).comp (SimplexHom.coface s' j₂.castSucc)))) hk2⟩

/-- `univHomotopy` maps every degenerate simplex into a sum of degenerate simplices. -/
theorem univHomotopy_degen : ∀ (n : ℕ) (j : Fin (n + 1))
    (p : SimplexHom (n + 2) n × SimplexHom (n + 2) n),
    p ∈ (preComp (SimplexHom.codegen n j) (univHomotopy (n + 1))).support →
      SimplexHom.IsDegeneratePair p
  | n, j, p, hp => by
    have hcone : preComp (SimplexHom.codegen n j) (univHomotopy (n + 1)) =
        conePair (preComp (SimplexHom.codegen n j)
          (Finsupp.single (SimplexHom.id (n + 1), SimplexHom.id (n + 1)) 1 -
            univEZAW (n + 1) - preBoundary (univHomotopy n))) := by
      change preComp (SimplexHom.codegen n j) (conePair _) = conePair (preComp _ _)
      unfold preComp conePair
      rw [mapPairs_comp, mapPairs_comp]
      congr 1; funext q; dsimp only [Function.comp_apply]
      exact Prod.ext (SimplexHom.codegen_comp_cone j q.1) (SimplexHom.codegen_comp_cone j q.2)
    rw [hcone] at hp
    obtain ⟨q, hq, rfl⟩ := mapPairs_mem_support _ _ hp
    apply SimplexHom.isDegeneratePair_cone
    unfold preComp at hq
    rw [mapPairs_sub, mapPairs_sub] at hq
    rcases Finset.mem_union.1 (Finsupp.support_sub hq) with hq1 | hq2
    · rcases Finset.mem_union.1 (Finsupp.support_sub hq1) with hq_id | hq_ezaw
      · rw [mapPairs_single] at hq_id
        have hqe : q = (SimplexHom.codegen n j, SimplexHom.codegen n j) := by
          simpa [Finsupp.support_single] using hq_id
        rw [hqe]
        refine ⟨j, ?_, ?_⟩ <;>
          (apply Fin.ext; simp only [SimplexHom.codegen_val, Fin.val_castSucc, Fin.val_succ]
           split_ifs <;> omega)
      · exact preComp_codegen_univEZAW_degen n j q hq_ezaw
    · cases n with
      | zero =>
        change q ∈ (preComp (SimplexHom.codegen 0 j) (preBoundary (univHomotopy 0))).support at hq2
        rw [preComp_codegen_preBoundary_zero] at hq2
        simp at hq2
      | succ n' =>
        change q ∈ (preComp (SimplexHom.codegen (n' + 1) j)
          (preBoundary (univHomotopy (n' + 1)))).support at hq2
        rw [preComp_codegen_preBoundary_succ] at hq2
        rcases Finset.mem_union.1 (Finsupp.support_add hq2) with hL | hR
        · obtain ⟨i, -, hi⟩ := mem_support_finset_sum Finset.univ _ hL
          split_ifs at hi with hilt
          · have hhi : q ∈ (preComp (SimplexHom.coface n' ⟨i.val, by omega⟩)
                (preComp (SimplexHom.codegen n' ⟨j.val - 1, by omega⟩)
                  (univHomotopy (n' + 1)))).support := Finsupp.support_smul hi
            obtain ⟨q', hq', rfl⟩ := mapPairs_mem_support _ _ hhi
            exact SimplexHom.isDegeneratePair_comp_left _
              (univHomotopy_degen n' ⟨j.val - 1, by omega⟩ q' hq')
          · simp at hi
        · obtain ⟨i, -, hi⟩ := mem_support_finset_sum Finset.univ _ hR
          split_ifs at hi with higt
          · have hhi : q ∈ (preComp (SimplexHom.coface n' ⟨i.val, by omega⟩)
                (preComp (SimplexHom.codegen n' ⟨j.val, by omega⟩)
                  (univHomotopy (n' + 1)))).support := Finsupp.support_smul hi
            obtain ⟨q', hq', rfl⟩ := mapPairs_mem_support _ _ hhi
            exact SimplexHom.isDegeneratePair_comp_left _
              (univHomotopy_degen n' ⟨j.val, by omega⟩ q' hq')
          · simp at hi

/-! ### Universal section identity `AW ∘ EZ = id` modulo degenerates -/

/-- Postcompose a bipair with `(front p q n h, back p q n h)` (the universal `AW_{p, q}`). -/
def awPost {r s : ℕ} (p q n : ℕ) (h : p + q = n) (u : UnivBipair n n r s) : UnivBipair p q r s :=
  mapPairs (fun pair => (pair.1.comp (SimplexHom.front p q n h),
    pair.2.comp (SimplexHom.back p q n h))) u

private theorem awPost_zero_univEZAt (s : ℕ) :
    awPost 0 s s (zero_add s) (univEZAt s 0 s (zero_add s)) =
      Finsupp.single (SimplexHom.id 0, SimplexHom.id s) 1 := by
  induction s with
  | zero =>
    simp [awPost, univEZAt, castDom_refl, univEZ, mapPairs_single, SimplexHom.front_zero,
      SimplexHom.back_zero]
  | succ s' ih =>
    rw [univEZAt_zero_succ]
    have hstep : awPost 0 (s' + 1) (s' + 1) (zero_add (s' + 1))
        (ezRightStep (univEZAt s' 0 s' (zero_add s'))) =
        mapPairs (fun a => (a.1, SimplexHom.lift0 a.2))
          (awPost 0 s' s' (zero_add s') (univEZAt s' 0 s' (zero_add s'))) := by
      unfold awPost ezRightStep
      rw [mapPairs_comp, mapPairs_comp]
      congr 1; funext a; dsimp only [Function.comp_apply]
      refine Prod.ext ?_ ?_
      · ext x; simp
      · rw [SimplexHom.back_zero, SimplexHom.back_zero, SimplexHom.comp_id, SimplexHom.comp_id]
    rw [hstep, ih, mapPairs_single, SimplexHom.lift0_id]

private theorem awPost_succ_ezRightStep_degen {m p q r s : ℕ} (h : p + 1 + q = m + 1)
    (u : UnivBipair m m r s) (x : SimplexHom (p + 1) r × SimplexHom q (s + 1))
    (hx : x ∈ (awPost (p + 1) q (m + 1) h (ezRightStep u)).support) :
    SimplexHom.IsDegenerate x.1 := by
  unfold awPost ezRightStep at hx
  rw [mapPairs_comp] at hx
  obtain ⟨y, -, rfl⟩ := mapPairs_mem_support _ _ hx
  refine ⟨0, ?_⟩
  change y.1 (SimplexHom.codegen m 0 (SimplexHom.front (p + 1) q (m + 1) h 0)) =
    y.1 (SimplexHom.codegen m 0 (SimplexHom.front (p + 1) q (m + 1) h 1))
  congr 1

private theorem awPost_succ_ezLeftStep {m p q r s : ℕ} (h : p + 1 + q = m + 1)
    (u : UnivBipair m m r s) :
    awPost (p + 1) q (m + 1) h (ezLeftStep u) =
      mapPairs (fun x => (SimplexHom.lift0 x.1, x.2)) (awPost p q m (by omega) u) := by
  unfold awPost ezLeftStep
  rw [mapPairs_comp, mapPairs_comp]
  congr 1; funext x; dsimp only [Function.comp_apply]
  refine Prod.ext ?_ ?_
  · rw [← SimplexHom.lift0_front (by omega : p + q = m), ← SimplexHom.lift0_comp]
  · rw [SimplexHom.comp_assoc, SimplexHom.codegen_zero_comp_back (by omega : p + q = m)]

/-- Universal `AW ∘ EZ = id` modulo degenerates in at least one coordinate. -/
theorem univAW_comp_univEZAt :
    ∀ (p q n r s : ℕ) (hpq : p + q = n) (hrs : r + s = n)
      (pair : SimplexHom p r × SimplexHom q s),
      pair ∈ (awPost p q n hpq (univEZAt n r s hrs) -
        if hp : p = r then
          Finsupp.single (SimplexHom.cast hp, SimplexHom.cast (by omega : q = s)) 1
        else 0).support →
      SimplexHom.IsDegenerate pair.1 ∨ SimplexHom.IsDegenerate pair.2
  | 0, q, n, r, s, hpq, hrs, pair, hmem => by
    rcases r with _ | r'
    · obtain rfl : n = q := by omega
      have hsq : s = n := by omega
      subst hsq
      simp only [↓reduceDIte, SimplexHom.cast_refl] at hmem
      rw [awPost_zero_univEZAt _, sub_self, Finsupp.support_zero] at hmem
      exact absurd hmem (Finset.notMem_empty _)
    · simp only [show (0 : ℕ) ≠ r' + 1 by omega, ↓reduceDIte, sub_zero] at hmem
      exact Or.inr (SimplexHom.isDegenerate_of_gt pair.2 (by omega))
  | p + 1, q, n, r, s, hpq, hrs, pair, hmem => by
    rcases r with _ | r'
    · simp only [show p + 1 ≠ 0 by omega, ↓reduceDIte, sub_zero] at hmem
      exact Or.inl (SimplexHom.isDegenerate_of_gt pair.1 (by omega))
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨p + q, by omega⟩
      rcases s with _ | s'
      · obtain rfl : m = r' := by omega
        rw [univEZAt_succ_zero m, awPost_succ_ezLeftStep hpq] at hmem
        have hsub : mapPairs (fun x => (SimplexHom.lift0 x.1, x.2))
            (awPost p q m (by omega) (univEZAt m m 0 (by omega))) -
          (if hp : p + 1 = m + 1 then
            Finsupp.single (SimplexHom.cast hp, SimplexHom.cast (by omega : q = 0)) 1
          else 0) =
          mapPairs (fun x => (SimplexHom.lift0 x.1, x.2))
            (awPost p q m (by omega) (univEZAt m m 0 (by omega)) -
              if hp : p = m then
                Finsupp.single (SimplexHom.cast hp, SimplexHom.cast (by omega : q = 0)) 1
              else 0) := by
          rw [mapPairs_sub]; congr 1
          by_cases hpr : p = m
          · simp [hpr, mapPairs_single, SimplexHom.lift0_cast]
          · simp [hpr, mapPairs_zero]
        rw [hsub] at hmem
        obtain ⟨x, hx, rfl⟩ := mapPairs_mem_support _ _ hmem
        rcases univAW_comp_univEZAt p q m m 0 (by omega) (by omega) x hx with h1 | h2
        · exact Or.inl (SimplexHom.isDegenerate_lift0 h1)
        · exact Or.inr h2
      · rw [univEZAt_succ_succ m r' s' hrs, awPost, mapPairs_add, mapPairs_zsmul] at hmem
        change pair ∈ (awPost (p + 1) q (m + 1) hpq (ezLeftStep _) +
          (Int.negOnePow ((r' + 1 : ℕ) : ℤ) : ℤ) • awPost (p + 1) q (m + 1) hpq (ezRightStep _) -
          _).support at hmem
        rw [awPost_succ_ezLeftStep hpq] at hmem
        have hrearr :
            (mapPairs (fun x => (SimplexHom.lift0 x.1, x.2))
                (awPost p q m (by omega) (univEZAt m r' (s' + 1) (by omega))) +
              (Int.negOnePow ((r' + 1 : ℕ) : ℤ) : ℤ) •
                awPost (p + 1) q (m + 1) hpq (ezRightStep (univEZAt m (r' + 1) s' (by omega)))) -
            (if hp : p + 1 = r' + 1 then
              Finsupp.single (SimplexHom.cast hp, SimplexHom.cast (by omega : q = s' + 1)) 1
            else 0) =
            mapPairs (fun x => (SimplexHom.lift0 x.1, x.2))
              (awPost p q m (by omega) (univEZAt m r' (s' + 1) (by omega)) -
                if hp : p = r' then
                  Finsupp.single (SimplexHom.cast hp, SimplexHom.cast (by omega : q = s' + 1)) 1
                else 0) +
            (Int.negOnePow ((r' + 1 : ℕ) : ℤ) : ℤ) •
              awPost (p + 1) q (m + 1) hpq (ezRightStep (univEZAt m (r' + 1) s' (by omega))) := by
          rw [mapPairs_sub, add_sub_right_comm]; congr 2
          by_cases hpr : p = r'
          · simp [hpr, mapPairs_single, SimplexHom.lift0_cast]
          · simp [hpr, mapPairs_zero]
        rw [hrearr] at hmem
        rcases Finset.mem_union.1 (Finsupp.support_add hmem) with hL | hR
        · obtain ⟨x, hx, rfl⟩ := mapPairs_mem_support _ _ hL
          rcases univAW_comp_univEZAt p q m r' (s' + 1) (by omega) (by omega) x hx with h1 | h2
          · exact Or.inl (SimplexHom.isDegenerate_lift0 h1)
          · exact Or.inr h2
        · exact Or.inl (awPost_succ_ezRightStep_degen hpq _ pair (Finsupp.support_smul hR))

end Univ
end ExoticS4.Strict.Simplicial
