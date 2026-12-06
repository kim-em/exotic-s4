module

public import Mathlib.Data.Finset.Sym
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.Tactic.SplitIfs

/-!
# Ordered coordinates of a homogeneous lasagna input tensor

In F l.203–206, 1283, only the order of the balls with odd homological degree
affects the sign. Keep each ball's identity fixed while changing its enumeration.
Each factor below is a single homogeneous piece, so transport is linear on its
whole tensor product, including non-decomposable vectors.
-/

@[expose] public section

namespace ExoticS4.Lasagna.SignedInputs

open scoped TensorProduct

variable {B : Type*} [Fintype B] (h : B → ℤ) {n : ℕ}

/-- The sign of an unordered pair in two orderings, by their position keys
(F l.203–206). -/
def pairSignOfPositions (a b : B → ℕ) : Sym2 B → ℤˣ :=
  Sym2.lift ⟨fun x y =>
    if h x % 2 = 1 ∧ h y % 2 = 1 ∧
      (a x < a y ∧ b y < b x ∨ a y < a x ∧ b x < b y)
    then -1 else 1, fun x y => by grind⟩

/-- The sign on all input balls, using position keys that need not be consecutive. -/
def signOfPositions (a b : B → ℕ) : ℤˣ := ∏ p, pairSignOfPositions h a b p

/-- An unordered pair contributes −1 precisely if both degrees are odd and
the two enumerations put these balls in opposite orders. -/
def pairSign (a b : Fin n ≃ B) : Sym2 B → ℤˣ :=
  pairSignOfPositions h (Fin.val ∘ a.symm) (Fin.val ∘ b.symm)

/-- Koszul sign from the order `a` to the order `b`. Each unordered pair is counted once. -/
def sign (a b : Fin n ≃ B) : ℤˣ := signOfPositions h (Fin.val ∘ a.symm) (Fin.val ∘ b.symm)

omit [Fintype B] in
private theorem pairSign_self (a : Fin n ≃ B) (p : Sym2 B) : pairSign h a a p = 1 :=
  p.ind fun x y => by
    simp only [pairSign, pairSignOfPositions, Sym2.lift_mk, Function.comp_apply]
    split_ifs <;> grind

@[simp] theorem sign_self (a : Fin n ≃ B) : sign h a a = 1 := by
  change ∏ p, pairSign h a a p = 1
  simp [pairSign_self]

omit [Fintype B] in
private theorem pairSign_comp (a b c : Fin n ≃ B) (p : Sym2 B) :
    pairSign h a c p = pairSign h b c p * pairSign h a b p :=
  p.ind fun x y => by
    simp only [pairSign, pairSignOfPositions, Sym2.lift_mk, Function.comp_apply]
    by_cases hxy : x = y
    · simp [hxy]
    · have ha := a.symm.injective.ne hxy
      have hb := b.symm.injective.ne hxy
      have hc := c.symm.injective.ne hxy
      split_ifs <;> first | rfl | grind

/-- A third enumeration gives the same sign as two successive changes. -/
theorem sign_comp (a b c : Fin n ≃ B) :
    sign h a c = sign h b c * sign h a b := by
  change ∏ p, pairSign h a c p = (∏ p, pairSign h b c p) * ∏ p, pairSign h a b p
  simp only [pairSign_comp h a b c, Finset.prod_mul_distrib]

variable (k : Type*) [CommRing k] (M : B → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]

/-- Transport the tensor of homogeneous pieces across a change of ball order
(F l.203–206). Use the physical balls as the common indices for the unsigned reindexing. -/
noncomputable def transport (a b : Fin n ≃ B) :
    (⨂[k] j, M (a j)) →ₗ[k] ⨂[k] j, M (b j) :=
  ((sign h a b : ℤ) : k) •
    (((PiTensorProduct.reindex k M a.symm).symm.trans
      (PiTensorProduct.reindex k M b.symm)).toLinearMap)

/-- Ordered pure tensors pick up exactly the sign of the odd subsequence. -/
theorem transport_tprod (a b : Fin n ≃ B) (x : ∀ i, M i) :
    transport h k M a b (⨂ₜ[k] j, x (a j)) =
      ((sign h a b : ℤ) : k) • (⨂ₜ[k] j, x (b j)) := by
  simp [transport, PiTensorProduct.reindex_symm_symm_tprod]

@[simp] theorem transport_self (a : Fin n ≃ B) (v : ⨂[k] j, M (a j)) :
    transport h k M a a v = v := by
  simp [transport]

/-- Transport composes on arbitrary tensors in the specified homogeneous pieces. -/
theorem transport_comp (a b c : Fin n ≃ B) (v : ⨂[k] j, M (a j)) :
    transport h k M b c (transport h k M a b v) = transport h k M a c v := by
  simp only [transport, Equiv.symm_symm, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.trans_apply, map_smul, LinearEquiv.symm_apply_apply, sign_comp h a b c,
    Units.val_mul, Int.cast_mul, mul_smul]
  exact smul_comm _ _ _

/-- A homogeneous input decoration (F l.199–209) is a tensor in every enumeration
of the same balls, compatible with signed changes of coordinates. -/
def decorations : Submodule k ((a : Fin (Fintype.card B) ≃ B) → ⨂[k] j, M (a j)) where
  carrier := {v | ∀ a b, transport h k M a b (v a) = v b}
  zero_mem' _ _ := map_zero _
  add_mem' hv hw a b := (map_add _ _ _).trans (congrArg₂ (· + ·) (hv a b) (hw a b))
  smul_mem' r _ hv a b := (map_smul _ r _).trans (congrArg (r • ·) (hv a b))

/-- Reading a decoration in any chosen order is a linear equivalence. Its inverse
extends one tensor to all orders using the Koszul transport. -/
noncomputable def atOrder (a : Fin (Fintype.card B) ≃ B) :
    decorations h k M ≃ₗ[k] ⨂[k] j, M (a j) where
  toFun v := v.val a
  invFun t := ⟨fun b => transport h k M a b t, fun b c => transport_comp h k M a b c t⟩
  left_inv v := Subtype.ext (funext (v.property a))
  right_inv := transport_self h k M a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- An ordered operation respecting the Koszul square gives the same linear evaluation
of an unordered decoration in every enumeration (F l.1294–1302). -/
theorem evaluation_independent {N : Type*} [AddCommGroup N] [Module k N]
    (op : ∀ a : Fin (Fintype.card B) ≃ B, (⨂[k] j, M (a j)) →ₗ[k] N)
    (natural : ∀ a b, op b ∘ₗ transport h k M a b = op a)
    (a b : Fin (Fintype.card B) ≃ B) :
    op b ∘ₗ (atOrder h k M b).toLinearMap = op a ∘ₗ (atOrder h k M a).toLinearMap :=
  LinearMap.ext fun d => (congrArg (op b) (d.property a b)).symm.trans
    (LinearMap.congr_fun (natural a b) (d.val a))

end ExoticS4.Lasagna.SignedInputs
