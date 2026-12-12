/-
Loday Theorem 1.2.15: Hochschild homology of upper-triangular matrix algebras
`[[A, M], [0, B]]` splits canonically and naturally as `HH_*(A) ⊕ HH_*(B)`
(Paper X §7.1).
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.PUnit
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.Ring

/-!
# Hochschild homology of upper-triangular matrix algebras (Loday Thm 1.2.15)

Self-contained pure-Mathlib formalization of Loday's Theorem 1.2.15 (Paper X §7.1):
for any commutative ring `k`, any `k`-algebras `A, B`, and any `(A, B)`-bimodule `M` over `k`,
the Hochschild homology of the upper-triangular matrix algebra
`TriMat A B M = [[A, M], [0, B]]` splits canonically and naturally as
`HH_n(TriMat A B M) ≃ₗ[k] HH_n(A) × HH_n(B)`, independent of `M`.

## Main definitions and results

* `TriMat A B M`: upper-triangular `2 × 2` matrix algebra `[[A, M], [0, B]]` with `Ring` and
  `Algebra k` instances, diagonal inclusion `diagIncl`, diagonal projection `diagProj`,
  corner idempotents `eA`, `eB`, and square-zero off-diagonal ideal `offDiagIdeal`.
* `HHChain`, `faceMap`, `hhBoundary`, `hhBoundary_comp_hhBoundary`, `HH`: self-contained
  Hochschild chain complex and homology over `PiTensorProduct`.
* `sectorHomotopy`, `sectorHomotopy_contract_zero`, `sectorHomotopy_contract_succ`: unified
  explicit contracting homotopy on any face-closed non-pure sector family, inserting `eB` at the
  first `(eB, eA)` cyclic jump.
* `triangularHomotopy`, `triangularHomotopy_contract_zero`, `triangularHomotopy_contract`:
  Loday's explicit chain homotopy contracting `id - (hhMap diagIncl) ∘ (hhMap diagProj)`.
* `hhTriMatDiagEquiv`, `hhTriMatEquiv`, `hhProdEquiv`: canonical natural splittings
  `HH k (TriMat A B M) n ≃ₗ[k] HH k (A × B) n ≃ₗ[k] HH k A n × HH k B n`.
* `UpperTriMat`, `hhIteratedTriangularEquiv`: iterated splitting
  `HH k (UpperTriMat k r A) n ≃ₗ[k] (Fin r → HH k A n)` for `r × r` upper-triangular matrices.
* `hhUpperTriangularBaseZero`, `hhUpperTriangularBasePos`: for `A = k`,
  `HH k (UpperTriMat k r k) 0 ≃ₗ[k] (Fin r → k)` and
  `Subsingleton (HH k (UpperTriMat k r k) (n + 1))`.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Hochschild.TriangularSplitting

open scoped BigOperators
open PiTensorProduct

universe u uA uB uM v w

/-! ### Part 1: Upper-Triangular Matrix Algebra `TriMat A B M` -/

/-- Elements of the upper-triangular `2 × 2` matrix algebra `[[A, M], [0, B]]`. -/
@[ext]
structure TriMat (A : Type uA) (B : Type uB) (M : Type uM) where
  /-- Top-left diagonal entry in `A`. -/
  tl : A
  /-- Top-right off-diagonal entry in `M`. -/
  tr : M
  /-- Bottom-right diagonal entry in `B`. -/
  br : B

namespace TriMat

section AddStructure

variable {A : Type uA} {B : Type uB} {M : Type uM}
variable [Ring A] [Ring B] [AddCommGroup M]

instance : Zero (TriMat A B M) := ⟨⟨0, 0, 0⟩⟩
instance : One (TriMat A B M) := ⟨⟨1, 0, 1⟩⟩
instance : Add (TriMat A B M) := ⟨fun x y => ⟨x.tl + y.tl, x.tr + y.tr, x.br + y.br⟩⟩
instance : Neg (TriMat A B M) := ⟨fun x => ⟨-x.tl, -x.tr, -x.br⟩⟩
instance : Sub (TriMat A B M) := ⟨fun x y => ⟨x.tl - y.tl, x.tr - y.tr, x.br - y.br⟩⟩

@[simp] theorem zero_tl : (0 : TriMat A B M).tl = 0 := rfl
@[simp] theorem zero_tr : (0 : TriMat A B M).tr = 0 := rfl
@[simp] theorem zero_br : (0 : TriMat A B M).br = 0 := rfl
@[simp] theorem one_tl : (1 : TriMat A B M).tl = 1 := rfl
@[simp] theorem one_tr : (1 : TriMat A B M).tr = 0 := rfl
@[simp] theorem one_br : (1 : TriMat A B M).br = 1 := rfl
@[simp] theorem add_tl (x y : TriMat A B M) : (x + y).tl = x.tl + y.tl := rfl
@[simp] theorem add_tr (x y : TriMat A B M) : (x + y).tr = x.tr + y.tr := rfl
@[simp] theorem add_br (x y : TriMat A B M) : (x + y).br = x.br + y.br := rfl
@[simp] theorem neg_tl (x : TriMat A B M) : (-x).tl = -x.tl := rfl
@[simp] theorem neg_tr (x : TriMat A B M) : (-x).tr = -x.tr := rfl
@[simp] theorem neg_br (x : TriMat A B M) : (-x).br = -x.br := rfl
@[simp] theorem sub_tl (x y : TriMat A B M) : (x - y).tl = x.tl - y.tl := rfl
@[simp] theorem sub_tr (x y : TriMat A B M) : (x - y).tr = x.tr - y.tr := rfl
@[simp] theorem sub_br (x y : TriMat A B M) : (x - y).br = x.br - y.br := rfl

instance : AddCommGroup (TriMat A B M) where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]

/-- Top-left corner idempotent `eA = ⟨1, 0, 0⟩`. -/
def eA : TriMat A B M := ⟨1, 0, 0⟩

/-- Bottom-right corner idempotent `eB = ⟨0, 0, 1⟩`. -/
def eB : TriMat A B M := ⟨0, 0, 1⟩

@[simp] theorem eA_tl : (eA : TriMat A B M).tl = 1 := rfl
@[simp] theorem eA_tr : (eA : TriMat A B M).tr = 0 := rfl
@[simp] theorem eA_br : (eA : TriMat A B M).br = 0 := rfl
@[simp] theorem eB_tl : (eB : TriMat A B M).tl = 0 := rfl
@[simp] theorem eB_tr : (eB : TriMat A B M).tr = 0 := rfl
@[simp] theorem eB_br : (eB : TriMat A B M).br = 1 := rfl

end AddStructure

section RingStructure

variable {A : Type uA} {B : Type uB} {M : Type uM}
variable [Ring A] [Ring B] [AddCommGroup M]
variable [Module A M] [Module Bᵐᵒᵖ M]

instance : Mul (TriMat A B M) :=
  ⟨fun x y => ⟨x.tl * y.tl, x.tl • y.tr + MulOpposite.op y.br • x.tr, x.br * y.br⟩⟩

@[simp] theorem mul_tl (x y : TriMat A B M) : (x * y).tl = x.tl * y.tl := rfl
@[simp] theorem mul_tr (x y : TriMat A B M) :
    (x * y).tr = x.tl • y.tr + MulOpposite.op y.br • x.tr := rfl
@[simp] theorem mul_br (x y : TriMat A B M) : (x * y).br = x.br * y.br := rfl

variable [SMulCommClass A Bᵐᵒᵖ M]

instance : Ring (TriMat A B M) where
  left_distrib x y z := by
    ext
    · exact left_distrib _ _ _
    · simp only [mul_tr, add_tr, add_br, MulOpposite.op_add, smul_add, add_smul]
      abel
    · exact left_distrib _ _ _
  right_distrib x y z := by
    ext
    · exact right_distrib _ _ _
    · simp only [mul_tr, add_tl, add_tr, add_smul, smul_add]
      abel
    · exact right_distrib _ _ _
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_assoc x y z := by
    ext
    · exact mul_assoc _ _ _
    · simp only [mul_tl, mul_tr, mul_br, MulOpposite.op_mul, smul_add, mul_smul]
      rw [smul_comm x.tl (MulOpposite.op z.br) y.tr, add_assoc]
    · exact mul_assoc _ _ _
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp

omit [SMulCommClass A Bᵐᵒᵖ M] in
@[simp] theorem eA_mul_eA : (eA : TriMat A B M) * eA = eA := by ext <;> simp [eA]
omit [SMulCommClass A Bᵐᵒᵖ M] in
@[simp] theorem eB_mul_eB : (eB : TriMat A B M) * eB = eB := by ext <;> simp [eB]
omit [SMulCommClass A Bᵐᵒᵖ M] in
@[simp] theorem eA_mul_eB : (eA : TriMat A B M) * eB = 0 := by ext <;> simp [eA, eB]
omit [SMulCommClass A Bᵐᵒᵖ M] in
@[simp] theorem eB_mul_eA : (eB : TriMat A B M) * eA = 0 := by ext <;> simp [eA, eB]
omit [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] in
@[simp] theorem eA_add_eB : (eA : TriMat A B M) + eB = 1 := by ext <;> simp [eA, eB]

omit [SMulCommClass A Bᵐᵒᵖ M] in
@[simp] theorem eA_mul_eA_proj (x : TriMat A B M) : eA * x * eA = ⟨x.tl, 0, 0⟩ := by
  ext <;> simp [eA]

omit [SMulCommClass A Bᵐᵒᵖ M] in
@[simp] theorem eA_mul_eB_proj (x : TriMat A B M) : eA * x * eB = ⟨0, x.tr, 0⟩ := by
  ext <;> simp [eA, eB]

omit [SMulCommClass A Bᵐᵒᵖ M] in
@[simp] theorem eB_mul_eB_proj (x : TriMat A B M) : eB * x * eB = ⟨0, 0, x.br⟩ := by
  ext <;> simp [eB]

omit [SMulCommClass A Bᵐᵒᵖ M] in
@[simp] theorem eB_mul_mul_eA (x : TriMat A B M) : eB * x * eA = 0 := by
  ext <;> simp [eA, eB]

omit [SMulCommClass A Bᵐᵒᵖ M] in
theorem decomp (x : TriMat A B M) : x = eA * x * eA + eA * x * eB + eB * x * eB := by
  ext <;> simp [eA, eB]

end RingStructure

section AlgebraStructure

variable {k : Type u} [CommRing k]
variable {A : Type uA} {B : Type uB} {M : Type uM}
variable [Ring A] [Ring B] [AddCommGroup M]
variable [Algebra k A] [Algebra k B] [Module k M]

instance : SMul k (TriMat A B M) :=
  ⟨fun c x => ⟨c • x.tl, c • x.tr, c • x.br⟩⟩

@[simp] theorem smul_tl (c : k) (x : TriMat A B M) : (c • x).tl = c • x.tl := rfl
@[simp] theorem smul_tr (c : k) (x : TriMat A B M) : (c • x).tr = c • x.tr := rfl
@[simp] theorem smul_br (c : k) (x : TriMat A B M) : (c • x).br = c • x.br := rfl

variable [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
variable [IsScalarTower k A M] [IsScalarTower k Bᵐᵒᵖ M]

instance : Algebra k (TriMat A B M) where
  algebraMap :=
    { toFun := fun c => ⟨algebraMap k A c, 0, algebraMap k B c⟩
      map_one' := by ext <;> simp
      map_mul' := fun c d => by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun c d => by ext <;> simp }
  commutes' c x := by
    ext
    · exact Algebra.commutes c x.tl
    · simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_tr, smul_zero,
        add_zero, zero_add]
      rw [algebraMap_smul A c x.tr]
      change c • x.tr = (algebraMap k Bᵐᵒᵖ c) • x.tr
      rw [algebraMap_smul Bᵐᵒᵖ c x.tr]
    · exact Algebra.commutes c x.br
  smul_def' c x := by
    ext
    · exact Algebra.smul_def c x.tl
    · simp only [smul_tr, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_tr, smul_zero,
        add_zero]
      exact (algebraMap_smul A c x.tr).symm
    · exact Algebra.smul_def c x.br

@[simp] theorem algebraMap_tl (c : k) :
    (algebraMap k (TriMat A B M) c).tl = algebraMap k A c := rfl
@[simp] theorem algebraMap_tr (c : k) :
    (algebraMap k (TriMat A B M) c).tr = 0 := rfl
@[simp] theorem algebraMap_br (c : k) :
    (algebraMap k (TriMat A B M) c).br = algebraMap k B c := rfl

/-- Diagonal algebra inclusion `A × B →ₐ[k] TriMat A B M`, `(a, b) ↦ ⟨a, 0, b⟩`. -/
def diagIncl : A × B →ₐ[k] TriMat A B M where
  toFun p := ⟨p.fst, 0, p.snd⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp
  commutes' _ := rfl

/-- Diagonal algebra projection `TriMat A B M →ₐ[k] A × B`, `⟨a, m, b⟩ ↦ (a, b)`. -/
def diagProj : TriMat A B M →ₐ[k] A × B where
  toFun x := (x.tl, x.br)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] theorem diagIncl_apply (p : A × B) :
    (diagIncl (k := k) (M := M) p) = ⟨p.fst, 0, p.snd⟩ := rfl

@[simp] theorem diagProj_apply (x : TriMat A B M) :
    (diagProj (k := k) x) = (x.tl, x.br) := rfl

theorem diagProj_comp_diagIncl :
    (diagProj (k := k) (A := A) (B := B) (M := M)).comp diagIncl = AlgHom.id k (A × B) := by
  ext p <;> rfl

/-- Top-left algebra projection `TriMat A B M →ₐ[k] A`. -/
def projA : TriMat A B M →ₐ[k] A := (AlgHom.fst k A B).comp diagProj

/-- Bottom-right algebra projection `TriMat A B M →ₐ[k] B`. -/
def projB : TriMat A B M →ₐ[k] B := (AlgHom.snd k A B).comp diagProj

@[simp] theorem projA_apply (x : TriMat A B M) : projA (k := k) x = x.tl := rfl
@[simp] theorem projB_apply (x : TriMat A B M) : projB (k := k) x = x.br := rfl

/-- Non-unital top-left corner inclusion `A →ₙₐ[k] TriMat A B M`, `a ↦ ⟨a, 0, 0⟩`. -/
def inclA : A →ₙₐ[k] TriMat A B M where
  toFun a := ⟨a, 0, 0⟩
  map_mul' _ _ := by ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Non-unital bottom-right corner inclusion `B →ₙₐ[k] TriMat A B M`, `b ↦ ⟨0, 0, b⟩`. -/
def inclB : B →ₙₐ[k] TriMat A B M where
  toFun b := ⟨0, 0, b⟩
  map_mul' _ _ := by ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp] theorem inclA_apply (a : A) : (inclA (k := k) (B := B) (M := M) a) = ⟨a, 0, 0⟩ := rfl
@[simp] theorem inclB_apply (b : B) : (inclB (k := k) (A := A) (M := M) b) = ⟨0, 0, b⟩ := rfl

/-- The square-zero off-diagonal ideal `[[0, M], [0, 0]]` inside `TriMat A B M`. -/
def offDiagIdeal : Submodule k (TriMat A B M) where
  carrier := {x | x.tl = 0 ∧ x.br = 0}
  add_mem' hx hy := ⟨by simp [hx.left, hy.left], by simp [hx.right, hy.right]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c x hx := ⟨by simp [hx.left], by simp [hx.right]⟩

theorem mem_offDiagIdeal {x : TriMat A B M} :
    x ∈ offDiagIdeal (k := k) ↔ x.tl = 0 ∧ x.br = 0 := Iff.rfl

theorem offDiagIdeal_mul_left {x : TriMat A B M} (y : TriMat A B M)
    (hx : x ∈ offDiagIdeal (k := k)) : y * x ∈ offDiagIdeal (k := k) :=
  ⟨by simp [hx.left], by simp [hx.right]⟩

theorem offDiagIdeal_mul_right {x : TriMat A B M} (y : TriMat A B M)
    (hx : x ∈ offDiagIdeal (k := k)) : x * y ∈ offDiagIdeal (k := k) :=
  ⟨by simp [hx.left], by simp [hx.right]⟩

theorem eA_mul_mem_offDiagIdeal_mul_eB {x : TriMat A B M}
    (hx : x ∈ offDiagIdeal (k := k)) : eA * x * eB = x := by
  ext <;> simp [eA, eB, hx.left, hx.right]

theorem offDiagIdeal_mul_eq_zero {x y : TriMat A B M}
    (hx : x ∈ offDiagIdeal (k := k)) (hy : y ∈ offDiagIdeal (k := k)) : x * y = 0 := by
  ext <;> simp [hx.left, hx.right, hy.left, hy.right]

end AlgebraStructure

section Functoriality

variable {k : Type u} [CommRing k]
variable {A : Type uA} {B : Type uB} {M : Type uM}
variable [Ring A] [Ring B] [AddCommGroup M]
variable [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
variable [Algebra k A] [Algebra k B] [Module k M]
variable [IsScalarTower k A M] [IsScalarTower k Bᵐᵒᵖ M]

variable {A' : Type*} {B' : Type*} {M' : Type*}
variable [Ring A'] [Ring B'] [AddCommGroup M']
variable [Module A' M'] [Module B'ᵐᵒᵖ M'] [SMulCommClass A' B'ᵐᵒᵖ M']
variable [Algebra k A'] [Algebra k B'] [Module k M']
variable [IsScalarTower k A' M'] [IsScalarTower k B'ᵐᵒᵖ M']

/-- Functoriality of `TriMat` for a morphism triple `(fA, fB, fM)`. -/
def map (fA : A →ₐ[k] A') (fB : B →ₐ[k] B') (fM : M →ₗ[k] M')
    (hleft : ∀ (a : A) (m : M), fM (a • m) = fA a • fM m)
    (hright : ∀ (b : B) (m : M),
      fM (MulOpposite.op b • m) = MulOpposite.op (fB b) • fM m) :
    TriMat A B M →ₐ[k] TriMat A' B' M' where
  toFun x := ⟨fA x.tl, fM x.tr, fB x.br⟩
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp only [mul_tr, map_add, hleft, hright]
    · simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  commutes' c := by ext <;> simp

@[simp] theorem map_apply (fA : A →ₐ[k] A') (fB : B →ₐ[k] B') (fM : M →ₗ[k] M')
    (hleft : ∀ a m, fM (a • m) = fA a • fM m)
    (hright : ∀ b m, fM (MulOpposite.op b • m) = MulOpposite.op (fB b) • fM m)
    (x : TriMat A B M) :
    map fA fB fM hleft hright x = ⟨fA x.tl, fM x.tr, fB x.br⟩ := rfl

theorem projA_comp_map (fA : A →ₐ[k] A') (fB : B →ₐ[k] B') (fM : M →ₗ[k] M')
    (hleft : ∀ a m, fM (a • m) = fA a • fM m)
    (hright : ∀ b m, fM (MulOpposite.op b • m) = MulOpposite.op (fB b) • fM m) :
    (projA (k := k)).comp (map fA fB fM hleft hright) = fA.comp projA := by
  ext x; rfl

theorem projB_comp_map (fA : A →ₐ[k] A') (fB : B →ₐ[k] B') (fM : M →ₗ[k] M')
    (hleft : ∀ a m, fM (a • m) = fA a • fM m)
    (hright : ∀ b m, fM (MulOpposite.op b • m) = MulOpposite.op (fB b) • fM m) :
    (projB (k := k)).comp (map fA fB fM hleft hright) = fB.comp projB := by
  ext x; rfl

end Functoriality

/-- `A × B ≃ₐ[k] TriMat A B PUnit.{1}` (trivial off-diagonal bimodule). -/
def prodEquivTriMatUnit (k : Type u) [CommRing k] (A : Type uA) (B : Type uB)
    [Ring A] [Ring B] [Algebra k A] [Algebra k B] :
    (A × B) ≃ₐ[k] TriMat A B PUnit.{1} where
  toFun p := ⟨p.fst, PUnit.unit, p.snd⟩
  invFun x := (x.tl, x.br)
  left_inv _ := rfl
  right_inv x := by cases x.tr; rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end TriMat

/-! ### Part 2: Self-Contained Hochschild Chain Complex & Homology -/

/-- Degree-`n` Hochschild chain module `R^{⊗ (n + 1)}` over `k`. -/
abbrev HHChain (k : Type u) (R : Type v) [CommRing k] [Ring R] [Algebra k R] (n : ℕ) :
    Type (max u v) :=
  PiTensorProduct k (fun _ : Fin (n + 1) => R)

section HochschildComplex

/-- Underlying tuple operation for the `i`-th Hochschild face map `d_i : C_{n+1}(R) → C_n(R)`. -/
def faceTuple (R : Type v) [Ring R] (n : ℕ) (i : Fin (n + 2)) (x : Fin (n + 2) → R) :
    Fin (n + 1) → R :=
  if i.val < n + 1 then
    fun j =>
      if j.val < i.val then x (Fin.castSucc j)
      else if j.val = i.val then x (Fin.castSucc j) * x j.succ
      else x j.succ
  else
    fun j =>
      if j.val = 0 then x (Fin.last (n + 1)) * x 0
      else x (Fin.castSucc j)

variable (k : Type u) (R : Type v) [CommRing k] [Ring R] [Algebra k R]

/-- Updating a single coordinate in `faceTuple` updates one output coordinate via a linear map. -/
theorem exists_faceTuple_update (n : ℕ) (i : Fin (n + 2)) (x : Fin (n + 2) → R)
    (p : Fin (n + 2)) [inst : DecidableEq (Fin (n + 2))] :
    ∃ (q : Fin (n + 1)) (L : R →ₗ[k] R),
      ∀ w : R, faceTuple R n i (Function.update x p w) =
        Function.update (faceTuple R n i x) q (L w) := by
  have hdec : inst = instDecidableEqFin (n + 2) := Subsingleton.elim _ _
  subst hdec
  by_cases hi : i.val < n + 1
  · by_cases hp1 : p.val < i.val
    · refine ⟨⟨p.val, by omega⟩, LinearMap.id, fun w => funext fun j => ?_⟩
      by_cases hjq : j = ⟨p.val, by omega⟩
      · subst hjq
        have hcast : (⟨p.val, by omega⟩ : Fin (n + 1)).castSucc = p := Fin.ext rfl
        simp only [faceTuple, hi, hp1, ↓reduceIte, Function.update_self, LinearMap.id_apply, hcast]
      · have hne1 : j.castSucc ≠ p := fun h => hjq (Fin.ext (by simpa using congrArg Fin.val h))
        rw [Function.update_of_ne hjq]
        simp only [faceTuple, hi, ↓reduceIte]
        by_cases hlt : j.val < i.val
        · simp only [hlt, ↓reduceIte, Function.update_of_ne hne1]
        · have hne2 : j.succ ≠ p := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          by_cases heq : j.val = i.val
          · simp only [heq, ↓reduceIte, Function.update_of_ne hne1, Function.update_of_ne hne2]
          · simp only [hlt, heq, ↓reduceIte, Function.update_of_ne hne2]
    · by_cases hp2 : p.val = i.val
      · let q : Fin (n + 1) := ⟨i.val, hi⟩
        refine ⟨q, LinearMap.mulRight k (x q.succ), fun w => funext fun j => ?_⟩
        by_cases hjq : j = q
        · subst hjq
          have hcast : q.castSucc = p := Fin.ext hp2.symm
          have hne : q.succ ≠ p := fun h => by
            have := congrArg Fin.val h; simp [q] at this; omega
          simp only [faceTuple, hi, q, lt_irrefl, ↓reduceIte, Function.update_self,
            LinearMap.mulRight_apply]
          change Function.update x p w q.castSucc * Function.update x p w q.succ = w * x q.succ
          rw [hcast, Function.update_self, Function.update_of_ne hne]
        · rw [Function.update_of_ne hjq]
          simp only [faceTuple, hi, ↓reduceIte]
          have hne1 : j.castSucc ≠ p := fun h => hjq (Fin.ext (by
            have := congrArg Fin.val h; simp [q] at *; omega))
          by_cases hlt : j.val < i.val
          · simp only [hlt, ↓reduceIte, Function.update_of_ne hne1]
          · by_cases heq : j.val = i.val
            · exact absurd (Fin.ext heq) hjq
            · have hne2 : j.succ ≠ p := fun h => by
                have := congrArg Fin.val h; simp at this; omega
              simp only [hlt, heq, ↓reduceIte, Function.update_of_ne hne2]
      · by_cases hp3 : p.val = i.val + 1
        · let q : Fin (n + 1) := ⟨i.val, hi⟩
          refine ⟨q, LinearMap.mulLeft k (x q.castSucc), fun w => funext fun j => ?_⟩
          by_cases hjq : j = q
          · subst hjq
            have hsucc : q.succ = p := Fin.ext hp3.symm
            have hne : q.castSucc ≠ p := fun h => by
              have := congrArg Fin.val h; simp [q] at this; omega
            simp only [faceTuple, hi, q, lt_irrefl, ↓reduceIte, Function.update_self,
              LinearMap.mulLeft_apply]
            change Function.update x p w q.castSucc * Function.update x p w q.succ =
              x q.castSucc * w
            rw [hsucc, Function.update_self, Function.update_of_ne hne]
          · rw [Function.update_of_ne hjq]
            simp only [faceTuple, hi, ↓reduceIte]
            by_cases hlt : j.val < i.val
            · have hne1 : j.castSucc ≠ p := fun h => by
                have := congrArg Fin.val h; simp at this; omega
              simp only [hlt, ↓reduceIte, Function.update_of_ne hne1]
            · by_cases heq : j.val = i.val
              · exact absurd (Fin.ext heq) hjq
              · have hne2 : j.succ ≠ p := fun h => by
                  have := congrArg Fin.val h; simp at this; omega
                simp only [hlt, heq, ↓reduceIte, Function.update_of_ne hne2]
        · let q : Fin (n + 1) := ⟨p.val - 1, by omega⟩
          refine ⟨q, LinearMap.id, fun w => funext fun j => ?_⟩
          by_cases hjq : j = q
          · subst hjq
            have h1 : ¬ (q.val < i.val) := by simp [q]; omega
            have h2 : q.val ≠ i.val := by simp [q]; omega
            have hsucc : q.succ = p := Fin.ext (by simp [q]; omega)
            simp only [faceTuple, hi, h1, h2, ↓reduceIte, Function.update_self, LinearMap.id_apply,
              hsucc]
          · rw [Function.update_of_ne hjq]
            simp only [faceTuple, hi, ↓reduceIte]
            have hne2 : j.succ ≠ p := fun h => hjq (Fin.ext (by
              have := congrArg Fin.val h; simp [q] at *; omega))
            by_cases hlt : j.val < i.val
            · have hne1 : j.castSucc ≠ p := fun h => by
                have := congrArg Fin.val h; simp at this; omega
              simp only [hlt, ↓reduceIte, Function.update_of_ne hne1]
            · by_cases heq : j.val = i.val
              · have hne1 : j.castSucc ≠ p := fun h => by
                  have := congrArg Fin.val h; simp at this; omega
                simp only [heq, ↓reduceIte, Function.update_of_ne hne1,
                  Function.update_of_ne hne2]
              · simp only [hlt, heq, ↓reduceIte, Function.update_of_ne hne2]
  · by_cases hp0 : p = 0
    · subst hp0
      refine ⟨0, LinearMap.mulLeft k (x (Fin.last (n + 1))), fun w => funext fun j => ?_⟩
      by_cases hj0 : j = 0
      · subst hj0
        have hne : Fin.last (n + 1) ≠ (0 : Fin (n + 2)) := fun h => by
          have := congrArg Fin.val h; simp at this
        simp only [faceTuple, hi, Fin.val_zero, ↓reduceIte, Function.update_self,
          LinearMap.mulLeft_apply, Function.update_of_ne hne]
      · have hjv : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        have hne : j.castSucc ≠ (0 : Fin (n + 2)) := fun h =>
          hjv (by simpa using congrArg Fin.val h)
        rw [Function.update_of_ne hj0]
        simp only [faceTuple, hi, hjv, ↓reduceIte, Function.update_of_ne hne]
    · by_cases hplast : p = Fin.last (n + 1)
      · subst hplast
        refine ⟨0, LinearMap.mulRight k (x 0), fun w => funext fun j => ?_⟩
        by_cases hj0 : j = 0
        · subst hj0
          have hne : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := fun h => by
            have := congrArg Fin.val h; simp at this
          simp only [faceTuple, hi, Fin.val_zero, ↓reduceIte, Function.update_self,
            LinearMap.mulRight_apply, Function.update_of_ne hne]
        · have hjv : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
          have hne : j.castSucc ≠ Fin.last (n + 1) := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          rw [Function.update_of_ne hj0]
          simp only [faceTuple, hi, hjv, ↓reduceIte, Function.update_of_ne hne]
      · let q : Fin (n + 1) := ⟨p.val, by
          have : p.val ≠ n + 1 := fun h => hplast (Fin.ext h)
          omega⟩
        refine ⟨q, LinearMap.id, fun w => funext fun j => ?_⟩
        by_cases hjq : j = q
        · subst hjq
          have hqv : q.val ≠ 0 := fun h => hp0 (Fin.ext h)
          have hcast : q.castSucc = p := Fin.ext rfl
          simp only [faceTuple, hi, hqv, ↓reduceIte, Function.update_self, LinearMap.id_apply,
            hcast]
        · rw [Function.update_of_ne hjq]
          simp only [faceTuple, hi, ↓reduceIte]
          by_cases hj0 : j.val = 0
          · have hne0 : (0 : Fin (n + 2)) ≠ p := fun h => hp0 h.symm
            have hnel : Fin.last (n + 1) ≠ p := fun h => hplast h.symm
            simp only [hj0, ↓reduceIte, Function.update_of_ne hne0, Function.update_of_ne hnel]
          · have hne1 : j.castSucc ≠ p := fun h =>
              hjq (Fin.ext (by simpa using congrArg Fin.val h))
            simp only [hj0, ↓reduceIte, Function.update_of_ne hne1]

/-- The `i`-th Hochschild face map `d_i : HHChain k R (n + 1) →ₗ[k] HHChain k R n`. -/
def faceMap (n : ℕ) (i : Fin (n + 2)) : HHChain k R (n + 1) →ₗ[k] HHChain k R n :=
  PiTensorProduct.lift
    { toFun := fun x => tprod k (faceTuple R n i x)
      map_update_add' := fun x p u v => by
        obtain ⟨q, L, hL⟩ := exists_faceTuple_update k R n i x p
        rw [hL, hL, hL, map_add, MultilinearMap.map_update_add]
      map_update_smul' := fun x p c u => by
        obtain ⟨q, L, hL⟩ := exists_faceTuple_update k R n i x p
        rw [hL, hL, map_smul, MultilinearMap.map_update_smul] }

@[simp] theorem faceMap_tprod (n : ℕ) (i : Fin (n + 2)) (x : Fin (n + 2) → R) :
    faceMap k R n i (tprod k x) = tprod k (faceTuple R n i x) := by
  simp [faceMap]

/-- Simplicial identity `d_i ∘ d_j = d_{j-1} ∘ d_i` for `i < j`. -/
theorem faceTuple_faceTuple (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 3))
    (hij : i.val < j.val) (x : Fin (n + 3) → R) :
    faceTuple R n i (faceTuple R (n + 1) j x) =
      faceTuple R n ⟨j.val - 1, by omega⟩ (faceTuple R (n + 1) i.castSucc x) := by
  funext r
  by_cases hj : j.val < n + 2
  · have hi1 : i.val < n + 1 := by omega
    have hi2 : i.val < n + 2 := by omega
    have hj1 : j.val - 1 < n + 1 := by omega
    simp only [faceTuple, Fin.val_castSucc, Fin.val_succ, hi1, hi2, hj, hj1, ↓reduceIte]
    by_cases hri : r.val < i.val
    · have h1 : r.val < j.val - 1 := by omega
      have h2 : r.val < j.val := by omega
      simp only [hri, h1, h2, ↓reduceIte]
    · by_cases hrieq : r.val = i.val
      · by_cases hjis : j.val = i.val + 1
        · have h1 : ¬ (r.val < j.val - 1) := by omega
          have h3 : r.val < j.val := by omega
          have h4 : ¬ (r.val + 1 < j.val) := by omega
          have h6 : ¬ (r.val + 1 < i.val) := by omega
          have h7 : r.val + 1 ≠ i.val := by omega
          simp only [hri, h1, h3, h4, h6, h7, ↓reduceIte]
          simp only [hrieq, hjis, Nat.add_sub_cancel, ↓reduceIte]
          rw [mul_assoc, Fin.succ_castSucc]
        · have h1 : r.val < j.val - 1 := by omega
          have h2 : r.val < j.val := by omega
          have h3 : r.val + 1 < j.val := by omega
          simp only [hri, h1, h2, h3, ↓reduceIte]
          simp only [hrieq, ↓reduceIte]
          congr 1
      · by_cases hrj : r.val < j.val - 1
        · have h1 : r.val + 1 < j.val := by omega
          simp only [hri, hrieq, hrj, h1, ↓reduceIte]
          exact congrArg x (Fin.ext (by simp))
        · by_cases hrjeq : r.val = j.val - 1
          · have h1 : ¬ (r.val + 1 < j.val) := by omega
            have h3 : ¬ (r.val + 1 < i.val) := by omega
            have h4 : r.val + 1 ≠ i.val := by omega
            have hjr : j.val - 1 + 1 = j.val := by omega
            simp only [hri, hrieq, hrj, h1, h3, h4, ↓reduceIte]
            simp only [hrjeq, hjr, ↓reduceIte, Fin.succ_castSucc]
          · have h1 : ¬ (r.val + 1 < j.val) := by omega
            have h2 : r.val + 1 ≠ j.val := by omega
            have h3 : ¬ (r.val + 1 < i.val) := by omega
            have h4 : r.val + 1 ≠ i.val := by omega
            simp only [hri, hrieq, hrj, hrjeq, h1, h2, h3, h4, ↓reduceIte]
  · have hjval : j.val = n + 2 := by omega
    have hj1 : ¬ (j.val - 1 < n + 1) := by omega
    have hi2 : i.val < n + 2 := by omega
    by_cases hi1 : i.val < n + 1
    · simp only [faceTuple, Fin.val_castSucc, Fin.val_succ, Fin.val_last, Fin.val_zero,
        hi1, hi2, hj, hj1, ↓reduceIte]
      by_cases hr0 : r.val = 0
      · by_cases hi0 : i.val = 0
        · have h1 : ¬ (r.val < i.val) := by omega
          have h3 : r.val + 1 ≠ 0 := by omega
          have h4 : ¬ (n + 1 < i.val) := by omega
          have h5 : n + 1 ≠ i.val := by omega
          have h6 : ¬ (0 < i.val) := by omega
          have h7 : (0 : ℕ) = i.val := by omega
          simp only [h1, h3, h4, h5, h6, ↓reduceIte]
          simp only [hr0, h7, ↓reduceIte]
          rw [mul_assoc]
          congr 1
          congr 1
          exact congrArg x (Fin.ext (by simp [hr0]))
        · have h1 : r.val < i.val := by omega
          have h2 : ¬ (n + 1 < i.val) := by omega
          have h3 : n + 1 ≠ i.val := by omega
          have h4 : 0 < i.val := by omega
          simp only [h1, h2, h3, h4, ↓reduceIte]
          simp only [hr0, ↓reduceIte]
          congr 1
      · by_cases hri : r.val < i.val
        · simp only [hr0, hri, ↓reduceIte]
        · by_cases hrieq : r.val = i.val
          · have h1 : r.val + 1 ≠ 0 := by omega
            simp only [hr0, hri, h1, ↓reduceIte]
            simp only [hrieq, ↓reduceIte]
            congr 1
          · have h1 : r.val + 1 ≠ 0 := by omega
            simp only [hr0, hri, hrieq, h1, ↓reduceIte]
            exact congrArg x (Fin.ext (by simp))
    · have hival : i.val = n + 1 := by omega
      simp only [faceTuple, Fin.val_castSucc, Fin.val_last, Fin.val_zero,
        hi1, hi2, hj, hj1, ↓reduceIte]
      by_cases hr0 : r.val = 0
      · have h1 : n + 1 ≠ 0 := by omega
        have h2 : ¬ (n + 1 < i.val) := by omega
        have h3 : n + 1 = i.val := by omega
        have h4 : 0 < i.val := by omega
        simp only [h1, h2, h4, ↓reduceIte]
        simp only [hr0, h3, ↓reduceIte]
        rw [mul_assoc]
        congr 1
      · have h1 : r.val < i.val := by omega
        simp only [hr0, h1, ↓reduceIte]

theorem faceMap_comp_faceMap (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 3))
    (hij : i.val < j.val) :
    (faceMap k R n i).comp (faceMap k R (n + 1) j) =
      (faceMap k R n ⟨j.val - 1, by omega⟩).comp (faceMap k R (n + 1) i.castSucc) := by
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, faceMap_tprod]
  rw [faceTuple_faceTuple R n i j hij x]

/-- The Hochschild boundary `b_n = ∑ i, (-1)^i • d_i : HHChain k R (n + 1) →ₗ[k] HHChain k R n`. -/
def hhBoundary (n : ℕ) : HHChain k R (n + 1) →ₗ[k] HHChain k R n :=
  ∑ i : Fin (n + 2), ((-1 : k) ^ (i : ℕ)) • faceMap k R n i

theorem hhBoundary_apply (n : ℕ) (x : HHChain k R (n + 1)) :
    hhBoundary k R n x = ∑ i : Fin (n + 2), ((-1 : k) ^ (i : ℕ)) • faceMap k R n i x := by
  simp [hhBoundary, LinearMap.sum_apply]

/-- `b_n ∘ b_{n+1} = 0` via the simplicial identities. -/
theorem hhBoundary_comp_hhBoundary (n : ℕ) :
    (hhBoundary k R n).comp (hhBoundary k R (n + 1)) = 0 := by
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, hhBoundary_apply, map_sum, map_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, ← Finset.sum_product']
  let S : Finset (Fin (n + 2) × Fin (n + 3)) := Finset.univ
  have hS : (Finset.univ : Finset (Fin (n + 2))) ×ˢ (Finset.univ : Finset (Fin (n + 3))) = S :=
    Finset.univ_product_univ
  rw [hS]
  let Slt := S.filter (fun p => p.fst.val < p.snd.val)
  let Sge := S.filter (fun p => ¬ p.fst.val < p.snd.val)
  have hsplit : ∑ p ∈ S, ((-1 : k) ^ (p.snd : ℕ) * (-1 : k) ^ (p.fst : ℕ)) •
      faceMap k R n p.fst (faceMap k R (n + 1) p.snd x) =
      (∑ p ∈ Slt, ((-1 : k) ^ (p.snd : ℕ) * (-1 : k) ^ (p.fst : ℕ)) •
        faceMap k R n p.fst (faceMap k R (n + 1) p.snd x)) +
      (∑ p ∈ Sge, ((-1 : k) ^ (p.snd : ℕ) * (-1 : k) ^ (p.fst : ℕ)) •
        faceMap k R n p.fst (faceMap k R (n + 1) p.snd x)) :=
    (Finset.sum_filter_add_sum_filter_not S (fun p => p.fst.val < p.snd.val) _).symm
  rw [hsplit]
  suffices hbij :
      ∑ p ∈ Slt, ((-1 : k) ^ (p.snd : ℕ) * (-1 : k) ^ (p.fst : ℕ)) •
        faceMap k R n p.fst (faceMap k R (n + 1) p.snd x) =
      -(∑ p ∈ Sge, ((-1 : k) ^ (p.snd : ℕ) * (-1 : k) ^ (p.fst : ℕ)) •
        faceMap k R n p.fst (faceMap k R (n + 1) p.snd x)) by
    rw [hbij, neg_add_cancel]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_bij
    (fun p hp => (⟨p.snd.val - 1, by
        have := (Finset.mem_filter.mp hp).right; omega⟩, p.fst.castSucc))
    ?_ ?_ ?_ ?_
  · intro p hp
    have hlt : p.fst.val < p.snd.val := (Finset.mem_filter.mp hp).right
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 : p₁.fst.val < p₁.snd.val := (Finset.mem_filter.mp hp₁).right
    have h2 : p₂.fst.val < p₂.snd.val := (Finset.mem_filter.mp hp₂).right
    have ha := congrArg (fun q => q.fst.val) heq
    have hb := congrArg (fun q => q.snd.val) heq
    simp at ha hb
    ext <;> omega
  · intro q hq
    have hge : ¬ q.fst.val < q.snd.val := (Finset.mem_filter.mp hq).right
    refine ⟨(⟨q.snd.val, by omega⟩, q.fst.succ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simp; omega⟩, ?_⟩
    ext <;> simp
  · intro p hp
    have hlt : p.fst.val < p.snd.val := (Finset.mem_filter.mp hp).right
    have hcomp := LinearMap.congr_fun (faceMap_comp_faceMap k R n p.fst p.snd hlt) x
    simp only [LinearMap.comp_apply] at hcomp
    rw [hcomp, ← neg_smul]
    congr 1
    have hp2 : p.snd.val = (p.snd.val - 1) + 1 := by omega
    have hpow : (-1 : k) ^ (p.snd : ℕ) = (-1 : k) ^ ((p.snd.val - 1) + 1) :=
      congrArg (fun t => (-1 : k) ^ t) hp2
    dsimp only
    simp only [Fin.val_castSucc]
    rw [hpow, pow_succ]
    ring

/-- Hochschild cycles in degree `n`: `⊤` in degree `0`, `ker (hhBoundary n)` in degree `n + 1`. -/
def hhCycles : (n : ℕ) → Submodule k (HHChain k R n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (hhBoundary k R n)

/-- Hochschild boundaries in degree `n`: `range (hhBoundary n)`. -/
def hhBoundaries (n : ℕ) : Submodule k (HHChain k R n) :=
  LinearMap.range (hhBoundary k R n)

theorem hhBoundaries_le_hhCycles (n : ℕ) : hhBoundaries k R n ≤ hhCycles k R n := by
  cases n with
  | zero => exact le_top
  | succ m =>
    rintro _ ⟨x, rfl⟩
    change hhBoundary k R m (hhBoundary k R (m + 1) x) = 0
    have h := LinearMap.congr_fun (hhBoundary_comp_hhBoundary k R m) x
    simpa using h

/-- Hochschild boundaries viewed as a submodule of Hochschild cycles. -/
def hhBoundariesInCycles (n : ℕ) : Submodule k (hhCycles k R n) :=
  (hhBoundaries k R n).comap (hhCycles k R n).subtype

/-- Degree-`n` Hochschild homology `HH_n(R) = Z_n(R) / B_n(R)`. -/
abbrev HH (n : ℕ) : Type (max u v) :=
  hhCycles k R n ⧸ hhBoundariesInCycles k R n

end HochschildComplex

section ChainMapsAndHomotopy

variable {k : Type u} [CommRing k]
variable {R : Type v} {S : Type w} {U : Type*}
variable [Ring R] [Algebra k R] [Ring S] [Algebra k S] [Ring U] [Algebra k U]

/-- A chain map between Hochschild chain complexes over `k`. -/
structure HHChainMap (k : Type u) (R : Type v) (S : Type w)
    [CommRing k] [Ring R] [Algebra k R] [Ring S] [Algebra k S] where
  /-- Degree-`n` component map. -/
  f : ∀ n : ℕ, HHChain k R n →ₗ[k] HHChain k S n
  /-- Commutation with Hochschild boundary. -/
  comm : ∀ n : ℕ, (hhBoundary k S n).comp (f (n + 1)) = (f n).comp (hhBoundary k R n)

@[ext] theorem HHChainMap.ext {φ ψ : HHChainMap k R S} (h : ∀ n, φ.f n = ψ.f n) : φ = ψ := by
  cases φ; cases ψ
  congr 1
  exact funext h

/-- Identity Hochschild chain map. -/
def HHChainMap.id (k : Type u) (R : Type v) [CommRing k] [Ring R] [Algebra k R] :
    HHChainMap k R R where
  f _ := LinearMap.id
  comm _ := rfl

/-- Composition of Hochschild chain maps. -/
def HHChainMap.comp (g : HHChainMap k S U) (f : HHChainMap k R S) : HHChainMap k R U where
  f n := (g.f n).comp (f.f n)
  comm n := by
    rw [← LinearMap.comp_assoc, g.comm n, LinearMap.comp_assoc, f.comm n, ← LinearMap.comp_assoc]

/-- Sum of two Hochschild chain maps. -/
def HHChainMap.add (f g : HHChainMap k R S) : HHChainMap k R S where
  f n := f.f n + g.f n
  comm n := by
    apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
    have hf := LinearMap.congr_fun (f.comm n) x
    have hg := LinearMap.congr_fun (g.comm n) x
    simp only [LinearMap.comp_apply] at hf hg
    rw [hf, hg]

/-- A Hochschild chain map preserves cycles. -/
def hhCyclesMap (φ : HHChainMap k R S) (n : ℕ) :
    hhCycles k R n →ₗ[k] hhCycles k S n :=
  LinearMap.codRestrict (hhCycles k S n) ((φ.f n).comp (hhCycles k R n).subtype) fun z => by
    cases n with
    | zero => trivial
    | succ m =>
      change hhBoundary k S m (φ.f (m + 1) z.val) = 0
      have h := LinearMap.congr_fun (φ.comm m) z.val
      simp only [LinearMap.comp_apply] at h
      rw [h]
      have hz : hhBoundary k R m z.val = 0 := z.property
      rw [hz, map_zero]

/-- Induced map on degree-`n` Hochschild homology from a chain map. -/
def hhHomologyOfChainMap (φ : HHChainMap k R S) (n : ℕ) : HH k R n →ₗ[k] HH k S n :=
  Submodule.mapQ (hhBoundariesInCycles k R n) (hhBoundariesInCycles k S n) (hhCyclesMap φ n)
    (by
      rintro z ⟨x, hx⟩
      change φ.f n z.val ∈ hhBoundaries k S n
      refine ⟨φ.f (n + 1) x, ?_⟩
      have h := LinearMap.congr_fun (φ.comm n) x
      simp only [LinearMap.comp_apply] at h
      rw [h]
      exact congrArg (φ.f n) hx)

@[simp] theorem hhHomologyOfChainMap_mk (φ : HHChainMap k R S) (n : ℕ) (z : hhCycles k R n) :
    hhHomologyOfChainMap φ n (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (hhCyclesMap φ n z) := rfl

theorem hhHomologyOfChainMap_id (n : ℕ) :
    hhHomologyOfChainMap (HHChainMap.id k R) n = LinearMap.id := by
  ext z; rfl

theorem hhHomologyOfChainMap_comp (ψ : HHChainMap k S U) (φ : HHChainMap k R S) (n : ℕ) :
    hhHomologyOfChainMap (ψ.comp φ) n =
      (hhHomologyOfChainMap ψ n).comp (hhHomologyOfChainMap φ n) := by
  ext z; rfl

theorem hhHomologyOfChainMap_add (φ ψ : HHChainMap k R S) (n : ℕ) :
    hhHomologyOfChainMap (φ.add ψ) n =
      hhHomologyOfChainMap φ n + hhHomologyOfChainMap ψ n := by
  ext z
  change Submodule.Quotient.mk (hhCyclesMap (φ.add ψ) n z) =
    Submodule.Quotient.mk (hhCyclesMap φ n z) + Submodule.Quotient.mk (hhCyclesMap ψ n z)
  rw [← Submodule.Quotient.mk_add]
  rfl

/-- Chain-homotopic Hochschild chain maps induce the same map on `HH k _ n`. -/
theorem hhHomologyOfChainMap_eq_of_homotopy (φ ψ : HHChainMap k R S)
    (h : ∀ n : ℕ, HHChain k R n →ₗ[k] HHChain k S (n + 1))
    (hzero : (hhBoundary k S 0).comp (h 0) = φ.f 0 - ψ.f 0)
    (hsucc : ∀ n : ℕ,
      (hhBoundary k S (n + 1)).comp (h (n + 1)) + (h n).comp (hhBoundary k R n) =
        φ.f (n + 1) - ψ.f (n + 1))
    (n : ℕ) :
    hhHomologyOfChainMap φ n = hhHomologyOfChainMap ψ n := by
  ext z
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, hhHomologyOfChainMap_mk,
    Submodule.Quotient.eq]
  change (φ.f n z.val - ψ.f n z.val) ∈ hhBoundaries k S n
  cases n with
  | zero =>
    refine ⟨h 0 z.val, ?_⟩
    have h0 := LinearMap.congr_fun hzero z.val
    simpa [LinearMap.comp_apply, LinearMap.sub_apply] using h0
  | succ m =>
    refine ⟨h (m + 1) z.val, ?_⟩
    have hm := LinearMap.congr_fun (hsucc m) z.val
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply] at hm
    have hz : hhBoundary k R m z.val = 0 := z.property
    rw [hz, map_zero, add_zero] at hm
    exact hm

/-- Hochschild chain map induced by a non-unital `k`-algebra homomorphism `f : R →ₙₐ[k] S`. -/
def hhMapNonUnital (f : R →ₙₐ[k] S) (n : ℕ) : HHChain k R n →ₗ[k] HHChain k S n :=
  PiTensorProduct.map (fun _ => f.toLinearMap)

@[simp] theorem hhMapNonUnital_tprod (f : R →ₙₐ[k] S) (n : ℕ) (x : Fin (n + 1) → R) :
    hhMapNonUnital f n (tprod k x) = tprod k (fun i => f (x i)) := by
  simp [hhMapNonUnital]

theorem faceMap_comp_hhMapNonUnital (f : R →ₙₐ[k] S) (n : ℕ) (i : Fin (n + 2)) :
    (faceMap k S n i).comp (hhMapNonUnital f (n + 1)) =
      (hhMapNonUnital f n).comp (faceMap k R n i) := by
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, hhMapNonUnital_tprod,
    faceMap_tprod]
  congr 1
  funext j
  by_cases hi : i.val < n + 1
  · simp only [faceTuple, hi, ↓reduceIte]
    by_cases hlt : j.val < i.val
    · simp only [hlt, ↓reduceIte]
    · by_cases heq : j.val = i.val
      · simp only [hlt, ↓reduceIte]
        simp only [heq, ↓reduceIte, map_mul]
      · simp only [hlt, heq, ↓reduceIte]
  · simp only [faceTuple, hi, ↓reduceIte]
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceIte, map_mul]
    · simp only [hj0, ↓reduceIte]

/-- `HHChainMap` induced by a non-unital `k`-algebra homomorphism `f : R →ₙₐ[k] S`. -/
def hhChainMapNonUnital (f : R →ₙₐ[k] S) : HHChainMap k R S where
  f := hhMapNonUnital f
  comm n := by
    apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, hhBoundary_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have h := LinearMap.congr_fun (faceMap_comp_hhMapNonUnital f n i) x
    simpa [LinearMap.comp_apply] using h

/-- Induced map on `HH k _ n` from a non-unital `k`-algebra homomorphism `f : R →ₙₐ[k] S`. -/
def hhHomologyMapNonUnital (f : R →ₙₐ[k] S) (n : ℕ) : HH k R n →ₗ[k] HH k S n :=
  hhHomologyOfChainMap (hhChainMapNonUnital f) n

/-- Hochschild chain map induced by a unital `k`-algebra homomorphism `f : R →ₐ[k] S`. -/
def hhMap (f : R →ₐ[k] S) (n : ℕ) : HHChain k R n →ₗ[k] HHChain k S n :=
  hhMapNonUnital f.toNonUnitalAlgHom n

@[simp] theorem hhMap_tprod (f : R →ₐ[k] S) (n : ℕ) (x : Fin (n + 1) → R) :
    hhMap f n (tprod k x) = tprod k (fun i => f (x i)) :=
  hhMapNonUnital_tprod f.toNonUnitalAlgHom n x

/-- `HHChainMap` induced by a unital `k`-algebra homomorphism `f : R →ₐ[k] S`. -/
def hhChainMap (f : R →ₐ[k] S) : HHChainMap k R S :=
  hhChainMapNonUnital f.toNonUnitalAlgHom

/-- Functorial map on Hochschild homology induced by `f : R →ₐ[k] S`. -/
def hhHomologyMap (f : R →ₐ[k] S) (n : ℕ) : HH k R n →ₗ[k] HH k S n :=
  hhHomologyOfChainMap (hhChainMap f) n

theorem hhMap_id (n : ℕ) : hhMap (AlgHom.id k R) n = LinearMap.id := by
  apply PiTensorProduct.ext
  ext x
  simp [hhMap]

theorem hhMap_comp (g : S →ₐ[k] U) (f : R →ₐ[k] S) (n : ℕ) :
    hhMap (g.comp f) n = (hhMap g n).comp (hhMap f n) := by
  apply PiTensorProduct.ext
  ext x
  simp [hhMap]

theorem hhMapNonUnital_zero (n : ℕ) :
    hhMapNonUnital (0 : R →ₙₐ[k] S) n = 0 := by
  apply PiTensorProduct.ext; ext x
  simp only [LinearMap.compMultilinearMap_apply, hhMapNonUnital_tprod, LinearMap.zero_apply]
  exact MultilinearMap.map_coord_zero (tprod k) 0 rfl

theorem hhHomologyMapNonUnital_zero (n : ℕ) :
    hhHomologyMapNonUnital (0 : R →ₙₐ[k] S) n = 0 := by
  ext z
  change Submodule.Quotient.mk (hhCyclesMap (hhChainMapNonUnital (0 : R →ₙₐ[k] S)) n z) = 0
  have hz : hhCyclesMap (hhChainMapNonUnital (0 : R →ₙₐ[k] S)) n z = 0 := by
    apply Subtype.ext
    change hhMapNonUnital (0 : R →ₙₐ[k] S) n z.val = 0
    rw [hhMapNonUnital_zero]; rfl
  rw [hz, Submodule.Quotient.mk_zero]

theorem hhHomologyMap_id (n : ℕ) : hhHomologyMap (AlgHom.id k R) n = LinearMap.id := by
  have h : hhChainMap (AlgHom.id k R) = HHChainMap.id k R :=
    HHChainMap.ext (hhMap_id (k := k) (R := R))
  rw [hhHomologyMap, h, hhHomologyOfChainMap_id]

theorem hhHomologyMap_comp (g : S →ₐ[k] U) (f : R →ₐ[k] S) (n : ℕ) :
    hhHomologyMap (g.comp f) n = (hhHomologyMap g n).comp (hhHomologyMap f n) := by
  have h : hhChainMap (g.comp f) = (hhChainMap g).comp (hhChainMap f) :=
    HHChainMap.ext (hhMap_comp g f)
  rw [hhHomologyMap, h, hhHomologyOfChainMap_comp]; rfl

theorem hhHomologyMapNonUnital_comp (g : S →ₙₐ[k] U) (f : R →ₙₐ[k] S) (n : ℕ) :
    hhHomologyMapNonUnital (g.comp f) n =
      (hhHomologyMapNonUnital g n).comp (hhHomologyMapNonUnital f n) := by
  have h : hhChainMapNonUnital (g.comp f) =
      (hhChainMapNonUnital g).comp (hhChainMapNonUnital f) :=
    HHChainMap.ext fun m => by
      apply PiTensorProduct.ext; ext x
      simp [HHChainMap.comp, hhChainMapNonUnital, hhMapNonUnital]
  rw [hhHomologyMapNonUnital, h, hhHomologyOfChainMap_comp]; rfl

/-- Hochschild homology equivalence induced by a `k`-algebra isomorphism `e : R ≃ₐ[k] S`. -/
def hhHomologyEquiv (e : R ≃ₐ[k] S) (n : ℕ) : HH k R n ≃ₗ[k] HH k S n :=
  LinearEquiv.ofLinearMap (hhHomologyMap e.toAlgHom n) (hhHomologyMap e.symm.toAlgHom n)
    (by rw [← hhHomologyMap_comp, AlgEquiv.comp_symm, hhHomologyMap_id])
    (by rw [← hhHomologyMap_comp, AlgEquiv.symm_comp, hhHomologyMap_id])

@[simp] theorem hhHomologyEquiv_apply (e : R ≃ₐ[k] S) (n : ℕ) (x : HH k R n) :
    hhHomologyEquiv e n x = hhHomologyMap e.toAlgHom n x := rfl

@[simp] theorem hhHomologyEquiv_symm_apply (e : R ≃ₐ[k] S) (n : ℕ) (x : HH k S n) :
    (hhHomologyEquiv e n).symm x = hhHomologyMap e.symm.toAlgHom n x := rfl

end ChainMapsAndHomotopy

/-! ### Part 3: Sector Decomposition & Cyclic Jump Combinatorics -/

/-- The three Peirce sectors `eA · eA`, `eA · eB`, `eB · eB` of `TriMat A B M`. -/
inductive Sector : Type
  | aa
  | ab
  | bb
  deriving DecidableEq

namespace Sector

instance : Fintype Sector where
  elems := {.aa, .ab, .bb}
  complete c := by cases c <;> simp

/-- Left corner idempotent of a sector (`false` = `eA`, `true` = `eB`). -/
def leftIdem : Sector → Bool
  | .aa => false
  | .ab => false
  | .bb => true

/-- Right corner idempotent of a sector (`false` = `eA`, `true` = `eB`). -/
def rightIdem : Sector → Bool
  | .aa => false
  | .ab => true
  | .bb => true

/-- Product of two composable sectors (`c₁.rightIdem = c₂.leftIdem`). -/
def merge : Sector → Sector → Sector
  | .aa, .aa => .aa
  | .aa, .ab => .ab
  | .ab, .bb => .ab
  | .bb, .bb => .bb
  | _, _ => .aa

@[simp] theorem merge_leftIdem {c₁ c₂ : Sector} (h : c₁.rightIdem = c₂.leftIdem) :
    (merge c₁ c₂).leftIdem = c₁.leftIdem := by
  cases c₁ <;> cases c₂ <;> simp_all [leftIdem, rightIdem, merge]

@[simp] theorem merge_rightIdem {c₁ c₂ : Sector} (h : c₁.rightIdem = c₂.leftIdem) :
    (merge c₁ c₂).rightIdem = c₂.rightIdem := by
  cases c₁ <;> cases c₂ <;> simp_all [leftIdem, rightIdem, merge]

theorem merge_eq_aa_iff {c₁ c₂ : Sector} (h : c₁.rightIdem = c₂.leftIdem) :
    merge c₁ c₂ = .aa ↔ c₁ = .aa ∧ c₂ = .aa := by
  cases c₁ <;> cases c₂ <;> simp_all [leftIdem, rightIdem, merge]

theorem merge_eq_bb_iff {c₁ c₂ : Sector} (h : c₁.rightIdem = c₂.leftIdem) :
    merge c₁ c₂ = .bb ↔ c₁ = .bb ∧ c₂ = .bb := by
  cases c₁ <;> cases c₂ <;> simp_all [leftIdem, rightIdem, merge]

theorem merge_eq_ab_iff {c₁ c₂ : Sector} (h : c₁.rightIdem = c₂.leftIdem) :
    merge c₁ c₂ = .ab ↔ c₁ = .ab ∨ c₂ = .ab := by
  cases c₁ <;> cases c₂ <;> simp_all [leftIdem, rightIdem, merge]

theorem eq_bb_of_leftIdem_true {c : Sector} (h : c.leftIdem = true) : c = .bb := by
  cases c <;> simp_all [leftIdem]

theorem rightIdem_true_of_ne_aa {c : Sector} (h : c ≠ .aa) : c.rightIdem = true := by
  cases c <;> simp_all [rightIdem]

section Projection

variable {k : Type u} [CommRing k]
variable {A : Type uA} {B : Type uB} {M : Type uM}
variable [Ring A] [Ring B] [AddCommGroup M]
variable [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
variable [Algebra k A] [Algebra k B] [Module k M]
variable [IsScalarTower k A M] [IsScalarTower k Bᵐᵒᵖ M]

/-- The `k`-linear Pierce projection of `TriMat A B M` onto a sector. -/
def proj (c : Sector) : TriMat A B M →ₗ[k] TriMat A B M where
  toFun x := match c with
    | .aa => ⟨x.tl, 0, 0⟩
    | .ab => ⟨0, x.tr, 0⟩
    | .bb => ⟨0, 0, x.br⟩
  map_add' x y := by cases c <;> ext <;> simp
  map_smul' r x := by cases c <;> ext <;> simp

@[simp] theorem proj_aa (x : TriMat A B M) :
    proj (k := k) .aa x = ⟨x.tl, 0, 0⟩ := rfl
@[simp] theorem proj_ab (x : TriMat A B M) :
    proj (k := k) .ab x = ⟨0, x.tr, 0⟩ := rfl
@[simp] theorem proj_bb (x : TriMat A B M) :
    proj (k := k) .bb x = ⟨0, 0, x.br⟩ := rfl

theorem sum_proj (x : TriMat A B M) : ∑ c : Sector, proj (k := k) c x = x := by
  have h : (Finset.univ : Finset Sector) = {.aa, .ab, .bb} := rfl
  rw [h]
  ext <;> simp [proj]

theorem proj_proj (c₁ c₂ : Sector) (x : TriMat A B M) :
    proj (k := k) c₁ (proj (k := k) c₂ x) = if c₁ = c₂ then proj (k := k) c₁ x else 0 := by
  cases c₁ <;> cases c₂ <;> ext <;> simp

theorem proj_mul_eB {c : Sector} (hc : c.rightIdem = true) (x : TriMat A B M) :
    proj (k := k) c x * TriMat.eB = proj (k := k) c x := by
  cases c
  · exact absurd hc (by decide)
  · ext <;> simp [TriMat.eB]
  · ext <;> simp [TriMat.eB]

theorem eB_mul_proj {c : Sector} (hc : c.leftIdem = false) (x : TriMat A B M) :
    TriMat.eB * proj (k := k) c x = 0 := by
  cases c
  · ext <;> simp [TriMat.eB]
  · ext <;> simp [TriMat.eB]
  · exact absurd hc (by decide)

theorem proj_mul_proj_eq_zero {c₁ c₂ : Sector} (h : c₁.rightIdem ≠ c₂.leftIdem)
    (x y : TriMat A B M) :
    proj (k := k) c₁ x * proj (k := k) c₂ y = 0 := by
  cases c₁ <;> cases c₂
  · exact absurd rfl h
  · exact absurd rfl h
  · ext <;> simp
  · ext <;> simp
  · ext <;> simp
  · exact absurd rfl h
  · ext <;> simp
  · ext <;> simp
  · exact absurd rfl h

theorem proj_mul_proj_mem {c₁ c₂ c' : Sector} (h : c₁.rightIdem = c₂.leftIdem)
    (x y : TriMat A B M) :
    proj (k := k) c' (proj (k := k) c₁ x * proj (k := k) c₂ y) =
      if c' = merge c₁ c₂ then proj (k := k) c₁ x * proj (k := k) c₂ y else 0 := by
  cases c₁ <;> cases c₂
  · cases c' <;> (ext <;> simp [merge])
  · cases c' <;> (ext <;> simp [merge])
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · cases c' <;> (ext <;> simp [merge])
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · cases c' <;> (ext <;> simp [merge])

end Projection

end Sector

/-- Cyclic successor on `Fin (n + 1)`. -/
def nextFin {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨(i.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

theorem nextFin_lt {n : ℕ} {i : Fin (n + 1)} (hi : i.val < n) :
    (nextFin i).val = i.val + 1 := by
  simp [nextFin, Nat.mod_eq_of_lt (by omega : i.val + 1 < n + 1)]

theorem nextFin_last (n : ℕ) : nextFin (Fin.last n) = 0 := by
  ext
  simp [nextFin]

/-- An index `i` is an `(eB, eA)` cyclic jump of `w` if `w i` ends at `eB` and `w (nextFin i)`
starts at `eA`. -/
def isJump {n : ℕ} (w : Fin (n + 1) → Sector) (i : Fin (n + 1)) : Prop :=
  (w i).rightIdem = true ∧ (w (nextFin i)).leftIdem = false

instance {n : ℕ} (w : Fin (n + 1) → Sector) (i : Fin (n + 1)) : Decidable (isJump w i) := by
  unfold isJump; infer_instance

/-- A sector word is pure if all entries are `.aa` or all entries are `.bb`. -/
def IsPure {n : ℕ} (w : Fin (n + 1) → Sector) : Prop :=
  (∀ i, w i = .aa) ∨ (∀ i, w i = .bb)

instance {n : ℕ} (w : Fin (n + 1) → Sector) : Decidable (IsPure w) := by
  unfold IsPure; infer_instance

/-- Every non-pure sector word has at least one `(eB, eA)` cyclic jump. -/
theorem exists_isJump_of_not_isPure {n : ℕ} {w : Fin (n + 1) → Sector} (hnp : ¬ IsPure w) :
    ∃ i : Fin (n + 1), isJump w i := by
  by_contra hnone
  push Not at hnone
  have hnot_aa : ¬ ∀ i, w i = .aa := fun h => hnp (Or.inl h)
  push Not at hnot_aa
  obtain ⟨i₀, hi₀⟩ := hnot_aa
  have hstep : ∀ i : Fin (n + 1), (w i).rightIdem = true → w (nextFin i) = .bb := by
    intro i hi
    have hno := hnone i
    unfold isJump at hno
    have hleft : (w (nextFin i)).leftIdem = true := by
      cases h : (w (nextFin i)).leftIdem
      · exact absurd ⟨hi, h⟩ hno
      · rfl
    exact Sector.eq_bb_of_leftIdem_true hleft
  have hwalk : ∀ d : ℕ, 1 ≤ d →
      w ⟨(i₀.val + d) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ = .bb := by
    intro d hd
    induction d with
    | zero => omega
    | succ d ih =>
      by_cases hd0 : d = 0
      · subst hd0
        exact hstep i₀ (Sector.rightIdem_true_of_ne_aa hi₀)
      · have hprev := ih (by omega)
        have hright : (w ⟨(i₀.val + d) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩).rightIdem =
            true := by rw [hprev]; rfl
        have hnext := hstep ⟨(i₀.val + d) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ hright
        have heq : nextFin ⟨(i₀.val + d) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ =
            ⟨(i₀.val + (d + 1)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
          ext
          simp only [nextFin, Nat.mod_add_mod, ← Nat.add_assoc]
        rwa [heq] at hnext
  apply hnp
  refine Or.inr fun j => ?_
  let d := n + 1 + j.val - i₀.val
  have hd1 : 1 ≤ d := by omega
  have hmod : (i₀.val + d) % (n + 1) = j.val := by
    have hsum : i₀.val + d = n + 1 + j.val := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
  have hw := hwalk d hd1
  have hfin : (⟨(i₀.val + d) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) = j :=
    Fin.ext hmod
  rwa [hfin] at hw

/-- The smallest `(eB, eA)` cyclic jump of a sector word with at least one jump. -/
def firstJump {n : ℕ} (w : Fin (n + 1) → Sector) (h : ∃ i, isJump w i) : Fin (n + 1) :=
  Finset.min' (Finset.univ.filter (isJump w)) (by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)

theorem firstJump_isJump {n : ℕ} {w : Fin (n + 1) → Sector} (h : ∃ i, isJump w i) :
    isJump w (firstJump w h) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ _)).right

theorem firstJump_le {n : ℕ} {w : Fin (n + 1) → Sector} (h : ∃ i, isJump w i)
    {i : Fin (n + 1)} (hi : isJump w i) :
    firstJump w h ≤ i :=
  Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

theorem firstJump_eq_of {n : ℕ} {w : Fin (n + 1) → Sector} (h : ∃ i, isJump w i)
    (m : Fin (n + 1)) (hm : isJump w m) (hmin : ∀ i, isJump w i → m ≤ i) :
    firstJump w h = m :=
  le_antisymm (firstJump_le h hm) (hmin (firstJump w h) (firstJump_isJump h))

/-- Merged sector word obtained by applying the `j`-th face map to `w : Fin (n + 2) → Sector`. -/
def mergeWord {n : ℕ} (w : Fin (n + 2) → Sector) (j : Fin (n + 2)) : Fin (n + 1) → Sector :=
  if j.val < n + 1 then
    fun r =>
      if r.val < j.val then w (Fin.castSucc r)
      else if r.val = j.val then Sector.merge (w (Fin.castSucc r)) (w r.succ)
      else w r.succ
  else
    fun r =>
      if r.val = 0 then Sector.merge (w (Fin.last (n + 1))) (w 0)
      else w (Fin.castSucc r)

theorem mergeWord_leftIdem_eq {n : ℕ} (w : Fin (n + 2) → Sector) (j : Fin (n + 2))
    (hmatch : (w j).rightIdem = (w (nextFin j)).leftIdem) (r : Fin (n + 1)) :
    (mergeWord w j r).leftIdem =
      if j.val < n + 1 then
        if r.val ≤ j.val then (w (Fin.castSucc r)).leftIdem else (w r.succ).leftIdem
      else
        if r.val = 0 then (w (Fin.last (n + 1))).leftIdem else (w (Fin.castSucc r)).leftIdem := by
  by_cases hj : j.val < n + 1
  · simp only [mergeWord, hj, ↓reduceIte]
    by_cases hlt : r.val < j.val
    · have hle : r.val ≤ j.val := le_of_lt hlt
      simp only [hlt, hle, ↓reduceIte]
    · by_cases heq : r.val = j.val
      · have hle : r.val ≤ j.val := le_of_eq heq
        have hcast : Fin.castSucc r = j := Fin.ext heq
        have hsucc : r.succ = nextFin j := by ext; simp [nextFin_lt hj, heq]
        simp only [hlt, hle, ↓reduceIte]
        simp only [heq, ↓reduceIte]
        exact Sector.merge_leftIdem (by rwa [hcast, hsucc])
      · have hle : ¬ r.val ≤ j.val := by omega
        simp only [hlt, heq, hle, ↓reduceIte]
  · have hjlast : j = Fin.last (n + 1) := Fin.ext (by simp; omega)
    have hnext : nextFin j = 0 := by rw [hjlast, nextFin_last]
    simp only [mergeWord, hj, ↓reduceIte]
    by_cases hr0 : r.val = 0
    · simp only [hr0, ↓reduceIte]
      exact Sector.merge_leftIdem (by rwa [← hjlast, ← hnext])
    · simp only [hr0, ↓reduceIte]

theorem mergeWord_rightIdem_eq {n : ℕ} (w : Fin (n + 2) → Sector) (j : Fin (n + 2))
    (hmatch : (w j).rightIdem = (w (nextFin j)).leftIdem) (r : Fin (n + 1)) :
    (mergeWord w j r).rightIdem =
      if j.val < n + 1 then
        if r.val < j.val then (w (Fin.castSucc r)).rightIdem else (w r.succ).rightIdem
      else
        (w (Fin.castSucc r)).rightIdem := by
  by_cases hj : j.val < n + 1
  · simp only [mergeWord, hj, ↓reduceIte]
    by_cases hlt : r.val < j.val
    · simp only [hlt, ↓reduceIte]
    · by_cases heq : r.val = j.val
      · have hcast : Fin.castSucc r = j := Fin.ext heq
        have hsucc : r.succ = nextFin j := by ext; simp [nextFin_lt hj, heq]
        simp only [hlt, ↓reduceIte]
        simp only [heq, ↓reduceIte]
        exact Sector.merge_rightIdem (by rwa [hcast, hsucc])
      · simp only [hlt, heq, ↓reduceIte]
  · have hjlast : j = Fin.last (n + 1) := Fin.ext (by simp; omega)
    have hnext : nextFin j = 0 := by rw [hjlast, nextFin_last]
    simp only [mergeWord, hj, ↓reduceIte]
    by_cases hr0 : r.val = 0
    · have hr : r = 0 := Fin.ext hr0
      subst hr
      simp only [Fin.val_zero, ↓reduceIte]
      exact Sector.merge_rightIdem (by rwa [← hjlast, ← hnext])
    · simp only [hr0, ↓reduceIte]

/-- Key jump tracking: `isJump (mergeWord w j) r` corresponds to `isJump w` skipping `j`. -/
theorem isJump_mergeWord_iff {n : ℕ} (w : Fin (n + 2) → Sector) (j : Fin (n + 2))
    (hmatch : (w j).rightIdem = (w (nextFin j)).leftIdem) (r : Fin (n + 1)) :
    isJump (mergeWord w j) r ↔
      if r.val < j.val then isJump w (Fin.castSucc r)
      else isJump w r.succ := by
  unfold isJump
  rw [mergeWord_rightIdem_eq w j hmatch r, mergeWord_leftIdem_eq w j hmatch (nextFin r)]
  by_cases hj : j.val < n + 1
  · simp only [hj, ↓reduceIte]
    by_cases hlt : r.val < j.val
    · have hrlt : r.val < n := by omega
      have hnr : (nextFin r).val = r.val + 1 := nextFin_lt hrlt
      have hle : (nextFin r).val ≤ j.val := by omega
      have hcast_next : Fin.castSucc (nextFin r) = nextFin (Fin.castSucc r) := by
        ext; simp [hnr, nextFin_lt (by simp : (Fin.castSucc r).val < n + 1)]
      simp only [hlt, hle, ↓reduceIte, hcast_next]
    · simp only [hlt, ↓reduceIte]
      by_cases hrn : r.val < n
      · have hnr : (nextFin r).val = r.val + 1 := nextFin_lt hrn
        have hnotle : ¬ (nextFin r).val ≤ j.val := by omega
        have hsucc_next : (nextFin r).succ = nextFin r.succ := by
          ext; simp [hnr, nextFin_lt (by simp; omega : r.succ.val < n + 1)]
        simp only [hnotle, ↓reduceIte, hsucc_next]
      · have hrlast : r = Fin.last n := Fin.ext (by simp; omega)
        subst hrlast
        have hnr : nextFin (Fin.last n) = 0 := nextFin_last n
        have hle : (nextFin (Fin.last n)).val ≤ j.val := by simp [hnr]
        have hcast0 : Fin.castSucc (nextFin (Fin.last n)) = nextFin (Fin.last n).succ := by
          ext
          simp only [hnr, Fin.val_castSucc, Fin.val_zero]
          have h1 : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
          rw [h1, nextFin_last]; rfl
        simp only [hle, ↓reduceIte, hcast0]
  · have hjval : j.val = n + 1 := by omega
    have hrlt : r.val < j.val := by omega
    simp only [hj, hrlt, ↓reduceIte]
    by_cases hrn : r.val < n
    · have hnr : (nextFin r).val = r.val + 1 := nextFin_lt hrn
      have hnr0 : (nextFin r).val ≠ 0 := by omega
      have hcast_next : Fin.castSucc (nextFin r) = nextFin (Fin.castSucc r) := by
        ext; simp [hnr, nextFin_lt (by simp : (Fin.castSucc r).val < n + 1)]
      simp only [hnr0, ↓reduceIte, hcast_next]
    · have hrlast : r = Fin.last n := Fin.ext (by simp; omega)
      subst hrlast
      have hnr : nextFin (Fin.last n) = 0 := nextFin_last n
      have hnext_cast : nextFin (Fin.castSucc (Fin.last n)) = Fin.last (n + 1) := by
        ext; simp [nextFin_lt (by simp : (Fin.castSucc (Fin.last n)).val < n + 1)]
      simp only [hnr, Fin.val_zero, ↓reduceIte, hnext_cast]

theorem firstJump_mergeWord_of_lt {n : ℕ} {w : Fin (n + 2) → Sector} (h : ∃ i, isJump w i)
    {j : Fin (n + 2)} (hmatch : (w j).rightIdem = (w (nextFin j)).leftIdem)
    (hjm : j.val < (firstJump w h).val) (h' : ∃ r, isJump (mergeWord w j) r) :
    (firstJump (mergeWord w j) h').val = (firstJump w h).val - 1 := by
  let m := firstJump w h
  let m' : Fin (n + 1) := ⟨m.val - 1, by omega⟩
  suffices firstJump (mergeWord w j) h' = m' by rw [this]
  apply firstJump_eq_of h' m'
  · rw [isJump_mergeWord_iff w j hmatch m']
    have hnotlt : ¬ m'.val < j.val := by simp [m']; omega
    have hsucc : m'.succ = m := Fin.ext (by simp [m']; omega)
    simp only [hnotlt, ↓reduceIte, hsucc]
    exact firstJump_isJump h
  · intro r hr
    rw [isJump_mergeWord_iff w j hmatch r] at hr
    by_cases hrj : r.val < j.val
    · simp only [hrj, ↓reduceIte] at hr
      have hle := firstJump_le h hr
      exact absurd (lt_of_lt_of_le (by simpa using hrj) (le_of_lt hjm)) (not_lt.mpr hle)
    · simp only [hrj, ↓reduceIte] at hr
      have hle := firstJump_le h hr
      change m'.val ≤ r.val
      simp only [m']
      have : m.val ≤ r.val + 1 := hle
      omega

theorem firstJump_mergeWord_of_gt {n : ℕ} {w : Fin (n + 2) → Sector} (h : ∃ i, isJump w i)
    {j : Fin (n + 2)} (hmatch : (w j).rightIdem = (w (nextFin j)).leftIdem)
    (hmj : (firstJump w h).val < j.val) (h' : ∃ r, isJump (mergeWord w j) r) :
    (firstJump (mergeWord w j) h').val = (firstJump w h).val := by
  let m := firstJump w h
  let m' : Fin (n + 1) := ⟨m.val, by omega⟩
  suffices firstJump (mergeWord w j) h' = m' by rw [this]
  apply firstJump_eq_of h' m'
  · rw [isJump_mergeWord_iff w j hmatch m']
    have hlt : m'.val < j.val := hmj
    have hcast : Fin.castSucc m' = m := Fin.ext rfl
    simp only [hlt, ↓reduceIte, hcast]
    exact firstJump_isJump h
  · intro r hr
    rw [isJump_mergeWord_iff w j hmatch r] at hr
    by_cases hrj : r.val < j.val
    · simp only [hrj, ↓reduceIte] at hr
      exact firstJump_le h hr
    · simp only [hrj, ↓reduceIte] at hr
      change m'.val ≤ r.val
      simp only [m']
      omega

/-- Predicate for words containing at least one `.ab` (off-diagonal `M`) sector. -/
def HasAB {n : ℕ} (w : Fin (n + 1) → Sector) : Prop :=
  ∃ i : Fin (n + 1), w i = .ab

instance {n : ℕ} (w : Fin (n + 1) → Sector) : Decidable (HasAB w) := by
  unfold HasAB; infer_instance

theorem not_isPure_of_hasAB {n : ℕ} {w : Fin (n + 1) → Sector} (h : HasAB w) : ¬ IsPure w := by
  obtain ⟨i, hi⟩ := h
  rintro (haa | hbb)
  · exact Sector.noConfusion (hi.symm.trans (haa i))
  · exact Sector.noConfusion (hi.symm.trans (hbb i))

private theorem mergeWord_forall_eq_iff {n : ℕ} (w : Fin (n + 2) → Sector) (j : Fin (n + 2))
    (hmatch : (w j).rightIdem = (w (nextFin j)).leftIdem) (c : Sector)
    (hmerge : ∀ c₁ c₂ : Sector, c₁.rightIdem = c₂.leftIdem →
      (Sector.merge c₁ c₂ = c ↔ c₁ = c ∧ c₂ = c))
    (hself : Sector.merge c c = c) :
    (∀ r, mergeWord w j r = c) ↔ (∀ i, w i = c) := by
  constructor
  · intro h i
    by_cases hj : j.val < n + 1
    · by_cases hij : i.val < j.val
      · have hr := h ⟨i.val, by omega⟩
        simp only [mergeWord, hj, hij, ↓reduceIte] at hr
        exact hr
      · by_cases hieq : i.val = j.val
        · have hr := h ⟨j.val, hj⟩
          simp only [mergeWord, hj, lt_irrefl, ↓reduceIte] at hr
          have hcast : Fin.castSucc (⟨j.val, hj⟩ : Fin (n + 1)) = j := Fin.ext rfl
          have hsucc : (⟨j.val, hj⟩ : Fin (n + 1)).succ = nextFin j := by
            ext; simp [nextFin_lt hj]
          have hpair := (hmerge _ _ (by rwa [hcast, hsucc])).mp hr
          have hi : i = Fin.castSucc (⟨j.val, hj⟩ : Fin (n + 1)) := Fin.ext hieq
          rw [hi]; exact hpair.left
        · by_cases hisucc : i.val = j.val + 1
          · have hr := h ⟨j.val, hj⟩
            simp only [mergeWord, hj, lt_irrefl, ↓reduceIte] at hr
            have hcast : Fin.castSucc (⟨j.val, hj⟩ : Fin (n + 1)) = j := Fin.ext rfl
            have hsucc : (⟨j.val, hj⟩ : Fin (n + 1)).succ = nextFin j := by
              ext; simp [nextFin_lt hj]
            have hpair := (hmerge _ _ (by rwa [hcast, hsucc])).mp hr
            have hi : i = (⟨j.val, hj⟩ : Fin (n + 1)).succ := Fin.ext hisucc
            rw [hi]; exact hpair.right
          · have hr := h ⟨i.val - 1, by omega⟩
            have h1 : ¬ (i.val - 1 < j.val) := by omega
            have h2 : ¬ (i.val - 1 = j.val) := by omega
            simp only [mergeWord, hj, h1, h2, ↓reduceIte] at hr
            have hi : (⟨i.val - 1, by omega⟩ : Fin (n + 1)).succ = i := Fin.ext (by simp; omega)
            rwa [hi] at hr
    · have hjlast : j = Fin.last (n + 1) := Fin.ext (by simp; omega)
      have hnext : nextFin j = 0 := by rw [hjlast, nextFin_last]
      by_cases hi0 : i = 0
      · subst hi0
        have hr := h 0
        simp only [mergeWord, hj, Fin.val_zero, ↓reduceIte] at hr
        exact ((hmerge _ _ (by rwa [← hjlast, ← hnext])).mp hr).right
      · by_cases hilast : i = Fin.last (n + 1)
        · subst hilast
          have hr := h 0
          simp only [mergeWord, hj, Fin.val_zero, ↓reduceIte] at hr
          exact ((hmerge _ _ (by rwa [← hjlast, ← hnext])).mp hr).left
        · have hr := h ⟨i.val, by
            have : i.val ≠ n + 1 := fun he => hilast (Fin.ext he)
            omega⟩
          have hi0' : i.val ≠ 0 := fun he => hi0 (Fin.ext he)
          simp only [mergeWord, hj, hi0', ↓reduceIte] at hr
          exact hr
  · intro h r
    by_cases hj : j.val < n + 1
    · simp only [mergeWord, hj, ↓reduceIte]
      split_ifs <;> simp [h, hself]
    · simp only [mergeWord, hj, ↓reduceIte]
      split_ifs <;> simp [h, hself]

theorem mergeWord_isPure_iff {n : ℕ} (w : Fin (n + 2) → Sector) (j : Fin (n + 2))
    (hmatch : (w j).rightIdem = (w (nextFin j)).leftIdem) :
    IsPure (mergeWord w j) ↔ IsPure w :=
  or_congr
    (mergeWord_forall_eq_iff w j hmatch .aa (fun _ _ h => Sector.merge_eq_aa_iff h) rfl)
    (mergeWord_forall_eq_iff w j hmatch .bb (fun _ _ h => Sector.merge_eq_bb_iff h) rfl)

theorem mergeWord_hasAB_iff {n : ℕ} (w : Fin (n + 2) → Sector) (j : Fin (n + 2))
    (hmatch : (w j).rightIdem = (w (nextFin j)).leftIdem) :
    HasAB (mergeWord w j) ↔ HasAB w := by
  constructor
  · rintro ⟨r, hr⟩
    by_cases hj : j.val < n + 1
    · simp only [mergeWord, hj, ↓reduceIte] at hr
      by_cases hlt : r.val < j.val
      · simp only [hlt, ↓reduceIte] at hr; exact ⟨Fin.castSucc r, hr⟩
      · by_cases heq : r.val = j.val
        · simp only [hlt, ↓reduceIte] at hr
          simp only [heq, ↓reduceIte] at hr
          have hcast : Fin.castSucc r = j := Fin.ext heq
          have hsucc : r.succ = nextFin j := by ext; simp [nextFin_lt hj, heq]
          rcases (Sector.merge_eq_ab_iff (by rwa [hcast, hsucc])).mp hr with h1 | h2
          · exact ⟨Fin.castSucc r, h1⟩
          · exact ⟨r.succ, h2⟩
        · simp only [hlt, heq, ↓reduceIte] at hr; exact ⟨r.succ, hr⟩
    · have hjlast : j = Fin.last (n + 1) := Fin.ext (by simp; omega)
      have hnext : nextFin j = 0 := by rw [hjlast, nextFin_last]
      simp only [mergeWord, hj, ↓reduceIte] at hr
      by_cases hr0 : r.val = 0
      · simp only [hr0, ↓reduceIte] at hr
        rcases (Sector.merge_eq_ab_iff (by rwa [← hjlast, ← hnext])).mp hr with h1 | h2
        · exact ⟨Fin.last (n + 1), h1⟩
        · exact ⟨0, h2⟩
      · simp only [hr0, ↓reduceIte] at hr; exact ⟨Fin.castSucc r, hr⟩
  · rintro ⟨i, hi⟩
    by_cases hj : j.val < n + 1
    · by_cases hij : i.val < j.val
      · refine ⟨⟨i.val, by omega⟩, ?_⟩
        simp only [mergeWord, hj, hij, ↓reduceIte]; exact hi
      · by_cases hieq : i.val = j.val
        · refine ⟨⟨j.val, hj⟩, ?_⟩
          simp only [mergeWord, hj, lt_irrefl, ↓reduceIte]
          have hcast : Fin.castSucc (⟨j.val, hj⟩ : Fin (n + 1)) = j := Fin.ext rfl
          have hsucc : (⟨j.val, hj⟩ : Fin (n + 1)).succ = nextFin j := by
            ext; simp [nextFin_lt hj]
          rw [Sector.merge_eq_ab_iff (by rwa [hcast, hsucc])]
          left
          have : Fin.castSucc (⟨j.val, hj⟩ : Fin (n + 1)) = i := Fin.ext hieq.symm
          rwa [this]
        · by_cases hisucc : i.val = j.val + 1
          · refine ⟨⟨j.val, hj⟩, ?_⟩
            simp only [mergeWord, hj, lt_irrefl, ↓reduceIte]
            have hcast : Fin.castSucc (⟨j.val, hj⟩ : Fin (n + 1)) = j := Fin.ext rfl
            have hsucc : (⟨j.val, hj⟩ : Fin (n + 1)).succ = nextFin j := by
              ext; simp [nextFin_lt hj]
            rw [Sector.merge_eq_ab_iff (by rwa [hcast, hsucc])]
            right
            have : (⟨j.val, hj⟩ : Fin (n + 1)).succ = i := Fin.ext hisucc.symm
            rwa [this]
          · refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
            have h1 : ¬ (i.val - 1 < j.val) := by omega
            have h2 : ¬ (i.val - 1 = j.val) := by omega
            simp only [mergeWord, hj, h1, h2, ↓reduceIte]
            have : (⟨i.val - 1, by omega⟩ : Fin (n + 1)).succ = i := Fin.ext (by simp; omega)
            rwa [this]
    · have hjlast : j = Fin.last (n + 1) := Fin.ext (by simp; omega)
      have hnext : nextFin j = 0 := by rw [hjlast, nextFin_last]
      by_cases hi0 : i = 0
      · subst hi0
        refine ⟨0, ?_⟩
        simp only [mergeWord, hj, Fin.val_zero, ↓reduceIte]
        rw [Sector.merge_eq_ab_iff (by rwa [← hjlast, ← hnext])]
        exact Or.inr hi
      · by_cases hilast : i = Fin.last (n + 1)
        · subst hilast
          refine ⟨0, ?_⟩
          simp only [mergeWord, hj, Fin.val_zero, ↓reduceIte]
          rw [Sector.merge_eq_ab_iff (by rwa [← hjlast, ← hnext])]
          exact Or.inl hi
        · refine ⟨⟨i.val, by
            have : i.val ≠ n + 1 := fun he => hilast (Fin.ext he)
            omega⟩, ?_⟩
          have hi0' : i.val ≠ 0 := fun he => hi0 (Fin.ext he)
          simp only [mergeWord, hj, hi0', ↓reduceIte]
          exact hi

/-! ### Part 4: Loday's Explicit Contracting Homotopy -/

section InsertAt

/-- Insert an element `e : R` immediately after position `m` in a tuple of length `n + 1`. -/
def insertTuple {R : Type v} (n : ℕ) (m : Fin (n + 1)) (e : R) (x : Fin (n + 1) → R) :
    Fin (n + 2) → R :=
  fun r =>
    if h1 : r.val ≤ m.val then x ⟨r.val, by omega⟩
    else if r.val = m.val + 1 then e
    else x ⟨r.val - 1, by omega⟩

theorem insertTuple_update {R : Type v} (n : ℕ) (m : Fin (n + 1)) (e : R)
    (x : Fin (n + 1) → R) (p : Fin (n + 1)) (w : R) [inst : DecidableEq (Fin (n + 1))] :
    insertTuple n m e (Function.update x p w) =
      Function.update (insertTuple n m e x)
        (if p.val ≤ m.val then Fin.castSucc p else p.succ) w := by
  have hdec : inst = instDecidableEqFin (n + 1) := Subsingleton.elim _ _
  subst hdec
  funext r
  let q : Fin (n + 2) := if p.val ≤ m.val then Fin.castSucc p else p.succ
  change insertTuple n m e (Function.update x p w) r = Function.update (insertTuple n m e x) q w r
  by_cases hrq : r = q
  · subst hrq
    rw [Function.update_self]
    by_cases hpm : p.val ≤ m.val
    · have hq : q = Fin.castSucc p := by simp [q, hpm]
      rw [hq]
      simp only [insertTuple, Fin.val_castSucc, hpm, ↓reduceDIte]
      have hp : (⟨p.val, by omega⟩ : Fin (n + 1)) = p := Fin.ext rfl
      rw [hp, Function.update_self]
    · have hq : q = p.succ := by simp [q, hpm]
      rw [hq]
      have h1 : ¬ (p.succ.val ≤ m.val) := by simp; omega
      have h2 : p.succ.val ≠ m.val + 1 := by simp; omega
      simp only [insertTuple, h1, h2, ↓reduceDIte, ↓reduceIte]
      have hp : (⟨p.succ.val - 1, by omega⟩ : Fin (n + 1)) = p := Fin.ext (by simp)
      rw [hp, Function.update_self]
  · rw [Function.update_of_ne hrq]
    simp only [insertTuple]
    by_cases h1 : r.val ≤ m.val
    · simp only [h1, ↓reduceDIte]
      have hne : (⟨r.val, by omega⟩ : Fin (n + 1)) ≠ p := by
        intro heq
        have hrv : r.val = p.val := congrArg Fin.val heq
        have hpm : p.val ≤ m.val := by omega
        apply hrq
        ext; simp [q, hpm, hrv]
      rw [Function.update_of_ne hne]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : r.val = m.val + 1
      · simp only [h2, ↓reduceIte]
      · simp only [h2, ↓reduceIte]
        have hne : (⟨r.val - 1, by omega⟩ : Fin (n + 1)) ≠ p := by
          intro heq
          have hrv : r.val - 1 = p.val := congrArg Fin.val heq
          have hpm : ¬ p.val ≤ m.val := by omega
          apply hrq
          ext; simp [q, hpm]; omega
        rw [Function.update_of_ne hne]

variable {k : Type u} {R : Type v} [CommRing k] [Ring R] [Algebra k R]

/-- Linear map inserting `e : R` immediately after position `m` in `HHChain k R n`. -/
def insertAt (n : ℕ) (m : Fin (n + 1)) (e : R) :
    HHChain k R n →ₗ[k] HHChain k R (n + 1) :=
  PiTensorProduct.lift
    { toFun := fun x => tprod k (insertTuple n m e x)
      map_update_add' := fun x p u v => by
        rw [insertTuple_update, insertTuple_update, insertTuple_update,
          MultilinearMap.map_update_add]
      map_update_smul' := fun x p c u => by
        rw [insertTuple_update, insertTuple_update, MultilinearMap.map_update_smul] }

@[simp] theorem insertAt_tprod (n : ℕ) (m : Fin (n + 1)) (e : R) (x : Fin (n + 1) → R) :
    insertAt (k := k) n m e (tprod k x) = tprod k (insertTuple n m e x) := by
  simp [insertAt]

theorem faceTuple_insertTuple_eq (n : ℕ) (m : Fin (n + 1)) (e : R)
    (x : Fin (n + 1) → R) (hxe : x m * e = x m) :
    faceTuple R n m.castSucc (insertTuple n m e x) = x := by
  funext r
  have hm : m.val < n + 1 := m.isLt
  simp only [faceTuple, insertTuple, Fin.val_castSucc, Fin.val_succ, hm, ↓reduceIte]
  by_cases hlt : r.val < m.val
  · have hle : r.val ≤ m.val := le_of_lt hlt
    simp only [hlt, hle, ↓reduceIte, ↓reduceDIte]
  · by_cases heq : r.val = m.val
    · have hrm : r = m := Fin.ext heq
      subst hrm
      have h1 : r.val ≤ r.val := le_refl _
      have h2 : ¬ (r.val + 1 ≤ r.val) := by omega
      simp only [lt_irrefl, h1, h2, ↓reduceIte, ↓reduceDIte]
      exact hxe
    · have h1 : ¬ (r.val + 1 ≤ m.val) := by omega
      have h2 : r.val + 1 ≠ m.val + 1 := by omega
      simp only [hlt, heq, h1, h2, ↓reduceIte, ↓reduceDIte]
      exact congrArg x (Fin.ext (by simp))

theorem faceMap_insertAt_succ_eq_zero (n : ℕ) (m : Fin (n + 1)) (e : R)
    (x : Fin (n + 1) → R) (hex : e * x (nextFin m) = 0) :
    faceMap k R n m.succ (insertAt (k := k) n m e (tprod k x)) = 0 := by
  rw [insertAt_tprod, faceMap_tprod]
  by_cases hm : m.val < n
  · have hms : m.val + 1 < n + 1 := by omega
    let q : Fin (n + 1) := ⟨m.val + 1, by omega⟩
    refine MultilinearMap.map_coord_zero (tprod k) q ?_
    have h1 : ¬ (m.val + 1 ≤ m.val) := by omega
    have h2 : ¬ (m.val + 1 + 1 ≤ m.val) := by omega
    have h3 : m.val + 1 + 1 ≠ m.val + 1 := by omega
    simp only [faceTuple, insertTuple, Fin.val_castSucc, Fin.val_succ, q, hms, lt_irrefl,
      h1, h2, h3, ↓reduceIte, ↓reduceDIte]
    have hidx : (⟨m.val + 1 + 1 - 1, by omega⟩ : Fin (n + 1)) = nextFin m := by
      ext; simp [nextFin_lt hm]
    rw [hidx]; exact hex
  · have hmlast : m = Fin.last n := Fin.ext (by simp; omega)
    subst hmlast
    have hms : ¬ (n + 1 < n + 1) := lt_irrefl _
    refine MultilinearMap.map_coord_zero (tprod k) 0 ?_
    have h1 : ¬ (n + 1 ≤ n) := by omega
    have h2 : 0 ≤ n := Nat.zero_le _
    simp only [faceTuple, insertTuple, Fin.val_succ, Fin.val_last, Fin.val_zero, hms, h1, h2,
      ↓reduceIte, ↓reduceDIte]
    have hidx : (⟨0, by omega⟩ : Fin (n + 1)) = nextFin (Fin.last n) := by
      rw [nextFin_last]; rfl
    rw [hidx]; exact hex

theorem faceTuple_insertTuple_lt (n : ℕ) (m j : Fin (n + 2)) (e : R)
    (hjm : j.val < m.val) (x : Fin (n + 2) → R) :
    faceTuple R (n + 1) j.castSucc (insertTuple (n + 1) m e x) =
      insertTuple n ⟨m.val - 1, by omega⟩ e (faceTuple R n j x) := by
  funext r
  have hj1 : j.val < n + 1 := by omega
  have hj2 : j.val < n + 2 := by omega
  simp only [faceTuple, insertTuple, Fin.val_castSucc, Fin.val_succ, hj1, hj2, ↓reduceIte]
  by_cases hr1 : r.val < j.val
  · have hrle : r.val ≤ m.val - 1 := by omega
    have hrc : r.val ≤ m.val := by omega
    simp only [hr1, hrle, hrc, ↓reduceIte, ↓reduceDIte]
    rfl
  · by_cases hr2 : r.val = j.val
    · have hrle : r.val ≤ m.val - 1 := by omega
      have hrc : r.val ≤ m.val := by omega
      have hrs : r.val + 1 ≤ m.val := by omega
      simp only [hr1, hrle, hrc, hrs, ↓reduceIte, ↓reduceDIte]
      simp only [hr2, ↓reduceIte]
      rfl
    · by_cases hrm1 : r.val ≤ m.val - 1
      · have hrs : r.val + 1 ≤ m.val := by omega
        simp only [hr1, hr2, hrm1, hrs, ↓reduceIte, ↓reduceDIte]
        rfl
      · by_cases hrm2 : r.val = (m.val - 1) + 1
        · have hrs1 : ¬ (r.val + 1 ≤ m.val) := by omega
          have hrs2 : r.val + 1 = m.val + 1 := by omega
          simp only [hr1, hr2, hrm1, hrs1, ↓reduceIte, ↓reduceDIte]
          simp only [hrs2, ↓reduceIte]
          simp only [hrm2, ↓reduceIte]
        · have hrs1 : ¬ (r.val + 1 ≤ m.val) := by omega
          have hrs2 : r.val + 1 ≠ m.val + 1 := by omega
          have hngt : ¬ (r.val - 1 < j.val) := by omega
          have hneq : r.val - 1 ≠ j.val := by omega
          simp only [hr1, hr2, hrm1, hrm2, hrs1, hrs2, hngt, hneq, ↓reduceIte, ↓reduceDIte]
          exact congrArg x (Fin.ext (by dsimp; omega))

theorem faceTuple_insertTuple_gt (n : ℕ) (m j : Fin (n + 2)) (e : R)
    (hmj : m.val < j.val) (x : Fin (n + 2) → R) :
    faceTuple R (n + 1) j.succ (insertTuple (n + 1) m e x) =
      insertTuple n ⟨m.val, by omega⟩ e (faceTuple R n j x) := by
  funext r
  by_cases hj1 : j.val < n + 1
  · have hj2 : j.val + 1 < n + 2 := by omega
    simp only [faceTuple, insertTuple, Fin.val_castSucc, Fin.val_succ, hj1, hj2, ↓reduceIte]
    by_cases hrm : r.val ≤ m.val
    · have hlt1 : r.val < j.val + 1 := by omega
      have hlt2 : r.val < j.val := by omega
      simp only [hrm, hlt1, hlt2, ↓reduceIte, ↓reduceDIte]
      rfl
    · by_cases hrm1 : r.val = m.val + 1
      · have hlt1 : r.val < j.val + 1 := by omega
        simp only [hrm, hlt1, ↓reduceIte, ↓reduceDIte]
        simp only [hrm1, ↓reduceIte]
      · by_cases hr1 : r.val < j.val + 1
        · have hr1' : r.val - 1 < j.val := by omega
          simp only [hrm, hrm1, hr1, hr1', ↓reduceIte, ↓reduceDIte]
          rfl
        · by_cases hr2 : r.val = j.val + 1
          · have hr1' : ¬ (r.val - 1 < j.val) := by omega
            have hr2' : r.val - 1 = j.val := by omega
            have hrs1 : ¬ (r.val + 1 ≤ m.val) := by omega
            have hrs2 : r.val + 1 ≠ m.val + 1 := by omega
            simp only [hrm, hrm1, hr1, hr1', hrs1, hrs2, ↓reduceIte, ↓reduceDIte]
            simp only [hr2', ↓reduceIte]
            simp only [hr2, ↓reduceIte]
            congr 1
          · have hr1' : ¬ (r.val - 1 < j.val) := by omega
            have hr2' : r.val - 1 ≠ j.val := by omega
            have hrs1 : ¬ (r.val + 1 ≤ m.val) := by omega
            have hrs2 : r.val + 1 ≠ m.val + 1 := by omega
            simp only [hrm, hrm1, hr1, hr2, hr1', hr2', hrs1, hrs2, ↓reduceIte, ↓reduceDIte]
            exact congrArg x (Fin.ext (by dsimp; omega))
  · have hjval : j.val = n + 1 := by omega
    have hj2 : ¬ (j.val + 1 < n + 2) := by omega
    simp only [faceTuple, insertTuple, Fin.val_castSucc, Fin.val_succ, Fin.val_last, Fin.val_zero,
      hj1, hj2, ↓reduceIte]
    by_cases hr0 : r.val = 0
    · have h0m : 0 ≤ m.val := Nat.zero_le _
      have hl1 : ¬ (n + 2 ≤ m.val) := by omega
      have hl2 : n + 2 ≠ m.val + 1 := by omega
      simp only [hr0, h0m, hl1, hl2, ↓reduceIte, ↓reduceDIte]
      congr 1
    · by_cases hrm : r.val ≤ m.val
      · simp only [hr0, hrm, ↓reduceIte, ↓reduceDIte]
        rfl
      · by_cases hrm1 : r.val = m.val + 1
        · simp only [hr0, hrm, ↓reduceIte, ↓reduceDIte]
          simp only [hrm1, ↓reduceIte]
        · have hr10 : r.val - 1 ≠ 0 := by omega
          simp only [hr0, hrm, hrm1, hr10, ↓reduceIte, ↓reduceDIte]
          rfl

theorem faceMap_comp_insertAt_lt (n : ℕ) (m j : Fin (n + 2)) (e : R) (hjm : j.val < m.val) :
    (faceMap k R (n + 1) j.castSucc).comp (insertAt (k := k) (n + 1) m e) =
      (insertAt (k := k) n ⟨m.val - 1, by omega⟩ e).comp (faceMap k R n j) := by
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, insertAt_tprod,
    faceMap_tprod]
  rw [faceTuple_insertTuple_lt n m j e hjm x]

theorem faceMap_comp_insertAt_gt (n : ℕ) (m j : Fin (n + 2)) (e : R) (hmj : m.val < j.val) :
    (faceMap k R (n + 1) j.succ).comp (insertAt (k := k) (n + 1) m e) =
      (insertAt (k := k) n ⟨m.val, by omega⟩ e).comp (faceMap k R n j) := by
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, insertAt_tprod,
    faceMap_tprod]
  rw [faceTuple_insertTuple_gt n m j e hmj x]

end InsertAt

section SectorHomotopy

variable {k : Type u} [CommRing k]
variable {A : Type uA} {B : Type uB} {M : Type uM}
variable [Ring A] [Ring B] [AddCommGroup M]
variable [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
variable [Algebra k A] [Algebra k B] [Module k M]
variable [IsScalarTower k A M] [IsScalarTower k Bᵐᵒᵖ M]

/-- Sector projection on `HHChain k (TriMat A B M) n` for a sector word `w`. -/
def sectorProj {n : ℕ} (w : Fin (n + 1) → Sector) :
    HHChain k (TriMat A B M) n →ₗ[k] HHChain k (TriMat A B M) n :=
  PiTensorProduct.map (fun i => Sector.proj (k := k) (w i))

@[simp] theorem sectorProj_tprod {n : ℕ} (w : Fin (n + 1) → Sector)
    (x : Fin (n + 1) → TriMat A B M) :
    sectorProj (k := k) w (tprod k x) = tprod k (fun i => Sector.proj (k := k) (w i) (x i)) := by
  simp [sectorProj]

theorem sectorProj_comp_sectorProj {n : ℕ} (w₁ w₂ : Fin (n + 1) → Sector) :
    (sectorProj (k := k) (A := A) (B := B) (M := M) w₁).comp (sectorProj w₂) =
      if w₁ = w₂ then sectorProj w₁ else 0 := by
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, sectorProj_tprod]
  by_cases h : w₁ = w₂
  · subst h
    simp only [↓reduceIte, sectorProj_tprod]
    congr 1; funext i
    rw [Sector.proj_proj]; simp
  · simp only [h, ↓reduceIte, LinearMap.zero_apply]
    have hne : ∃ i, w₁ i ≠ w₂ i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨i, hi⟩ := hne
    refine MultilinearMap.map_coord_zero (tprod k) i ?_
    rw [Sector.proj_proj]; simp [hi]

theorem sum_sectorProj (n : ℕ) :
    ∑ w : Fin (n + 1) → Sector, sectorProj (k := k) (A := A) (B := B) (M := M) w =
      LinearMap.id := by
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.sum_apply, LinearMap.id_apply,
    sectorProj_tprod]
  have hsum := MultilinearMap.map_sum_finset (tprod k)
    (fun i c => Sector.proj (k := k) c (x i))
    (fun _ : Fin (n + 1) => (Finset.univ : Finset Sector))
  rw [Fintype.piFinset_univ] at hsum
  rw [← hsum]
  congr 1; funext i
  exact Sector.sum_proj (k := k) (x i)

theorem faceMap_sectorProj_mismatch {n : ℕ} (w : Fin (n + 2) → Sector) (j : Fin (n + 2))
    (hneq : (w j).rightIdem ≠ (w (nextFin j)).leftIdem) :
    (faceMap k (TriMat A B M) n j).comp (sectorProj w) = 0 := by
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, sectorProj_tprod,
    faceMap_tprod, LinearMap.zero_apply]
  by_cases hj : j.val < n + 1
  · let q : Fin (n + 1) := ⟨j.val, hj⟩
    refine MultilinearMap.map_coord_zero (tprod k) q ?_
    simp only [faceTuple, hj, ↓reduceIte, q, lt_irrefl]
    have hcast : Fin.castSucc q = j := Fin.ext rfl
    have hsucc : q.succ = nextFin j := by ext; simp [q, nextFin_lt hj]
    rw [hcast, hsucc]
    exact Sector.proj_mul_proj_eq_zero (k := k) hneq _ _
  · have hjlast : j = Fin.last (n + 1) := Fin.ext (by simp; omega)
    have hnext : nextFin j = 0 := by rw [hjlast, nextFin_last]
    refine MultilinearMap.map_coord_zero (tprod k) 0 ?_
    simp only [faceTuple, hj, Fin.val_zero, ↓reduceIte]
    rw [← hjlast, ← hnext]
    exact Sector.proj_mul_proj_eq_zero (k := k) hneq _ _

theorem sectorProj_faceMap_sectorProj_match {n : ℕ} (w : Fin (n + 2) → Sector)
    (w' : Fin (n + 1) → Sector) (j : Fin (n + 2))
    (hmatch : (w j).rightIdem = (w (nextFin j)).leftIdem) :
    (sectorProj (k := k) (A := A) (B := B) (M := M) w').comp
      ((faceMap k (TriMat A B M) n j).comp (sectorProj w)) =
      if w' = mergeWord w j then (faceMap k (TriMat A B M) n j).comp (sectorProj w) else 0 := by
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, sectorProj_tprod,
    faceMap_tprod]
  have hslot : ∀ r : Fin (n + 1),
      Sector.proj (k := k) (w' r)
        (faceTuple (TriMat A B M) n j (fun i => Sector.proj (k := k) (w i) (x i)) r) =
      if w' r = mergeWord w j r then
        faceTuple (TriMat A B M) n j (fun i => Sector.proj (k := k) (w i) (x i)) r
      else 0 := by
    intro r
    by_cases hj : j.val < n + 1
    · simp only [faceTuple, mergeWord, hj, ↓reduceIte]
      by_cases hlt : r.val < j.val
      · simp only [hlt, ↓reduceIte]
        rw [Sector.proj_proj]
        split_ifs with heq
        · rw [heq]
        · rfl
      · by_cases heq : r.val = j.val
        · simp only [hlt, ↓reduceIte]
          simp only [heq, ↓reduceIte]
          have hcast : Fin.castSucc r = j := Fin.ext heq
          have hsucc : r.succ = nextFin j := by ext; simp [nextFin_lt hj, heq]
          exact Sector.proj_mul_proj_mem (k := k) (by rwa [hcast, hsucc]) _ _
        · simp only [hlt, heq, ↓reduceIte]
          rw [Sector.proj_proj]
          split_ifs with heq'
          · rw [heq']
          · rfl
    · have hjlast : j = Fin.last (n + 1) := Fin.ext (by simp; omega)
      have hnext : nextFin j = 0 := by rw [hjlast, nextFin_last]
      simp only [faceTuple, mergeWord, hj, ↓reduceIte]
      by_cases hr0 : r.val = 0
      · simp only [hr0, ↓reduceIte]
        exact Sector.proj_mul_proj_mem (k := k) (by rwa [← hjlast, ← hnext]) _ _
      · simp only [hr0, ↓reduceIte]
        rw [Sector.proj_proj]
        split_ifs with heq'
        · rw [heq']
        · rfl
  by_cases h : w' = mergeWord w j
  · subst h
    simp only [↓reduceIte, LinearMap.comp_apply, sectorProj_tprod, faceMap_tprod]
    congr 1; funext r
    rw [hslot r]; simp
  · simp only [h, ↓reduceIte, LinearMap.zero_apply]
    have hne : ∃ r, w' r ≠ mergeWord w j r := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨r, hr⟩ := hne
    refine MultilinearMap.map_coord_zero (tprod k) r ?_
    rw [hslot r]; simp [hr]

/-- Unified explicit sector contracting homotopy for a family of non-pure predicates `P`. -/
def sectorHomotopy (P : ∀ n : ℕ, (Fin (n + 1) → Sector) → Prop)
    [∀ n w, Decidable (P n w)] (n : ℕ) :
    HHChain k (TriMat A B M) n →ₗ[k] HHChain k (TriMat A B M) (n + 1) :=
  ∑ w : Fin (n + 1) → Sector,
    if h : P n w ∧ ∃ i, isJump w i then
      ((-1 : k) ^ (firstJump w h.right : ℕ)) •
        (insertAt (k := k) n (firstJump w h.right) TriMat.eB).comp (sectorProj w)
    else 0

theorem sectorHomotopy_comp_sectorProj (P : ∀ n, (Fin (n + 1) → Sector) → Prop)
    [∀ n w, Decidable (P n w)] (n : ℕ) (w : Fin (n + 1) → Sector) :
    (sectorHomotopy (k := k) (A := A) (B := B) (M := M) P n).comp (sectorProj w) =
      if h : P n w ∧ ∃ i, isJump w i then
        ((-1 : k) ^ (firstJump w h.right : ℕ)) •
          (insertAt (k := k) n (firstJump w h.right) TriMat.eB).comp (sectorProj w)
      else 0 := by
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply, sectorHomotopy, LinearMap.sum_apply]
  rw [Finset.sum_eq_single w]
  · split_ifs with h
    · simp only [LinearMap.smul_apply, LinearMap.comp_apply]
      have hpp := LinearMap.congr_fun (sectorProj_comp_sectorProj (k := k) (A := A) (B := B)
        (M := M) w w) x
      simp only [LinearMap.comp_apply, ↓reduceIte] at hpp
      rw [hpp]
    · simp
  · intro w' _ hne
    split_ifs with h
    · simp only [LinearMap.smul_apply, LinearMap.comp_apply]
      have hpp := LinearMap.congr_fun (sectorProj_comp_sectorProj (k := k) (A := A) (B := B)
        (M := M) w' w) x
      simp only [LinearMap.comp_apply, hne, ↓reduceIte, LinearMap.zero_apply] at hpp
      rw [hpp, map_zero, smul_zero]
    · simp
  · intro hmem; exact absurd (Finset.mem_univ w) hmem

/-- Master contraction theorem at degree `0` for any non-pure sector predicate `P`. -/
theorem sectorHomotopy_contract_zero (P : ∀ n, (Fin (n + 1) → Sector) → Prop)
    [∀ n w, Decidable (P n w)]
    (hnp : ∀ n w, P n w → ¬ IsPure w) :
    (hhBoundary k (TriMat A B M) 0).comp
        (sectorHomotopy (k := k) (A := A) (B := B) (M := M) P 0) =
      ∑ w : Fin 1 → Sector, if P 0 w then sectorProj w else 0 := by
  have hcomp : ∀ w : Fin 1 → Sector,
      ((hhBoundary k (TriMat A B M) 0).comp
        (sectorHomotopy (k := k) (A := A) (B := B) (M := M) P 0)).comp (sectorProj w) =
      if P 0 w then sectorProj w else 0 := by
    intro w
    rw [LinearMap.comp_assoc, sectorHomotopy_comp_sectorProj]
    by_cases hPw : P 0 w
    · have hex : ∃ i, isJump w i := exists_isJump_of_not_isPure (hnp 0 w hPw)
      simp only [hPw, hex, and_self, ↓reduceDIte, ↓reduceIte]
      have hm0 : firstJump w hex = 0 := Fin.ext (by omega)
      have hjump : isJump w 0 := by
        have h := firstJump_isJump hex
        rwa [hm0] at h
      apply PiTensorProduct.ext; ext x
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
        hhBoundary_apply, sectorProj_tprod, hm0, Fin.val_zero, pow_zero, one_smul]
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
      have h0 : faceMap k (TriMat A B M) 0 0
          (insertAt (k := k) 0 0 TriMat.eB
            (tprod k (fun i => Sector.proj (k := k) (w i) (x i)))) =
          tprod k (fun i => Sector.proj (k := k) (w i) (x i)) := by
        rw [insertAt_tprod, faceMap_tprod]
        congr 1
        exact faceTuple_insertTuple_eq 0 0 TriMat.eB _
          (Sector.proj_mul_eB (k := k) hjump.left (x 0))
      have h1 : faceMap k (TriMat A B M) 0 1
          (insertAt (k := k) 0 0 TriMat.eB
            (tprod k (fun i => Sector.proj (k := k) (w i) (x i)))) = 0 :=
        faceMap_insertAt_succ_eq_zero 0 0 TriMat.eB _
          (Sector.eB_mul_proj (k := k) hjump.right (x (nextFin 0)))
      rw [h0, h1, neg_zero, add_zero]
    · simp only [hPw, false_and, ↓reduceDIte, ↓reduceIte, LinearMap.comp_zero]
  calc
    (hhBoundary k (TriMat A B M) 0).comp (sectorHomotopy P 0)
        = ((hhBoundary k (TriMat A B M) 0).comp (sectorHomotopy P 0)).comp LinearMap.id := rfl
    _ = ((hhBoundary k (TriMat A B M) 0).comp (sectorHomotopy P 0)).comp
          (∑ w : Fin 1 → Sector, sectorProj w) := by rw [sum_sectorProj]
    _ = ∑ w : Fin 1 → Sector,
          ((hhBoundary k (TriMat A B M) 0).comp (sectorHomotopy P 0)).comp (sectorProj w) := by
          apply LinearMap.ext; intro x; simp [LinearMap.sum_apply, map_sum]
    _ = ∑ w : Fin 1 → Sector, if P 0 w then sectorProj w else 0 :=
          Finset.sum_congr rfl fun w _ => hcomp w

/-- Split a sum over `Fin (n + 3)` at `m.castSucc` and `m.succ` for `m : Fin (n + 2)`. -/
private theorem fin_sum_split_at {G : Type*} [AddCommGroup G] (n : ℕ) (m : Fin (n + 2))
    (f : Fin (n + 3) → G) :
    ∑ i : Fin (n + 3), f i =
      f m.castSucc + f m.succ +
      ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => j ≠ m),
        if j.val < m.val then f j.castSucc else f j.succ := by
  have hne : m.castSucc ≠ m.succ := fun h => by
    have := congrArg Fin.val h; simp at this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m.castSucc)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ m.succ⟩)]
  rw [← add_assoc]
  congr 1
  refine Finset.sum_bij
    (fun i hi =>
      if hlt : i.val < m.val then ⟨i.val, by omega⟩
      else ⟨i.val - 1, by omega⟩)
    ?_ ?_ ?_ ?_
  · intro i hi
    have h1 : i ≠ m.succ := (Finset.mem_erase.mp hi).left
    have h2 : i ≠ m.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).right).left
    have hv1 : i.val ≠ m.val + 1 := fun he => h1 (Fin.ext he)
    have hv2 : i.val ≠ m.val := fun he => h2 (Fin.ext he)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    split_ifs with hlt <;> intro he <;> have := congrArg Fin.val he <;> simp at this <;> omega
  · intro i₁ hi₁ i₂ hi₂ heq
    have h11 : i₁.val ≠ m.val + 1 := fun he => (Finset.mem_erase.mp hi₁).left (Fin.ext he)
    have h12 : i₁.val ≠ m.val := fun he =>
      (Finset.mem_erase.mp (Finset.mem_erase.mp hi₁).right).left (Fin.ext he)
    have h21 : i₂.val ≠ m.val + 1 := fun he => (Finset.mem_erase.mp hi₂).left (Fin.ext he)
    have h22 : i₂.val ≠ m.val := fun he =>
      (Finset.mem_erase.mp (Finset.mem_erase.mp hi₂).right).left (Fin.ext he)
    have hv := congrArg Fin.val heq
    split_ifs at hv <;> simp at hv <;> ext <;> omega
  · intro j hj
    have hjm : j ≠ m := (Finset.mem_filter.mp hj).right
    have hv : j.val ≠ m.val := fun he => hjm (Fin.ext he)
    by_cases hlt : j.val < m.val
    · refine ⟨j.castSucc, ?_, ?_⟩
      · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
        · intro he; have := congrArg Fin.val he; simp at this; omega
        · intro he; have := congrArg Fin.val he; simp at this; omega
      · simp [hlt]
    · refine ⟨j.succ, ?_, ?_⟩
      · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
        · intro he; have := congrArg Fin.val he; simp at this; omega
        · intro he; have := congrArg Fin.val he; simp at this; omega
      · have hnot : ¬ (j.val + 1 < m.val) := by omega
        ext; simp [hnot]
  · intro i hi
    have h1 : i.val ≠ m.val + 1 := fun he => (Finset.mem_erase.mp hi).left (Fin.ext he)
    have h2 : i.val ≠ m.val := fun he =>
      (Finset.mem_erase.mp (Finset.mem_erase.mp hi).right).left (Fin.ext he)
    by_cases hlt : i.val < m.val
    · simp only [hlt, ↓reduceDIte, ↓reduceIte]
      exact congrArg f (Fin.ext rfl)
    · have hnot : ¬ (i.val - 1 < m.val) := by omega
      simp only [hlt, hnot, ↓reduceDIte, ↓reduceIte]
      exact congrArg f (Fin.ext (by simp; omega))

private theorem sectorHomotopy_comp_faceMap_sectorProj
    (P : ∀ n, (Fin (n + 1) → Sector) → Prop) [∀ n w, Decidable (P n w)]
    (n : ℕ) (w : Fin (n + 2) → Sector) (j : Fin (n + 2)) :
    (sectorHomotopy (k := k) (A := A) (B := B) (M := M) P n).comp
      ((faceMap k (TriMat A B M) n j).comp (sectorProj w)) =
    if (w j).rightIdem = (w (nextFin j)).leftIdem then
      if h' : P n (mergeWord w j) ∧ ∃ r, isJump (mergeWord w j) r then
        ((-1 : k) ^ (firstJump (mergeWord w j) h'.right : ℕ)) •
          (insertAt (k := k) n (firstJump (mergeWord w j) h'.right) TriMat.eB).comp
            ((faceMap k (TriMat A B M) n j).comp (sectorProj w))
      else 0
    else 0 := by
  by_cases hmatch : (w j).rightIdem = (w (nextFin j)).leftIdem
  · simp only [hmatch, ↓reduceIte]
    have hproj : (faceMap k (TriMat A B M) n j).comp (sectorProj w) =
        (sectorProj (mergeWord w j)).comp
          ((faceMap k (TriMat A B M) n j).comp (sectorProj w)) := by
      rw [sectorProj_faceMap_sectorProj_match w (mergeWord w j) j hmatch]; simp
    rw [hproj, ← LinearMap.comp_assoc, sectorHomotopy_comp_sectorProj]
    split_ifs with h'
    · rw [LinearMap.smul_comp, LinearMap.comp_assoc, ← hproj]
    · rw [LinearMap.zero_comp]
  · simp only [hmatch, ↓reduceIte, faceMap_sectorProj_mismatch w j hmatch, LinearMap.comp_zero]

/-- Master contraction theorem at degree `n + 1` for any face-closed non-pure predicate `P`. -/
theorem sectorHomotopy_contract_succ (P : ∀ n, (Fin (n + 1) → Sector) → Prop)
    [∀ n w, Decidable (P n w)]
    (hnp : ∀ n w, P n w → ¬ IsPure w)
    (hclosed : ∀ n (w : Fin (n + 2) → Sector) (j : Fin (n + 2)),
      (w j).rightIdem = (w (nextFin j)).leftIdem → (P (n + 1) w ↔ P n (mergeWord w j)))
    (n : ℕ) :
    (hhBoundary k (TriMat A B M) (n + 1)).comp
        (sectorHomotopy (k := k) (A := A) (B := B) (M := M) P (n + 1)) +
      (sectorHomotopy (k := k) (A := A) (B := B) (M := M) P n).comp
        (hhBoundary k (TriMat A B M) n) =
      ∑ w : Fin (n + 2) → Sector, if P (n + 1) w then sectorProj w else 0 := by
  let lhs : HHChain k (TriMat A B M) (n + 1) →ₗ[k] HHChain k (TriMat A B M) (n + 1) :=
    (hhBoundary k (TriMat A B M) (n + 1)).comp (sectorHomotopy P (n + 1)) +
      (sectorHomotopy P n).comp (hhBoundary k (TriMat A B M) n)
  have hcomp : ∀ w : Fin (n + 2) → Sector,
      lhs.comp (sectorProj w) = if P (n + 1) w then sectorProj w else 0 := by
    intro w
    have hsec_hb := sectorHomotopy_comp_faceMap_sectorProj
      (k := k) (A := A) (B := B) (M := M) P n w
    by_cases hPw : P (n + 1) w
    · have hex : ∃ i, isJump w i := exists_isJump_of_not_isPure (hnp (n + 1) w hPw)
      let m := firstJump w hex
      have hjump : isJump w m := firstJump_isJump hex
      simp only [hPw, ↓reduceIte]
      apply PiTensorProduct.ext; ext x
      simp only [lhs, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
        LinearMap.add_apply]
      have h1 : (hhBoundary k (TriMat A B M) (n + 1))
            (sectorHomotopy P (n + 1) (sectorProj w (tprod k x))) =
          ∑ i : Fin (n + 3), ((-1 : k) ^ ((m : ℕ) + (i : ℕ))) •
            faceMap k (TriMat A B M) (n + 1) i
              (insertAt (k := k) (n + 1) m TriMat.eB (sectorProj w (tprod k x))) := by
        have hs := LinearMap.congr_fun (sectorHomotopy_comp_sectorProj (k := k) (A := A) (B := B)
          (M := M) P (n + 1) w) (tprod k x)
        have hcond : P (n + 1) w ∧ ∃ i, isJump w i := ⟨hPw, hex⟩
        simp only [LinearMap.comp_apply, hcond, and_self, ↓reduceDIte, LinearMap.smul_apply] at hs
        rw [hs, map_smul, hhBoundary_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, ← pow_add]
      have h2 : sectorHomotopy P n (hhBoundary k (TriMat A B M) n (sectorProj w (tprod k x))) =
          ∑ j : Fin (n + 2), ((-1 : k) ^ (j : ℕ)) •
            sectorHomotopy P n (faceMap k (TriMat A B M) n j (sectorProj w (tprod k x))) := by
        rw [hhBoundary_apply, map_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [map_smul]
      rw [h1, h2]
      let f : Fin (n + 3) → HHChain k (TriMat A B M) (n + 1) := fun i =>
        ((-1 : k) ^ ((m : ℕ) + (i : ℕ))) •
          faceMap k (TriMat A B M) (n + 1) i
            (insertAt (k := k) (n + 1) m TriMat.eB (sectorProj w (tprod k x)))
      let g : Fin (n + 2) → HHChain k (TriMat A B M) (n + 1) := fun j =>
        ((-1 : k) ^ (j : ℕ)) •
          sectorHomotopy P n (faceMap k (TriMat A B M) n j (sectorProj w (tprod k x)))
      change (∑ i : Fin (n + 3), f i) + (∑ j : Fin (n + 2), g j) = sectorProj w (tprod k x)
      have hfm : f m.castSucc = sectorProj w (tprod k x) := by
        simp only [f, Fin.val_castSucc, sectorProj_tprod, insertAt_tprod, faceMap_tprod]
        have hsign : (-1 : k) ^ ((m : ℕ) + (m : ℕ)) = 1 := by
          rw [← two_mul, pow_mul]; norm_num
        rw [hsign, one_smul]
        congr 1
        exact faceTuple_insertTuple_eq (n + 1) m TriMat.eB _
          (Sector.proj_mul_eB (k := k) hjump.left (x m))
      have hfms : f m.succ = 0 := by
        simp only [f, sectorProj_tprod]
        rw [faceMap_insertAt_succ_eq_zero (n + 1) m TriMat.eB _
          (Sector.eB_mul_proj (k := k) hjump.right (x (nextFin m))), smul_zero]
      have hgm : g m = 0 := by
        simp only [g]
        have hmis : (w m).rightIdem ≠ (w (nextFin m)).leftIdem := by
          rw [hjump.left, hjump.right]; decide
        have hf0 := LinearMap.congr_fun (faceMap_sectorProj_mismatch (k := k) w m hmis) (tprod k x)
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hf0
        rw [hf0, map_zero, smul_zero]
      have hcancel_lt : ∀ j : Fin (n + 2), j.val < m.val → f j.castSucc + g j = 0 := by
        intro j hjm
        have hlt_comm := LinearMap.congr_fun
          (faceMap_comp_insertAt_lt (k := k) n m j TriMat.eB hjm) (sectorProj w (tprod k x))
        simp only [LinearMap.comp_apply] at hlt_comm
        have hgj := LinearMap.congr_fun (hsec_hb j) (tprod k x)
        simp only [LinearMap.comp_apply] at hgj
        by_cases hmatch : (w j).rightIdem = (w (nextFin j)).leftIdem
        · have hPw' : P n (mergeWord w j) := (hclosed n w j hmatch).mp hPw
          have hex' : ∃ r, isJump (mergeWord w j) r :=
            exists_isJump_of_not_isPure (hnp n (mergeWord w j) hPw')
          have hfj : firstJump (mergeWord w j) hex' = ⟨m.val - 1, by omega⟩ :=
            Fin.ext (firstJump_mergeWord_of_lt hex hmatch hjm hex')
          have hcond' : P n (mergeWord w j) ∧ ∃ r, isJump (mergeWord w j) r := ⟨hPw', hex'⟩
          simp only [hmatch, hcond', and_self, ↓reduceIte, ↓reduceDIte, LinearMap.smul_apply,
            LinearMap.comp_apply, hfj] at hgj
          simp only [f, g, hlt_comm, hgj, smul_smul, Fin.val_castSucc]
          rw [← add_smul]
          have hsign : (-1 : k) ^ ((m : ℕ) + (j : ℕ)) +
              (-1 : k) ^ (j : ℕ) * (-1 : k) ^ ((m : ℕ) - 1) = 0 := by
            have hm1 : (m : ℕ) = ((m : ℕ) - 1) + 1 := by omega
            have hpow : (-1 : k) ^ (m : ℕ) = (-1 : k) ^ (((m : ℕ) - 1) + 1) :=
              congrArg (fun t => (-1 : k) ^ t) hm1
            rw [pow_add, hpow, pow_succ]
            ring
          rw [hsign, zero_smul]
        · simp only [hmatch, ↓reduceIte, LinearMap.zero_apply] at hgj
          have hf0 := LinearMap.congr_fun
            (faceMap_sectorProj_mismatch (k := k) w j hmatch) (tprod k x)
          simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hf0
          simp only [f, g, hlt_comm, hf0, map_zero, smul_zero, add_zero]
      have hcancel_gt : ∀ j : Fin (n + 2), m.val < j.val → f j.succ + g j = 0 := by
        intro j hmj
        have hgt_comm := LinearMap.congr_fun
          (faceMap_comp_insertAt_gt (k := k) n m j TriMat.eB hmj) (sectorProj w (tprod k x))
        simp only [LinearMap.comp_apply] at hgt_comm
        have hgj := LinearMap.congr_fun (hsec_hb j) (tprod k x)
        simp only [LinearMap.comp_apply] at hgj
        by_cases hmatch : (w j).rightIdem = (w (nextFin j)).leftIdem
        · have hPw' : P n (mergeWord w j) := (hclosed n w j hmatch).mp hPw
          have hex' : ∃ r, isJump (mergeWord w j) r :=
            exists_isJump_of_not_isPure (hnp n (mergeWord w j) hPw')
          have hfj : firstJump (mergeWord w j) hex' = ⟨m.val, by omega⟩ :=
            Fin.ext (firstJump_mergeWord_of_gt hex hmatch hmj hex')
          have hcond' : P n (mergeWord w j) ∧ ∃ r, isJump (mergeWord w j) r := ⟨hPw', hex'⟩
          simp only [hmatch, hcond', and_self, ↓reduceIte, ↓reduceDIte, LinearMap.smul_apply,
            LinearMap.comp_apply, hfj] at hgj
          simp only [f, g, hgt_comm, hgj, smul_smul, Fin.val_succ]
          rw [← add_smul]
          have hsign : (-1 : k) ^ ((m : ℕ) + ((j : ℕ) + 1)) +
              (-1 : k) ^ (j : ℕ) * (-1 : k) ^ (m : ℕ) = 0 := by
            rw [← add_assoc, pow_succ, pow_add]
            ring
          rw [hsign, zero_smul]
        · simp only [hmatch, ↓reduceIte, LinearMap.zero_apply] at hgj
          have hf0 := LinearMap.congr_fun
            (faceMap_sectorProj_mismatch (k := k) w j hmatch) (tprod k x)
          simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hf0
          simp only [f, g, hgt_comm, hf0, map_zero, smul_zero, add_zero]
      have hsum_f : ∑ i : Fin (n + 3), f i =
          f m.castSucc + f m.succ +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => j ≠ m),
            if j.val < m.val then f j.castSucc else f j.succ :=
        fin_sum_split_at n m f
      have hsum_g : ∑ j : Fin (n + 2), g j =
          g m + ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => j ≠ m), g j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp
      rw [hsum_f, hsum_g, hfm, hfms, hgm, add_zero, zero_add, add_assoc, ← Finset.sum_add_distrib]
      have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => j ≠ m),
          ((if j.val < m.val then f j.castSucc else f j.succ) + g j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne : j ≠ m := (Finset.mem_filter.mp hj).right
        by_cases hlt : j.val < m.val
        · simp only [hlt, ↓reduceIte]; exact hcancel_lt j hlt
        · have hgt : m.val < j.val := by
            have : j.val ≠ m.val := fun he => hne (Fin.ext he)
            omega
          simp only [hlt, ↓reduceIte]; exact hcancel_gt j hgt
      rw [hzero, add_zero]
    · simp only [hPw, ↓reduceIte]
      have h1 : (sectorHomotopy (k := k) (A := A) (B := B) (M := M) P (n + 1)).comp
          (sectorProj w) = 0 := by
        rw [sectorHomotopy_comp_sectorProj]
        have hcond : ¬ (P (n + 1) w ∧ ∃ i, isJump w i) := fun h => hPw h.left
        simp only [hcond, ↓reduceDIte]
      have h2 : ((sectorHomotopy (k := k) (A := A) (B := B) (M := M) P n).comp
          (hhBoundary k (TriMat A B M) n)).comp (sectorProj w) = 0 := by
        apply LinearMap.ext; intro x
        simp only [LinearMap.comp_apply, LinearMap.zero_apply, hhBoundary_apply, map_sum,
          map_smul]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hgj := LinearMap.congr_fun (hsec_hb j) x
        simp only [LinearMap.comp_apply] at hgj
        by_cases hmatch : (w j).rightIdem = (w (nextFin j)).leftIdem
        · have hnotP : ¬ P n (mergeWord w j) := fun h' => hPw ((hclosed n w j hmatch).mpr h')
          have hcond' : ¬ (P n (mergeWord w j) ∧ ∃ r, isJump (mergeWord w j) r) :=
            fun h => hnotP h.left
          simp only [hmatch, hcond', ↓reduceIte, ↓reduceDIte, LinearMap.zero_apply] at hgj
          rw [hgj, smul_zero]
        · simp only [hmatch, ↓reduceIte, LinearMap.zero_apply] at hgj
          rw [hgj, smul_zero]
      change ((hhBoundary k (TriMat A B M) (n + 1)).comp (sectorHomotopy P (n + 1)) +
        (sectorHomotopy P n).comp (hhBoundary k (TriMat A B M) n)).comp (sectorProj w) = 0
      rw [LinearMap.add_comp, LinearMap.comp_assoc, h1, LinearMap.comp_zero, h2, add_zero]
  calc
    lhs = lhs.comp LinearMap.id := rfl
    _ = lhs.comp (∑ w : Fin (n + 2) → Sector, sectorProj w) := by rw [sum_sectorProj]
    _ = ∑ w : Fin (n + 2) → Sector, lhs.comp (sectorProj w) := by
          apply LinearMap.ext; intro x; simp [LinearMap.sum_apply, map_sum]
    _ = ∑ w : Fin (n + 2) → Sector, if P (n + 1) w then sectorProj w else 0 :=
          Finset.sum_congr rfl fun w _ => hcomp w

/-- Loday's explicit chain homotopy killing all off-diagonal (`M`) Hochschild chains. -/
def triangularHomotopy (n : ℕ) :
    HHChain k (TriMat A B M) n →ₗ[k] HHChain k (TriMat A B M) (n + 1) :=
  sectorHomotopy (k := k) (A := A) (B := B) (M := M) (fun _ w => HasAB w) n

theorem sum_sectorProj_not_hasAB (n : ℕ) :
    ∑ w : Fin (n + 1) → Sector,
      (if ¬ HasAB w then sectorProj (k := k) (A := A) (B := B) (M := M) w else 0) =
    (hhMap (TriMat.diagIncl (k := k) (A := A) (B := B) (M := M)) n).comp
      (hhMap (TriMat.diagProj (k := k) (A := A) (B := B) (M := M)) n) := by
  apply PiTensorProduct.ext; ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    hhMap_tprod]
  let Sdiag : Finset Sector := {.aa, .bb}
  have hsum := MultilinearMap.map_sum_finset (tprod k)
    (fun i c => Sector.proj (k := k) c (x i))
    (fun _ : Fin (n + 1) => Sdiag)
  have hdiag : (fun i : Fin (n + 1) => ∑ c ∈ Sdiag, Sector.proj (k := k) c (x i)) =
      fun i => TriMat.diagIncl (k := k) (M := M) (TriMat.diagProj (k := k) (x i)) := by
    funext i
    ext <;> simp [Sdiag]
  rw [hdiag] at hsum
  rw [hsum]
  have hite : ∀ w : Fin (n + 1) → Sector,
      (if ¬ HasAB w then sectorProj (k := k) (A := A) (B := B) (M := M) w else 0) (tprod k x) =
        if ¬ HasAB w then sectorProj (k := k) (A := A) (B := B) (M := M) w (tprod k x) else 0 := by
    intro w; split_ifs <;> rfl
  simp_rw [hite]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun w _ => by simp
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, Sdiag,
    Finset.mem_insert, Finset.mem_singleton, HasAB, not_exists]
  constructor
  · intro h i
    cases hw : w i <;> simp_all
  · intro h i hi
    rcases h i with haa | hbb
    · exact Sector.noConfusion (hi.symm.trans haa)
    · exact Sector.noConfusion (hi.symm.trans hbb)

theorem sum_sectorProj_hasAB (n : ℕ) :
    ∑ w : Fin (n + 1) → Sector,
      (if HasAB w then sectorProj (k := k) (A := A) (B := B) (M := M) w else 0) =
    LinearMap.id -
      (hhMap (TriMat.diagIncl (k := k) (A := A) (B := B) (M := M)) n).comp
        (hhMap (TriMat.diagProj (k := k) (A := A) (B := B) (M := M)) n) := by
  have hadd : (∑ w : Fin (n + 1) → Sector,
      if HasAB w then sectorProj (k := k) (A := A) (B := B) (M := M) w else 0) +
      (∑ w : Fin (n + 1) → Sector,
      if ¬ HasAB w then sectorProj (k := k) (A := A) (B := B) (M := M) w else 0) =
      LinearMap.id := by
    rw [← Finset.sum_add_distrib]
    trans ∑ w : Fin (n + 1) → Sector, sectorProj (k := k) (A := A) (B := B) (M := M) w
    · refine Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
    · exact sum_sectorProj n
  rw [sum_sectorProj_not_hasAB] at hadd
  exact eq_sub_of_add_eq hadd

/-- Loday §1.2.15 contraction identity in degree `0`:
`b_0 ∘ triangularHomotopy_0 = id - (hhMap diagIncl)_0 ∘ (hhMap diagProj)_0`. -/
theorem triangularHomotopy_contract_zero :
    (hhBoundary k (TriMat A B M) 0).comp
        (triangularHomotopy (k := k) (A := A) (B := B) (M := M) 0) =
      LinearMap.id -
        (hhMap (TriMat.diagIncl (k := k) (A := A) (B := B) (M := M)) 0).comp
          (hhMap (TriMat.diagProj (k := k) (A := A) (B := B) (M := M)) 0) := by
  rw [triangularHomotopy, sectorHomotopy_contract_zero _ (fun _ _ => not_isPure_of_hasAB),
    sum_sectorProj_hasAB]

/-- Loday §1.2.15 contraction identity in degree `n + 1`:
`b_{n+1} ∘ triangularHomotopy_{n+1} + triangularHomotopy_n ∘ b_n = id - diagIncl_* ∘ diagProj_*`. -/
theorem triangularHomotopy_contract (n : ℕ) :
    (hhBoundary k (TriMat A B M) (n + 1)).comp
        (triangularHomotopy (k := k) (A := A) (B := B) (M := M) (n + 1)) +
      (triangularHomotopy (k := k) (A := A) (B := B) (M := M) n).comp
        (hhBoundary k (TriMat A B M) n) =
      LinearMap.id -
        (hhMap (TriMat.diagIncl (k := k) (A := A) (B := B) (M := M)) (n + 1)).comp
          (hhMap (TriMat.diagProj (k := k) (A := A) (B := B) (M := M)) (n + 1)) := by
  rw [triangularHomotopy, triangularHomotopy,
    sectorHomotopy_contract_succ _ (fun _ _ => not_isPure_of_hasAB)
      (fun _ w j hmatch => (mergeWord_hasAB_iff w j hmatch).symm),
    sum_sectorProj_hasAB]

/-- Full triangular homotopy killing both off-diagonal (`M`) and mixed `(A, B)` chains. -/
def fullTriangularHomotopy (n : ℕ) :
    HHChain k (TriMat A B M) n →ₗ[k] HHChain k (TriMat A B M) (n + 1) :=
  sectorHomotopy (k := k) (A := A) (B := B) (M := M) (fun _ w => ¬ IsPure w) n

theorem sectorProj_const_aa (n : ℕ) :
    sectorProj (k := k) (A := A) (B := B) (M := M) (fun _ : Fin (n + 1) => Sector.aa) =
      (hhMapNonUnital (TriMat.inclA (k := k) (A := A) (B := B) (M := M)) n).comp
        (hhMap (TriMat.projA (k := k) (A := A) (B := B) (M := M)) n) := by
  apply PiTensorProduct.ext; ext x
  simp [sectorProj, hhMapNonUnital, hhMap]

theorem sectorProj_const_bb (n : ℕ) :
    sectorProj (k := k) (A := A) (B := B) (M := M) (fun _ : Fin (n + 1) => Sector.bb) =
      (hhMapNonUnital (TriMat.inclB (k := k) (A := A) (B := B) (M := M)) n).comp
        (hhMap (TriMat.projB (k := k) (A := A) (B := B) (M := M)) n) := by
  apply PiTensorProduct.ext; ext x
  simp [sectorProj, hhMapNonUnital, hhMap]

theorem sum_sectorProj_not_isPure (n : ℕ) :
    ∑ w : Fin (n + 1) → Sector,
      (if ¬ IsPure w then sectorProj (k := k) (A := A) (B := B) (M := M) w else 0) =
    LinearMap.id -
      ((hhMapNonUnital (TriMat.inclA (k := k) (A := A) (B := B) (M := M)) n).comp
        (hhMap (TriMat.projA (k := k) (A := A) (B := B) (M := M)) n) +
       (hhMapNonUnital (TriMat.inclB (k := k) (A := A) (B := B) (M := M)) n).comp
        (hhMap (TriMat.projB (k := k) (A := A) (B := B) (M := M)) n)) := by
  let waa : Fin (n + 1) → Sector := fun _ => .aa
  let wbb : Fin (n + 1) → Sector := fun _ => .bb
  have hne : waa ≠ wbb := fun h => Sector.noConfusion (congrFun h 0)
  have hadd : (∑ w : Fin (n + 1) → Sector,
      if ¬ IsPure w then sectorProj (k := k) (A := A) (B := B) (M := M) w else 0) +
      (sectorProj waa + sectorProj wbb) = LinearMap.id := by
    have hpure : ∑ w : Fin (n + 1) → Sector,
        (if IsPure w then sectorProj (k := k) (A := A) (B := B) (M := M) w else 0) =
        sectorProj waa + sectorProj wbb := by
      rw [← Finset.sum_filter]
      have hset : Finset.univ.filter (IsPure (n := n)) = {waa, wbb} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, IsPure]
        constructor
        · rintro (h | h)
          · exact Or.inl (funext h)
          · exact Or.inr (funext h)
        · rintro (rfl | rfl)
          · exact Or.inl (fun _ => rfl)
          · exact Or.inr (fun _ => rfl)
      rw [hset, Finset.sum_pair hne]
    rw [← hpure, ← Finset.sum_add_distrib]
    trans ∑ w : Fin (n + 1) → Sector, sectorProj (k := k) (A := A) (B := B) (M := M) w
    · refine Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
    · exact sum_sectorProj n
  rw [sectorProj_const_aa, sectorProj_const_bb] at hadd
  exact eq_sub_of_add_eq hadd

theorem fullTriangularHomotopy_contract_zero :
    (hhBoundary k (TriMat A B M) 0).comp
        (fullTriangularHomotopy (k := k) (A := A) (B := B) (M := M) 0) =
      LinearMap.id -
        ((hhMapNonUnital (TriMat.inclA (k := k) (A := A) (B := B) (M := M)) 0).comp
          (hhMap (TriMat.projA (k := k) (A := A) (B := B) (M := M)) 0) +
         (hhMapNonUnital (TriMat.inclB (k := k) (A := A) (B := B) (M := M)) 0).comp
          (hhMap (TriMat.projB (k := k) (A := A) (B := B) (M := M)) 0)) := by
  rw [fullTriangularHomotopy, sectorHomotopy_contract_zero _ (fun _ _ h => h),
    sum_sectorProj_not_isPure]

theorem fullTriangularHomotopy_contract (n : ℕ) :
    (hhBoundary k (TriMat A B M) (n + 1)).comp
        (fullTriangularHomotopy (k := k) (A := A) (B := B) (M := M) (n + 1)) +
      (fullTriangularHomotopy (k := k) (A := A) (B := B) (M := M) n).comp
        (hhBoundary k (TriMat A B M) n) =
      LinearMap.id -
        ((hhMapNonUnital (TriMat.inclA (k := k) (A := A) (B := B) (M := M)) (n + 1)).comp
          (hhMap (TriMat.projA (k := k) (A := A) (B := B) (M := M)) (n + 1)) +
         (hhMapNonUnital (TriMat.inclB (k := k) (A := A) (B := B) (M := M)) (n + 1)).comp
          (hhMap (TriMat.projB (k := k) (A := A) (B := B) (M := M)) (n + 1))) := by
  rw [fullTriangularHomotopy, fullTriangularHomotopy,
    sectorHomotopy_contract_succ _ (fun _ _ h => h)
      (fun _ w j hmatch => not_congr (mergeWord_isPure_iff w j hmatch).symm),
    sum_sectorProj_not_isPure]

end SectorHomotopy

/-! ### Part 5: Main Splitting Theorems (`hhTriMatEquiv`, `hhProdEquiv`, Naturality) -/

section MainSplitting

variable {k : Type u} [CommRing k]
variable {A : Type uA} {B : Type uB} {M : Type uM}
variable [Ring A] [Ring B] [AddCommGroup M]
variable [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
variable [Algebra k A] [Algebra k B] [Module k M]
variable [IsScalarTower k A M] [IsScalarTower k Bᵐᵒᵖ M]

/-- Diagonal splitting `HH k (TriMat A B M) n ≃ₗ[k] HH k (A × B) n` via `diagProj` / `diagIncl`. -/
def hhTriMatDiagEquiv (n : ℕ) :
    HH k (TriMat A B M) n ≃ₗ[k] HH k (A × B) n :=
  LinearEquiv.ofLinearMap
    (hhHomologyMap (TriMat.diagProj (k := k) (A := A) (B := B) (M := M)) n)
    (hhHomologyMap (TriMat.diagIncl (k := k) (A := A) (B := B) (M := M)) n)
    (by
      rw [← hhHomologyMap_comp, TriMat.diagProj_comp_diagIncl, hhHomologyMap_id])
    (by
      have h := hhHomologyOfChainMap_eq_of_homotopy
        (HHChainMap.id k (TriMat A B M))
        ((hhChainMap (TriMat.diagIncl (k := k) (A := A) (B := B) (M := M))).comp
          (hhChainMap (TriMat.diagProj (k := k) (A := A) (B := B) (M := M))))
        (triangularHomotopy (k := k) (A := A) (B := B) (M := M))
        (triangularHomotopy_contract_zero (k := k) (A := A) (B := B) (M := M))
        (triangularHomotopy_contract (k := k) (A := A) (B := B) (M := M))
        n
      rw [hhHomologyOfChainMap_id, hhHomologyOfChainMap_comp] at h
      exact h.symm)

@[simp] theorem hhTriMatDiagEquiv_apply (n : ℕ) (x : HH k (TriMat A B M) n) :
    hhTriMatDiagEquiv (k := k) (A := A) (B := B) (M := M) n x =
      hhHomologyMap (TriMat.diagProj (k := k) (A := A) (B := B) (M := M)) n x := rfl

@[simp] theorem hhTriMatDiagEquiv_symm_apply (n : ℕ) (x : HH k (A × B) n) :
    (hhTriMatDiagEquiv (k := k) (A := A) (B := B) (M := M) n).symm x =
      hhHomologyMap (TriMat.diagIncl (k := k) (A := A) (B := B) (M := M)) n x := rfl

/-- Loday Theorem 1.2.15: canonical splitting
`HH k (TriMat A B M) n ≃ₗ[k] HH k A n × HH k B n`. -/
def hhTriMatEquiv (n : ℕ) :
    HH k (TriMat A B M) n ≃ₗ[k] HH k A n × HH k B n :=
  LinearEquiv.ofLinearMap
    ((hhHomologyMap (TriMat.projA (k := k) (A := A) (B := B) (M := M)) n).prod
      (hhHomologyMap (TriMat.projB (k := k) (A := A) (B := B) (M := M)) n))
    ((hhHomologyMapNonUnital (TriMat.inclA (k := k) (A := A) (B := B) (M := M)) n).comp
        (LinearMap.fst k (HH k A n) (HH k B n)) +
      (hhHomologyMapNonUnital (TriMat.inclB (k := k) (A := A) (B := B) (M := M)) n).comp
        (LinearMap.snd k (HH k A n) (HH k B n)))
    (by
      have hAA : (TriMat.projA (k := k) (A := A) (B := B) (M := M)).toNonUnitalAlgHom.comp
          (TriMat.inclA (k := k) (A := A) (B := B) (M := M)) =
          (AlgHom.id k A).toNonUnitalAlgHom := by ext a; rfl
      have hAB : (TriMat.projA (k := k) (A := A) (B := B) (M := M)).toNonUnitalAlgHom.comp
          (TriMat.inclB (k := k) (A := A) (B := B) (M := M)) = 0 := by ext b; rfl
      have hBA : (TriMat.projB (k := k) (A := A) (B := B) (M := M)).toNonUnitalAlgHom.comp
          (TriMat.inclA (k := k) (A := A) (B := B) (M := M)) = 0 := by ext a; rfl
      have hBB : (TriMat.projB (k := k) (A := A) (B := B) (M := M)).toNonUnitalAlgHom.comp
          (TriMat.inclB (k := k) (A := A) (B := B) (M := M)) =
          (AlgHom.id k B).toNonUnitalAlgHom := by ext b; rfl
      apply LinearMap.ext; rintro ⟨x, y⟩
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.prod_apply,
        LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.id_apply, map_add]
      ext
      · change hhHomologyMapNonUnital
            (TriMat.projA (k := k) (A := A) (B := B) (M := M)).toNonUnitalAlgHom n
            (hhHomologyMapNonUnital (TriMat.inclA (k := k) (A := A) (B := B) (M := M)) n x) +
          hhHomologyMapNonUnital
            (TriMat.projA (k := k) (A := A) (B := B) (M := M)).toNonUnitalAlgHom n
            (hhHomologyMapNonUnital (TriMat.inclB (k := k) (A := A) (B := B) (M := M)) n y) = x
        have h1 := LinearMap.congr_fun (hhHomologyMapNonUnital_comp
          (TriMat.projA (k := k) (A := A) (B := B) (M := M)).toNonUnitalAlgHom
          (TriMat.inclA (k := k) (A := A) (B := B) (M := M)) n) x
        have h2 := LinearMap.congr_fun (hhHomologyMapNonUnital_comp
          (TriMat.projA (k := k) (A := A) (B := B) (M := M)).toNonUnitalAlgHom
          (TriMat.inclB (k := k) (A := A) (B := B) (M := M)) n) y
        simp only [LinearMap.comp_apply] at h1 h2
        rw [← h1, ← h2, hAA, hAB, hhHomologyMapNonUnital_zero, LinearMap.zero_apply, add_zero]
        exact LinearMap.congr_fun (hhHomologyMap_id (k := k) (R := A) n) x
      · change hhHomologyMapNonUnital
            (TriMat.projB (k := k) (A := A) (B := B) (M := M)).toNonUnitalAlgHom n
            (hhHomologyMapNonUnital (TriMat.inclA (k := k) (A := A) (B := B) (M := M)) n x) +
          hhHomologyMapNonUnital
            (TriMat.projB (k := k) (A := A) (B := B) (M := M)).toNonUnitalAlgHom n
            (hhHomologyMapNonUnital (TriMat.inclB (k := k) (A := A) (B := B) (M := M)) n y) = y
        have h1 := LinearMap.congr_fun (hhHomologyMapNonUnital_comp
          (TriMat.projB (k := k) (A := A) (B := B) (M := M)).toNonUnitalAlgHom
          (TriMat.inclA (k := k) (A := A) (B := B) (M := M)) n) x
        have h2 := LinearMap.congr_fun (hhHomologyMapNonUnital_comp
          (TriMat.projB (k := k) (A := A) (B := B) (M := M)).toNonUnitalAlgHom
          (TriMat.inclB (k := k) (A := A) (B := B) (M := M)) n) y
        simp only [LinearMap.comp_apply] at h1 h2
        rw [← h1, ← h2, hBA, hBB, hhHomologyMapNonUnital_zero, LinearMap.zero_apply, zero_add]
        exact LinearMap.congr_fun (hhHomologyMap_id (k := k) (R := B) n) y)
    (by
      have h := hhHomologyOfChainMap_eq_of_homotopy
        (HHChainMap.id k (TriMat A B M))
        (((hhChainMapNonUnital (TriMat.inclA (k := k) (A := A) (B := B) (M := M))).comp
            (hhChainMap (TriMat.projA (k := k) (A := A) (B := B) (M := M)))).add
          ((hhChainMapNonUnital (TriMat.inclB (k := k) (A := A) (B := B) (M := M))).comp
            (hhChainMap (TriMat.projB (k := k) (A := A) (B := B) (M := M)))))
        (fullTriangularHomotopy (k := k) (A := A) (B := B) (M := M))
        (fullTriangularHomotopy_contract_zero (k := k) (A := A) (B := B) (M := M))
        (fullTriangularHomotopy_contract (k := k) (A := A) (B := B) (M := M))
        n
      rw [hhHomologyOfChainMap_id, hhHomologyOfChainMap_add, hhHomologyOfChainMap_comp,
        hhHomologyOfChainMap_comp] at h
      apply LinearMap.ext; intro x
      have hx := LinearMap.congr_fun h.symm x
      simpa [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.prod_apply,
        hhHomologyMap, hhHomologyMapNonUnital] using hx)

@[simp] theorem hhTriMatEquiv_apply (n : ℕ) (x : HH k (TriMat A B M) n) :
    hhTriMatEquiv (k := k) (A := A) (B := B) (M := M) n x =
      (hhHomologyMap (TriMat.projA (k := k) (A := A) (B := B) (M := M)) n x,
        hhHomologyMap (TriMat.projB (k := k) (A := A) (B := B) (M := M)) n x) :=
  rfl

/-- Central-idempotent product splitting `HH k (A × B) n ≃ₗ[k] HH k A n × HH k B n`. -/
def hhProdEquiv (k : Type u) [CommRing k] (A : Type uA) (B : Type uB)
    [Ring A] [Ring B] [Algebra k A] [Algebra k B] (n : ℕ) :
    HH k (A × B) n ≃ₗ[k] HH k A n × HH k B n :=
  (hhHomologyEquiv (TriMat.prodEquivTriMatUnit k A B) n).trans (hhTriMatEquiv (k := k) n)

@[simp] theorem hhProdEquiv_apply (k : Type u) [CommRing k] (A : Type uA) (B : Type uB)
    [Ring A] [Ring B] [Algebra k A] [Algebra k B] (n : ℕ) (x : HH k (A × B) n) :
    hhProdEquiv k A B n x =
      (hhHomologyMap (AlgHom.fst k A B) n x, hhHomologyMap (AlgHom.snd k A B) n x) := by
  simp only [hhProdEquiv, LinearEquiv.trans_apply, hhHomologyEquiv_apply, hhTriMatEquiv_apply]
  have h1 : (TriMat.projA (k := k) (A := A) (B := B) (M := PUnit.{1})).comp
      (TriMat.prodEquivTriMatUnit k A B).toAlgHom = AlgHom.fst k A B := by ext p; rfl
  have h2 : (TriMat.projB (k := k) (A := A) (B := B) (M := PUnit.{1})).comp
      (TriMat.prodEquivTriMatUnit k A B).toAlgHom = AlgHom.snd k A B := by ext p; rfl
  ext
  · have := LinearMap.congr_fun (hhHomologyMap_comp
      (TriMat.projA (k := k) (A := A) (B := B) (M := PUnit.{1}))
      (TriMat.prodEquivTriMatUnit k A B).toAlgHom n) x
    rw [h1] at this; exact this.symm
  · have := LinearMap.congr_fun (hhHomologyMap_comp
      (TriMat.projB (k := k) (A := A) (B := B) (M := PUnit.{1}))
      (TriMat.prodEquivTriMatUnit k A B).toAlgHom n) x
    rw [h2] at this; exact this.symm

section Naturality

variable {A' : Type*} {B' : Type*} {M' : Type*}
variable [Ring A'] [Ring B'] [AddCommGroup M']
variable [Module A' M'] [Module B'ᵐᵒᵖ M'] [SMulCommClass A' B'ᵐᵒᵖ M']
variable [Algebra k A'] [Algebra k B'] [Module k M']
variable [IsScalarTower k A' M'] [IsScalarTower k B'ᵐᵒᵖ M']

/-- Naturality of `hhTriMatEquiv` under any morphism triple `(fA, fB, fM)`. -/
theorem hhTriMatEquiv_natural (fA : A →ₐ[k] A') (fB : B →ₐ[k] B') (fM : M →ₗ[k] M')
    (hleft : ∀ (a : A) (m : M), fM (a • m) = fA a • fM m)
    (hright : ∀ (b : B) (m : M),
      fM (MulOpposite.op b • m) = MulOpposite.op (fB b) • fM m)
    (n : ℕ) (x : HH k (TriMat A B M) n) :
    hhTriMatEquiv (k := k) n (hhHomologyMap (TriMat.map fA fB fM hleft hright) n x) =
      (hhHomologyMap fA n (hhTriMatEquiv (k := k) n x).fst,
        hhHomologyMap fB n (hhTriMatEquiv (k := k) n x).snd) := by
  simp only [hhTriMatEquiv_apply]
  ext
  · have h1 := LinearMap.congr_fun
      (hhHomologyMap_comp (TriMat.projA (k := k)) (TriMat.map fA fB fM hleft hright) n) x
    have h2 := LinearMap.congr_fun (hhHomologyMap_comp fA (TriMat.projA (k := k)) n) x
    rw [TriMat.projA_comp_map] at h1
    simpa [LinearMap.comp_apply] using h1.symm.trans h2
  · have h1 := LinearMap.congr_fun
      (hhHomologyMap_comp (TriMat.projB (k := k)) (TriMat.map fA fB fM hleft hright) n) x
    have h2 := LinearMap.congr_fun (hhHomologyMap_comp fB (TriMat.projB (k := k)) n) x
    rw [TriMat.projB_comp_map] at h1
    simpa [LinearMap.comp_apply] using h1.symm.trans h2

/-- Naturality of `hhTriMatEquiv.symm` under any morphism triple `(fA, fB, fM)`. -/
theorem hhTriMatEquiv_symm_natural (fA : A →ₐ[k] A') (fB : B →ₐ[k] B') (fM : M →ₗ[k] M')
    (hleft : ∀ (a : A) (m : M), fM (a • m) = fA a • fM m)
    (hright : ∀ (b : B) (m : M),
      fM (MulOpposite.op b • m) = MulOpposite.op (fB b) • fM m)
    (n : ℕ) (p : HH k A n × HH k B n) :
    hhHomologyMap (TriMat.map fA fB fM hleft hright) n ((hhTriMatEquiv (k := k) n).symm p) =
      (hhTriMatEquiv (k := k) n).symm (hhHomologyMap fA n p.fst, hhHomologyMap fB n p.snd) := by
  apply (hhTriMatEquiv (k := k) n).injective
  rw [hhTriMatEquiv_natural, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end Naturality

end MainSplitting

/-! ### Part 6: Iterated Upper-Triangular Matrices `UpperTriMat k r A` -/

section IteratedUpperTriangular

variable (k : Type u) [CommRing k]

/-- The `k`-subalgebra of `r × r` upper-triangular matrices over `A`. -/
def upperTriSubalgebra (r : ℕ) (A : Type v) [Ring A] [Algebra k A] :
    Subalgebra k (Matrix (Fin r) (Fin r) A) where
  carrier := {X | ∀ i j : Fin r, j < i → X i j = 0}
  mul_mem' {X Y} hX hY i j hji := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hli : l < i
    · rw [hX i l hli, zero_mul]
    · rw [hY l j (lt_of_lt_of_le hji (not_lt.mp hli)), mul_zero]
  one_mem' i j hji := by
    simp [ne_of_gt hji]
  add_mem' {X Y} hX hY i j hji := by
    simp [hX i j hji, hY i j hji]
  zero_mem' _ _ _ := rfl
  algebraMap_mem' c i j hji := by
    simp [Algebra.algebraMap_eq_smul_one, ne_of_gt hji]

/-- The `k`-algebra of `r × r` upper-triangular matrices over `A`. -/
abbrev UpperTriMat (r : ℕ) (A : Type v) [Ring A] [Algebra k A] : Type v :=
  upperTriSubalgebra k r A

/-- Projection onto the `i`-th diagonal entry `UpperTriMat k r A →ₐ[k] A`. -/
def UpperTriMat.diagEntryProj (r : ℕ) (A : Type v) [Ring A] [Algebra k A] (i : Fin r) :
    UpperTriMat k r A →ₐ[k] A where
  toFun X := X.val i i
  map_one' := by simp
  map_mul' X Y := by
    change (X.val * Y.val) i i = X.val i i * Y.val i i
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single i]
    · intro l _ hli
      rcases lt_or_gt_of_ne hli with hlt | hgt
      · rw [X.property i l hlt, zero_mul]
      · rw [Y.property l i hgt, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by
    change (algebraMap k (Matrix (Fin r) (Fin r) A) c) i i = algebraMap k A c
    simp [Algebra.algebraMap_eq_smul_one]

/-- Row vectors `Fin r → A` wrapped as an `(A, UpperTriMat k r A)`-bimodule. -/
@[ext]
structure UpperTriRow (r : ℕ) (A : Type v) where
  /-- Underlying `r`-tuple of entries in `A`. -/
  vec : Fin r → A

namespace UpperTriRow

section Instances

variable {r : ℕ} {A : Type v} [Ring A]

instance : Zero (UpperTriRow r A) := ⟨⟨0⟩⟩
instance : Add (UpperTriRow r A) := ⟨fun u v => ⟨u.vec + v.vec⟩⟩
instance : Neg (UpperTriRow r A) := ⟨fun u => ⟨-u.vec⟩⟩
instance : Sub (UpperTriRow r A) := ⟨fun u v => ⟨u.vec - v.vec⟩⟩

instance : AddCommGroup (UpperTriRow r A) where
  add_assoc u v w := by ext i; exact add_assoc _ _ _
  zero_add u := by ext i; exact zero_add _
  add_zero u := by ext i; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by ext i; exact neg_add_cancel _
  add_comm u v := by ext i; exact add_comm _ _
  sub_eq_add_neg u v := by ext i; exact sub_eq_add_neg _ _

instance : SMul A (UpperTriRow r A) := ⟨fun a u => ⟨fun j => a * u.vec j⟩⟩

instance : Module A (UpperTriRow r A) where
  one_smul u := by ext j; exact one_mul _
  mul_smul a b u := by ext j; exact mul_assoc _ _ _
  smul_zero a := by ext j; exact mul_zero _
  smul_add a u v := by ext j; exact mul_add _ _ _
  add_smul a b u := by ext j; exact add_mul _ _ _
  zero_smul u := by ext j; exact zero_mul _

variable {k : Type u} [CommRing k] [Algebra k A]

instance : SMul k (UpperTriRow r A) := ⟨fun c u => ⟨fun j => c • u.vec j⟩⟩

instance : Module k (UpperTriRow r A) where
  one_smul u := by ext j; exact one_smul _ _
  mul_smul c d u := by ext j; exact mul_smul _ _ _
  smul_zero c := by ext j; exact smul_zero _
  smul_add c u v := by ext j; exact smul_add _ _ _
  add_smul c d u := by ext j; exact add_smul _ _ _
  zero_smul u := by ext j; exact zero_smul _ _

instance : IsScalarTower k A (UpperTriRow r A) where
  smul_assoc c a u := by
    ext j
    change (c • a) * u.vec j = c • (a * u.vec j)
    exact smul_mul_assoc c a (u.vec j)

instance : SMul (UpperTriMat k r A)ᵐᵒᵖ (UpperTriRow r A) :=
  ⟨fun B u => ⟨fun j => ∑ l : Fin r, u.vec l * B.unop.val l j⟩⟩

instance : Module (UpperTriMat k r A)ᵐᵒᵖ (UpperTriRow r A) where
  one_smul u := by
    ext j
    change ∑ l : Fin r, u.vec l * (1 : Matrix (Fin r) (Fin r) A) l j = u.vec j
    simp [Matrix.one_apply]
  mul_smul B₁ B₂ u := by
    ext j
    change ∑ l : Fin r, u.vec l * (B₂.unop.val * B₁.unop.val) l j =
      ∑ p : Fin r, (∑ l : Fin r, u.vec l * B₂.unop.val l p) * B₁.unop.val p j
    simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  smul_zero B := by
    ext j
    change ∑ l : Fin r, (0 : A) * B.unop.val l j = 0
    simp
  smul_add B u v := by
    ext j
    change ∑ l : Fin r, (u.vec l + v.vec l) * B.unop.val l j =
      (∑ l : Fin r, u.vec l * B.unop.val l j) + (∑ l : Fin r, v.vec l * B.unop.val l j)
    simp_rw [add_mul, Finset.sum_add_distrib]
  add_smul B₁ B₂ u := by
    ext j
    change ∑ l : Fin r, u.vec l * (B₁.unop.val l j + B₂.unop.val l j) =
      (∑ l : Fin r, u.vec l * B₁.unop.val l j) + (∑ l : Fin r, u.vec l * B₂.unop.val l j)
    simp_rw [mul_add, Finset.sum_add_distrib]
  zero_smul u := by
    ext j
    change ∑ l : Fin r, u.vec l * (0 : A) = 0
    simp

instance : SMulCommClass A (UpperTriMat k r A)ᵐᵒᵖ (UpperTriRow r A) where
  smul_comm a B u := by
    ext j
    change a * ∑ l : Fin r, u.vec l * B.unop.val l j =
      ∑ l : Fin r, (a * u.vec l) * B.unop.val l j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => (mul_assoc _ _ _).symm

instance : IsScalarTower k (UpperTriMat k r A)ᵐᵒᵖ (UpperTriRow r A) where
  smul_assoc c B u := by
    ext j
    change ∑ l : Fin r, u.vec l * (c • B.unop.val) l j =
      c • ∑ l : Fin r, u.vec l * B.unop.val l j
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    change u.vec l * (c • B.unop.val l j) = c • (u.vec l * B.unop.val l j)
    exact mul_smul_comm c (u.vec l) (B.unop.val l j)

end Instances

end UpperTriRow

/-- Block decomposition isomorphism
`UpperTriMat k (r + 1) A ≃ₐ[k] TriMat A (UpperTriMat k r A) (UpperTriRow r A)`. -/
def upperTriMatSuccEquiv (r : ℕ) (A : Type v) [Ring A] [Algebra k A] :
    UpperTriMat k (r + 1) A ≃ₐ[k] TriMat A (UpperTriMat k r A) (UpperTriRow r A) where
  toFun X :=
    ⟨X.val 0 0, ⟨fun j => X.val 0 j.succ⟩,
      ⟨fun i j => X.val i.succ j.succ,
        fun i j hji => X.property i.succ j.succ (Fin.succ_lt_succ_iff.mpr hji)⟩⟩
  invFun t :=
    ⟨fun i j =>
      Fin.cases (Fin.cases t.tl t.tr.vec j)
        (fun i' => Fin.cases 0 (fun j' => t.br.val i' j') j) i,
      by
        intro i j hji
        refine Fin.cases ?_ (fun i' => ?_) i hji
        · intro h; exact absurd h (Fin.not_lt_zero j)
        · refine Fin.cases ?_ (fun j' => ?_) j
          · intro _; rfl
          · intro h
            exact t.br.property i' j' (Fin.succ_lt_succ_iff.mp h)⟩
  left_inv X := by
    apply Subtype.ext
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases rfl (fun j' => rfl) j
    · refine Fin.cases ?_ (fun j' => rfl) j
      exact (X.property i'.succ 0 (Fin.succ_pos i')).symm
  right_inv t := by ext <;> rfl
  map_mul' X Y := by
    apply TriMat.ext
    · change (X.val * Y.val) 0 0 = X.val 0 0 * Y.val 0 0
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      have h0 : ∑ l : Fin r, X.val 0 l.succ * Y.val l.succ 0 = 0 :=
        Finset.sum_eq_zero fun l _ => by
          rw [Y.property l.succ 0 (Fin.succ_pos l), mul_zero]
      rw [h0, add_zero]
    · ext j
      change (X.val * Y.val) 0 j.succ =
        X.val 0 0 * Y.val 0 j.succ + ∑ l : Fin r, X.val 0 l.succ * Y.val l.succ j.succ
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
    · apply Subtype.ext; ext i j
      change (X.val * Y.val) i.succ j.succ = ∑ l : Fin r, X.val i.succ l.succ * Y.val l.succ j.succ
      rw [Matrix.mul_apply, Fin.sum_univ_succ, X.property i.succ 0 (Fin.succ_pos i), zero_mul,
        zero_add]
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl

theorem subsingleton_hhChain_of_subsingleton {R : Type v} [Ring R] [Algebra k R]
    [Subsingleton R] (n : ℕ) : Subsingleton (HHChain k R n) := by
  refine ⟨fun x y => ?_⟩
  have hzero : ∀ z : HHChain k R n, z = 0 := fun z => by
    induction z using PiTensorProduct.induction_on with
    | smul_tprod c f =>
      have hf : f = 0 := funext fun _ => Subsingleton.elim _ _
      rw [hf, MultilinearMap.map_coord_zero (tprod k) 0 rfl, smul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [hzero x, hzero y]

theorem subsingleton_hh_of_subsingleton {R : Type v} [Ring R] [Algebra k R]
    [Subsingleton R] (n : ℕ) : Subsingleton (HH k R n) := by
  have : Subsingleton (HHChain k R n) := subsingleton_hhChain_of_subsingleton k n
  infer_instance

/-- Iterated upper-triangular splitting:
`HH k (UpperTriMat k r A) n ≃ₗ[k] (Fin r → HH k A n)` for all `r : ℕ`. -/
def hhIteratedTriangularEquiv :
    ∀ (r : ℕ) (A : Type v) [Ring A] [Algebra k A] (n : ℕ),
      HH k (UpperTriMat k r A) n ≃ₗ[k] (Fin r → HH k A n)
  | 0, A, _, _, n =>
    haveI : Subsingleton (UpperTriMat k 0 A) :=
      ⟨fun X Y => Subtype.ext (Matrix.ext fun i _ => Fin.elim0 i)⟩
    haveI : Subsingleton (HH k (UpperTriMat k 0 A) n) := subsingleton_hh_of_subsingleton k n
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => 0
      map_add' := fun _ _ => funext fun i => Fin.elim0 i
      map_smul' := fun _ _ => funext fun i => Fin.elim0 i
      left_inv := fun x => Subsingleton.elim _ x
      right_inv := fun f => funext fun i => Fin.elim0 i }
  | r + 1, A, _, _, n =>
    let e1 : HH k (UpperTriMat k (r + 1) A) n ≃ₗ[k]
        HH k (TriMat A (UpperTriMat k r A) (UpperTriRow r A)) n :=
      hhHomologyEquiv (upperTriMatSuccEquiv k r A) n
    let e2 : HH k (TriMat A (UpperTriMat k r A) (UpperTriRow r A)) n ≃ₗ[k]
        (HH k A n × HH k (UpperTriMat k r A) n) :=
      hhTriMatEquiv (k := k) n
    let e3 : (HH k A n × HH k (UpperTriMat k r A) n) ≃ₗ[k]
        (HH k A n × (Fin r → HH k A n)) :=
      LinearEquiv.prodCongr (LinearEquiv.refl k _) (hhIteratedTriangularEquiv r A n)
    let e4 : (HH k A n × (Fin r → HH k A n)) ≃ₗ[k] (Fin (r + 1) → HH k A n) :=
      { toFun := fun p => Fin.cons p.fst p.snd
        invFun := fun f => (f 0, fun i => f i.succ)
        map_add' := fun p q => by
          funext i; refine Fin.cases rfl (fun _ => rfl) i
        map_smul' := fun c p => by
          funext i; refine Fin.cases rfl (fun _ => rfl) i
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun f => by
          funext i; refine Fin.cases rfl (fun _ => rfl) i }
    ((e1.trans e2).trans e3).trans e4

/-- The `i`-th component of `hhIteratedTriangularEquiv` is projection onto diagonal entry `i`. -/
theorem hhIteratedTriangularEquiv_apply :
    ∀ (r : ℕ) (A : Type v) [Ring A] [Algebra k A] (n : ℕ)
      (x : HH k (UpperTriMat k r A) n) (i : Fin r),
      hhIteratedTriangularEquiv k r A n x i =
        hhHomologyMap (UpperTriMat.diagEntryProj k r A i) n x
  | 0, _, _, _, _, _, i => Fin.elim0 i
  | r + 1, A, _, _, n, x, i => by
    refine Fin.cases ?_ (fun i' => ?_) i
    · change hhHomologyMap (TriMat.projA (k := k) (A := A) (B := UpperTriMat k r A)
          (M := UpperTriRow r A)) n
        (hhHomologyMap (upperTriMatSuccEquiv k r A).toAlgHom n x) =
        hhHomologyMap (UpperTriMat.diagEntryProj k (r + 1) A 0) n x
      have hcomp : (TriMat.projA (k := k) (A := A) (B := UpperTriMat k r A)
          (M := UpperTriRow r A)).comp (upperTriMatSuccEquiv k r A).toAlgHom =
          UpperTriMat.diagEntryProj k (r + 1) A 0 := by ext X; rfl
      have h := LinearMap.congr_fun
        (hhHomologyMap_comp (TriMat.projA (k := k) (A := A) (B := UpperTriMat k r A)
          (M := UpperTriRow r A)) (upperTriMatSuccEquiv k r A).toAlgHom n) x
      rw [hcomp] at h
      exact h.symm
    · change hhIteratedTriangularEquiv k r A n
        (hhHomologyMap (TriMat.projB (k := k) (A := A) (B := UpperTriMat k r A)
          (M := UpperTriRow r A)) n
          (hhHomologyMap (upperTriMatSuccEquiv k r A).toAlgHom n x)) i' =
        hhHomologyMap (UpperTriMat.diagEntryProj k (r + 1) A i'.succ) n x
      rw [hhIteratedTriangularEquiv_apply r A n]
      have hcomp : ((UpperTriMat.diagEntryProj k r A i').comp
          (TriMat.projB (k := k) (A := A) (B := UpperTriMat k r A) (M := UpperTriRow r A))).comp
          (upperTriMatSuccEquiv k r A).toAlgHom =
          UpperTriMat.diagEntryProj k (r + 1) A i'.succ := by
        ext X; rfl
      have h1 := LinearMap.congr_fun
        (hhHomologyMap_comp (UpperTriMat.diagEntryProj k r A i')
          (TriMat.projB (k := k) (A := A) (B := UpperTriMat k r A) (M := UpperTriRow r A)) n)
        (hhHomologyMap (upperTriMatSuccEquiv k r A).toAlgHom n x)
      have h2 := LinearMap.congr_fun
        (hhHomologyMap_comp
          ((UpperTriMat.diagEntryProj k r A i').comp
            (TriMat.projB (k := k) (A := A) (B := UpperTriMat k r A) (M := UpperTriRow r A)))
          (upperTriMatSuccEquiv k r A).toAlgHom n) x
      rw [hcomp] at h2
      simpa [LinearMap.comp_apply] using h1.symm.trans h2.symm

end IteratedUpperTriangular

/-! ### Part 7: Base Ring Computation `hhUpperTriangularBase` -/

section BaseRingComputation

variable (k : Type u) [CommRing k]

/-- `HHChain k k n ≃ₗ[k] k` via multiplication of all `n + 1` factors. -/
def hhChainBaseEquiv (n : ℕ) : HHChain k k n ≃ₗ[k] k :=
  LinearEquiv.ofLinearMap
    (PiTensorProduct.lift (MultilinearMap.mkPiAlgebra k (Fin (n + 1)) k))
    { toFun := fun c => c • tprod k (fun _ : Fin (n + 1) => (1 : k))
      map_add' := fun a b => add_smul a b _
      map_smul' := fun a b => mul_smul a b _ }
    (by
      apply LinearMap.ext; intro c
      simp [LinearMap.comp_apply, MultilinearMap.mkPiAlgebra_apply])
    (by
      apply PiTensorProduct.ext; apply MultilinearMap.ext; intro x
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.coe_mk,
        AddHom.coe_mk, PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebra_apply,
        LinearMap.id_apply]
      have hsmul := (tprod k).map_smul_univ x (fun _ : Fin (n + 1) => (1 : k))
      simp only [RingHom.id_apply, smul_eq_mul, mul_one] at hsmul
      exact hsmul.symm)

@[simp] theorem hhChainBaseEquiv_tprod (n : ℕ) (x : Fin (n + 1) → k) :
    hhChainBaseEquiv k n (tprod k x) = ∏ i : Fin (n + 1), x i := by
  simp [hhChainBaseEquiv, MultilinearMap.mkPiAlgebra_apply]

theorem hhChainBaseEquiv_symm_apply (n : ℕ) (c : k) :
    (hhChainBaseEquiv k n).symm c = c • tprod k (fun _ : Fin (n + 1) => (1 : k)) := rfl

private theorem sum_smul_const {ι : Type*} {M : Type*} [AddCommGroup M] [Module k M]
    (s : Finset ι) (f : ι → k) (m : M) :
    ∑ i ∈ s, f i • m = (∑ i ∈ s, f i) • m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, add_smul]

private theorem faceMap_base_eq (n : ℕ) (i : Fin (n + 2)) :
    faceMap k k n i =
      (hhChainBaseEquiv k n).symm.toLinearMap.comp (hhChainBaseEquiv k (n + 1)).toLinearMap := by
  apply PiTensorProduct.ext; apply MultilinearMap.ext; intro x
  apply (hhChainBaseEquiv k n).injective
  simp only [LinearMap.compMultilinearMap_apply, faceMap_tprod, hhChainBaseEquiv_tprod,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  have h1 : ∀ j : Fin (n + 2), faceMap k k n j (tprod k (fun _ : Fin (n + 2) => (1 : k))) =
      tprod k (fun _ : Fin (n + 1) => (1 : k)) := by
    intro j
    rw [faceMap_tprod]
    congr 1; funext r; simp only [faceTuple]; split_ifs <;> simp
  have hx : tprod k x = (∏ r : Fin (n + 2), x r) • tprod k (fun _ : Fin (n + 2) => (1 : k)) := by
    have hsmul := (tprod k).map_smul_univ x (fun _ : Fin (n + 2) => (1 : k))
    simp only [RingHom.id_apply, smul_eq_mul, mul_one] at hsmul
    exact hsmul
  have hfm : faceMap k k n i (tprod k x) =
      (∏ r : Fin (n + 2), x r) • tprod k (fun _ : Fin (n + 1) => (1 : k)) := by
    rw [hx, map_smul, h1 i]
  have hprod : hhChainBaseEquiv k n (faceMap k k n i (tprod k x)) = ∏ r : Fin (n + 2), x r := by
    rw [hfm, map_smul, hhChainBaseEquiv_tprod]
    simp
  simpa [faceMap_tprod, hhChainBaseEquiv_tprod] using hprod

private theorem altSum_two_mul (m : ℕ) :
    ∑ i : Fin (2 * m), (-1 : k) ^ (i : ℕ) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, zero_add]
    rw [pow_succ, pow_mul]
    norm_num

private theorem altSum_two_mul_add_one (m : ℕ) :
    ∑ i : Fin (2 * m + 1), (-1 : k) ^ (i : ℕ) = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, altSum_two_mul, zero_add, pow_mul]
  norm_num

theorem hhBoundary_base_even (m : ℕ) : hhBoundary k k (2 * m) = 0 := by
  apply LinearMap.ext; intro x
  rw [hhBoundary_apply, LinearMap.zero_apply]
  simp_rw [faceMap_base_eq k (2 * m)]
  rw [sum_smul_const]
  have hsum : ∑ i : Fin (2 * m + 2), (-1 : k) ^ (i : ℕ) = 0 := by
    have h2 : 2 * m + 2 = 2 * (m + 1) := by omega
    rw [h2]; exact altSum_two_mul k (m + 1)
  rw [hsum, zero_smul]

theorem hhBoundary_base_odd (m : ℕ) :
    hhBoundary k k (2 * m + 1) =
      (hhChainBaseEquiv k (2 * m + 1)).symm.toLinearMap.comp
        (hhChainBaseEquiv k (2 * m + 2)).toLinearMap := by
  apply LinearMap.ext; intro x
  rw [hhBoundary_apply]
  simp_rw [faceMap_base_eq k (2 * m + 1)]
  rw [sum_smul_const]
  have hsum : ∑ i : Fin (2 * m + 3), (-1 : k) ^ (i : ℕ) = 1 := by
    have h2 : 2 * m + 3 = 2 * (m + 1) + 1 := by omega
    rw [h2]; exact altSum_two_mul_add_one k (m + 1)
  rw [hsum, one_smul]

/-- Degree-`0` Hochschild homology of the base ring `k` is `k`. -/
def hhBaseZeroEquiv : HH k k 0 ≃ₗ[k] k :=
  have hb0 : hhBoundariesInCycles k k 0 = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨x, hx⟩
    have h0 := LinearMap.congr_fun (hhBoundary_base_even k 0) x
    simp only [Nat.mul_zero, LinearMap.zero_apply] at h0
    rw [h0] at hx
    exact Subtype.ext hx.symm
  ((Submodule.quotEquivOfEq _ _ hb0).trans (Submodule.quotEquivOfEqBot _ rfl)).trans
    ((Submodule.topEquiv (R := k) (M := HHChain k k 0)).trans (hhChainBaseEquiv k 0))

/-- All positive-degree Hochschild homology groups of the base ring `k` vanish. -/
theorem hhBasePos_subsingleton (n : ℕ) : Subsingleton (HH k k (n + 1)) := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hn : n = 2 * m := by omega
    subst hn
    have htop : hhBoundariesInCycles k k (2 * m + 1) = ⊤ := by
      rw [eq_top_iff]
      rintro z _
      change z.val ∈ hhBoundaries k k (2 * m + 1)
      refine ⟨(hhChainBaseEquiv k (2 * m + 2)).symm (hhChainBaseEquiv k (2 * m + 1) z.val), ?_⟩
      rw [hhBoundary_base_odd]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
        LinearEquiv.symm_apply_apply]
    have : Subsingleton (hhCycles k k (2 * m + 1) ⧸ (⊤ : Submodule k _)) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    exact (Submodule.quotEquivOfEq _ _ htop).toEquiv.subsingleton
  · subst hm
    have hbot : hhCycles k k (2 * m + 2) = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      change hhBoundary k k (2 * m + 1) z = 0 at hz
      rw [hhBoundary_base_odd] at hz
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hz
      have hz' : hhChainBaseEquiv k (2 * m + 2) z = 0 := by
        simpa using congrArg (hhChainBaseEquiv k (2 * m + 1)) hz
      exact (hhChainBaseEquiv k (2 * m + 2)).injective (by simpa using hz')
    have : Subsingleton (hhCycles k k (2 * m + 2)) := by
      refine ⟨fun a b => Subtype.ext ?_⟩
      have ha : a.val = 0 := (Submodule.mem_bot k).mp (hbot ▸ a.property)
      have hb : b.val = 0 := (Submodule.mem_bot k).mp (hbot ▸ b.property)
      rw [ha, hb]
    infer_instance

/-- Degree-`0` Hochschild homology of `r × r` upper-triangular matrices over `k` is `Fin r → k`. -/
def hhUpperTriangularBaseZero (r : ℕ) : HH k (UpperTriMat k r k) 0 ≃ₗ[k] (Fin r → k) :=
  (hhIteratedTriangularEquiv k r k 0).trans
    (LinearEquiv.piCongrRight (fun _ : Fin r => hhBaseZeroEquiv k))

/-- Every positive-degree Hochschild homology of `r × r` upper-triangular matrices over `k`
vanishes. -/
theorem hhUpperTriangularBasePos (r n : ℕ) :
    Subsingleton (HH k (UpperTriMat k r k) (n + 1)) := by
  have : Subsingleton (HH k k (n + 1)) := hhBasePos_subsingleton k n
  have : Subsingleton (Fin r → HH k k (n + 1)) := inferInstance
  exact (hhIteratedTriangularEquiv k r k (n + 1)).toEquiv.subsingleton

end BaseRingComputation

end ExoticS4.Hochschild.TriangularSplitting
