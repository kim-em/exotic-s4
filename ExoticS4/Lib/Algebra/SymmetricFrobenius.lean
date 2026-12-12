/-
Symmetric Frobenius algebras, Casimir elements, endomorphism equivalence, and Frobenius
comultiplication with compatibility for Mathlib's `Coalgebra.IsFrobenius`
(Paper F Lem. 2.2, l.1201, l.1243).
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Symmetric Frobenius Algebras and Comultiplication

Defines `SymmetricFrobeniusAlgebra R A`, dual-coordinate/dual-basis constructors,
`tensorEquivEnd`, Casimir centrality/symmetry/uniqueness, Frobenius comultiplication `frobComul`,
and compatibility with Mathlib's `Coalgebra.IsFrobenius` (Paper F Lem. 2.2, l.1201, l.1243).
-/

@[expose] public noncomputable section

namespace ExoticS4.FrobeniusKhovanovAlgebra

open TensorProduct LinearMap
open scoped Polynomial

/-! ### Section 1: Bimodule actions, contractions, and `SymmetricFrobeniusAlgebra` -/

section BimoduleActions

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Left multiplication action of `x : A` on the first tensor factor of `A ⊗[R] A`:
`u ⊗ₜ v ↦ (x * u) ⊗ₜ v`. -/
def leftAct (x : A) : A ⊗[R] A →ₗ[R] A ⊗[R] A :=
  LinearMap.rTensor A (LinearMap.mulLeft R x)

/-- Right multiplication action of `x : A` on the second tensor factor of `A ⊗[R] A`:
`u ⊗ₜ v ↦ u ⊗ₜ (v * x)`. -/
def rightAct (x : A) : A ⊗[R] A →ₗ[R] A ⊗[R] A :=
  LinearMap.lTensor A (LinearMap.mulRight R x)

/-- Contraction of the left tensor factor of `A ⊗[R] A` against `ε : A →ₗ[R] R`:
`u ⊗ₜ v ↦ ε u • v`. -/
def leftContract (ε : A →ₗ[R] R) : A ⊗[R] A →ₗ[R] A :=
  (TensorProduct.lid R A).toLinearMap ∘ₗ LinearMap.rTensor A ε

/-- Contraction of the right tensor factor of `A ⊗[R] A` against `ε : A →ₗ[R] R`:
`u ⊗ₜ v ↦ ε v • u`. -/
def rightContract (ε : A →ₗ[R] R) : A ⊗[R] A →ₗ[R] A :=
  (TensorProduct.rid R A).toLinearMap ∘ₗ LinearMap.lTensor A ε

@[simp]
theorem leftAct_tmul (x u v : A) :
    leftAct (R := R) x (u ⊗ₜ[R] v) = (x * u) ⊗ₜ[R] v :=
  rfl

@[simp]
theorem rightAct_tmul (x u v : A) :
    rightAct (R := R) x (u ⊗ₜ[R] v) = u ⊗ₜ[R] (v * x) :=
  rfl

@[simp]
theorem leftContract_tmul (ε : A →ₗ[R] R) (u v : A) :
    leftContract ε (u ⊗ₜ[R] v) = ε u • v :=
  rfl

@[simp]
theorem rightContract_tmul (ε : A →ₗ[R] R) (u v : A) :
    rightContract ε (u ⊗ₜ[R] v) = ε v • u :=
  rfl

@[simp]
theorem leftAct_one : leftAct (R := R) (1 : A) = LinearMap.id := by
  ext u v
  simp

@[simp]
theorem rightAct_one : rightAct (R := R) (1 : A) = LinearMap.id := by
  ext u v
  simp

@[simp]
theorem leftAct_zero : leftAct (R := R) (0 : A) = 0 := by
  ext u v
  simp

@[simp]
theorem rightAct_zero : rightAct (R := R) (0 : A) = 0 := by
  ext u v
  simp

theorem leftAct_add (x y : A) (w : A ⊗[R] A) :
    leftAct (R := R) (x + y) w = leftAct (R := R) x w + leftAct (R := R) y w := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp [add_mul, TensorProduct.add_tmul]
  | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]; abel

theorem leftAct_sub (x y : A) (w : A ⊗[R] A) :
    leftAct (R := R) (x - y) w = leftAct (R := R) x w - leftAct (R := R) y w := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp [sub_mul, TensorProduct.sub_tmul]
  | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]; abel

theorem rightAct_add (x y : A) (w : A ⊗[R] A) :
    rightAct (R := R) (x + y) w = rightAct (R := R) x w + rightAct (R := R) y w := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp [mul_add, TensorProduct.tmul_add]
  | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]; abel

theorem leftAct_smul (r : R) (x : A) (w : A ⊗[R] A) :
    leftAct (R := R) (r • x) w = r • leftAct (R := R) x w := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp [TensorProduct.smul_tmul']
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂, smul_add]

theorem rightAct_smul (r : R) (x : A) (w : A ⊗[R] A) :
    rightAct (R := R) (r • x) w = r • rightAct (R := R) x w := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp [TensorProduct.tmul_smul]
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂, smul_add]

theorem leftAct_mul (x y : A) (w : A ⊗[R] A) :
    leftAct (R := R) (x * y) w = leftAct (R := R) x (leftAct (R := R) y w) := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp [mul_assoc]
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]

theorem rightAct_mul (x y : A) (w : A ⊗[R] A) :
    rightAct (R := R) (x * y) w = rightAct (R := R) y (rightAct (R := R) x w) := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp [mul_assoc]
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]

theorem leftAct_rightAct_comm (x y : A) (w : A ⊗[R] A) :
    leftAct (R := R) x (rightAct (R := R) y w) = rightAct (R := R) y (leftAct (R := R) x w) := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]

theorem mul'_leftAct (x : A) (w : A ⊗[R] A) :
    LinearMap.mul' R A (leftAct (R := R) x w) = x * LinearMap.mul' R A w := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp [mul_assoc]
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂, mul_add]

theorem mul'_rightAct (x : A) (w : A ⊗[R] A) :
    LinearMap.mul' R A (rightAct (R := R) x w) = LinearMap.mul' R A w * x := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp [mul_assoc]
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂, add_mul]

theorem leftContract_comm (ε : A →ₗ[R] R) (w : A ⊗[R] A) :
    leftContract ε (TensorProduct.comm R A A w) = rightContract ε w := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]

theorem rightContract_comm (ε : A →ₗ[R] R) (w : A ⊗[R] A) :
    rightContract ε (TensorProduct.comm R A A w) = leftContract ε w := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]

theorem leftContract_rightAct (ε : A →ₗ[R] R) (x : A) (w : A ⊗[R] A) :
    leftContract ε (rightAct (R := R) x w) = leftContract ε w * x := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂, add_mul]

theorem rightContract_leftAct (ε : A →ₗ[R] R) (x : A) (w : A ⊗[R] A) :
    rightContract ε (leftAct (R := R) x w) = x * rightContract ε w := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂, mul_add]

/-- The `R`-linear map `x ↦ leftAct x w` for a fixed tensor `w : A ⊗[R] A`. -/
def leftActMap (w : A ⊗[R] A) : A →ₗ[R] A ⊗[R] A where
  toFun x := leftAct (R := R) x w
  map_add' x y := leftAct_add x y w
  map_smul' r x := by simpa using leftAct_smul r x w

/-- The `R`-linear map `x ↦ rightAct x w` for a fixed tensor `w : A ⊗[R] A`. -/
def rightActMap (w : A ⊗[R] A) : A →ₗ[R] A ⊗[R] A where
  toFun x := rightAct (R := R) x w
  map_add' x y := rightAct_add x y w
  map_smul' r x := by simpa using rightAct_smul r x w

@[simp]
theorem leftActMap_apply (w : A ⊗[R] A) (x : A) :
    leftActMap w x = leftAct (R := R) x w :=
  rfl

@[simp]
theorem rightActMap_apply (w : A ⊗[R] A) (x : A) :
    rightActMap w x = rightAct (R := R) x w :=
  rfl

end BimoduleActions

/-- A **symmetric Frobenius algebra** over a commutative ring `R` is an associative `R`-algebra
`A` equipped with a symmetric trace/counit `counit : A →ₗ[R] R` and a Casimir element
`casimirElem : A ⊗[R] A` satisfying the left and right dual-coordinate (snake) identities:
if `casimirElem = ∑ uᵢ ⊗ vᵢ`, then `∑ ε(x * uᵢ) • vᵢ = x` and `∑ ε(vᵢ * x) • uᵢ = x` for all
`x : A`.

This basis-free presentation works over any commutative ring `R` and any finite projective
symmetric Frobenius `R`-algebra `A`, while remaining universe-polymorphic without introducing an
extra basis-index universe parameter. -/
structure SymmetricFrobeniusAlgebra (R A : Type*) [CommRing R] [Ring A] [Algebra R A] where
  /-- The trace / Frobenius counit `ε : A →ₗ[R] R`. -/
  counit : A →ₗ[R] R
  /-- The Casimir element `c = ∑ uᵢ ⊗ₜ vᵢ ∈ A ⊗[R] A`. -/
  casimirElem : A ⊗[R] A
  /-- Symmetry of the trace: `ε(x * y) = ε(y * x)`. -/
  counit_mul_comm : ∀ x y : A, counit (x * y) = counit (y * x)
  /-- Left snake / dual-coordinate identity: `∑ ε(x * uᵢ) • vᵢ = x`. -/
  leftContract_leftAct_casimir : ∀ x : A,
    leftContract counit (leftAct (R := R) x casimirElem) = x
  /-- Right snake / dual-coordinate identity: `∑ ε(vᵢ * x) • uᵢ = x`. -/
  rightContract_rightAct_casimir : ∀ x : A,
    rightContract counit (rightAct (R := R) x casimirElem) = x

namespace SymmetricFrobeniusAlgebra

section Constructors

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Construct a `SymmetricFrobeniusAlgebra` from a finite dual-coordinate system
`(s, u, v)` satisfying `∑ i ∈ s, ε (x * u i) • v i = x` and
`∑ i ∈ s, ε (v i * x) • u i = x`. -/
def ofDualCoords {ι : Type*} (s : Finset ι) (u v : ι → A) (ε : A →ₗ[R] R)
    (hcomm : ∀ x y : A, ε (x * y) = ε (y * x))
    (hleft : ∀ x : A, ∑ i ∈ s, ε (x * u i) • v i = x)
    (hright : ∀ x : A, ∑ i ∈ s, ε (v i * x) • u i = x) :
    SymmetricFrobeniusAlgebra R A where
  counit := ε
  casimirElem := ∑ i ∈ s, u i ⊗ₜ[R] v i
  counit_mul_comm := hcomm
  leftContract_leftAct_casimir x := by
    simpa [map_sum] using hleft x
  rightContract_rightAct_casimir x := by
    simpa [map_sum] using hright x

@[simp]
theorem ofDualCoords_counit {ι : Type*} (s : Finset ι) (u v : ι → A) (ε : A →ₗ[R] R)
    (hcomm hleft hright) :
    (ofDualCoords s u v ε hcomm hleft hright).counit = ε :=
  rfl

@[simp]
theorem ofDualCoords_casimirElem {ι : Type*} (s : Finset ι) (u v : ι → A) (ε : A →ₗ[R] R)
    (hcomm hleft hright) :
    (ofDualCoords s u v ε hcomm hleft hright).casimirElem = ∑ i ∈ s, u i ⊗ₜ[R] v i :=
  rfl

/-- Construct a `SymmetricFrobeniusAlgebra` from a finite `R`-basis `b : Module.Basis ι R A`,
a symmetric trace `ε : A →ₗ[R] R`, and a biorthogonal dual family `bDual : ι → A` satisfying
`ε (b i * bDual j) = if i = j then 1 else 0`.

Over any commutative ring `R`, the right inverse relation `G * M = 1` for the Gram matrix `G`
automatically implies `M * G = 1` via `mul_eq_one_comm`, yielding both snake identities. -/
def ofDualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R A) (bDual : ι → A) (ε : A →ₗ[R] R)
    (hcomm : ∀ x y : A, ε (x * y) = ε (y * x))
    (hdual : ∀ i j : ι, ε (b i * bDual j) = if i = j then 1 else 0) :
    SymmetricFrobeniusAlgebra R A := by
  refine ofDualCoords Finset.univ bDual b ε hcomm ?_ ?_
  · intro x
    let L : A →ₗ[R] A :=
      leftContract ε ∘ₗ leftActMap (∑ i : ι, bDual i ⊗ₜ[R] b i)
    have hL : L = LinearMap.id := by
      refine b.ext fun j => ?_
      simp [L, map_sum, hdual]
    have hx := LinearMap.congr_fun hL x
    simpa [L, map_sum] using hx
  · intro x
    let G : Matrix ι ι R := Matrix.of fun j k => ε (b j * b k)
    let M : Matrix ι ι R := Matrix.of fun k i => b.repr (bDual i) k
    have hGM : G * M = 1 := by
      ext j i
      simp only [Matrix.mul_apply, G, M, Matrix.of_apply, Matrix.one_apply]
      calc
        ∑ k : ι, ε (b j * b k) * b.repr (bDual i) k
            = ∑ k : ι, ε (b j * (b.repr (bDual i) k • b k)) := by
              congr 1; ext k
              rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
        _ = ε (b j * ∑ k : ι, b.repr (bDual i) k • b k) := by
              rw [Finset.mul_sum, map_sum]
        _ = ε (b j * bDual i) := by rw [b.sum_repr]
        _ = if j = i then 1 else 0 := hdual j i
    have hMG : M * G = 1 := _root_.mul_eq_one_comm.mp hGM
    let Rmap : A →ₗ[R] A :=
      rightContract ε ∘ₗ rightActMap (∑ i : ι, bDual i ⊗ₜ[R] b i)
    have hR : Rmap = LinearMap.id := by
      refine b.ext fun j => ?_
      simp only [Rmap, LinearMap.comp_apply, rightActMap_apply, map_sum, rightAct_tmul,
        rightContract_tmul, LinearMap.id_apply]
      calc
        ∑ i : ι, ε (b i * b j) • bDual i
            = ∑ i : ι, ε (b i * b j) • ∑ k : ι, b.repr (bDual i) k • b k := by
              congr 1; ext i; rw [b.sum_repr]
        _ = ∑ k : ι, (∑ i : ι, b.repr (bDual i) k * ε (b i * b j)) • b k := by
              simp_rw [Finset.smul_sum, smul_smul]
              rw [Finset.sum_comm]
              congr 1; ext k
              rw [Finset.sum_smul]
              congr 1; ext i
              rw [mul_comm]
        _ = ∑ k : ι, (if k = j then (1 : R) else 0) • b k := by
              congr 1; ext k
              have hkj := congr_fun (congr_fun hMG k) j
              simpa [Matrix.mul_apply, M, G, Matrix.of_apply, Matrix.one_apply] using
                congrArg (· • b k) hkj
        _ = b j := by simp
    have hx := LinearMap.congr_fun hR x
    simpa [Rmap, map_sum] using hx

@[simp]
theorem ofDualBasis_counit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R A) (bDual : ι → A) (ε : A →ₗ[R] R) (hcomm hdual) :
    (ofDualBasis b bDual ε hcomm hdual).counit = ε :=
  rfl

@[simp]
theorem ofDualBasis_casimirElem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R A) (bDual : ι → A) (ε : A →ₗ[R] R) (hcomm hdual) :
    (ofDualBasis b bDual ε hcomm hdual).casimirElem = ∑ i : ι, bDual i ⊗ₜ[R] b i :=
  rfl

end Constructors

/-! ### Section 2: Pairing, endomorphism equivalence, and Casimir properties -/

section CoreTheory

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable (F : SymmetricFrobeniusAlgebra R A)

/-- The canonical Frobenius bilinear pairing `β(x, y) = ε(x * y)`. -/
def frobPairing : A →ₗ[R] A →ₗ[R] R :=
  LinearMap.mk₂ R (fun x y => F.counit (x * y))
    (fun x₁ x₂ y => by rw [add_mul, map_add])
    (fun r x y => by rw [smul_mul_assoc, map_smul])
    (fun x y₁ y₂ => by rw [mul_add, map_add])
    (fun r x y => by rw [mul_smul_comm, map_smul])

@[simp]
theorem frobPairing_apply (x y : A) : F.frobPairing x y = F.counit (x * y) :=
  rfl

theorem frobPairing_symm (x y : A) : F.frobPairing x y = F.frobPairing y x :=
  F.counit_mul_comm x y

theorem frobPairing_assoc (x y z : A) :
    F.frobPairing (x * y) z = F.frobPairing x (y * z) := by
  simp [mul_assoc]

theorem frobPairing_left_mul_eq_right_mul (a x y : A) :
    F.frobPairing (a * x) y = F.frobPairing x (y * a) := by
  rw [frobPairing_apply, frobPairing_apply, mul_assoc, F.counit_mul_comm, mul_assoc]

theorem leftContract_casimir :
    leftContract F.counit F.casimirElem = 1 := by
  simpa using F.leftContract_leftAct_casimir 1

theorem rightContract_casimir :
    rightContract F.counit F.casimirElem = 1 := by
  simpa using F.rightContract_rightAct_casimir 1

/-- The canonical `R`-linear map `A ⊗[R] A →ₗ[R] Module.End R A` sending
`u ⊗ₜ v` to `x ↦ ε(x * u) • v`. -/
def tensorToEnd : A ⊗[R] A →ₗ[R] Module.End R A :=
  TensorProduct.lift
    { toFun := fun u =>
        { toFun := fun v => (F.frobPairing.flip u).smulRight v
          map_add' := fun v₁ v₂ => by ext x; simp [smul_add]
          map_smul' := fun r v => by
            ext x
            simp only [LinearMap.smulRight_apply, LinearMap.flip_apply, frobPairing_apply,
              RingHom.id_apply, LinearMap.smul_apply]
            exact smul_comm (F.counit (x * u)) r v }
      map_add' := fun u₁ u₂ => by ext v x; simp [add_smul]
      map_smul' := fun r u => by
        ext v x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smulRight_apply,
          map_smul, RingHom.id_apply]
        exact mul_smul r (F.counit (x * u)) v }

@[simp]
theorem tensorToEnd_tmul (u v x : A) :
    F.tensorToEnd (u ⊗ₜ[R] v) x = F.counit (x * u) • v :=
  rfl

/-- Applying `tensorToEnd w` to `x` equals `leftContract F.counit (leftAct x w)`. -/
theorem tensorToEnd_apply (w : A ⊗[R] A) (x : A) :
    F.tensorToEnd w x = leftContract F.counit (leftAct (R := R) x w) := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp
  | add w₁ w₂ h₁ h₂ =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, h₁, h₂]

@[simp]
theorem tensorToEnd_casimirElem : F.tensorToEnd F.casimirElem = LinearMap.id := by
  ext x
  rw [tensorToEnd_apply]
  exact F.leftContract_leftAct_casimir x

/-- The inverse `R`-linear map `Module.End R A →ₗ[R] A ⊗[R] A` sending `f` to
`(id ⊗ f) casimirElem`. -/
def endToTensor : Module.End R A →ₗ[R] A ⊗[R] A where
  toFun f := LinearMap.lTensor A f F.casimirElem
  map_add' f g := by
    have h : ∀ w : A ⊗[R] A,
        LinearMap.lTensor A (f + g) w =
          LinearMap.lTensor A f w + LinearMap.lTensor A g w := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul u v => simp
      | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]; abel
    exact h F.casimirElem
  map_smul' r f := by
    have h : ∀ w : A ⊗[R] A,
        LinearMap.lTensor A (r • f) w = r • LinearMap.lTensor A f w := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul u v => simp
      | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, smul_add]
    exact h F.casimirElem

@[simp]
theorem endToTensor_apply (f : Module.End R A) :
    F.endToTensor f = LinearMap.lTensor A f F.casimirElem :=
  rfl

theorem endToTensor_tensorToEnd (w : A ⊗[R] A) :
    F.endToTensor (F.tensorToEnd w) = w := by
  induction w using TensorProduct.inductionOn with
  | tmul a b =>
    have hstep : ∀ z : A ⊗[R] A,
        LinearMap.lTensor A (F.tensorToEnd (a ⊗ₜ[R] b)) z =
          rightContract F.counit (rightAct (R := R) a z) ⊗ₜ[R] b := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      | add z₁ z₂ h₁ h₂ =>
        simp [h₁, h₂, TensorProduct.add_tmul]
    rw [endToTensor_apply, hstep, F.rightContract_rightAct_casimir]
  | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]

theorem tensorToEnd_endToTensor (f : Module.End R A) :
    F.tensorToEnd (F.endToTensor f) = f := by
  ext x
  rw [tensorToEnd_apply, endToTensor_apply]
  have hstep : ∀ z : A ⊗[R] A,
      leftContract F.counit (leftAct (R := R) x (LinearMap.lTensor A f z)) =
        f (leftContract F.counit (leftAct (R := R) x z)) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v => simp
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
  rw [hstep, F.leftContract_leftAct_casimir]

/-- Canonical `R`-linear equivalence `A ⊗[R] A ≃ₗ[R] Module.End R A` induced by the
nondegenerate Frobenius pairing. -/
def tensorEquivEnd : A ⊗[R] A ≃ₗ[R] Module.End R A :=
  LinearEquiv.ofLinearMap F.tensorToEnd F.endToTensor
    (LinearMap.ext F.tensorToEnd_endToTensor)
    (LinearMap.ext F.endToTensor_tensorToEnd)

theorem tensorToEnd_injective : Function.Injective F.tensorToEnd :=
  F.tensorEquivEnd.injective

/-- **Uniqueness of the Casimir element (left form)**: any tensor `c` satisfying the left snake
identity coincides with `F.casimirElem`. -/
theorem casimirElem_unique_left {c : A ⊗[R] A}
    (hc : ∀ x : A, leftContract F.counit (leftAct (R := R) x c) = x) :
    c = F.casimirElem := by
  apply F.tensorToEnd_injective
  ext x
  rw [tensorToEnd_apply, hc, tensorToEnd_casimirElem, LinearMap.id_apply]

/-- **Frobenius centrality of the Casimir element**: for every `a : A`,
`leftAct a F.casimirElem = rightAct a F.casimirElem`, i.e. `∑ (a * uᵢ) ⊗ vᵢ = ∑ uᵢ ⊗ (vᵢ * a)`. -/
theorem leftAct_casimirElem_eq_rightAct (a : A) :
    leftAct (R := R) a F.casimirElem = rightAct (R := R) a F.casimirElem := by
  apply F.tensorToEnd_injective
  ext x
  rw [tensorToEnd_apply, tensorToEnd_apply, ← leftAct_mul, F.leftContract_leftAct_casimir,
    leftAct_rightAct_comm, leftContract_rightAct, F.leftContract_leftAct_casimir]

/-- **Symmetry of the Casimir element**: swapping tensor factors leaves `F.casimirElem` fixed,
reflecting the symmetry `ε(x * y) = ε(y * x)` of the Frobenius trace. -/
theorem comm_casimirElem :
    TensorProduct.comm R A A F.casimirElem = F.casimirElem := by
  apply F.casimirElem_unique_left
  intro x
  have hstep : ∀ z : A ⊗[R] A,
      leftContract F.counit (leftAct (R := R) x (TensorProduct.comm R A A z)) =
        rightContract F.counit (rightAct (R := R) x z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      simp [F.counit_mul_comm]
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
  rw [hstep, F.rightContract_rightAct_casimir]

/-- **Uniqueness of the Casimir element (right form)**: any tensor `c` satisfying the right snake
identity coincides with `F.casimirElem`. -/
theorem casimirElem_unique_right {c : A ⊗[R] A}
    (hc : ∀ x : A, rightContract F.counit (rightAct (R := R) x c) = x) :
    c = F.casimirElem := by
  have hcomm : TensorProduct.comm R A A c = F.casimirElem := by
    apply F.casimirElem_unique_left
    intro x
    have hstep : ∀ z : A ⊗[R] A,
        leftContract F.counit (leftAct (R := R) x (TensorProduct.comm R A A z)) =
          rightContract F.counit (rightAct (R := R) x z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul u v => simp [F.counit_mul_comm]
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    rw [hstep, hc]
  have := congrArg (TensorProduct.comm R A A) hcomm
  simpa [F.comm_casimirElem] using this

/-- **Change-of-dual-basis invariance**: for ANY finite basis `b` and dual family `bDual`
biorthogonal with respect to `F.counit`, the Casimir element equals `∑ i, bDual i ⊗ₜ b i`
and also `∑ i, b i ⊗ₜ bDual i`. -/
theorem casimirElem_eq_sum_of_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R A) (bDual : ι → A)
    (hdual : ∀ i j : ι, F.counit (b i * bDual j) = if i = j then 1 else 0) :
    F.casimirElem = ∑ i : ι, bDual i ⊗ₜ[R] b i := by
  let F' := ofDualBasis b bDual F.counit F.counit_mul_comm hdual
  exact (F.casimirElem_unique_left F'.leftContract_leftAct_casimir).symm

theorem casimirElem_eq_sum_of_dualBasis_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R A) (bDual : ι → A)
    (hdual : ∀ i j : ι, F.counit (b i * bDual j) = if i = j then 1 else 0) :
    F.casimirElem = ∑ i : ι, b i ⊗ₜ[R] bDual i := by
  rw [← F.comm_casimirElem, F.casimirElem_eq_sum_of_dualBasis b bDual hdual, map_sum]
  simp

/-- Left nondegeneracy of the Frobenius pairing. -/
theorem frobPairing_left_nondegenerate {x : A} (h : ∀ y : A, F.frobPairing x y = 0) :
    x = 0 := by
  have hstep : ∀ z : A ⊗[R] A, leftContract F.counit (leftAct (R := R) x z) = 0 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [leftAct_tmul, leftContract_tmul]
      rw [show F.counit (x * u) = F.frobPairing x u from rfl, h u, zero_smul]
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
  rw [← F.leftContract_leftAct_casimir x, hstep]

/-- Right nondegeneracy of the Frobenius pairing. -/
theorem frobPairing_right_nondegenerate {y : A} (h : ∀ x : A, F.frobPairing x y = 0) :
    y = 0 :=
  F.frobPairing_left_nondegenerate fun x => by rw [F.frobPairing_symm]; exact h x

/-- Nondegeneracy of `F.frobPairing` as a Mathlib `LinearMap.BilinForm.Nondegenerate`. -/
theorem frobPairing_nondegenerate : F.frobPairing.Nondegenerate :=
  ⟨fun _ h => F.frobPairing_left_nondegenerate h, fun _ h => F.frobPairing_right_nondegenerate h⟩

/-- The `R`-linear self-duality equivalence `A ≃ₗ[R] Module.Dual R A` induced by `F.frobPairing`,
with inverse `f ↦ rightContract f F.casimirElem`. -/
def selfDualEquiv : A ≃ₗ[R] Module.Dual R A where
  toLinearMap := F.frobPairing
  invFun f := rightContract f F.casimirElem
  left_inv x := by
    dsimp only
    have hstep : ∀ z : A ⊗[R] A,
        rightContract (F.frobPairing x) z =
          rightContract F.counit (rightAct (R := R) x z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul u v => simp [F.counit_mul_comm]
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    exact (hstep F.casimirElem).trans (F.rightContract_rightAct_casimir x)
  right_inv f := by
    ext y
    dsimp only
    have hstep : ∀ z : A ⊗[R] A,
        F.frobPairing (rightContract f z) y =
          f (leftContract F.counit (leftAct (R := R) y z)) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        simp [F.counit_mul_comm, mul_comm]
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    exact (hstep F.casimirElem).trans (congrArg f (F.leftContract_leftAct_casimir y))

@[simp]
theorem selfDualEquiv_apply (x y : A) : F.selfDualEquiv x y = F.counit (x * y) :=
  rfl

@[simp]
theorem selfDualEquiv_symm_apply (f : Module.Dual R A) :
    F.selfDualEquiv.symm f = rightContract f F.casimirElem :=
  rfl

/-- Extensionality for `SymmetricFrobeniusAlgebra`: the counit uniquely determines the Casimir
element, so two symmetric Frobenius structures with the same counit are equal. -/
theorem ext {F₁ F₂ : SymmetricFrobeniusAlgebra R A} (h : F₁.counit = F₂.counit) : F₁ = F₂ := by
  cases F₁ with
  | mk ε₁ c₁ hc₁ hl₁ hr₁ =>
    cases F₂ with
    | mk ε₂ c₂ hc₂ hl₂ hr₂ =>
      dsimp at h
      subst h
      have hcas : c₁ = c₂ :=
        (SymmetricFrobeniusAlgebra.casimirElem_unique_left
          ⟨ε₁, c₂, hc₂, hl₂, hr₂⟩ hl₁)
      subst hcas
      rfl

end CoreTheory

/-! ### Section 3: Frobenius comultiplication, coassociativity, and `Coalgebra.IsFrobenius` -/

section Comultiplication

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable (F : SymmetricFrobeniusAlgebra R A)

/-- The **Frobenius comultiplication** `Δ : A →ₗ[R] A ⊗[R] A` defined by
`Δ(x) = leftAct x F.casimirElem = rightAct x F.casimirElem`. -/
def frobComul : A →ₗ[R] A ⊗[R] A :=
  leftActMap F.casimirElem

@[simp]
theorem frobComul_apply (x : A) :
    F.frobComul x = leftAct (R := R) x F.casimirElem :=
  rfl

theorem frobComul_eq_rightAct (x : A) :
    F.frobComul x = rightAct (R := R) x F.casimirElem :=
  F.leftAct_casimirElem_eq_rightAct x

theorem frobComul_eq_rightActMap :
    F.frobComul = rightActMap F.casimirElem :=
  LinearMap.ext F.frobComul_eq_rightAct

theorem frobComul_one : F.frobComul 1 = F.casimirElem := by
  simp

/-- Left bimodule equivariance of `frobComul`: `Δ(x * y) = leftAct x (Δ y)`. -/
theorem frobComul_mul_left (x y : A) :
    F.frobComul (x * y) = leftAct (R := R) x (F.frobComul y) := by
  simp [leftAct_mul]

/-- Right bimodule equivariance of `frobComul`: `Δ(x * y) = rightAct y (Δ x)`. -/
theorem frobComul_mul_right (x y : A) :
    F.frobComul (x * y) = rightAct (R := R) y (F.frobComul x) := by
  rw [frobComul_eq_rightAct, frobComul_eq_rightAct, rightAct_mul]

/-- Left counitality in contraction form: `(ε ⊗ id)(Δ x) = x`. -/
theorem leftContract_frobComul (x : A) :
    leftContract F.counit (F.frobComul x) = x :=
  F.leftContract_leftAct_casimir x

/-- Right counitality in contraction form: `(id ⊗ ε)(Δ x) = x`. -/
theorem rightContract_frobComul (x : A) :
    rightContract F.counit (F.frobComul x) = x := by
  rw [frobComul_eq_rightAct]
  exact F.rightContract_rightAct_casimir x

/-- Left counitality in Mathlib `Coalgebra` form: `(ε ⊗ id) ∘ Δ = (1 ⊗ ·)`. -/
theorem rTensor_counit_comp_frobComul :
    F.counit.rTensor A ∘ₗ F.frobComul = TensorProduct.mk R R A 1 := by
  ext x
  have h := congrArg (TensorProduct.lid R A).symm (F.leftContract_frobComul x)
  simpa [leftContract] using h

/-- Right counitality in Mathlib `Coalgebra` form: `(id ⊗ ε) ∘ Δ = (· ⊗ 1)`. -/
theorem lTensor_counit_comp_frobComul :
    F.counit.lTensor A ∘ₗ F.frobComul = (TensorProduct.mk R A R).flip 1 := by
  ext x
  have h := congrArg (TensorProduct.rid R A).symm (F.rightContract_frobComul x)
  simpa [rightContract] using h

/-- Helper tensor identity underlying coassociativity of `frobComul`. -/
private theorem assoc_rTensor_rightActMap (z w : A ⊗[R] A) :
    TensorProduct.assoc R A A A (LinearMap.rTensor A (rightActMap z) w) =
      (LinearMap.lTensor A (leftActMap w)) z := by
  induction z using TensorProduct.inductionOn with
  | tmul u v =>
    induction w using TensorProduct.inductionOn with
    | tmul a b => simp
    | add w₁ w₂ h₁ h₂ =>
      have hadd : leftActMap (w₁ + w₂) = leftActMap w₁ + leftActMap w₂ := by
        ext x; simp
      simp [hadd, h₁, h₂]
  | add z₁ z₂ h₁ h₂ =>
    have hadd : rightActMap (z₁ + z₂) = rightActMap z₁ + rightActMap z₂ := by
      ext x; simp
    have hr : LinearMap.rTensor A (rightActMap z₁ + rightActMap z₂) w =
        LinearMap.rTensor A (rightActMap z₁) w +
          LinearMap.rTensor A (rightActMap z₂) w := by
      clear h₁ h₂
      induction w using TensorProduct.inductionOn with
      | tmul a b => simp
      | add w₁ w₂ hw₁ hw₂ => rw [map_add, hw₁, hw₂, map_add, map_add]; abel
    rw [hadd, hr, map_add, h₁, h₂, map_add]

/-- **Coassociativity of `frobComul` on `1` (the Casimir element)**. -/
theorem frobComul_coassoc_casimir :
    TensorProduct.assoc R A A A (F.frobComul.rTensor A F.casimirElem) =
      F.frobComul.lTensor A F.casimirElem := by
  rw [show F.frobComul.rTensor A = (rightActMap F.casimirElem).rTensor A by
    rw [F.frobComul_eq_rightActMap]]
  exact assoc_rTensor_rightActMap F.casimirElem F.casimirElem

/-- **Coassociativity of `frobComul`** on every element `x : A`. -/
theorem frobComul_coassoc_apply (x : A) :
    TensorProduct.assoc R A A A (F.frobComul.rTensor A (F.frobComul x)) =
      F.frobComul.lTensor A (F.frobComul x) := by
  have h1 : ∀ w : A ⊗[R] A,
      TensorProduct.assoc R A A A (F.frobComul.rTensor A (rightAct (R := R) x w)) =
        LinearMap.lTensor A (rightAct (R := R) x)
          (TensorProduct.assoc R A A A (F.frobComul.rTensor A w)) := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul a b =>
      change TensorProduct.assoc R A A A (F.frobComul a ⊗ₜ[R] (b * x)) =
        LinearMap.lTensor A (rightAct (R := R) x)
          (TensorProduct.assoc R A A A (F.frobComul a ⊗ₜ[R] b))
      generalize F.frobComul a = t
      induction t using TensorProduct.inductionOn with
      | tmul p q => simp
      | add t₁ t₂ ht₁ ht₂ => simp [TensorProduct.add_tmul, ht₁, ht₂]
    | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]
  have h2 : ∀ w : A ⊗[R] A,
      F.frobComul.lTensor A (rightAct (R := R) x w) =
        LinearMap.lTensor A (rightAct (R := R) x) (F.frobComul.lTensor A w) := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul a b => simp [F.frobComul_mul_right]
    | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]
  rw [F.frobComul_eq_rightAct, h1, F.frobComul_coassoc_casimir, h2]

/-- **Coassociativity of `frobComul`** as an equality of linear maps. -/
theorem frobComul_coassoc :
    (TensorProduct.assoc R A A A).toLinearMap ∘ₗ F.frobComul.rTensor A ∘ₗ F.frobComul =
      F.frobComul.lTensor A ∘ₗ F.frobComul :=
  LinearMap.ext F.frobComul_coassoc_apply

/-- **Left Frobenius equation**:
`(id ⊗ m) ∘ α ∘ (Δ ⊗ id) = Δ ∘ m`. -/
theorem leftFrobenius :
    LinearMap.lTensor A (LinearMap.mul' R A) ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
        F.frobComul.rTensor A =
      F.frobComul ∘ₗ LinearMap.mul' R A := by
  refine TensorProduct.ext' fun x y => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul,
    LinearMap.mul'_apply]
  have hstep : ∀ z : A ⊗[R] A,
      LinearMap.lTensor A (LinearMap.mul' R A)
          (TensorProduct.assoc R A A A (z ⊗ₜ[R] y)) =
        rightAct (R := R) y z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v => simp
    | add z₁ z₂ h₁ h₂ => simp [TensorProduct.add_tmul, h₁, h₂]
  rw [hstep, F.frobComul_mul_right]

/-- **Right Frobenius equation**:
`(m ⊗ id) ∘ α⁻¹ ∘ (id ⊗ Δ) = Δ ∘ m`. -/
theorem rightFrobenius :
    LinearMap.rTensor A (LinearMap.mul' R A) ∘ₗ
        (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ F.frobComul.lTensor A =
      F.frobComul ∘ₗ LinearMap.mul' R A := by
  refine TensorProduct.ext' fun x y => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.lTensor_tmul,
    LinearMap.mul'_apply]
  have hstep : ∀ z : A ⊗[R] A,
      LinearMap.rTensor A (LinearMap.mul' R A)
          ((TensorProduct.assoc R A A A).symm (x ⊗ₜ[R] z)) =
        leftAct (R := R) x z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v => simp
    | add z₁ z₂ h₁ h₂ => simp [TensorProduct.tmul_add, h₁, h₂]
  rw [hstep, F.frobComul_mul_left]

/-- **Combined Frobenius equation**: `(id ⊗ m) ∘ α ∘ (Δ ⊗ id) = (m ⊗ id) ∘ α⁻¹ ∘ (id ⊗ Δ)`. -/
theorem leftFrobenius_eq_rightFrobenius :
    LinearMap.lTensor A (LinearMap.mul' R A) ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
        F.frobComul.rTensor A =
      LinearMap.rTensor A (LinearMap.mul' R A) ∘ₗ
        (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ F.frobComul.lTensor A := by
  rw [F.leftFrobenius, F.rightFrobenius]

/-- The Mathlib `Coalgebra R A` structure induced by a `SymmetricFrobeniusAlgebra R A`.
Exposed as a `def` rather than a global `instance` to avoid coalgebra diamond issues. -/
@[instance_reducible]
def toCoalgebra : Coalgebra R A where
  comul := F.frobComul
  counit := F.counit
  coassoc := F.frobComul_coassoc
  rTensor_counit_comp_comul := F.rTensor_counit_comp_frobComul
  lTensor_counit_comp_comul := F.lTensor_counit_comp_frobComul

/-- Compatibility with Mathlib's `Coalgebra.IsFrobenius`: the induced coalgebra satisfies the
Frobenius equations. -/
theorem isFrobenius_toCoalgebra :
    @Coalgebra.IsFrobenius R A _ _ _ _ _ F.toCoalgebra.toCoalgebraStruct := by
  let _ : Coalgebra R A := F.toCoalgebra
  exact ⟨F.leftFrobenius_eq_rightFrobenius⟩

/-- Every symmetric Frobenius `R`-algebra is a finitely generated `R`-module. -/
theorem finite_of_symmetricFrobenius (F : SymmetricFrobeniusAlgebra R A) : Module.Finite R A := by
  let _ : Coalgebra R A := F.toCoalgebra
  have _ : Coalgebra.IsFrobenius R A := F.isFrobenius_toCoalgebra
  infer_instance

/-- Every symmetric Frobenius `R`-algebra is a projective `R`-module. -/
theorem projective_of_symmetricFrobenius (F : SymmetricFrobeniusAlgebra R A) :
    Module.Projective R A := by
  let _ : Coalgebra R A := F.toCoalgebra
  have _ : Coalgebra.IsFrobenius R A := F.isFrobenius_toCoalgebra
  infer_instance

end Comultiplication

section CommComultiplication

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable (F : SymmetricFrobeniusAlgebra R A)

/-- For a commutative symmetric Frobenius algebra `A`, the Frobenius comultiplication is
cocommutative: `comm (Δ x) = Δ x`. -/
theorem comm_frobComul (x : A) :
    TensorProduct.comm R A A (F.frobComul x) = F.frobComul x := by
  have hstep : ∀ z : A ⊗[R] A,
      TensorProduct.comm R A A (leftAct (R := R) x z) =
        rightAct (R := R) x (TensorProduct.comm R A A z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v => simp [mul_comm]
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
  calc
    TensorProduct.comm R A A (F.frobComul x)
        = rightAct (R := R) x (TensorProduct.comm R A A F.casimirElem) := hstep F.casimirElem
    _ = rightAct (R := R) x F.casimirElem := by rw [F.comm_casimirElem]
    _ = F.frobComul x := (F.frobComul_eq_rightAct x).symm

end CommComultiplication

end SymmetricFrobeniusAlgebra

end ExoticS4.FrobeniusKhovanovAlgebra
