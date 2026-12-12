/-
Multivariate Jacobian matrix, polynomial chain rule, first-order Taylor expansion modulo
square-zero ideals, and coordinate-splitting block decompositions
(supporting Paper X §10.1, Lemma 10.1, l.6031, l.6090).
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.PNat.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Multivariate Jacobian Matrix, Chain Rule, and First-Order Taylor Expansion

Defines `jacobianMatrix`, `evalJacobian`, proves the chain rule and exact Taylor formulas
modulo `I ^ 2` and over `TrivSqZeroExt`, plus coordinate-splitting block decompositions.
-/

@[expose] public noncomputable section

namespace ExoticS4.SmoothJetBundleHensel

open scoped BigOperators
open MvPolynomial

/-! ### Section 1: Multivariate Jacobian Matrix, Chain Rule, and First-Order Taylor Expansion -/

section JacobianAndTaylor

variable {R : Type*} [CommRing R]

/-- The `m × n` Jacobian matrix of a polynomial system `F : Fin m → MvPolynomial (Fin n) R`,
with `(i, j)`-entry `∂F_i / ∂X_j`. -/
def jacobianMatrix {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) :
    Matrix (Fin m) (Fin n) (MvPolynomial (Fin n) R) :=
  Matrix.of fun i j => MvPolynomial.pderiv j (F i)

/-- Evaluation of a polynomial system `F : Fin m → MvPolynomial (Fin n) R` at a point
`a : Fin n → S` over an `R`-algebra `S`. -/
def evalSystem {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S) : Fin m → S :=
  fun i => MvPolynomial.aeval a (F i)

/-- Evaluation of the Jacobian matrix of `F` at a point `a : Fin n → S` over an `R`-algebra `S`. -/
def evalJacobian {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S) : Matrix (Fin m) (Fin n) S :=
  (jacobianMatrix F).map (MvPolynomial.aeval a)

@[simp]
theorem jacobianMatrix_apply {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (i : Fin m) (j : Fin n) :
    jacobianMatrix F i j = MvPolynomial.pderiv j (F i) :=
  rfl

@[simp]
theorem evalSystem_apply {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S) (i : Fin m) :
    evalSystem F a i = MvPolynomial.aeval a (F i) :=
  rfl

@[simp]
theorem evalJacobian_apply {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S) (i : Fin m) (j : Fin n) :
    evalJacobian F a i j = MvPolynomial.aeval a (MvPolynomial.pderiv j (F i)) :=
  rfl

@[simp]
theorem jacobianMatrix_zero {m n : ℕ} :
    jacobianMatrix (0 : Fin m → MvPolynomial (Fin n) R) = 0 := by
  ext i j
  simp [jacobianMatrix]

theorem jacobianMatrix_add {m n : ℕ} (F G : Fin m → MvPolynomial (Fin n) R) :
    jacobianMatrix (F + G) = jacobianMatrix F + jacobianMatrix G := by
  ext i j
  simp [jacobianMatrix]

theorem jacobianMatrix_neg {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) :
    jacobianMatrix (-F) = -jacobianMatrix F := by
  ext i j
  simp [jacobianMatrix]

theorem jacobianMatrix_sub {m n : ℕ} (F G : Fin m → MvPolynomial (Fin n) R) :
    jacobianMatrix (F - G) = jacobianMatrix F - jacobianMatrix G := by
  ext i j
  simp [jacobianMatrix]

theorem jacobianMatrix_smul {m n : ℕ} (r : R) (F : Fin m → MvPolynomial (Fin n) R) :
    jacobianMatrix (r • F) = r • jacobianMatrix F := by
  ext i j
  simp [jacobianMatrix]

@[simp]
theorem jacobianMatrix_C {m n : ℕ} (c : Fin m → R) :
    jacobianMatrix (fun i => MvPolynomial.C (c i) : Fin m → MvPolynomial (Fin n) R) = 0 := by
  ext i j
  simp [jacobianMatrix]

@[simp]
theorem jacobianMatrix_X {n : ℕ} :
    jacobianMatrix (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) R)) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [jacobianMatrix]
  · simp [jacobianMatrix, h]

theorem evalSystem_comp {m n : ℕ} {S T : Type*} [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (φ : S →ₐ[R] T)
    (F : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S) :
    evalSystem F (φ ∘ a) = φ ∘ evalSystem F a := by
  ext i
  exact (MvPolynomial.comp_aeval_apply a φ (F i)).symm

theorem evalJacobian_comp {m n : ℕ} {S T : Type*} [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (φ : S →ₐ[R] T)
    (F : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S) :
    evalJacobian F (φ ∘ a) = (evalJacobian F a).map φ := by
  ext i j
  exact (MvPolynomial.comp_aeval_apply a φ (MvPolynomial.pderiv j (F i))).symm

theorem evalJacobian_add {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F G : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S) :
    evalJacobian (F + G) a = evalJacobian F a + evalJacobian G a := by
  ext i j
  simp [evalJacobian]

theorem evalJacobian_sub {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F G : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S) :
    evalJacobian (F - G) a = evalJacobian F a - evalJacobian G a := by
  ext i j
  simp [evalJacobian]

/-- Multivariate chain rule for `MvPolynomial.pderiv` and polynomial substitution
`MvPolynomial.aeval`: `∂_j (p(g_1, ..., g_k)) = ∑ l, (∂_l p)(g_1, ..., g_k) * ∂_j (g_l)`. -/
theorem pderiv_aeval {k n : ℕ} (g : Fin k → MvPolynomial (Fin n) R)
    (p : MvPolynomial (Fin k) R) (j : Fin n) :
    MvPolynomial.pderiv j (MvPolynomial.aeval g p) =
      ∑ l : Fin k,
        MvPolynomial.aeval g (MvPolynomial.pderiv l p) * MvPolynomial.pderiv j (g l) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p l hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_mul, hp, Finset.sum_mul]
    have hX : ∀ t : Fin k,
        MvPolynomial.aeval g (p * MvPolynomial.pderiv t (MvPolynomial.X l)) *
          MvPolynomial.pderiv j (g t) =
        if t = l then MvPolynomial.aeval g p * MvPolynomial.pderiv j (g l) else 0 := by
      intro t
      by_cases ht : t = l
      · subst ht
        simp
      · simp [MvPolynomial.pderiv_X_of_ne (Ne.symm ht), ht]
    calc
      (∑ t : Fin k,
          MvPolynomial.aeval g (MvPolynomial.pderiv t p) * MvPolynomial.pderiv j (g t) * g l) +
        MvPolynomial.aeval g p * MvPolynomial.pderiv j (g l)
          = (∑ t : Fin k,
              MvPolynomial.aeval g (MvPolynomial.pderiv t p) * g l *
                MvPolynomial.pderiv j (g t)) +
            ∑ t : Fin k,
              (if t = l then MvPolynomial.aeval g p * MvPolynomial.pderiv j (g l) else 0) := by
            congr 1
            · apply Finset.sum_congr rfl
              intro t _
              ring
            · simp
      _ = ∑ t : Fin k,
            (MvPolynomial.aeval g (MvPolynomial.pderiv t p) * g l * MvPolynomial.pderiv j (g t) +
              MvPolynomial.aeval g (p * MvPolynomial.pderiv t (MvPolynomial.X l)) *
                MvPolynomial.pderiv j (g t)) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro t _
            rw [hX t]
      _ = ∑ t : Fin k,
            (MvPolynomial.aeval g (MvPolynomial.pderiv t p) * g l +
              MvPolynomial.aeval g (p * MvPolynomial.pderiv t (MvPolynomial.X l))) *
              MvPolynomial.pderiv j (g t) := by
            apply Finset.sum_congr rfl
            intro t _
            ring
      _ = ∑ t : Fin k,
            MvPolynomial.aeval g
              (MvPolynomial.pderiv t p * MvPolynomial.X l +
                p * MvPolynomial.pderiv t (MvPolynomial.X l)) *
              MvPolynomial.pderiv j (g t) := by
            apply Finset.sum_congr rfl
            intro t _
            rw [map_add, map_mul, map_mul, MvPolynomial.aeval_X]

/-- Matrix chain rule for `jacobianMatrix` under polynomial composition `F ∘ g`. -/
theorem jacobianMatrix_comp {m k n : ℕ}
    (F : Fin m → MvPolynomial (Fin k) R) (g : Fin k → MvPolynomial (Fin n) R) :
    jacobianMatrix (fun i => MvPolynomial.aeval g (F i)) =
      (jacobianMatrix F).map (MvPolynomial.aeval g) * jacobianMatrix g := by
  ext i j
  simp [jacobianMatrix, Matrix.mul_apply, pderiv_aeval]

/-- Chain rule for evaluated Jacobian matrices `J(F ∘ g)(a) = J(F)(g(a)) * J(g)(a)`. -/
theorem evalJacobian_comp_poly {m k n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin k) R) (g : Fin k → MvPolynomial (Fin n) R)
    (a : Fin n → S) :
    evalJacobian (fun i => MvPolynomial.aeval g (F i)) a =
      evalJacobian F (evalSystem g a) * evalJacobian g a := by
  ext i j
  simp only [evalJacobian, Matrix.map_apply, jacobianMatrix_comp, Matrix.mul_apply,
    map_sum, map_mul, jacobianMatrix_apply]
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  exact MvPolynomial.comp_aeval_apply g (MvPolynomial.aeval a) (MvPolynomial.pderiv l (F i))

/-- The increment ideal `(H_0, ..., H_{n-1})` inside `MvPolynomial (Fin n ⊕ Fin n) R`, where
`Sum.inl j` are the base variables `X_j` and `Sum.inr j` are the increment variables `H_j`. -/
def incrementIdeal (R : Type*) [CommRing R] (n : ℕ) :
    Ideal (MvPolynomial (Fin n ⊕ Fin n) R) :=
  Ideal.span
    (Set.range fun j : Fin n => (MvPolynomial.X (Sum.inr j) : MvPolynomial (Fin n ⊕ Fin n) R))

theorem X_inr_mem_incrementIdeal {n : ℕ} (j : Fin n) :
    (MvPolynomial.X (Sum.inr j) : MvPolynomial (Fin n ⊕ Fin n) R) ∈ incrementIdeal R n :=
  Ideal.subset_span ⟨j, rfl⟩

/-- **Universal polynomial Taylor identity**: in `MvPolynomial (Fin n ⊕ Fin n) R`,
`p(X + H) - p(X) - ∑ j, (∂_j p)(X) * H_j` lies in the square of the increment ideal `(H)^2`. -/
theorem mvPoly_taylor_in_mvPoly {n : ℕ} (p : MvPolynomial (Fin n) R) :
    MvPolynomial.aeval
        (fun j : Fin n =>
          (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin n) R) +
            MvPolynomial.X (Sum.inr j)) p -
      MvPolynomial.rename Sum.inl p -
      ∑ j : Fin n,
        MvPolynomial.rename Sum.inl (MvPolynomial.pderiv j p) *
          MvPolynomial.X (Sum.inr j) ∈
      incrementIdeal R n ^ 2 := by
  set I := incrementIdeal R n
  set φ : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n ⊕ Fin n) R :=
    MvPolynomial.aeval (fun j => MvPolynomial.X (Sum.inl j) + MvPolynomial.X (Sum.inr j))
  set ι : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n ⊕ Fin n) R :=
    MvPolynomial.rename Sum.inl
  change φ p - ι p - ∑ j : Fin n, ι (MvPolynomial.pderiv j p) * MvPolynomial.X (Sum.inr j) ∈ I ^ 2
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp [φ, ι]
  | add p q hp hq =>
    have hsum :
        φ (p + q) - ι (p + q) -
            ∑ j : Fin n, ι (MvPolynomial.pderiv j (p + q)) * MvPolynomial.X (Sum.inr j) =
          (φ p - ι p - ∑ j : Fin n, ι (MvPolynomial.pderiv j p) * MvPolynomial.X (Sum.inr j)) +
          (φ q - ι q - ∑ j : Fin n, ι (MvPolynomial.pderiv j q) * MvPolynomial.X (Sum.inr j)) := by
      simp only [map_add, add_mul, Finset.sum_add_distrib]
      ring
    rw [hsum]
    exact Ideal.add_mem _ hp hq
  | mul_X p k hp =>
    set r := φ p - ι p - ∑ j : Fin n, ι (MvPolynomial.pderiv j p) * MvPolynomial.X (Sum.inr j)
    have hφp :
        φ p =
          ι p + (∑ j : Fin n, ι (MvPolynomial.pderiv j p) * MvPolynomial.X (Sum.inr j)) + r := by
      simp only [r]
      ring
    have hlin :
        ∑ j : Fin n, ι (MvPolynomial.pderiv j (p * MvPolynomial.X k)) * MvPolynomial.X (Sum.inr j) =
          (∑ j : Fin n, ι (MvPolynomial.pderiv j p) * MvPolynomial.X (Sum.inr j)) *
            MvPolynomial.X (Sum.inl k) +
          ι p * MvPolynomial.X (Sum.inr k) := by
      have hterm : ∀ j : Fin n,
          ι (MvPolynomial.pderiv j (p * MvPolynomial.X k)) * MvPolynomial.X (Sum.inr j) =
            ι (MvPolynomial.pderiv j p) * MvPolynomial.X (Sum.inr j) * MvPolynomial.X (Sum.inl k) +
              if j = k then ι p * MvPolynomial.X (Sum.inr k) else 0 := by
        intro j
        rw [MvPolynomial.pderiv_mul]
        by_cases hj : j = k
        · subst hj
          simp only [MvPolynomial.pderiv_X_self, mul_one, map_add, map_mul, ι,
            MvPolynomial.rename_X, ↓reduceIte]
          ring
        · simp only [MvPolynomial.pderiv_X_of_ne (Ne.symm hj), mul_zero, add_zero, map_mul, ι,
            MvPolynomial.rename_X, hj, ↓reduceIte]
          ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.sum_mul]
    have hdecomp :
        φ (p * MvPolynomial.X k) - ι (p * MvPolynomial.X k) -
            ∑ j : Fin n,
              ι (MvPolynomial.pderiv j (p * MvPolynomial.X k)) * MvPolynomial.X (Sum.inr j) =
          (∑ j : Fin n,
              ι (MvPolynomial.pderiv j p) *
                (MvPolynomial.X (Sum.inr j) * MvPolynomial.X (Sum.inr k))) +
            r * (MvPolynomial.X (Sum.inl k) + MvPolynomial.X (Sum.inr k)) := by
      rw [hlin, map_mul, map_mul]
      have hφX : φ (MvPolynomial.X k) = MvPolynomial.X (Sum.inl k) + MvPolynomial.X (Sum.inr k) :=
        MvPolynomial.aeval_X _ k
      have hιX : ι (MvPolynomial.X k) = MvPolynomial.X (Sum.inl k) :=
        MvPolynomial.rename_X _ k
      rw [hφX, hιX, hφp]
      have hsum_mul :
          (∑ j : Fin n, ι (MvPolynomial.pderiv j p) * MvPolynomial.X (Sum.inr j)) *
              MvPolynomial.X (Sum.inr k) =
            ∑ j : Fin n,
              ι (MvPolynomial.pderiv j p) *
                (MvPolynomial.X (Sum.inr j) * MvPolynomial.X (Sum.inr k)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [← hsum_mul]
      ring
    rw [hdecomp]
    apply Ideal.add_mem
    · apply Ideal.sum_mem
      intro j _
      rw [sq]
      exact Ideal.mul_mem_left _ _
        (Ideal.mul_mem_mul (X_inr_mem_incrementIdeal j) (X_inr_mem_incrementIdeal k))
    · exact Ideal.mul_mem_right _ _ hp

/-- **First-order multivariate Taylor expansion modulo `I ^ 2`**: for any ideal `I` of an
`R`-algebra `S` and increment `h : Fin n → S` with `∀ j, h j ∈ I`,
`p(a + h) - p(a) - ∑ j, (∂_j p)(a) * h_j ∈ I ^ 2`. -/
theorem mvPoly_taylor_mod_ideal_sq {n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (p : MvPolynomial (Fin n) R) (a h : Fin n → S) (hh : ∀ j, h j ∈ I) :
    MvPolynomial.aeval (a + h) p - MvPolynomial.aeval a p -
      ∑ j : Fin n, MvPolynomial.aeval a (MvPolynomial.pderiv j p) * h j ∈ I ^ 2 := by
  let ψ : MvPolynomial (Fin n ⊕ Fin n) R →ₐ[R] S :=
    MvPolynomial.aeval (Sum.elim a h)
  have hmap : Ideal.map ψ.toRingHom (incrementIdeal R n) ≤ I := by
    rw [incrementIdeal, Ideal.map_span]
    rw [Ideal.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    simpa [ψ] using hh j
  have hmap2 : Ideal.map ψ.toRingHom (incrementIdeal R n ^ 2) ≤ I ^ 2 := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono hmap 2
  have hmem := hmap2 (Ideal.mem_map_of_mem ψ.toRingHom (mvPoly_taylor_in_mvPoly p))
  have hcomp1 :
      ψ (MvPolynomial.aeval
          (fun j : Fin n =>
            (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin n) R) +
              MvPolynomial.X (Sum.inr j)) p) =
        MvPolynomial.aeval (a + h) p := by
    rw [MvPolynomial.comp_aeval_apply]
    congr 1
    ext j
    simp [ψ]
  have hcomp2 : ∀ q : MvPolynomial (Fin n) R,
      ψ (MvPolynomial.rename Sum.inl q) = MvPolynomial.aeval a q := by
    intro q
    simp [ψ, MvPolynomial.aeval_rename]
  have heq :
      ψ (MvPolynomial.aeval
            (fun j : Fin n =>
              (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin n) R) +
                MvPolynomial.X (Sum.inr j)) p -
          MvPolynomial.rename Sum.inl p -
          ∑ j : Fin n,
            MvPolynomial.rename Sum.inl (MvPolynomial.pderiv j p) *
              MvPolynomial.X (Sum.inr j)) =
        MvPolynomial.aeval (a + h) p - MvPolynomial.aeval a p -
          ∑ j : Fin n, MvPolynomial.aeval a (MvPolynomial.pderiv j p) * h j := by
    simp only [map_sub, map_sum, map_mul, hcomp1, hcomp2]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp [ψ]
  rwa [← heq]

/-- Vectorized first-order Taylor expansion modulo `I ^ 2` for a polynomial system `F`. -/
theorem evalSystem_taylor_mod_ideal_sq {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (F : Fin m → MvPolynomial (Fin n) R) (a h : Fin n → S) (hh : ∀ j, h j ∈ I)
    (i : Fin m) :
    evalSystem F (a + h) i - evalSystem F a i - (evalJacobian F a).mulVec h i ∈ I ^ 2 := by
  simpa [evalSystem, evalJacobian, Matrix.mulVec, dotProduct] using
    mvPoly_taylor_mod_ideal_sq I (F i) a h hh

/-- If `a' - a ∈ I`, then `p(a') - p(a) ∈ I` for every polynomial `p`. -/
theorem aeval_sub_mem_of_sub_mem {n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (p : MvPolynomial (Fin n) R) {a a' : Fin n → S} (ha : ∀ j, a' j - a j ∈ I) :
    MvPolynomial.aeval a' p - MvPolynomial.aeval a p ∈ I := by
  have h1 := mvPoly_taylor_mod_ideal_sq I p a (a' - a) ha
  have hle : I ^ 2 ≤ I := by
    rw [sq]
    exact Ideal.mul_le_left
  have h2 : MvPolynomial.aeval (a + (a' - a)) p - MvPolynomial.aeval a p -
      ∑ j : Fin n, MvPolynomial.aeval a (MvPolynomial.pderiv j p) * (a' j - a j) ∈ I :=
    hle h1
  have hsum : ∑ j : Fin n, MvPolynomial.aeval a (MvPolynomial.pderiv j p) * (a' j - a j) ∈ I :=
    Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (ha j)
  have hadd := Ideal.add_mem _ h2 hsum
  have ha' : a + (a' - a) = a' := by ext j; simp
  rw [ha', sub_add_cancel] at hadd
  exact hadd

/-- If `a' - a ∈ I`, then `evalSystem F a' - evalSystem F a ∈ I`. -/
theorem evalSystem_sub_mem_of_sub_mem {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (F : Fin m → MvPolynomial (Fin n) R) {a a' : Fin n → S}
    (ha : ∀ j, a' j - a j ∈ I) (i : Fin m) :
    evalSystem F a' i - evalSystem F a i ∈ I :=
  aeval_sub_mem_of_sub_mem I (F i) ha

/-- If `a' - a ∈ I`, then every entry of `evalJacobian F a' - evalJacobian F a` lies in `I`. -/
theorem evalJacobian_sub_mem_of_sub_mem {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (F : Fin m → MvPolynomial (Fin n) R) {a a' : Fin n → S}
    (ha : ∀ j, a' j - a j ∈ I) (i : Fin m) (j : Fin n) :
    evalJacobian F a' i j - evalJacobian F a i j ∈ I :=
  aeval_sub_mem_of_sub_mem I (MvPolynomial.pderiv j (F i)) ha

/-- Characterization of a square-zero ideal `I ^ 2 = ⊥` in terms of pairwise products. -/
theorem ideal_sq_eq_bot_iff {S : Type*} [CommRing S] (I : Ideal S) :
    I ^ 2 = ⊥ ↔ ∀ x ∈ I, ∀ y ∈ I, x * y = 0 := by
  rw [← le_bot_iff, sq, Ideal.mul_le]
  simp only [Ideal.mem_bot]

/-- **Exact first-order multivariate Taylor expansion modulo a square-zero ideal `I ^ 2 = ⊥`**:
for `∀ j, h j ∈ I`, `p(a + h) = p(a) + ∑ j, (∂_j p)(a) * h_j`. -/
theorem mvPoly_taylor_mod_sq {n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (hI : I ^ 2 = ⊥) (p : MvPolynomial (Fin n) R) (a h : Fin n → S)
    (hh : ∀ j, h j ∈ I) :
    MvPolynomial.aeval (a + h) p =
      MvPolynomial.aeval a p +
        ∑ j : Fin n, MvPolynomial.aeval a (MvPolynomial.pderiv j p) * h j := by
  have hmem := mvPoly_taylor_mod_ideal_sq I p a h hh
  rw [hI, Ideal.mem_bot] at hmem
  exact eq_of_sub_eq_zero (by linear_combination hmem)

/-- Pairwise-product formulation of exact first-order Taylor expansion modulo a square-zero
ideal. -/
theorem mvPoly_taylor_mod_sq_of_mul_eq_zero {n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (hI : ∀ x ∈ I, ∀ y ∈ I, x * y = 0) (p : MvPolynomial (Fin n) R)
    (a h : Fin n → S) (hh : ∀ j, h j ∈ I) :
    MvPolynomial.aeval (a + h) p =
      MvPolynomial.aeval a p +
        ∑ j : Fin n, MvPolynomial.aeval a (MvPolynomial.pderiv j p) * h j :=
  mvPoly_taylor_mod_sq I ((ideal_sq_eq_bot_iff I).2 hI) p a h hh

/-- Vectorized exact Taylor expansion for a polynomial system modulo a square-zero ideal. -/
theorem evalSystem_taylor_mod_sq {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (hI : I ^ 2 = ⊥) (F : Fin m → MvPolynomial (Fin n) R)
    (a h : Fin n → S) (hh : ∀ j, h j ∈ I) :
    evalSystem F (a + h) = evalSystem F a + (evalJacobian F a).mulVec h := by
  ext i
  simpa [evalSystem, evalJacobian, Matrix.mulVec, dotProduct] using
    mvPoly_taylor_mod_sq I hI (F i) a h hh

/-- Exact first-order Taylor expansion in the quotient ring `S ⧸ I ^ 2`. -/
theorem mvPoly_taylor_quotient_sq {n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (p : MvPolynomial (Fin n) R) (a h : Fin n → S) (hh : ∀ j, h j ∈ I) :
    MvPolynomial.aeval (Ideal.Quotient.mk (I ^ 2) ∘ (a + h)) p =
      MvPolynomial.aeval (Ideal.Quotient.mk (I ^ 2) ∘ a) p +
        ∑ j : Fin n,
          MvPolynomial.aeval (Ideal.Quotient.mk (I ^ 2) ∘ a) (MvPolynomial.pderiv j p) *
            Ideal.Quotient.mk (I ^ 2) (h j) := by
  let q : S →ₐ[R] S ⧸ I ^ 2 := Ideal.Quotient.mkₐ R (I ^ 2)
  have hmem := mvPoly_taylor_mod_ideal_sq I p a h hh
  have hzero : q (MvPolynomial.aeval (a + h) p - MvPolynomial.aeval a p -
      ∑ j : Fin n, MvPolynomial.aeval a (MvPolynomial.pderiv j p) * h j) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).2 hmem
  have hcomp : ∀ (b : Fin n → S) (f : MvPolynomial (Fin n) R),
      q (MvPolynomial.aeval b f) = MvPolynomial.aeval (Ideal.Quotient.mk (I ^ 2) ∘ b) f := by
    intro b f
    exact MvPolynomial.comp_aeval_apply b q f
  simp only [map_sub, map_sum, map_mul, hcomp] at hzero
  have hq : ∀ s : S, q s = Ideal.Quotient.mk (I ^ 2) s := fun _ => rfl
  simp only [hq] at hzero
  exact eq_of_sub_eq_zero (by linear_combination hzero)

/-- Exact first-order Taylor expansion in the trivial square-zero extension `TrivSqZeroExt S M`
for any `S`-module `M`. -/
theorem mvPoly_aeval_trivSqZeroExt {n : ℕ} {S M : Type*} [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module S M] [Module Sᵐᵒᵖ M] [IsCentralScalar S M]
    [Module R M] [IsScalarTower R S M]
    (p : MvPolynomial (Fin n) R) (a : Fin n → S) (h : Fin n → M) :
    MvPolynomial.aeval (fun j => TrivSqZeroExt.inl (a j) + TrivSqZeroExt.inr (h j)) p =
      TrivSqZeroExt.inl (MvPolynomial.aeval a p) +
        TrivSqZeroExt.inr
          (∑ j : Fin n, MvPolynomial.aeval a (MvPolynomial.pderiv j p) • h j) := by
  let I : Ideal (TrivSqZeroExt S M) := RingHom.ker (TrivSqZeroExt.fstHom R S M).toRingHom
  have hI : I ^ 2 = ⊥ := by
    rw [ideal_sq_eq_bot_iff]
    intro x hx y hy
    have hxf : x.fst = 0 := hx
    have hyf : y.fst = 0 := hy
    ext
    · simp [hxf, hyf]
    · simp [hxf, hyf]
  have hh : ∀ j, (TrivSqZeroExt.inr (h j) : TrivSqZeroExt S M) ∈ I := by
    intro j
    change (TrivSqZeroExt.inr (h j) : TrivSqZeroExt S M).fst = 0
    simp
  have htaylor := mvPoly_taylor_mod_sq I hI p
    (fun j => TrivSqZeroExt.inl (a j)) (fun j => TrivSqZeroExt.inr (h j)) hh
  have hinl : ∀ q : MvPolynomial (Fin n) R,
      MvPolynomial.aeval (fun j => (TrivSqZeroExt.inl (a j) : TrivSqZeroExt S M)) q =
        TrivSqZeroExt.inl (MvPolynomial.aeval a q) := by
    intro q
    exact (MvPolynomial.comp_aeval_apply a (TrivSqZeroExt.inlAlgHom R S M) q).symm
  have hadd : (fun j => (TrivSqZeroExt.inl (a j) : TrivSqZeroExt S M)) +
      (fun j => TrivSqZeroExt.inr (h j)) =
      fun j => TrivSqZeroExt.inl (a j) + TrivSqZeroExt.inr (h j) := rfl
  rw [hadd, hinl p] at htaylor
  rw [htaylor]
  congr 1
  rw [show TrivSqZeroExt.inr (∑ j : Fin n, MvPolynomial.aeval a (MvPolynomial.pderiv j p) • h j) =
      ∑ j : Fin n, TrivSqZeroExt.inr (MvPolynomial.aeval a (MvPolynomial.pderiv j p) • h j) from
    map_sum (TrivSqZeroExt.inrHom S M) _ _]
  apply Finset.sum_congr rfl
  intro j _
  rw [hinl (MvPolynomial.pderiv j p)]
  simp [TrivSqZeroExt.inl_mul_inr]

/-- Characterization of `TrivSqZeroExt S M`-valued points of `V(F)` as pairs `(a, h)` where
`a ∈ V(F)(S)` and `h` lies in the kernel of `evalJacobian F a` (the Zariski tangent space). -/
theorem trivSqZeroExt_sol_iff {m n : ℕ} {S M : Type*} [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module S M] [Module Sᵐᵒᵖ M] [IsCentralScalar S M]
    [Module R M] [IsScalarTower R S M]
    (F : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S) (h : Fin n → M) :
    (∀ i, MvPolynomial.aeval
        (fun j => TrivSqZeroExt.inl (a j) + TrivSqZeroExt.inr (h j)) (F i) = 0) ↔
      (∀ i, evalSystem F a i = 0) ∧
        (∀ i, ∑ j : Fin n, evalJacobian F a i j • h j = 0) := by
  constructor
  · intro hsol
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have hi := hsol i
      rw [mvPoly_aeval_trivSqZeroExt] at hi
      have := congrArg TrivSqZeroExt.fst hi
      simpa [evalSystem] using this
    · have hi := hsol i
      rw [mvPoly_aeval_trivSqZeroExt] at hi
      have := congrArg TrivSqZeroExt.snd hi
      simpa [evalJacobian] using this
  · rintro ⟨ha, htan⟩ i
    rw [mvPoly_aeval_trivSqZeroExt]
    have ha_i : MvPolynomial.aeval a (F i) = 0 := ha i
    have htan_i : ∑ j : Fin n, MvPolynomial.aeval a (MvPolynomial.pderiv j (F i)) • h j = 0 :=
      htan i
    rw [ha_i, htan_i]
    simp

/-! #### Coordinate Splittings and Jacobian Block Decomposition -/

/-- Canonical coordinate splitting `Fin m ⊕ Fin (n - m) ≃ Fin n` placing the first `m` coordinates
as dependent coordinates and the remaining `n - m` coordinates as free coordinates. -/
def leadingSplit {m n : ℕ} (hmn : m ≤ n) : Fin m ⊕ Fin (n - m) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn))

/-- The `m × m` dependent Jacobian submatrix associated to a coordinate splitting
`e : Fin m ⊕ Fin d ≃ Fin n`. -/
def splitJacobianDep {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) R) :=
  Matrix.of fun i i' => MvPolynomial.pderiv (e (Sum.inl i')) (F i)

/-- The `m × d` free-coordinate Jacobian submatrix associated to a coordinate splitting
`e : Fin m ⊕ Fin d ≃ Fin n`. -/
def splitJacobianFree {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) : Matrix (Fin m) (Fin d) (MvPolynomial (Fin n) R) :=
  Matrix.of fun i l => MvPolynomial.pderiv (e (Sum.inr l)) (F i)

/-- The `m × m` Jacobian minor determinant `det (∂F_i / ∂X_{e(inl i')})`. -/
def jacobianMinor {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) : MvPolynomial (Fin n) R :=
  (splitJacobianDep F e).det

/-- Evaluation of the dependent `m × m` Jacobian submatrix at `a : Fin n → S`. -/
def evalJacobianDep {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) (a : Fin n → S) :
    Matrix (Fin m) (Fin m) S :=
  (splitJacobianDep F e).map (MvPolynomial.aeval a)

/-- Evaluation of the free `m × d` Jacobian submatrix at `a : Fin n → S`. -/
def evalJacobianFree {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) (a : Fin n → S) :
    Matrix (Fin m) (Fin d) S :=
  (splitJacobianFree F e).map (MvPolynomial.aeval a)

@[simp]
theorem evalJacobianDep_apply {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) (a : Fin n → S)
    (i i' : Fin m) :
    evalJacobianDep F e a i i' = evalJacobian F a i (e (Sum.inl i')) :=
  rfl

@[simp]
theorem evalJacobianFree_apply {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) (a : Fin n → S)
    (i : Fin m) (l : Fin d) :
    evalJacobianFree F e a i l = evalJacobian F a i (e (Sum.inr l)) :=
  rfl

theorem evalJacobianDep_det {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) (a : Fin n → S) :
    (evalJacobianDep F e a).det = MvPolynomial.aeval a (jacobianMinor F e) := by
  simpa [evalJacobianDep, jacobianMinor] using
    ((MvPolynomial.aeval a).toRingHom.map_det (splitJacobianDep F e)).symm

/-- Block decomposition of `evalJacobian F a *ᵥ h` along a coordinate split
`e : Fin m ⊕ Fin d ≃ Fin n`. -/
theorem evalJacobian_mulVec_split {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    (a h : Fin n → S) (i : Fin m) :
    (evalJacobian F a).mulVec h i =
      (evalJacobianDep F e a).mulVec (fun i' => h (e (Sum.inl i'))) i +
        (evalJacobianFree F e a).mulVec (fun l => h (e (Sum.inr l))) i := by
  simp only [Matrix.mulVec, dotProduct, evalJacobianDep_apply, evalJacobianFree_apply]
  rw [← Fintype.sum_equiv e (fun s => evalJacobian F a i (e s) * h (e s))
    (fun j => evalJacobian F a i j * h j) (fun _ => rfl)]
  rw [Fintype.sum_sum_type]

/-- Extension of an `m × m` matrix `B_dep` to an `n × m` matrix via a coordinate split `e`,
putting `B_dep` in the dependent rows and `0` in the free rows. -/
def liftDepMatrix {m n d : ℕ} {S : Type*} [Zero S] (e : Fin m ⊕ Fin d ≃ Fin n)
    (B_dep : Matrix (Fin m) (Fin m) S) : Matrix (Fin n) (Fin m) S :=
  Matrix.of fun j i =>
    match e.symm j with
    | Sum.inl i' => B_dep i' i
    | Sum.inr _ => 0

theorem evalJacobian_mul_liftDepMatrix {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) (a : Fin n → S)
    (B_dep : Matrix (Fin m) (Fin m) S) :
    evalJacobian F a * liftDepMatrix e B_dep = evalJacobianDep F e a * B_dep := by
  ext i k
  simp only [Matrix.mul_apply]
  rw [← Fintype.sum_equiv e
    (fun s => evalJacobian F a i (e s) * liftDepMatrix e B_dep (e s) k)
    (fun j => evalJacobian F a i j * liftDepMatrix e B_dep j k) (fun _ => rfl)]
  rw [Fintype.sum_sum_type]
  simp [liftDepMatrix, evalJacobianDep_apply]

end JacobianAndTaylor

end ExoticS4.SmoothJetBundleHensel
