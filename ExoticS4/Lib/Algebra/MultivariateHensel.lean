/-
Square-zero and nilpotent multivariate Hensel lifting via quadratic Newton–Schulz iteration.
-/
module

public import ExoticS4.Lib.Algebra.MultivariateTaylor
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Square-Zero and Nilpotent Multivariate Hensel Lifting

Continuing `ExoticS4.Lib.Algebra.MultivariateTaylor`: proves `hensel_lift_sq_zero`,
`hensel_lift_sq_zero_unique`, `hensel_lift_mod_pow`, `hensel_lift_nilpotent`, and
`hensel_lift_nilpotent_unique`.
-/

@[expose] public noncomputable section

namespace ExoticS4.SmoothJetBundleHensel

open scoped BigOperators
open MvPolynomial

/-! ### Section 2: Multivariate Hensel Lifting (Square-Zero, Nilpotent, and Power Series) -/

section MultivariateHensel

variable {R : Type*} [CommRing R]

/-! #### 2.1 Square-Zero Multivariate Hensel Lifting -/

/-- Explicit multivariate Newton increment `h = -B *ᵥ F(a)`. -/
def newtonIncrement {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S) (B : Matrix (Fin n) (Fin m) S) :
    Fin n → S :=
  -(B.mulVec (evalSystem F a))

/-- One Newton update `a' = a - B *ᵥ F(a)`. -/
def newtonUpdate {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S) (B : Matrix (Fin n) (Fin m) S) :
    Fin n → S :=
  a + newtonIncrement F a B

theorem newtonIncrement_mem {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (F : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S)
    (B : Matrix (Fin n) (Fin m) S) (ha : ∀ i, evalSystem F a i ∈ I) (j : Fin n) :
    newtonIncrement F a B j ∈ I := by
  simp only [newtonIncrement, Pi.neg_apply, Matrix.mulVec, dotProduct]
  exact I.neg_mem (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (ha i))

/-- **Square-zero multivariate Hensel lifting (explicit Newton step)**: given a square-zero ideal
`I ^ 2 = ⊥`, an approximate zero `a` with `F(a) ∈ I`, and a right inverse `B` to
`evalJacobian F a`, the Newton update `a' = a - B *ᵥ F(a)` satisfies `a' - a ∈ I` and
`F(a') = 0`. -/
theorem hensel_lift_sq_zero_step {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (hI : I ^ 2 = ⊥) (F : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S)
    (B : Matrix (Fin n) (Fin m) S) (ha : ∀ i, evalSystem F a i ∈ I)
    (hB : evalJacobian F a * B = 1) :
    (∀ j, newtonUpdate F a B j - a j ∈ I) ∧ (∀ i, evalSystem F (newtonUpdate F a B) i = 0) := by
  have hh : ∀ j, newtonIncrement F a B j ∈ I := newtonIncrement_mem I F a B ha
  refine ⟨fun j => ?_, fun i => ?_⟩
  · simpa [newtonUpdate] using hh j
  · have htaylor := evalSystem_taylor_mod_sq I hI F a (newtonIncrement F a B) hh
    have hi := congr_fun htaylor i
    rw [newtonUpdate, hi]
    simp only [Pi.add_apply, newtonIncrement, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hB,
      Matrix.one_mulVec, Pi.neg_apply, add_neg_cancel]

/-- **Column-span uniqueness for square-zero Hensel lifting**: among lifts of the form
`a + B *ᵥ v` with `v ∈ I`, the Newton update is the unique exact zero of `F`. -/
theorem hensel_lift_sq_zero_unique_colSpan {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (hI : I ^ 2 = ⊥) (F : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S)
    (B : Matrix (Fin n) (Fin m) S) (hB : evalJacobian F a * B = 1)
    {v : Fin m → S} (hv : ∀ i, v i ∈ I) (hsol : ∀ i, evalSystem F (a + B.mulVec v) i = 0) :
    v = -(evalSystem F a) ∧ a + B.mulVec v = newtonUpdate F a B := by
  have hBv : ∀ j, B.mulVec v j ∈ I := fun j => by
    rw [Matrix.mulVec, dotProduct]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hv i)
  have htaylor := evalSystem_taylor_mod_sq I hI F a (B.mulVec v) hBv
  have hv_eq : v = -(evalSystem F a) := by
    ext i
    have hi := congr_fun htaylor i
    rw [hsol i, Pi.add_apply, Matrix.mulVec_mulVec, hB, Matrix.one_mulVec] at hi
    exact eq_neg_of_add_eq_zero_right hi.symm
  refine ⟨hv_eq, ?_⟩
  rw [hv_eq, newtonUpdate, newtonIncrement, Matrix.mulVec_neg]

/-- **Square-zero multivariate Hensel lifting (existential + column-span uniqueness form)**. -/
theorem hensel_lift_sq_zero {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (hI : I ^ 2 = ⊥) (F : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S)
    (B : Matrix (Fin n) (Fin m) S) (ha : ∀ i, evalSystem F a i ∈ I)
    (hB : evalJacobian F a * B = 1) :
    ∃ a' : Fin n → S,
      (∀ j, a' j - a j ∈ I) ∧
      (∀ i, evalSystem F a' i = 0) ∧
      (∃ v : Fin m → S, (∀ i, v i ∈ I) ∧ a' = a + B.mulVec v) ∧
      (∀ v : Fin m → S, (∀ i, v i ∈ I) → (∀ i, evalSystem F (a + B.mulVec v) i = 0) →
        a + B.mulVec v = a') := by
  refine ⟨newtonUpdate F a B, (hensel_lift_sq_zero_step I hI F a B ha hB).1,
    (hensel_lift_sq_zero_step I hI F a B ha hB).2, ?_, ?_⟩
  · refine ⟨-(evalSystem F a), fun i => I.neg_mem (ha i), ?_⟩
    simp [newtonUpdate, newtonIncrement, Matrix.mulVec_neg]
  · intro v hv hsol
    exact (hensel_lift_sq_zero_unique_colSpan I hI F a B hB hv hsol).2

/-- **Global uniqueness for square-zero Hensel lifting** when `evalJacobian F a` has a left
inverse `L` (in particular when `m = n` and `evalJacobian F a` is invertible). -/
theorem hensel_lift_sq_zero_unique {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (hI : I ^ 2 = ⊥) (F : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S)
    (L : Matrix (Fin n) (Fin m) S) (hL : L * evalJacobian F a = 1)
    {a₁ a₂ : Fin n → S}
    (ha₁ : ∀ j, a₁ j - a j ∈ I) (ha₂ : ∀ j, a₂ j - a j ∈ I)
    (hsol₁ : ∀ i, evalSystem F a₁ i = 0) (hsol₂ : ∀ i, evalSystem F a₂ i = 0) :
    a₁ = a₂ := by
  have h1 := evalSystem_taylor_mod_sq I hI F a (a₁ - a) ha₁
  have h2 := evalSystem_taylor_mod_sq I hI F a (a₂ - a) ha₂
  have hadd₁ : a + (a₁ - a) = a₁ := by ext j; simp
  have hadd₂ : a + (a₂ - a) = a₂ := by ext j; simp
  rw [hadd₁] at h1
  rw [hadd₂] at h2
  have hJ : (evalJacobian F a).mulVec (a₁ - a₂) = 0 := by
    ext i
    have hi1 := congr_fun h1 i
    have hi2 := congr_fun h2 i
    rw [hsol₁ i, Pi.add_apply] at hi1
    rw [hsol₂ i, Pi.add_apply] at hi2
    have hdiff : (evalJacobian F a).mulVec (a₁ - a) i -
        (evalJacobian F a).mulVec (a₂ - a) i = 0 := by
      linear_combination hi2 - hi1
    have hsub : (a₁ - a) - (a₂ - a) = a₁ - a₂ := by
      ext j
      simp only [Pi.sub_apply]
      ring
    rw [← hsub, Matrix.mulVec_sub]
    exact hdiff
  have hmul := congrArg (L.mulVec) hJ
  rw [Matrix.mulVec_mulVec, hL, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
  ext j
  exact sub_eq_zero.1 (congr_fun hmul j)

/-- Existence and global uniqueness of a square-zero Hensel lift for a square system (`m = n`)
whose Jacobian determinant is a unit. -/
theorem hensel_lift_sq_zero_of_isUnit_det {n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (hI : I ^ 2 = ⊥) (F : Fin n → MvPolynomial (Fin n) R) (a : Fin n → S)
    (ha : ∀ i, evalSystem F a i ∈ I) (hdet : IsUnit (evalJacobian F a).det) :
    ∃! a' : Fin n → S, (∀ j, a' j - a j ∈ I) ∧ (∀ i, evalSystem F a' i = 0) := by
  obtain ⟨u, hu⟩ := hdet
  let B : Matrix (Fin n) (Fin n) S := ((u⁻¹ : Sˣ) : S) • (evalJacobian F a).adjugate
  have hJB : evalJacobian F a * B = 1 := by
    simp only [B, Matrix.mul_smul, Matrix.mul_adjugate, ← hu, smul_smul,
      Units.inv_mul, one_smul]
  have hBJ : B * evalJacobian F a = 1 := by
    simp only [B, Matrix.smul_mul, Matrix.adjugate_mul, ← hu, smul_smul,
      Units.inv_mul, one_smul]
  refine ⟨newtonUpdate F a B, hensel_lift_sq_zero_step I hI F a B ha hJB, ?_⟩
  rintro a' ⟨ha', hsol'⟩
  exact hensel_lift_sq_zero_unique I hI F a B hBJ ha'
    (hensel_lift_sq_zero_step I hI F a B ha hJB).1 hsol'
    (hensel_lift_sq_zero_step I hI F a B ha hJB).2

/-- **Parametrized square-zero Hensel lifting** along a coordinate splitting
`e : Fin m ⊕ Fin d ≃ Fin n`: when the `m × m` dependent Jacobian `evalJacobianDep F e a` is
invertible, any prescribed perturbation `w : Fin d → S` in `I` on the free coordinates extends
uniquely to an exact zero `a'` of `F` with `a' - a ∈ I`. -/
theorem hensel_lift_sq_zero_split {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (hI : I ^ 2 = ⊥) (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (a : Fin n → S) (B_dep : Matrix (Fin m) (Fin m) S)
    (ha : ∀ i, evalSystem F a i ∈ I)
    (hJB : evalJacobianDep F e a * B_dep = 1) (hBJ : B_dep * evalJacobianDep F e a = 1)
    (w : Fin d → S) (hw : ∀ l, w l ∈ I) :
    ∃! a' : Fin n → S,
      (∀ j, a' j - a j ∈ I) ∧
      (∀ l, a' (e (Sum.inr l)) = a (e (Sum.inr l)) + w l) ∧
      (∀ i, evalSystem F a' i = 0) := by
  let h_dep : Fin m → S :=
    -(B_dep.mulVec (evalSystem F a + (evalJacobianFree F e a).mulVec w))
  have hh_dep : ∀ i, h_dep i ∈ I := by
    intro i
    dsimp only [h_dep]
    rw [Pi.neg_apply, Matrix.mulVec, dotProduct]
    apply I.neg_mem
    apply Ideal.sum_mem
    intro k _
    apply Ideal.mul_mem_left
    rw [Pi.add_apply, Matrix.mulVec, dotProduct]
    exact I.add_mem (ha k) (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hw l))
  let h : Fin n → S := fun j =>
    match e.symm j with
    | Sum.inl i => h_dep i
    | Sum.inr l => w l
  have hh : ∀ j, h j ∈ I := by
    intro j
    dsimp only [h]
    cases e.symm j with
    | inl i => exact hh_dep i
    | inr l => exact hw l
  have h_inl : ∀ i, h (e (Sum.inl i)) = h_dep i := fun i => by simp [h]
  have h_inr : ∀ l, h (e (Sum.inr l)) = w l := fun l => by simp [h]
  refine ⟨a + h, ⟨fun j => by simpa using hh j, fun l => by simp [h_inr], fun i => ?_⟩, ?_⟩
  · have htaylor := evalSystem_taylor_mod_sq I hI F a h hh
    rw [congr_fun htaylor i, Pi.add_apply, evalJacobian_mulVec_split F e a h i]
    have hfun1 : (fun i' => h (e (Sum.inl i'))) = h_dep := funext h_inl
    have hfun2 : (fun l => h (e (Sum.inr l))) = w := funext h_inr
    rw [hfun1, hfun2]
    dsimp only [h_dep]
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hJB, Matrix.one_mulVec]
    simp only [Pi.neg_apply, Pi.add_apply]
    ring
  · rintro a' ⟨ha', hfree', hsol'⟩
    have htaylor := evalSystem_taylor_mod_sq I hI F a (a' - a) ha'
    have hadd' : a + (a' - a) = a' := by ext j; simp
    rw [hadd'] at htaylor
    have hdiff_inr : ∀ l, (a' - a) (e (Sum.inr l)) = w l := fun l => by
      simp [hfree' l]
    have hdep_eq : (fun i => (a' - a) (e (Sum.inl i))) = h_dep := by
      have hvec : (evalJacobianDep F e a).mulVec (fun i => (a' - a) (e (Sum.inl i))) =
          -(evalSystem F a + (evalJacobianFree F e a).mulVec w) := by
        ext i
        have hi := congr_fun htaylor i
        rw [hsol' i, Pi.add_apply, evalJacobian_mulVec_split F e a (a' - a) i] at hi
        have hfun2 : (fun l => (a' - a) (e (Sum.inr l))) = w := funext hdiff_inr
        rw [hfun2] at hi
        simp only [Pi.neg_apply, Pi.add_apply]
        linear_combination -hi
      have hmul := congrArg B_dep.mulVec hvec
      rw [Matrix.mulVec_mulVec, hBJ, Matrix.one_mulVec, Matrix.mulVec_neg] at hmul
      exact hmul
    ext j
    have hj := e.apply_symm_apply j
    rw [← hj]
    cases e.symm j with
    | inl i =>
      have := congr_fun hdep_eq i
      simp only [Pi.sub_apply] at this
      simp only [Pi.add_apply, h_inl]
      linear_combination this
    | inr l =>
      simp [hfree' l, h_inr]

/-! #### 2.2 Quadratic Newton–Schulz Iteration and Arbitrary Nilpotent Lifting -/

/-- One combined Newton–Schulz step updating both the approximate zero `a` and the approximate
right inverse `B`:
- `a' = a - B *ᵥ F(a)`
- `B' = B * (2 • 1 - J(a') * B)`. -/
def newtonSchulzStep {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (p : (Fin n → S) × Matrix (Fin n) (Fin m) S) :
    (Fin n → S) × Matrix (Fin n) (Fin m) S :=
  let a' := newtonUpdate F p.1 p.2
  let B' := p.2 * ((2 : S) • (1 : Matrix (Fin m) (Fin m) S) - evalJacobian F a' * p.2)
  (a', B')

/-- `r`-fold iterate of `newtonSchulzStep`, lifting approximations from `I` to `I ^ (2 ^ r)`. -/
def newtonSchulzIter {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) :
    ℕ → (Fin n → S) × Matrix (Fin n) (Fin m) S → (Fin n → S) × Matrix (Fin n) (Fin m) S
  | 0, p => p
  | r + 1, p => newtonSchulzStep F (newtonSchulzIter F r p)

/-- Helper: product of two matrices with entries in `J` has entries in `J ^ 2`. -/
private theorem matrix_mul_mem_sq {m k n : ℕ} {S : Type*} [CommRing S] (J : Ideal S)
    (A : Matrix (Fin m) (Fin k) S) (B : Matrix (Fin k) (Fin n) S)
    (hA : ∀ i l, A i l ∈ J) (hB : ∀ l j, B l j ∈ J) (i : Fin m) (j : Fin n) :
    (A * B) i j ∈ J ^ 2 := by
  rw [Matrix.mul_apply, sq]
  exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_mul (hA i l) (hB l j)

/-- Helper: `A *ᵥ v` has entries in `J ^ 2` when `A` and `v` have entries in `J`. -/
private theorem matrix_mulVec_mem_sq {m k : ℕ} {S : Type*} [CommRing S] (J : Ideal S)
    (A : Matrix (Fin m) (Fin k) S) (v : Fin k → S)
    (hA : ∀ i l, A i l ∈ J) (hv : ∀ l, v l ∈ J) (i : Fin m) :
    A.mulVec v i ∈ J ^ 2 := by
  rw [Matrix.mulVec, dotProduct, sq]
  exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_mul (hA i l) (hv l)

/-- **Quadratic convergence of one Newton–Schulz step**: if `F(a) ∈ J` and `J(a) * B - 1 ∈ J`,
then `(a', B') = newtonSchulzStep F (a, B)` satisfies `a' - a ∈ J`, `F(a') ∈ J ^ 2`, and
`J(a') * B' - 1 ∈ J ^ 2`. -/
theorem newtonSchulzStep_spec {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (J : Ideal S) (F : Fin m → MvPolynomial (Fin n) R)
    (a : Fin n → S) (B : Matrix (Fin n) (Fin m) S)
    (ha : ∀ i, evalSystem F a i ∈ J)
    (hB : ∀ i k, (evalJacobian F a * B - (1 : Matrix (Fin m) (Fin m) S)) i k ∈ J) :
    let p' := newtonSchulzStep F (a, B)
    (∀ j, p'.1 j - a j ∈ J) ∧
    (∀ i, evalSystem F p'.1 i ∈ J ^ 2) ∧
    (∀ i k, (evalJacobian F p'.1 * p'.2 - (1 : Matrix (Fin m) (Fin m) S)) i k ∈ J ^ 2) := by
  dsimp only [newtonSchulzStep]
  set a' := newtonUpdate F a B
  set B' := B * ((2 : S) • (1 : Matrix (Fin m) (Fin m) S) - evalJacobian F a' * B)
  have hh : ∀ j, newtonIncrement F a B j ∈ J := newtonIncrement_mem J F a B ha
  have ha'_sub : ∀ j, a' j - a j ∈ J := fun j => by simpa [a', newtonUpdate] using hh j
  refine ⟨ha'_sub, ?_, ?_⟩
  · intro i
    have htaylor := evalSystem_taylor_mod_ideal_sq J F a (newtonIncrement F a B) hh i
    have herr : ((evalJacobian F a * B - 1).mulVec (evalSystem F a)) i ∈ J ^ 2 :=
      matrix_mulVec_mem_sq J (evalJacobian F a * B - 1) (evalSystem F a) hB ha i
    have hident :
        evalSystem F a' i =
          (evalSystem F (a + newtonIncrement F a B) i - evalSystem F a i -
            (evalJacobian F a).mulVec (newtonIncrement F a B) i) -
          ((evalJacobian F a * B - 1).mulVec (evalSystem F a)) i := by
      simp only [a', newtonUpdate, newtonIncrement, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        Matrix.sub_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.sub_apply]
      ring
    rw [hident]
    exact (J ^ 2).sub_mem htaylor herr
  · intro i k
    set E' : Matrix (Fin m) (Fin m) S := evalJacobian F a' * B - 1
    have hE' : ∀ r t, E' r t ∈ J := by
      intro r t
      have hdecomp : E' = (evalJacobian F a' - evalJacobian F a) * B +
          (evalJacobian F a * B - 1) := by
        simp only [E', Matrix.sub_mul]
        abel
      rw [hdecomp, Matrix.add_apply]
      refine J.add_mem ?_ (hB r t)
      rw [Matrix.mul_apply]
      exact Ideal.sum_mem _ fun j _ =>
        Ideal.mul_mem_right _ _ (evalJacobian_sub_mem_of_sub_mem J F ha'_sub r j)
    have hident : evalJacobian F a' * B' - 1 = -(E' * E') := by
      have hJB : evalJacobian F a' * B = 1 + E' := by
        simp only [E']
        abel
      have htwo :
          (2 : S) • (1 : Matrix (Fin m) (Fin m) S) = (1 : Matrix (Fin m) (Fin m) S) + 1 := by
        rw [two_smul]
      calc
        evalJacobian F a' * B' - 1
            = (evalJacobian F a' * B) * ((1 + 1) - evalJacobian F a' * B) - 1 := by
              simp only [B', ← Matrix.mul_assoc, htwo]
        _ = (1 + E') * (1 - E') - 1 := by
              rw [hJB]
              have h1 : (1 : Matrix (Fin m) (Fin m) S) + 1 - (1 + E') = 1 - E' := by abel
              rw [h1]
        _ = -(E' * E') := by
              rw [Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
                Matrix.one_mul]
              abel
    rw [hident, Matrix.neg_apply]
    exact (J ^ 2).neg_mem (matrix_mul_mem_sq J E' E' hE' hE' i k)

/-- `r` iterations of `newtonSchulzStep` lift an approximate zero and approximate right inverse
from `I` to `I ^ (2 ^ r)`. -/
theorem newtonSchulzIter_spec {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (F : Fin m → MvPolynomial (Fin n) R)
    (a : Fin n → S) (B : Matrix (Fin n) (Fin m) S)
    (ha : ∀ i, evalSystem F a i ∈ I)
    (hB : ∀ i k, (evalJacobian F a * B - (1 : Matrix (Fin m) (Fin m) S)) i k ∈ I) (r : ℕ) :
    let p := newtonSchulzIter F r (a, B)
    (∀ j, p.1 j - a j ∈ I) ∧
    (∀ i, evalSystem F p.1 i ∈ I ^ (2 ^ r)) ∧
    (∀ i k, (evalJacobian F p.1 * p.2 - (1 : Matrix (Fin m) (Fin m) S)) i k ∈ I ^ (2 ^ r)) := by
  induction r with
  | zero =>
    refine ⟨fun j => by simp [newtonSchulzIter], ?_, ?_⟩
    · simpa [newtonSchulzIter] using ha
    · simpa [newtonSchulzIter] using hB
  | succ r ih =>
    obtain ⟨hdiff, hres, hinv⟩ := ih
    have hstep := newtonSchulzStep_spec (I ^ (2 ^ r)) F
      (newtonSchulzIter F r (a, B)).1 (newtonSchulzIter F r (a, B)).2 hres hinv
    have hpow : (I ^ (2 ^ r)) ^ 2 = I ^ (2 ^ (r + 1)) := by
      rw [← pow_mul, pow_succ]
    have hle : I ^ (2 ^ r) ≤ I := Ideal.pow_le_self (Nat.ne_of_gt (Nat.two_pow_pos r))
    refine ⟨fun j => ?_, ?_, ?_⟩
    · have h1 := hle (hstep.1 j)
      have h2 := hdiff j
      have := I.add_mem h1 h2
      simpa [newtonSchulzIter, sub_add_sub_cancel] using this
    · simpa [newtonSchulzIter, hpow] using hstep.2.1
    · simpa [newtonSchulzIter, hpow] using hstep.2.2

/-- **Arbitrary power multivariate Hensel lifting (`hensel_lift_mod_pow`)**: for any ideal `I`
and any `N : ℕ`, an approximate zero `a` and approximate right inverse `B` modulo `I` lift to
`a', B'` modulo `I ^ N` with `a' - a ∈ I`. -/
theorem hensel_lift_mod_pow {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (F : Fin m → MvPolynomial (Fin n) R)
    (a : Fin n → S) (B : Matrix (Fin n) (Fin m) S)
    (ha : ∀ i, evalSystem F a i ∈ I)
    (hB : ∀ i k, (evalJacobian F a * B - (1 : Matrix (Fin m) (Fin m) S)) i k ∈ I) (N : ℕ) :
    ∃ (a' : Fin n → S) (B' : Matrix (Fin n) (Fin m) S),
      (∀ j, a' j - a j ∈ I) ∧
      (∀ i, evalSystem F a' i ∈ I ^ N) ∧
      (∀ i k, (evalJacobian F a' * B' - (1 : Matrix (Fin m) (Fin m) S)) i k ∈ I ^ N) := by
  have hle : N ≤ 2 ^ N := Nat.le_of_lt (Nat.lt_two_pow_self)
  have hpow : I ^ (2 ^ N) ≤ I ^ N := Ideal.pow_le_pow_right hle
  obtain ⟨hdiff, hres, hinv⟩ := newtonSchulzIter_spec I F a B ha hB N
  exact ⟨(newtonSchulzIter F N (a, B)).1, (newtonSchulzIter F N (a, B)).2,
    hdiff, fun i => hpow (hres i), fun i k => hpow (hinv i k)⟩

/-- **Nilpotent multivariate Hensel lifting (`hensel_lift_nilpotent`)**: if `I ^ N = ⊥`, any
approximate zero `a` with approximate right inverse `B` modulo `I` lifts to an exact zero `a'`
with exact right inverse `B'` and `a' - a ∈ I`. -/
theorem hensel_lift_nilpotent {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) {N : ℕ} (hI : I ^ N = ⊥) (F : Fin m → MvPolynomial (Fin n) R)
    (a : Fin n → S) (B : Matrix (Fin n) (Fin m) S)
    (ha : ∀ i, evalSystem F a i ∈ I)
    (hB : ∀ i k, (evalJacobian F a * B - (1 : Matrix (Fin m) (Fin m) S)) i k ∈ I) :
    ∃ (a' : Fin n → S) (B' : Matrix (Fin n) (Fin m) S),
      (∀ j, a' j - a j ∈ I) ∧
      (∀ i, evalSystem F a' i = 0) ∧
      evalJacobian F a' * B' = 1 := by
  obtain ⟨a', B', hdiff, hres, hinv⟩ := hensel_lift_mod_pow I F a B ha hB N
  refine ⟨a', B', hdiff, fun i => ?_, ?_⟩
  · have := hres i
    rwa [hI, Ideal.mem_bot] at this
  · ext i k
    have := hinv i k
    rw [hI, Ideal.mem_bot] at this
    exact sub_eq_zero.1 this

/-- **Uniqueness modulo `I ^ N`** for Hensel lifting when `evalJacobian F a` has an approximate
left inverse `L` modulo `I` (in particular for square invertible systems `m = n`). -/
theorem hensel_lift_mod_pow_unique {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (F : Fin m → MvPolynomial (Fin n) R)
    (a : Fin n → S) (L : Matrix (Fin n) (Fin m) S)
    (hL : ∀ j k, (L * evalJacobian F a - (1 : Matrix (Fin n) (Fin n) S)) j k ∈ I)
    {a₁ a₂ : Fin n → S} (ha₁ : ∀ j, a₁ j - a j ∈ I) (ha₂ : ∀ j, a₂ j - a j ∈ I)
    (N : ℕ) (hsol₁ : ∀ i, evalSystem F a₁ i ∈ I ^ N) (hsol₂ : ∀ i, evalSystem F a₂ i ∈ I ^ N) :
    ∀ j : Fin n, a₁ j - a₂ j ∈ I ^ N := by
  induction N with
  | zero =>
    intro j
    simp
  | succ k ih =>
    intro j
    cases k with
    | zero =>
      rw [pow_one]
      have := I.sub_mem (ha₁ j) (ha₂ j)
      simpa [sub_sub_sub_cancel_right] using this
    | succ r =>
      set k := r + 1
      have hle : I ^ (k + 1) ≤ I ^ k := Ideal.pow_le_pow_right (Nat.le_succ k)
      have hdiff_k : ∀ l, a₁ l - a₂ l ∈ I ^ k := fun l =>
        ih (fun i => hle (hsol₁ i)) (fun i => hle (hsol₂ i)) l
      have hsq_le : (I ^ k) ^ 2 ≤ I ^ (k + 1) := by
        rw [← pow_mul]
        apply Ideal.pow_le_pow_right
        omega
      have hJ_vec : ∀ i, (evalJacobian F a₂).mulVec (a₁ - a₂) i ∈ I ^ (k + 1) := by
        intro i
        have htaylor := hsq_le (evalSystem_taylor_mod_ideal_sq (I ^ k) F a₂ (a₁ - a₂) hdiff_k i)
        have hadd : a₂ + (a₁ - a₂) = a₁ := by ext l; simp
        rw [hadd] at htaylor
        have hsub : evalSystem F a₁ i - evalSystem F a₂ i ∈ I ^ (k + 1) :=
          (I ^ (k + 1)).sub_mem (hsol₁ i) (hsol₂ i)
        have := (I ^ (k + 1)).sub_mem hsub htaylor
        simpa using this
      have hL2 : ∀ l t, (L * evalJacobian F a₂ - (1 : Matrix (Fin n) (Fin n) S)) l t ∈ I := by
        intro l t
        have hdecomp : L * evalJacobian F a₂ - 1 =
            L * (evalJacobian F a₂ - evalJacobian F a) + (L * evalJacobian F a - 1) := by
          rw [Matrix.mul_sub]
          abel
        rw [hdecomp, Matrix.add_apply]
        refine I.add_mem ?_ (hL l t)
        rw [Matrix.mul_apply]
        exact Ideal.sum_mem _ fun i _ =>
          Ideal.mul_mem_left _ _ (evalJacobian_sub_mem_of_sub_mem I F ha₂ i t)
      have hterm1 : ((L * evalJacobian F a₂ - 1).mulVec (a₁ - a₂)) j ∈ I ^ (k + 1) := by
        rw [Matrix.mulVec, dotProduct, pow_succ']
        exact Ideal.sum_mem _ fun t _ => Ideal.mul_mem_mul (hL2 j t) (hdiff_k t)
      have hterm2 : (L.mulVec ((evalJacobian F a₂).mulVec (a₁ - a₂))) j ∈ I ^ (k + 1) := by
        rw [Matrix.mulVec, dotProduct]
        exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hJ_vec i)
      have hident : a₁ j - a₂ j =
          (L.mulVec ((evalJacobian F a₂).mulVec (a₁ - a₂))) j -
            ((L * evalJacobian F a₂ - 1).mulVec (a₁ - a₂)) j := by
        rw [Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
        simp only [Pi.sub_apply]
        ring
      rw [hident]
      exact (I ^ (k + 1)).sub_mem hterm2 hterm1

/-- **Global uniqueness for nilpotent Hensel lifting**: if `I ^ N = ⊥` and `evalJacobian F a` has
an approximate left inverse `L` modulo `I`, any two exact zeros congruent to `a` modulo `I` are
equal. -/
theorem hensel_lift_nilpotent_unique {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) {N : ℕ} (hI : I ^ N = ⊥) (F : Fin m → MvPolynomial (Fin n) R)
    (a : Fin n → S) (L : Matrix (Fin n) (Fin m) S)
    (hL : ∀ j k, (L * evalJacobian F a - (1 : Matrix (Fin n) (Fin n) S)) j k ∈ I)
    {a₁ a₂ : Fin n → S} (ha₁ : ∀ j, a₁ j - a j ∈ I) (ha₂ : ∀ j, a₂ j - a j ∈ I)
    (hsol₁ : ∀ i, evalSystem F a₁ i = 0) (hsol₂ : ∀ i, evalSystem F a₂ i = 0) :
    a₁ = a₂ := by
  ext j
  have hmem := hensel_lift_mod_pow_unique I F a L hL ha₁ ha₂ N
    (fun i => by rw [hsol₁ i]; exact (I ^ N).zero_mem)
    (fun i => by rw [hsol₂ i]; exact (I ^ N).zero_mem) j
  rw [hI, Ideal.mem_bot] at hmem
  exact sub_eq_zero.1 hmem


end MultivariateHensel

end ExoticS4.SmoothJetBundleHensel
