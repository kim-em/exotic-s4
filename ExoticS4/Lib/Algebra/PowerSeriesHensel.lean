/-
Coefficient-level Taylor formulas and formal power series multivariate Hensel lifting.
-/
module

public import ExoticS4.Lib.Algebra.MultivariateHensel
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Formal Power Series Multivariate Hensel Lifting

Continuing `ExoticS4.Lib.Algebra.MultivariateHensel`: proves `hensel_powerSeries_lift`,
`hensel_powerSeries_lift_unique`, `hensel_powerSeries_lift_param`, and uniqueness.
-/

@[expose] public noncomputable section

namespace ExoticS4.SmoothJetBundleHensel

open scoped BigOperators
open MvPolynomial

section MultivariateHensel

variable {R : Type*} [CommRing R]

/-! #### 2.3 Coefficient-Level Taylor Formulas for `PowerSeries` and `Polynomial` -/

/-- `coeff (k + r) (X ^ k * f) = coeff r f` in `PowerSeries S`. -/
theorem powerSeries_coeff_X_pow_mul {S : Type*} [CommRing S] (k r : ℕ) (f : PowerSeries S) :
    PowerSeries.coeff (k + r) (PowerSeries.X ^ k * f) = PowerSeries.coeff r f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, Nat.succ_add, PowerSeries.coeff_succ_X_mul, ih]

/-- `coeff m (X ^ k * f) = 0` for `m < k` in `PowerSeries S`. -/
theorem powerSeries_coeff_X_pow_mul_of_lt {S : Type*} [CommRing S] {m k : ℕ} (hmk : m < k)
    (f : PowerSeries S) :
    PowerSeries.coeff m (PowerSeries.X ^ k * f) = 0 := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    cases m with
    | zero =>
      rw [pow_succ', mul_assoc, PowerSeries.coeff_zero_X_mul]
    | succ m =>
      rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul]
      exact ih (Nat.lt_of_succ_lt_succ hmk)

/-- Any element of `Ideal.span {PowerSeries.X ^ k}` has `coeff m = 0` for all `m < k`. -/
theorem powerSeries_coeff_eq_zero_of_mem_span_X_pow {S : Type*} [CommRing S] {m k : ℕ}
    (hmk : m < k) {f : PowerSeries S} (hf : f ∈ Ideal.span {(PowerSeries.X : PowerSeries S) ^ k}) :
    PowerSeries.coeff m f = 0 := by
  rw [Ideal.mem_span_singleton] at hf
  obtain ⟨q, rfl⟩ := hf
  exact powerSeries_coeff_X_pow_mul_of_lt hmk q

/-- A formal power series whose coefficients of degree `< k` vanish is divisible by `X ^ k`. -/
theorem powerSeries_eq_X_pow_mul_of_coeff_lt {S : Type*} [CommRing S] (k : ℕ)
    (f : PowerSeries S) (hf : ∀ r < k, PowerSeries.coeff r f = 0) :
    f = PowerSeries.X ^ k * PowerSeries.mk (fun r => PowerSeries.coeff (k + r) f) := by
  ext m
  by_cases hmk : m < k
  · rw [hf m hmk, powerSeries_coeff_X_pow_mul_of_lt hmk]
  · push Not at hmk
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmk
    rw [powerSeries_coeff_X_pow_mul, PowerSeries.coeff_mk]

/-- Constant term of evaluating a `PowerSeries S`-coefficient polynomial at `f : Fin n → S⟦X⟧`. -/
theorem powerSeries_constantCoeff_aeval {n : ℕ} {S : Type*} [CommRing S]
    (p : MvPolynomial (Fin n) (PowerSeries S)) (f : Fin n → PowerSeries S) :
    PowerSeries.constantCoeff (MvPolynomial.aeval f p) =
      MvPolynomial.aeval (fun j => PowerSeries.constantCoeff (f j))
        (MvPolynomial.map PowerSeries.constantCoeff p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    simp

/-- Constant term of evaluating an `R`-coefficient polynomial at `f : Fin n → S⟦X⟧`. -/
theorem powerSeries_constantCoeff_aeval_base {n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (p : MvPolynomial (Fin n) R) (f : Fin n → PowerSeries S) :
    PowerSeries.constantCoeff (MvPolynomial.aeval f p) =
      MvPolynomial.aeval (fun j => PowerSeries.constantCoeff (f j)) p := by
  let φ : PowerSeries S →ₐ[R] S :=
    { toRingHom := PowerSeries.constantCoeff
      commutes' := fun r => by
        change PowerSeries.constantCoeff (algebraMap R (PowerSeries S) r) = algebraMap R S r
        rw [IsScalarTower.algebraMap_apply R S (PowerSeries S), PowerSeries.algebraMap_eq,
          PowerSeries.constantCoeff_C] }
  exact MvPolynomial.comp_aeval_apply f φ p

/-- **Exact `k`-th coefficient Taylor formula for `PowerSeries S`** (`k ≥ 1`):
if `f, g : Fin n → PowerSeries S` agree in all degrees `< k`, then
`coeff k (p(f)) = coeff k (p(g)) + ∑ j, (∂_j p₀)(g₀) * (coeff k (f j) - coeff k (g j))`,
where `p₀ = map constantCoeff p` and `g₀ = constantCoeff ∘ g`. -/
theorem powerSeries_coeff_aeval_add_X_pow {n : ℕ} {S : Type*} [CommRing S]
    (p : MvPolynomial (Fin n) (PowerSeries S)) {k : ℕ} (hk : 0 < k)
    (f g : Fin n → PowerSeries S)
    (hfg : ∀ j, ∀ r < k, PowerSeries.coeff r (f j) = PowerSeries.coeff r (g j)) :
    PowerSeries.coeff k (MvPolynomial.aeval f p) =
      PowerSeries.coeff k (MvPolynomial.aeval g p) +
        ∑ j : Fin n,
          MvPolynomial.aeval (fun l => PowerSeries.constantCoeff (g l))
            (MvPolynomial.pderiv j (MvPolynomial.map PowerSeries.constantCoeff p)) *
            (PowerSeries.coeff k (f j) - PowerSeries.coeff k (g j)) := by
  let I : Ideal (PowerSeries S) := Ideal.span {(PowerSeries.X : PowerSeries S) ^ k}
  have hmem : ∀ j, f j - g j ∈ I := by
    intro j
    rw [Ideal.mem_span_singleton]
    refine ⟨PowerSeries.mk (fun r => PowerSeries.coeff (k + r) (f j - g j)), ?_⟩
    exact powerSeries_eq_X_pow_mul_of_coeff_lt k (f j - g j) fun r hr => by
      simp [map_sub, hfg j r hr]
  have htaylor := mvPoly_taylor_mod_ideal_sq (R := PowerSeries S) (S := PowerSeries S) I p g (f - g)
    hmem
  have hadd : g + (f - g) = f := by ext j; simp
  rw [hadd] at htaylor
  have hI2 : I ^ 2 = Ideal.span {(PowerSeries.X : PowerSeries S) ^ (2 * k)} := by
    simp only [I, Ideal.span_singleton_pow, ← pow_mul, mul_comm k 2]
  rw [hI2] at htaylor
  have hzero := powerSeries_coeff_eq_zero_of_mem_span_X_pow (by omega : k < 2 * k) htaylor
  simp only [map_sub, map_sum] at hzero
  have hterm : ∀ j : Fin n,
      PowerSeries.coeff k (MvPolynomial.aeval g (MvPolynomial.pderiv j p) * (f - g) j) =
        MvPolynomial.aeval (fun l => PowerSeries.constantCoeff (g l))
          (MvPolynomial.pderiv j (MvPolynomial.map PowerSeries.constantCoeff p)) *
          (PowerSeries.coeff k (f j) - PowerSeries.coeff k (g j)) := by
    intro j
    set h_j : PowerSeries S := PowerSeries.mk (fun r => PowerSeries.coeff (k + r) (f j - g j))
    have hfac : (f - g) j = PowerSeries.X ^ k * h_j :=
      powerSeries_eq_X_pow_mul_of_coeff_lt k (f j - g j) fun r hr => by
        simp [map_sub, hfg j r hr]
    rw [hfac, mul_left_comm]
    have hck :=
      powerSeries_coeff_X_pow_mul k 0 (MvPolynomial.aeval g (MvPolynomial.pderiv j p) * h_j)
    rw [add_zero] at hck
    rw [hck, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      powerSeries_constantCoeff_aeval, MvPolynomial.pderiv_map]
    dsimp only [h_j]
    rw [PowerSeries.constantCoeff_mk, add_zero, map_sub]
  simp_rw [hterm] at hzero
  exact eq_of_sub_eq_zero (by linear_combination hzero)

/-- `Polynomial` analogue of `powerSeries_coeff_X_pow_mul_of_lt`: elements of
`Ideal.span {Polynomial.X ^ k}` have `coeff m = 0` for all `m < k`. -/
theorem poly_coeff_eq_zero_of_mem_span_X_pow {S : Type*} [CommRing S] {m k : ℕ}
    (hmk : m < k) {f : Polynomial S} (hf : f ∈ Ideal.span {(Polynomial.X : Polynomial S) ^ k}) :
    f.coeff m = 0 := by
  rw [Ideal.mem_span_singleton] at hf
  obtain ⟨q, rfl⟩ := hf
  rw [Polynomial.coeff_X_pow_mul', ite_eq_right (Nat.not_le.2 hmk)]

/-- A polynomial whose coefficients of degree `< k` vanish is divisible by `X ^ k`. -/
theorem poly_mem_span_X_pow_of_coeff_lt {S : Type*} [CommRing S] (k : ℕ)
    (f : Polynomial S) (hf : ∀ r < k, f.coeff r = 0) :
    f ∈ Ideal.span {(Polynomial.X : Polynomial S) ^ k} := by
  rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  exact hf

/-- Constant term of evaluating an `R`-coefficient polynomial at `f : Fin n → Polynomial S`. -/
theorem poly_coeff_zero_aeval {n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (p : MvPolynomial (Fin n) R) (f : Fin n → Polynomial S) :
    (MvPolynomial.aeval f p).coeff 0 = MvPolynomial.aeval (fun j => (f j).coeff 0) p := by
  let φ : Polynomial S →ₐ[R] S :=
    { toRingHom := Polynomial.evalRingHom 0
      commutes' := fun r => by
        change Polynomial.eval 0 (algebraMap R (Polynomial S) r) = algebraMap R S r
        rw [IsScalarTower.algebraMap_apply R S (Polynomial S)]
        simp }
  have hcomp := MvPolynomial.comp_aeval_apply f φ p
  rw [Polynomial.coeff_zero_eq_eval_zero]
  refine hcomp.trans ?_
  exact congrArg (fun fn => MvPolynomial.aeval fn p)
    (funext fun j => (Polynomial.coeff_zero_eq_eval_zero (f j)).symm)

/-- **Exact `k`-th coefficient Taylor formula for `Polynomial S`** (`k ≥ 1`):
if `f, g : Fin n → Polynomial S` agree in all degrees `< k`, then
`coeff k (p(f)) = coeff k (p(g)) + ∑ j, (∂_j p)(g₀) * (coeff k (f j) - coeff k (g j))`. -/
theorem poly_coeff_aeval_add_X_pow {n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (p : MvPolynomial (Fin n) R) {k : ℕ} (hk : 0 < k)
    (f g : Fin n → Polynomial S)
    (hfg : ∀ j, ∀ r < k, (f j).coeff r = (g j).coeff r) :
    (MvPolynomial.aeval f p).coeff k =
      (MvPolynomial.aeval g p).coeff k +
        ∑ j : Fin n,
          MvPolynomial.aeval (fun l => (g l).coeff 0) (MvPolynomial.pderiv j p) *
            ((f j).coeff k - (g j).coeff k) := by
  let I : Ideal (Polynomial S) := Ideal.span {(Polynomial.X : Polynomial S) ^ k}
  have hmem : ∀ j, f j - g j ∈ I := fun j =>
    poly_mem_span_X_pow_of_coeff_lt k (f j - g j) fun r hr => by
      simp [hfg j r hr]
  have htaylor := mvPoly_taylor_mod_ideal_sq I p g (f - g) hmem
  have hadd : g + (f - g) = f := by ext j; simp
  rw [hadd] at htaylor
  have hI2 : I ^ 2 = Ideal.span {(Polynomial.X : Polynomial S) ^ (2 * k)} := by
    simp only [I, Ideal.span_singleton_pow, ← pow_mul, mul_comm k 2]
  rw [hI2] at htaylor
  have hzero := poly_coeff_eq_zero_of_mem_span_X_pow (by omega : k < 2 * k) htaylor
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub] at hzero
  rw [show (∑ j : Fin n, MvPolynomial.aeval g (MvPolynomial.pderiv j p) * (f - g) j).coeff k =
      ∑ j : Fin n, (MvPolynomial.aeval g (MvPolynomial.pderiv j p) * (f - g) j).coeff k from
    map_sum (Polynomial.lcoeff S k) _ _] at hzero
  have hterm : ∀ j : Fin n,
      (MvPolynomial.aeval g (MvPolynomial.pderiv j p) * (f - g) j).coeff k =
        MvPolynomial.aeval (fun l => (g l).coeff 0) (MvPolynomial.pderiv j p) *
          ((f j).coeff k - (g j).coeff k) := by
    intro j
    have hdvd : (Polynomial.X : Polynomial S) ^ k ∣ (f j - g j) :=
      (Ideal.mem_span_singleton).1 (hmem j)
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q.coeff 0 = (f j).coeff k - (g j).coeff k := by
      have := congrArg (fun u : Polynomial S => u.coeff k) hq
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl,
        Nat.sub_self] at this
      exact this.symm
    change (MvPolynomial.aeval g (MvPolynomial.pderiv j p) * (f j - g j)).coeff k = _
    rw [hq, mul_left_comm, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      Polynomial.mul_coeff_zero, poly_coeff_zero_aeval, hq0]
  simp_rw [hterm] at hzero
  exact eq_of_sub_eq_zero (by linear_combination hzero)

/-! #### 2.4 Full Formal Power Series Multivariate Hensel Lifting -/

/-- Auxiliary polynomial truncation of a sequence of coefficient vectors up to degree `< k`. -/
def truncSeriesPrefix {n : ℕ} {S : Type*} [CommRing S] {k : ℕ}
    (c : ∀ r : ℕ, r < k → Fin n → S) : Fin n → PowerSeries S :=
  fun j => PowerSeries.mk fun r => if hr : r < k then c r hr j else 0

theorem coeff_truncSeriesPrefix {n : ℕ} {S : Type*} [CommRing S] {k : ℕ}
    (c : ∀ r : ℕ, r < k → Fin n → S) (j : Fin n) (r : ℕ) :
    PowerSeries.coeff r (truncSeriesPrefix c j) = if hr : r < k then c r hr j else 0 :=
  PowerSeries.coeff_mk r _

/-- Recursive degree-`k` partial sum of the formal power series Hensel lift for a system
`G : Fin m → MvPolynomial (Fin n) (PowerSeries S)` with base solution `a₀` and right inverse
`B`. -/
def henselSeriesPrefix {m n : ℕ} {S : Type*} [CommRing S]
    (G : Fin m → MvPolynomial (Fin n) (PowerSeries S))
    (a₀ : Fin n → S) (B : Matrix (Fin n) (Fin m) S) : ℕ → Fin n → PowerSeries S
  | 0 => fun j => PowerSeries.C (a₀ j)
  | k + 1 =>
    let g := henselSeriesPrefix G a₀ B k
    let c := -(B.mulVec fun i => PowerSeries.coeff (k + 1) (MvPolynomial.aeval g (G i)))
    fun j => g j + PowerSeries.monomial (k + 1) (c j)

/-- All coefficients of `henselSeriesPrefix G a₀ B k` of degree strictly greater than `k` vanish. -/
theorem coeff_henselSeriesPrefix_of_gt {m n : ℕ} {S : Type*} [CommRing S]
    (G : Fin m → MvPolynomial (Fin n) (PowerSeries S))
    (a₀ : Fin n → S) (B : Matrix (Fin n) (Fin m) S) (k : ℕ) {r : ℕ} (hkr : k < r) (j : Fin n) :
    PowerSeries.coeff r (henselSeriesPrefix G a₀ B k j) = 0 := by
  induction k with
  | zero =>
    exact PowerSeries.coeff_C_of_ne_zero (Nat.ne_of_gt hkr)
  | succ k ih =>
    simp only [henselSeriesPrefix, map_add, PowerSeries.coeff_monomial]
    rw [ih (Nat.lt_of_succ_lt hkr), ite_eq_right (Nat.ne_of_gt hkr), add_zero]

/-- Coefficients of degree `≤ k` stabilize along `henselSeriesPrefix`. -/
theorem coeff_henselSeriesPrefix_eq_of_le {m n : ℕ} {S : Type*} [CommRing S]
    (G : Fin m → MvPolynomial (Fin n) (PowerSeries S))
    (a₀ : Fin n → S) (B : Matrix (Fin n) (Fin m) S) {r k : ℕ} (hrk : r ≤ k) (j : Fin n) :
    PowerSeries.coeff r (henselSeriesPrefix G a₀ B k j) =
      PowerSeries.coeff r (henselSeriesPrefix G a₀ B r j) := by
  induction k with
  | zero =>
    obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hrk
    rfl
  | succ k ih =>
    by_cases h : r = k + 1
    · subst h
      rfl
    · have hrk' : r ≤ k := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hrk h)
      simp only [henselSeriesPrefix, map_add, PowerSeries.coeff_monomial, ite_eq_right h, add_zero]
      exact ih hrk'

/-- The `k`-th coefficient vector of the formal power series Hensel lift. -/
def henselSeriesCoeffs {m n : ℕ} {S : Type*} [CommRing S]
    (G : Fin m → MvPolynomial (Fin n) (PowerSeries S))
    (a₀ : Fin n → S) (B : Matrix (Fin n) (Fin m) S) (k : ℕ) (j : Fin n) : S :=
  PowerSeries.coeff k (henselSeriesPrefix G a₀ B k j)

/-- The formal power series tuple built from `henselSeriesCoeffs`. -/
def henselSeries {m n : ℕ} {S : Type*} [CommRing S]
    (G : Fin m → MvPolynomial (Fin n) (PowerSeries S))
    (a₀ : Fin n → S) (B : Matrix (Fin n) (Fin m) S) : Fin n → PowerSeries S :=
  fun j => PowerSeries.mk fun k => henselSeriesCoeffs G a₀ B k j

@[simp]
theorem henselSeries_constantCoeff {m n : ℕ} {S : Type*} [CommRing S]
    (G : Fin m → MvPolynomial (Fin n) (PowerSeries S))
    (a₀ : Fin n → S) (B : Matrix (Fin n) (Fin m) S) (j : Fin n) :
    PowerSeries.constantCoeff (henselSeries G a₀ B j) = a₀ j := by
  simp [henselSeries, henselSeriesCoeffs, henselSeriesPrefix]

/-- **Full formal power series multivariate Hensel lifting (`hensel_powerSeries_lift`)**:
given a polynomial system `G : Fin m → MvPolynomial (Fin n) (PowerSeries S)` with constant-term
reduction `G₀ i = (G i).map constantCoeff`, a base solution `a₀` with `G₀(a₀) = 0`, and a right
inverse `B` to `evalJacobian G₀ a₀`, `henselSeries G a₀ B` is an exact formal power series zero
of `G` with constant term `a₀`. -/
theorem hensel_powerSeries_lift {m n : ℕ} {S : Type*} [CommRing S]
    (G : Fin m → MvPolynomial (Fin n) (PowerSeries S))
    (a₀ : Fin n → S) (B : Matrix (Fin n) (Fin m) S)
    (ha₀ : ∀ i, evalSystem (fun t => MvPolynomial.map PowerSeries.constantCoeff (G t)) a₀ i = 0)
    (hB : evalJacobian (fun t => MvPolynomial.map PowerSeries.constantCoeff (G t)) a₀ * B = 1) :
    (∀ j, PowerSeries.constantCoeff (henselSeries G a₀ B j) = a₀ j) ∧
    (∀ i, MvPolynomial.aeval (henselSeries G a₀ B) (G i) = 0) := by
  refine ⟨fun j => henselSeries_constantCoeff G a₀ B j, fun i => ?_⟩
  ext k
  rw [map_zero]
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, powerSeries_constantCoeff_aeval]
    have hconst : (fun j => PowerSeries.constantCoeff (henselSeries G a₀ B j)) = a₀ :=
      funext (henselSeries_constantCoeff G a₀ B)
    rw [hconst]
    exact ha₀ i
  | succ k =>
    let g := henselSeriesPrefix G a₀ B k
    have hfg : ∀ j, ∀ r < k + 1,
        PowerSeries.coeff r (henselSeries G a₀ B j) = PowerSeries.coeff r (g j) := by
      intro j r hr
      simp only [henselSeries, henselSeriesCoeffs, PowerSeries.coeff_mk]
      exact (coeff_henselSeriesPrefix_eq_of_le G a₀ B (Nat.le_of_lt_succ hr) j).symm
    have htaylor := powerSeries_coeff_aeval_add_X_pow (G i) (Nat.succ_pos k)
      (henselSeries G a₀ B) g hfg
    have hg0 : (fun l => PowerSeries.constantCoeff (g l)) = a₀ := by
      ext l
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simpa [henselSeriesPrefix] using
        coeff_henselSeriesPrefix_eq_of_le G a₀ B (Nat.zero_le k) l
    have hck : ∀ j,
        PowerSeries.coeff (k + 1) (henselSeries G a₀ B j) - PowerSeries.coeff (k + 1) (g j) =
          -(B.mulVec fun t => PowerSeries.coeff (k + 1) (MvPolynomial.aeval g (G t))) j := by
      intro j
      have hgk : PowerSeries.coeff (k + 1) (g j) = 0 :=
        coeff_henselSeriesPrefix_of_gt G a₀ B k (Nat.lt_succ_self k) j
      rw [hgk, sub_zero]
      simp only [henselSeries, henselSeriesCoeffs, PowerSeries.coeff_mk, henselSeriesPrefix,
        map_add, PowerSeries.coeff_monomial_same]
      rw [show PowerSeries.coeff (k + 1) (henselSeriesPrefix G a₀ B k j) = 0 from hgk, zero_add]
      rfl
    rw [htaylor, hg0]
    simp_rw [hck]
    have hsum :
        (∑ j : Fin n,
          MvPolynomial.aeval a₀
            (MvPolynomial.pderiv j (MvPolynomial.map PowerSeries.constantCoeff (G i))) *
            -(B.mulVec fun t => PowerSeries.coeff (k + 1) (MvPolynomial.aeval g (G t))) j) =
          -((evalJacobian (fun t => MvPolynomial.map PowerSeries.constantCoeff (G t)) a₀ * B).mulVec
            (fun t => PowerSeries.coeff (k + 1) (MvPolynomial.aeval g (G t)))) i := by
      rw [← Matrix.mulVec_mulVec]
      simp only [evalJacobian, Matrix.mulVec, dotProduct, Matrix.map_apply, jacobianMatrix_apply,
        mul_neg, Finset.sum_neg_distrib]
    rw [hsum, hB, Matrix.one_mulVec]
    simp

/-- **Uniqueness of formal power series Hensel lifting (`hensel_powerSeries_lift_unique`)**:
if `evalJacobian G₀ a₀` has a left inverse `L` (in particular when `m = n` and invertible), then
there is at most one formal power series solution `f : Fin n → PowerSeries S` of `G(f) = 0` with
constant term `a₀`. -/
theorem hensel_powerSeries_lift_unique {m n : ℕ} {S : Type*} [CommRing S]
    (G : Fin m → MvPolynomial (Fin n) (PowerSeries S))
    (a₀ : Fin n → S) (L : Matrix (Fin n) (Fin m) S)
    (hL : L * evalJacobian (fun t => MvPolynomial.map PowerSeries.constantCoeff (G t)) a₀ = 1)
    {f₁ f₂ : Fin n → PowerSeries S}
    (hf₁0 : ∀ j, PowerSeries.constantCoeff (f₁ j) = a₀ j)
    (hf₂0 : ∀ j, PowerSeries.constantCoeff (f₂ j) = a₀ j)
    (hsol₁ : ∀ i, MvPolynomial.aeval f₁ (G i) = 0)
    (hsol₂ : ∀ i, MvPolynomial.aeval f₂ (G i) = 0) :
    f₁ = f₂ := by
  have hcoeff : ∀ k : ℕ, ∀ j : Fin n,
      PowerSeries.coeff k (f₁ j) = PowerSeries.coeff k (f₂ j) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero =>
        intro j
        simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hf₁0 j, hf₂0 j]
      | succ k =>
        have hlt : ∀ j, ∀ r < k + 1, PowerSeries.coeff r (f₁ j) = PowerSeries.coeff r (f₂ j) :=
          fun j r hr => ih r hr j
        have hJ :
            (evalJacobian (fun t => MvPolynomial.map PowerSeries.constantCoeff (G t)) a₀).mulVec
              (fun j => PowerSeries.coeff (k + 1) (f₁ j) - PowerSeries.coeff (k + 1) (f₂ j)) =
              0 := by
          ext i
          have htaylor := powerSeries_coeff_aeval_add_X_pow (G i) (Nat.succ_pos k) f₁ f₂ hlt
          rw [hsol₁ i, hsol₂ i, map_zero] at htaylor
          have hf₂0_fn : (fun l => PowerSeries.constantCoeff (f₂ l)) = a₀ := funext hf₂0
          rw [hf₂0_fn] at htaylor
          simpa [evalJacobian, Matrix.mulVec, dotProduct] using htaylor.symm
        have hmul := congrArg L.mulVec hJ
        rw [Matrix.mulVec_mulVec, hL, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
        intro j
        exact sub_eq_zero.1 (congr_fun hmul j)
  ext j k
  exact hcoeff k j

/-- Substitution of free-coordinate power series `u : Fin d → PowerSeries S` into a system
`F : Fin m → MvPolynomial (Fin n) R` along a coordinate split `e : Fin m ⊕ Fin d ≃ Fin n`,
producing a `PowerSeries S`-coefficient polynomial system in the `m` dependent variables. -/
def substFreeSeries {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    (u : Fin d → PowerSeries S) : Fin m → MvPolynomial (Fin m) (PowerSeries S) :=
  fun i =>
    MvPolynomial.aeval
      (fun j : Fin n =>
        match e.symm j with
        | Sum.inl i' => MvPolynomial.X i'
        | Sum.inr l => MvPolynomial.C (u l))
      (F i)

theorem aeval_substFreeSeries {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    (u : Fin d → PowerSeries S) (v : Fin m → PowerSeries S) (i : Fin m) :
    MvPolynomial.aeval v (substFreeSeries F e u i) =
      MvPolynomial.aeval (fun j => Sum.elim v u (e.symm j)) (F i) := by
  let ψ : MvPolynomial (Fin m) (PowerSeries S) →ₐ[R] PowerSeries S :=
    (MvPolynomial.aeval v).restrictScalars R
  have hcomp := MvPolynomial.comp_aeval_apply
    (fun j : Fin n =>
      match e.symm j with
      | Sum.inl i' => (MvPolynomial.X i' : MvPolynomial (Fin m) (PowerSeries S))
      | Sum.inr l => MvPolynomial.C (u l)) ψ (F i)
  refine hcomp.trans ?_
  congr 1
  ext j
  cases h : e.symm j <;> simp [ψ, h]

theorem map_constantCoeff_substFreeSeries {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    (u : Fin d → PowerSeries S) (i : Fin m) :
    MvPolynomial.map PowerSeries.constantCoeff (substFreeSeries F e u i) =
      MvPolynomial.aeval
        (fun j : Fin n =>
          match e.symm j with
          | Sum.inl i' => (MvPolynomial.X i' : MvPolynomial (Fin m) S)
          | Sum.inr l => MvPolynomial.C (PowerSeries.constantCoeff (u l)))
        (F i) := by
  let φ : MvPolynomial (Fin m) (PowerSeries S) →ₐ[R] MvPolynomial (Fin m) S :=
    { toRingHom := MvPolynomial.map PowerSeries.constantCoeff
      commutes' := fun r => by
        rw [IsScalarTower.algebraMap_apply R (PowerSeries S) (MvPolynomial (Fin m) (PowerSeries S)),
          IsScalarTower.algebraMap_apply R S (MvPolynomial (Fin m) S),
          IsScalarTower.algebraMap_apply R S (PowerSeries S)]
        simp [PowerSeries.algebraMap_eq] }
  have hcomp := MvPolynomial.comp_aeval_apply
    (fun j : Fin n =>
      match e.symm j with
      | Sum.inl i' => (MvPolynomial.X i' : MvPolynomial (Fin m) (PowerSeries S))
      | Sum.inr l => MvPolynomial.C (u l)) φ (F i)
  refine hcomp.trans ?_
  congr 1
  ext j
  cases h : e.symm j <;> simp [φ, h]

/-- Helper: partial derivative of `substFreeSeries` specialized at `t = 0` recovers the dependent
Jacobian submatrix `evalJacobianDep F e a₀`. -/
theorem evalJacobian_substFreeSeries_zero {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    (a₀ : Fin n → S) (u : Fin d → PowerSeries S)
    (hu : ∀ l, PowerSeries.constantCoeff (u l) = a₀ (e (Sum.inr l))) :
    evalJacobian (fun t => MvPolynomial.map PowerSeries.constantCoeff (substFreeSeries F e u t))
        (fun i => a₀ (e (Sum.inl i))) =
      evalJacobianDep F e a₀ := by
  let g : Fin n → MvPolynomial (Fin m) S := fun j =>
    match e.symm j with
    | Sum.inl i' => MvPolynomial.X i'
    | Sum.inr l => MvPolynomial.C (PowerSeries.constantCoeff (u l))
  have hg_eval : ∀ j, MvPolynomial.aeval (fun i => a₀ (e (Sum.inl i))) (g j) = a₀ j := by
    intro j
    have hj := e.apply_symm_apply j
    rw [← hj]
    cases h : e.symm j with
    | inl i' => simp [g]
    | inr l => simp [g, hu l]
  ext i i'
  simp only [evalJacobian_apply, evalJacobianDep_apply, map_constantCoeff_substFreeSeries]
  have hmap : ∀ p : MvPolynomial (Fin n) R,
      MvPolynomial.aeval g p = MvPolynomial.aeval g (MvPolynomial.map (algebraMap R S) p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p j hp => simp [map_mul, hp]
  rw [hmap (F i), pderiv_aeval (R := S) g (MvPolynomial.map (algebraMap R S) (F i)) i']
  rw [map_sum]
  have hterm : ∀ j : Fin n,
      MvPolynomial.aeval (fun k => a₀ (e (Sum.inl k)))
        (MvPolynomial.aeval g (MvPolynomial.pderiv j (MvPolynomial.map (algebraMap R S) (F i))) *
          MvPolynomial.pderiv i' (g j)) =
      if j = e (Sum.inl i') then evalJacobian F a₀ i (e (Sum.inl i')) else 0 := by
    intro j
    rw [map_mul]
    by_cases hj : j = e (Sum.inl i')
    · subst hj
      have hpg : MvPolynomial.pderiv i' (g (e (Sum.inl i'))) = 1 := by simp [g]
      rw [hpg, map_one, mul_one, ite_eq_left rfl]
      rw [MvPolynomial.comp_aeval_apply]
      have hfun : (fun k => MvPolynomial.aeval (fun t => a₀ (e (Sum.inl t))) (g k)) = a₀ :=
        funext hg_eval
      rw [hfun, MvPolynomial.pderiv_map]
      simp only [evalJacobian_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      rfl
    · have hpg : MvPolynomial.pderiv i' (g j) = 0 := by
        dsimp only [g]
        cases h : e.symm j with
        | inl k =>
          have hne : k ≠ i' := by
            intro hk
            subst hk
            exact hj (e.symm.injective (by simp [h]))
          exact MvPolynomial.pderiv_X_of_ne hne
        | inr l =>
          exact MvPolynomial.pderiv_C
      rw [hpg, map_zero, mul_zero, ite_eq_right hj]
  simp_rw [hterm]
  simp

/-- **Parametric formal power series multivariate Hensel lifting**
(`hensel_powerSeries_lift_param`):
given `F : Fin m → MvPolynomial (Fin n) R`, a coordinate split `e : Fin m ⊕ Fin d ≃ Fin n`, a base
zero `a₀` of `F` over `S` where the `m × m` dependent Jacobian `evalJacobianDep F e a₀` is
invertible, and ANY prescribed free-coordinate power series `u : Fin d → PowerSeries S` with
`constantCoeff (u l) = a₀ (e (Sum.inr l))`, there exists a UNIQUE formal power series solution
`f : Fin n → PowerSeries S` of `F(f) = 0` with `constantCoeff (f j) = a₀ j` and
`f (e (Sum.inr l)) = u l`. -/
theorem hensel_powerSeries_lift_param {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    (a₀ : Fin n → S) (B_dep : Matrix (Fin m) (Fin m) S)
    (ha₀ : ∀ i, evalSystem F a₀ i = 0)
    (hJB : evalJacobianDep F e a₀ * B_dep = 1) (hBJ : B_dep * evalJacobianDep F e a₀ = 1)
    (u : Fin d → PowerSeries S)
    (hu : ∀ l, PowerSeries.constantCoeff (u l) = a₀ (e (Sum.inr l))) :
    ∃! f : Fin n → PowerSeries S,
      (∀ j, PowerSeries.constantCoeff (f j) = a₀ j) ∧
      (∀ l, f (e (Sum.inr l)) = u l) ∧
      (∀ i, MvPolynomial.aeval f (F i) = 0) := by
  let G := substFreeSeries F e u
  let v₀ : Fin m → S := fun i => a₀ (e (Sum.inl i))
  have hG₀ : ∀ i,
      evalSystem (fun t => MvPolynomial.map PowerSeries.constantCoeff (G t)) v₀ i = 0 := by
    intro i
    simp only [evalSystem_apply, G, map_constantCoeff_substFreeSeries]
    let ψ : MvPolynomial (Fin m) S →ₐ[R] S := (MvPolynomial.aeval v₀).restrictScalars R
    change ψ _ = 0
    rw [MvPolynomial.comp_aeval_apply]
    have hfun : (fun j : Fin n =>
        ψ
          (match e.symm j with
          | Sum.inl i' => (MvPolynomial.X i' : MvPolynomial (Fin m) S)
          | Sum.inr l => MvPolynomial.C (PowerSeries.constantCoeff (u l)))) = a₀ := by
      ext j
      have hj := e.apply_symm_apply j
      rw [← hj]
      cases h : e.symm j with
      | inl i' => simp [ψ, v₀]
      | inr l => simp [ψ, hu l]
    rw [hfun]
    exact ha₀ i
  have hJG : evalJacobian (fun t => MvPolynomial.map PowerSeries.constantCoeff (G t)) v₀ =
      evalJacobianDep F e a₀ :=
    evalJacobian_substFreeSeries_zero F e a₀ u hu
  have hlift := hensel_powerSeries_lift G v₀ B_dep hG₀ (by rw [hJG]; exact hJB)
  let v := henselSeries G v₀ B_dep
  let f : Fin n → PowerSeries S := fun j => Sum.elim v u (e.symm j)
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j
    have hj := e.apply_symm_apply j
    rw [← hj]
    cases h : e.symm j with
    | inl i' => simp [f, v, v₀]
    | inr l => simp [f, hu l]
  · intro l
    simp [f]
  · intro i
    rw [← aeval_substFreeSeries F e u v i]
    exact hlift.2 i
  · rintro f' ⟨hf'0, hf'u, hf'sol⟩
    let v' : Fin m → PowerSeries S := fun i => f' (e (Sum.inl i))
    have hf'_eq : f' = fun j => Sum.elim v' u (e.symm j) := by
      ext j
      have hj := e.apply_symm_apply j
      rw [← hj]
      cases h : e.symm j with
      | inl i' => simp [v']
      | inr l => simp [hf'u l]
    have hv'sol : ∀ i, MvPolynomial.aeval v' (G i) = 0 := fun i => by
      rw [aeval_substFreeSeries, ← hf'_eq]
      exact hf'sol i
    have hv'_eq : v' = v :=
      hensel_powerSeries_lift_unique G v₀ B_dep (by rw [hJG]; exact hBJ)
        (fun i => hf'0 (e (Sum.inl i))) hlift.1 hv'sol hlift.2
    rw [hf'_eq, hv'_eq]

end MultivariateHensel

end ExoticS4.SmoothJetBundleHensel
