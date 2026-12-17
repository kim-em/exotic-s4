/-
Classical `PGL₂` pants character algebra: `ℤˣ × ℤˣ` sign invariants on `R[x, y, z]`,
free rank-2 structure over `R[x², y², z²]`, `AdjoinRoot` presentation, odd deck involution,
trace/norm formulas, and discriminant `4 u v w`.
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Classical pants character algebra

Paper X, Theorem 8.5(2) (l. 8088–8089), §10.3 (l. 6281–6313), and §13.1
(`blueprint/notes-D-sec11-15.md` §C.8 & §13.1; `blueprint/notes-C-sec8-10.md` §10.3).

On a pair of pants (`π₁ = F₂`), the `SL₂` character ring is `R[x, y, z]` (`MvPolynomial (Fin 3) R`)
where `x, y, z` are the three cuff traces, and the `PGL₂` character functions are the invariants
under the `ℤˣ × ℤˣ` sign-flip action `(ε₁, ε₂) · (x, y, z) = (ε₁ x, ε₂ y, ε₁ ε₂ z)`.

## Main definitions and results

* `signAction`, `signActionEquiv`: the `ℤˣ × ℤˣ` sign-flip action on `MvPolynomial (Fin 3) R`.
* `pantsInvariants R`: the fixed subalgebra of `signAction`.
* `mem_pantsInvariants_iff`: when `IsRegular (2 : R)`, a polynomial belongs to
  `pantsInvariants R` iff every monomial in its support has all three exponents of the same parity.
* `sqHom`, `pantsInvariantsLinearEquivProd`, `pantsInvariantsBasis`: embedding
  `R[u, v, w] →ₐ[R] R[x, y, z]` via `(u, v, w) ↦ (x², y², z²)`, explicit `R[u, v, w]`-linear
  equivalence `pantsInvariants R ≃ₗ[R[u, v, w]] (R[u, v, w] × R[u, v, w])` with inverse
  `(p, q) ↦ p(x², y², z²) + (x y z) q(x², y², z²)`, and the rank-2 basis `{1, b}` (`b = x y z`).
* `pantsInvariantsAlgEquivAdjoinRoot`: explicit `R[u, v, w]`-algebra equivalence
  `AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (X 0 * X 1 * X 2)) ≃ₐ[R[u, v, w]]`
  `pantsInvariants R` sending `AdjoinRoot.root _` to `b`.
* `deckInvolution`, `deckInvolution_b`: the odd deck involution `(x, y, z) ↦ (-x, y, z)` restricts
  to an `R[u, v, w]`-algebra automorphism fixing `R[x², y², z²]` and sending `b ↦ -b`.
* `trace_norm_formulas`: `Algebra.trace` and `Algebra.norm` on `p • 1 + q • b` equal `2 * p` and
  `p ^ 2 - (X 0 * X 1 * X 2) * q ^ 2`, matching `α + σ(α)` and `α * σ(α)`.
* `traceMatrix_pantsInvariantsBasis`, `traceForm_discriminant_eq`, `isUnit_map_discriminant`:
  the trace-form matrix of `{1, b}` is `!![2, 0; 0, 2 * u * v * w]` with discriminant
  `4 * u * v * w`, which becomes a unit whenever `2, u, v, w` are inverted.
-/

@[expose] public noncomputable section

namespace ExoticS4.PantsCharacterAlgebra

open MvPolynomial

variable {R : Type*} [CommRing R]

/-! ### 1. The `ℤˣ × ℤˣ` sign-flip action and invariant subalgebra -/

/-- The triple of signs `(ε₁, ε₂, ε₁ * ε₂)` assigned to `(ε₁, ε₂) : ℤˣ × ℤˣ`. -/
def signVec (g : ℤˣ × ℤˣ) : Fin 3 → ℤˣ :=
  ![g.1, g.2, g.1 * g.2]

theorem signVec_mul (g h : ℤˣ × ℤˣ) (i : Fin 3) :
    signVec (g * h) i = signVec g i * signVec h i := by
  fin_cases i
  · rfl
  · rfl
  · exact mul_mul_mul_comm g.1 h.1 g.2 h.2

/-- The sign factor `g.1 ^ (m 0 + m 2) * g.2 ^ (m 1 + m 2)` by which `g` scales the monomial `m`. -/
def monomialSign (g : ℤˣ × ℤˣ) (m : Fin 3 →₀ ℕ) : ℤˣ :=
  g.1 ^ (m 0 + m 2) * g.2 ^ (m 1 + m 2)

private theorem units_int_sq_one (ε : ℤˣ) : ε ^ 2 = 1 := by
  rw [sq, Int.units_mul_self]

private theorem units_int_pow_eq_one_of_even (ε : ℤˣ) {n : ℕ} (hn : n % 2 = 0) :
    ε ^ n = 1 := by
  obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hn
  rw [pow_mul, units_int_sq_one, one_pow]

private theorem neg_one_pow_of_odd {n : ℕ} (hn : n % 2 = 1) :
    ((-1 : ℤˣ) ^ n : ℤˣ) = -1 := by
  have h : n = 2 * (n / 2) + 1 := by omega
  rw [h, pow_add, pow_mul, units_int_sq_one, one_pow, one_mul, pow_one]

/-- The `ℤˣ × ℤˣ` sign-flip action on `MvPolynomial (Fin 3) R`, sending
`(X 0, X 1, X 2)` to `(ε₁ • X 0, ε₂ • X 1, (ε₁ * ε₂) • X 2)`. -/
def signAction (g : ℤˣ × ℤˣ) : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 3) R :=
  MvPolynomial.aeval fun i => ((signVec g i : ℤ) : R) • MvPolynomial.X i

@[simp] theorem signAction_X (g : ℤˣ × ℤˣ) (i : Fin 3) :
    signAction (R := R) g (X i) = ((signVec g i : ℤ) : R) • X i := by
  simp [signAction]

theorem signAction_one : signAction (R := R) 1 = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [signAction, signVec]

theorem signAction_mul (g h : ℤˣ × ℤˣ) :
    signAction (R := R) (g * h) = (signAction g).comp (signAction h) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, signAction_X, map_smul, signVec_mul, Units.val_mul,
    Int.cast_mul, smul_smul, mul_comm]

/-- The sign-flip action as a group homomorphism into `R`-algebra automorphisms. -/
def signActionEquiv :
    (ℤˣ × ℤˣ) →* (MvPolynomial (Fin 3) R ≃ₐ[R] MvPolynomial (Fin 3) R) where
  toFun g :=
    AlgEquiv.ofAlgHom (signAction g) (signAction g⁻¹)
      (by rw [← signAction_mul, mul_inv_cancel, signAction_one])
      (by rw [← signAction_mul, inv_mul_cancel, signAction_one])
  map_one' := by ext p; simp [signAction_one]
  map_mul' g h := by ext p; simp [signAction_mul]

theorem signAction_monomial (g : ℤˣ × ℤˣ) (m : Fin 3 →₀ ℕ) (c : R) :
    signAction g (monomial m c) = monomial m (((monomialSign g m : ℤ) : R) * c) := by
  rw [signAction, aeval_monomial, algebraMap_eq]
  have hprod :
      (m.prod fun i e => (((signVec g i : ℤ) : R) • X i) ^ e) =
        C ((monomialSign g m : ℤ) : R) * (m.prod fun i e => X i ^ e) := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ m.support) _ (by simp)]
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ m.support) _ (by simp)]
    simp only [Fin.prod_univ_three, signVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_C_mul, monomialSign,
      Units.val_mul, Units.val_pow_eq_pow_val, Int.cast_mul, Int.cast_pow, map_mul, map_pow,
      pow_add]
    ring
  rw [hprod, ← mul_assoc, mul_comm (C c), ← map_mul, monomial_eq]

theorem coeff_signAction (g : ℤˣ × ℤˣ) (m : Fin 3 →₀ ℕ) (p : MvPolynomial (Fin 3) R) :
    (signAction g p).coeff m = ((monomialSign g m : ℤ) : R) * p.coeff m := by
  induction p using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [signAction_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hp, hq, mul_add]

/-- The subalgebra of `ℤˣ × ℤˣ`-invariant polynomials in `MvPolynomial (Fin 3) R`
(classical `PGL₂` pants character algebra). -/
def pantsInvariants (R : Type*) [CommRing R] : Subalgebra R (MvPolynomial (Fin 3) R) where
  carrier := {p | ∀ g : ℤˣ × ℤˣ, signAction g p = p}
  mul_mem' hp hq g := by rw [map_mul, hp g, hq g]
  one_mem' _ := map_one _
  add_mem' hp hq g := by rw [map_add, hp g, hq g]
  zero_mem' _ := map_zero _
  algebraMap_mem' r g := AlgHom.commutes (signAction g) r

/-- When `2` is regular in `R`, a polynomial lies in `pantsInvariants R` if and only if
every monomial in its support has all three exponents of the same parity. -/
theorem mem_pantsInvariants_iff (h2 : IsRegular (2 : R)) {p : MvPolynomial (Fin 3) R} :
    p ∈ pantsInvariants R ↔
      ∀ m ∈ p.support, m 0 % 2 = m 1 % 2 ∧ m 1 % 2 = m 2 % 2 := by
  constructor
  · intro hp m hm
    have hcoeff : p.coeff m ≠ 0 := mem_support_iff.mp hm
    have hno_neg : ∀ g : ℤˣ × ℤˣ, monomialSign g m ≠ -1 := by
      intro g hsign
      have hfix := congrArg (fun f => f.coeff m) (hp g)
      rw [coeff_signAction, hsign] at hfix
      have hneg : -p.coeff m = p.coeff m := by simpa using hfix
      have htwo : (2 : R) * p.coeff m = 0 := by
        calc (2 : R) * p.coeff m = p.coeff m + p.coeff m := two_mul _
          _ = -p.coeff m + p.coeff m := by rw [hneg]
          _ = 0 := neg_add_cancel _
      exact hcoeff (h2.left (by simpa using htwo))
    have h02 : (m 0 + m 2) % 2 = 0 := by
      by_contra hne
      have hodd : (m 0 + m 2) % 2 = 1 := by omega
      exact hno_neg (-1, 1) (by simp [monomialSign, neg_one_pow_of_odd hodd])
    have h12 : (m 1 + m 2) % 2 = 0 := by
      by_contra hne
      have hodd : (m 1 + m 2) % 2 = 1 := by omega
      exact hno_neg (1, -1) (by simp [monomialSign, neg_one_pow_of_odd hodd])
    omega
  · intro hpar g
    ext m
    rw [coeff_signAction]
    by_cases hm : m ∈ p.support
    · obtain ⟨h01, h12⟩ := hpar m hm
      have hsign : monomialSign g m = 1 := by
        simp [monomialSign, units_int_pow_eq_one_of_even _ (show (m 0 + m 2) % 2 = 0 by omega),
          units_int_pow_eq_one_of_even _ (show (m 1 + m 2) % 2 = 0 by omega)]
      simp [hsign]
    · simp [notMem_support_iff.mp hm]

/-! ### 2. Squared-trace embedding, rank-2 free module structure, and `{1, b}` basis -/

/-- The squared-trace embedding `R[u, v, w] →ₐ[R] R[x, y, z]` sending `(u, v, w) ↦ (x², y², z²)`. -/
def sqHom : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 3) R :=
  MvPolynomial.aeval fun i => MvPolynomial.X i ^ 2

@[simp] theorem sqHom_X (i : Fin 3) : sqHom (R := R) (X i) = X i ^ 2 := by
  simp [sqHom]

theorem sqHom_mem_pantsInvariants (p : MvPolynomial (Fin 3) R) :
    sqHom p ∈ pantsInvariants R := by
  intro g
  have hcomp : (signAction (R := R) g).comp sqHom = sqHom := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, sqHom_X, map_pow, signAction_X, smul_pow]
    have hsq : ((signVec g i : ℤ) : R) ^ 2 = 1 := by
      rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, units_int_sq_one, Units.val_one, Int.cast_one]
    rw [hsq, one_smul]
  exact AlgHom.congr_fun hcomp p

/-- `sqHom` valued in `pantsInvariants R`. -/
def sqHomToInvariants : MvPolynomial (Fin 3) R →ₐ[R] pantsInvariants R :=
  sqHom.codRestrict (pantsInvariants R) sqHom_mem_pantsInvariants

/-- Equip `pantsInvariants R` with its `R[u, v, w]`-algebra structure via `sqHom`. -/
instance instAlgebraSq : Algebra (MvPolynomial (Fin 3) R) (pantsInvariants R) :=
  (sqHomToInvariants (R := R)).toRingHom.toAlgebra

instance instIsScalarTowerSq : IsScalarTower R (MvPolynomial (Fin 3) R) (pantsInvariants R) :=
  IsScalarTower.of_algebraMap_eq' (sqHomToInvariants (R := R)).comp_algebraMap.symm

/-- The triple-product element `x * y * z` in `MvPolynomial (Fin 3) R`. -/
def bElem : MvPolynomial (Fin 3) R :=
  X 0 * X 1 * X 2

theorem bElem_mem_pantsInvariants : bElem (R := R) ∈ pantsInvariants R := by
  intro g
  simp only [bElem, map_mul, signAction_X, signVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Units.val_mul, Int.cast_mul,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  have hsq : ∀ ε : ℤˣ, ((ε : ℤ) : R) * ((ε : ℤ) : R) = 1 := fun ε => by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hprod : ((g.1 : ℤ) : R) * ((g.2 : ℤ) : R) * (((g.2 : ℤ) : R) * ((g.1 : ℤ) : R)) = 1 := by
    calc ((g.1 : ℤ) : R) * ((g.2 : ℤ) : R) * (((g.2 : ℤ) : R) * ((g.1 : ℤ) : R))
        = (((g.1 : ℤ) : R) * ((g.1 : ℤ) : R)) * (((g.2 : ℤ) : R) * ((g.2 : ℤ) : R)) := by ring
      _ = 1 := by rw [hsq g.1, hsq g.2, mul_one]
  rw [hprod, one_smul]

/-- The distinguished odd-parity invariant generator `b = x * y * z ∈ pantsInvariants R`. -/
def b : pantsInvariants R :=
  ⟨bElem, bElem_mem_pantsInvariants⟩

/-- The quadratic relation `b ^ 2 = x² y² z² = algebraMap (u * v * w)` in `pantsInvariants R`. -/
theorem b_sq :
    (b (R := R)) ^ 2 =
      algebraMap (MvPolynomial (Fin 3) R) (pantsInvariants R) (X 0 * X 1 * X 2) := by
  apply Subtype.ext
  change (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) R) ^ 2 = sqHom (X 0 * X 1 * X 2)
  simp only [map_mul, sqHom_X]
  ring

/-- The exponent vector `(1, 1, 1)` corresponding to the monomial `X 0 * X 1 * X 2`. -/
def oneMonom : Fin 3 →₀ ℕ :=
  Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1

private theorem oneMonom_apply (i : Fin 3) : oneMonom i = 1 := by
  fin_cases i <;> simp [oneMonom]

theorem double_injective : Function.Injective (fun k : Fin 3 →₀ ℕ => 2 • k) := by
  intro k₁ k₂ h
  ext i
  have hi := DFunLike.congr_fun h i
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hi
  omega

theorem doubleAddOne_injective :
    Function.Injective (fun k : Fin 3 →₀ ℕ => 2 • k + oneMonom) :=
  fun _ _ h => double_injective (add_right_cancel h)

private theorem sqHom_monomial (k : Fin 3 →₀ ℕ) (c : R) :
    sqHom (monomial k c) = monomial (2 • k) c := by
  rw [sqHom, aeval_monomial, algebraMap_eq, monomial_eq]
  congr 1
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ k.support) _ (by simp)]
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ (2 • k).support) _ (by simp)]
  exact Finset.prod_congr rfl fun i _ => by simp [← pow_mul]

private theorem bElem_mul_sqHom_monomial (k : Fin 3 →₀ ℕ) (c : R) :
    bElem * sqHom (monomial k c) = monomial (2 • k + oneMonom) c := by
  have hb : bElem (R := R) = monomial oneMonom 1 := by
    simp only [bElem, oneMonom, X, monomial_mul_monomial, one_mul]
  rw [hb, sqHom_monomial, monomial_mul_monomial, one_mul, add_comm]

private theorem coeff_double_sqHom (k : Fin 3 →₀ ℕ) (p : MvPolynomial (Fin 3) R) :
    (sqHom p).coeff (2 • k) = p.coeff k := by
  induction p using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [sqHom_monomial, coeff_monomial, coeff_monomial]
    simp [double_injective.eq_iff]
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hp, hq]

private theorem coeff_sqHom_eq_zero_of_odd {m : Fin 3 →₀ ℕ} {i : Fin 3} (hi : m i % 2 = 1)
    (p : MvPolynomial (Fin 3) R) : (sqHom p).coeff m = 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [sqHom_monomial, coeff_monomial]
    have hne : 2 • n ≠ m := fun h => by
      have := DFunLike.congr_fun h i
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at this
      omega
    simp [Ne.symm hne]
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, add_zero]

private theorem coeff_doubleAddOne_bElem_mul_sqHom (k : Fin 3 →₀ ℕ)
    (p : MvPolynomial (Fin 3) R) :
    (bElem * sqHom p).coeff (2 • k + oneMonom) = p.coeff k := by
  induction p using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [bElem_mul_sqHom_monomial, coeff_monomial, coeff_monomial]
    simp [doubleAddOne_injective.eq_iff]
  | add p q hp hq =>
    rw [map_add sqHom, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]

private theorem coeff_bElem_mul_sqHom_eq_zero_of_even {m : Fin 3 →₀ ℕ} {i : Fin 3}
    (hi : m i % 2 = 0) (p : MvPolynomial (Fin 3) R) :
    (bElem * sqHom p).coeff m = 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [bElem_mul_sqHom_monomial, coeff_monomial]
    have hne : 2 • n + oneMonom ≠ m := fun h => by
      have := DFunLike.congr_fun h i
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        oneMonom_apply] at this
      omega
    simp [Ne.symm hne]
  | add p q hp hq =>
    rw [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, add_zero]

/-- Extract the even-exponent part `p` from `sqHom p + bElem * sqHom q`. -/
def evenPart (f : MvPolynomial (Fin 3) R) : MvPolynomial (Fin 3) R :=
  AddMonoidAlgebra.ofCoeff
    (Finsupp.comapDomain (fun k : Fin 3 →₀ ℕ => 2 • k) f.coeff double_injective.injOn)

/-- Extract the odd-exponent part `q` from `sqHom p + bElem * sqHom q`. -/
def oddPart (f : MvPolynomial (Fin 3) R) : MvPolynomial (Fin 3) R :=
  AddMonoidAlgebra.ofCoeff
    (Finsupp.comapDomain (fun k : Fin 3 →₀ ℕ => 2 • k + oneMonom) f.coeff
      doubleAddOne_injective.injOn)

@[simp] theorem coeff_evenPart (k : Fin 3 →₀ ℕ) (f : MvPolynomial (Fin 3) R) :
    (evenPart f).coeff k = f.coeff (2 • k) :=
  Finsupp.comapDomain_apply _ _ _ _

@[simp] theorem coeff_oddPart (k : Fin 3 →₀ ℕ) (f : MvPolynomial (Fin 3) R) :
    (oddPart f).coeff k = f.coeff (2 • k + oneMonom) :=
  Finsupp.comapDomain_apply _ _ _ _

/-- The `R[u, v, w]`-linear map `(p, q) ↦ p • 1 + q • b` into `pantsInvariants R`. -/
def fromProd :
    MvPolynomial (Fin 3) R × MvPolynomial (Fin 3) R →ₗ[MvPolynomial (Fin 3) R]
      pantsInvariants R where
  toFun pq := pq.1 • (1 : pantsInvariants R) + pq.2 • b
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]

theorem val_fromProd (p q : MvPolynomial (Fin 3) R) :
    ((fromProd (p, q) : pantsInvariants R) : MvPolynomial (Fin 3) R) =
      sqHom p + (X 0 * X 1 * X 2) * sqHom q := by
  change sqHom p * 1 + sqHom q * bElem = sqHom p + bElem * sqHom q
  ring

theorem evenPart_fromProd (p q : MvPolynomial (Fin 3) R) :
    evenPart (fromProd (p, q)).val = p := by
  ext k
  rw [coeff_evenPart, val_fromProd, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_double_sqHom, show X 0 * X 1 * X 2 = bElem (R := R) from rfl,
    coeff_bElem_mul_sqHom_eq_zero_of_even (i := 0) (by simp), add_zero]

theorem oddPart_fromProd (p q : MvPolynomial (Fin 3) R) :
    oddPart (fromProd (p, q)).val = q := by
  ext k
  rw [coeff_oddPart, val_fromProd, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_sqHom_eq_zero_of_odd (i := 0) (by simp [oneMonom_apply]), zero_add,
    show X 0 * X 1 * X 2 = bElem (R := R) from rfl,
    coeff_doubleAddOne_bElem_mul_sqHom]

theorem fromProd_evenPart_oddPart (h2 : IsRegular (2 : R)) (a : pantsInvariants R) :
    fromProd (evenPart a.val, oddPart a.val) = a := by
  apply Subtype.ext
  rw [val_fromProd]
  ext m
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    show X 0 * X 1 * X 2 = bElem (R := R) from rfl]
  by_cases he : m 0 % 2 = 0 ∧ m 1 % 2 = 0 ∧ m 2 % 2 = 0
  · let k : Fin 3 →₀ ℕ := m.mapRange (· / 2) (Nat.zero_div 2)
    have hm : m = 2 • k := by
      ext i
      simp only [k, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.mapRange_apply]
      fin_cases i
      · change m 0 = 2 * (m 0 / 2); omega
      · change m 1 = 2 * (m 1 / 2); omega
      · change m 2 = 2 * (m 2 / 2); omega
    rw [hm, coeff_double_sqHom, coeff_evenPart,
      coeff_bElem_mul_sqHom_eq_zero_of_even (i := 0) (by simp), add_zero]
  · by_cases ho : m 0 % 2 = 1 ∧ m 1 % 2 = 1 ∧ m 2 % 2 = 1
    · let k : Fin 3 →₀ ℕ := m.mapRange (· / 2) (Nat.zero_div 2)
      have hm : m = 2 • k + oneMonom := by
        ext i
        simp only [k, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finsupp.mapRange_apply, oneMonom_apply]
        fin_cases i
        · change m 0 = 2 * (m 0 / 2) + 1; omega
        · change m 1 = 2 * (m 1 / 2) + 1; omega
        · change m 2 = 2 * (m 2 / 2) + 1; omega
      rw [hm, coeff_sqHom_eq_zero_of_odd (i := 0) (by simp [oneMonom_apply]), zero_add,
        coeff_doubleAddOne_bElem_mul_sqHom, coeff_oddPart]
    · have hex : (∃ i : Fin 3, m i % 2 = 1) ∧ (∃ j : Fin 3, m j % 2 = 0) := by
        constructor <;> (by_contra hall; push Not at hall)
        · exact he ⟨by have := hall 0; omega, by have := hall 1; omega, by have := hall 2; omega⟩
        · exact ho ⟨by have := hall 0; omega, by have := hall 1; omega, by have := hall 2; omega⟩
      obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hex
      rw [coeff_sqHom_eq_zero_of_odd hi, coeff_bElem_mul_sqHom_eq_zero_of_even hj, add_zero]
      have hnotmem : m ∉ a.val.support := fun hmem => by
        have hpar := (mem_pantsInvariants_iff h2).mp a.prop m hmem
        fin_cases i <;> fin_cases j <;> omega
      exact (notMem_support_iff.mp hnotmem).symm

/-- Explicit `R[u, v, w]`-linear equivalence
`pantsInvariants R ≃ₗ[R[u, v, w]] (R[u, v, w] × R[u, v, w])`, whose inverse sends
`(p, q) ↦ p(x², y², z²) + (x * y * z) * q(x², y², z²)`. -/
def pantsInvariantsLinearEquivProd (h2 : IsRegular (2 : R)) :
    pantsInvariants R ≃ₗ[MvPolynomial (Fin 3) R]
      (MvPolynomial (Fin 3) R × MvPolynomial (Fin 3) R) :=
  LinearEquiv.symm
    { toLinearMap := fromProd
      invFun := fun a => (evenPart a.val, oddPart a.val)
      left_inv := fun ⟨p, q⟩ => Prod.ext (evenPart_fromProd p q) (oddPart_fromProd p q)
      right_inv := fromProd_evenPart_oddPart h2 }

theorem pantsInvariantsLinearEquivProd_symm_val (h2 : IsRegular (2 : R))
    (p q : MvPolynomial (Fin 3) R) :
    (((pantsInvariantsLinearEquivProd h2).symm (p, q) : pantsInvariants R) :
      MvPolynomial (Fin 3) R) = sqHom p + (X 0 * X 1 * X 2) * sqHom q :=
  val_fromProd p q

/-- The explicit rank-2 `R[u, v, w]`-basis `{1, b}` of `pantsInvariants R`. -/
def pantsInvariantsBasis (h2 : IsRegular (2 : R)) :
    Module.Basis (Fin 2) (MvPolynomial (Fin 3) R) (pantsInvariants R) :=
  Module.Basis.ofEquivFun
    ((pantsInvariantsLinearEquivProd h2).trans
      (LinearEquiv.finTwoArrow (MvPolynomial (Fin 3) R) (MvPolynomial (Fin 3) R)).symm)

@[simp] theorem pantsInvariantsBasis_zero (h2 : IsRegular (2 : R)) :
    pantsInvariantsBasis h2 0 = 1 := by
  simp [pantsInvariantsBasis, pantsInvariantsLinearEquivProd, LinearEquiv.finTwoArrow, fromProd]

@[simp] theorem pantsInvariantsBasis_one (h2 : IsRegular (2 : R)) :
    pantsInvariantsBasis h2 1 = b := by
  simp [pantsInvariantsBasis, pantsInvariantsLinearEquivProd, LinearEquiv.finTwoArrow, fromProd]

@[simp] theorem pantsInvariantsBasis_repr_zero (h2 : IsRegular (2 : R)) (a : pantsInvariants R) :
    (pantsInvariantsBasis h2).repr a 0 = evenPart a.val := by
  simp [pantsInvariantsBasis, pantsInvariantsLinearEquivProd, LinearEquiv.finTwoArrow]

@[simp] theorem pantsInvariantsBasis_repr_one (h2 : IsRegular (2 : R)) (a : pantsInvariants R) :
    (pantsInvariantsBasis h2).repr a 1 = oddPart a.val := by
  simp [pantsInvariantsBasis, pantsInvariantsLinearEquivProd, LinearEquiv.finTwoArrow]

/-! ### 3. Algebra presentation as `AdjoinRoot (X² - uvw)` -/

/-- The `R[u, v, w]`-algebra equivalence
`AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (X 0 * X 1 * X 2)) ≃ₐ[R[u, v, w]] pantsInvariants R`
sending `AdjoinRoot.root _` to `b = x * y * z`. -/
def pantsInvariantsAlgEquivAdjoinRoot (h2 : IsRegular (2 : R)) :
    AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) R)) ≃ₐ[
      MvPolynomial (Fin 3) R] pantsInvariants R := by
  let P : Polynomial (MvPolynomial (Fin 3) R) :=
    Polynomial.X ^ 2 - Polynomial.C (X 0 * X 1 * X 2)
  have hroot : Polynomial.eval₂ (algebraMap (MvPolynomial (Fin 3) R) (pantsInvariants R)) b P =
      0 := by
    simp [P, b_sq]
  let fwd : AdjoinRoot P →ₐ[MvPolynomial (Fin 3) R] pantsInvariants R :=
    AdjoinRoot.liftAlgHom P (Algebra.ofId (MvPolynomial (Fin 3) R) (pantsInvariants R)) b hroot
  have hfwd_root : fwd (AdjoinRoot.root P) = b := AdjoinRoot.liftAlgHom_root _ _ _ _
  let toAdjoin : MvPolynomial (Fin 3) R × MvPolynomial (Fin 3) R →ₗ[MvPolynomial (Fin 3) R]
      AdjoinRoot P :=
    { toFun := fun pq => pq.1 • (1 : AdjoinRoot P) + pq.2 • AdjoinRoot.root P
      map_add' := fun x y => by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := fun r x => by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, smul_add,
          mul_smul] }
  let inv : pantsInvariants R →ₗ[MvPolynomial (Fin 3) R] AdjoinRoot P :=
    toAdjoin.comp (pantsInvariantsLinearEquivProd h2).toLinearMap
  have hright : ∀ a : pantsInvariants R, fwd (inv a) = a := fun a => by
    change fwd (evenPart a.val • (1 : AdjoinRoot P) + oddPart a.val • AdjoinRoot.root P) = a
    rw [map_add, map_smul, map_smul, map_one, hfwd_root]
    exact fromProd_evenPart_oddPart h2 a
  have hroot_sq : AdjoinRoot.root P ^ 2 =
      algebraMap (MvPolynomial (Fin 3) R) (AdjoinRoot P) (X 0 * X 1 * X 2) := by
    have h0 := AdjoinRoot.eval₂_root P
    simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
      sub_eq_zero] at h0
    exact h0
  have hpow : ∀ n : ℕ, inv (fwd (AdjoinRoot.root P ^ n)) = AdjoinRoot.root P ^ n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      match n with
      | 0 =>
        have h1 : evenPart (1 : MvPolynomial (Fin 3) R) = 1 := by
          simpa [fromProd] using evenPart_fromProd (R := R) 1 0
        have h2' : oddPart (1 : MvPolynomial (Fin 3) R) = 0 := by
          simpa [fromProd] using oddPart_fromProd (R := R) 1 0
        rw [pow_zero, map_one]
        change evenPart (1 : MvPolynomial (Fin 3) R) • (1 : AdjoinRoot P) +
            oddPart (1 : MvPolynomial (Fin 3) R) • AdjoinRoot.root P = 1
        rw [h1, h2', one_smul, zero_smul, add_zero]
      | 1 =>
        have h1 : evenPart (b (R := R)).val = 0 := by
          simpa [fromProd] using evenPart_fromProd (R := R) 0 1
        have h2' : oddPart (b (R := R)).val = 1 := by
          simpa [fromProd] using oddPart_fromProd (R := R) 0 1
        rw [pow_one, hfwd_root]
        change evenPart (b (R := R)).val • (1 : AdjoinRoot P) +
            oddPart (b (R := R)).val • AdjoinRoot.root P = AdjoinRoot.root P
        rw [h1, h2', zero_smul, one_smul, zero_add]
      | k + 2 =>
        rw [pow_add, hroot_sq, mul_comm, ← Algebra.smul_def, map_smul, map_smul,
          ih k (by omega)]
  have hleft : ∀ z : AdjoinRoot P, inv (fwd z) = z := fun z => by
    induction z using AdjoinRoot.induction_on with
    | ih g =>
      induction g using Polynomial.induction_on' with
      | add f₁ f₂ hf₁ hf₂ => simp only [map_add, hf₁, hf₂]
      | monomial n c =>
        have hmk : AdjoinRoot.mk P (Polynomial.monomial n c) = c • AdjoinRoot.root P ^ n := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C,
            AdjoinRoot.mk_X, Algebra.smul_def]
          rfl
        rw [hmk, map_smul, map_smul, hpow n]
  exact AlgEquiv.ofAlgHom fwd
    { toFun := inv
      map_one' := by have := hleft 1; rwa [map_one] at this
      map_mul' := fun x y => by rw [← hright x, ← hright y, ← map_mul, hleft, hleft, hleft]
      map_zero' := map_zero inv
      map_add' := map_add inv
      commutes' := fun r => by
        have := hleft (algebraMap (MvPolynomial (Fin 3) R) (AdjoinRoot P) r)
        rwa [AlgHom.commutes] at this }
    (AlgHom.ext hright) (AlgHom.ext hleft)

@[simp] theorem pantsInvariantsAlgEquivAdjoinRoot_root (h2 : IsRegular (2 : R)) :
    pantsInvariantsAlgEquivAdjoinRoot h2
      (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (X 0 * X 1 * X 2))) = b := by
  simp only [pantsInvariantsAlgEquivAdjoinRoot, AlgEquiv.ofAlgHom_apply]
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

/-! ### 4. Odd deck involution, `Algebra.trace`, and `Algebra.norm` -/

/-- The odd deck involution `(x, y, z) ↦ (-x, y, z)` on `MvPolynomial (Fin 3) R`. -/
def ambientDeckInvolution : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 3) R :=
  MvPolynomial.aeval ![(-X 0), X 1, X 2]

theorem ambientDeckInvolution_involutive (p : MvPolynomial (Fin 3) R) :
    ambientDeckInvolution (ambientDeckInvolution p) = p := by
  have hcomp :
      (ambientDeckInvolution (R := R)).comp ambientDeckInvolution = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [ambientDeckInvolution]
  exact AlgHom.congr_fun hcomp p

theorem ambientDeckInvolution_mem_pantsInvariants {p : MvPolynomial (Fin 3) R}
    (hp : p ∈ pantsInvariants R) : ambientDeckInvolution p ∈ pantsInvariants R := by
  intro g
  have hcomp :
      (signAction (R := R) g).comp ambientDeckInvolution =
        ambientDeckInvolution.comp (signAction g) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [ambientDeckInvolution]
  change ((signAction g).comp ambientDeckInvolution) p = ambientDeckInvolution p
  rw [AlgHom.congr_fun hcomp p, AlgHom.comp_apply, hp g]

theorem ambientDeckInvolution_sqHom (p : MvPolynomial (Fin 3) R) :
    ambientDeckInvolution (sqHom p) = sqHom p := by
  have hcomp : (ambientDeckInvolution (R := R)).comp sqHom = sqHom := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [ambientDeckInvolution]
  exact AlgHom.congr_fun hcomp p

/-- The odd deck involution restricted to an `R[u, v, w]`-algebra automorphism of
`pantsInvariants R`, fixing `R[x², y², z²]` and sending `b ↦ -b`. -/
def deckInvolution :
    pantsInvariants R ≃ₐ[MvPolynomial (Fin 3) R] pantsInvariants R :=
  let f : pantsInvariants R →ₐ[MvPolynomial (Fin 3) R] pantsInvariants R :=
    { toFun := fun a =>
        ⟨ambientDeckInvolution a.val, ambientDeckInvolution_mem_pantsInvariants a.prop⟩
      map_one' := Subtype.ext (map_one ambientDeckInvolution)
      map_mul' := fun _ _ => Subtype.ext (map_mul ambientDeckInvolution _ _)
      map_zero' := Subtype.ext (map_zero ambientDeckInvolution)
      map_add' := fun _ _ => Subtype.ext (map_add ambientDeckInvolution _ _)
      commutes' := fun p => Subtype.ext (ambientDeckInvolution_sqHom p) }
  AlgEquiv.ofAlgHom f f
    (AlgHom.ext fun a => Subtype.ext (ambientDeckInvolution_involutive a.val))
    (AlgHom.ext fun a => Subtype.ext (ambientDeckInvolution_involutive a.val))

@[simp] theorem deckInvolution_b : deckInvolution (R := R) b = -b := by
  apply Subtype.ext
  change ambientDeckInvolution (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) R) = -(X 0 * X 1 * X 2)
  simp only [map_mul, ambientDeckInvolution, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem deckInvolution_fromProd (p q : MvPolynomial (Fin 3) R) :
    deckInvolution (p • (1 : pantsInvariants R) + q • b) =
      p • (1 : pantsInvariants R) - q • b := by
  rw [map_add, map_smul, map_smul, map_one, deckInvolution_b, smul_neg, sub_eq_add_neg]

/-- Matrix of left multiplication by `p • 1 + q • b` in the basis `{1, b}`. -/
theorem leftMulMatrix_pantsInvariantsBasis (h2 : IsRegular (2 : R))
    (p q : MvPolynomial (Fin 3) R) :
    Algebra.leftMulMatrix (pantsInvariantsBasis h2) (p • (1 : pantsInvariants R) + q • b) =
      !![p, q * (X 0 * X 1 * X 2); q, p] := by
  have hmul0 : (p • (1 : pantsInvariants R) + q • b) * 1 = fromProd (p, q) := by
    simp [fromProd]
  have hmul1 : (p • (1 : pantsInvariants R) + q • b) * b =
      fromProd (q * (X 0 * X 1 * X 2), p) := by
    rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, ← sq, b_sq, ← mul_one (algebraMap _ _ _),
      ← Algebra.smul_def, smul_smul, add_comm]
    rfl
  refine Matrix.ext fun i j => ?_
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  fin_cases j
  · change (pantsInvariantsBasis h2).repr ((p • (1 : pantsInvariants R) + q • b) *
      pantsInvariantsBasis h2 0) i = _
    rw [pantsInvariantsBasis_zero, hmul0]
    fin_cases i <;> simp [evenPart_fromProd, oddPart_fromProd]
  · change (pantsInvariantsBasis h2).repr ((p • (1 : pantsInvariants R) + q • b) *
      pantsInvariantsBasis h2 1) i = _
    rw [pantsInvariantsBasis_one, hmul1]
    fin_cases i <;> simp [evenPart_fromProd, oddPart_fromProd]

/-- Trace and norm formulas on `p • 1 + q • b`, matching both `Algebra.trace`/`Algebra.norm`
and the Galois expressions `α + σ(α)` and `α * σ(α)`. -/
theorem trace_norm_formulas (h2 : IsRegular (2 : R)) (p q : MvPolynomial (Fin 3) R) :
    let α : pantsInvariants R := p • (1 : pantsInvariants R) + q • b
    Algebra.trace (MvPolynomial (Fin 3) R) (pantsInvariants R) α = 2 * p ∧
      Algebra.norm (MvPolynomial (Fin 3) R) α = p ^ 2 - (X 0 * X 1 * X 2) * q ^ 2 ∧
      α + deckInvolution α =
        algebraMap (MvPolynomial (Fin 3) R) (pantsInvariants R) (2 * p) ∧
      α * deckInvolution α =
        algebraMap (MvPolynomial (Fin 3) R) (pantsInvariants R)
          (p ^ 2 - (X 0 * X 1 * X 2) * q ^ 2) := by
  intro α
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Algebra.trace_eq_matrix_trace (pantsInvariantsBasis h2),
      leftMulMatrix_pantsInvariantsBasis h2, Matrix.trace_fin_two]
    simp [two_mul]
  · rw [Algebra.norm_eq_matrix_det (pantsInvariantsBasis h2),
      leftMulMatrix_pantsInvariantsBasis h2, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one]
    ring
  · dsimp only [α]
    rw [deckInvolution_fromProd, Algebra.smul_def, Algebra.smul_def, mul_one, map_mul, map_ofNat]
    ring
  · dsimp only [α]
    rw [deckInvolution_fromProd, Algebra.smul_def, Algebra.smul_def, mul_one, map_sub, map_pow,
      map_mul, map_pow, ← b_sq]
    ring

theorem add_deckInvolution_eq_trace (h2 : IsRegular (2 : R)) (a : pantsInvariants R) :
    a + deckInvolution a =
      algebraMap (MvPolynomial (Fin 3) R) (pantsInvariants R)
        (Algebra.trace (MvPolynomial (Fin 3) R) (pantsInvariants R) a) := by
  have ha : a = evenPart a.val • (1 : pantsInvariants R) + oddPart a.val • b :=
    (fromProd_evenPart_oddPart h2 a).symm
  obtain ⟨htr, _, hadd, _⟩ := trace_norm_formulas h2 (evenPart a.val) (oddPart a.val)
  rw [ha, htr, hadd]

theorem mul_deckInvolution_eq_norm (h2 : IsRegular (2 : R)) (a : pantsInvariants R) :
    a * deckInvolution a =
      algebraMap (MvPolynomial (Fin 3) R) (pantsInvariants R)
        (Algebra.norm (MvPolynomial (Fin 3) R) a) := by
  have ha : a = evenPart a.val • (1 : pantsInvariants R) + oddPart a.val • b :=
    (fromProd_evenPart_oddPart h2 a).symm
  obtain ⟨_, hnm, _, hmul⟩ := trace_norm_formulas h2 (evenPart a.val) (oddPart a.val)
  rw [ha, hnm, hmul]

/-! ### 5. Trace-form matrix and discriminant `4 * u * v * w` -/

/-- The `2 × 2` trace-form matrix of the basis `{1, b}` over `R[u, v, w]` is
`!![2, 0; 0, 2 * u * v * w]`. -/
theorem traceMatrix_pantsInvariantsBasis (h2 : IsRegular (2 : R)) :
    Algebra.traceMatrix (MvPolynomial (Fin 3) R) (pantsInvariantsBasis h2) =
      !![2, 0; 0, 2 * (X 0 * X 1 * X 2)] := by
  have htr1 : Algebra.trace (MvPolynomial (Fin 3) R) (pantsInvariants R) 1 = 2 := by
    simpa using (trace_norm_formulas h2 1 0).1
  have htrb : Algebra.trace (MvPolynomial (Fin 3) R) (pantsInvariants R) b = 0 := by
    simpa using (trace_norm_formulas h2 0 1).1
  have htrb2 : Algebra.trace (MvPolynomial (Fin 3) R) (pantsInvariants R) (b * b) =
      2 * (X 0 * X 1 * X 2) := by
    have hbb : (b (R := R)) * b =
        (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) R) • (1 : pantsInvariants R) +
          (0 : MvPolynomial (Fin 3) R) • b := by
      rw [← sq, b_sq, Algebra.smul_def, mul_one, zero_smul, add_zero]
    rw [hbb]
    exact (trace_norm_formulas h2 (X 0 * X 1 * X 2) 0).1
  refine Matrix.ext fun i j => ?_
  rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
  fin_cases i <;> fin_cases j <;> simp [htr1, htrb, htrb2]

/-- The discriminant of `{1, b}` over `R[u, v, w]` equals `4 * u * v * w`. -/
theorem traceForm_discriminant_eq (h2 : IsRegular (2 : R)) :
    Algebra.discr (MvPolynomial (Fin 3) R) (pantsInvariantsBasis h2) =
      4 * (X 0 * X 1 * X 2) := by
  rw [Algebra.discr_def, traceMatrix_pantsInvariantsBasis h2, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
    Matrix.cons_val_one]
  ring

/-- After inverting `2` and the three squared traces `u, v, w`, the discriminant becomes a unit
(certifying finite étale rank-2 structure). -/
theorem isUnit_map_discriminant (h2 : IsRegular (2 : R)) {S : Type*} [CommRing S]
    (φ : MvPolynomial (Fin 3) R →+* S) (hφ2 : IsUnit (φ 2))
    (h0 : IsUnit (φ (X 0))) (h1 : IsUnit (φ (X 1))) (h2' : IsUnit (φ (X 2))) :
    IsUnit (φ (Algebra.discr (MvPolynomial (Fin 3) R) (pantsInvariantsBasis h2))) := by
  rw [traceForm_discriminant_eq h2]
  have h4 : (4 : MvPolynomial (Fin 3) R) = 2 * 2 := by norm_num
  rw [h4, map_mul, map_mul, map_mul, map_mul]
  exact (hφ2.mul hφ2).mul ((h0.mul h1).mul h2')

end ExoticS4.PantsCharacterAlgebra
