module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases

/-!
# Trace identities for `SL₂` (Section 3 of the paper)

Elementary identities for `2 × 2` matrices of determinant one over a commutative ring, as used
throughout Section 3 of "Exotic four-spheres detected by Khovanov homology".

For arbitrary `2 × 2` matrices we prove the homogeneous forms (with the adjugate in place of the
inverse and explicit determinant factors); the `SL₂` statements are specialisations.

Paper statements covered:

* `SL2.coe_mul_self`, `SL2.coe_inv_eq`: Cayley–Hamilton, `g² = (tr g) g - I`,
  `g⁻¹ = (tr g) I - g` (used at lines 1049–1053).
* `SL2.trace_mul_add_trace_mul_inv`: `z + z' = a₀ b₀` (line 1277), and `SL2.sq_trace_identity`:
  equation (3.8), `2 a₀ b₀ z = a₀² b₀² + z² - z'²` (line 1277).
* `SL2.trace_commutator`: the Fricke relation
  `tr [g, h] = (tr g)² + (tr h)² + (tr gh)² - tr g · tr h · tr gh - 2`
  (used at lines 1048, 1124, 1139).
* `SL2.trace_commutator_sq`: a commutator trace is a polynomial in squared traces when two is
  invertible (line 1278).
* `SL2.trace_commutator_sub_two`: `tr [a, B] - 2 = - det (aB - Ba)` (line 1125).
* `SL2.trace_commutator_mul_self`: `tr [a, ab] = tr [a, b]` (line 1125).
* `SL2.trace_commutator_longitude`: the longitude-commutator formula
  `tr [a, λ] = 2 + h (x² + y² + c² - c x y - 4)` (line 1124), and
  `SL2.longitude_coeff_sq`: equation (3.5), `h (c² - 4) = (tr λ)² - 4` (line 1082).
* `SL2.exists_eq_smul_one_add_smul_of_commute`: over a field, a matrix commuting with a
  non-scalar matrix is a linear combination of it and the identity (lines 1079, 1121).
* `SL2.trace_commutator_inv_right`: `[a, λ⁻¹]` and `[a, λ]` have the same trace (line 883).
* `SL2.fricke_discriminant_form`: equation (3.7), `Z² = (X² - 4)(x² - 4) + 4 (Y - 2)`
  (line 1141).
* `SL2.coe_zpow`: `wⁿ = S_{n-1}(s) w - S_{n-2}(s) I` with the Chebyshev polynomials `S` of the
  paper (line 1054), which are Mathlib's `Polynomial.Chebyshev.S`.
-/

@[expose] public section

open Matrix

namespace ExoticS4.Characters

variable {R : Type*} [CommRing R]

/-! ### Homogeneous identities for arbitrary `2 × 2` matrices -/

section General

variable (A B : Matrix (Fin 2) (Fin 2) R)

/-- Cayley–Hamilton for a `2 × 2` matrix. -/
theorem mul_self_fin_two : A * A = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, det_fin_two] <;> ring

/-- The adjugate of a `2 × 2` matrix is `(tr A) I - A`. -/
theorem adjugate_fin_two_eq : A.adjugate = A.trace • (1 : Matrix (Fin 2) (Fin 2) R) - A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, trace_fin_two]

theorem trace_mul_adjugate_fin_two :
    (A * B.adjugate).trace = A.trace * B.trace - (A * B).trace := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, adjugate_fin_two]; ring

theorem trace_adjugate_mul_fin_two :
    (A.adjugate * B).trace = A.trace * B.trace - (A * B).trace := by
  rw [Matrix.trace_mul_comm, trace_mul_adjugate_fin_two, Matrix.trace_mul_comm B A]; ring

/-- Homogeneous Fricke relation. -/
theorem trace_commutator_fin_two :
    (A * B * A.adjugate * B.adjugate).trace =
      A.trace ^ 2 * B.det + B.trace ^ 2 * A.det + (A * B).trace ^ 2
        - A.trace * B.trace * (A * B).trace - 2 * A.det * B.det := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, adjugate_fin_two, det_fin_two]; ring

/-- Homogeneous form of `tr [a, B] - 2 = - det (aB - Ba)`. -/
theorem trace_commutator_sub_fin_two :
    (A * B * A.adjugate * B.adjugate).trace - 2 * A.det * B.det = -(A * B - B * A).det := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, adjugate_fin_two, det_fin_two]; ring

/-- `uv + vu = (tr u) v + (tr v) u + (tr uv - tr u tr v) I`. -/
theorem mul_add_mul_fin_two :
    A * B + B * A = A.trace • B + B.trace • A +
      ((A * B).trace - A.trace * B.trace) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two] <;> ring

end General

/-! ### Identities in `SL₂` -/

namespace SL2

open Matrix.SpecialLinearGroup

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

local notation:1024 "↑ₘ" g:1024 => ((g : SL₂ R) : Matrix (Fin 2) (Fin 2) R)

/-- The trace of an element of `SL₂(R)`. -/
abbrev tr (g : SL₂ R) : R := (↑ₘg).trace

variable (g h : SL₂ R)

/-- Cayley–Hamilton in `SL₂`: `g² = (tr g) g - I`. -/
theorem coe_mul_self : ↑ₘg * ↑ₘg = tr g • ↑ₘg - 1 := by
  rw [mul_self_fin_two, g.det_coe, one_smul]

/-- In `SL₂`, `g⁻¹ = (tr g) I - g`. -/
theorem coe_inv_eq : ↑ₘg⁻¹ = tr g • 1 - ↑ₘg := by
  rw [coe_inv, adjugate_fin_two_eq]

@[simp] theorem tr_inv : tr g⁻¹ = tr g := by
  simp [tr, coe_inv, adjugate_fin_two, trace_fin_two, add_comm]

theorem tr_mul_comm : tr (g * h) = tr (h * g) := by
  simp only [tr, coe_mul]; exact Matrix.trace_mul_comm _ _

@[simp] theorem tr_one : tr (1 : SL₂ R) = 2 := by
  simp [tr]

/-- Traces are conjugation invariant. -/
@[simp] theorem tr_conj : tr (h * g * h⁻¹) = tr g := by
  rw [tr_mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]

/-- `tr (g h⁻¹) = tr g · tr h - tr (g h)`, i.e. `z + z' = a₀ b₀` (paper line 1277). -/
theorem tr_mul_inv : tr (g * h⁻¹) = tr g * tr h - tr (g * h) := by
  simp only [tr, coe_mul, coe_inv]; exact trace_mul_adjugate_fin_two _ _

theorem tr_inv_mul : tr (g⁻¹ * h) = tr g * tr h - tr (g * h) := by
  simp only [tr, coe_mul, coe_inv]; exact trace_adjugate_mul_fin_two _ _

/-- `z + z' = a₀ b₀` (paper line 1277). -/
theorem trace_mul_add_trace_mul_inv : tr (g * h) + tr (g * h⁻¹) = tr g * tr h := by
  rw [tr_mul_inv]; ring

/-- Equation (3.8) of the paper (line 1277): with `a₀, b₀, z, z'` the traces of
`g, h, gh, gh⁻¹`, one has `2 a₀ b₀ z = a₀² b₀² + z² - z'²`. -/
theorem sq_trace_identity :
    2 * tr g * tr h * tr (g * h) =
      tr g ^ 2 * tr h ^ 2 + tr (g * h) ^ 2 - tr (g * h⁻¹) ^ 2 := by
  rw [tr_mul_inv]; ring

/-- The **Fricke relation**: `tr [g, h] = x² + y² + z² - x y z - 2` for `x, y, z` the traces of
`g, h, gh`. -/
theorem trace_commutator :
    tr (g * h * g⁻¹ * h⁻¹) =
      tr g ^ 2 + tr h ^ 2 + tr (g * h) ^ 2 - tr g * tr h * tr (g * h) - 2 := by
  simp only [tr, coe_mul, coe_inv, trace_commutator_fin_two, det_coe]; ring

/-- A commutator trace is a polynomial in squared traces when two is invertible (paper line
1278): `2 tr [g, h]` is a polynomial in the squares of the traces of `g, h, gh, gh⁻¹`. -/
theorem trace_commutator_sq :
    2 * tr (g * h * g⁻¹ * h⁻¹) =
      2 * tr g ^ 2 + 2 * tr h ^ 2 + tr (g * h) ^ 2 + tr (g * h⁻¹) ^ 2
        - tr g ^ 2 * tr h ^ 2 - 4 := by
  rw [trace_commutator, tr_mul_inv]; ring

/-- `tr [a, B] - 2 = - det (aB - Ba)` for determinant-one matrices (paper line 1125). -/
theorem trace_commutator_sub_two :
    tr (g * h * g⁻¹ * h⁻¹) - 2 =
      -(↑ₘg * ↑ₘh - ↑ₘh * ↑ₘg).det := by
  rw [← trace_commutator_sub_fin_two]; simp [tr, coe_mul, coe_inv, det_coe]

/-- `tr [a, ab] = tr [a, b]` (paper line 1125). -/
theorem trace_commutator_mul_self :
    tr (g * (g * h) * g⁻¹ * (g * h)⁻¹) = tr (g * h * g⁻¹ * h⁻¹) := by
  have : g * (g * h) * g⁻¹ * (g * h)⁻¹ = g * (g * h * g⁻¹ * h⁻¹) * g⁻¹ := by group
  rw [this, tr_conj]

/-- `[a, λ⁻¹]` is conjugate to `[a, λ]⁻¹`, so the two have the same trace in every `SL₂`
representation (paper line 883). -/
theorem trace_commutator_inv_right :
    tr (g * h⁻¹ * g⁻¹ * h⁻¹⁻¹) = tr (g * h * g⁻¹ * h⁻¹) := by
  have : g * h⁻¹ * g⁻¹ * h⁻¹⁻¹ = h⁻¹ * (g * h * g⁻¹ * h⁻¹)⁻¹ * h⁻¹⁻¹ := by group
  rw [this, tr_conj, tr_inv]

/-- The **longitude-commutator formula** (paper line 1124). Let `a, b` be the two free
meridians, `x = tr a`, `y = tr b`, `c = tr (ab)`, and let `lam` be a determinant-one matrix of the
form `α I + β (ab)`. Then
`tr [a, λ] = 2 + β² (x² + y² + c² - c x y - 4)`.
The paper's `h` is `β²`; see `longitude_coeff_sq`. -/
theorem trace_commutator_longitude (a b lam : SL₂ R) (α β : R)
    (hlam : ↑ₘlam = α • 1 + β • (↑ₘa * ↑ₘb)) :
    tr (a * lam * a⁻¹ * lam⁻¹) =
      2 + β ^ 2 * (tr a ^ 2 + tr b ^ 2 + tr (a * b) ^ 2 - tr (a * b) * tr a * tr b - 4) := by
  have h1 := trace_commutator_sub_two a lam
  have h2 := trace_commutator_sub_two a (a * b)
  rw [trace_commutator_mul_self, trace_commutator] at h2
  have h3 : ↑ₘa * ↑ₘlam - ↑ₘlam * ↑ₘa = β • (↑ₘa * ↑ₘ(a * b) - ↑ₘ(a * b) * ↑ₘa) := by
    rw [hlam, coe_mul]
    simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, smul_sub]
    abel
  rw [h3, det_smul, Fintype.card_fin] at h1
  linear_combination h1 - β ^ 2 * h2

/-- Equation (3.5) of the paper (line 1082): if the determinant-one matrix `λ` is
`α I + β μ` with `μ` of determinant one and trace `c`, then `β² (c² - 4) = (tr λ)² - 4`. Thus
`h = β²` whenever `c² - 4` is invertible. -/
theorem longitude_coeff_sq (μ lam : SL₂ R) (α β : R)
    (hlam : ↑ₘlam = α • 1 + β • ↑ₘμ) :
    β ^ 2 * (tr μ ^ 2 - 4) = tr lam ^ 2 - 4 := by
  have hd := lam.det_coe
  have hμ := μ.det_coe
  have ht : tr lam = 2 * α + β * tr μ := by
    simp [tr, hlam, trace_fin_two]; ring
  rw [hlam] at hd
  simp only [det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), mul_one, mul_zero, zero_add] at hd hμ
  rw [ht]
  simp only [tr, trace_fin_two]
  linear_combination (-4 : R) * hd + (4 * β ^ 2) * hμ

/-- Equation (3.7) of the paper (line 1141), the Fricke equation in discriminant form. For the
two generators `g, h` of the punctured-torus group of bar 45, with traces `X, x`, write `Y` for
the trace of their commutator and `Z` for twice their product trace minus `X x`. Then
`Z² = (X² - 4)(x² - 4) + 4 (Y - 2)`. -/
theorem fricke_discriminant_form :
    (2 * tr (g * h) - tr g * tr h) ^ 2 =
      (tr g ^ 2 - 4) * (tr h ^ 2 - 4) + 4 * (tr (g * h * g⁻¹ * h⁻¹) - 2) := by
  rw [trace_commutator]; ring

/-- The two possible product traces on bar 45 (paper line 1142): replacing `h` by `h⁻¹`
changes the sign of `Z` and fixes `X, x, Y`. -/
theorem fricke_Z_inv : 2 * tr (g * h⁻¹) - tr g * tr h⁻¹ = -(2 * tr (g * h) - tr g * tr h) := by
  rw [tr_mul_inv, tr_inv]; ring

open Polynomial in
/-- Powers in `SL₂` via Chebyshev polynomials (paper line 1054):
`wⁿ = S_{n-1}(s) w - S_{n-2}(s) I` for all `n ∈ ℤ`, where `s = tr w` and `S_{-1} = 0`, `S₀ = 1`,
`S_{j+1}(s) = s S_j(s) - S_{j-1}(s)`. These `S_j` are Mathlib's `Polynomial.Chebyshev.S`. -/
theorem coe_zpow (w : SL₂ R) (n : ℤ) :
    ↑ₘ(w ^ n) = ((Chebyshev.S R (n - 1)).eval (tr w)) • ↑ₘw
        - ((Chebyshev.S R (n - 2)).eval (tr w)) • 1 := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, coe_mul, ih, sub_mul, Matrix.smul_mul, coe_mul_self, Matrix.smul_mul, one_mul]
    have h := congrArg (Polynomial.eval (tr w)) (Chebyshev.S_add_two R ((n : ℤ) - 2))
    simp only [eval_sub, eval_mul, eval_X] at h
    rw [show (n : ℤ) + 1 - 1 = n - 2 + 2 by ring, show (n : ℤ) + 1 - 2 = n - 2 + 1 by ring, h,
      show (n : ℤ) - 1 = n - 2 + 1 by ring]
    module
  | pred n ih =>
    rw [zpow_sub_one, coe_mul, ih, coe_inv_eq, sub_mul, Matrix.smul_mul, mul_sub, coe_mul_self]
    have h := congrArg (Polynomial.eval (tr w)) (Chebyshev.S_sub_two R (-(n : ℤ) - 1))
    simp only [eval_sub, eval_mul, eval_X] at h
    rw [show -(n : ℤ) - 1 - 2 = -n - 1 - 2 by ring, h, show -(n : ℤ) - 1 - 1 = -n - 2 by ring]
    simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_sub]
    module

end SL2

/-! ### Centralisers of non-scalar matrices -/

/-- Over a field, a `2 × 2` matrix commuting with a non-scalar matrix `M` is a linear combination
of `I` and `M`. The paper uses this for the longitude, which commutes with the regular semisimple
meridian (lines 1079 and 1121). -/
theorem exists_eq_smul_one_add_smul_of_commute {K : Type*} [Field K]
    {M L : Matrix (Fin 2) (Fin 2) K} (hM : ∀ a : K, M ≠ a • 1) (hc : Commute L M) :
    ∃ α β : K, L = α • 1 + β • M := by
  have h := hc.eq
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  have e10 := congrFun (congrFun h 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10
  by_cases hb : M 0 1 = 0
  · by_cases hc' : M 1 0 = 0
    · have had : M 0 0 - M 1 1 ≠ 0 := by
        refine sub_ne_zero.mpr fun had => hM (M 0 0) ?_
        ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hc', had]
      have h01 : L 0 1 = 0 := by
        have : L 0 1 * (M 0 0 - M 1 1) = 0 := by rw [hb] at e01; linear_combination -e01
        simpa [had] using this
      have h10 : L 1 0 = 0 := by
        have : L 1 0 * (M 0 0 - M 1 1) = 0 := by rw [hc'] at e10; linear_combination e10
        simpa [had] using this
      refine ⟨L 0 0 - (L 0 0 - L 1 1) / (M 0 0 - M 1 1) * M 0 0,
        (L 0 0 - L 1 1) / (M 0 0 - M 1 1), ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hc', h01, h10]
      field_simp; ring
    · refine ⟨L 0 0 - L 1 0 / M 1 0 * M 0 0, L 1 0 / M 1 0, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp
      · field_simp; linear_combination e00
      · field_simp
      · field_simp; linear_combination e10
  · refine ⟨L 0 0 - L 0 1 / M 0 1 * M 0 0, L 0 1 / M 0 1, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp
    · field_simp
    · field_simp; linear_combination -e00
    · field_simp; linear_combination -e01

end ExoticS4.Characters
