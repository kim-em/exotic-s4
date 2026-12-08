module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

/-!
# The quartic of Proposition 3.2 and its invariants

This file transcribes, over an arbitrary field `K`, the explicit formulas in the proof of
Proposition 3.2 ("Construction and infinitesimal variation" and "The obstruction to rational
variation") of the manuscript. Everything here is a function of the four parameters
`q, Q, h, H'` and of the two conic parameters `T, U`.

Paper notation ↔ Lean:

* `c = q + q⁻¹`, `C = Q + Q⁻¹` ↔ `tr q`, `tr Q`
* `M(q)` ↔ `M q`
* `x₀, y₀, b` ↔ `x₀ q h`, `y₀ q h`, `b q h`
* `x, y` ↔ `x q h T`, `y q h T`
* `B` ↔ `B q Q h H' T`
* `X, Y` ↔ `X q Q h H' T U`, `Y q Q h H' T U`
* `α, β, γ, ε` ↔ `α Q`, `β Q`, `γ Q`, `ε Q` (the entries of `M(Q)⁻¹`)
* `A = x² - 4` ↔ `A q h T`
* `(a₄, a₃, a₂, a₁, a₀)` ↔ `a₄ …`, …, `a₀ …`
* `I`, `J₄` of a binary quartic ↔ `quarticI`, `quarticJ`
* `I`, `J₄` of the quartic `F` ↔ `invI q Q h H' T`, `invJ q Q h H' T`
-/

@[expose] public section

namespace ExoticS4.Certificate

open Matrix

variable {K : Type*} [Field K]

noncomputable section

/-- `c = q + q⁻¹`, the trace of a diagonal matrix with eigenvalues `q, q⁻¹`. -/
def tr (q : K) : K := q + q⁻¹

/-- The matrix `M(q)` of the paper. -/
def M (q : K) : Matrix (Fin 2) (Fin 2) K := !![1, -q; 1, -q⁻¹]

/-- `x₀ = 2 / (h (4 - c²))`. -/
def x₀ (q h : K) : K := 2 / (h * (4 - tr q ^ 2))

/-- `y₀ = c x₀ / 2`. -/
def y₀ (q h : K) : K := tr q * x₀ q h / 2

/-- `b = (x₀ - 2)/h - (x₀² + y₀² + c² - c x₀ y₀ - 4)`. -/
def b (q h : K) : K :=
  (x₀ q h - 2) / h - (x₀ q h ^ 2 + y₀ q h ^ 2 + tr q ^ 2 - tr q * x₀ q h * y₀ q h - 4)

/-- The point `(x, y) = (x₀, y₀) + M(q)⁻¹ (T, b/T)` of the first conic. -/
def xy (q h T : K) : Fin 2 → K := ![x₀ q h, y₀ q h] + (M q)⁻¹ *ᵥ ![T, b q h / T]

/-- The coordinate `x` on the first conic. -/
def x (q h T : K) : K := xy q h T 0

/-- The coordinate `y` on the first conic. -/
def y (q h T : K) : K := xy q h T 1

/-- `B = (y - 2)/H' - C² + 4`. -/
def B (q Q h H' T : K) : K := (y q h T - 2) / H' - tr Q ^ 2 + 4

/-- The point `(X, Y) = M(Q)⁻¹ (U, B/U)` of the second conic. -/
def XY (q Q h H' T U : K) : Fin 2 → K := (M Q)⁻¹ *ᵥ ![U, B q Q h H' T / U]

/-- The coordinate `X` on the second conic. -/
def X (q Q h H' T U : K) : K := XY q Q h H' T U 0

/-- The coordinate `Y` on the second conic. -/
def Y (q Q h H' T U : K) : K := XY q Q h H' T U 1

/-- `α`, the `(1,1)` entry of `M(Q)⁻¹`, so that `X = α U + β B / U`. -/
def α (Q : K) : K := (M Q)⁻¹ 0 0
/-- `β`, the `(1,2)` entry of `M(Q)⁻¹`. -/
def β (Q : K) : K := (M Q)⁻¹ 0 1
/-- `γ`, the `(2,1)` entry of `M(Q)⁻¹`, so that `Y = γ U + ε B / U`. -/
def γ (Q : K) : K := (M Q)⁻¹ 1 0
/-- `ε`, the `(2,2)` entry of `M(Q)⁻¹`. -/
def ε (Q : K) : K := (M Q)⁻¹ 1 1

/-- `A = x² - 4`. -/
def A (q h T : K) : K := x q h T ^ 2 - 4

/-- `a₄ = α² A`. -/
def a₄ (q Q h _H' T : K) : K := α Q ^ 2 * A q h T
/-- `a₃ = 4γ`. -/
def a₃ (_q Q _h _H' _T : K) : K := 4 * γ Q
/-- `a₂ = 2αβAB - 4A - 8`. -/
def a₂ (q Q h H' T : K) : K := 2 * α Q * β Q * A q h T * B q Q h H' T - 4 * A q h T - 8
/-- `a₁ = 4εB`. -/
def a₁ (q Q h H' T : K) : K := 4 * ε Q * B q Q h H' T
/-- `a₀ = β² A B²`. -/
def a₀ (q Q h H' T : K) : K := β Q ^ 2 * A q h T * B q Q h H' T ^ 2

/-- The invariant `I = 12ae - 3b₁d + c₁²` of the binary quartic `(a, b₁, c₁, d, e)`. -/
def quarticI (a b₁ c₁ d e : K) : K := 12 * a * e - 3 * b₁ * d + c₁ ^ 2

/-- The invariant `J₄ = 72ac₁e + 9b₁c₁d - 27ad² - 27eb₁² - 2c₁³` of the binary quartic
`(a, b₁, c₁, d, e)`. -/
def quarticJ (a b₁ c₁ d e : K) : K :=
  72 * a * c₁ * e + 9 * b₁ * c₁ * d - 27 * a * d ^ 2 - 27 * e * b₁ ^ 2 - 2 * c₁ ^ 3

/-- The invariant `I` of the quartic `F(U)`, a rational function of `T`. -/
def invI (q Q h H' T : K) : K :=
  quarticI (a₄ q Q h H' T) (a₃ q Q h H' T) (a₂ q Q h H' T) (a₁ q Q h H' T) (a₀ q Q h H' T)

/-- The invariant `J₄` of the quartic `F(U)`, a rational function of `T`. -/
def invJ (q Q h H' T : K) : K :=
  quarticJ (a₄ q Q h H' T) (a₃ q Q h H' T) (a₂ q Q h H' T) (a₁ q Q h H' T) (a₀ q Q h H' T)

/-! ### The inverse of `M(q)` -/

theorem M_inv {q : K} (hq : q ≠ 0) (hq1 : q ^ 2 ≠ 1) :
    (M q)⁻¹ = !![-1 / (q ^ 2 - 1), q ^ 2 / (q ^ 2 - 1); -q / (q ^ 2 - 1), q / (q ^ 2 - 1)] := by
  have h1 : q ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hq1
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
    ring

theorem x_eq {q h T : K} (hq : q ≠ 0) (hq1 : q ^ 2 ≠ 1) :
    x q h T = x₀ q h - T / (q ^ 2 - 1) + q ^ 2 / (q ^ 2 - 1) * (b q h / T) := by
  simp [x, xy, M_inv hq hq1]
  ring

theorem y_eq {q h T : K} (hq : q ≠ 0) (hq1 : q ^ 2 ≠ 1) :
    y q h T = y₀ q h - q * T / (q ^ 2 - 1) + q / (q ^ 2 - 1) * (b q h / T) := by
  simp [y, xy, M_inv hq hq1]
  ring

theorem X_eq (q Q h H' T U : K) :
    X q Q h H' T U = α Q * U + β Q * (B q Q h H' T / U) := by
  simp [X, XY, α, β, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem Y_eq (q Q h H' T U : K) :
    Y q Q h H' T U = γ Q * U + ε Q * (B q Q h H' T / U) := by
  simp [Y, XY, γ, ε, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem α_eq {Q : K} (hQ : Q ≠ 0) (hQ1 : Q ^ 2 ≠ 1) : α Q = -1 / (Q ^ 2 - 1) := by
  simp [α, M_inv hQ hQ1]

theorem β_eq {Q : K} (hQ : Q ≠ 0) (hQ1 : Q ^ 2 ≠ 1) : β Q = Q ^ 2 / (Q ^ 2 - 1) := by
  simp [β, M_inv hQ hQ1]

theorem γ_eq {Q : K} (hQ : Q ≠ 0) (hQ1 : Q ^ 2 ≠ 1) : γ Q = -Q / (Q ^ 2 - 1) := by
  simp [γ, M_inv hQ hQ1]

theorem ε_eq {Q : K} (hQ : Q ≠ 0) (hQ1 : Q ^ 2 ≠ 1) : ε Q = Q / (Q ^ 2 - 1) := by
  simp [ε, M_inv hQ hQ1]

/-! ### Checks of the paper's general formulas -/

/-- The parametrisation of the first conic satisfies the first equation of (3.6):
`x - 2 = h (x² + y² + c² - c x y - 4)`. -/
theorem first_conic {q h T : K} (h2 : (2 : K) ≠ 0) (hq : q ≠ 0) (hq1 : q ^ 2 ≠ 1) (hh : h ≠ 0)
    (hT : T ≠ 0) :
    x q h T - 2 = h * (x q h T ^ 2 + y q h T ^ 2 + tr q ^ 2 - tr q * x q h T * y q h T - 4) := by
  have h1 : q ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have h3 : 4 - tr q ^ 2 ≠ 0 := by
    have : 4 - tr q ^ 2 = -((q ^ 2 - 1) ^ 2 / q ^ 2) := by simp only [tr]; field_simp; ring
    rw [this]; exact neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 hq))
  have : 4 - tr q ^ 2 = -((q ^ 2 - 1) ^ 2 / q ^ 2) := by simp only [tr]; field_simp; ring
  have htr : tr q = (q ^ 2 + 1) / q := by simp only [tr]; field_simp
  rw [x_eq hq hq1, y_eq hq hq1]
  simp only [b, x₀, y₀, this]
  simp only [htr]
  field_simp
  ring

/-- The parametrisation of the second conic satisfies the second equation of (3.6):
`y - 2 = H' (X² + Y² + C² - C X Y - 4)`. -/
theorem second_conic {q Q h H' T U : K} (hQ : Q ≠ 0) (hQ1 : Q ^ 2 ≠ 1) (hH : H' ≠ 0)
    (hU : U ≠ 0) :
    y q h T - 2 = H' * (X q Q h H' T U ^ 2 + Y q Q h H' T U ^ 2 + tr Q ^ 2 -
      tr Q * X q Q h H' T U * Y q Q h H' T U - 4) := by
  have h1 : Q ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hQ1
  have hB : y q h T - 2 = H' * (B q Q h H' T + tr Q ^ 2 - 4) := by
    simp only [B]; field_simp; ring
  rw [hB, X_eq, Y_eq]
  generalize B q Q h H' T = B'
  rw [α_eq hQ hQ1, β_eq hQ hQ1, γ_eq hQ hQ1, ε_eq hQ hQ1]
  simp only [tr]
  congr 1
  field_simp
  ring

/-- The quartic `F(U) = U² ((x² - 4)(X² - 4) + 4 (Y - 2))` has the coefficients
`(a₄, a₃, a₂, a₁, a₀)` listed in the paper. -/
theorem quartic_eq (q Q h H' T : K) {U : K} (hU : U ≠ 0) :
    U ^ 2 * ((x q h T ^ 2 - 4) * (X q Q h H' T U ^ 2 - 4) + 4 * (Y q Q h H' T U - 2)) =
      a₄ q Q h H' T * U ^ 4 + a₃ q Q h H' T * U ^ 3 + a₂ q Q h H' T * U ^ 2 +
        a₁ q Q h H' T * U + a₀ q Q h H' T := by
  rw [X_eq, Y_eq]
  simp only [a₄, a₃, a₂, a₁, a₀, A]
  field_simp
  ring

end

end ExoticS4.Certificate
