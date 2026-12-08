import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.Group.Commutator
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# The unknot bar with twisted strands

The handle bar of a knot `K` is the exterior `H(K)` of two parallel strands in the zero-framed
tube of a long knot, with external circle `[a, λ]` (X 857–884). Taking the two strands with
`w` full twists replaces the longitude `λ` by `λ μ ^ w`, where `μ = ab` is the meridian. For
the unknot this gives the genus-two handlebody with free basis `a`, `b` and external word
`[a, (ab) ^ w]`. The case `w = 0` is the split bar of the sphere `X_*` (M 923–1053) and the
case `w = ± 1` is the product bar `S¹ × Σ₁,₁ × I` (X 624–632), since `[a, ab] = a [a, b] a⁻¹`.

This file records the two algebraic facts used in
`blueprint/spikes/X-twisted-unknot-family.md`.

* `trace_twisted`: for `A`, `B` in `SL₂` with traces `x`, `y` and `c = tr AB`,
  `tr [A, (AB) ^ w] = 2 + S_{w-1}(c)² (x² + y² + c² - cxy - 4)`. Thus the twisted unknot
  bar has longitude parameter `h = S_{w-1}(c)²` in X (3.5)–(3.6), with the meridian trace `c`
  free. It vanishes identically exactly for `w = 0`.
* `twistedExternal_eq_one_iff`: the external circle is trivial in the bar group exactly
  for `w = 0`.

* `cuffPairing`: the intersection number, on each of the six slots at which an external
  cuff of one handle bar faces a self cuff of another handle bar, between the external cuff
  and the circle factor of the facing bar. It is `± 1` on five slots and `0` on slot `0|3`.
-/

open Matrix Polynomial
open scoped commutatorElement

namespace ExoticS4.TwistedUnknotBar


variable {R : Type*} [CommRing R]

/-- The value at `c` of the Chebyshev polynomial `S n`. -/
noncomputable def σ (c : R) (n : ℤ) : R := (Chebyshev.S R n).eval c

/-- The Chebyshev recursion at a point. -/
theorem σ_add_two (c : R) (n : ℤ) : σ c (n + 2) = c * σ c (n + 1) - σ c n := by
  simp [σ, Chebyshev.S_add_two]

/-- Cayley–Hamilton for a matrix of determinant one. -/
theorem cayley (N : SpecialLinearGroup (Fin 2) R) :
    (N : Matrix (Fin 2) (Fin 2) R) * N = (N : Matrix (Fin 2) (Fin 2) R).trace • (N : Matrix (Fin 2) (Fin 2) R) - 1 := by
  have h := N.det_coe
  rw [Matrix.det_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] <;>
    first | ring1 | linear_combination (-1 : R) * h

/-- Integer powers of a matrix of determinant one are combinations of the matrix and the
identity, with Chebyshev coefficients in the trace. -/
theorem zpow_eq (N : SpecialLinearGroup (Fin 2) R) (w : ℤ) :
    ((N ^ w : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      σ (N : Matrix (Fin 2) (Fin 2) R).trace (w - 1) • (N : Matrix (Fin 2) (Fin 2) R)
        - σ (N : Matrix (Fin 2) (Fin 2) R).trace (w - 2) • 1 := by
  induction w using Int.induction_on with
  | zero => simp [σ, Chebyshev.S_neg_one, Chebyshev.S_neg_two]
  | succ n ih =>
    have e := σ_add_two (N : Matrix (Fin 2) (Fin 2) R).trace ((n : ℤ) - 2)
    rw [show (n : ℤ) - 2 + 2 = n + 1 - 1 by ring, show (n : ℤ) - 2 + 1 = n - 1 by ring] at e
    have hm : ((N ^ ((n : ℤ) + 1) : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
        ((N ^ (n : ℤ) : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
          (N : Matrix (Fin 2) (Fin 2) R) := by
      rw [_root_.zpow_add_one]; rfl
    rw [hm, ih, sub_mul, smul_mul_assoc, cayley,
      show (n : ℤ) + 1 - 2 = n - 1 by ring, e]
    simp only [smul_sub, one_mul, smul_smul, sub_smul, smul_mul_assoc]
    module
  | pred n ih =>
    have e := σ_add_two (N : Matrix (Fin 2) (Fin 2) R).trace (-(n : ℤ) - 1 - 2)
    rw [show -(n : ℤ) - 1 - 2 + 2 = -n - 1 by ring, show -(n : ℤ) - 1 - 2 + 1 = -n - 2 by ring] at e
    have hm : ((N ^ (-(n : ℤ) - 1) : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
        ((N ^ (-(n : ℤ)) : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
          adjugate (N : Matrix (Fin 2) (Fin 2) R) := by
      rw [_root_.zpow_sub_one]; rfl
    rw [hm, ih,
      show adjugate (N : Matrix (Fin 2) (Fin 2) R) = (N : Matrix (Fin 2) (Fin 2) R).trace • 1 - N from by
        ext i j; fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, Matrix.trace_fin_two],
      show -(n : ℤ) - 1 - 1 = -n - 2 by ring]
    have c := cayley N
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, c, smul_sub, smul_smul]
    rw [e]
    module


/-- Homogeneous commutator identity for `M = s N - s'`. -/
theorem trace_comm_raw (A N : Matrix (Fin 2) (Fin 2) R) (s s' : R) :
    (A * (s • N - s' • 1) * adjugate A * adjugate (s • N - s' • 1)).trace
        - 2 * A.det * (s • N - s' • (1 : Matrix (Fin 2) (Fin 2) R)).det
      = s ^ 2 * ((A * N * adjugate A * adjugate N).trace - 2 * A.det * N.det) := by
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two,
    Matrix.det_fin_two]
  ring

/-- The Fricke commutator identity, homogeneous in the two determinants. -/
theorem fricke_raw (A B : Matrix (Fin 2) (Fin 2) R) :
    (A * B * adjugate A * adjugate B).trace
      = A.trace ^ 2 * B.det + B.trace ^ 2 * A.det + (A * B).trace ^ 2
        - A.trace * B.trace * (A * B).trace - 2 * A.det * B.det := by
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two,
    Matrix.det_fin_two]
  ring

/-- The matrix of a commutator in `SL₂`. -/
theorem coe_commutator (A M : SpecialLinearGroup (Fin 2) R) :
    ((⁅A, M⁆ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      (A : Matrix (Fin 2) (Fin 2) R) * M * adjugate (A : Matrix (Fin 2) (Fin 2) R) *
        adjugate (M : Matrix (Fin 2) (Fin 2) R) := rfl

/-- If `M = s N - s'` in `SL₂` then `tr [A, M] - 2 = s² (tr [A, N] - 2)`. For `N` a meridian
and `M` a longitude this is the formula `tr [a, λ] = 2 + h (…)` of X 1118–1123, with
`h = s²`. -/
theorem trace_commutator_comb (A N M : SpecialLinearGroup (Fin 2) R) (s s' : R)
    (h : (M : Matrix (Fin 2) (Fin 2) R) = s • (N : Matrix (Fin 2) (Fin 2) R) - s' • 1) :
    ((⁅A, M⁆ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).trace - 2 =
      s ^ 2 * (((⁅A, N⁆ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).trace - 2) := by
  have key := trace_comm_raw (A : Matrix (Fin 2) (Fin 2) R) N s s'
  rw [← h, A.det_coe, N.det_coe, M.det_coe] at key
  rw [coe_commutator, coe_commutator]
  linear_combination key

/-- `tr [A, AB] = tr [A, B]`. -/
theorem trace_commutator_mul (A B : SpecialLinearGroup (Fin 2) R) :
    ((⁅A, A * B⁆ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).trace =
      ((⁅A, B⁆ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).trace := by
  have e : ⁅A, A * B⁆ = A * ⁅A, B⁆ * A⁻¹ := by simp [commutatorElement_def, mul_assoc]
  have hm : ((A * ⁅A, B⁆ * A⁻¹ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      (A : Matrix (Fin 2) (Fin 2) R) * (⁅A, B⁆ : SpecialLinearGroup (Fin 2) R) *
        adjugate (A : Matrix (Fin 2) (Fin 2) R) := rfl
  rw [e, hm, Matrix.trace_mul_cycle, adjugate_mul, A.det_coe, one_smul, one_mul]

/-- The external trace of the unknot bar with `w` full twists (X 1118–1123 with `λ = μ ^ w`). -/
theorem trace_twisted (A B : SpecialLinearGroup (Fin 2) R) (w : ℤ) :
    ((⁅A, (A * B) ^ w⁆ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).trace =
      2 + σ ((A * B : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).trace (w - 1) ^ 2 *
        ((A : Matrix (Fin 2) (Fin 2) R).trace ^ 2 + (B : Matrix (Fin 2) (Fin 2) R).trace ^ 2 +
          ((A * B : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).trace ^ 2 -
          ((A * B : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).trace *
            (A : Matrix (Fin 2) (Fin 2) R).trace * (B : Matrix (Fin 2) (Fin 2) R).trace - 4) := by
  have h := trace_commutator_comb A (A * B) ((A * B) ^ w) _ _ (zpow_eq (A * B) w)
  have f := fricke_raw (A : Matrix (Fin 2) (Fin 2) R) B
  rw [A.det_coe, B.det_coe] at f
  rw [trace_commutator_mul, coe_commutator] at h
  have hAB : ((A * B : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      (A : Matrix (Fin 2) (Fin 2) R) * B := rfl
  rw [hAB]
  linear_combination h + σ ((A : Matrix (Fin 2) (Fin 2) R) * B).trace (w - 1) ^ 2 * f


/-- The external word of the unknot bar with `w` full twists: `[a, (ab) ^ w]`. -/
def twistedExternal (w : ℤ) : FreeGroup (Fin 2) :=
  ⁅FreeGroup.of (0 : Fin 2), (FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2)) ^ w⁆

/-- The first test matrix. -/
def testA : SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The second test matrix; `testA * testB` is the lower unipotent. -/
def testB : SpecialLinearGroup (Fin 2) ℤ := ⟨!![0, -1; 1, 1], by simp [Matrix.det_fin_two]⟩

/-- The integral test representation of the free pair. -/
def testRep : FreeGroup (Fin 2) →* SpecialLinearGroup (Fin 2) ℤ :=
  FreeGroup.lift ![testA, testB]

/-- The test representation reads the twisted external word with trace `2 + w²`. -/
theorem trace_testRep (w : ℤ) :
    ((testRep (twistedExternal w) : SpecialLinearGroup (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ).trace = 2 + w ^ 2 := by
  have h := trace_twisted testA testB w
  have e : testRep (twistedExternal w) = ⁅testA, (testA * testB) ^ w⁆ := by
    simp [testRep, twistedExternal, map_commutatorElement]
  have t : ((testA * testB : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).trace = 2 := by
    decide
  have tA : (testA : Matrix (Fin 2) (Fin 2) ℤ).trace = 2 := by decide
  have tB : (testB : Matrix (Fin 2) (Fin 2) ℤ).trace = 1 := by decide
  rw [e, h, t, tA, tB, σ, Chebyshev.S_eval_two]
  push_cast
  ring

/-- The external circle of the twisted unknot bar is trivial exactly for `w = 0`. -/
theorem twistedExternal_eq_one_iff (w : ℤ) : twistedExternal w = 1 ↔ w = 0 := by
  constructor
  · intro h
    have t := trace_testRep w
    rw [h, map_one] at t
    have : (2 : ℤ) = 2 + w ^ 2 := by simpa [Matrix.trace_fin_two] using t
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (by linarith)
  · rintro rfl
    simp [twistedExternal]

/-- The product bar is the case `w = 1`, up to conjugacy (X 624–632). -/
theorem twistedExternal_one :
    twistedExternal 1 = FreeGroup.of (0 : Fin 2) *
      ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆ * (FreeGroup.of (0 : Fin 2))⁻¹ := by
  simp [twistedExternal, commutatorElement_def, mul_assoc]


/-! ### The six slots where an external cuff faces a self cuff

Slots `0|3`, `0|5`, `1|3`, `2|3`, `2|4`, `2|5` of X Figure 2. On one side of each lies the
external cuff of a handle bar, on the other a self cuff of a handle bar (the same bar at
`0|3`). The remaining five slots carry a cable leg or two self cuffs. -/

/-- The six slots at which an external cuff of a handle bar meets a self cuff. -/
inductive ExternalSlot
  | s03 | s05 | s13 | s23 | s24 | s25
  deriving DecidableEq, Repr

/-- The seam carrying the external cuff at the slot (X Table 2, external matches
`0:5 ∼ 3:0`, `1:8 ∼ 2:9`, `4:2 ∼ 5:2`). -/
def ExternalSlot.externalSeam : ExternalSlot → Fin 8
  | .s03 => 3 | .s05 => 0 | .s13 => 1 | .s23 => 2 | .s24 => 4 | .s25 => 5

/-- The relative Euler numbers of the eight seams (X Table 1). -/
def eulerNumber : Fin 8 → ℤ := ![3, 1, 1, 1, 2, 1, 1, 2]

/-- The twist of the self-match on each of the six seams carrying a handle bar
(X Table 2); zero on the cable seams, where it is not used. -/
def selfTwist : Fin 8 → ℤ := ![2, 1, 0, 1, 1, 2, 0, 0]

/-- The slot is one of the two midpoint slots `1|3`, `2|3`, where the marked section is the
half-sum `x₈` or `x₉` of the two fibers (X 530–535). -/
def ExternalSlot.midpoint : ExternalSlot → Bool
  | .s13 | .s23 => true
  | _ => false

/-- The intersection number of the external cuff with the fiber of the facing seam, up to
a global sign.

Write `x_d` for the fiber of the seam carrying the external cuff and `x_s` for the fiber of
the facing seam, and let `n = e - k` be the Euler number of the first seam minus the twist of
its self-match. The external cuff is the product section, which is the marked section minus
`n x_d` (M 968–974). At an ordinary slot the marked section is `x_s` and
`x_s · (x_s - n x_d) = n`. At a midpoint slot the marked section is `x_m` with
`x_s = 2 x_m - x_d`, and `(2 x_m - x_d) · (x_m - n x_d) = 2 n - 1`. -/
def cuffPairing (s : ExternalSlot) : ℤ :=
  let n := eulerNumber s.externalSeam - selfTwist s.externalSeam
  if s.midpoint then 2 * n - 1 else n

/-- The circle factor of the facing bar is a longitude of the solid torus spanned by the
external cuff at five of the six slots, and its meridian at slot `0|3`. -/
theorem cuffPairing_values :
    cuffPairing .s03 = 0 ∧ cuffPairing .s05 = 1 ∧ cuffPairing .s13 = -1 ∧
      cuffPairing .s23 = 1 ∧ cuffPairing .s24 = 1 ∧ cuffPairing .s25 = -1 := by
  decide

end ExoticS4.TwistedUnknotBar
