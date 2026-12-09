/-
Explicit `2 × 2` matrix identities used in paper X: the monodromy matrices of Section 2.2
(l.672-700), the trace identities of Section 3 (l.1040-1066, 1117-1152) and the squared trace
of Section 4 (formula (4.2), l.1836-1847).
-/
module

public import Mathlib
public import ExoticS4.Paper.Characters.DoubleTwist

/-!
# Trace identities

Blueprint nodes: I.4 (matrix part), I.16, I.20, II.3 (algebraic part). All statements are real;
none depends on a structure parameter. The identities are proved from the `SL₂` forms in
`ExoticS4.Paper.Characters.Trace` and `ExoticS4.Paper.Characters.DoubleTwist`.
-/

@[expose] public section

namespace ExoticS4

open Matrix

/-- The matrix `T(k) = [[k, 1], [-1, 0]]` of a match with twist `k` (X l.672-676). -/
def matchMatrix (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![k, 1; -1, 0]

/-- Node I.4 (X l.688-700): `(T(2) T(1))² = -I`. -/
theorem matchMatrix_two_one_sq : (matchMatrix 2 * matchMatrix 1) ^ 2 = -1 := by
  decide

/-- Node I.4 (X l.688-700): `(T(1) T(2))² = -I`. -/
theorem matchMatrix_one_two_sq : (matchMatrix 1 * matchMatrix 2) ^ 2 = -1 := by
  decide

/-- Node I.4 (X l.688-700): `T(1)³ = -I`. -/
theorem matchMatrix_one_cube : matchMatrix 1 ^ 3 = -1 := by
  decide

/-- Node I.4 (X l.688-700): `T(0)² = -I`. -/
theorem matchMatrix_zero_sq : matchMatrix 0 ^ 2 = -1 := by
  decide

section Field

variable {K : Type} [Field K]

/-- The squared trace `t(G) = tr(G) tr(G⁻¹)` of an invertible `2 × 2` matrix (X l.166-170). -/
noncomputable def sqTrace (G : Matrix (Fin 2) (Fin 2) K) : K := G.trace * G⁻¹.trace

/-- The inverse of a determinant-one matrix is its adjugate. -/
theorem inv_eq_adjugate_of_det_eq_one {A : Matrix (Fin 2) (Fin 2) K} (hA : A.det = 1) :
    A⁻¹ = A.adjugate := by
  rw [Matrix.inv_def, hA, Ring.inverse_one, one_smul]

/-- Node II.3, algebraic part (formula (4.2), X l.1836-1847): `t(G) = tr(G)² / det G`, so `t`
is invariant under scaling and descends to `PGL₂`. -/
theorem sqTrace_eq (G : Matrix (Fin 2) (Fin 2) K) (hG : G.det ≠ 0) :
    sqTrace G = G.trace ^ 2 / G.det := by
  have h : G.adjugate.trace = G.trace := by
    simp [Matrix.trace_fin_two, Matrix.adjugate_fin_two, add_comm]
  rw [sqTrace, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.trace_smul, h, smul_eq_mul]
  field_simp

/-- `t` is invariant under scaling. -/
theorem sqTrace_smul (G : Matrix (Fin 2) (Fin 2) K) (hG : G.det ≠ 0) (a : K) (ha : a ≠ 0) :
    sqTrace (a • G) = sqTrace G := by
  have hdet : (a • G).det = a ^ 2 * G.det := by simp
  rw [sqTrace_eq G hG, sqTrace_eq (a • G) (by rw [hdet]; exact mul_ne_zero (pow_ne_zero 2 ha) hG),
    hdet, Matrix.trace_smul, smul_eq_mul]
  field_simp

/-- Fricke identity (node I.20; X l.1124, 1146-1150):
`tr[A, B] = (tr A)² + (tr B)² + (tr AB)² - tr A tr B tr AB - 2` for determinant-one matrices. -/
theorem trace_commutator (A B : Matrix (Fin 2) (Fin 2) K) (hA : A.det = 1) (hB : B.det = 1) :
    (A * B * A⁻¹ * B⁻¹).trace =
      A.trace ^ 2 + B.trace ^ 2 + (A * B).trace ^ 2 - A.trace * B.trace * (A * B).trace - 2 := by
  rw [inv_eq_adjugate_of_det_eq_one hA, inv_eq_adjugate_of_det_eq_one hB,
    Characters.trace_commutator_fin_two, hA, hB]
  ring

/-- Node I.20 (X l.1124): `tr[a, B] - 2 = -det(aB - Ba)` for determinant-one matrices. -/
theorem trace_commutator_sub_two (A B : Matrix (Fin 2) (Fin 2) K) (hA : A.det = 1)
    (hB : B.det = 1) : (A * B * A⁻¹ * B⁻¹).trace - 2 = -(A * B - B * A).det := by
  rw [inv_eq_adjugate_of_det_eq_one hA, inv_eq_adjugate_of_det_eq_one hB,
    ← Characters.trace_commutator_sub_fin_two, hA, hB]
  ring

/-- The word `w = (v u⁻¹)² (v⁻¹ u)²` of the double twist knot relation (X l.1036). -/
noncomputable def doubleTwistWord (u v : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  (v * u⁻¹) ^ 2 * (v⁻¹ * u) ^ 2

/-- For determinant-one matrices, `doubleTwistWord` is the matrix of the group word
`ExoticS4.Characters.DoubleTwist.w` in `SL₂`. -/
theorem doubleTwistWord_eq_coe (u v : Matrix (Fin 2) (Fin 2) K) (hu : u.det = 1)
    (hv : v.det = 1) :
    doubleTwistWord u v =
      ((Characters.DoubleTwist.w (⟨u, hu⟩ : Matrix.SpecialLinearGroup (Fin 2) K) ⟨v, hv⟩ :
        Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) := by
  rw [doubleTwistWord, inv_eq_adjugate_of_det_eq_one hu, inv_eq_adjugate_of_det_eq_one hv]
  rfl

/-- Node I.16, first identity of (3.2) (X l.1040-1045): for determinant-one `u, v` with
`tr u = tr v = c` and `t = tr(u v⁻¹)`, `tr w = 2 + t² (t - 2)(t + 2 - c²)`. -/
theorem trace_doubleTwistWord (u v : Matrix (Fin 2) (Fin 2) K) (hu : u.det = 1) (hv : v.det = 1)
    (c : K) (hcu : u.trace = c) (hcv : v.trace = c) :
    (doubleTwistWord u v).trace =
      2 + (u * v⁻¹).trace ^ 2 * (((u * v⁻¹).trace - 2) * ((u * v⁻¹).trace + 2 - c ^ 2)) := by
  have h := Characters.DoubleTwist.tr_w (u := (⟨u, hu⟩ : Matrix.SpecialLinearGroup (Fin 2) K))
    (v := ⟨v, hv⟩) (c := c) hcu hcv
  rw [doubleTwistWord_eq_coe u v hu hv, inv_eq_adjugate_of_det_eq_one hv]
  exact h

/-- Node I.16, second identity of (3.2) (X l.1045):
`w u - v w = (1 - t (t - 1)(t + 2 - c²)) (u - v)`. -/
theorem doubleTwistWord_mul_sub (u v : Matrix (Fin 2) (Fin 2) K) (hu : u.det = 1)
    (hv : v.det = 1) (c : K) (hcu : u.trace = c) (hcv : v.trace = c) :
    doubleTwistWord u v * u - v * doubleTwistWord u v =
      (1 - (u * v⁻¹).trace * ((u * v⁻¹).trace - 1) * ((u * v⁻¹).trace + 2 - c ^ 2)) • (u - v) := by
  have h := Characters.DoubleTwist.w_mul_sub_mul_w
    (u := (⟨u, hu⟩ : Matrix.SpecialLinearGroup (Fin 2) K)) (v := ⟨v, hv⟩) (c := c) hcu hcv
  rw [doubleTwistWord_eq_coe u v hu hv, inv_eq_adjugate_of_det_eq_one hv]
  exact h

/-- The polynomials `S_j` with `S_{-1} = 0`, `S_0 = 1`, `S_{j+1} = s S_j - S_{j-1}`
(X l.1041-1042), for `j ≥ 0`; `chebS s 0 = S_{-1}`, `chebS s (j+1) = S_j`. -/
def chebS (s : K) : ℕ → K
  | 0 => 0
  | 1 => 1
  | n + 2 => s * chebS s (n + 1) - chebS s n

/-- Node I.16 (X l.1053): `wⁿ = S_{n-1}(s) w - S_{n-2}(s) I` for a determinant-one matrix `w`
of trace `s`, `n ≥ 1`. -/
theorem pow_eq_chebS (w : Matrix (Fin 2) (Fin 2) K) (hw : w.det = 1) (n : ℕ) :
    w ^ (n + 1) = chebS w.trace (n + 1) • w - chebS w.trace n • (1 : Matrix (Fin 2) (Fin 2) K) := by
  induction n with
  | zero => simp [chebS]
  | succ n ih =>
    have hw2 : w * w = w.trace • w - 1 := by
      rw [Characters.mul_self_fin_two, hw, one_smul]
    rw [pow_succ, ih, sub_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, hw2,
      show chebS w.trace (n + 1 + 1) = w.trace * chebS w.trace (n + 1) - chebS w.trace n from rfl]
    module

/-- **The matching equations** (3.6)-(3.7) (node I.20; X l.1140-1146) for knot data
`(c, h)`, `(C, H')` and the traces `x, y, X, Y` of the four polygons, with `Z` twice the
product trace on bar 45 minus `X x`. -/
structure MatchingEquations (c h C H' x y X Y Z : K) : Prop where
  first : x - 2 = h * (x ^ 2 + y ^ 2 + c ^ 2 - c * x * y - 4)
  second : y - 2 = H' * (X ^ 2 + Y ^ 2 + C ^ 2 - C * X * Y - 4)
  fricke : Z ^ 2 = (X ^ 2 - 4) * (x ^ 2 - 4) + 4 * (Y - 2)

end Field

section CayleyHamilton

variable {K : Type} [Field K]

/-- `A⁻¹ = A.det⁻¹ • (tr A • 1 − A)` for a `2 × 2` matrix; this is the `2 × 2` adjugate formula,
and the way paper X (l.1939–1941) eliminates `A⁻¹`. -/
theorem inv_eq_det_inv_smul_trace_smul_sub (A : Matrix (Fin 2) (Fin 2) K) :
    A⁻¹ = A.det⁻¹ • (A.trace • (1 : Matrix (Fin 2) (Fin 2) K) - A) := by
  have hAdj : A.adjugate = A.trace • (1 : Matrix (Fin 2) (Fin 2) K) - A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  rw [Matrix.inv_def, Ring.inverse_eq_inv', hAdj]

/-- The squared inverse of a `2 × 2` matrix as a scalar matrix minus a determinant-scaled `A²`,
which is the `A⁻²` term of paper X, Lemma 4.1 (l.1939–1941): with `s = tr A` and `d = det A`,
`A⁻¹ * A⁻¹ = ((s² - 2d) / d²) • 1 − d⁻² • (A * A)`. Holds for singular `A` too, since both sides
vanish when `A.det = 0` (nonsingular inverse is zero, and ring inverse of zero is zero). -/
theorem inv_mul_inv (A : Matrix (Fin 2) (Fin 2) K) :
    A⁻¹ * A⁻¹ =
      ((A.trace ^ 2 - 2 * A.det) / (A.det ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) K)
        - (A.det ^ 2)⁻¹ • (A * A) := by
  rw [inv_eq_det_inv_smul_trace_smul_sub A]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.trace_fin_two, Matrix.det_fin_two] <;>
    field_simp <;> ring

/-- Paper X, Lemma 4.1 (l.1939–1941; blueprint `notes-A-sec4-5.md`, C5): with `d = det A` and
`s = tr A`, `d⁻¹ • (A * A) + d • (A⁻¹ * A⁻¹) = (s² / d − 2) • 1`. This is the algebraic core used to
compare a matrix with its inverse at the conductor. -/
theorem det_smul_sq_add_det_smul_inv_sq (A : Matrix (Fin 2) (Fin 2) K) (hA : A.det ≠ 0) :
    A.det⁻¹ • (A * A) + A.det • (A⁻¹ * A⁻¹)
      = (A.trace ^ 2 / A.det - 2) • (1 : Matrix (Fin 2) (Fin 2) K) := by
  rw [inv_mul_inv A]
  have h1 : A.det * ((A.trace ^ 2 - 2 * A.det) / A.det ^ 2) = A.trace ^ 2 / A.det - 2 := by
    field_simp
  have h2 : A.det * (A.det ^ 2)⁻¹ = A.det⁻¹ := by
    field_simp
  simp only [smul_sub, smul_smul, h2, h1]
  abel

end CayleyHamilton

end ExoticS4
