/-
The match matrices `T(k) = !![k, 1; -1, 0]` of paper X, equations (2.2)–(2.3), and the
polygon offset data used in the proof of Proposition 5.2 (torsion in the charge group).
-/
module

public import Mathlib

/-!
# Match matrices and polygon offsets

Paper X, equations (2.2)–(2.3) (l.≈695–830) and Proposition 5.2 (l.2795–2844; blueprint
`notes-A-sec4-5.md`, items A15 and C18). For a match of twist `k`, the change of basis from the
outgoing leg basis `(section, fiber)` to the incoming one is

`T(k) = !![k, 1; -1, 0]`.

Equation (2.3) lists the four polygons with the successive matches (reading
`k` from the columns of Table 2):

| polygon | slots | k-list | first coordinates of the running products applied to `(u, w)` |
|---------|-------|--------|----------------------------------------------------------------|
| 0 | 03, 06, 57, 05 | 2,1,2,1 | u, 2u+w, u+w, w, −u |
| 1 | 13, 23 | 1,2,1,2 | u, u+w, u+2w, w, −u |
| 2 | 14, 17, 46 | 1,1,1 | u, u+w, w, −u |
| 3 | 24, 25 | 0,0 | u, w, −u |

For polygon 1 the paper inserts `T(2)` at each midpoint interface (the two fibers there sum to
twice the intermediate section), which turns the naive `k = 1, 1` computation into the listed
`u + 2w`; this is the content of `offsets_poly1` and of `matchT_two_one_first_row`.

This file proves the matrix identities and the offset evaluations on the initial column
`(u, w)`; it does **not** prove the torsion computation itself (that requires the `B_YM`
presentation and the η-map, neither of which is in this repository).
-/

@[expose] public section

namespace ExoticS4.MatchTorsion

open Matrix

/-- The match matrix of a twist `k` (paper X (2.2)). -/
def matchT (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![k, 1; -1, 0]

/-- `(T(2) T(1))² = -I` (polygon 0). -/
theorem matchT_two_one_sq : (matchT 2 * matchT 1) ^ 2 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matchT, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- `(T(1) T(2))² = -I` (polygon 1, reversed match order). -/
theorem matchT_one_two_sq : (matchT 1 * matchT 2) ^ 2 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matchT, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- `T(1)³ = -I` (polygon 2). -/
theorem matchT_one_cube : (matchT 1) ^ 3 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matchT, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

/-- `T(0)² = -I` (polygon 3). -/
theorem matchT_zero_sq : (matchT 0) ^ 2 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matchT, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- The first row of `T(2) T(1)` is `(1, 2)`; this is why polygon 1's second offset is
`u + 2w`. -/
theorem matchT_two_one_first_row :
    (matchT 2 * matchT 1) 0 0 = 1 ∧ (matchT 2 * matchT 1) 0 1 = 2 := by
  constructor <;> simp [matchT, Matrix.mul_apply, Fin.sum_univ_two]

/-- The match matrix products of polygon 0: `T(2)`, `T(1)T(2)`, `T(2)T(1)T(2)`,
`T(1)T(2)T(1)T(2)`. -/
theorem matchT_poly0 :
    matchT 2 = !![2, 1; -1, 0] ∧
    matchT 1 * matchT 2 = !![1, 1; -2, -1] ∧
    matchT 2 * (matchT 1 * matchT 2) = !![0, 1; -1, -1] ∧
    matchT 1 * (matchT 2 * (matchT 1 * matchT 2)) = !![-1, 0; 0, -1] := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [matchT, Matrix.mul_apply, Fin.sum_univ_two]

/-- The match matrix products of polygon 1 (with the `T(2)` midpoint insertion):
`T(1)`, `T(2)T(1)`, `T(1)T(2)T(1)`, `T(2)T(1)T(2)T(1)`. -/
theorem matchT_poly1 :
    matchT 1 = !![1, 1; -1, 0] ∧
    matchT 2 * matchT 1 = !![1, 2; -1, -1] ∧
    matchT 1 * (matchT 2 * matchT 1) = !![0, 1; -1, -2] ∧
    matchT 2 * (matchT 1 * (matchT 2 * matchT 1)) = !![-1, 0; 0, -1] := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [matchT, Matrix.mul_apply, Fin.sum_univ_two]

/-- The match matrix products of polygon 2: `T(1)`, `T(1)T(1)`, `T(1)T(1)T(1)`. -/
theorem matchT_poly2 :
    matchT 1 = !![1, 1; -1, 0] ∧
    matchT 1 * matchT 1 = !![0, 1; -1, -1] ∧
    matchT 1 * (matchT 1 * matchT 1) = !![-1, 0; 0, -1] := by
  refine ⟨rfl, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [matchT, Matrix.mul_apply, Fin.sum_univ_two]

/-- The match matrix products of polygon 3: `T(0)`, `T(0)T(0)`. -/
theorem matchT_poly3 : matchT 0 = !![0, 1; -1, 0] ∧ matchT 0 * matchT 0 = !![-1, 0; 0, -1] := by
  refine ⟨rfl, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [matchT, Matrix.mul_apply, Fin.sum_univ_two]

/-- Offsets of polygon 0 applied to the initial column `(u, w)`: the total monodromy of the
polygon is `-I`, so the circuit closes up to sign. -/
theorem offsets_poly0 (u w : ℤ) :
    (matchT 1 * (matchT 2 * (matchT 1 * matchT 2))) *ᵥ ![u, w] = ![-u, -w] := by
  rw [matchT_poly0.2.2.2]
  ext i
  fin_cases i
  · simp [mulVec, dotProduct, Fin.sum_univ_two]
  · simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- Polygon 1: the second slot offset is `u + 2w`, the "first row of `T(2)T(1)`". -/
theorem offsets_poly1 (u w : ℤ) :
    (matchT 2 * matchT 1) *ᵥ ![u, w] = ![u + 2 * w, -u - w] := by
  rw [matchT_poly1.2.1]
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  case «1» => ring

/-- Polygon 2's offsets: `u`, `u + w`, `w`; the total monodromy is `-I`. -/
theorem offsets_poly2 (u w : ℤ) :
    (matchT 1) *ᵥ ![u, w] = ![u + w, -u] ∧
    (matchT 1 * matchT 1) *ᵥ ![u, w] = ![w, -u - w] ∧
    (matchT 1 * (matchT 1 * matchT 1)) *ᵥ ![u, w] = ![-u, -w] := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [matchT, mulVec, dotProduct, Fin.sum_univ_two]
  · rw [matchT_poly2.2.1]
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
    case «1» => ring
  · rw [matchT_poly2.2.2]
    ext i
    fin_cases i
    · simp [mulVec, dotProduct, Fin.sum_univ_two]
    · simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- Polygon 3's offsets: `u`, `w`; the total monodromy is `-I`. -/
theorem offsets_poly3 (u w : ℤ) :
    (matchT 0) *ᵥ ![u, w] = ![w, -u] ∧ (matchT 0 * matchT 0) *ᵥ ![u, w] = ![-u, -w] := by
  refine ⟨by ext i; fin_cases i <;> simp [matchT, mulVec, dotProduct, Fin.sum_univ_two], ?_⟩
  rw [matchT_poly3.2]
  ext i
  fin_cases i
  · simp [mulVec, dotProduct, Fin.sum_univ_two]
  · simp [mulVec, dotProduct, Fin.sum_univ_two]

end ExoticS4.MatchTorsion
