/-
Polygon monodromy products of paper X, equations (2.2)–(2.3): each polygon's full match
product is `-I`.
-/
module

public import ExoticS4.Lib.Algebra.MatchTorsion

/-!
# Polygon monodromy products are `-I`

Paper X, equations (2.2)–(2.3) (l.≈695–830) and Proposition 5.2 (l.2795–2844; blueprint
`notes-A-sec4-5.md`, items A15 and C18). For a match of twist `k`, the change of basis from the
outgoing leg basis `(section, fiber)` to the incoming one is `T(k) = !![k, 1; -1, 0]`
(`ExoticS4.MatchTorsion.matchT`).

Equation (2.3) lists the four polygons with the successive matches (reading `k` from the
columns of Table 2). The full product, applied from the last match back to the first, is `-I`
in each case: the boundary circuit of each polygon closes up to sign. These are the matrix
identities behind the sign statement in Proposition 5.2's proof, and they are stated here so
they can be cited independently of the per-slot offset evaluations in `MatchTorsion.lean`.

This file proves the matrix identities only; it does **not** prove the torsion computation
itself (that requires the `B_YM` presentation and the η-map, neither of which is in this
repository).
-/

@[expose] public section

namespace ExoticS4.MatchMonodromy

open Matrix ExoticS4.MatchTorsion

/-- Polygon 0 (slots 03, 06, 57, 05; `k`-list 2, 1, 2, 1 read in Table 2): the full product is
`-1`, i.e. `(T(2)T(1))²` reassociated. -/
theorem matchT_poly0_monodromy :
    matchT 1 * (matchT 2 * (matchT 1 * matchT 2)) = -1 := by
  have h := matchT_one_two_sq
  rw [pow_two] at h
  rw [show matchT 1 * (matchT 2 * (matchT 1 * matchT 2))
        = (matchT 1 * matchT 2) * (matchT 1 * matchT 2) by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matchT, Matrix.mul_apply, Fin.sum_univ_two]]
  exact h

/-- Polygon 1 (slots 13, 23; `k`-list 1, 2, 1, 2 with the `T(2)` midpoint insertion): the full
product is `-1`. -/
theorem matchT_poly1_monodromy :
    matchT 2 * (matchT 1 * (matchT 2 * matchT 1)) = -1 := by
  have h := matchT_two_one_sq
  rw [pow_two] at h
  rw [show matchT 2 * (matchT 1 * (matchT 2 * matchT 1))
        = (matchT 2 * matchT 1) * (matchT 2 * matchT 1) by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matchT, Matrix.mul_apply, Fin.sum_univ_two]]
  exact h

/-- Polygon 2 (slots 14, 17, 46; `k`-list 1, 1, 1): the full product is `-1`. -/
theorem matchT_poly2_monodromy :
    matchT 1 * (matchT 1 * matchT 1) = -1 := by
  have h := matchT_one_cube
  rw [pow_succ, pow_two, mul_assoc] at h
  exact h

/-- Polygon 3 (slots 24, 25; `k`-list 0, 0): the full product is `-1`. -/
theorem matchT_poly3_monodromy :
    matchT 0 * matchT 0 = -1 := by
  have h := matchT_zero_sq
  rw [pow_two] at h
  exact h

end ExoticS4.MatchMonodromy
