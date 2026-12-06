import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# The orbit prime for the fixed pair `(7, 13)`

The real cyclotomic degrees in X 1407–1414 are `(p - 1) / 2`. The common orbit prime is
therefore forced. The higher divisibility condition from X 1330–1331 cannot be met at index
`i ≥ 2` by either parameter of the fixed pair.
-/

namespace ExoticS4.Spikes.U04

/-- The only prime that can divide both orbit degrees of the fixed pair, even before adjoining
recipient coefficients (X 1330–1344, 1407–1414). -/
theorem fixedPair_orbit_prime {ℓ : ℕ} (hℓ : ℓ.Prime) :
    (ℓ ∣ (7 - 1) / 2 ∧ ℓ ∣ (13 - 1) / 2) ↔ ℓ = 3 := by
  simpa [Nat.dvd_prime (show Nat.Prime 3 by decide), hℓ.ne_one] using
    (show (ℓ = 3 ∧ ℓ ∣ 6) ↔ ℓ = 3 from
      ⟨And.left, fun h ↦ ⟨h, h ▸ (by decide : 3 ∣ 6)⟩⟩)

/-- At the sole orbit prime, neither parameter can occur at the second or any later index
of the sequence in X 1330–1331. -/
theorem fixedPair_no_second_level :
    ¬ 3 ^ 2 ∣ (7 - 1 : ℕ) ∧ ¬ 3 ^ 2 ∣ (13 - 1 : ℕ) := by decide

/-- The expression used to detect the quartic discriminant in X 1247 loses its factor of 27
on reduction at 3. Test squarefreeness of the quartic itself in this characteristic. -/
theorem quartic_invariants_charThree {R : Type*} [CommRing R] [CharP R 3]
    (a b c d e : R) :
    4 * (12 * a * e - 3 * b * d + c ^ 2) ^ 3 -
      (72 * a * c * e + 9 * b * c * d - 27 * a * d ^ 2 - 27 * e * b ^ 2 - 2 * c ^ 3) ^ 2 = 0 := by
  simp only [show (3 : R) = 0 from CharP.cast_eq_zero R 3,
    show (9 : R) = 0 by linear_combination 3 * CharP.cast_eq_zero R 3,
    show (12 : R) = 0 by linear_combination 4 * CharP.cast_eq_zero R 3,
    show (27 : R) = 0 by linear_combination 9 * CharP.cast_eq_zero R 3,
    show (72 : R) = 0 by linear_combination 24 * CharP.cast_eq_zero R 3,
    zero_mul, zero_sub, sub_zero, zero_add, add_zero]
  ring

end ExoticS4.Spikes.U04
