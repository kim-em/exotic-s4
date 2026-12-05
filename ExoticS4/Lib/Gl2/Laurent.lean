/-
Concrete pigments for the arc category of paper F, Lemma 2.2 (F l.1201-1247).
-/
module

public import ExoticS4.Lib.Gl2.Colour

/-!
# Pigments in Laurent polynomials

For a commutative ring `K` with an element `i`, `i² = -1`, the Laurent polynomial ring
`K[t, t⁻¹]` has pigments `r false = t`, `r true = i t`. Then `u = t²`, the dot takes the values
`± t² / 2` and `T = t⁴ / 4`. With `K = ℚ(i)` and coefficients `k = ℚ` this is the model for the
theory of F over `A = ℚ[T]`; the quantum degree is the `t`-degree shifted by the number of
points.
-/

@[expose] public section

namespace ExoticS4.Gl2

open LaurentPolynomial

/-- The pigments `t`, `i t` in `K[t, t⁻¹]`. -/
noncomputable def Pigments.laurent {K : Type*} [CommRing K] (i : K) (hi : i ^ 2 = -1) :
    Pigments K[T;T⁻¹] where
  r b := if b then
      ⟨C i * T 1, C (-i) * T (-1), by
        rw [mul_mul_mul_comm, ← map_mul, ← T_add]
        simp [← sq, hi], by
        rw [mul_mul_mul_comm, ← map_mul, ← T_add]
        simp [← sq, hi]⟩
    else ⟨T 1, T (-1), by rw [← T_add]; simp, by rw [← T_add]; simp⟩
  sq_add_sq := by
    simp only [if_true, Bool.false_eq_true, if_false, mul_pow, ← map_pow, hi]
    simp

end ExoticS4.Gl2
