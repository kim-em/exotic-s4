module

public import ExoticS4.Paper.Characters.Companion
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic

/-!
# Keeping the active companion markers distinct after reduction

In Proposition 3.3, the eigenvalues at an auxiliary point have finite order
prime to the residue characteristic. Reduction keeps their orders, and two
active squared traces coincide only for exponents equal up to sign.
-/

@[expose] public section

namespace ExoticS4.Characters

open Polynomial

variable {A k : Type*} [CommRing A] [IsDomain A] [Field k]

/-- Specialization, including passage from a valuation ring to its residue
field, preserves the order of a root of unity prime to the target characteristic. -/
theorem isPrimitiveRoot_specialize (f : A →+* k) {n : ℕ} [NeZero (n : k)] {z : A}
    (hz : IsPrimitiveRoot z n) : IsPrimitiveRoot (f z) n := by
  have hr := (hz.isRoot_cyclotomic (NeZero.pos_of_neZero_natCast k)).map f
  rwa [map_cyclotomic, isRoot_cyclotomic_iff] at hr

private theorem sum_inv_eq_iff {x y : k} (hx : x ≠ 0) (hy : y ≠ 0) :
    x + x⁻¹ = y + y⁻¹ ↔ x = y ∨ x * y = 1 := by
  constructor
  · intro h
    field_simp [hx, hy] at h
    have hprod : (x - y) * (x * y - 1) = 0 := by linear_combination h
    simpa only [mul_eq_zero, sub_eq_zero] using hprod
  · rintro (rfl | h)
    · rfl
    · rw [← inv_eq_of_mul_eq_one_right h, inv_inv, add_comm]

/-- The squared traces `2 + ξ^i + ξ^(-i)` of the companion do not collide
after a good reduction, except for the pair of inverse eigenvalues. -/
theorem active_sq_trace_specialize_eq_iff (f : A →+* k) {n : ℕ} [NeZero (n : k)]
    {z : A} (hz : IsPrimitiveRoot z n) (i j : ℕ) :
    2 + (f z ^ i + (f z ^ i)⁻¹) = 2 + (f z ^ j + (f z ^ j)⁻¹) ↔
      i ≡ j [MOD n] ∨ n ∣ i + j := by
  have hr := isPrimitiveRoot_specialize f hz
  have hn := NeZero.pos_of_neZero_natCast k (n := n)
  have h0 := hr.ne_zero hn.ne'
  have hfin : IsOfFinOrder (f z) := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hr.pow_eq_one⟩
  rw [add_right_inj, sum_inv_eq_iff (pow_ne_zero i h0) (pow_ne_zero j h0),
    ← pow_add, hr.pow_eq_one_iff_dvd, hfin.pow_eq_pow_iff_modEq, ← hr.eq_orderOf]

end ExoticS4.Characters
