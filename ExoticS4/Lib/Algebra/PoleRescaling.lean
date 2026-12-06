module

public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Scaling a power-series numerator at a pole

X l.2166–2196 changes the parameter by `s = bT` and divides the numerator by
`b^d`. For terms below degree `d` the valuation bound is exactly divisibility
of the coefficient by `b^(d-n)` in the valuation ring. The reduction of the
normalized series is a polynomial with the prescribed degree-`d` coefficient.
-/

@[expose] public section

namespace ExoticS4.PoleRescaling

open scoped PowerSeries

variable {O k : Type*} [CommRing O] [Field k]

/-- The integral series `b⁻ᵈ A(bT)`, constructed using precisely the low-degree
divisibilities supplied by the minimizing slope. -/
noncomputable def normalized (b : O) (d : ℕ) (A : O⟦X⟧)
    (low : ∀ n < d, b ^ (d - n) ∣ A.coeff n) : O⟦X⟧ :=
  PowerSeries.mk (fun n => if h : n < d then Classical.choose (low n h)
    else b ^ (n - d) * A.coeff n)

/-- The normalization clears exactly the common power of the scale. -/
theorem rescale_eq (b : O) (d : ℕ) (A : O⟦X⟧) (low : ∀ n < d, b ^ (d - n) ∣ A.coeff n) :
    PowerSeries.rescale b A = PowerSeries.C (b ^ d) * normalized b d A low := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul, normalized, PowerSeries.coeff_mk]
  split_ifs with h
  · conv_lhs => rw [Classical.choose_spec (low n h)]
    rw [← mul_assoc, ← pow_add, show n + (d - n) = d by omega]
  · rw [← mul_assoc, ← pow_add, show d + (n - d) = n by omega]

/-- Reduction of the scaled numerator, retaining powers through degree `d`. -/
noncomputable def reduced (res : O →+* k) (b : O) (d : ℕ) (A : O⟦X⟧)
    (low : ∀ n < d, b ^ (d - n) ∣ A.coeff n) : Polynomial k :=
  PowerSeries.trunc (d + 1) (PowerSeries.map res (normalized b d A low))

/-- With the scale in the maximal ideal every higher coefficient vanishes
on reduction, so the truncation is the entire reduced power series. -/
theorem coe_reduced (res : O →+* k) (b : O) (hb : res b = 0) (d : ℕ) (A : O⟦X⟧)
    (low : ∀ n < d, b ^ (d - n) ∣ A.coeff n) :
    (reduced res b d A low : k⟦X⟧) = PowerSeries.map res (normalized b d A low) := by
  ext n
  rw [Polynomial.coeff_coe, reduced, PowerSeries.coeff_trunc]
  split_ifs with h
  · rfl
  · rw [PowerSeries.coeff_map, normalized, PowerSeries.coeff_mk, dite_eq_right (by omega),
      map_mul, map_pow, hb, zero_pow (by omega), zero_mul]

/-- The degree-`d` coefficient is the original pin value in the residue field. -/
theorem coeff_reduced_top (res : O →+* k) (b : O) (d : ℕ) (A : O⟦X⟧)
    (low : ∀ n < d, b ^ (d - n) ∣ A.coeff n) :
    (reduced res b d A low).coeff d = res (A.coeff d) := by
  simp [reduced, PowerSeries.coeff_trunc, normalized]

/-- The reduced numerator has degree at most the original pole order. -/
theorem natDegree_reduced_le (res : O →+* k) (b : O) (d : ℕ) (A : O⟦X⟧)
    (low : ∀ n < d, b ^ (d - n) ∣ A.coeff n) :
    (reduced res b d A low).natDegree ≤ d :=
  Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt _ _)

/-- A low coefficient of valuation exactly `(d-n)v(b)` survives reduction.
Here equality of valuations is expressed by the unit quotient `c`. -/
theorem coeff_reduced_ne_zero [IsDomain O] (res : O →+* k) (b : O) (hb : b ≠ 0)
    (d : ℕ) (A : O⟦X⟧) (low : ∀ n < d, b ^ (d - n) ∣ A.coeff n)
    {n : ℕ} (hn : n < d) {c : O} (hc : IsUnit c) (ha : A.coeff n = b ^ (d - n) * c) :
    (reduced res b d A low).coeff n ≠ 0 := by
  have he : Classical.choose (low n hn) = c :=
    mul_left_cancel₀ (pow_ne_zero _ hb) ((Classical.choose_spec (low n hn)).symm.trans ha)
  simpa only [reduced, PowerSeries.coeff_trunc, ite_eq_left (by omega : n < d + 1),
    PowerSeries.coeff_map, normalized, PowerSeries.coeff_mk, dite_eq_left hn, he]
    using (hc.map res).ne_zero

end ExoticS4.PoleRescaling
