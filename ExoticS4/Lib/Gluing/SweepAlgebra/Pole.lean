module

public import Mathlib

/-!
# Pole bounds and leading coefficients

One-center algebra underlying F:4.4 (F l.2485-2491, 2811-2827).
`PoleSeries R m` represents `v⁻ᵐ F(v)` by its regularized numerator `F`.
It records a bound, not a claim that the pole order is exactly `m`.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.SweepAlgebra

variable (R : Type*) [CommRing R]

/-- A formal series with a specified pole bound. No division or choice of expansion. -/
structure PoleSeries (m : ℕ) where
  /-- The regularized numerator after the pole shift (F:4.4, F l.2811-2827). -/
  numerator : PowerSeries R

namespace PoleSeries

variable {R} {m n : ℕ}

/-- The Laurent coefficient after shifting the numerator by the pole bound. -/
def coeff (F : PoleSeries R m) (j : ℤ) : R :=
  if 0 ≤ j + m then PowerSeries.coeff (j + m).toNat F.numerator else 0

/-- The coefficient of the highest allowed pole. -/
def leading (F : PoleSeries R m) : R := PowerSeries.constantCoeff F.numerator

/-- Interpretation as an actual Laurent series, `v⁻ᵐ F(v)`. -/
def toLaurent (F : PoleSeries R m) : LaurentSeries R :=
  HahnSeries.single (-(m : ℤ)) 1 * (F.numerator : LaurentSeries R)

/-- The bookkeeping coefficients agree with the actual Laurent coefficients. -/
theorem toLaurent_coeff (F : PoleSeries R m) (j : ℤ) :
    F.toLaurent.coeff j = F.coeff j := by
  simp only [toLaurent, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add,
    PowerSeries.coeff_coe, coeff]
  cases j + (m : ℤ) <;> simp

/-- F l.2485-2486: coefficients below the pole bound vanish. -/
theorem coeff_below (F : PoleSeries R m) (j : ℤ) (h : j < -(m : ℤ)) :
    F.coeff j = 0 := by
  simp [coeff, show ¬ 0 ≤ j + (m : ℤ) by omega]

/-- Reading the regularized series at zero reads the leading Laurent coefficient. -/
theorem coeff_neg_bound (F : PoleSeries R m) : F.coeff (-(m : ℤ)) = F.leading := by
  simp [coeff, leading, PowerSeries.coeff_zero_eq_constantCoeff]

/-- Multiplication adds pole bounds, without requiring either to be sharp. -/
def mul (F : PoleSeries R m) (G : PoleSeries R n) : PoleSeries R (m + n) :=
  ⟨F.numerator * G.numerator⟩

/-- F l.2817-2824: the paired leading coefficient is the product of the two
unpaired leading coefficients. For a balanced configuration `m = 2k`, apply with `k,k`. -/
theorem leading_mul (F : PoleSeries R m) (G : PoleSeries R n) :
    (F.mul G).leading = F.leading * G.leading := by
  exact map_mul PowerSeries.constantCoeff F.numerator G.numerator

/-- The product with added pole bound represents the actual Laurent product. -/
theorem toLaurent_mul (F : PoleSeries R m) (G : PoleSeries R n) :
    (F.mul G).toLaurent = F.toLaurent * G.toLaurent := by
  simp only [toLaurent, mul, PowerSeries.coe_mul, Nat.cast_add, neg_add_rev]
  rw [mul_mul_mul_comm, HahnSeries.single_mul_single]
  simp only [mul_one, add_comm]

/-- Finite remainder coefficients commute with change of coefficient ring, including
specialization/collision. This concerns a fixed regularized numerator; geometric recovery
of that numerator from the two-color category is a separate input (F l.2524-2543). -/
def map {S : Type*} [CommRing S] (f : R →+* S) (F : PoleSeries R m) : PoleSeries S m :=
  ⟨PowerSeries.map f F.numerator⟩

theorem coeff_map {S : Type*} [CommRing S] (f : R →+* S) (F : PoleSeries R m) (j : ℤ) :
    (F.map f).coeff j = f (F.coeff j) := by
  by_cases h : 0 ≤ j + (m : ℤ) <;> simp [coeff, map, h]

theorem leading_map {S : Type*} [CommRing S] (f : R →+* S) (F : PoleSeries R m) :
    (F.map f).leading = f F.leading := by
  simp only [leading, map, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map]

/-- In particular the paired leading coefficient is invertible modulo smaller width
if the two regularized oriented sweep coefficients are invertible there. This is the
algebraic last step of F:4.4; it does not assert the geometric unit hypotheses. -/
theorem leading_mul_unit_mod (I : Ideal R) (F : PoleSeries R m) (G : PoleSeries R n)
    (hF : IsUnit (Ideal.Quotient.mk I F.leading))
    (hG : IsUnit (Ideal.Quotient.mk I G.leading)) :
    IsUnit (Ideal.Quotient.mk I (F.mul G).leading) := by
  simpa only [leading_mul, map_mul] using hF.mul hG

end PoleSeries

/-- F:5.3 (F l.3125-3138): the residue of `vʲ p dv` for a constant prescribed
squared trace is `p` exactly when `j = -1`. At a collision `j` is the sum of the
exponents at the identified centers. -/
theorem residue_constant_test (p : R) (j : ℤ) :
    (HahnSeries.single j p : LaurentSeries R).coeff (-1) =
      if j = -1 then p else 0 := by
  by_cases h : j = -1 <;> simp [h, eq_comm]

end ExoticS4.SweepAlgebra
