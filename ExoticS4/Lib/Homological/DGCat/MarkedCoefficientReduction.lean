module

public import ExoticS4.Lib.Homological.DGCat.DualNumbers

/-! # Derived reduction of a marked split Hom (X l.7739–7745)

Tensor the free resolution of the residue field over the graded dual numbers
with the marked Hom. Resolution generator number `n` has bidegree `(n,-2n)`.
The horizontal differential multiplies by η. The formulas below are on rows
of the direct-sum totalization. -/

@[expose] public section

namespace ExoticS4.GComplex

variable {k : Type} [CommRing k] (A : GComplex k)

/-- The differential at row `n`, with internal sign from the shift and
incoming multiplication by η from row `n+1` (X l.5074–5078, 7739–7745). -/
def coefficientD (x : ℕ → A.dualNumbers.V) (n : ℕ) : A.dualNumbers.V :=
  ((-1 : k)^n • A.d (x n).1, (-1 : k)^n • A.d (x n).2 + (x (n+1)).1)

/-- The contracting map sends the infinitesimal coordinate one row up
as a constant, reversing multiplication by η (X l.7739–7745). -/
def coefficientH (x : ℕ → A.dualNumbers.V) : ℕ → A.dualNumbers.V
  | 0 => 0
  | n + 1 => ((x n).2, 0)

/-- Include a reduced Hom in the augmentation row (X l.7739–7745). -/
def coefficientSection (x : A.V) : ℕ → A.dualNumbers.V
  | 0 => (x, 0)
  | _ + 1 => 0

/-- The differential squares to zero, including the mixed term from
the next row (X l.7739–7745). -/
theorem coefficientD_sq (x : ℕ → A.dualNumbers.V) (n : ℕ) :
    A.coefficientD (A.coefficientD x) n = 0 := by
  simp [coefficientD, pow_succ, A.d_d]

/-- Deformation retraction to the marked reduced Hom, in every length
of the coefficient resolution (X l.7739–7745, 8086–8087). -/
theorem coefficient_contraction (x : ℕ → A.dualNumbers.V) (n : ℕ) :
    A.coefficientD (A.coefficientH x) n + A.coefficientH (A.coefficientD x) n +
      A.coefficientSection (x 0).1 n = x n := by
  cases n <;> ext <;> simp [coefficientD, coefficientH, coefficientSection, pow_succ, add_comm]

/-- The computation restricts to the direct-sum totalization even for
unbounded internal complexes (X l.7739–7745). -/
theorem coefficient_support {x : ℕ → A.dualNumbers.V} {N : ℕ} (hx : ∀ n ≥ N, x n = 0)
    (n : ℕ) (hn : N ≤ n) :
    A.coefficientD x n = 0 ∧ A.coefficientH x (n + 1) = 0 := by
  simp [coefficientD, coefficientH, hx n hn, hx (n+1) (Nat.le_succ_of_le hn)]

/-- Augmentation and its section commute with the internal differential
(X l.7739–7745). -/
theorem coefficient_augmentation (x : ℕ → A.dualNumbers.V) (v : A.V) (n : ℕ) :
    (A.coefficientD x 0).1 = A.d (x 0).1 ∧
      A.coefficientD (A.coefficientSection v) n = A.coefficientSection (A.d v) n := by
  cases n <;> simp [coefficientD, coefficientSection]

end ExoticS4.GComplex
