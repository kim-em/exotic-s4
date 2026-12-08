module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Polynomials given by integer coefficient lists

Mathlib's `Polynomial` is not computable, so identities between explicit polynomials cannot be
proved by `decide` directly. This file provides a tiny reflection layer: a polynomial over any
commutative ring `R` is presented by a list of integers (constant coefficient first), and
addition and multiplication of such lists are shown to commute with the interpretation
`ofList R : List ℤ → R[X]`. Equalities of polynomials (possibly only modulo a natural number `n`
that vanishes in `R`) then reduce to a decidable statement about integer lists, which the Lean
kernel evaluates with its built-in big-number arithmetic. No `native_decide` is involved.
-/

@[expose] public section

open Polynomial

namespace ExoticS4.ListPoly

/-- Coefficientwise sum of two coefficient lists (the shorter list is padded with zeros). -/
def addL : List ℤ → List ℤ → List ℤ
  | [], m => m
  | l, [] => l
  | a :: l, b :: m => (a + b) :: addL l m

/-- Scalar multiple of a coefficient list. -/
def smulL (a : ℤ) (l : List ℤ) : List ℤ := l.map (a * ·)

/-- Product of two coefficient lists (schoolbook multiplication). -/
def mulL : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: l, m => addL (smulL a m) (0 :: mulL l m)

/-- The test "every entry of `l - m` is divisible by `n`", i.e. `l` and `m` present the same
polynomial modulo `n`. For `n = 0` this says that `l` and `m` agree up to trailing zeros. -/
def eqModL (n : ℕ) (l m : List ℤ) : Bool :=
  (addL l (smulL (-1) m)).all fun a => a % (n : ℤ) == 0

variable (R : Type*) [CommRing R]

/-- The polynomial over `R` with the given integer coefficients, *constant coefficient first*. -/
noncomputable def ofList : List ℤ → R[X]
  | [] => 0
  | a :: l => C (a : R) + X * ofList l

/-- The polynomial over `R` with the given integer coefficients, *leading coefficient first*
(the convention used for the printed lists in the paper). -/
noncomputable def ofDesc (l : List ℤ) : R[X] := ofList R l.reverse

@[simp] theorem ofList_nil : ofList R [] = 0 := rfl

@[simp] theorem ofList_cons (a : ℤ) (l : List ℤ) :
    ofList R (a :: l) = C (a : R) + X * ofList R l := rfl

theorem ofList_addL (l m : List ℤ) : ofList R (addL l m) = ofList R l + ofList R m := by
  induction l generalizing m with
  | nil => simp [addL]
  | cons a l ih =>
    cases m with
    | nil => simp [addL]
    | cons b m => simp [addL, ih]; ring

theorem ofList_smulL (a : ℤ) (l : List ℤ) : ofList R (smulL a l) = C (a : R) * ofList R l := by
  induction l with
  | nil => simp [smulL]
  | cons b l ih =>
    simp only [smulL, List.map_cons, ofList_cons, Int.cast_mul, C_mul] at ih ⊢
    rw [ih]; ring

theorem ofList_mulL (l m : List ℤ) : ofList R (mulL l m) = ofList R l * ofList R m := by
  induction l with
  | nil => simp [mulL]
  | cons a l ih => simp [mulL, ofList_addL, ofList_smulL, ih]; ring

theorem ofList_map {S : Type*} [CommRing S] (f : R →+* S) (l : List ℤ) :
    (ofList R l).map f = ofList S l := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem coeff_ofList (l : List ℤ) (k : ℕ) : (ofList R l).coeff k = ((l.getD k 0 : ℤ) : R) := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k => rw [ofList_cons, coeff_add, coeff_C_succ, coeff_X_mul, ih]; simp

theorem ofList_eq_zero_of_all {n : ℕ} (hn : (n : R) = 0) (l : List ℤ)
    (h : (l.all fun a => a % (n : ℤ) == 0) = true) : ofList R l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero h.1
    simp only [ofList_cons, Int.cast_mul, Int.cast_natCast, hn, zero_mul, C_0, zero_add]
    rw [ih h.2, mul_zero]

/-- The reflection principle: if two integer lists agree modulo `n` (as checked by the boolean
test `eqModL`) and `n` vanishes in `R`, they present the same polynomial over `R`. -/
theorem ofList_eq_of_eqModL {n : ℕ} (hn : (n : R) = 0) {l m : List ℤ}
    (h : eqModL n l m = true) : ofList R l = ofList R m := by
  have := ofList_eq_zero_of_all R hn _ h
  rw [ofList_addL, ofList_smulL] at this
  simpa [sub_eq_zero, ← sub_eq_add_neg] using this

/-- Exact version of the reflection principle (over any commutative ring). -/
theorem ofList_eq_of_eqL {l m : List ℤ} (h : eqModL 0 l m = true) : ofList R l = ofList R m :=
  ofList_eq_of_eqModL R (n := 0) (by simp) h

theorem natDegree_ofList {l : List ℤ} {d : ℕ} (hl : l.length = d + 1)
    (hd : ((l.getD d 0 : ℤ) : R) ≠ 0) : (ofList R l).natDegree = d := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rwa [coeff_ofList])
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_ofList, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp

theorem leadingCoeff_ofList {l : List ℤ} {d : ℕ} (hl : l.length = d + 1)
    (hd : ((l.getD d 0 : ℤ) : R) ≠ 0) : (ofList R l).leadingCoeff = ((l.getD d 0 : ℤ) : R) := by
  rw [leadingCoeff, natDegree_ofList R hl hd, coeff_ofList]

theorem eval_ofList_cons (a : ℤ) (l : List ℤ) (t : R) :
    (ofList R (a :: l)).eval t = (a : R) + t * (ofList R l).eval t := by simp

end ExoticS4.ListPoly
