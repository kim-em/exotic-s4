/- Koszul signs of reordering the crossings of a cube (F l.1281–1283). -/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Data.Fintype.BigOperators

/-!
# Koszul signs of a reordering

The differential of a cube at a crossing `c` has the sign of the degrees of the crossings before
`c`. Two orders of the crossings give isomorphic cubes. The sign of a resolution is the product,
over the pairs in opposite order, of the Koszul signs of their degrees.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.Koszul
open Finset
open scoped Classical

variable {S : Type*} [Fintype S]

/-- The sign of the crossings before `c`. -/
def edgeSign (r : S → S → Prop) (d : S → ℤ) (c : S) : ℤˣ :=
  ∏ x, if r x c then (d x).negOnePow else 1

/-- The product of the Koszul signs of the pairs ordered by `r` and oppositely by `t`. -/
def reorderSign (r t : S → S → Prop) (d : S → ℤ) : ℤˣ :=
  ∏ x, ∏ y, if r x y ∧ t y x then (d x * d y).negOnePow else 1

private theorem sq (u : ℤˣ) : u * u = 1 := Int.units_mul_self u

omit [Fintype S] in
private theorem factor {d d' : S → ℤ} {c : S} (hc : d' c = d c + 1) (hd : ∀ x, x ≠ c → d' x = d x)
    (p : S → S → Prop) [∀ x y, Decidable (p x y)] (hp : ∀ x, ¬ p x x) (x y : S) :
    (if p x y then (d x * d y).negOnePow else 1) * (if p x y then (d' x * d' y).negOnePow else 1) =
      (if x = c then (if p c y then (d y).negOnePow else 1) else 1) *
        (if y = c then (if p x c then (d x).negOnePow else 1) else 1) := by
  by_cases h : p x y
  · rw [ite_eq_left h, ite_eq_left h]
    by_cases hx : x = c
    · have hy : y ≠ c := fun hy => hp c (by rwa [hx, hy] at h)
      subst hx
      rw [ite_eq_left rfl, ite_eq_left h, ite_eq_right hy, hc, hd y hy, add_mul, one_mul,
        Int.negOnePow_add,
        ← mul_assoc, sq, one_mul, mul_one]
    · rw [ite_eq_right hx, one_mul, hd x hx]
      by_cases hy : y = c
      · subst hy
        rw [ite_eq_left rfl, ite_eq_left h, hc, mul_add, mul_one, Int.negOnePow_add, ← mul_assoc,
          sq, one_mul]
      · rw [ite_eq_right hy, hd y hy, sq]
  · rw [ite_eq_right h, ite_eq_right h]
    by_cases hx : x = c
    · subst hx
      by_cases hy : y = x
      · subst hy
        simp [hp]
      · simp [h, hy]
    · by_cases hy : y = c
      · subst hy
        simp [h, hx]
      · simp [hx, hy]

/-- Raising the degree of one crossing changes the reordering sign by the two edge signs. -/
theorem reorderSign_mul (r t : S → S → Prop) [IsStrictTotalOrder S r] [IsStrictTotalOrder S t]
    {d d' : S → ℤ} {c : S} (hc : d' c = d c + 1) (hd : ∀ x, x ≠ c → d' x = d x) :
    reorderSign r t d * reorderSign r t d' = edgeSign r d c * edgeSign t d c := by
  have key : reorderSign r t d * reorderSign r t d' =
      (∏ y, if r c y ∧ t y c then (d y).negOnePow else 1) *
        ∏ x, if r x c ∧ t c x then (d x).negOnePow else 1 := by
    unfold reorderSign
    rw [← prod_mul_distrib]
    refine (prod_congr rfl fun x _ => (prod_mul_distrib.symm.trans (prod_congr rfl fun y _ =>
      factor hc hd (fun x y => r x y ∧ t y x) (fun x h => irrefl_of r x h.1) x y)).trans
        prod_mul_distrib).trans ?_
    rw [prod_mul_distrib]
    refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun x _ => ?_)
    · rw [prod_comm]
      exact prod_congr rfl fun y _ => by simp
    · simp
  rw [key]
  unfold edgeSign
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun x _ => ?_
  by_cases hx : x = c
  · subst hx
    simp [irrefl_of r x, irrefl_of t x]
  · rcases trichotomous_of r x c with h | h | h
    · have h' : ¬ r c x := asymm_of r h
      rcases trichotomous_of t x c with g | g | g
      · simp [h, h', g, asymm_of t g]
      · exact (hx g).elim
      · simp [h, h', g, asymm_of t g]
    · exact (hx h).elim
    · have h' : ¬ r x c := asymm_of r h
      rcases trichotomous_of t x c with g | g | g
      · simp [h, h', g, asymm_of t g]
      · exact (hx g).elim
      · simp [h, h', g, asymm_of t g]

end ExoticS4.Gl2.Tangle.Koszul
