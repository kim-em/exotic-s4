module

public import Mathlib

/-!
# Algebra of weight changes and mixed diagrams

Algebraic ingredients only of F:3.5-3.6 and F:4.1-4.2. In particular none of
these theorems constructs a gluing equivalence, a collision expansion on cohomology,
a mixed-diagram object, or a geometric move on curves.
-/

@[expose] public section

namespace ExoticS4.SweepAlgebra

section Weights

variable {R : Type*} [CommRing R]

/-- F:3.6 (F l.2161-2166): at finite order the inverse of a perturbed weight
difference is a finite geometric series, after dividing by the old unit difference.
This is the normalized formula, with `ε` the negative increment divided by that unit. -/
theorem finite_order_inverse (ε : R) (n : ℕ) (hε : ε ^ n = 0) :
    (1 - ε) * (∑ i ∈ Finset.range n, ε ^ i) = 1 := by
  rw [mul_neg_geom_sum, hε, sub_zero]

/-- A denominator that is a unit at coincidence remains a unit under nilpotent
increments (F:3.6, F l.2131-2152; F:5.3, l.3206-3213). -/
theorem unit_add_increment (u δ : R) (hu : IsUnit u) (hδ : IsNilpotent δ) :
    IsUnit (u + δ) :=
  hδ.isUnit_add_left_of_commute hu (Commute.all δ u)

/-- F:3.6: substitution of weights is an actual algebra homomorphism. The variables
on the target are the increments, and `y (f i)` is the collision center of color `i`. -/
noncomputable def collision {I J : Type*} (f : I → J) (y : J → R) :
    MvPolynomial I R →ₐ[R] MvPolynomial I R :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (y (f i)) + MvPolynomial.X i)

theorem collision_X {I J : Type*} (f : I → J) (y : J → R) (i : I) :
    collision f y (MvPolynomial.X i) = MvPolynomial.C (y (f i)) + MvPolynomial.X i := by
  simp [collision]

/-- Differences of weights with the same center become differences of increments.
The latter must still be inverted separately; they need not be units in the series ring. -/
theorem collision_same_center {I J : Type*} (f : I → J) (y : J → R) (i j : I)
    (h : f i = f j) :
    collision f y (MvPolynomial.X i - MvPolynomial.X j) =
      MvPolynomial.X i - MvPolynomial.X j := by
  simp [map_sub, collision_X, h]

end Weights

section Mixed

variable {A : Type*} [Ring A]

/-- F:4.1 (F l.2302-2327): commuting local projectors can be multiplied before
splitting. Identifying the projectors in different disk charts remains geometric. -/
theorem mixed_projector {p q : A} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (h : Commute p q) : IsIdempotentElem (p * q) :=
  hp.mul_of_commute h hq

/-- F:4.2 (F l.2376-2378): a blue homology class divisible by two has a red
correction making its weighted cycle zero. Divisibility is an explicit homology input. -/
theorem exists_red_correction {H : Type*} [AddCommGroup H] (b : H)
    (hb : ∃ c : H, c + c = b) : ∃ r : H, b + (r + r) = 0 := by
  obtain ⟨c, rfl⟩ := hb
  exact ⟨-c, by abel⟩

/-- F:4.2 (F l.2384-2386): absence of two-torsion makes the red correction unique
as a homology class. This does not assert uniqueness of a geometric presentation. -/
theorem red_class_unique {H : Type*} [AddCommGroup H]
    (h2 : Function.Injective (fun x : H => x + x)) (b r s : H)
    (hr : b + (r + r) = 0) (hs : b + (s + s) = 0) : r = s :=
  h2 (add_left_cancel (hr.trans hs.symm))

end Mixed

end ExoticS4.SweepAlgebra
