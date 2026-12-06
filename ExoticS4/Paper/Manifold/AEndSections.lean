/-
Orbit projections in the two fixed-hole coordinates of the A-end collar.
-/
module

public import ExoticS4.Paper.Manifold.FixedHoleSlots

/-!
# Fixed-hole leg projections on seam 3

In either normalized stationary slot of T3, the positive orbit-base coordinate has
angular part `(fiber phase)^2 / (base phase)`. At the finite fixed hole this is the
angle of `(g - 1)^2`, and at infinity it is the angle of its reciprocal. These
formulas compute the two midpoint projections in the constructed slot charts
(X l.525–535). The framed isotopy identifying the model globally is in T3.
-/

@[expose] public section

open scoped unitInterval

namespace ExoticS4.KnotBar

/-- Quotient coordinate of the normalized half-turn model near a fixed hole. -/
noncomputable def aEndLegCoordinate (q : ℂ × ℂ) : ℂ := q.1 ^ 2 / q.2

/-- A slot slope with windings `(a,b)` winds `2a-b` about the corresponding hole
of the orbit surface (X l.525–535). -/
theorem aEndLegCoordinate_slope (a b : ℤ) (u : Circle) (q : ℂ × ℂ) :
    aEndLegCoordinate ((u : ℂ) ^ a * q.1, (u : ℂ) ^ b * q.2) =
      (u : ℂ) ^ (2 * a - b) * aEndLegCoordinate q := by
  simp only [aEndLegCoordinate, zpow_sub₀ u.coe_ne_zero, two_mul, zpow_add₀ u.coe_ne_zero,
    pow_two, div_eq_mul_inv, mul_inv]
  ac_rfl

/-- In the actual `1|3` chart the oriented `x₁`, `x₃` and `x₈` tracks project to
windings `2`, `0` and `1` in the model orbit coordinate (X l.525–535). -/
theorem aEndLegCoordinate_one (a b : ℤ) (p : fixedHoleSlotBlock) (t : I) :
    aEndLegCoordinate (slotOneThreeChart (slotOneThreeLoop a b p t)) =
      (fixedHoleExponentLoop (2 * a - b) t : ℂ) * aEndLegCoordinate p := by
  rw [slotOneThreeLoop_coordinates]
  exact aEndLegCoordinate_slope a b (Circle.expLoop t) p

/-- The same projection at `2|3` uses the positive reciprocal fiber coordinate
(X l.525–535). -/
theorem aEndLegCoordinate_two (a b : ℤ) (p : fixedHoleSlotBlock) (t : I) :
    aEndLegCoordinate (slotTwoThreeChart (slotTwoThreeLoop a b p t)) =
      (fixedHoleExponentLoop (2 * a - b) t : ℂ) * aEndLegCoordinate p := by
  rw [slotTwoThreeLoop_coordinates]
  exact aEndLegCoordinate_slope a b (Circle.expLoop t) p

end ExoticS4.KnotBar
