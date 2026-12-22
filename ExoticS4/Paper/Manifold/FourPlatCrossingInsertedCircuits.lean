import ExoticS4.Lib.HomotopySphere.VanKampen.Paths

/-!
# Based circuits on the two interrupted arcs of the crossing circle

The inward circuit uses the initial segment as its access path. The outward circuit
uses the reversed terminal segment. This leaves the entire unrotated circle between them
(X, lines 947–955 and 1034–1039).
-/

open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

variable {X : Type*} [TopologicalSpace X] {o x y : X}

/-- Factor the five-arc comparison after joining the two initial and the two
terminal arcs. Both circuit classes use positive orientation. -/
theorem insertedCircuits_factor (initial : Arrow o x) (middle : Arrow x y)
    (terminal : Arrow y o) (i : Arrow x x) (j : Arrow y y) :
    toLoop (initial ▷ i.symm ▷ i.symm ▷ middle ▷ j ▷ j ▷ terminal) =
      (toLoop (initial ▷ i ▷ initial.symm))⁻¹ ^ 2 *
        toLoop (initial ▷ middle ▷ terminal) * toLoop (terminal.symm ▷ j ▷ terminal) ^ 2 := by
  apply toPathClass_injective o
  simp [pow_two, Path.Homotopic.Quotient.trans_assoc]

/-- At the upper crossing the unrotated word is trivial. Substitution of the
two based positive circuits gives the signed word in traversal order. -/
theorem insertedCircuits_word (initial : Arrow o x) (middle : Arrow x y)
    (terminal : Arrow y o) (i : Arrow x x) (j : Arrow y y) (g₀ g₁ : Loops X o)
    (hi : toLoop (initial ▷ i ▷ initial.symm) = g₁⁻¹ * g₀)
    (hj : toLoop (terminal.symm ▷ j ▷ terminal) = g₀ * g₁⁻¹)
    (hc : toLoop (initial ▷ middle ▷ terminal) = 1) :
    toLoop (initial ▷ i.symm ▷ i.symm ▷ middle ▷ j ▷ j ▷ terminal) =
      (g₁⁻¹ * g₀) ^ (-2 : ℤ) * (g₀ * g₁⁻¹) ^ 2 := by
  rw [insertedCircuits_factor, hi, hj, hc, mul_one]
  simp [zpow_neg, pow_two]

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
