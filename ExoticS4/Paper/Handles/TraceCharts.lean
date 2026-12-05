/-
Paper X, Theorem 8.5: polynomial checks for the two-generator classical charts.
-/
module

public import ExoticS4.Paper.Handles.Relative

/-!
# Classical handle-page chart identities

These identities check the eliminations and discriminants at X l.5504–5516 over any
commutative ring. They do not identify a character variety with the chart, establish
that its denominators avoid a prescribed pin, or construct its finite étale jet algebra.
-/

@[expose] public section

namespace ExoticS4.Handles

variable {A : Type} [CommRing A]

/-- Pants: the reducibility divisor factors after choosing the three unsquared
traces (Theorem 8.5, X l.5514–5515). -/
theorem pants_reducibility (a b c : A) :
    (a ^ 2 + b ^ 2 + c ^ 2 - 4) ^ 2 - a ^ 2 * b ^ 2 * c ^ 2 =
      (a ^ 2 + b ^ 2 + c ^ 2 - a * b * c - 4) *
        (a ^ 2 + b ^ 2 + c ^ 2 + a * b * c - 4) := by ring

/-- Eliminating `c²` from the Fricke expression for the commutator trace gives the
punctured-torus quadratic in `z=abc` (X l.5507–5510). -/
theorem punctured_torus_quadratic (a b c : A) :
    (a * b * c) ^ 2 - (a ^ 2 * b ^ 2) * (a * b * c) +
      (a ^ 2 * b ^ 2) *
        (a ^ 2 + b ^ 2 - 2 - (a ^ 2 + b ^ 2 + c ^ 2 - a * b * c - 2)) = 0 := by ring

/-- Discriminant of `z²-xyz+xy(x+y-2-d)` (X l.5515–5516). -/
theorem punctured_torus_discriminant (x y d : A) :
    (x * y) ^ 2 - 4 * (x * y * (x + y - 2 - d)) =
      x * y * ((x - 4) * (y - 4) + 4 * (d - 2)) := by ring

/-- Product of the two conjugates under `d ↦ -d`. On `d²=w` this is precisely the
norm `((x-4)(y-4)-8)²-16w` used for joint localization (X l.5516). -/
theorem punctured_torus_norm (x y d : A) :
    ((x - 4) * (y - 4) + 4 * (d - 2)) *
        ((x - 4) * (y - 4) + 4 * (-d - 2)) =
      ((x - 4) * (y - 4) - 8) ^ 2 - 16 * d ^ 2 := by ring

end ExoticS4.Handles
