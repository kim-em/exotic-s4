module

public import ExoticS4.Paper.PageEstimate.Interfaces

/-! # The surviving hoop row and its support interface -/

@[expose] public section

namespace ExoticS4.Spikes.U12

open PageCalculation

/-- The current page test interface permits arbitrary changes to the intersection counts
without changing the tests, lifts, complexes or detection maps. In particular one can
replace every count by `(0, 0)`, even for the pass at X l.7190–7197. -/
def replaceNodeIntersections {k : Type} [Field k] {R : DGCat k} {Label : Type}
    {test : Label → R.LeftModule} (P : PageTestModel test) (counts : Label → ℕ × ℕ) :
    PageTestModel test where
  nodeInt := counts
  Lift := P.Lift
  value := P.value
  detect := P.detect
  geometry T hT n :=
    { P.geometry T hT n with
      nodeInt := counts
      small := fun l _ _ h q hs hneg =>
        (not_lt_of_ge ((P.geometry T hT n).nonnegative l h q hs) hneg).elim
      large := fun l _ _ =>
        ⟨l, fun h q hs hneg _ =>
          (not_lt_of_ge ((P.geometry T hT n).nonnegative l h q hs) hneg).elim⟩ }
  nodeInt_eq _ _ _ _ := rfl

/-- The split blue class is `a + b`. The single component uses the second arc backwards,
so its blue class is `a - b` and the red correction changes from `r` to `r + b`.
This preserves the weighted class, including with all orientations reversed, since the
classes can be negated. X l.7377–7387, l.7409–7418, F l.2371–2392. -/
theorem singleSmoothing_weightedClass {A : Type*} [AddCommGroup A] (a b r : A) :
    (a - b) + 2 • (r + b) = (a + b) + 2 • r := by abel

/-- The doubled local centered degrees cancel before the upper-cap smoothing.
The terms are the outer cone shift, the capped inverse H curl, the inverse I switch,
the lower I twist and the negative hoop twist. The first H switch and I through
shifts cancel each other. See X l.7236–7239, l.7274–7279, l.7296–7312 and
l.7321–7339, and F l.2252–2259. -/
theorem hoop_centered_shift :
    (-2, 4) + (1, -3) + (1, -1) + (1, -3) + (-1, 3) = ((0, 0) : ℤ × ℤ) := by decide

end ExoticS4.Spikes.U12
