import Mathlib.Analysis.Complex.Circle

/-!
# Open buffer coordinates for the preferred exterior cuff

The open cylinder in signed depth and the extension of its coordinates are used
in the preferred exterior cuff comparison (X, lines 652–656 and 864–883).
-/

open TopologicalSpace

noncomputable section

namespace ExoticS4.KnotBar.Satellite

/-- The open angle and signed-depth cylinder inside the closed reference buffer
for the preferred exterior cuff comparison (X, lines 652–656 and 864–883). -/
def preferredTransitionCuffBuffer (L : ℝ) : Opens (Circle × ℝ) :=
  ⟨{q | |q.2| < L}, isOpen_lt continuous_snd.abs continuous_const⟩

/-- Extend the open buffer coordinates to the whole cylinder by the identity
outside the buffer for the preferred exterior cuff comparison
(X, lines 652–656 and 864–883). -/
def preferredTransitionCuffCoordinates {L : ℝ}
    (E : preferredTransitionCuffBuffer L → Circle × ℝ) (q : Circle × ℝ) : Circle × ℝ := by
  classical
  exact if h : q ∈ preferredTransitionCuffBuffer L then E ⟨q, h⟩ else q

/-- Given coordinates `E` on the open buffer, the extended coordinates agree with `E` on the open
buffer for the preferred exterior cuff comparison
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem preferredTransitionCuffCoordinates_val {L : ℝ}
    (E : preferredTransitionCuffBuffer L → Circle × ℝ) (q : preferredTransitionCuffBuffer L) :
    preferredTransitionCuffCoordinates E q.val = E q := dite_eq_left q.property

end ExoticS4.KnotBar.Satellite
