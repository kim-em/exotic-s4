module

public import ExoticS4.Lib.Gl2.Tangle.Movie.R1Bordered

/-!
# The two dashed contours of the S3-07 recut

The two samples are in the blue-white exterior and both contours are dashed.
Thus the blue-only color at the critical point gives the same distance bit
to both, and their opposite orientations count precisely one of them.
See BHPW (5.7)–(5.11), lines 1444–1492, and (5.18)–(5.21), lines 1555–1591.
The geometric annular completion and the independent cup-basis computation
are in `blueprint/spikes/S3-07-mm13-red-transport.md` (F 207–210, 1272–1302).
-/

@[expose] public section

namespace ExoticS4.Gl2.Tangle.MovieMove.R10.RedTransport

open R1Bordered

/-- The blue distance to either dashed sample is odd exactly in a blue-white cell. -/
def dashedPair (blueWhite : Bool) : List SurroundingLoop :=
  [⟨true, blueWhite⟩, ⟨false, blueWhite⟩]

theorem passive_count (blueWhite : Bool) :
    (dashedPair blueWhite).countP SurroundingLoop.contributes = 1 := by decide +revert

/-- The physical short edge still lies on the old active contour. -/
def withPair (completion : Completion) (blueWhite : Bool) : Completion :=
  { completion with surrounding := dashedPair blueWhite ++ completion.surrounding }

theorem zip_exponent (completion : Completion) (blueWhite : Bool) :
    (withPair completion blueWhite).zipExponent = completion.zipExponent + 1 := by
  cases h : (completion.edgeLoop.anticlockwise && completion.edgeLoop.contributes) <;>
    simp only [withPair, Completion.zipExponent, List.countP_append, passive_count, h,
      Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem unzip_exponent (completion : Completion) (blueWhite : Bool) :
    (withPair completion blueWhite).unzipExponent = completion.unzipExponent + 1 := by
  simp only [withPair, Completion.unzipExponent, List.countP_append, passive_count, Nat.add_comm]

/-- The factor of the recut on a cup after commuting all its blue births past
the two red cups. The factor is independent of the subset of dotted circles. -/
def cupSign (blueCircles : ℕ) : ℤ := (-1) ^ blueCircles

/-- Dots preserve the number of blue circles and cross the two coverings.
A Morse point changes the number by one and sees a single additional count. -/
theorem phase_factors (redDepth morseCount : ℕ) :
    cupSign (redDepth + 2) = cupSign redDepth ∧
    cupSign (morseCount + 1) = -cupSign morseCount := by
  simp only [cupSign, pow_add, neg_one_sq, mul_one, pow_one, mul_neg, and_self]

/-- Merge and split use the same sign ratio in the two cup bases. -/
theorem primitive_square (blueCircles : ℕ) (sign : ℤ) :
    (-sign) * cupSign (blueCircles + 1) = sign * cupSign blueCircles ∧
    (-sign) * cupSign blueCircles = sign * cupSign (blueCircles + 1) := by
  simp only [(phase_factors 0 blueCircles).2, neg_mul, mul_neg, neg_neg, and_self]

/-- In traversal order the empty-curl still, the two curl vertices, and the
two crossing vertices use these signed identities. -/
theorem vertex_signs :
    cupSign 2 = 1 ∧ (cupSign 3, cupSign 2) = (-1, 1) ∧
      (cupSign 2, cupSign 1) = (1, -1) := by decide

end ExoticS4.Gl2.Tangle.MovieMove.R10.RedTransport
