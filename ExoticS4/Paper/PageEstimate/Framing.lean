/-
Framing ledger for Figures 7–8 and X Section 11.5, lines 7289–7456.
-/
module

public import ExoticS4.Paper.PageEstimate.Braid
public import Mathlib.Tactic

/-! # Signed normal rotations, slopes, parity, and the Section 11.5 shift table -/

@[expose] public section

namespace ExoticS4.PageCalculation

/-- An angle in units of π and the orientation of its normal chart. The latter
reverses on descending joints. These are INPUTS read from the geometric movie. -/
structure NormalRotation where
  angle : ℤ
  orientation : ℤ
  deriving DecidableEq

def normalHalfTurns (trace : List NormalRotation) : ℤ :=
  (trace.map fun r => r.angle * r.orientation).sum

/-- A positive full framing twist contributes −1 to δ in the paper's convention.
Only even half-turn totals are used in the ledger. -/
def framingDelta (trace : List NormalRotation) : ℤ := -(normalHalfTurns trace / 2)

inductive Closure | lowerH | lowerI | middleHoop | upperH | upperI
  deriving DecidableEq, Fintype

/-- Figure 7 and X l.7317–7347. At an ascending joint the oriented normal plane
agrees with `(x, y)` (`orientation = 1`); at a descending joint it reverses
(`orientation = -1`). For `lowerI` the ascending adaptation turns by `+π` and the
descending return turns by `-π` in `(x, y)`, so both ends contribute `+1` in the
oriented normal plane; dropping the descent sign on `middleHoop` would lose its twist. -/
def closureTrace : Closure → List NormalRotation
  | .lowerH => []
  | .lowerI => [⟨1, 1⟩, ⟨-1, -1⟩]
  | .middleHoop => [⟨-1, 1⟩, ⟨1, -1⟩]
  | .upperH => []
  | .upperI => []

/-- The framing shifts, computed from signed normal rotations rather than entered
as the final shift-table values. Geometric correctness of the traces is not asserted. -/
theorem framing_table :
    (List.map (fun c => framingDelta (closureTrace c))
      [.lowerH, .lowerI, .middleHoop, .upperH, .upperI]) = [0, -1, 1, 0, 0] := by
  decide

theorem traces_integral : ∀ c, normalHalfTurns (closureTrace c) % 2 = 0 := by
  decide

inductive Piece | fullTurn | halfTurn
  deriving DecidableEq, Fintype

/-- Twice the projected angular displacement on the Q orbit base, X l.7205–7210. -/
def angularTwice (piece : Piece) (c : Chord) : ℤ :=
  match piece with
  | .fullTurn => (displacement c).1 - (displacement c).2
  | .halfTurn => (displacement c).1 - 2 * (displacement c).2

theorem angular_table :
    [angularTwice .fullTurn .I, angularTwice .fullTurn .H,
      angularTwice .halfTurn .I, angularTwice .halfTurn .H] = [1, 3, 0, 4] := by
  decide

/-- Coordinates (regular fiber, q-peripheral) → (longitude u, meridian μ) at
the full-turn filling: x′ = 2u + μ and q = −u, X l.7212–7214. -/
def fillingSlope (fiber q : ℤ) : ℤ × ℤ := (2 * fiber - q, fiber)

theorem filling_slope_table :
    [fillingSlope 0 1, fillingSlope 1 0, fillingSlope 1 (-1)] =
      [(-1, 0), (2, 1), (3, 1)] := by
  decide

/-- A q-peripheral has odd longitudinal parity regardless of vertical winding. -/
theorem q_longitude_odd (fiber : ℤ) : (fillingSlope fiber 1).1 % 2 = 1 := by
  change (2 * fiber - 1) % 2 = 1
  omega

/-- The choice at X l.7382–7389: include the q-peripheral precisely when
the original q-stack is even. Its combined longitudinal parity is always odd. -/
def useQ (qCount : ℕ) : Bool := qCount % 2 == 0

theorem chosen_core_odd (qCount : ℕ) :
    (qCount + if useQ qCount then 1 else 0) % 2 = 1 := by
  simp only [useQ, beq_iff_eq]
  split_ifs <;> omega

/-- `killed` is the paper's +∞: every summand retains an exceptional core. It is
not a numerical framing value. The vanishing theorem is an additional input. -/
inductive ReductionBound | finite (delta : ℤ) | killed
  deriving DecidableEq

def ReductionBound.add : ReductionBound → ReductionBound → ReductionBound
  | .finite a, .finite b => .finite (a + b)
  | _, _ => .killed

def ReductionBound.nonnegative : ReductionBound → Prop
  | .finite a => 0 ≤ a
  | .killed => True

instance (b : ReductionBound) : Decidable b.nonnegative := by
  cases b <;> unfold ReductionBound.nonnegative <;> infer_instance

inductive SwitchCase | atI | atH | atHWithHoop
  deriving DecidableEq, Fintype

/-- Lists of closures for the last-switch filtration, X l.7306–7310. -/
def closures : SwitchCase → List Closure
  | .atI => [.lowerI, .upperI]
  | .atH => [.lowerH, .upperH]
  | .atHWithHoop => [.lowerI, .middleHoop, .upperH]

/-- Q reductions are the geometric INPUT: UI is odd exceptional and UH has
bound zero in either piece (X l.7373–7444). Other closures use their framing. -/
def closureBound (_piece : Piece) (c : Closure) : ReductionBound :=
  match c with
  | .upperI => .killed
  | _ => .finite (framingDelta (closureTrace c))

/-- The shifted cone contributes +1 and the capped negative crossing contributes
−1. Both are kept explicit, although their sum is zero. -/
def switchBound (piece : Piece) (c : SwitchCase) : ReductionBound :=
  (closures c).foldl (fun b j => b.add (closureBound piece j)) (.finite (1 + -1))

theorem switch_table : ∀ p,
    [switchBound p .atI, switchBound p .atH, switchBound p .atHWithHoop] =
      [.killed, .finite 0, .finite 0] := by
  decide

theorem switches_nonnegative : ∀ p c, (switchBound p c).nonnegative := by
  decide

/-- A regression certificate for the sensitivity identified in X l.7192–7198:
an additional positive twist on LI would make the surviving hoop row negative. -/
theorem one_extra_twist_fails : 1 + (-1) + (-1 - 1) + 1 + (0 : ℤ) < 0 := by
  decide

end ExoticS4.PageCalculation
