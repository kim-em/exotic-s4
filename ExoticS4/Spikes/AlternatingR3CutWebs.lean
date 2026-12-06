module

public import ExoticS4.Spikes.AlternatingR3Cuts

/-!
# The smoothed physical strands at all four tensor cuts of ETW (3-6)

ETW lines 1571–1584 and 1622–1626. Keep both tabs on each sheet at every
crossing before tensor-order changes. The two smoothings pair these tabs
differently. At the oriented vertex one can follow every piece explicitly.
-/

@[expose] public section
namespace ExoticS4.Spikes.AlternatingCuts

/-- Physical Gauss words in order on A, B and C, measured along their arrows. -/
def word (i : Fin 6) : Fin 3 → List Nat
  | 0 => (recorded i).1
  | 1 => fingerLabels i
  | 2 => (recorded i).2

/-- Physical sheet and the position of a strand piece along that sheet. -/
abbrev Piece := Fin 3 × Nat

/-- All strand pieces, including both end collars and each segment between crossings. -/
def pieces (i : Fin 6) : List Piece :=
  (List.finRange 3).flatMap fun s => (List.range ((word i s).length + 1)).map (s, ·)

/-- An oriented smoothing switches physical sheets and continues on the outgoing segment. -/
def nextPiece (i : Fin 6) (p : Piece) : Option Piece := do
  let n ← (word i p.1)[p.2]?
  let s ← (List.finRange 3).find? fun s => s != p.1 && (word i s).contains n
  return (s, (word i s).idxOf n + 1)

/-- The three incoming pieces followed by one chosen seed on each internal circle. -/
def seeds (i : Fin 6) : List Piece :=
  [(0, 0), (1, 0), (2, 0)] ++
    (![[(0, 1)], [(0, 1), (1, 1)], [(0, 1), (0, 3)], [(0, 1), (0, 3)],
      [(0, 1), (1, 3)], [(0, 1)]] : Fin 6 → List Piece) i

/-- Follow an oriented component until its end or first repeated piece.
Fuel 18 exceeds the total number of pieces in every still. -/
def walk (i : Fin 6) (p : Piece) (seen : List Piece) : Nat → List Piece
  | 0 => []
  | n + 1 => if seen.contains p then [] else
      p :: ((nextPiece i p).map (fun q => walk i q (p :: seen) n)).getD []

/-- End sheet of each open path, with the A, B, C sheet indexing. -/
def ends (i : Fin 6) : List (Fin 3) :=
  if i = 0 then [2, 0, 1] else if i = 5 then [1, 2, 0] else [0, 2, 1]

/-- The resolved open paths end on the stated outgoing pieces. The internal
paths return to their initial piece. Together they exhaust every segment once,
giving one circle at the two ends and two circles at each intermediate cut. -/
theorem oriented_paths (i : Fin 6) :
    let runs := (seeds i).map fun p => walk i p [] 18
    runs.flatten.Perm (pieces i) ∧ (pieces i).Nodup ∧
    (runs.take 3).map List.getLast? =
      (ends i).map (fun s => some (s, (word i s).length)) ∧
    ((seeds i).drop 3).all (fun p =>
      ((walk i p [] 18).getLast?.bind (nextPiece i)) == some p) = true := by
  fin_cases i <;> decide

/-- Tab on a physical sheet at a named crossing (or a fixed end if the
name is absent), with a bit for the outgoing side in physical orientation. -/
abbrev Tab := Option Nat × Fin 3 × Bool

/-- The oriented physical arcs between consecutive crossing tabs in one still. -/
def exterior (i : Fin 6) : Finset (Tab × Tab) :=
  ((List.finRange 3).flatMap fun s =>
    let labels := (word i s).map some
    ((none :: labels).zip (labels ++ [none])).map fun (a, b) =>
      ((a, s, true), (b, s, false))).toFinset

/-- Two pairings of the four tabs in a crossing disk. Oriented smoothing
pairs incoming to outgoing on the other sheet; the other smoothing pairs
the two incoming tabs and the two outgoing tabs separately. -/
def smoothing (n : Nat) (vertex : Bool) : Finset (Tab × Tab) :=
  let u : Fin 3 := if n ∈ [0, 1, 5, 6] then 0 else 2
  let l : Fin 3 := if n = 0 then 2 else 1
  let edge (a : Fin 3) (b : Bool) : Tab := (some n, a, b)
  if vertex = positive n then
    {(edge u false, edge l true), (edge l false, edge u true)}
  else {(edge u false, edge l false), (edge u true, edge l true)}

/-- Resolution tabs in the common exterior, with a separate local
smoothing for every crossing in the specified tensor presentation. -/
def resolved (i : Fin 6) (order : List Nat) (bits : Nat → Bool) : Finset (Tab × Tab) :=
  exterior i ∪ order.toFinset.biUnion (fun n => smoothing n (bits n))

/-- On all 32 or 128 vertices the two cuts have the same concrete exterior
and the same paired tabs. Changing a crossing uses the same two disk pairings
on its source and target. Comparison to the factorized FoamCat terms is separate. -/
theorem recut_tabs (i : Fin 4) (bits : Nat → Bool) :
    resolved ⟨i.val + 1, by omega⟩ (outgoing i) bits =
      resolved ⟨i.val + 1, by omega⟩ (incoming i) bits := by
  have h : (outgoing i).toFinset = (incoming i).toFinset := by
    ext n
    simpa only [List.mem_toFinset] using (same_crossings i).1.mem_iff (a := n)
  rw [resolved, resolved, h]

end ExoticS4.Spikes.AlternatingCuts
