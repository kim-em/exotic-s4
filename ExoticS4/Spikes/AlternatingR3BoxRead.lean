module

public import ExoticS4.Spikes.AlternatingR3Boxes

/-!
# Checking the physical and primitive disks before attaching their exteriors

ETW (3-6), lines 1571–1584. On each side and for every local resolution,
compare all directed boundary partners and count closed internal components.
The primitive calculation uses the successor tables of the two actual
bigon smoothings and the two actual grouped three-crossing words.
-/

@[expose] public section
namespace ExoticS4.Spikes.AlternatingCuts.Boxes

open Gl2.Tangle

/-- A finite successor presentation, with indexed output arcs as its cuts. -/
structure Presentation where
  /-- All physical arc names, with no repeated name. -/
  arcs : List Nat
  /-- Successor after the bookkeeping joints have closed the cuts. -/
  next : Nat → Nat
  /-- The physical outgoing arcs in boundary-label order. -/
  out : List Nat

/-- Travel along a component until a cut is reached. -/
def travel (p : Presentation) (a : Nat) : Nat → Nat
  | 0 => a
  | n + 1 => if p.out.contains a then a else travel p (p.next a) n

/-- The outgoing partner at each input and the number of closed internal
components. A closed orbit is counted only at its smallest arc label. -/
def reading (p : Presentation) : List Nat × Nat :=
  let n := p.arcs.length
  (p.out.map (fun b => p.out.idxOf (travel p (p.next b) n)),
    (p.arcs.filter fun a =>
      let orbit := (List.range n).map fun j => p.next^[j] a
      !(orbit.any p.out.contains) && orbit.all (a ≤ ·)).length)

/-- The portion of each physical Gauss word inside the event box. -/
def localWord (e : Fin 5) (side : Bool) (s : Fin 3) : List Nat :=
  (word (if side then e.succ else e.castSucc) s).filter (active e).contains

/-- Encode a piece by its sheet and its position in the disk. Each active
sheet meets at most two crossings, leaving at most three pieces per sheet. -/
def pieceCode (s : Fin 3) (j : Nat) := 3 * s.val + j

/-- Follow an actual physical piece to its next tab in checkerboard
orientation. An oriented smoothing continues on the other sheet across
the crossing; the other smoothing pairs the two like physical tab ends. -/
def physical (e : Fin 5) (side : Bool) (b : Nat → Bool) : Presentation :=
  let sh := sheets e
  let w := localWord e side
  let off := fun s => (exteriorWords e s).1.length
  let towards := fun s j => (off s + j) % 2 == 0
  let first := fun s => if towards s 0 then 0 else (w s).length
  let last := fun s => if towards s 0 then (w s).length else 0
  ⟨sh.flatMap (fun s => (List.range ((w s).length + 1)).map (pieceCode s)), fun a =>
    let s : Fin 3 := ⟨a / 3 % 3, Nat.mod_lt _ (by decide)⟩
    let j := a % 3
    if j = last s then pieceCode s (first s) else
      let along := towards s j
      let n := (w s)[if along then j else j - 1]?.getD 0
      let t := (sh.find? fun t => s != t && (w t).contains n).getD 0
      let oriented := b n == positive n
      pieceCode t ((w t).idxOf n + (along == oriented).toNat),
    sh.map (fun s => pieceCode s (last s))⟩

/-- Codes of the four primitive bigon arcs. -/
def bigonCode : Bool ⊕ Bool → Nat
  | .inl b => b.toNat
  | .inr b => 2 + b.toNat

/-- Four-arc successor of a primitive bigon. -/
def bigonNext (s t : Bool) : Nat → Nat
  | 0 => 2 + t.toNat
  | 1 => s.toNat
  | 2 => (!s).toNat
  | _ => 2 + (!t).toNat

/-- This table is the successor and boundary of the actual named bigon. -/
theorem bigon_actual (s t : Bool) (a : Bool ⊕ Bool) (b : Bool) :
    bigonCode ((Web.bigonResolution s t).next a) = bigonNext s t (bigonCode a) ∧
      bigonCode ((Web.bigonResolution s t).out b) = (if b then 3 else 1) := by
  rw [Web.bigonResolution_next, Web.bigonResolution_out]
  rcases a with (_ | _) <;> rename_i x <;> cases x <;> cases b <;> exact ⟨rfl, rfl⟩

/-- Number the nine arc segments of the grouped primitive by tensor factor. -/
def braidCode : ReidemeisterThree.Arcs → Nat
  | .inl (.inl s) => s.val
  | .inl (.inr s) => 3 + s.val
  | .inr s => 6 + s.val

/-- Inverse numbering for the named primitive on the nine supported labels. -/
def braidArc (a : Nat) : ReidemeisterThree.Arcs :=
  let s : Fin 3 := ⟨a % 3, Nat.mod_lt _ (by decide)⟩
  if a < 3 then .inl (.inl s) else if a < 6 then .inl (.inr s) else .inr s

/-- The primitive braid table uses its proven nine-arc successor. -/
noncomputable def braidNext (left i j l : Bool) (a : Nat) : Nat :=
  braidCode (ReidemeisterThree.successor left i j l (braidArc a))

/-- The table and external cuts are those of the actual double stack. -/
theorem braid_actual (left i j l : Bool) (a : ReidemeisterThree.Arcs) (c : Fin 3) :
    braidCode ((ReidemeisterThree.resolution left i j l).next a) =
      braidNext left i j l (braidCode a) ∧
    braidCode ((ReidemeisterThree.resolution left i j l).out c) =
      (if c = 2 then 8 else c.val) := by
  rw [ReidemeisterThree.resolution_next, ReidemeisterThree.resolution_out]
  have h : braidArc (braidCode a) = a := by
    rcases a with ((s | s) | s) <;> fin_cases s <;> rfl
  rw [braidNext, h]
  fin_cases c <;> exact ⟨rfl, rfl⟩

/-- One of the genuine local primitive resolution presentations. The order
of the middle braid reverses on its target. Both R2 crossing leaves keep
their positive-then-negative ordering. -/
noncomputable def primitive (e : Fin 5) (side : Bool) (b : Nat → Bool) : Presentation :=
  let ns := localOrder e side
  if e = 2 then
    let other := fun j => let n := ns[j]?.getD 0; b n != positive n
    ⟨List.range 9, braidNext (!side) (other 0) (other 1) (other 2), [0,1,8]⟩
  else if (decide (e.val < 2)) == side then
    let anti := e = 0 || e = 4
    let swapped := fun j => b (ns[j]?.getD 0) == anti
    ⟨List.range 4, bigonNext (swapped 0) (swapped 1), [1,3]⟩
  else ⟨[0,1], fun a => if a = 0 then 1 else 0, [0,1]⟩

/-- The three freely chosen actual cube bits in the source order of the
disk. The last bit is unused at either bigon. -/
def localBits (e : Fin 5) (x y z : Bool) (n : Nat) : Bool :=
  if (active e)[0]? = some n then x else if (active e)[1]? = some n then y else z

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
-- The finite check unfolds the grouped successor table at all eight resolutions.
/-- All boundary partners and internal circles agree between the physical
disk and its named primitive, using the same two port bijections on both
sides of each event. This includes every nonoriented local resolution. -/
theorem disk_dictionary (e : Fin 5) (side x y z : Bool) :
    let b := localBits e x y z
    let ph := reading (physical e side b)
    let pr := reading (primitive e side b)
    ph.1.map (fun j => (portLists e).2[j]?.getD 0) =
      (portLists e).1.map (fun i => pr.1[i]?.getD 0) ∧ ph.2 = pr.2 := by
  fin_cases e <;> decide +revert

end ExoticS4.Spikes.AlternatingCuts.Boxes
