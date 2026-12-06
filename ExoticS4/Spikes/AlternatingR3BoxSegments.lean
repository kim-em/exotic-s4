module

public import ExoticS4.Spikes.AlternatingR3BoxRead
public import ExoticS4.Spikes.AlternatingR3CutObjects

/-!
# Physical segment subdivisions in the ten factored diagrams of ETW (3-6)

ETW lines 1571–1584 and F lines 1272–1283. The factored arc labels are
the primitive arcs, two per spectator crossing and six terminal arcs.
A single list of subdivisions works on every smoothing of each endpoint.
The output segment of each sheet retains its final marked arc.
-/

@[expose] public section
namespace ExoticS4.Spikes.AlternatingCuts.Boxes

/-- For every physical segment, the nonempty sequence of factored arcs
traversed in its checkerboard direction. Rows follow A, B, C, then the
physical segment order along each sheet. The program is independent of
the crossing bits. -/
def subdivisions : Fin 5 → Bool → List (List Nat)
  | 0, false => [[8], [4], [5,11], [9,1], [6], [7,12], [10], [2], [3,0,13]]
  | 0, true => [[10], [6], [7,13], [11], [2], [3], [8], [9,14], [12], [4], [5], [0], [1,15]]
  | 1, false => [[12,0], [4], [5,15], [13], [10,1], [11], [6], [7,16], [14], [2], [3], [8], [9,17]]
  | 1, true => [[14], [0], [1], [6], [7,17], [15], [3], [2], [12], [13], [8],
      [9,18], [16], [4], [5], [10], [11,19]]
  | 2, false => [[17], [0], [2], [9,7], [10,20], [18], [15], [16], [6,3], [8],
      [11], [12,21], [19], [4,1], [5], [13], [14,22]]
  | 2, true => [[17], [3,0], [5], [9], [10,20], [18], [15], [16], [7,4], [8],
      [11], [12,21], [19], [1], [2], [13,6], [14,22]]
  | 3, false => [[14], [4], [5], [2], [3,17], [15], [12], [13], [1], [0], [6],
      [7,18], [16], [10], [11], [8], [9,19]]
  | 3, true => [[12], [2], [3,1,15], [13], [10], [11], [4,0], [5,16], [14], [8], [9], [6], [7,17]]
  | 4, false => [[10], [4], [5,13], [11], [8], [9], [0], [1,14], [12], [2], [3], [6], [7,15]]
  | 4, true => [[8], [2], [3,11], [9], [6], [7,0,12], [10,1], [4], [5,13]]

/-- The numbered arcs of the tensor of the primitive, the exterior
spectator cubes and the terminal strands, after the traced reglue and close. -/
noncomputable def factored (e : Fin 5) (side : Bool) (b : Nat → Bool) : Presentation :=
  let hole := primitive e side b
  let ns := spectators e
  let h := hole.arcs.length
  let m := 2 * ns.length
  let cuts := hole.out ++ (List.range (m + 6)).map (h + ·)
  let tensorNext := fun j =>
    if j < h then hole.next j else
      let t := j - h
      if t ≥ m then j else
        let n := ns[t / 2]?.getD 0
        if b n == positive n then j else h + 2 * (t / 2) + (1 - t % 2)
  ⟨List.range (h + m + 6), fun j => tensorNext (if cuts.contains j then
    cuts[(table e)[cuts.idxOf j]?.getD 0]?.getD 0 else j), (List.range 3).map (h + m + 3 + ·)⟩

/-- The checkerboard successor on the original segmented still, before
any subdivision. The only changing operation is the indicated crossing
surgery. Both possible targets belong to the other physical sheet. -/
def stillNext (i : Fin 6) (b : Nat → Bool) (p : Piece) : Piece :=
  let w := word i
  if p.2 = (w p.1).length then (p.1, 0) else
    let along := p.2 % 2 == 0
    let n := (w p.1)[if along then p.2 else p.2 - 1]?.getD 0
    let t := ((List.finRange 3).find? fun t => p.1 != t && (w t).contains n).getD 0
    (t, (w t).idxOf n + (along == (b n == positive n)).toNat)

/-- The subdivision table covers the full factored arc set exactly once
and carries all three marked cuts to the final arc of the outgoing piece. -/
theorem subdivision_cuts (e : Fin 5) (side : Bool) :
    let i := if side then e.succ else e.castSucc
    let rows := subdivisions e side
    let f := factored e side (fun _ => false)
    rows.length = (pieces i).length ∧ rows.all (!·.isEmpty) = true ∧
    rows.flatten.Perm f.arcs ∧ (List.finRange 3).map (fun s =>
      (rows[(pieces i).idxOf (s, (word i s).length)]?.getD []).getLast?.getD 0) = f.out := by
  fin_cases e <;> cases side <;> decide

/-- A successor is constant or depends on the smoothing of exactly one
named crossing. Equal branches are reduced to a constant. -/
inductive Step where
  /-- One fixed adjacent arc. -/
  | fixed (v : Nat)
  /-- The two possible destinations at a named crossing. -/
  | byBit (n a b : Nat)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

/-- Produce the reduced description of a two-way choice. -/
def select (n a b : Nat) : Step := if a = b then .fixed a else .byBit n a b

/-- Relabel the destinations of a symbolic successor. -/
def Step.rename (f : Nat → Nat) : Step → Step
  | .fixed v => .fixed (f v)
  | .byBit n a b => select n (f a) (f b)

/-- Read a symbolic successor at any assignment of the physical bits. -/
def Step.read (bits : Nat → Bool) : Step → Nat
  | .fixed v => v
  | .byBit n a b => if bits n then b else a

@[simp] theorem read_select (bits : Nat → Bool) (n a b : Nat) :
    (select n a b).read bits = if bits n then b else a := by
  by_cases h : a = b <;> simp [select, h, Step.read]

/-- The local bit that controls each arc of the nested primitive web.
The nine-arc table follows the three layers of the two stacks. -/
def localControl (e : Fin 5) (side : Bool) (j : Nat) : Nat :=
  let t := if e = 2 then ([2,2,1,0,0,2,1,1,0] : List Nat)[j]?.getD 0
    else if j = 0 || j = 3 then 1 else 0
  (localOrder e side)[t]?.getD 0

/-- The full two-way successor of an arc of the actual primitive table. -/
noncomputable def localStep (e : Fin 5) (side : Bool) (j : Nat) : Step :=
  select (localControl e side j) ((primitive e side (fun _ => false)).next j)
    ((primitive e side (fun _ => true)).next j)

set_option maxRecDepth 10000 in
/-- Each control formula reproduces the actual primitive successor
for every local bit assignment on every supported arc. -/
theorem localStep_reads (e : Fin 5) (side x y z : Bool) (j : Fin 9) :
    let b := localBits e x y z
    j.val ∈ (primitive e side b).arcs →
      (localStep e side j).read b = (primitive e side b).next j := by
  fin_cases e <;> cases side <;> decide +revert

private def restrictBits (e : Fin 5) (b : Nat → Bool) : Nat → Bool :=
  localBits e (b ((active e)[0]?.getD 0)) (b ((active e)[1]?.getD 0))
    (b ((active e)[2]?.getD 0))

private theorem primitive_restrictBits (e : Fin 5) (side : Bool) (b : Nat → Bool) :
    primitive e side (restrictBits e b) = primitive e side b := by
  fin_cases e <;> cases side <;> rfl

private theorem read_restrictBits (e : Fin 5) (side : Bool) (b : Nat → Bool) (j : Fin 9) :
    (localStep e side j).read (restrictBits e b) = (localStep e side j).read b := by
  fin_cases e <;> cases side <;> fin_cases j <;> rfl

/-- The symbolic successors agree with the primitive for arbitrary physical crossing bits. -/
theorem localStep_reads_bits (e : Fin 5) (side : Bool) (b : Nat → Bool) (j : Fin 9)
    (hj : j.val ∈ (primitive e side b).arcs) :
    (localStep e side j).read b = (primitive e side b).next j := by
  have h : j.val ∈ (primitive e side (restrictBits e b)).arcs →
      (localStep e side j).read (restrictBits e b) =
        (primitive e side (restrictBits e b)).next j :=
    localStep_reads e side (b ((active e)[0]?.getD 0)) (b ((active e)[1]?.getD 0))
      (b ((active e)[2]?.getD 0)) j
  simpa only [read_restrictBits, primitive_restrictBits] using h
    ((primitive_restrictBits e side b).symm ▸ hj)

/-- After tensoring the hole with its spectators, follow the incoming
port permutation at a cut and the original successor at an internal arc.
This is the product `tensor.next * θ.viaEmbedding tensor.out` of Web.reglue. -/
noncomputable def factoredStep (e : Fin 5) (side : Bool) (j : Nat) : Step :=
  let hole := primitive e side (fun _ => false)
  let h := hole.arcs.length
  let ns := spectators e
  let m := 2 * ns.length
  let cuts := hole.out ++ (List.range (m + 6)).map (h + ·)
  let a := if cuts.contains j then cuts[(table e)[cuts.idxOf j]?.getD 0]?.getD 0 else j
  if a < h then localStep e side a else
    let t := a - h
    if t ≥ m then .fixed a else
      let n := ns[t / 2]?.getD 0
      let swap := h + 2 * (t / 2) + (1 - t % 2)
      if positive n then select n swap a else select n a swap

private theorem primitive_arcs (e : Fin 5) (side : Bool) (b : Nat → Bool) :
    (primitive e side b).arcs = (primitive e side (fun _ => false)).arcs ∧
    (primitive e side b).out = (primitive e side (fun _ => false)).out ∧
    (primitive e side b).arcs = List.range (primitive e side b).arcs.length ∧
    (primitive e side b).arcs.length ≤ 9 := by
  fin_cases e <;> cases side <;>
    exact ⟨rfl, rfl, rfl, by
      first | exact (by decide : 2 ≤ 9) | exact (by decide : 4 ≤ 9) | exact le_rfl⟩

/-- Reading a symbolic factored successor gives the tensor-and-reglue successor. -/
theorem factoredStep_reads (e : Fin 5) (side : Bool) (j : Nat) (b : Nat → Bool) :
    (factoredStep e side j).read b = (factored e side b).next j := by
  have ⟨ha, ho, hr, hw⟩ := primitive_arcs e side b
  unfold factoredStep factored
  dsimp only
  rw [ha] at hr hw
  rw [ha, ho]
  generalize (primitive e side (fun _ => false)).arcs.length = h at hw hr ⊢
  generalize 2 * (spectators e).length = m
  generalize (primitive e side (fun _ => false)).out ++ (List.range (m + 6)).map (h + ·) = cuts
  generalize (if cuts.contains j then cuts[(table e)[cuts.idxOf j]?.getD 0]?.getD 0 else j) = a
  split
  · rename_i hlt
    exact localStep_reads_bits e side b ⟨a, hlt.trans_le hw⟩
      (by rw [ha, hr]; exact List.mem_range.mpr hlt)
  · split
    · rfl
    · cases positive ((spectators e)[(a - h) / 2]?.getD 0) <;>
        cases hb : b ((spectators e)[(a - h) / 2]?.getD 0) <;>
        simp [hb]

/-- Follow an original physical segment through its named crossing
and record both possibilities as physical segment indices. -/
def physicalStep (i : Fin 6) (p : Piece) : Step :=
  let w := word i p.1
  let n := w[if p.2 % 2 = 0 then p.2 else p.2 - 1]?.getD 0
  select n ((pieces i).idxOf (stillNext i (fun _ => false) p))
    ((pieces i).idxOf (stillNext i (fun _ => true) p))

/-- Reading a symbolic physical successor gives the successor traced in the still. -/
theorem physicalStep_reads (i : Fin 6) (p : Piece) (b : Nat → Bool) :
    (physicalStep i p).read b = (pieces i).idxOf (stillNext i b p) := by
  simp only [physicalStep, read_select, stillNext, beq_iff_eq]
  split <;> simp_all <;> split <;> simp_all

/-- Compare symbolic successors themselves across the entire table, so
every resolution is checked at once without enumerating assignments. -/
noncomputable def follows (e : Fin 5) (side : Bool) : Bool :=
  let i := if side then e.succ else e.castSucc
  let rows := subdivisions e side
  let first := fun j => (rows[j]?.getD []).head?.getD 0
  ((pieces i).zip rows).all fun (p, row) =>
    row.map (factoredStep e side) == row.tail.map Step.fixed ++ [(physicalStep i p).rename first]

set_option maxRecDepth 10000 in
/-- At every one of the ten endpoints the entire unreduced successor
program agrees, with the name and *both* branches of every physical crossing.
Internal subdivisions and all marked cuts are independent of every bit. -/
theorem all_subdivisions (e : Fin 5) (side : Bool) : follows e side = true := by
  fin_cases e <;> cases side <;> decide

private theorem read_rename (b : Nat → Bool) (f : Nat → Nat) (s : Step) :
    (s.rename f).read b = f (s.read b) := by
  cases s with
  | fixed => rfl
  | byBit n a c =>
    exact (read_select b n (f a) (f c)).trans (apply_ite f (b n = true) c a).symm

/-- On each row the factored endpoint first traverses every inserted arc in order,
then continues at the first arc of the next physical segment, for every resolution. -/
theorem subdivision_reads (e : Fin 5) (side : Bool) (b : Nat → Bool)
    (p : Piece) (row : List Nat)
    (hm : (p, row) ∈ (pieces (if side then e.succ else e.castSucc)).zip (subdivisions e side)) :
    let i := if side then e.succ else e.castSucc
    let nextRow := (subdivisions e side)[(pieces i).idxOf (stillNext i b p)]?.getD []
    row.map (factored e side b).next = row.tail ++ [nextRow.head?.getD 0] := by
  have h := List.all_eq_true.mp (all_subdivisions e side) (p, row) hm
  simpa only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
    Step.read.eq_1, factoredStep_reads, read_rename, physicalStep_reads,
    List.map_id_fun', id_eq] using
    congrArg (List.map (Step.read b)) (eq_of_beq h)

end ExoticS4.Spikes.AlternatingCuts.Boxes
