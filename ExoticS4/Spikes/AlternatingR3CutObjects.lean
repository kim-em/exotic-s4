module

public import ExoticS4.Spikes.AlternatingR3CutWebs
public import ExoticS4.Lib.Gl2.Tangle.Movie.Recut
public import Mathlib.GroupTheory.Perm.Support.Disjoint
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# The shaded web terms at the alternating R3 cuts

ETW (3-6), lines 1571–1584, F lines 1281–1283. Number the physical segments
on each sheet from its incoming collar. Their checkerboard orientation flips
at each crossing. The two smoothings differ by exchanging the two segment
tails on the sheet directed away from that crossing. Distinct crossing disks
have disjoint tails, including on strands shared by the disks.
-/

@[expose] public noncomputable section
namespace ExoticS4.Spikes.AlternatingCuts

open Gl2.Tangle

/-- The actual finite arc type in the unreduced drawing, shared by all its smoothings. -/
abbrev Arc (i : Fin 6) := ↥(pieces i).toFinset

/-- Follow an oriented resolution using the checkerboard direction on the
current segment. At an outgoing collar close the bookkeeping permutation
to its paired input; the web's cut removes exactly these artificial joints. -/
def successor (i : Fin 6) (p : Piece) : Piece :=
  if p.2 % 2 = 0 then (nextPiece i p).getD (p.1, 0)
  else
    let label := (word i p.1)[p.2 - 1]?.getD 0
    let other := ((List.finRange 3).find? (fun s => s != p.1 && (word i s).contains label)).getD 0
    (other, (word i other).idxOf label)

/-- Every segment occurs exactly once among the successors. On the three open
oriented paths the checkerboard agrees with the physical direction; on every
internal oriented circle it is reversed. -/
theorem successors (i : Fin 6) :
    ((pieces i).map (successor i)).Perm (pieces i) ∧
    ((seeds i).take 3).all (fun p => (walk i p [] 18).all fun q => q.2 % 2 == 0) = true ∧
    ((seeds i).drop 3).all (fun p => (walk i p [] 18).all fun q => q.2 % 2 == 1) = true := by
  fin_cases i <;> decide

/-- The shaded base successor on the actual finite segment type. -/
def arcNext (i : Fin 6) (p : Arc i) : Arc i :=
  ⟨successor i p, List.mem_toFinset.mpr ((successors i).1.mem_iff.mp
    (List.mem_map_of_mem (List.mem_toFinset.mp p.property)))⟩

theorem next_onto (i : Fin 6) : Function.Surjective (arcNext i) := by
  intro p
  obtain ⟨q, hq, eq⟩ := List.mem_map.mp
    ((successors i).1.mem_iff.mpr (List.mem_toFinset.mp p.property))
  exact ⟨⟨q, List.mem_toFinset.mpr hq⟩, Subtype.ext eq⟩

/-- The physical outgoing end of one sheet. -/
def outArc (i : Fin 6) (s : Fin 3) : Arc i :=
  ⟨(s, (word i s).length), by
    apply List.mem_toFinset.mpr
    apply List.mem_flatMap.mpr
    exact ⟨s, List.mem_finRange _, List.mem_map.mpr ⟨_, List.mem_range.mpr (by omega), rfl⟩⟩⟩

/-- The all-oriented web with the three actual cut heads. -/
def baseWeb (i : Fin 6) : Web (Fin 3) (Arc i) :=
  ⟨Equiv.ofBijective (arcNext i) ⟨Finite.injective_iff_surjective.mpr (next_onto i), next_onto i⟩,
    ⟨outArc i, fun _ _ he => congrArg (fun (p : Arc i) => p.val.1) he⟩⟩

/-- At this crossing exactly one sheet has odd incoming segment number.
Its two incident segments both start here in checkerboard orientation. -/
def tailPieces (i : Fin 6) (n : Nat) : Piece × Piece :=
  let s := ((List.finRange 3).find? (fun t =>
    (word i t).contains n && ((word i t).idxOf n % 2 == 1))).getD 0
  let k := (word i s).idxOf n
  ((s, k), (s, k + 1))

/-- Physical crossing names before recutting. -/
def names (i : Fin 6) := 0 :: fingerLabels i

/-- Every named crossing has its two distinct tails among the actual
pieces. Different crossing disks use disjoint pairs of such tails. -/
theorem distinct_tails (i : Fin 6) :
    (names i).all (fun n => (pieces i).contains (tailPieces i n).1 &&
      (pieces i).contains (tailPieces i n).2) = true ∧
    (names i).Pairwise (fun a b => [(tailPieces i a).1, (tailPieces i a).2,
      (tailPieces i b).1, (tailPieces i b).2].Nodup) := by
  fin_cases i <;> decide

/-- Both actual surgery tails as elements of the finite physical arc type. -/
def tails (i : Fin 6) (n : Nat) (h : n ∈ names i) : Arc i × Arc i :=
  let ok := List.all_eq_true.mp (distinct_tails i).1 n h
  have hm : (tailPieces i n).1 ∈ (pieces i).toFinset ∧
      (tailPieces i n).2 ∈ (pieces i).toFinset := by simpa using ok
  (⟨_, hm.1⟩, ⟨_, hm.2⟩)

/-- A named disk swaps precisely its two checkerboard tails. -/
def tailSwap (i : Fin 6) (n : Nat) : Equiv.Perm (Arc i) :=
  if h : n ∈ names i then Equiv.swap (tails i n h).1 (tails i n h).2 else 1

/-- Resolution at a named crossing in the actual arc permutation.
The oriented smoothing keeps the base successor; the other uses surgery. -/
def disk (i : Fin 6) (bits : Nat → Bool) (n : Nat) : Equiv.Perm (Arc i) :=
  if bits n = positive n then 1 else tailSwap i n

/-- Shaded web of every tensor vertex, keeping the displayed enumeration of disks. -/
def cutWeb (i : Fin 6) (order : List Nat) (bits : Nat → Bool) : Web (Fin 3) (Arc i) :=
  ⟨(order.map (disk i bits)).prod * (baseWeb i).next, (baseWeb i).out⟩

private theorem tail_commute (i : Fin 6) (a b : Nat)
    (different : [(tailPieces i a).1, (tailPieces i a).2,
      (tailPieces i b).1, (tailPieces i b).2].Nodup) :
    Commute (tailSwap i a) (tailSwap i b) := by
  unfold tailSwap
  split_ifs
  · apply Equiv.Perm.Disjoint.commute
    apply Equiv.Perm.disjoint_swap_swap
    exact List.Nodup.of_map Subtype.val different
  all_goals first | exact Commute.one_left _ | exact Commute.one_right _

/-- The two constructed shaded webs are equal at *every* resolution of every
one of the four intermediate cuts. This uses disjointness of the actual tails
even for crossing disks meeting a common physical sheet. -/
theorem recut_web (c : Fin 4) (bits : Nat → Bool) :
    cutWeb ⟨c.val + 1, by omega⟩ (outgoing c) bits =
      cutWeb ⟨c.val + 1, by omega⟩ (incoming c) bits := by
  let i : Fin 6 := ⟨c.val + 1, by omega⟩
  have hd : (outgoing c).Pairwise (fun a b => [(tailPieces i a).1, (tailPieces i a).2,
      (tailPieces i b).1, (tailPieces i b).2].Nodup) := by
    dsimp only [i]
    fin_cases c <;> decide
  have hc : ((outgoing c).map (disk i bits)).Pairwise Commute := by
    rw [List.pairwise_map]
    apply hd.imp
    intro a b h
    unfold disk
    split_ifs
    all_goals first | exact Commute.one_left _ | exact tail_commute i a b h
  have eq := ((same_crossings c).1.map (disk i bits)).prod_eq' hc
  change cutWeb i _ _ = cutWeb i _ _
  simp only [cutWeb, eq]

/-- Raw crossing shift at one leaf. At its oriented smoothing it is zero. -/
def leafShift (bits : Nat → Bool) (n : Nat) : ℤ :=
  (if bits n then 1 else 0) - (if positive n then 1 else 0)

/-- A vertex of the common segmented cube, with its actual shaded web and sum of raw shifts. -/
def cutObject {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type)
    (i : Fin 6) (order : List Nat) (bits : Nat → Bool) : FoamCat P k (Fin 3) :=
  ⟨Arc i, cutWeb i order bits, (order.map (leafShift bits)).sum⟩

/-- An actual WebRecut at each intermediate vertex of the common presentation.
Term identification with the separate tensor expressions of the five primitive
maps requires their local arc/cut dictionaries. -/
def termRecut {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] (c : Fin 4) (bits : Nat → Bool) :
    FoamCat.WebRecut (cutObject P k ⟨c.val + 1, by omega⟩ (outgoing c) bits)
      (cutObject P k ⟨c.val + 1, by omega⟩ (incoming c) bits) := .identify (by
  have shifts := ((same_crossings c).1.map (leafShift bits)).sum_eq
  simp only [cutObject, recut_web, shifts])

/-- Convert a Koszul parity to its scalar in the foam coefficient ring. -/
def phase {R : Type} [CommRing R] (bit : Bool) : R := if bit then -1 else 1

private theorem phase_mul {R : Type} [CommRing R] (a b : Bool) :
    (phase (a ^^ b) : R) = phase a * phase b := by cases a <;> cases b <;> simp [phase]

/-- Actual local saddle coefficient with the preceding tensor sign in this cut.
Both matrix indices refer to the same physical segments, before and after surgery. -/
def edgeEntry {R : Type} [CommRing R] (P : Gl2.Pigments R)
    (i : Fin 6) (order : List Nat) (bits : Nat → Bool) (n : Nat) (hn : n ∈ names i)
    (x y : Arc i → Bool) : R :=
  phase (edgeParity (fun j => positive j != bits j) n order) *
    (cutWeb i order bits).saddleMat P (tails i n hn).1 (tails i n hn).2 x y

/-- Conjugation by the vertex signs compares every entry of each actual signed
saddle on all four segmented cubes. This includes inadmissible and off-diagonal
states. The geometry and the two signed tensor orders enter independently. -/
theorem signed_saddles {R : Type} [CommRing R] (P : Gl2.Pigments R)
    (c : Fin 4) (e : Fin 7) (bits : Nat → Bool)
    (hn : e.val ∈ names ⟨c.val + 1, by omega⟩)
    (x y : Arc ⟨c.val + 1, by omega⟩ → Bool) :
    let odd j := positive j != bits j
    edgeEntry P _ (outgoing c) bits e hn x y *
        phase (koszul c (fun j => if j = e.val then !(odd j) else odd j)) =
      phase (koszul c odd) * edgeEntry P _ (incoming c) bits e hn x y := by
  dsimp only
  simp only [edgeEntry, recut_web]
  have h := congrArg (phase (R := R)) (koszul_edges c e (fun j => positive j != bits j))
  rw [phase_mul, phase_mul] at h
  linear_combination (norm := ring)
    ((cutWeb ⟨c.val + 1, by omega⟩ (incoming c) bits).saddleMat P
      (tails _ e hn).1 (tails _ e hn).2 x y) * h

end ExoticS4.Spikes.AlternatingCuts
