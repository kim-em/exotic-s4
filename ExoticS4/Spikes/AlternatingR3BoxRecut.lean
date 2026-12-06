module

public import ExoticS4.Spikes.AlternatingR3BoxSegments

/-!
# Subdivision cylinders for the ten endpoint presentations of ETW (3-6)

ETW lines 1571–1584, F lines 1281–1283. Insert a passive arc before the
retained segment once for each additional label in its physical row. Each
insertion is the existing birth-saddle isomorphism in the foam category.
-/

@[expose] public noncomputable section
namespace ExoticS4.Spikes.AlternatingCuts.Boxes

open Gl2.Tangle FoamCat

variable {R k C : Type} [CommRing R] {P : Gl2.Pigments R}

/-- A web obtained from a fixed source by actual subdivisions, retaining
the original segments and a name for every current arc. -/
structure Stage (X : FoamCat P k C) where
  /-- The subdivided foam object. -/
  obj : FoamCat P k C
  /-- The arc of the current web retaining each original segment head. -/
  keep : X.E → obj.E
  /-- The factored arc name of each current segment. -/
  code : obj.E → Nat
  /-- The sequence of genuine finite recut cylinders. -/
  recut : WebRecut X obj

/-- Perform the listed insertions from left to right, assigning each
new arc its prescribed physical name. -/
def insertions {X : FoamCat P k C} (s : Stage X) : List (X.E × Nat) → Stage X
  | [] => s
  | (a,n) :: rest =>
      insertions ⟨s.obj.subdivide (s.keep a), fun x => some (s.keep x),
        fun x => x.elim n s.code, .then s.recut (.subdivide _ _)⟩ rest

/-- The still appearing on the indicated side of a named primitive. -/
def still (e : Fin 5) (side : Bool) : Fin 6 := if side then e.succ else e.castSucc

/-- The arc-number row for one actual physical segment. -/
def rowAt (e : Fin 5) (side : Bool) (p : Arc (still e side)) : List Nat :=
  (subdivisions e side)[(pieces (still e side)).idxOf p.val]?.getD []

/-- The physical segments in their A, B, C order as actual elements of the web. -/
def physicalArcs (i : Fin 6) : List (Arc i) :=
  (pieces i).attach.map fun p => ⟨p.val, List.mem_toFinset.mpr p.property⟩

/-- Construct the subdivision cylinder at a full resolution, retaining its
original raw quantum shift. The program depends on the physical placement
only and uses the same insertions for every assignment of its bits. -/
def vertexStage (e : Fin 5) (side : Bool) (b : Nat → Bool) :
    Stage (cutObject P k (still e side) (names (still e side)) b) :=
  let i := still e side
  let rows := rowAt e side
  let X := cutObject P k i (names i) b
  let start : Stage X := ⟨X, id, fun p => (rows p).getLast?.getD 0, .identity X⟩
  insertions start ((physicalArcs i).flatMap fun p => (rows p).dropLast.map (p, ·))

/-- The resulting cylinder has the actual segmented source and the expanded
target, in the original quantum degree. -/
theorem vertexStage_shift (e : Fin 5) (side : Bool) (b : Nat → Bool) :
    (vertexStage (P := P) (k := k) e side b).obj.shift =
      (cutObject P k (still e side) (names (still e side)) b).shift :=
  (vertexStage e side b).recut.shift_eq.symm

/-- Each subdivision cylinder retains the external mark on the named final arc
of the outgoing physical segment. -/
theorem vertexStage_marks (e : Fin 5) (side : Bool) (b : Nat → Bool) (s : Fin 3) :
    let expanded := vertexStage (P := P) (k := k) e side b
    expanded.code (expanded.obj.web.out s) = ((factored e side b).out[s.val]?).getD 0 := by
  fin_cases e <;> cases side <;> fin_cases s <;> rfl

end ExoticS4.Spikes.AlternatingCuts.Boxes
