module

public import ExoticS4.Lib.Movie.ExceptionalQuadruplePlacedStills
public import ExoticS4.Lib.Gl2.Tangle.Movie.R3PlacedBlocks

/-!
# R3 disks in the four-strand MM10 reference

F lines 599–601 and 1272–1283, Bar-Natan Figure 12 and ETW Lemma 4.16
(lines 2137–2142). Read the ten six-crossing stills from top to bottom.
Retain the physical pair at every site, including across each disjoint
exchange. A disk on the right three columns uses a half-turn of the
three-strand checkerboard rectangle. This reverses both the order of its
three layers and the order of its columns.

The contexts below expose the active box in each band. Their cut diagrams
still require comparison cylinders to the layer-by-layer reference diagrams
before consecutive Gaussian maps can be composed.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.Movie.MM10

open ExoticS4.Movie.ExceptionalQuadruple ReferenceWord
open CategoryTheory MovieTool.R3Input MovieTool.R3Placement

/-- A four-strand crossing carries its left column and its physical pair label. -/
abbrev Layer := Fin 3 × Fin 6

/-- The six crossing leaves of the placed reference diagram in physical movie order. -/
def still (side : Bool) (stage : Fin 5) : List Layer :=
  let j := physicalStage side stage
  List.ofFn fun n => (Placed.site side j n, Placed.label side j n)

/-- Interchange two neighboring crossing layers. -/
def exchange (n : ℕ) (w : List Layer) : List Layer :=
  w.take n ++ ((w.drop n).take 2).reverse ++ w.drop (n + 2)

/-- The pre-event exchanges in the reference word, read from top to bottom. -/
def before (side : Bool) (step : Fin 4) : List Layer :=
  let w := still side step.castSucc
  match side, step with
  | true, 0 => exchange 3 w
  | false, 2 => exchange 2 w
  | _, _ => w

/-- The post-event cut before any exchange on the way to the sampled still. -/
def after (side : Bool) (step : Fin 4) : List Layer :=
  let w := still side step.succ
  match side, step with
  | true, 1 => exchange 2 w
  | false, 3 => exchange 1 w
  | _, _ => w

/-- Each exchange inside either movie and each exchange at the common ends
interchanges crossings on disjoint physical sheets. The site travels with the pair. -/
theorem exchanges :
    DisjointPairs 2 3 ∧ DisjointPairs 0 5 ∧ DisjointPairs 1 4 ∧
    ((still true 0).drop 3).take 2 = [(0, 2), (2, 3)] ∧
    ((still false 2).drop 2).take 2 = [(0, 0), (2, 5)] ∧
    ((still true 2).drop 2).take 2 = [(0, 5), (2, 0)] ∧
    ((still false 4).drop 1).take 2 = [(0, 3), (2, 2)] ∧
    (still true 0).take 2 = [(0, 4), (2, 1)] ∧
    (still false 4).drop 4 = [(0, 1), (2, 4)] := by decide

/-- The outer ends match by the lower and upper disjoint crossing exchanges of #568. -/
theorem common_ends :
    exchange 0 (still true 0) = still false 0 ∧
    exchange 4 (still false 4) = still true 4 := by decide

/-- Number of layers above the triple disk. -/
def offset : Fin 4 → ℕ := ![1, 3, 0, 2]

/-- The omitted physical sheet, in the two opposite orders fixed by the quadruple. -/
def omitted (side : Bool) : Fin 4 → Fin 4 :=
  if side then ![3, 1, 0, 2] else ![2, 0, 1, 3]

/-- At the reference parameters the omitted sheet is the unique triple track
strictly between the two physical cuts. These are the five-cut readings
used with the fixed-time triple-rank criterion of GM.3m (F lines 596–601). -/
theorem triple_in_band (side : Bool) (step i : Fin 4) :
    let s := time side
    heightSlopeTriple 2 1 s i ∈ Set.Ioo
      (gapHeight 2 1 s (physicalStage side step.castSucc))
      (gapHeight 2 1 s (physicalStage side step.succ)) ↔ i = omitted side step := by
  cases side <;> fin_cases step <;> fin_cases i <;>
    norm_num [time, physicalStage, gapHeight, positiveGapHeight, heightSlopeTriple,
      Set.mem_Ioo, omitted, Fin.rev]

/-- The right-hand box is turned by 180 degrees to match its checkerboard cuts. -/
def turned (side : Bool) : Fin 4 → Bool :=
  if side then ![true, false, false, true] else ![false, true, true, false]

/-- Whether the source is the 121 word in the local checkerboard chart. -/
def startsLeft : Fin 4 → Bool := ![true, false, true, false]

/-- Top-to-bottom signs on the 121 word. The opposite word reads them backwards. -/
def signs (i : Fin 4) : Bool × Bool × Bool :=
  if i = 1 then (false, false, false) else (true, i == 0, false)

/-- The layers outside the active triple in the actual four-strand still. -/
def above (side : Bool) (step : Fin 4) := (before side step).take (offset step)

/-- Lower exterior in top-to-bottom order. -/
def below (side : Bool) (step : Fin 4) := (before side step).drop (offset step + 3)

/-- Put the signed 121 or 212 primitive into its measured columns. -/
def placedWord (turn left : Bool) (s : Bool × Bool × Bool) : List (Fin 3 × Bool) :=
  let (p, q, r) := s
  let localWord : List (Fin 3 × Bool) :=
    if left then [(0, p), (1, q), (0, r)] else [(1, r), (0, q), (1, p)]
  if turn then localWord.reverse.map (fun (a, b) => (a.rev, b)) else localWord

/-- At every one of the eight R3 disks the measured columns and crossing
signs agree at both ends with the indicated primitive. The same three
physical pairs occur in reverse order, the fourth sheet is outside, and
every exterior crossing retains its site and physical label. -/
theorem band_reading (side : Bool) (step : Fin 4) :
    let a := ((before side step).drop (offset step)).take 3
    let b := ((after side step).drop (offset step)).take 3
    let readSign (x : Layer) := (x.1, positiveSign x.2)
    let i := omitted side step
    before side step = above side step ++ a ++ below side step ∧
    after side step = above side step ++ b ++ below side step ∧
    (a.map Prod.snd).Perm (tripleLabels i) ∧ b.map Prod.snd = (a.map Prod.snd).reverse ∧
    a.map readSign = placedWord (turned side step) (startsLeft step) (signs i) ∧
    b.map readSign = placedWord (turned side step) (!(startsLeft step)) (signs i) := by
  decide +revert

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}

/-- Reindex the active box and the straight spectator by the four outgoing
cuts. The three local labels in physical left-to-right order are 0,2,1.
In the turned box they are encountered in the opposite order. -/
def diskBoundary (turn : Bool) : Fin 4 ↪ Fin 3 ⊕ Unit :=
  ⟨if turn then ![.inr (), .inl 1, .inl 2, .inl 0]
    else ![.inl 0, .inl 2, .inl 1, .inr ()], by decide +revert⟩

/-- Crossing diagram read from a physical layer. -/
def layerDiagram (x : Layer) : Diagram P k (Fin 4) :=
  Placed.crossing x.1 (positiveSign x.2)

/-- A three-strand hole inside the four-strand cut. -/
abbrev Exterior (P : Pigments R) (k : Type) := DiagramContext P k (Fin 3) (Fin 4)

/-- Actual one-hole presentation obtained by placing the three-strand box
beside its straight spectator, then stacking the measured exterior crossings. -/
def exterior (side : Bool) (step : Fin 4) : DiagramContext P k (Fin 3) (Fin 4) :=
  let wire : FoamCat P k Unit := ⟨Unit, ⟨1, Function.Embedding.refl _⟩, 0⟩
  let disk : Exterior P k := .close (diskBoundary (turned side step)) (.left .hole (.flat wire))
  let top (x : Layer) (H : Exterior P k) : Exterior P k :=
    .close Placed.stackingBoundary (.reglue (Equiv.sumComm _ _) (.right (layerDiagram x) H))
  let bottom (H : Exterior P k) (x : Layer) : Exterior P k :=
    .close Placed.stackingBoundary (.reglue (Equiv.sumComm _ _) (.left H (layerDiagram x)))
  (below side step).foldl bottom ((above side step).foldr top disk)

/-- The uniform event occurs once on each side, on the same three physical sheets. -/
def uniformStep (side : Bool) : Fin 4 := if side then 1 else 2

/-- The two uniform events have opposite primitive directions in their respective cuts. -/
theorem uniform_reading (side : Bool) :
    omitted side (uniformStep side) = 1 ∧ startsLeft (uniformStep side) = !side ∧
    signs (omitted side (uniformStep side)) = (false, false, false) := by decide +revert

/-- Number of marked arcs before smoothing. Surgery changes the successor
permutation and preserves the underlying arc type. -/
def markedArcs {C : Type} : Diagram P k C → ℕ
  | .flat X | .positive X _ _ _ | .negative X _ _ _ => Fintype.card X.E
  | .tensor X Y => markedArcs X + markedArcs Y
  | .reglue _ X | .close _ X => markedArcs X

/-- A placed layer has four marks, including its spectator strands. -/
theorem still_marks (side : Bool) (j : Fin 5) :
    markedArcs (Placed.diagram (P := P) (k := k) side j) = 24 := by
  cases side <;> fin_cases j <;> rfl

/-- The triple disk has nine marks and a single uncut spectator.
The three exterior crossings have twelve further marks. Thus a recut
must account for two marks when identifying this cut with a measured still. -/
theorem disk_marks (side : Bool) (step : Fin 4) (left p q r : Bool) :
    let X := if left then leftSigned p q r else rightSigned p q r
    markedArcs ((exterior (P := P) (k := k) side step).plug X) = 22 := by
  cases side <;> fin_cases step <;> cases left <;> cases p <;> cases q <;> cases r <;> rfl

/-- The R3 cut at either end of a band cannot be the literal layer
presentation, independently of the signs or the choice of stage. -/
theorem disk_ne_still (side : Bool) (step : Fin 4) (left p q r : Bool) (j : Fin 5) :
    (exterior (P := P) (k := k) side step).plug
        (if left then leftSigned p q r else rightSigned p q r) ≠ Placed.diagram side j :=
  fun h => (by decide : (22 : ℕ) ≠ 24)
    ((disk_marks side step left p q r).symm.trans ((congrArg markedArcs h).trans (still_marks ..)))

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The actual six-crossing cut equivalence in 121-to-212 order.
Physical forward time uses its inverse on the positive side and its
forward map on the negative side, by `uniform_reading`. -/
def uniformEquiv (side : Bool) :
    let H := exterior (P := P) (k := k) side (uniformStep side)
    Cx.HEquiv (H.plug (leftSigned false false false)).complex
      (H.plug (rightSigned false false false)).complex :=
  (exterior side (uniformStep side)).mapHEquiv (braidEquiv false)

/-- In both time directions the placed uniform map has the product cylinder
on its all-oriented block at each matching choice of the three spectator
crossing resolutions. This computes the single event at its own cut. -/
theorem uniform_blocks_at_cut (side : Bool)
    (s : Spectators (exterior (P := P) (k := k) side (uniformStep side))) :
    let H := exterior (P := P) (k := k) side (uniformStep side)
    let l := vertex (X := leftSigned false false false) H (leftOriented false false false) s
    let r := vertex (X := rightSigned false false false) H (rightOriented false false false) s
    ProductBlock ((uniformEquiv side).hom.f l r) ∧ ProductBlock ((uniformEquiv side).inv.f r l) :=
  uniform_blocks false _ s

end ExoticS4.Gl2.Tangle.Movie.MM10
