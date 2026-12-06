module

public import ExoticS4.Lib.Movie.ExceptionalQuadrupleStills

/-!
# Signed crossing words of the MM10 reference

F l.599–601 and Bar-Natan Fig. 12, l.1285–1291 and 1313–1319.
Read the six actual pair crossings in each reference still using the axis
`x + 7/5*y`. Ordering those crossings gives two words of four R3 changes,
with explicit exchanges of disjoint crossings and matching end words.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ExceptionalQuadruple.ReferenceWord

/-- Each crossing is labelled by its pair of physical sheets in depth order. -/
def pair : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The increasing braid coordinate on the chosen reference diagram. -/
def axis (p : Plane) : ℝ := p.1 + (7 / 5) * p.2

/-- The six crossing positions read from the actual lifted still. -/
def crossingAxis (s t : ℝ) (a : Fin 6) : ℝ :=
  let (i, j) := pair a
  axis (heightSlopeSheet 2 1 s i (crossingSource 2 1 s t i j, t)).1.1

/-- At each still height, the named crossing is the only meeting of its
pair and its first coordinate gives the claimed reading of the axis. -/
theorem crossingAxis_iff (s t : ℝ) (a : Fin 6) (x y : ℝ) :
    let (i, j) := pair a
    (heightSlopeSheet 2 1 s i (x, t)).1.1 = (heightSlopeSheet 2 1 s j (y, t)).1.1 ↔
      x = crossingSource 2 1 s t i j ∧ y = crossingSource 2 1 s t j i := by
  have h : (pair a).1 ≠ (pair a).2 := by fin_cases a <;> decide
  exact stillCrossing_iff (by norm_num) 1 s t h x y

/-- The measured braid coordinate increases in the source direction on
all four strands, at every movie height. -/
theorem strictMono_axis_along (s t : ℝ) (i : Fin 4) :
    StrictMono (fun u => axis (heightSlopeSheet 2 1 s i (u, t)).1.1) := by
  intro x y h
  fin_cases i <;> norm_num [axis, heightSlopeSheet, sheet] <;> linarith

/-- The signed determinant uses the higher-depth tangent first and the
increasing source orientation on both strands. -/
def positiveSign : Fin 6 → Bool := ![false, false, false, true, true, false]

/-- The reference sign table is the sign of the actual oriented crossing
in every still. The second labelled sheet is over the first. -/
theorem positiveSign_iff {m : ℝ} (hm : 1 < m) (a : Fin 6) (r s t x y : ℝ) :
    positiveSign a = true ↔
      0 < planarDet (deriv (fun z => (heightSlopeSheet m r s (pair a).2 (z, t)).1.1) y)
        (deriv (fun z => (heightSlopeSheet m r s (pair a).1 (z, t)).1.1) x) := by
  rw [heightSlope_crossing_sign hm (pair a).2 (pair a).1]
  fin_cases a <;> norm_num [positiveSign, planarDet, direction, pair]

/-- Reflection of the first planar coordinate changes the sign while
retaining the over/under labels, as in the mirrored convention of F
l.1272–1276. -/
theorem mirroredPositiveSign_iff (a : Fin 6) :
    positiveSign a = false ↔
      0 < planarDet (-(direction 2 (pair a).2).1, (direction 2 (pair a).2).2)
        (-(direction 2 (pair a).1).1, (direction 2 (pair a).1).2) := by
  fin_cases a <;> norm_num [positiveSign, planarDet, direction, pair]

/-- Positive outer time, with the five regular stills in increasing movie
height. The entries are crossing labels in increasing braid coordinate. -/
def positiveOrder : Fin 5 → Fin 6 → Fin 6
  | 0 => ![5, 3, 2, 0, 1, 4]
  | 1 => ![5, 2, 1, 0, 3, 4]
  | 2 => ![1, 2, 0, 5, 3, 4]
  | 3 => ![1, 2, 0, 4, 3, 5]
  | 4 => ![1, 4, 0, 2, 3, 5]

/-- Negative outer time reverses the braid coordinate when the same gap
is numbered outwards in normalized movie height. -/
def order (positive : Bool) (stage : Fin 5) (n : Fin 6) : Fin 6 :=
  if positive then positiveOrder stage n else positiveOrder stage n.rev

/-- No crossing label is repeated or omitted in either reading. -/
theorem order_bijective (positive : Bool) (stage : Fin 5) :
    Function.Bijective (order positive stage) := by
  cases positive <;> fin_cases stage <;> decide

/-- The two sampled outer parameters of the reference comparison. -/
def time (positive : Bool) : ℝ := if positive then 1 else -1

/-- The claimed words are read by sorting the six actual crossing heights
in the ten reference stills. -/
theorem strictMono_crossingAxis (positive : Bool) (stage : Fin 5) :
    StrictMono (fun n => crossingAxis (time positive) (gapHeight 2 1 (time positive) stage)
      (order positive stage n)) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro n
  cases positive <;> fin_cases stage <;> fin_cases n <;>
    norm_num [time, gapHeight, positiveGapHeight, heightSlopeTriple, order, positiveOrder,
      Fin.rev, Fin.castSucc, Fin.succ, crossingAxis, axis, pair, heightSlopeSheet, sheet,
      crossingSource]

/-- The lateral coordinate complements the braid coordinate with positive
planar determinant. -/
def lateral (p : Plane) : ℝ := p.1 - p.2

/-- The inverse source parameter of each strand at a prescribed braid
coordinate `b`, in the reference still at `(s,t)`. -/
def sourceAtAxis (s t b : ℝ) : Fin 4 → ℝ
  | 0 => b
  | 1 => b / (7 / 5)
  | 2 => (b - (7 / 5) * t) / (1 + 7 / 5)
  | 3 => (b - (7 / 5) * (s - t)) / (1 + 2 * (7 / 5))

/-- Each cut intersects each actual strand once, at its displayed source
parameter. -/
theorem sourceAtAxis_iff (s t b x : ℝ) (i : Fin 4) :
    axis (heightSlopeSheet 2 1 s i (x, t)).1.1 = b ↔ x = sourceAtAxis s t b i := by
  fin_cases i <;> norm_num [axis, heightSlopeSheet, sheet, sourceAtAxis] <;>
    constructor <;> intro h <;> linarith

/-- Fix lateral endpoint order on the lower and upper braid cuts at all
reference scenes. This records the boundary strand labels in the signed
crossing readout. -/
def endpointOrder (upper : Bool) : Fin 4 → Fin 4 :=
  if upper then ![1, 3, 2, 0] else ![0, 2, 3, 1]

/-- Both cuts at `±16` lie beyond all six pair crossings in each still. -/
theorem crossingAxis_in_band (positive : Bool) (stage : Fin 5) (a : Fin 6) :
    |crossingAxis (time positive) (gapHeight 2 1 (time positive) stage) a| < 16 := by
  cases positive <;> fin_cases stage <;> fin_cases a <;>
    norm_num [time, gapHeight, positiveGapHeight, heightSlopeTriple, crossingAxis, axis, pair,
      heightSlopeSheet, sheet, crossingSource]

/-- The displayed endpoint labels are in increasing lateral order at the
specified cuts in both reference movies. -/
theorem strictMono_endpointOrder (positive upper : Bool) (stage : Fin 5) :
    let s := time positive
    let t := gapHeight 2 1 s stage
    let b := if upper then (16 : ℝ) else -16
    StrictMono (fun j =>
      let i := endpointOrder upper j
      lateral (heightSlopeSheet 2 1 s i (sourceAtAxis s t b i, t)).1.1) := by
  dsimp only
  rw [Fin.strictMono_iff_lt_succ]
  intro n
  cases positive <;> cases upper <;> fin_cases stage <;> fin_cases n <;>
    norm_num [time, gapHeight, positiveGapHeight, heightSlopeTriple, Fin.castSucc, Fin.succ,
      endpointOrder, lateral, heightSlopeSheet, sheet, sourceAtAxis]

/-- The ordered crossing labels of a regular scene. The depth and sign of
an entry are read from `pair` and `positiveSign`. -/
def word (positive : Bool) (stage : Fin 5) : List (Fin 6) := List.ofFn (order positive stage)

/-- Ignore just the sheet with this omission label. The remaining three
pair labels are the crossings in its local R3 chart, irrespective of order. -/
def tripleLabels : Fin 4 → List (Fin 6)
  | 0 => [3, 4, 5]
  | 1 => [1, 2, 5]
  | 2 => [0, 2, 4]
  | 3 => [0, 1, 3]

/-- The three entries of a triple are exactly the crossings whose physical
sheet labels both differ from the omission label. -/
theorem mem_tripleLabels (i : Fin 4) (a : Fin 6) :
    a ∈ tripleLabels i ↔ (pair a).1 ≠ i ∧ (pair a).2 ≠ i := by
  fin_cases i <;> fin_cases a <;> decide

/-- Adjacent entries can be exchanged when the two crossings share no strand. -/
def DisjointPairs (a b : Fin 6) : Prop :=
  (pair a).1 ≠ (pair b).1 ∧ (pair a).1 ≠ (pair b).2 ∧
    (pair a).2 ≠ (pair b).1 ∧ (pair a).2 ≠ (pair b).2

instance (a b : Fin 6) : Decidable (DisjointPairs a b) := inferInstanceAs
  (Decidable ((pair a).1 ≠ (pair b).1 ∧ (pair a).1 ≠ (pair b).2 ∧
    (pair a).2 ≠ (pair b).1 ∧ (pair a).2 ≠ (pair b).2))

/-- A certified edit of the signed crossing word. R3 reverses the three
labelled pair incidences. One adjacent sign agrees with the middle sign,
as required by the compatible three-crossing sign convention. -/
inductive Edit : Option (Fin 4) → List (Fin 6) → List (Fin 6) → Type
  | exchange (pre post : List (Fin 6)) (a b : Fin 6) (h : DisjointPairs a b) :
    Edit none (pre ++ a :: b :: post) (pre ++ b :: a :: post)
  | r3 (pre post : List (Fin 6)) (i : Fin 4) (a b c : Fin 6)
      (h : [a, b, c].Perm (tripleLabels i))
      (signs : positiveSign a = positiveSign b ∨ positiveSign b = positiveSign c) :
    Edit (some i) (pre ++ a :: b :: c :: post) (pre ++ c :: b :: a :: post)

/-- A finite sequence of checked edits retaining the labelled R3 order. -/
inductive Edits : List (Option (Fin 4)) → List (Fin 6) → List (Fin 6) → Type
  | nil (w : List (Fin 6)) : Edits [] w w
  | cons {e : Option (Fin 4)} {es : List (Option (Fin 4))} {a b c : List (Fin 6)} :
    Edit e a b → Edits es b c → Edits (e :: es) a c

/-- Append two edit sequences at their common still. -/
def Edits.append {es fs : List (Option (Fin 4))} {a b c : List (Fin 6)} :
    Edits es a b → Edits fs b c → Edits (es ++ fs) a c
  | .nil _, other => other
  | .cons edit rest, other => .cons edit (rest.append other)

/-- Physical height order along a side. The normalized gap numbering
reverses on the negative side. -/
def physicalStage (positive : Bool) (stage : Fin 5) : Fin 5 :=
  if positive then stage else stage.rev

/-- The exact labels of the R3 events and intervening disjoint exchanges
between consecutive regular stills. -/
def segmentLabels : Bool → Fin 4 → List (Option (Fin 4))
  | true, 0 => [none, some 3]
  | true, 1 => [some 1, none]
  | true, 2 => [some 0]
  | true, 3 => [some 2]
  | false, 0 => [some 2]
  | false, 1 => [some 0]
  | false, 2 => [none, some 1]
  | false, 3 => [some 3, none]

/-- Each of the eight event bands has the two actual regular stills as
its endpoints. Only crossings on disjoint strands are exchanged in the
extra edits. The R3 carries its actual omission label and signs. -/
def segmentEdits (positive : Bool) (stage : Fin 4) : Edits (segmentLabels positive stage)
    (word positive (physicalStage positive stage.castSucc))
    (word positive (physicalStage positive stage.succ)) :=
  match positive, stage with
  | true, 0 =>
    .cons (.exchange [5] [0, 1, 4] 3 2 (by decide)) <|
    .cons (.r3 [5, 2] [4] 3 3 0 1 (by decide) (by decide)) (.nil _)
  | true, 1 =>
    .cons (.r3 [] [0, 3, 4] 1 5 2 1 (by decide) (by decide)) <|
    .cons (.exchange [1, 2] [3, 4] 5 0 (by decide)) (.nil _)
  | true, 2 => .cons (.r3 [1, 2, 0] [] 0 5 3 4 (by decide) (by decide)) (.nil _)
  | true, 3 => .cons (.r3 [1] [3, 5] 2 2 0 4 (by decide) (by decide)) (.nil _)
  | false, 0 => .cons (.r3 [5, 3] [1] 2 2 0 4 (by decide) (by decide)) (.nil _)
  | false, 1 => .cons (.r3 [] [0, 2, 1] 0 5 3 4 (by decide) (by decide)) (.nil _)
  | false, 2 =>
    .cons (.exchange [4, 3] [2, 1] 5 0 (by decide)) <|
    .cons (.r3 [4, 3, 0] [] 1 5 2 1 (by decide) (by decide)) (.nil _)
  | false, 3 =>
    .cons (.r3 [4] [2, 5] 3 3 0 1 (by decide) (by decide)) <|
    .cons (.exchange [4, 1, 0] [5] 3 2 (by decide)) (.nil _)

/-- Four R3 edits on the positive side, with two exchanges of disjoint
crossings. -/
def positiveEdits : Edits [none, some 3, some 1, none, some 0, some 2]
    (word true 0) (word true 4) :=
  ((segmentEdits true 0).append (segmentEdits true 1)).append
    ((segmentEdits true 2).append (segmentEdits true 3))

/-- The negative side in physical height order, with the four R3 events
in reversed omission order and two exchanges of disjoint crossings. -/
def negativeEdits : Edits [some 2, some 0, none, some 1, some 3, none]
    (word false 4) (word false 0) :=
  ((segmentEdits false 0).append (segmentEdits false 1)).append
    ((segmentEdits false 2).append (segmentEdits false 3))

/-- The bottom reference words differ by an exchange of disjoint crossings. -/
def lowerExchange : Edit none (word true 0) (word false 4) :=
  .exchange [5, 3, 2, 0] [] 1 4 (by decide)

/-- The top reference words likewise differ by an exchange of disjoint crossings. -/
def upperExchange : Edit none (word false 0) (word true 4) :=
  .exchange [] [0, 2, 3, 5] 4 1 (by decide)

/-- The negative side including the bottom and top exchanges has exactly
the same signed crossing-word endpoints as `positiveEdits`. -/
def negativeEditsCommonEnds :
    Edits [none, some 2, some 0, none, some 1, some 3, none, none] (word true 0) (word true 4) :=
  .cons lowerExchange (negativeEdits.append (.cons upperExchange (.nil _)))

end ExoticS4.Movie.ExceptionalQuadruple.ReferenceWord
