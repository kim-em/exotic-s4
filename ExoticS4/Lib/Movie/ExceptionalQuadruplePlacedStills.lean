module

public import ExoticS4.Lib.Movie.ExceptionalQuadrupleWord
public import ExoticS4.Lib.Movie.FramedVocabulary

/-!
# Four-strand framed diagrams for the reference MM10

F lines 596–601 and 1272–1276, Bar-Natan Fig. 12. Stack six adjacent
crossings from the upper braid cut to the lower one. The crossing labels
are the pairs of physical sheets in the ten geometric stills. The
checkerboard labels below are the four physical *positions*, so an even
position is retained from the upper rectangle in a vertical composition.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ExceptionalQuadruple.ReferenceWord

open Gl2.Tangle

namespace Placed

/-- In a top-to-bottom stack the braid coordinate decreases. -/
def label (positive : Bool) (stage : Fin 5) (n : Fin 6) : Fin 6 :=
  order positive stage n.rev

/-- Physical sheet in column `c` after the first `n` crossings, starting
at the measured upper cut. Each crossing interchanges its two sheet labels. -/
def sheetIn (positive : Bool) (stage : Fin 5) (n : ℕ) (c : Fin 4) : Fin 4 :=
  match n with
  | 0 => endpointOrder true c
  | n + 1 =>
    if h : n < 6 then
      let p := pair (label positive stage ⟨n, h⟩)
      Equiv.swap p.1 p.2 (sheetIn positive stage n c)
    else sheetIn positive stage n c

/-- The left column of the two adjacent strands that cross in an actual
reference layer. -/
def site (positive : Bool) (stage : Fin 5) (n : Fin 6) : Fin 3 :=
  if (sheetIn positive stage n 0 = (pair (label positive stage n)).1 ∨
      sheetIn positive stage n 0 = (pair (label positive stage n)).2) then 0
  else if (sheetIn positive stage n 1 = (pair (label positive stage n)).1 ∨
      sheetIn positive stage n 1 = (pair (label positive stage n)).2) then 1
  else 2

/-- In all sixty layers the two specified physical sheets occupy the two
columns at the named site (in either order). -/
theorem site_correct (positive : Bool) (stage : Fin 5) (n : Fin 6) :
    let a := site positive stage n
    let p := pair (label positive stage n)
    let left := sheetIn positive stage n a.castSucc
    let right := sheetIn positive stage n a.succ
    (left = p.1 ∧ right = p.2) ∨ (left = p.2 ∧ right = p.1) := by
  decide +revert

/-- Both ends of one column use that column as their checkerboard label.
The boundary runs across the top from left to right, then back along the bottom. -/
def endOrder : (Fin 4 ⊕ Fin 4) ≃ Fin 8 where
  toFun := Sum.elim ![0, 6, 2, 4] ![7, 1, 5, 3]
  invFun := ![.inl 0, .inr 1, .inl 2, .inr 3, .inl 3, .inr 2, .inl 1, .inr 0]
  left_inv := by decide
  right_inv := by decide

/-- All four blue arrows point from the lower braid cut to the upper cut. -/
def boundary : DiagramBoundary (Fin 4) where
  count := 4
  order := endOrder
  out_even := by decide
  in_odd := by decide
  blueIn p := decide (4 ≤ (endOrder p).val)
  blue_balanced := by decide

/-- Physical component label at an endpoint of the checkerboard rectangle. -/
def endSheet (p : Fin 4 ⊕ Fin 4) : Fin 4 :=
  endpointOrder (decide ((endOrder p).val < 4)) (Sum.elim id id p)

/-- Retain the two even columns from the upper rectangle and the two odd
columns from the lower one. These are exactly the exterior outgoing ends. -/
def stackingBoundary : Fin 4 ↪ Fin 4 ⊕ Fin 4 :=
  ⟨fun j => if j.val % 2 = 0 then .inl j else .inr j, by decide⟩

variable {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type}

/-- Crossing smoothing with its checkerboard matching. -/
def smoothing (σ : Equiv.Perm (Fin 4)) : FoamCat P k (Fin 4) :=
  ⟨Fin 4, ⟨σ, Function.Embedding.refl _⟩, 0⟩

/-- The site and the sign specify one actual crossing on four checkerboard
strands. Its oriented smoothing connects the four columns straight through. -/
def crossing (a : Fin 3) (positive : Bool) : Diagram P k (Fin 4) :=
  let l := a.castSucc
  let r := a.succ
  let h : l ≠ r := ne_of_lt Fin.castSucc_lt_succ
  if positive then .positive (smoothing (Equiv.swap l r)) l r h
  else .negative (smoothing 1) l r h

/-- Vertical composition in the four-strand boundary. -/
def stack (upper lower : Diagram P k (Fin 4)) : Diagram P k (Fin 4) :=
  Gl2.Tangle.Diagram.compose (Equiv.sumComm _ _) stackingBoundary upper lower

/-- Stack the six measured crossing sites with their individual signs. -/
def sixLayers (sites : Fin 6 → Fin 3) (signs : Fin 6 → Bool) : Diagram P k (Fin 4) :=
  let layer (n : Fin 6) := crossing (P := P) (k := k) (sites n) (signs n)
  let upper := stack (stack (layer 0) (layer 1)) (layer 2)
  stack (stack (stack upper (layer 3)) (layer 4)) (layer 5)

/-- The presented six-crossing still in top-to-bottom leaf order. -/
def diagram (positive : Bool) (stage : Fin 5) : Diagram P k (Fin 4) :=
  sixLayers (site positive stage) (positiveSign ∘ label positive stage)

/-- After all six actual crossings the physical sheets attain the independently
computed lower endpoint ordering. -/
theorem sheetIn_lower (positive : Bool) (stage : Fin 5) (j : Fin 4) :
    sheetIn positive stage 6 j = endpointOrder false j := by decide +revert

/-- Every placed reference expression has exactly the six crossing leaves
read on the corresponding geometric still. -/
theorem crossing_count (positive : Bool) (stage : Fin 5) :
    (diagram (P := P) (k := k) positive stage).crossings = 6 := by
  cases positive <;> fin_cases stage <;> rfl

/-- Decorated reference still, indexed by the four physical components.
Depth of sheet `j` is `j`, so the larger sheet label passes over. -/
def framed (positive : Bool) (stage : Fin 5) (reference : Fin 4 → ℤ) :
    FramedDiagram P k boundary where
  diagram := diagram positive stage
  decoration :=
    { components := 4
      boundaryComponent := endSheet
      boundary_shape := by decide
      overComponent := fun x => (pair (label positive stage (x.cast (crossing_count ..)))).2
      underComponent := fun x => (pair (label positive stage (x.cast (crossing_count ..)))).1
      correction := reference }

/-- Each crossing of the placed expression carries its geometrically measured sign. -/
theorem crossing_sign (positive : Bool) (stage : Fin 5)
    (x : Fin (diagram (P := P) (k := k) positive stage).crossings) :
    ExoticS4.Movie.Diagram.crossingSign (diagram positive stage) x =
      if positiveSign (label positive stage (x.cast (crossing_count ..))) then
        CrossingSign.positive else CrossingSign.negative := by
  cases positive <;> fin_cases stage <;> fin_cases x <;> rfl

/-- Mixed crossings contribute zero to the writhe of every physical component. -/
theorem self_writhe (positive : Bool) (stage : Fin 5) (ref : Fin 4 → ℤ) (i : Fin 4) :
    (framed (P := P) (k := k) positive stage ref).decoration.selfWrithe i = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  exact DiagramDecoration.crossingContribution_of_mixed _ _ x
    ((show ∀ a : Fin 6, (pair a).2 ≠ (pair a).1 by decide) _)

/-- The physical components and their framing corrections extend across all reference cuts. -/
def transport (p q : Bool) (i j : Fin 5) (ref : Fin 4 → ℤ) :
    BlackboardTransport (framed (P := P) (k := k) p i ref) (framed q j ref) where
  component := Equiv.refl _
  boundary _ := rfl
  writhe a := (self_writhe q j ref a).trans (self_writhe p i ref a).symm
  correction _ := rfl


end Placed

end ExoticS4.Movie.ExceptionalQuadruple.ReferenceWord
