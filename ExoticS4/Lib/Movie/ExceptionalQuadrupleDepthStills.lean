module

public import ExoticS4.Lib.Movie.ExceptionalQuadruplePlacedStills
public import ExoticS4.Lib.Movie.ExceptionalQuadrupleDepth

/-!
# The placed MM10 stills with every physical depth order

F lines 596–601 and 1272–1276. Use the increasing reference strand
orientations. The four depth levels of the lifted sheets determine the
over/under pair and sign at each actual crossing site in all ten stills.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ExceptionalQuadruple.Depth

open ReferenceWord ReferenceWord.Placed Gl2.Tangle

/-- Physical over-strand and under-strand, in that order. -/
def overUnder (d : Fin 4 → ℝ) (a : Fin 6) : Fin 4 × Fin 4 :=
  let p := pair a
  if d p.1 < d p.2 then (p.2, p.1) else p

theorem overUnder_depth {d : Fin 4 → ℝ} (hd : Function.Injective d) (a : Fin 6) :
    d (overUnder d a).2 < d (overUnder d a).1 := by
  have hpair : (pair a).1 ≠ (pair a).2 := (show ∀ i, (pair i).1 ≠ (pair i).2 by decide) a
  dsimp only [overUnder]
  split_ifs with h
  · exact h
  · exact lt_of_le_of_ne (le_of_not_gt h) (hd.ne hpair.symm)

/-- Measured sign for the increasing reference orientations. -/
def positive (d : Fin 4 → ℝ) (a : Fin 6) : Bool :=
  decide (0 < planarDet (direction 2 (overUnder d a).1) (direction 2 (overUnder d a).2))

theorem positive_iff (d : Fin 4 → ℝ) (a : Fin 6) {m : ℝ} (hm : 1 < m) (r s t x y : ℝ) :
    positive d a = true ↔ 0 < planarDet
      (deriv (fun z => (heightSlopeSheet m r s (overUnder d a).1 (z, t)).1.1) y)
      (deriv (fun z => (heightSlopeSheet m r s (overUnder d a).2 (z, t)).1.1) x) := by
  simp [positive, heightSlope_crossing_sign hm]

/-- Reading the original depth ordering recovers the earlier reference signs. -/
theorem positive_reference (a : Fin 6) :
    positive (fun i => (i.val : ℝ)) a = positiveSign a := by
  fin_cases a <;> norm_num [positive, overUnder, positiveSign, pair, planarDet, direction]

variable {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type}

private theorem layer_count (a : Fin 3) (b : Bool) :
    (crossing (P := P) (k := k) a b).crossings = 1 := by cases b <;> rfl

/-- The number of crossing leaves is independent of sites and signs. -/
theorem six_count (sites : Fin 6 → Fin 3) (signs : Fin 6 → Bool) :
    (sixLayers (P := P) (k := k) sites signs).crossings = 6 := by
  simp only [sixLayers, stack, Gl2.Tangle.Diagram.compose, Gl2.Tangle.Diagram.crossings, layer_count]

private def leafSigns (D : Gl2.Tangle.Diagram P k (Fin 4)) :=
  List.ofFn (Movie.Diagram.crossingSign D)

private theorem leafSigns_stack (A B : Gl2.Tangle.Diagram P k (Fin 4)) :
    leafSigns (stack A B) = leafSigns A ++ leafSigns B := by
  change List.ofFn (Fin.addCases (Movie.Diagram.crossingSign A) (Movie.Diagram.crossingSign B)) = _
  simp only [List.ofFn_add, Fin.addCases_right, leafSigns]
  congr 2
  funext i
  exact Fin.addCases_left i

private theorem leafSigns_crossing (a : Fin 3) (b : Bool) :
    leafSigns (crossing (P := P) (k := k) a b) =
      [if b then CrossingSign.positive else CrossingSign.negative] := by cases b <;> rfl

private theorem six_sign (sites : Fin 6 → Fin 3) (signs : Fin 6 → Bool) (n : Fin 6) :
    Movie.Diagram.crossingSign (sixLayers (P := P) (k := k) sites signs)
      (n.cast (six_count ..).symm) =
      if signs n then CrossingSign.positive else CrossingSign.negative := by
  let s (i : Fin 6) := if signs i then CrossingSign.positive else CrossingSign.negative
  have h : leafSigns (sixLayers (P := P) (k := k) sites signs) =
      [s 0, s 1, s 2, s 3, s 4, s 5] := by
    simp only [sixLayers, leafSigns_stack, leafSigns_crossing, List.cons_append, List.nil_append, s]
  have hh := congrArg (fun l : List CrossingSign => l[n.val]?) h
  have hn : n.val < (sixLayers (P := P) (k := k) sites signs).crossings :=
    (n.cast (six_count ..).symm).isLt
  simp only [leafSigns, List.getElem?_ofFn, dite_eq_left hn] at hh
  apply Option.some.inj
  exact hh.trans (by fin_cases n <;> rfl)

/-- Decorate all six measured sites of a single still with the actual depth
comparison, retaining the boundary and the physical component corrections. -/
def framedStill (d : Fin 4 → ℝ) (side : Bool) (stage : Fin 5) (ref : Fin 4 → ℤ) :
    FramedDiagram P k boundary where
  diagram := sixLayers (site side stage) (positive d ∘ label side stage)
  decoration :=
    { components := 4
      boundaryComponent := endSheet
      boundary_shape := by decide
      overComponent := fun x => (overUnder d (label side stage (x.cast (six_count ..)))).1
      underComponent := fun x => (overUnder d (label side stage (x.cast (six_count ..)))).2
      correction := ref }

/-- Every leaf of the placed diagram has the sign of its ordered physical
tangent determinant, at the site of that particular layer. -/
theorem framedStill_sign (d : Fin 4 → ℝ) (side : Bool) (stage : Fin 5)
    (ref : Fin 4 → ℤ) (n : Fin 6) :
    Movie.Diagram.crossingSign (framedStill (P := P) (k := k) d side stage ref).diagram
      (n.cast (six_count ..).symm) = if positive d (label side stage n) then
        CrossingSign.positive else CrossingSign.negative :=
  six_sign _ _ n

/-- Every actual over-component is strictly above the under-component,
including when the sorted omission labels have an arbitrary depth order. -/
theorem framedStill_over {d : Fin 4 → ℝ} (hd : Function.Injective d)
    (side : Bool) (stage : Fin 5) (ref : Fin 4 → ℤ)
    (x : Fin (framedStill (P := P) (k := k) d side stage ref).diagram.crossings) :
    d ((framedStill d side stage ref).decoration.underComponent x) <
      d ((framedStill d side stage ref).decoration.overComponent x) := overUnder_depth hd _

theorem framedStill_writhe {d : Fin 4 → ℝ} (hd : Function.Injective d)
    (side : Bool) (stage : Fin 5) (ref : Fin 4 → ℤ) (i : Fin 4) :
    (framedStill (P := P) (k := k) d side stage ref).decoration.selfWrithe i = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  apply DiagramDecoration.crossingContribution_of_mixed
  intro he
  exact (framedStill_over hd side stage ref x).ne (congrArg d he.symm)

/-- The same physical sheets and correction ledger persist between any two
reference cuts, for each of the possible depth orders. -/
def transport {d : Fin 4 → ℝ} (hd : Function.Injective d) (p q : Bool)
    (i j : Fin 5) (ref : Fin 4 → ℤ) :
    BlackboardTransport (framedStill (P := P) (k := k) d p i ref) (framedStill d q j ref) where
  component := Equiv.refl _
  boundary _ := rfl
  writhe a := (framedStill_writhe hd q j ref a).trans (framedStill_writhe hd p i ref a).symm
  correction _ := rfl

end ExoticS4.Movie.ExceptionalQuadruple.Depth
