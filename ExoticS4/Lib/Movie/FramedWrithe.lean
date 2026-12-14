/- Total writhe and the framed quantum shift (F l.1276–1282, 2238). -/
module

public import ExoticS4.Lib.Movie.FramedDiagram

/-!
# Total writhe of decorated diagrams

`FrameLedger.total` is the framing of one component, not the writhe of the
whole link. The global shift in F l.1276 uses all crossing signs, including
mixed crossings, plus every integer normal-framing correction. The existing
`Diagram.complex` already uses the framed crossing complexes at every leaf;
its additional normal-framing correction is not a second shift by diagram writhe.

These are algebraic formulas on supplied decorations. Identifying their mixed
crossing sum with twice the pairwise linking numbers, or their total with a
normal push-off intersection, requires geometric realization.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Gl2.Tangle

variable {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k : Type*} {C : Type}

namespace Diagram

/-- Sum of all crossing signs, including crossings between different components
(F l.1276–1279, 2238). Regluing and closure add no crossing leaves. -/
def totalWrithe (D : Gl2.Tangle.Diagram P k C) : ℤ :=
  ∑ x : Fin D.crossings, (crossingSign D x).value

end Diagram

namespace DiagramDecoration

variable {B : DiagramBoundary C} {D : Gl2.Tangle.Diagram P k C}

/-- Signed mixed-crossing sum. For a realized closed link this is twice the
sum of pairwise linking numbers (F l.1276–1279, 2238). -/
def mixedWrithe (d : DiagramDecoration B D) : ℤ :=
  ∑ x : Fin D.crossings, if d.overComponent x = d.underComponent x then 0
    else (Diagram.crossingSign D x).value

/-- Summing the component contributions counts a self-crossing once and a
mixed crossing zero times (F l.1276–1279). -/
theorem sum_crossingContribution (d : DiagramDecoration B D) (x : Fin D.crossings) :
    (∑ i, d.crossingContribution i x) =
      if d.overComponent x = d.underComponent x then (Diagram.crossingSign D x).value
      else 0 := by
  simp [crossingContribution, ite_and, eq_comm]

/-- All crossings split into self-crossings and mixed crossings
(F l.1276–1279, 2238). -/
theorem totalWrithe_eq_self_add_mixed (d : DiagramDecoration B D) :
    Diagram.totalWrithe D = (∑ i, d.selfWrithe i) + d.mixedWrithe := by
  simp only [Diagram.totalWrithe, selfWrithe, Finset.sum_comm,
    sum_crossingContribution, mixedWrithe, ← Finset.sum_add_distrib,
    ite_add_ite, add_zero, zero_add, ite_self]

end DiagramDecoration

namespace FramedDiagram

/-- Total framed writhe, with all mixed crossings and all integer framing
corrections (F l.1276–1279, 2238). For arcs the fixed collar references still apply. -/
def totalWrithe {B : DiagramBoundary C} (D : FramedDiagram P k B) : ℤ :=
  Diagram.totalWrithe D.diagram + ∑ i, D.decoration.correction i

/-- Exponent of F's additional `q` shift relative to the unframed normalization
(F l.1276). This is not the additional correction to an already framed complex. -/
def quantumShift {B : DiagramBoundary C} (D : FramedDiagram P k B) : ℤ :=
  -D.totalWrithe

/-- Component framing numbers alone omit the mixed-crossing sum
(F l.1276–1279, 2238). -/
theorem totalWrithe_eq_sum_framing_add_mixed {B : DiagramBoundary C}
    (D : FramedDiagram P k B) :
    D.totalWrithe = (∑ i, D.ledger.total i) + D.decoration.mixedWrithe := by
  simp [totalWrithe, D.decoration.totalWrithe_eq_self_add_mixed,
    ledger, FrameLedger.total, Finset.sum_add_distrib, add_right_comm]

end FramedDiagram

namespace HopfWritheRegression

/-- Empty boundary for the closed crossing-data regression (F l.1276–1279). -/
def boundary : DiagramBoundary Empty where
  count := 0
  order := Equiv.equivOfIsEmpty (Empty ⊕ Empty) (Fin 0)
  out_even c := nomatch c
  in_odd c := nomatch c
  blueIn := Sum.elim Empty.elim Empty.elim
  blue_balanced := rfl

/-- Close two positive crossing leaves with a supplied incoming-end permutation.
Only their crossing data are used below; no geometric realization is asserted. -/
def positivePair (θ : Equiv.Perm (Bool ⊕ Bool)) : Gl2.Tangle.Diagram P k Empty :=
  .close (Function.Embedding.ofIsEmpty) (.reglue θ
    (.tensor (.positive FoamCat.swapArcs false true Bool.false_ne_true)
      (.positive FoamCat.swapArcs false true Bool.false_ne_true)))

/-- The two mixed crossings and arbitrary component corrections of the positive
Hopf example in the referee check of F l.1276–1279. -/
def hopf (f₁ f₂ : ℤ) : FramedDiagram P k boundary where
  diagram := positivePair (Equiv.sumComm Bool Bool)
  decoration :=
    { components := 2
      boundaryComponent := Sum.elim Empty.elim Empty.elim
      boundary_shape := fun _ => Or.inl (fun p => nomatch p)
      overComponent := fun x => x
      underComponent := fun x => ⟨1 - x.val, by omega⟩
      correction := ![f₁, f₂] }

/-- Reconnecting the two components makes both positive crossings self-crossings,
as in the Hopf merge to the twice-framed unknot (F l.1276–1279).
This definition supplies the resulting crossing data, not an embedded saddle. -/
def merged : FramedDiagram P k boundary where
  diagram := positivePair (Equiv.swap (Sum.inl false) (Sum.inr false) *
    Equiv.sumComm Bool Bool)
  decoration :=
    { components := 1
      boundaryComponent := Sum.elim Empty.elim Empty.elim
      boundary_shape := fun _ => Or.inl (fun p => nomatch p)
      overComponent := fun _ => 0
      underComponent := fun _ => 0
      correction := fun _ => 0 }

/-- The Hopf example retains the mixed contribution +2 for all component
framings (F l.1276–1279, 2238). -/
theorem hopf_totalWrithe (f₁ f₂ : ℤ) :
    (hopf (P := P) (k := k) f₁ f₂).totalWrithe = f₁ + f₂ + 2 := by
  change (∑ x : Fin 2, (Diagram.crossingSign
    (positivePair (P := P) (k := k) (Equiv.sumComm Bool Bool)) x).value) +
      (∑ i : Fin 2, ![f₁, f₂] i) = f₁ + f₂ + 2
  simp [Fin.sum_univ_two, positivePair, Diagram.crossingSign, CrossingSign.value,
    Fin.addCases, Gl2.Tangle.Diagram.crossings, add_comm, add_assoc]

/-- The zero-correction Hopf crossing data have component framings zero,
although their total framed writhe is two (F l.1276–1279). -/
theorem hopf_componentFraming :
    (∑ i, (hopf (P := P) (k := k) 0 0).ledger.total i) = 0 := by
  change (∑ i : Fin 2, (∑ x : Fin 2,
    if x = i ∧ (⟨1 - x.val, by omega⟩ : Fin 2) = i then
      (Diagram.crossingSign (positivePair (P := P) (k := k)
        (Equiv.sumComm Bool Bool)) x).value else 0) + 0) = 0
  simp [Fin.sum_univ_two]

/-- Reconnection leaves the same total writhe two (F l.1276–1279). -/
theorem merged_totalWrithe : (merged (P := P) (k := k)).totalWrithe = 2 := by
  rfl

/-- After the merge, the same two crossings contribute to the single
component's framing (F l.1276–1279). -/
theorem merged_componentFraming :
    (∑ i, (merged (P := P) (k := k)).ledger.total i) = 2 := by
  rfl

/-- A saddle's raw degree +1 stays +1 with total-writhe shifts. Replacing
those shifts by component framing sums instead gives −1 (F l.1276–1280). -/
theorem merge_quantumDegree :
    1 + (merged (P := P) (k := k)).quantumShift -
      (hopf (P := P) (k := k) 0 0).quantumShift = 1 ∧
    1 - (∑ i, (merged (P := P) (k := k)).ledger.total i) +
      (∑ i, (hopf (P := P) (k := k) 0 0).ledger.total i) = -1 := by
  simp [FramedDiagram.quantumShift, hopf_totalWrithe, merged_totalWrithe,
    hopf_componentFraming, merged_componentFraming]

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The actual raw cube treats both positive leaves with the framed shifts,
even when their component incidence is mixed (F l.1281–1282). Stored shifts
are F's negative quantum exponents. No component decoration enters this cube. -/
theorem positivePair_quantum_shifts (θ : Equiv.Perm (Bool ⊕ Bool)) :
    let K := (positivePair (P := P) (k := k) θ).complex
    ((K.X.X (false, false)).shift, (K.X.X (false, true)).shift,
      (K.X.X (true, false)).shift, (K.X.X (true, true)).shift) =
        (-2, -1, -1, 0) := by
  rfl

end HopfWritheRegression

end ExoticS4.Movie
