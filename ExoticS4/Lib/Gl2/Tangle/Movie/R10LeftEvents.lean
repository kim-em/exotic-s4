module

public import ExoticS4.Lib.Gl2.Tangle.Movie.R1LeftCollar
public import ExoticS4.Lib.Gl2.Tangle.Movie.R10RightEvents

/-!
# The two-event comparison in the crossing-changed MM13 placement

The left and right R1 maps and bands are evaluated in the same exterior.
In the left reverse movie, the split and the undotted cap each contribute
a minus. These are calculated separately on the incoming blue slices
using BHPW (5.9), (5.11), lines 1462–1492. Compare ETW Lemma 4.18,
lines 2288–2320, and the mirror convention of F 1272–1283.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.MovieMove.R10.LeftEvents

open CategoryTheory FoamCat Web R1Bordered.LeftCollar
open RightEvents (merge splitCircle splitThrough ofSquare)

set_option backward.isDefEq.respectTransparency false

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)] {C : Type}

/-- Read the oriented dot sum on the left circle and left through core. -/
def cup (X : FoamCat P k C) (a : X.E) : X.shiftBy (-1) ⟶ X.circleObject :=
  morseSign .parallel false false (-3) • (dotSign (-3) • X.circleDotCup +
    dotSign (-8) • (dot X a ≫ X.circleCup))

theorem cup_eq (X : FoamCat P k C) (a : X.E) : cup X a = -insert X a := by
  simp only [cup, (event_signs .parallel).1, (event_signs .parallel).2.1,
    (event_signs .parallel).2.2.1, one_smul, neg_one_zsmul, insert, sub_eq_add_neg,
    neg_add_rev, neg_neg, add_comm]

/-- The independently signed R1 map is closed for the merging zip. -/
def insertion (X : FoamCat P k C) (a : X.E) :
    Cx.single (X.shiftBy (-1)) 0 ⟶ Cx.twoTerm (merge X a) 0 :=
  firstInclusion _ (cup X a) (by simp only [cup_eq, ← RightEvents.decoratedCup_eq,
    Preadditive.neg_comp, RightEvents.decoratedCup_merge, neg_zero])

/-- On the two resolutions of the left curl the forward band is outside
the incoming inner blue region. The target keeps the original order a,b. -/
def saddleDown (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    Cx.twoTerm (merge X a) 0 ⟶ (X.shiftBy 1).negCrossing h :=
  ofSquare _ _ (morseSign .parallel true false 0 • merge X b)
    (morseSign .zipped true false 0 • (X.shiftBy 1).saddle h) (by
      simpa only [(event_signs .parallel).2.2.2.2.1, (event_signs .zipped).2.2.2.2.1,
        one_smul] using (RightEvents.merge_square X h).symm)

omit [Invertible (2 : R)] in
private theorem edge_swap (W : Web C Bool) (a b : Bool) :
    W.saddleMat P a b = W.saddleMat P b a :=
  congrArg Matrix.diagonal (funext fun σ => by
    by_cases h : W.Adm σ ∧ σ a = σ b
    · exact congrArg₂ (· * ·) ((chi_pos h).trans (chi_pos (And.intro h.1 h.2.symm)).symm)
        (congrArg (fun b => (P.r b : R)) h.2)
    · have h' : ¬ (W.Adm σ ∧ σ b = σ a) := fun g => h ⟨g.1, g.2.symm⟩
      simp only [chi_neg h, chi_neg h', zero_mul])

/-- The reverse square with the left attached foot and the canonical
order of the crossing. Swapping the feet preserves the saddle matrix. -/
private theorem split_left (h : false ≠ true) :
    (twoArcs (P := P) (k := k)).saddle h ≫ splitThrough twoArcs h =
      splitCircle twoArcs true ≫ merge (twoArcs.shiftBy 1) false :=
  hom_ext (by
    simpa only [comp_val, saddle, splitThrough, homMk_val,
      edge_swap (P := P) twoArcs.web true false] using
      congrArg (fun f => f.val) (RightEvents.split_square (twoArcs (P := P) (k := k)) h.symm))

/-- After the band the critical point lies inside the blue region and at
even distance from the solid closing arc, on both incoming resolutions. -/
def saddleUp :
    (twoArcs (P := P) (k := k)).negCrossing Bool.false_ne_true ⟶
      Cx.twoTerm (merge (twoArcs.shiftBy 1) false) 0 :=
  ofSquare _ _ (morseSign .parallel true true 0 • splitCircle twoArcs true)
    (morseSign .zipped true true 0 • splitThrough twoArcs Bool.false_ne_true) (by
      simpa only [(event_signs .parallel).2.2.2.2.2, (event_signs .zipped).2.2.2.2.2,
        neg_one_zsmul, Preadditive.comp_neg, Preadditive.neg_comp, neg_inj] using
        split_left (P := P) (k := k) Bool.false_ne_true)

/-- On the left the cap sees the red disk above the previously born
circle. This sign is measured before multiplying it by the split sign. -/
def removal (X : FoamCat P k C) (a : X.E) :
    Cx.twoTerm (merge (X.shiftBy 1) a) 0 ⟶ Cx.single X 0 :=
  MM12.firstProjection _ (morseSign .parallel true false (-3) • cap X)

/-- Forward composite on the parallel resolution, before taking a pigment entry. -/
theorem down_entry_eq (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    ((insertion X a ≫ saddleDown X h).f () false) = down X b a :=
  calc
    _ = -down X a b := by
      change (∑ i : Bool, (insertion X a).f () i ≫ (saddleDown X h).f i false) = _
      simp only [Fintype.sum_bool, insertion, saddleDown, firstInclusion, ofSquare,
        RightEvents.squareEntries, cup_eq, (event_signs .parallel).2.2.2.2.1, one_smul,
        Limits.zero_comp, zero_add, merge, Preadditive.neg_comp, down]
    _ = _ := (down_exchange X a b).symm

/-- The two R1/band factorizations coincide on the entire downward crossing. -/
theorem downward :
    insertion (twoArcs (P := P) (k := k)) false ≫ saddleDown twoArcs Bool.false_ne_true =
      RightEvents.insertion twoArcs true ≫ RightEvents.saddleDown twoArcs Bool.false_ne_true :=
  (downCoefficient_injective (by
    simp only [down_entry_eq, downComparisonChain, firstInclusion, downComparison_eq]) :
    insertion (twoArcs (P := P) (k := k)) false ≫ saddleDown twoArcs Bool.false_ne_true =
      downComparisonChain twoArcs Bool.false_ne_true false).trans RightEvents.downward.symm

/-- The signs on the reverse split and the cap cancel on their unique
degree-zero component. -/
theorem up_entry_eq :
    ((saddleUp (P := P) (k := k) ≫ removal twoArcs false).f false ()) = 𝟙 twoArcs := by
  change (∑ i : Bool, saddleUp.f false i ≫ (removal (twoArcs (P := P) (k := k)) false).f i ()) = _
  simpa only [Fintype.sum_bool, saddleUp, removal, ofSquare, RightEvents.squareEntries,
    MM12.firstProjection, (event_signs .parallel).2.2.2.2.2, (event_signs .parallel).2.2.2.1,
    neg_one_zsmul, Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Limits.zero_comp,
    zero_add, splitCircle, Category.assoc, up] using up_eq (twoArcs (P := P) (k := k)) true

/-- Applying the upward detector gives equality on both crossing terms. -/
theorem upward :
    saddleUp (P := P) (k := k) ≫ removal twoArcs false =
      RightEvents.saddleUp twoArcs Bool.false_ne_true ≫ RightEvents.removal twoArcs true :=
  (upComparisonChain_of_coefficient _ (by
    simp only [up_entry_eq, id_val, proj_apply_self, chi_pos (twoArcs_adm id)])).trans
    RightEvents.upward.symm

/-- The same three independently counted left factors evaluate the
once-dotted sphere at the corrected crossing. -/
theorem dotted_sphere (X : FoamCat P k C) :
    (morseSign .parallel false false (-3) • (dotSign (-3) • X.circleDotCup)) ≫
      (morseSign .parallel true false (-3) • X.circleCap) = 𝟙 _ := by
  simp only [(event_signs .parallel).2.2.1, (event_signs .parallel).2.1,
    (event_signs .parallel).2.2.2.1, one_smul, neg_one_zsmul, Preadditive.neg_comp,
    Preadditive.comp_neg, neg_neg, circleDotCup_cap]

end ExoticS4.Gl2.Tangle.MovieMove.R10.LeftEvents
