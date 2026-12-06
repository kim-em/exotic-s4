/-
Explicit Gaussian cancellation in the negative R3 cubes (paper F l.1272–1283).
-/
module
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeCancellation
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNegativePivots

/-!
# Negative R3 cancellation

Use the proved negative pivots and the indexed Gaussian API to reduce each
negative braid cube from nine to five summands. The differential is the actual
Schur complement. Comparing the two surviving complexes is separate work.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.ReidemeisterThree
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- `100` is not the negative circle vertex `101`. -/
theorem negativeFirstSource_ne_circle (leftWord : Bool) :
    vertex (P := P) (k := k) leftWord false true false false ≠ circleVertex leftWord false := by
  cases leftWord
  all_goals exact (show ((true, false), false) ≠ ((true, false), true) from by decide)

/-- The source of the incoming negative pivot in the expanded index family. -/
def negativeFirstSource (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord false).X.ι :=
  plainIndex leftWord false (vertex leftWord false true false false)
    (negativeFirstSource_ne_circle leftWord)

/-- The target is the cap summand of the negative circle vertex. -/
def negativeFirstTarget (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord false).X.ι :=
  splitCircleIndex leftWord false true

/-- The source object of the first expanded pivot is the original `100` object. -/
theorem negativeFirstSource_obj (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord false).X.X (negativeFirstSource leftWord) =
      (word leftWord false).complex.X.X (vertex leftWord false true false false) :=
  object_cast (deloopedVertex_plain leftWord false _ (negativeFirstSource_ne_circle leftWord)) PUnit.unit

/-- The target object of the first expanded pivot is the cap turnback shift. -/
theorem negativeFirstTarget_obj (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord false).X.X (negativeFirstTarget leftWord) =
      (⟨Fin 3, smoothing leftWord true, 2⟩ : FoamCat P k (Fin 3)).shiftBy (-1) :=
  object_cast (deloopedVertex_circle leftWord false) true

/-- The previously proved signed pivot, transported to the actual expanded objects. -/
def negativeFirstExpandedIso (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord false).X.X (negativeFirstSource leftWord) ≅
      (deloopedComplex leftWord false).X.X (negativeFirstTarget leftWord) :=
  eqToIso (negativeFirstSource_obj leftWord) ≪≫ negativeFirstPivotIso leftWord ≪≫
    (eqToIso (negativeFirstTarget_obj leftWord)).symm

/-- The invertible entry is the actual expanded differential, including its sign. -/
theorem negativeFirstExpanded_entry (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord false).d
      (negativeFirstSource leftWord) (negativeFirstTarget leftWord) =
      (negativeFirstExpandedIso leftWord).hom := by
  rw [delooped_d_apply]
  change (deloopVertexIso leftWord false (vertex leftWord false true false false)).inv
      (plainIndex leftWord false _ (negativeFirstSource_ne_circle leftWord)).2 PUnit.unit ≫
      (word leftWord false).complex.d (vertex leftWord false true false false)
        (circleVertex leftWord false) ≫
      (deloopVertexIso leftWord false (circleVertex leftWord false)).hom PUnit.unit
        (splitCircleIndex leftWord false true).2 = _
  rw [plainIndex_inv leftWord false _ (negativeFirstSource_ne_circle leftWord),
    splitCircleIndex_hom leftWord false true]
  simp only [negativeFirstExpandedIso, Iso.trans_hom, eqToIso.hom, Iso.symm_hom,
    eqToIso.inv, negativeFirstPivotIso, negativeFirstPivot, Category.assoc]
  rfl

/-- The first pivot joins distinct expanded indices. -/
theorem negativeFirstSource_ne_target (leftWord : Bool) :
    negativeFirstSource (P := P) (k := k) leftWord ≠ negativeFirstTarget leftWord :=
  fun h => negativeFirstSource_ne_circle leftWord (congrArg Sigma.fst h)

/-- The first negative source is in homological degree 1. -/
theorem negativeFirstSource_deg (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord false).deg (negativeFirstSource leftWord) = 1 :=
  resolution_deg leftWord false true false false

/-- Both circle summands are in homological degree 2. -/
theorem negativeFirstTarget_deg (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord false).deg (negativeFirstTarget leftWord) = 2 :=
  resolution_deg leftWord false true false true

/-- Cancel the first actual negative R3 pivot on either braid word. -/
def negativeFirstCancellation (leftWord : Bool) :
    Cx.SplitPivot (deloopedComplex (P := P) (k := k) leftWord false) :=
  Cx.entryPivot _ (negativeFirstSource leftWord) (negativeFirstTarget leftWord)
    (negativeFirstSource_ne_target leftWord)
    (by rw [negativeFirstTarget_deg, negativeFirstSource_deg]; omega)
    (negativeFirstExpandedIso leftWord) (negativeFirstExpanded_entry leftWord)

/-- The seven-summand negative cube after the first Gaussian elimination. -/
def negativeOnceReduced (leftWord : Bool) : Cx (FoamCat P k (Fin 3)) :=
  (negativeFirstCancellation leftWord).complex

/-- Explicit maps and both homotopies from each negative braid cube to its first reduction. -/
def negativeFirstEquiv (leftWord : Bool) :
    Cx.HEquiv (word (P := P) (k := k) leftWord false).complex (negativeOnceReduced leftWord) :=
  (Cx.HEquiv.ofIso (deloopIso leftWord false)).trans
    (negativeFirstCancellation leftWord).homotopyEquiv

/-- `111` is not the negative circle vertex `101`. -/
theorem negativeSecondTarget_ne_circle (leftWord : Bool) :
    vertex (P := P) (k := k) leftWord false true true true ≠ circleVertex leftWord false := by
  cases leftWord
  all_goals exact (show ((true, true), true) ≠ ((true, false), true) from by decide)

/-- The second negative pivot starts at the cup circle summand. -/
def negativeSecondSource (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord false).X.ι :=
  splitCircleIndex leftWord false false

/-- The second negative pivot ends at the ordinary `111` vertex. -/
def negativeSecondTarget (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord false).X.ι :=
  plainIndex leftWord false (vertex leftWord false true true true) (negativeSecondTarget_ne_circle leftWord)

/-- The source of the second pivot has the undotted cup shift. -/
theorem negativeSecondSource_obj (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord false).X.X (negativeSecondSource leftWord) =
      (⟨Fin 3, smoothing leftWord true, 2⟩ : FoamCat P k (Fin 3)).shiftBy 1 :=
  object_cast (deloopedVertex_circle leftWord false) false

/-- The target of the second pivot is the original `111` object. -/
theorem negativeSecondTarget_obj (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord false).X.X (negativeSecondTarget leftWord) =
      (word leftWord false).complex.X.X (vertex leftWord false true true true) :=
  object_cast (deloopedVertex_plain leftWord false _ (negativeSecondTarget_ne_circle leftWord)) PUnit.unit

/-- The second signed pivot, transported to the expanded objects. -/
def negativeSecondExpandedIso (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord false).X.X (negativeSecondSource leftWord) ≅
      (deloopedComplex leftWord false).X.X (negativeSecondTarget leftWord) :=
  eqToIso (negativeSecondSource_obj leftWord) ≪≫ negativeSecondPivotIso leftWord ≪≫
    (eqToIso (negativeSecondTarget_obj leftWord)).symm

/-- The second pivot is also an actual entry of the delooped differential. -/
theorem negativeSecondExpanded_entry (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord false).d
      (negativeSecondSource leftWord) (negativeSecondTarget leftWord) =
      (negativeSecondExpandedIso leftWord).hom := by
  rw [delooped_d_apply]
  change (deloopVertexIso leftWord false (circleVertex leftWord false)).inv
      (splitCircleIndex leftWord false false).2 PUnit.unit ≫
      (word leftWord false).complex.d (circleVertex leftWord false)
        (vertex leftWord false true true true) ≫
      (deloopVertexIso leftWord false (vertex leftWord false true true true)).hom PUnit.unit
        (plainIndex leftWord false _ (negativeSecondTarget_ne_circle leftWord)).2 = _
  rw [splitCircleIndex_inv leftWord false false,
    plainIndex_hom leftWord false _ (negativeSecondTarget_ne_circle leftWord)]
  simp only [negativeSecondExpandedIso, Iso.trans_hom, eqToIso.hom, Iso.symm_hom,
    eqToIso.inv, negativeSecondPivotIso, negativeSecondPivot, Category.assoc]
  rfl

/-- The second source is in homological degree 2. -/
theorem negativeSecondSource_deg (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord false).deg (negativeSecondSource leftWord) = 2 :=
  resolution_deg leftWord false true false true

/-- The second target is in homological degree 3. -/
theorem negativeSecondTarget_deg (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord false).deg (negativeSecondTarget leftWord) = 3 :=
  resolution_deg leftWord false true true true

private theorem ne_of_degree {A : Type*} [Category A] [Preadditive A]
    {K : Cx A} {i j : K.X.ι} {m n : ℤ}
    (hi : K.deg i = m) (hj : K.deg j = n) (hmn : m ≠ n) : i ≠ j :=
  fun h => hmn (hi.symm.trans ((congrArg K.deg h).trans hj))

/-- The second source is retained by the first cancellation. -/
theorem negativeSecondSource_survives (leftWord : Bool) :
    negativeSecondSource (P := P) (k := k) leftWord ≠ negativeFirstSource leftWord ∧
      negativeSecondSource (P := P) (k := k) leftWord ≠ negativeFirstTarget leftWord :=
  ⟨ne_of_degree (negativeSecondSource_deg leftWord) (negativeFirstSource_deg leftWord) (by decide),
    fun h => Bool.false_ne_true (splitCircleIndex_injective leftWord false h)⟩

/-- The second target is retained by the first cancellation. -/
theorem negativeSecondTarget_survives (leftWord : Bool) :
    negativeSecondTarget (P := P) (k := k) leftWord ≠ negativeFirstSource leftWord ∧
      negativeSecondTarget (P := P) (k := k) leftWord ≠ negativeFirstTarget leftWord :=
  ⟨ne_of_degree (negativeSecondTarget_deg leftWord) (negativeFirstSource_deg leftWord) (by decide),
    fun h => negativeSecondTarget_ne_circle leftWord (congrArg Sigma.fst h)⟩

/-- The second pivot source, as an actual surviving index of the first reduction. -/
def negativeReducedSource (leftWord : Bool) :
    (negativeOnceReduced (P := P) (k := k) leftWord).X.ι :=
  ⟨negativeSecondSource leftWord, negativeSecondSource_survives leftWord⟩

/-- The second pivot target, as an actual surviving index of the first reduction. -/
def negativeReducedTarget (leftWord : Bool) :
    (negativeOnceReduced (P := P) (k := k) leftWord).X.ι :=
  ⟨negativeSecondTarget leftWord, negativeSecondTarget_survives leftWord⟩

/-- The first source cannot map to the second target: their degrees differ by two. -/
theorem negativeFirst_secondTarget_zero (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord false).d
      (negativeFirstSource leftWord) (negativeSecondTarget leftWord) = 0 := by
  by_contra h
  have hd := (deloopedComplex leftWord false).d_deg _ _ h
  rw [negativeSecondTarget_deg, negativeFirstSource_deg] at hd
  omega

/-- The second actual pivot is unchanged by the first Schur correction. -/
theorem negativeReduced_entry (leftWord : Bool) :
    (negativeOnceReduced (P := P) (k := k) leftWord).d
      (negativeReducedSource leftWord) (negativeReducedTarget leftWord) =
      (negativeSecondExpandedIso leftWord).hom := by
  refine (Cx.entryPivot_d (deloopedComplex leftWord false)
    (negativeFirstSource leftWord) (negativeFirstTarget leftWord)
    (negativeFirstSource_ne_target leftWord)
    (by rw [negativeFirstTarget_deg, negativeFirstSource_deg]; omega)
    (negativeFirstExpandedIso leftWord) (negativeFirstExpanded_entry leftWord)
    (negativeReducedSource leftWord) (negativeReducedTarget leftWord)).trans ?_
  change (deloopedComplex leftWord false).d (negativeSecondSource leftWord)
      (negativeSecondTarget leftWord) -
      (deloopedComplex leftWord false).d (negativeSecondSource leftWord)
        (negativeFirstTarget leftWord) ≫ (negativeFirstExpandedIso leftWord).inv ≫
      (deloopedComplex leftWord false).d (negativeFirstSource leftWord)
        (negativeSecondTarget leftWord) = _
  rw [negativeFirst_secondTarget_zero, Limits.comp_zero, Limits.comp_zero, sub_zero]
  exact negativeSecondExpanded_entry leftWord

/-- The surviving second source retains homological degree 2. -/
theorem negativeReducedSource_deg (leftWord : Bool) :
    (negativeOnceReduced (P := P) (k := k) leftWord).deg (negativeReducedSource leftWord) = 2 :=
  negativeSecondSource_deg leftWord

/-- The surviving second target retains homological degree 3. -/
theorem negativeReducedTarget_deg (leftWord : Bool) :
    (negativeOnceReduced (P := P) (k := k) leftWord).deg (negativeReducedTarget leftWord) = 3 :=
  negativeSecondTarget_deg leftWord

/-- The surviving pivot still joins two different indices. -/
theorem negativeReducedSource_ne_target (leftWord : Bool) :
    negativeReducedSource (P := P) (k := k) leftWord ≠ negativeReducedTarget leftWord :=
  ne_of_degree (negativeReducedSource_deg leftWord) (negativeReducedTarget_deg leftWord) (by decide)

/-- Cancel the second actual negative pivot in the first reduced differential. -/
def negativeSecondCancellation (leftWord : Bool) :
    Cx.SplitPivot (negativeOnceReduced (P := P) (k := k) leftWord) :=
  Cx.entryPivot _ (negativeReducedSource leftWord) (negativeReducedTarget leftWord)
    (negativeReducedSource_ne_target leftWord)
    (by rw [negativeReducedTarget_deg, negativeReducedSource_deg]; omega)
    (negativeSecondExpandedIso leftWord) (negativeReduced_entry leftWord)

/-- The five surviving terms, with the actual twice-corrected differential. -/
def negativeReducedComplex (leftWord : Bool) : Cx (FoamCat P k (Fin 3)) :=
  (negativeSecondCancellation leftWord).complex

/-- Explicit Gaussian maps and both inverse homotopies from either negative
braid cube to its five-term reduction (F l.1272–1283). This does not yet compare
those two reduced complexes. -/
def negativeReductionEquiv (leftWord : Bool) :
    Cx.HEquiv (word (P := P) (k := k) leftWord false).complex (negativeReducedComplex leftWord) :=
  (negativeFirstEquiv leftWord).trans (negativeSecondCancellation leftWord).homotopyEquiv

/-- The first cancellation leaves seven terms. -/
theorem negativeOnceReduced_card (leftWord : Bool) :
    Fintype.card (negativeOnceReduced (P := P) (k := k) leftWord).X.ι = 7 :=
  (MatIndex.complement_card (deloopedComplex leftWord false).X
    (negativeFirstSource leftWord) (negativeFirstTarget leftWord)
    (negativeFirstSource_ne_target leftWord)).trans (by rw [delooped_card])

/-- The two actual cancellations leave five terms. -/
theorem negativeReducedComplex_card (leftWord : Bool) :
    Fintype.card (negativeReducedComplex (P := P) (k := k) leftWord).X.ι = 5 :=
  (MatIndex.complement_card (negativeOnceReduced leftWord).X
    (negativeReducedSource leftWord) (negativeReducedTarget leftWord)
    (negativeReducedSource_ne_target leftWord)).trans (by rw [negativeOnceReduced_card])

/-- The first reduced differential is the entrywise signed Schur complement. -/
theorem negativeOnceReduced_d (leftWord : Bool)
    (i j : (negativeOnceReduced (P := P) (k := k) leftWord).X.ι) :
    (negativeOnceReduced leftWord).d i j =
      (deloopedComplex leftWord false).d i.val j.val -
        (deloopedComplex leftWord false).d i.val (negativeFirstTarget leftWord) ≫
          (negativeFirstExpandedIso leftWord).inv ≫
            (deloopedComplex leftWord false).d (negativeFirstSource leftWord) j.val :=
  Cx.entryPivot_d _ _ _ (negativeFirstSource_ne_target leftWord)
    (by rw [negativeFirstTarget_deg, negativeFirstSource_deg]; omega)
    (negativeFirstExpandedIso leftWord) (negativeFirstExpanded_entry leftWord) i j

/-- The final reduced differential includes the second inverse-pivot correction. -/
theorem negativeReducedComplex_d (leftWord : Bool)
    (i j : (negativeReducedComplex (P := P) (k := k) leftWord).X.ι) :
    (negativeReducedComplex leftWord).d i j =
      (negativeOnceReduced leftWord).d i.val j.val -
        (negativeOnceReduced leftWord).d i.val (negativeReducedTarget leftWord) ≫
          (negativeSecondExpandedIso leftWord).inv ≫
            (negativeOnceReduced leftWord).d (negativeReducedSource leftWord) j.val :=
  Cx.entryPivot_d _ _ _ (negativeReducedSource_ne_target leftWord)
    (by rw [negativeReducedTarget_deg, negativeReducedSource_deg]; omega)
    (negativeSecondExpandedIso leftWord) (negativeReduced_entry leftWord) i j

end ExoticS4.Gl2.Tangle.ReidemeisterThree
