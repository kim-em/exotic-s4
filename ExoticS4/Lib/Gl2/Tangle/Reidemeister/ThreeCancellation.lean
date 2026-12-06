/-
Explicit Gaussian cancellation in the positive R3 cubes (F l.1272–1283).
-/
module
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeSecondPivot
public import ExoticS4.Lib.Gl2.Tangle.CxCancel

/-!
# Positive R3 cancellation

Apply the actual signed pivot isomorphisms to the nine-summand delooped cubes.
All maps and homotopies come from the proved Gaussian formula. Comparing the
surviving complexes between the braid words remains a separate obligation.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.ReidemeisterThree
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- A noncircle vertex retains its original singleton. -/
theorem deloopedVertex_plain (leftWord positive : Bool)
    (i : (word (P := P) (k := k) leftWord positive).complex.X.ι)
    (h : i ≠ circleVertex leftWord positive) :
    deloopedVertex leftWord positive i =
      (Mat_.embedding (FoamCat P k (Fin 3))).obj ((word leftWord positive).complex.X.X i) :=
  ite_eq_right h

/-- An index of the delooped cube away from its exceptional vertex. -/
def plainIndex (leftWord positive : Bool)
    (i : (word (P := P) (k := k) leftWord positive).complex.X.ι)
    (h : i ≠ circleVertex leftWord positive) :
    (deloopedComplex (P := P) (k := k) leftWord positive).X.ι :=
  ⟨i, cast (congrArg Mat_.ι (deloopedVertex_plain leftWord positive i h)).symm PUnit.unit⟩

/-- The exceptional vertex is the two chosen turnback shifts. -/
theorem deloopedVertex_circle (leftWord positive : Bool) :
    deloopedVertex (P := P) (k := k) leftWord positive (circleVertex leftWord positive) =
      (⟨Fin 3, smoothing leftWord true, if positive then -2 else 2⟩ :
        FoamCat P k (Fin 3)).circlePair := ite_eq_left rfl

/-- An index of one of the two circle summands in the delooped cube. -/
def splitCircleIndex (leftWord positive b : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord positive).X.ι :=
  ⟨circleVertex leftWord positive,
    cast (congrArg Mat_.ι (deloopedVertex_circle leftWord positive)).symm b⟩

/-- `000` is not the positive circle vertex `010`. -/
theorem firstSource_ne_circle (leftWord : Bool) :
    vertex (P := P) (k := k) leftWord true false false false ≠ circleVertex leftWord true := by
  cases leftWord
  all_goals exact (show ((false, false), false) ≠ ((false, true), false) from by decide)

/-- The source of the first positive pivot in the expanded index family. -/
def positiveFirstSource (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord true).X.ι :=
  plainIndex leftWord true (vertex leftWord true false false false) (firstSource_ne_circle leftWord)

/-- The target is the cap summand of the positive circle vertex. -/
def positiveFirstTarget (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord true).X.ι :=
  splitCircleIndex leftWord true true

/-- Transporting a summand index along a matrix-family equality transports its object. -/
theorem object_cast {A : Type*} {M N : Mat_ A}
    (h : M = N) (j : N.ι) : M.X (cast (congrArg Mat_.ι h).symm j) = N.X j := by
  cases h
  rfl

private theorem comp_eqToHom_apply {A : Type*} [Category A] [Preadditive A]
    {M N Q : Mat_ A} (h : M = N) (f : Q ⟶ N) (i : Q.ι) (j : N.ι) :
    (f ≫ eqToHom h.symm) i (cast (congrArg Mat_.ι h).symm j) =
      f i j ≫ eqToHom (object_cast h j).symm := by
  cases h
  simp only [eqToHom_refl, Category.comp_id, cast_eq]

private theorem eqToHom_comp_apply {A : Type*} [Category A] [Preadditive A]
    {M N Q : Mat_ A} (h : M = N) (f : N ⟶ Q) (i : N.ι) (j : Q.ι) :
    (eqToHom h ≫ f) (cast (congrArg Mat_.ι h).symm i) j =
      eqToHom (object_cast h i) ≫ f i j := by
  cases h
  simp only [eqToHom_refl, Category.id_comp, cast_eq]

private theorem eqToHom_apply {A : Type*} [Category A] [Preadditive A]
    {M N : Mat_ A} (h : M = N) (j : N.ι) :
    (eqToHom h) (cast (congrArg Mat_.ι h).symm j) j = eqToHom (object_cast h j) := by
  cases h
  simp only [eqToHom_refl, cast_eq, Mat_.id_apply_self]

private theorem eqToHom_apply_rev {A : Type*} [Category A] [Preadditive A]
    {M N : Mat_ A} (h : M = N) (j : N.ι) :
    (eqToHom h.symm) j (cast (congrArg Mat_.ι h).symm j) =
      eqToHom (object_cast h j).symm := by
  cases h
  simp only [eqToHom_refl, cast_eq, Mat_.id_apply_self]

/-- The local inverse at an ordinary summand is its object-transport cylinder. -/
theorem plainIndex_inv (leftWord positive : Bool)
    (i : (word (P := P) (k := k) leftWord positive).complex.X.ι)
    (h : i ≠ circleVertex leftWord positive) :
    (deloopVertexIso leftWord positive i).inv (plainIndex leftWord positive i h).2 PUnit.unit =
      eqToHom (object_cast (deloopedVertex_plain leftWord positive i h) PUnit.unit) := by
  simp only [deloopVertexIso, dite_eq_right h]
  exact eqToHom_apply (deloopedVertex_plain leftWord positive i h) PUnit.unit

/-- The local projection at an ordinary summand is its object-transport cylinder. -/
theorem plainIndex_hom (leftWord positive : Bool)
    (i : (word (P := P) (k := k) leftWord positive).complex.X.ι)
    (h : i ≠ circleVertex leftWord positive) :
    (deloopVertexIso leftWord positive i).hom PUnit.unit (plainIndex leftWord positive i h).2 =
      eqToHom (object_cast (deloopedVertex_plain leftWord positive i h) PUnit.unit).symm := by
  simp only [deloopVertexIso, dite_eq_right h]
  exact eqToHom_apply_rev (deloopedVertex_plain leftWord positive i h) PUnit.unit

/-- The expanded circle projection is the named delooping component after object transport. -/
theorem splitCircleIndex_hom (leftWord positive b : Bool) :
    (deloopVertexIso (P := P) (k := k) leftWord positive (circleVertex leftWord positive)).hom
      PUnit.unit (splitCircleIndex leftWord positive b).2 =
      (circleVertexDelooping leftWord positive).hom PUnit.unit b ≫
        eqToHom (object_cast (deloopedVertex_circle leftWord positive) b).symm := by
  simp only [deloopVertexIso, dite_true, Iso.trans_hom, Functor.mapIso_hom,
    eqToIso.hom, eqToHom_refl]
  rw [(Mat_.embedding (FoamCat P k (Fin 3))).map_id
    ((word leftWord positive).complex.X.X (circleVertex leftWord positive)), Category.id_comp]
  exact comp_eqToHom_apply (deloopedVertex_circle leftWord positive)
    (circleVertexDelooping leftWord positive).hom PUnit.unit b

/-- The expanded circle inclusion is the inverse delooping component after object transport. -/
theorem splitCircleIndex_inv (leftWord positive b : Bool) :
    (deloopVertexIso (P := P) (k := k) leftWord positive (circleVertex leftWord positive)).inv
      (splitCircleIndex leftWord positive b).2 PUnit.unit =
      eqToHom (object_cast (deloopedVertex_circle leftWord positive) b) ≫
        (circleVertexDelooping leftWord positive).inv b PUnit.unit := by
  simp only [deloopVertexIso, dite_true, Iso.trans_inv, Functor.mapIso_inv,
    eqToIso.inv, eqToHom_refl]
  rw [(Mat_.embedding (FoamCat P k (Fin 3))).map_id
    ((word leftWord positive).complex.X.X (circleVertex leftWord positive)), Category.comp_id]
  exact eqToHom_comp_apply (deloopedVertex_circle leftWord positive)
    (circleVertexDelooping leftWord positive).inv b PUnit.unit

/-- The source object of the first expanded pivot is the original `000` object. -/
theorem positiveFirstSource_obj (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord true).X.X (positiveFirstSource leftWord) =
      (word leftWord true).complex.X.X (vertex leftWord true false false false) :=
  object_cast (deloopedVertex_plain leftWord true _ (firstSource_ne_circle leftWord)) PUnit.unit

/-- The target object of the first expanded pivot is the cap turnback shift. -/
theorem positiveFirstTarget_obj (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord true).X.X (positiveFirstTarget leftWord) =
      (⟨Fin 3, smoothing leftWord true, -2⟩ : FoamCat P k (Fin 3)).shiftBy (-1) :=
  object_cast (deloopedVertex_circle leftWord true) true

/-- The previously proved signed pivot, transported to the actual expanded objects. -/
def positiveFirstExpandedIso (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord true).X.X (positiveFirstSource leftWord) ≅
      (deloopedComplex leftWord true).X.X (positiveFirstTarget leftWord) :=
  eqToIso (positiveFirstSource_obj leftWord) ≪≫ positiveFirstPivotIso leftWord ≪≫
    (eqToIso (positiveFirstTarget_obj leftWord)).symm

/-- The invertible entry is the actual expanded differential, including its sign. -/
theorem positiveFirstExpanded_entry (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord true).d
      (positiveFirstSource leftWord) (positiveFirstTarget leftWord) =
      (positiveFirstExpandedIso leftWord).hom := by
  rw [delooped_d_apply]
  change (deloopVertexIso leftWord true (vertex leftWord true false false false)).inv
      (plainIndex leftWord true _ (firstSource_ne_circle leftWord)).2 PUnit.unit ≫
      (word leftWord true).complex.d (vertex leftWord true false false false)
        (circleVertex leftWord true) ≫
      (deloopVertexIso leftWord true (circleVertex leftWord true)).hom PUnit.unit
        (splitCircleIndex leftWord true true).2 = _
  rw [plainIndex_inv leftWord true _ (firstSource_ne_circle leftWord),
    splitCircleIndex_hom leftWord true true]
  simp only [positiveFirstExpandedIso, Iso.trans_hom, eqToIso.hom, Iso.symm_hom,
    eqToIso.inv, positiveFirstPivotIso, positiveFirstPivot, Category.assoc]
  rfl

/-- The first pivot joins distinct expanded indices. -/
theorem positiveFirstSource_ne_target (leftWord : Bool) :
    positiveFirstSource (P := P) (k := k) leftWord ≠ positiveFirstTarget leftWord :=
  fun h => firstSource_ne_circle leftWord (congrArg Sigma.fst h)

/-- The first positive source is in homological degree -3. -/
theorem positiveFirstSource_deg (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord true).deg (positiveFirstSource leftWord) = -3 :=
  resolution_deg leftWord true false false false

/-- Both circle summands are in homological degree -2. -/
theorem positiveFirstTarget_deg (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord true).deg (positiveFirstTarget leftWord) = -2 :=
  resolution_deg leftWord true false true false

/-- Cancel the first actual positive R3 pivot on either braid word. -/
def positiveFirstCancellation (leftWord : Bool) :
    Cx.SplitPivot (deloopedComplex (P := P) (k := k) leftWord true) :=
  Cx.entryPivot _ (positiveFirstSource leftWord) (positiveFirstTarget leftWord)
    (positiveFirstSource_ne_target leftWord)
    (by rw [positiveFirstTarget_deg, positiveFirstSource_deg]; omega)
    (positiveFirstExpandedIso leftWord) (positiveFirstExpanded_entry leftWord)

/-- The seven-summand positive cube after the first Gaussian elimination. -/
def positiveOnceReduced (leftWord : Bool) : Cx (FoamCat P k (Fin 3)) :=
  (positiveFirstCancellation leftWord).complex

/-- Explicit maps and both homotopies from each positive braid cube to its first reduction. -/
def positiveFirstEquiv (leftWord : Bool) :
    Cx.HEquiv (word (P := P) (k := k) leftWord true).complex (positiveOnceReduced leftWord) :=
  (Cx.HEquiv.ofIso (deloopIso leftWord true)).trans
    (positiveFirstCancellation leftWord).homotopyEquiv

/-- The two circle shifts are distinct summands of the expanded cube. -/
theorem splitCircleIndex_injective (leftWord positive : Bool) :
    Function.Injective (splitCircleIndex (P := P) (k := k) leftWord positive) :=
  fun _ _ h => (cast_inj _).mp (sigma_mk_injective h)

/-- `011` is not the positive circle vertex `010`. -/
theorem secondTarget_ne_circle (leftWord : Bool) :
    vertex (P := P) (k := k) leftWord true false true true ≠ circleVertex leftWord true := by
  cases leftWord
  all_goals exact (show ((false, true), true) ≠ ((false, true), false) from by decide)

/-- The second positive pivot starts at the cup circle summand. -/
def positiveSecondSource (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord true).X.ι :=
  splitCircleIndex leftWord true false

/-- The second positive pivot ends at the ordinary `011` vertex. -/
def positiveSecondTarget (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord true).X.ι :=
  plainIndex leftWord true (vertex leftWord true false true true) (secondTarget_ne_circle leftWord)

/-- The source of the second pivot has the undotted cup shift. -/
theorem positiveSecondSource_obj (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord true).X.X (positiveSecondSource leftWord) =
      (⟨Fin 3, smoothing leftWord true, -2⟩ : FoamCat P k (Fin 3)).shiftBy 1 :=
  object_cast (deloopedVertex_circle leftWord true) false

/-- The target of the second pivot is the original `011` object. -/
theorem positiveSecondTarget_obj (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord true).X.X (positiveSecondTarget leftWord) =
      (word leftWord true).complex.X.X (vertex leftWord true false true true) :=
  object_cast (deloopedVertex_plain leftWord true _ (secondTarget_ne_circle leftWord)) PUnit.unit

/-- The second signed pivot, transported to the expanded objects. -/
def positiveSecondExpandedIso (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord true).X.X (positiveSecondSource leftWord) ≅
      (deloopedComplex leftWord true).X.X (positiveSecondTarget leftWord) :=
  eqToIso (positiveSecondSource_obj leftWord) ≪≫ positiveSecondPivotIso leftWord ≪≫
    (eqToIso (positiveSecondTarget_obj leftWord)).symm

/-- The second pivot is also an actual entry of the delooped differential. -/
theorem positiveSecondExpanded_entry (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord true).d
      (positiveSecondSource leftWord) (positiveSecondTarget leftWord) =
      (positiveSecondExpandedIso leftWord).hom := by
  rw [delooped_d_apply]
  change (deloopVertexIso leftWord true (circleVertex leftWord true)).inv
      (splitCircleIndex leftWord true false).2 PUnit.unit ≫
      (word leftWord true).complex.d (circleVertex leftWord true)
        (vertex leftWord true false true true) ≫
      (deloopVertexIso leftWord true (vertex leftWord true false true true)).hom PUnit.unit
        (plainIndex leftWord true _ (secondTarget_ne_circle leftWord)).2 = _
  rw [splitCircleIndex_inv leftWord true false,
    plainIndex_hom leftWord true _ (secondTarget_ne_circle leftWord)]
  simp only [positiveSecondExpandedIso, Iso.trans_hom, eqToIso.hom, Iso.symm_hom,
    eqToIso.inv, positiveSecondPivotIso, positiveSecondPivot, Category.assoc]
  rfl

/-- The second source is in homological degree -2. -/
theorem positiveSecondSource_deg (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord true).deg (positiveSecondSource leftWord) = -2 :=
  resolution_deg leftWord true false true false

/-- The second target is in homological degree -1. -/
theorem positiveSecondTarget_deg (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord true).deg (positiveSecondTarget leftWord) = -1 :=
  resolution_deg leftWord true false true true

private theorem ne_of_degree {A : Type*} [Category A] [Preadditive A]
    {K : Cx A} {i j : K.X.ι} {m n : ℤ}
    (hi : K.deg i = m) (hj : K.deg j = n) (hmn : m ≠ n) : i ≠ j :=
  fun h => hmn (hi.symm.trans ((congrArg K.deg h).trans hj))

/-- The second source is retained by the first cancellation. -/
theorem positiveSecondSource_survives (leftWord : Bool) :
    positiveSecondSource (P := P) (k := k) leftWord ≠ positiveFirstSource leftWord ∧
      positiveSecondSource (P := P) (k := k) leftWord ≠ positiveFirstTarget leftWord :=
  ⟨ne_of_degree (positiveSecondSource_deg leftWord) (positiveFirstSource_deg leftWord) (by decide),
    fun h => Bool.false_ne_true (splitCircleIndex_injective leftWord true h)⟩

/-- The second target is retained by the first cancellation. -/
theorem positiveSecondTarget_survives (leftWord : Bool) :
    positiveSecondTarget (P := P) (k := k) leftWord ≠ positiveFirstSource leftWord ∧
      positiveSecondTarget (P := P) (k := k) leftWord ≠ positiveFirstTarget leftWord :=
  ⟨ne_of_degree (positiveSecondTarget_deg leftWord) (positiveFirstSource_deg leftWord) (by decide),
    fun h => secondTarget_ne_circle leftWord (congrArg Sigma.fst h)⟩

/-- The second pivot source, as an actual surviving index of the first reduction. -/
def positiveReducedSource (leftWord : Bool) :
    (positiveOnceReduced (P := P) (k := k) leftWord).X.ι :=
  ⟨positiveSecondSource leftWord, positiveSecondSource_survives leftWord⟩

/-- The second pivot target, as an actual surviving index of the first reduction. -/
def positiveReducedTarget (leftWord : Bool) :
    (positiveOnceReduced (P := P) (k := k) leftWord).X.ι :=
  ⟨positiveSecondTarget leftWord, positiveSecondTarget_survives leftWord⟩

/-- The first source cannot map to the second target: their degrees differ by two. -/
theorem positiveFirst_secondTarget_zero (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord true).d
      (positiveFirstSource leftWord) (positiveSecondTarget leftWord) = 0 := by
  by_contra h
  have hd := (deloopedComplex leftWord true).d_deg _ _ h
  rw [positiveSecondTarget_deg, positiveFirstSource_deg] at hd
  omega

/-- The second actual pivot is unchanged by the first Schur correction. -/
theorem positiveReduced_entry (leftWord : Bool) :
    (positiveOnceReduced (P := P) (k := k) leftWord).d
      (positiveReducedSource leftWord) (positiveReducedTarget leftWord) =
      (positiveSecondExpandedIso leftWord).hom := by
  refine (Cx.entryPivot_d (deloopedComplex leftWord true)
    (positiveFirstSource leftWord) (positiveFirstTarget leftWord)
    (positiveFirstSource_ne_target leftWord)
    (by rw [positiveFirstTarget_deg, positiveFirstSource_deg]; omega)
    (positiveFirstExpandedIso leftWord) (positiveFirstExpanded_entry leftWord)
    (positiveReducedSource leftWord) (positiveReducedTarget leftWord)).trans ?_
  change (deloopedComplex leftWord true).d (positiveSecondSource leftWord)
      (positiveSecondTarget leftWord) -
      (deloopedComplex leftWord true).d (positiveSecondSource leftWord)
        (positiveFirstTarget leftWord) ≫ (positiveFirstExpandedIso leftWord).inv ≫
      (deloopedComplex leftWord true).d (positiveFirstSource leftWord)
        (positiveSecondTarget leftWord) = _
  rw [positiveFirst_secondTarget_zero, Limits.comp_zero, Limits.comp_zero, sub_zero]
  exact positiveSecondExpanded_entry leftWord

/-- The surviving second source retains homological degree -2. -/
theorem positiveReducedSource_deg (leftWord : Bool) :
    (positiveOnceReduced (P := P) (k := k) leftWord).deg (positiveReducedSource leftWord) = -2 :=
  positiveSecondSource_deg leftWord

/-- The surviving second target retains homological degree -1. -/
theorem positiveReducedTarget_deg (leftWord : Bool) :
    (positiveOnceReduced (P := P) (k := k) leftWord).deg (positiveReducedTarget leftWord) = -1 :=
  positiveSecondTarget_deg leftWord

/-- The surviving pivot still joins two different indices. -/
theorem positiveReducedSource_ne_target (leftWord : Bool) :
    positiveReducedSource (P := P) (k := k) leftWord ≠ positiveReducedTarget leftWord :=
  ne_of_degree (positiveReducedSource_deg leftWord) (positiveReducedTarget_deg leftWord) (by decide)

/-- Cancel the second actual positive pivot in the first reduced differential. -/
def positiveSecondCancellation (leftWord : Bool) :
    Cx.SplitPivot (positiveOnceReduced (P := P) (k := k) leftWord) :=
  Cx.entryPivot _ (positiveReducedSource leftWord) (positiveReducedTarget leftWord)
    (positiveReducedSource_ne_target leftWord)
    (by rw [positiveReducedTarget_deg, positiveReducedSource_deg]; omega)
    (positiveSecondExpandedIso leftWord) (positiveReduced_entry leftWord)

/-- The five surviving terms, with the actual twice-corrected differential. -/
def positiveReducedComplex (leftWord : Bool) : Cx (FoamCat P k (Fin 3)) :=
  (positiveSecondCancellation leftWord).complex

/-- Explicit Gaussian maps and both inverse homotopies from either positive
braid cube to its five-term reduction (F l.1272–1283). This does not yet compare
those two reduced complexes. -/
def positiveReductionEquiv (leftWord : Bool) :
    Cx.HEquiv (word (P := P) (k := k) leftWord true).complex (positiveReducedComplex leftWord) :=
  (positiveFirstEquiv leftWord).trans (positiveSecondCancellation leftWord).homotopyEquiv

/-- The first cancellation leaves seven terms. -/
theorem positiveOnceReduced_card (leftWord : Bool) :
    Fintype.card (positiveOnceReduced (P := P) (k := k) leftWord).X.ι = 7 :=
  (MatIndex.complement_card (deloopedComplex leftWord true).X
    (positiveFirstSource leftWord) (positiveFirstTarget leftWord)
    (positiveFirstSource_ne_target leftWord)).trans (by rw [delooped_card])

/-- The two actual cancellations leave five terms. -/
theorem positiveReducedComplex_card (leftWord : Bool) :
    Fintype.card (positiveReducedComplex (P := P) (k := k) leftWord).X.ι = 5 :=
  (MatIndex.complement_card (positiveOnceReduced leftWord).X
    (positiveReducedSource leftWord) (positiveReducedTarget leftWord)
    (positiveReducedSource_ne_target leftWord)).trans (by rw [positiveOnceReduced_card])

/-- The first reduced differential is the entrywise signed Schur complement. -/
theorem positiveOnceReduced_d (leftWord : Bool)
    (i j : (positiveOnceReduced (P := P) (k := k) leftWord).X.ι) :
    (positiveOnceReduced leftWord).d i j =
      (deloopedComplex leftWord true).d i.val j.val -
        (deloopedComplex leftWord true).d i.val (positiveFirstTarget leftWord) ≫
          (positiveFirstExpandedIso leftWord).inv ≫
            (deloopedComplex leftWord true).d (positiveFirstSource leftWord) j.val :=
  Cx.entryPivot_d _ _ _ (positiveFirstSource_ne_target leftWord)
    (by rw [positiveFirstTarget_deg, positiveFirstSource_deg]; omega)
    (positiveFirstExpandedIso leftWord) (positiveFirstExpanded_entry leftWord) i j

/-- The final reduced differential includes the second inverse-pivot correction. -/
theorem positiveReducedComplex_d (leftWord : Bool)
    (i j : (positiveReducedComplex (P := P) (k := k) leftWord).X.ι) :
    (positiveReducedComplex leftWord).d i j =
      (positiveOnceReduced leftWord).d i.val j.val -
        (positiveOnceReduced leftWord).d i.val (positiveReducedTarget leftWord) ≫
          (positiveSecondExpandedIso leftWord).inv ≫
            (positiveOnceReduced leftWord).d (positiveReducedSource leftWord) j.val :=
  Cx.entryPivot_d _ _ _ (positiveReducedSource_ne_target leftWord)
    (by rw [positiveReducedTarget_deg, positiveReducedSource_deg]; omega)
    (positiveSecondExpandedIso leftWord) (positiveReduced_entry leftWord) i j

end ExoticS4.Gl2.Tangle.ReidemeisterThree
