/-
Common coordinates for the actual reduced R3 differentials (F l.1272–1283).
-/
module
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNormal
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNegativeCancellation

/-!
# Reduced R3 chain comparison

Retain the actual Gaussian differentials and identify their five surviving
indices with the common matching order. This does not select a map from the
admitted R3 scaffold.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.ReidemeisterThree
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- None of the common positive vertices bears the circle. -/
theorem normalVertex_ne_circle (leftWord : Bool) (i : Fin 5) :
    normalVertex (P := P) (k := k) leftWord i ≠ circleVertex leftWord true := by
  cases leftWord with
  | false => exact (normalBits_avoids false i).2.1
  | true => exact (normalBits_avoids true i).2.1

/-- The positive common order avoids all three eliminated cube vertices. -/
theorem normalVertex_avoids (leftWord : Bool) (i : Fin 5) :
    normalVertex (P := P) (k := k) leftWord i ≠ vertex leftWord true false false false ∧
    normalVertex (P := P) (k := k) leftWord i ≠ vertex leftWord true false true false ∧
    normalVertex (P := P) (k := k) leftWord i ≠ vertex leftWord true false true true := by
  cases leftWord with
  | false => exact normalBits_avoids false i
  | true => exact normalBits_avoids true i

/-- A common positive term as a genuine summand of the nine-term delooping. -/
def normalExpandedIndex (leftWord : Bool) (i : Fin 5) :
    (deloopedComplex (P := P) (k := k) leftWord true).X.ι :=
  plainIndex leftWord true (normalVertex leftWord i) (normalVertex_ne_circle leftWord i)

/-- The common terms avoid both actual positive Gaussian pivot pairs. -/
theorem normalExpandedIndex_survives (leftWord : Bool) (i : Fin 5) :
    normalExpandedIndex (P := P) (k := k) leftWord i ≠ positiveFirstSource leftWord ∧
    normalExpandedIndex (P := P) (k := k) leftWord i ≠ positiveFirstTarget leftWord ∧
    normalExpandedIndex (P := P) (k := k) leftWord i ≠ positiveSecondSource leftWord ∧
    normalExpandedIndex (P := P) (k := k) leftWord i ≠ positiveSecondTarget leftWord :=
  ⟨fun h => (normalVertex_avoids leftWord i).1 (congrArg Sigma.fst h),
    fun h => normalVertex_ne_circle leftWord i (congrArg Sigma.fst h),
    fun h => normalVertex_ne_circle leftWord i (congrArg Sigma.fst h),
    fun h => (normalVertex_avoids leftWord i).2.2 (congrArg Sigma.fst h)⟩

/-- The common positive order inside the actual twice-reduced complex. -/
def normalReducedIndex (leftWord : Bool) (i : Fin 5) :
    (positiveReducedComplex (P := P) (k := k) leftWord).X.ι :=
  let h := normalExpandedIndex_survives (P := P) (k := k) leftWord i
  ⟨⟨normalExpandedIndex leftWord i, h.1, h.2.1⟩,
    fun he => h.2.2.1 (congrArg Subtype.val he),
    fun he => h.2.2.2 (congrArg Subtype.val he)⟩

/-- The object at a retained positive term is its original cube object. -/
theorem normalReducedIndex_obj (leftWord : Bool) (i : Fin 5) :
    (positiveReducedComplex (P := P) (k := k) leftWord).X.X
      (normalReducedIndex leftWord i) =
      (word leftWord true).complex.X.X (normalVertex leftWord i) :=
  object_cast (deloopedVertex_plain leftWord true _ (normalVertex_ne_circle leftWord i)) PUnit.unit

/-- An actual cylinder to the retained term of the positive Gaussian reduction. -/
def normalReducedCylinder (leftWord : Bool) (i : Fin 5) :
    (⟨Fin 3, normalWeb i, normalDegree i⟩ : FoamCat P k (Fin 3)) ≅
      (positiveReducedComplex leftWord).X.X (normalReducedIndex leftWord i) :=
  normalVertexCylinder leftWord i ≪≫ (eqToIso (normalReducedIndex_obj leftWord i)).symm

/-- The retained positive terms have the common homological degrees. -/
theorem normalReducedIndex_deg (leftWord : Bool) (i : Fin 5) :
    (positiveReducedComplex (P := P) (k := k) leftWord).deg
      (normalReducedIndex leftWord i) = normalDegree i :=
  (resolution_deg leftWord true (normalBits leftWord i).1.1
    (normalBits leftWord i).1.2 (normalBits leftWord i).2).trans
      (normalBits_degree leftWord i)

/-- The common order has no repeated positive cube vertices. -/
theorem normalVertex_injective (leftWord : Bool) :
    Function.Injective (normalVertex (P := P) (k := k) leftWord) := by
  cases leftWord with
  | false => exact normalBits_injective false
  | true => exact normalBits_injective true

/-- The common order has no repeated indices of the actual positive reduction. -/
theorem normalReducedIndex_injective (leftWord : Bool) :
    Function.Injective (normalReducedIndex (P := P) (k := k) leftWord) :=
  fun _ _ h => normalVertex_injective leftWord
    (congrArg (fun p => p.val.val.1) h)

/-- All five terms of the actual positive reduction occur in the common order. -/
theorem normalReducedIndex_bijective (leftWord : Bool) :
    Function.Bijective (normalReducedIndex (P := P) (k := k) leftWord) := by
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨normalReducedIndex_injective leftWord,
      (Fintype.card_fin 5).trans (positiveReducedComplex_card leftWord).symm⟩

/-- Complementary common vertices avoid all three eliminated negative vertices. -/
theorem negativeNormalBits_avoids (leftWord : Bool) (i : Fin 5) :
    let b := normalBits leftWord i
    ((!b.1.1, !b.1.2), !b.2) ≠ ((true, false), false) ∧
    ((!b.1.1, !b.1.2), !b.2) ≠ ((true, false), true) ∧
    ((!b.1.1, !b.1.2), !b.2) ≠ ((true, true), true) := by
  decide +revert

/-- The negative common order avoids all eliminated ordinary/circle vertices. -/
theorem negativeNormalVertex_avoids (leftWord : Bool) (i : Fin 5) :
    negativeNormalVertex (P := P) (k := k) leftWord i ≠
      vertex leftWord false true false false ∧
    negativeNormalVertex (P := P) (k := k) leftWord i ≠ circleVertex leftWord false ∧
    negativeNormalVertex (P := P) (k := k) leftWord i ≠
      vertex leftWord false true true true := by
  cases leftWord with
  | false => exact negativeNormalBits_avoids false i
  | true => exact negativeNormalBits_avoids true i

/-- A common negative term as an actual summand of its nine-term delooping. -/
def negativeNormalExpandedIndex (leftWord : Bool) (i : Fin 5) :
    (deloopedComplex (P := P) (k := k) leftWord false).X.ι :=
  plainIndex leftWord false (negativeNormalVertex leftWord i)
    (negativeNormalVertex_avoids leftWord i).2.1

/-- The common terms avoid both actual negative Gaussian pivot pairs. -/
theorem negativeNormalExpandedIndex_survives (leftWord : Bool) (i : Fin 5) :
    negativeNormalExpandedIndex (P := P) (k := k) leftWord i ≠ negativeFirstSource leftWord ∧
    negativeNormalExpandedIndex (P := P) (k := k) leftWord i ≠ negativeFirstTarget leftWord ∧
    negativeNormalExpandedIndex (P := P) (k := k) leftWord i ≠ negativeSecondSource leftWord ∧
    negativeNormalExpandedIndex (P := P) (k := k) leftWord i ≠ negativeSecondTarget leftWord :=
  ⟨fun h => (negativeNormalVertex_avoids leftWord i).1 (congrArg Sigma.fst h),
    fun h => (negativeNormalVertex_avoids leftWord i).2.1 (congrArg Sigma.fst h),
    fun h => (negativeNormalVertex_avoids leftWord i).2.1 (congrArg Sigma.fst h),
    fun h => (negativeNormalVertex_avoids leftWord i).2.2 (congrArg Sigma.fst h)⟩

/-- The complementary common order in the actual twice-reduced negative cube. -/
def negativeNormalReducedIndex (leftWord : Bool) (i : Fin 5) :
    (negativeReducedComplex (P := P) (k := k) leftWord).X.ι :=
  let h := negativeNormalExpandedIndex_survives (P := P) (k := k) leftWord i
  ⟨⟨negativeNormalExpandedIndex leftWord i, h.1, h.2.1⟩,
    fun he => h.2.2.1 (congrArg Subtype.val he),
    fun he => h.2.2.2 (congrArg Subtype.val he)⟩

/-- A retained negative term has its original cube object. -/
theorem negativeNormalReducedIndex_obj (leftWord : Bool) (i : Fin 5) :
    (negativeReducedComplex (P := P) (k := k) leftWord).X.X
      (negativeNormalReducedIndex leftWord i) =
      (word leftWord false).complex.X.X (negativeNormalVertex leftWord i) :=
  object_cast (deloopedVertex_plain leftWord false _
    (negativeNormalVertex_avoids leftWord i).2.1) PUnit.unit

/-- The actual common-matching cylinder to a retained negative term. -/
def negativeNormalReducedCylinder (leftWord : Bool) (i : Fin 5) :
    (⟨Fin 3, normalWeb i, -normalDegree i⟩ : FoamCat P k (Fin 3)) ≅
      (negativeReducedComplex leftWord).X.X (negativeNormalReducedIndex leftWord i) :=
  negativeNormalVertexCylinder leftWord i ≪≫
    (eqToIso (negativeNormalReducedIndex_obj leftWord i)).symm

/-- Retained negative terms have the opposite common homological degrees. -/
theorem negativeNormalReducedIndex_deg (leftWord : Bool) (i : Fin 5) :
    (negativeReducedComplex (P := P) (k := k) leftWord).deg
      (negativeNormalReducedIndex leftWord i) = -normalDegree i :=
  (resolution_deg leftWord false (!(normalBits leftWord i).1.1)
    (!(normalBits leftWord i).1.2) (!(normalBits leftWord i).2)).trans
      (normalBits_negative_degree leftWord i)

/-- Complementing the common vertex bits preserves injectivity. -/
theorem negativeNormalBits_injective (leftWord : Bool) :
    Function.Injective (fun i : Fin 5 =>
      let b := normalBits leftWord i
      ((!b.1.1, !b.1.2), !b.2)) := by
  decide +revert

/-- No two common negative vertices coincide. -/
theorem negativeNormalVertex_injective (leftWord : Bool) :
    Function.Injective (negativeNormalVertex (P := P) (k := k) leftWord) := by
  cases leftWord with
  | false => exact negativeNormalBits_injective false
  | true => exact negativeNormalBits_injective true

/-- No two common labels name the same retained negative summand. -/
theorem negativeNormalReducedIndex_injective (leftWord : Bool) :
    Function.Injective (negativeNormalReducedIndex (P := P) (k := k) leftWord) :=
  fun _ _ h => negativeNormalVertex_injective leftWord
    (congrArg (fun p => p.val.val.1) h)

/-- The common negative order exhausts the actual five-term reduction. -/
theorem negativeNormalReducedIndex_bijective (leftWord : Bool) :
    Function.Bijective (negativeNormalReducedIndex (P := P) (k := k) leftWord) :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨negativeNormalReducedIndex_injective leftWord,
      (Fintype.card_fin 5).trans (negativeReducedComplex_card leftWord).symm⟩

/-- The six possible differential entries in common positive order. -/
def normalEdge (i j : Fin 5) : Prop :=
  (i < 2 ∧ 2 ≤ j ∧ j < 4) ∨ (2 ≤ i ∧ i < 4 ∧ j = 4)

instance (i j : Fin 5) : Decidable (normalEdge i j) :=
  inferInstanceAs (Decidable ((i < 2 ∧ 2 ≤ j ∧ j < 4) ∨ (2 ≤ i ∧ i < 4 ∧ j = 4)))

/-- Exactly the six displayed positions raise common homological degree by one. -/
theorem normalDegree_edge (i j : Fin 5) :
    normalDegree j = normalDegree i + 1 ↔ normalEdge i j := by
  decide +revert

/-- Every nonzero positive reduced differential occupies one of the six positions. -/
theorem normalReduced_d_support (leftWord : Bool) (i j : Fin 5)
    (h : (positiveReducedComplex (P := P) (k := k) leftWord).d
      (normalReducedIndex leftWord i) (normalReducedIndex leftWord j) ≠ 0) :
    normalEdge i j :=
  (normalDegree_edge i j).mp ((normalReducedIndex_deg leftWord j).symm.trans
    (((positiveReducedComplex leftWord).d_deg _ _ h).trans
      (congrArg (fun n : ℤ => n + 1) (normalReducedIndex_deg leftWord i))))

/-- The negative common degree order reverses precisely those six positions. -/
theorem negativeNormalDegree_edge (i j : Fin 5) :
    -normalDegree j = -normalDegree i + 1 ↔ normalEdge j i := by
  decide +revert

/-- Nonzero negative reduced entries occupy the six reversed common positions. -/
theorem negativeNormalReduced_d_support (leftWord : Bool) (i j : Fin 5)
    (h : (negativeReducedComplex (P := P) (k := k) leftWord).d
      (negativeNormalReducedIndex leftWord i) (negativeNormalReducedIndex leftWord j) ≠ 0) :
    normalEdge j i :=
  (negativeNormalDegree_edge i j).mp ((negativeNormalReducedIndex_deg leftWord j).symm.trans
    (((negativeReducedComplex leftWord).d_deg _ _ h).trans
      (congrArg (fun n : ℤ => n + 1) (negativeNormalReducedIndex_deg leftWord i))))

/-- The actual positive Schur differential in the common matching presentations. -/
def normalReducedDifferential (leftWord : Bool) (i j : Fin 5) :
    (⟨Fin 3, normalWeb i, normalDegree i⟩ : FoamCat P k (Fin 3)) ⟶
      (⟨Fin 3, normalWeb j, normalDegree j⟩ : FoamCat P k (Fin 3)) :=
  (normalReducedCylinder leftWord i).hom ≫
    (positiveReducedComplex leftWord).d (normalReducedIndex leftWord i)
      (normalReducedIndex leftWord j) ≫ (normalReducedCylinder leftWord j).inv

/-- The actual negative Schur differential in the same matching presentations. -/
def negativeNormalReducedDifferential (leftWord : Bool) (i j : Fin 5) :
    (⟨Fin 3, normalWeb i, -normalDegree i⟩ : FoamCat P k (Fin 3)) ⟶
      (⟨Fin 3, normalWeb j, -normalDegree j⟩ : FoamCat P k (Fin 3)) :=
  (negativeNormalReducedCylinder leftWord i).hom ≫
    (negativeReducedComplex leftWord).d (negativeNormalReducedIndex leftWord i)
      (negativeNormalReducedIndex leftWord j) ≫ (negativeNormalReducedCylinder leftWord j).inv

/-- All nineteen other positive entries are zero before any cross-word comparison. -/
theorem normalReducedDifferential_zero (leftWord : Bool) (i j : Fin 5)
    (h : ¬normalEdge i j) :
    normalReducedDifferential (P := P) (k := k) leftWord i j = 0 := by
  have hz := Classical.byContradiction (fun hn => h
    (normalReduced_d_support (P := P) (k := k) leftWord i j hn))
  simp only [normalReducedDifferential, hz, Limits.zero_comp, Limits.comp_zero]

/-- All nineteen off-support negative entries vanish as well. -/
theorem negativeNormalReducedDifferential_zero (leftWord : Bool) (i j : Fin 5)
    (h : ¬normalEdge j i) :
    negativeNormalReducedDifferential (P := P) (k := k) leftWord i j = 0 := by
  have hz := Classical.byContradiction (fun hn => h
    (negativeNormalReduced_d_support (P := P) (k := k) leftWord i j hn))
  simp only [negativeNormalReducedDifferential, hz, Limits.zero_comp, Limits.comp_zero]

/-- The common positive degrees lie between minus two and zero. -/
theorem normalDegree_range (i : Fin 5) : -2 ≤ normalDegree i ∧ normalDegree i ≤ 0 := by
  decide +revert

private theorem differential_zero_of_degree {A : Type*} [Category A] [Preadditive A]
    (K : Cx A) (i j : K.X.ι) (h : K.deg j ≠ K.deg i + 1) : K.d i j = 0 :=
  Classical.byContradiction fun hn => h (K.d_deg i j hn)

/-- No surviving positive source maps to the first pivot target of degree minus two. -/
theorem normalExpanded_firstTarget_zero (leftWord : Bool) (i : Fin 5) :
    (deloopedComplex (P := P) (k := k) leftWord true).d
      (normalExpandedIndex leftWord i) (positiveFirstTarget leftWord) = 0 := by
  apply differential_zero_of_degree
  rw [positiveFirstTarget_deg, show (deloopedComplex leftWord true).deg
    (normalExpandedIndex leftWord i) = normalDegree i from normalReducedIndex_deg leftWord i]
  exact ne_of_lt (Int.lt_add_one_iff.mpr (normalDegree_range i).1)

/-- The first positive Schur correction vanishes on every surviving source row. -/
theorem normalOnceReduced_d (leftWord : Bool) (i : Fin 5)
    (q : (positiveOnceReduced (P := P) (k := k) leftWord).X.ι) :
    (positiveOnceReduced leftWord).d (normalReducedIndex leftWord i).val q =
      (deloopedComplex leftWord true).d (normalExpandedIndex leftWord i) q.val := by
  simp only [positiveOnceReduced_d, normalReducedIndex, normalExpanded_firstTarget_zero,
    Limits.zero_comp, sub_zero]

/-- The two positive circle summands have equal degree, so this entry vanishes. -/
theorem positiveSecondSource_firstTarget_zero (leftWord : Bool) :
    (deloopedComplex (P := P) (k := k) leftWord true).d
      (positiveSecondSource leftWord) (positiveFirstTarget leftWord) = 0 := by
  apply differential_zero_of_degree
  norm_num [positiveFirstTarget_deg, positiveSecondSource_deg]

/-- The remaining cup-source row is unchanged by the first positive cancellation. -/
theorem positiveOnceReduced_secondSource_d (leftWord : Bool)
    (q : (positiveOnceReduced (P := P) (k := k) leftWord).X.ι) :
    (positiveOnceReduced leftWord).d (positiveReducedSource leftWord) q =
      (deloopedComplex leftWord true).d (positiveSecondSource leftWord) q.val := by
  simp only [positiveOnceReduced_d, positiveReducedSource,
    positiveSecondSource_firstTarget_zero, Limits.zero_comp, sub_zero]

/-- In common order, the positive differential has exactly one Schur correction.
All three entries on the right are in the original nine-term delooping. -/
theorem normalReduced_d_schur (leftWord : Bool) (i j : Fin 5) :
    (positiveReducedComplex (P := P) (k := k) leftWord).d
      (normalReducedIndex leftWord i) (normalReducedIndex leftWord j) =
      (deloopedComplex leftWord true).d (normalExpandedIndex leftWord i)
        (normalExpandedIndex leftWord j) -
      (deloopedComplex leftWord true).d (normalExpandedIndex leftWord i)
        (positiveSecondTarget leftWord) ≫ (positiveSecondExpandedIso leftWord).inv ≫
      (deloopedComplex leftWord true).d (positiveSecondSource leftWord)
        (normalExpandedIndex leftWord j) := by
  simp only [positiveReducedComplex_d, positiveOnceReduced_d, normalReducedIndex,
    positiveReducedSource, positiveReducedTarget, normalExpanded_firstTarget_zero,
    positiveSecondSource_firstTarget_zero, Limits.zero_comp, sub_zero]

/-- The negative second source cannot map to any surviving term of degree at most two. -/
theorem negativeReducedSource_normal_zero (leftWord : Bool) (j : Fin 5) :
    (negativeOnceReduced (P := P) (k := k) leftWord).d
      (negativeReducedSource leftWord) (negativeNormalReducedIndex leftWord j).val = 0 := by
  apply differential_zero_of_degree
  rw [negativeReducedSource_deg, show (negativeOnceReduced leftWord).deg
    (negativeNormalReducedIndex leftWord j).val = -normalDegree j from
      negativeNormalReducedIndex_deg leftWord j]
  exact ne_of_lt (lt_of_le_of_lt (neg_le_neg (normalDegree_range j).1)
    (show -(-2 : ℤ) < 2 + 1 from by decide))

/-- In common order, the negative differential has exactly the first Schur correction.
The second Gaussian correction vanishes on every retained target. -/
theorem negativeNormalReduced_d_schur (leftWord : Bool) (i j : Fin 5) :
    (negativeReducedComplex (P := P) (k := k) leftWord).d
      (negativeNormalReducedIndex leftWord i) (negativeNormalReducedIndex leftWord j) =
      (deloopedComplex leftWord false).d (negativeNormalExpandedIndex leftWord i)
        (negativeNormalExpandedIndex leftWord j) -
      (deloopedComplex leftWord false).d (negativeNormalExpandedIndex leftWord i)
        (negativeFirstTarget leftWord) ≫ (negativeFirstExpandedIso leftWord).inv ≫
      (deloopedComplex leftWord false).d (negativeFirstSource leftWord)
        (negativeNormalExpandedIndex leftWord j) := by
  rw [negativeReducedComplex_d, negativeReducedSource_normal_zero,
    Limits.comp_zero, Limits.comp_zero, sub_zero]
  exact negativeOnceReduced_d leftWord (negativeNormalReducedIndex leftWord i).val
    (negativeNormalReducedIndex leftWord j).val

open Classical in
/-- Equality of the positive reduced differential needs only the six possible entries.
The six hypotheses are coefficient obligations, not assumed R3 data. -/
theorem normalReducedDifferential_ext
    (h : ∀ i j : Fin 5, normalEdge i j →
      normalReducedDifferential (P := P) (k := k) true i j =
        normalReducedDifferential false i j) :
    ∀ i j : Fin 5, normalReducedDifferential (P := P) (k := k) true i j =
      normalReducedDifferential false i j :=
  fun i j => if he : normalEdge i j then h i j he
    else (normalReducedDifferential_zero true i j he).trans
      (normalReducedDifferential_zero false i j he).symm

open Classical in
/-- The negative comparison likewise reduces to the six reversed common entries. -/
theorem negativeNormalReducedDifferential_ext
    (h : ∀ i j : Fin 5, normalEdge j i →
      negativeNormalReducedDifferential (P := P) (k := k) true i j =
        negativeNormalReducedDifferential false i j) :
    ∀ i j : Fin 5, negativeNormalReducedDifferential (P := P) (k := k) true i j =
      negativeNormalReducedDifferential false i j :=
  fun i j => if he : normalEdge j i then h i j he
    else (negativeNormalReducedDifferential_zero true i j he).trans
      (negativeNormalReducedDifferential_zero false i j he).symm

end ExoticS4.Gl2.Tangle.ReidemeisterThree
