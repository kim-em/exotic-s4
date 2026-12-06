/- Circle comparison and the decorated MM13 test in shaded coordinates. -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM12
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.OrientationDictionary

/-!
# MM13 circle comparison in the shaded lattice

BHPW Example 4.4 (`k7-bhpw.txt` 1172–1192) compares the two circle
orientations by a cylinder with a red membrane. Its undotted and dotted
cup coordinates are respectively +1 and −1. Here the signed comparison
in those coordinates is an actual morphism of the generated foam lattice.

ETW Figure 12 and Lemma 4.18 (1821–1823, 2288–2320) prescribe a left
and right placement with opposite circle orientations. We compare the
oriented sum of dots on the two full negative-crossing targets from R10.
An identification with the actual oriented R1 and saddle event maps would
require the red-completion and endpoint comparison squares.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Gl2.Tangle.MovieMove.R10

open CategoryTheory FoamCat

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)] {C : Type}

/-- The comparison in the undotted and dotted cup coordinates of a bare circle. -/
def reversedCircle (X : FoamCat P k C) : X.circleObject ⟶ X.circleObject :=
  X.circleDotCap ≫ X.circleCup - X.circleCap ≫ X.circleDotCup

/-- The reversed-circle comparison fixes the undotted cup. -/
theorem circleCup_reversedCircle (X : FoamCat P k C) :
    X.circleCup ≫ reversedCircle X = X.circleCup := by
  simp only [reversedCircle, Preadditive.comp_sub, ← Category.assoc, circleCup_dotCap,
    circleCup_cap, Category.id_comp, Limits.zero_comp, sub_zero]

/-- The reversed-circle comparison negates the dotted cup. -/
theorem circleDotCup_reversedCircle (X : FoamCat P k C) :
    X.circleDotCup ≫ reversedCircle X = -X.circleDotCup := by
  simp only [reversedCircle, Preadditive.comp_sub, ← Category.assoc, circleDotCup_dotCap,
    circleDotCup_cap, Category.id_comp, Limits.zero_comp, zero_sub]

/-- The corresponding cap comparison negates the undotted cap. -/
theorem reversedCircle_circleCap (X : FoamCat P k C) :
    reversedCircle X ≫ X.circleCap = -X.circleCap := by
  simp only [reversedCircle, Preadditive.sub_comp, Category.assoc, circleCup_cap,
    circleDotCup_cap, Category.comp_id, Limits.comp_zero, zero_sub]

/-- The dotted cap is unchanged. -/
theorem reversedCircle_circleDotCap (X : FoamCat P k C) :
    reversedCircle X ≫ X.circleDotCap = X.circleDotCap := by
  simp only [reversedCircle, Preadditive.sub_comp, Category.assoc, circleCup_dotCap,
    circleDotCup_dotCap, Category.comp_id, Limits.comp_zero, sub_zero]

/-- Repeating the comparison gives the cylinder before any specialization. -/
theorem reversedCircle_sq (X : FoamCat P k C) :
    reversedCircle X ≫ reversedCircle X = 𝟙 X.circleObject := by
  calc
    _ = X.circleDotCap ≫ X.circleCup + X.circleCap ≫ X.circleDotCup := by
      change (X.circleDotCap ≫ X.circleCup - X.circleCap ≫ X.circleDotCup) ≫
        reversedCircle X = _
      simp only [Preadditive.sub_comp, Category.assoc, circleCup_reversedCircle,
        circleDotCup_reversedCircle, Preadditive.comp_neg, sub_neg_eq_add]
    _ = _ := circle_resolution X

/-- The comparison gives an invertible map in the shaded lattice. -/
def reversedCircleIso (X : FoamCat P k C) : X.circleObject ≅ X.circleObject where
  hom := reversedCircle X
  inv := reversedCircle X
  hom_inv_id := reversedCircle_sq X
  inv_hom_id := reversedCircle_sq X

/-- The two upward strands, with white outside their intervening black gap.
`false` is the left strand and `true` is the right strand in ETW Figure 12. -/
def strandChart (right : Bool) : PlanarNormalChart where
  tangent := (0, 1)
  white := if right then (1, 0) else (-1, 0)
  transverse := by cases right <;> norm_num [normalArea]

/-- At the circle's rightmost point the white interior is to the west.
The left clip's simple circle goes down there and the right clip's goes up
(ETW Lemma 4.18, `ETW-functoriality.txt` 2292–2317). -/
def circleChart (right : Bool) : PlanarNormalChart where
  tangent := if right then (0, 1) else (0, -1)
  white := (-1, 0)
  transverse := by cases right <;> norm_num [normalArea]

/-- Within one clip the circle and the curl strand use opposite dot conventions. -/
theorem chart_conventions (right : Bool) :
    (strandChart right).convention = (if right then .dual else .ordinary) ∧
      (circleChart right).convention = (if right then .ordinary else .dual) := by
  cases right <;>
    norm_num [strandChart, circleChart, PlanarNormalChart.convention, normalArea]

/-- The change of circle coordinates prescribed by the simple resolution. -/
def circleComparisonIso (X : FoamCat P k C) (right : Bool) :
    X.circleObject ≅ X.circleObject :=
  match (circleChart right).convention with
  | .ordinary => Iso.refl _
  | .dual => reversedCircleIso X

/-- The oriented sum of the two markings in the R1 comparison. The circle
coordinate changes by the reversed-circle comparison. The through dot is
read in its own normal convention. -/
def insertionComparison (X : FoamCat P k C) (a : X.E) (right : Bool) :
    X.shiftBy (-1) ⟶ X.circleObject :=
  let strand := match (strandChart right).convention with
    | .ordinary => dot X a
    | .dual => -dot X a
  X.circleDotCup ≫ (circleComparisonIso X right).hom + strand ≫ X.circleCup

/-- The left clip dualizes the new circle marking. -/
theorem insertionComparison_left (X : FoamCat P k C) (a : X.E) :
    insertionComparison X a false = -insert X a := by
  simp only [insertionComparison, circleComparisonIso, (chart_conventions false).1,
    (chart_conventions false).2, Bool.false_eq_true, ite_false, reversedCircleIso,
    circleDotCup_reversedCircle,
    insert, sub_eq_add_neg, neg_add_rev, neg_neg, add_comm]

/-- The right clip dualizes the through-strand marking. -/
theorem insertionComparison_right (X : FoamCat P k C) (a : X.E) :
    insertionComparison X a true = insert X a := by
  simp only [insertionComparison, circleComparisonIso, (chart_conventions true).1,
    (chart_conventions true).2, ite_true, Iso.refl_hom, Category.comp_id,
    Preadditive.neg_comp, insert, sub_eq_add_neg]

/-- Join the compared cup to the other strand and use the existing subdivision
cylinder to put the result in the common crossing coordinates. -/
def downComparison (X : FoamCat P k C) (a b : X.E) (right : Bool) :
    X.shiftBy (-1) ⟶ X.shiftBy 1 :=
  match right with
  | false => insertionComparison X a false ≫ join X b ≫
      (subdivisionIso (X.shiftBy 1) b).inv
  | true => insertionComparison X b true ≫ join X a ≫
      (subdivisionIso (X.shiftBy 1) a).inv

/-- Both oriented dot sums give the same downward component. -/
theorem downComparison_eq (X : FoamCat P k C) (a b : X.E) (right : Bool) :
    downComparison X a b right = down X b a := by
  cases right with
  | false =>
    simpa only [downComparison, insertionComparison_left, Preadditive.neg_comp, down]
      using (down_exchange X a b).symm
  | true =>
    simp only [downComparison, insertionComparison_right, down]

/-- Keep the original differential. The same corrected map lands in its kernel
in both placements, so the comparison defines a map to the full crossing. -/
def downComparisonChain (X : FoamCat P k C) {a b : X.E} (hab : a ≠ b) (right : Bool) :
    Cx.single (X.shiftBy (-1)) 0 ⟶ (X.shiftBy 1).negCrossing hab :=
  firstInclusion _ (downComparison X a b right) (by
    rw [downComparison_eq, down_exchange X a b, Preadditive.neg_comp, down_saddle X hab,
      neg_zero])

/-- Equality on both terms of the crossing complex, with the same differential. -/
theorem downComparisonChain_eq (X : FoamCat P k C) {a b : X.E} (hab : a ≠ b) :
    downComparisonChain X hab false = downComparisonChain X hab true := by
  exact Cx.hom_ext (Mat_.hom_ext _ _ fun i j => by
    cases j <;> simp only [downComparisonChain, firstInclusion, downComparison_eq])

/-- The chain-level equality holds in every existing presented exterior. -/
theorem downComparisonChain_inContext {D : Type} (H : DiagramContext P k C D)
    (X : FoamCat P k C) {a b : X.E} (hab : a ≠ b) :
    H.map (X := .flat (X.shiftBy (-1))) (Y := .negative (X.shiftBy 1) a b hab)
        (by simpa only [Diagram.complex] using downComparisonChain X hab false) =
      H.map (X := .flat (X.shiftBy (-1))) (Y := .negative (X.shiftBy 1) a b hab)
        (by simpa only [Diagram.complex] using downComparisonChain X hab true) :=
  congrArg (fun f => H.map (X := .flat (X.shiftBy (-1))) (Y := .negative (X.shiftBy 1) a b hab)
    (by simpa only [Diagram.complex] using f)) (downComparisonChain_eq X hab)

/-- At a compatible oriented singleton, the normalization uses the common
oriented pigment, expressed here in the ordinary (left) reference arc. -/
theorem downComparisonChain_coefficient (right : Bool) (σ : Bool → Bool)
    (hσ : σ false ≠ σ true) :
    let X := twoArcs (P := P) (k := k)
    ((((P.r (σ false))⁻¹ : Rˣ) : R) ^ 2) *
      ((downComparisonChain X Bool.false_ne_true right).f () false).val σ σ = 1 := by
  simp only [downComparisonChain, firstInclusion, downComparison_eq,
    down_opposite _ _ _ _ (twoArcs_adm σ) hσ.symm, ← mul_pow, Units.inv_mul, one_pow]

/-- The comparison also negates the undotted cap in the quantum coordinates
used by the upward R10 composite. -/
theorem reversedCircle_cap (X : FoamCat P k C) :
    reversedCircle (X.shiftBy 1) ≫ cap X = -cap X := by
  exact FoamCat.hom_ext (congrArg (fun f => f.val) (reversedCircle_circleCap (X.shiftBy 1)))

/-- Transporting only the cap would give the wrong sign on the upward component. -/
theorem up_capOnly (X : FoamCat P k C) (b : X.E) :
    (subdivisionIso X b).hom ≫ unjoin X b ≫ (reversedCircle (X.shiftBy 1) ≫ cap X) =
      -𝟙 X := by
  simpa only [reversedCircle_cap, Preadditive.comp_neg, up]
    using congrArg Neg.neg (up_eq X b)

/-- Circle capping after the coordinate change. Both uses of the common
intermediate circle must use the same comparison. -/
def upComparison (X : FoamCat P k C) (b : X.E) (right : Bool) : X ⟶ X :=
  let comparison := circleComparisonIso (X.shiftBy 1) right
  (subdivisionIso X b).hom ≫ (unjoin X b ≫ comparison.hom) ≫
    (comparison.inv ≫ cap X)

/-- The upward split and undotted cap preserve the raw +identity when the
circle coordinates are transported at both adjoining ends. -/
theorem upComparison_eq (X : FoamCat P k C) (b : X.E) (right : Bool) :
    upComparison X b right = 𝟙 X := by
  simpa only [upComparison, Category.assoc, Iso.hom_inv_id_assoc, up] using up_eq X b

/-- The upward comparison on both crossing terms. The other term is in degree
one and has no target in the single-term complex. -/
def upComparisonChain (X : FoamCat P k C) {a b : X.E} (hab : a ≠ b) (right : Bool) :
    X.negCrossing hab ⟶ Cx.single X 0 :=
  MM12.firstProjection (X.saddle hab) (upComparison X (if right then a else b) right)

/-- Both upward readings have the same degree-zero identity component. -/
theorem upComparisonChain_eq (X : FoamCat P k C) {a b : X.E} (hab : a ≠ b) :
    upComparisonChain X hab false = upComparisonChain X hab true := by
  simp only [upComparisonChain, upComparison_eq]

/-- There is also a nonzero +1 detector on the upward map. -/
theorem upComparisonChain_coefficient (right : Bool) (σ : Bool → Bool) :
    let X := twoArcs (P := P) (k := k)
    ((upComparisonChain X Bool.false_ne_true right).f false ()).val σ σ = 1 := by
  simp only [upComparisonChain, MM12.firstProjection, upComparison_eq, id_val,
    Web.proj_apply_self, Web.chi_pos (twoArcs_adm σ)]

end ExoticS4.Gl2.Tangle.MovieMove.R10
