/- The right MM13 curl and saddle as separate maps in doubled-collar coordinates. -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.R1RightCollar
public import ExoticS4.Lib.Gl2.Tangle.Movie.R10Detection

/-!
# Right MM13 in completed-cup coordinates

Keep the two crossing terms between the curl insertion and the movie saddle.
We use the BHPW red counts from the right doubled disk on the cup, both dots
and both saddle components. See ETW 2288–2320 and BHPW 1444–1492, 1555–1591.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.MovieMove.R10.RightEvents

open CategoryTheory FoamCat Web R1Bordered.RightCollar

set_option backward.isDefEq.respectTransparency false

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)] {C : Type}

/-- Merge the detached circle at the specified arc and remove the resulting
subdivision by its cylinder. Used at the curl edge and at the movie saddle. -/
def merge (X : FoamCat P k C) (a : X.E) :
    X.circleObject ⟶ X.shiftBy 1 := join X a ≫ (subdivisionIso (X.shiftBy 1) a).inv

/-- Including the red-completion factors of the birth, circle dot and
through dot gives the two terms of the native R1 decoration (MWW 505–509). -/
def decoratedCup (X : FoamCat P k C) (a : X.E) : X.shiftBy (-1) ⟶ X.circleObject :=
  morseSign .parallel (-3) • (dotSign (-2) • X.circleDotCup +
    dotSign 2 • (dot X a ≫ X.circleCup))

theorem decoratedCup_eq (X : FoamCat P k C) (a : X.E) : decoratedCup X a = insert X a := by
  simp only [decoratedCup, (event_signs .parallel).1, (event_signs .parallel).2.1,
    (event_signs .parallel).2.2.1, one_smul, neg_one_zsmul, insert, sub_eq_add_neg]

/-- The curl inclusion is a cycle for the actual merging edge. -/
theorem decoratedCup_merge (X : FoamCat P k C) (a : X.E) :
    decoratedCup X a ≫ merge X a = 0 := by
  simpa only [decoratedCup_eq, merge, down, sub_self] using (down_eq X a a)

/-- The undotted cup followed by this merge is the actual strand cylinder. -/
theorem cup_merge (X : FoamCat P k C) (a : X.E) : X.circleCup ≫ merge X a = 𝟙 _ := by
  apply hom_ext
  change X.web.birthMat P ⬝ (X.web.addCircle.saddleMat P (some a) none ⬝
    (X.web.insertMat a).transpose) = X.web.proj
  rw [← Matrix.mul_assoc, birth_saddle_eq_insertMat, insertMat_mul_transpose]

/-- Neck cutting identifies the cut-removed edge with the blue merge used in
the BHPW differential comparison. This includes both dotted cup coordinates. -/
theorem merge_expansion (X : FoamCat P k C) (a : X.E) :
    merge X a = X.circleDotCap + X.circleCap ≫ dot X a := by
  have cycle := decoratedCup_merge X a
  rw [decoratedCup_eq, insert, Preadditive.sub_comp, Category.assoc, cup_merge,
    Category.comp_id, sub_eq_zero] at cycle
  calc
    _ = (X.circleDotCap ≫ X.circleCup + X.circleCap ≫ X.circleDotCup) ≫ merge X a := by
      rw [circle_resolution, Category.id_comp]
    _ = _ := by rw [Preadditive.add_comp, Category.assoc, Category.assoc, cup_merge,
      Category.comp_id, cycle]

/-- With the cut restored, the local edge used by the right R1 factor is
precisely the right collar's signed merging zip. -/
theorem presented_zip :
    R1Bordered.mergingZip (P := P) (k := k) completion =
      (curlCircleIso 0).inv ≫ merge curlCore () ≫ (curlStrandIso 1).hom := by
  simp only [R1Bordered.mergingZip, completion_data.2.1, pow_zero, one_smul, merge_expansion,
    R1Bordered.blueMerge, dot, curlCoreDot]

/-- Once the crossing saddle imposes equal pigments on the two through
strands, the two ways to merge the detached circle agree entry by entry. -/
theorem merge_square (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    merge X b ≫ (X.shiftBy 1).saddle h = merge X a ≫ (X.shiftBy 1).saddle h := by
  apply hom_ext
  ext τ σ
  change Option X.E → Bool at τ
  change X.E → Bool at σ
  simp only [merge, join, comp_val, homMk_val, subdivisionIso, saddle, saddleMat, shiftBy,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, insertMat]
  by_cases hc : σ a = σ b
  · rw [hc]
    by_cases ht : τ = extend (σ b) σ
    · have hh : τ (some a) = τ (some b) := ht ▸ hc
      rw [hh]
    · rw [chi_neg (not_and_of_not_right _ ht)]
      simp only [mul_zero, zero_mul]
  · rw [chi_neg (not_and_of_not_right _ hc)]
    simp only [mul_zero, zero_mul]

/-- The diagonal components of a two-term square. -/
def squareEntries {A : Type*} [Category A] [Preadditive A] {U V W Z : A}
    (f : U ⟶ W) (g : V ⟶ Z) : Cx.twoTermX U V ⟶ Cx.twoTermX W Z :=
  fun i j => match i, j with
    | false, false => f
    | true, true => g
    | false, true | true, false => 0

/-- Commutativity of the two-term matrix obtained by putting the square on the diagonal. -/
theorem squareEntries_comm {A : Type*} [Category A] [Preadditive A] {U V W Z : A}
    (d : U ⟶ V) (e : W ⟶ Z) (f : U ⟶ W) (g : V ⟶ Z) (h : d ≫ g = f ≫ e) :
    Cx.twoTermD d ≫ squareEntries f g = squareEntries f g ≫ Cx.twoTermD e := by
    refine Mat_.hom_ext _ _ fun (i : Bool) (j : Bool) => ?_
    change (∑ l : Bool, Cx.twoTermD d i l ≫ squareEntries f g l j) =
      ∑ l : Bool, squareEntries f g i l ≫ Cx.twoTermD e l j
    rw [Fintype.sum_bool, Fintype.sum_bool]
    cases i <;> cases j
    · change d ≫ (0 : V ⟶ W) + (0 : U ⟶ U) ≫ f =
        (0 : U ⟶ Z) ≫ (0 : Z ⟶ W) + f ≫ (0 : W ⟶ W)
      simp
    · change d ≫ g + (0 : U ⟶ U) ≫ (0 : U ⟶ Z) =
        (0 : U ⟶ Z) ≫ (0 : Z ⟶ Z) + f ≫ e
      simpa using h
    · change (0 : V ⟶ V) ≫ (0 : V ⟶ W) + (0 : V ⟶ U) ≫ f =
        g ≫ (0 : Z ⟶ W) + (0 : V ⟶ W) ≫ (0 : W ⟶ W)
      simp
    · change (0 : V ⟶ V) ≫ g + (0 : V ⟶ U) ≫ (0 : U ⟶ Z) =
        g ≫ (0 : Z ⟶ Z) + (0 : V ⟶ W) ≫ e
      simp

set_option backward.isDefEq.respectTransparency true in
/-- The chain map with a given pair of diagonal entries on a two-term square. -/
def ofSquare {A : Type*} [Category A] [Preadditive A] {U V W Z : A}
    (d : U ⟶ V) (e : W ⟶ Z) (f : U ⟶ W) (g : V ⟶ Z) (h : d ≫ g = f ≫ e) :
    Cx.twoTerm d 0 ⟶ Cx.twoTerm e 0 where
  f := squareEntries f g
  deg := by rintro (_ | _) (_ | _) hn <;> first | rfl | exact (hn rfl).elim
  comm := squareEntries_comm d e f g h

/-- Right R1 insertion into the two-term curl with its internal cut removed.
On the nonparallel resolution the homological degrees force zero. -/
def insertion (X : FoamCat P k C) (b : X.E) :
    Cx.single (X.shiftBy (-1)) 0 ⟶ Cx.twoTerm (merge X b) 0 :=
  firstInclusion _ _ (decoratedCup_merge X b)

/-- Merge into the left strand on each smoothing of the right-hand curl.
On the nonparallel term this is the saddle between the two through arcs.
The disk count of the *same band* supplies the sign on both terms. -/
def saddleDown (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    Cx.twoTerm (merge X b) 0 ⟶ (X.shiftBy 1).negCrossing h :=
  ofSquare _ _ (morseSign .parallel (-6) • merge X a)
    (morseSign .zipped (-6) • (X.shiftBy 1).saddle h) (by
      simpa only [(event_signs .parallel).2.2.2, (event_signs .zipped).2.2.2,
        one_smul] using merge_square X h)

/-- The parallel entry before detecting the full chain map. -/
theorem down_entry_eq (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    (insertion X b ≫ saddleDown X h).f () false = down X b a := by
  change (∑ l : Bool, (insertion X b).f () l ≫ (saddleDown X h).f l false) = _
  simp only [Fintype.sum_bool, insertion, firstInclusion, saddleDown, ofSquare, squareEntries,
    Limits.zero_comp, zero_add, (event_signs .parallel).2.2.2, one_smul, decoratedCup_eq,
    merge, down]

/-- The right cup followed by the right movie saddle has the normalized
T1 coefficient. This applies #389 to the composite of the two event maps. -/
theorem downward :
    insertion (twoArcs (P := P) (k := k)) true ≫ saddleDown twoArcs Bool.false_ne_true =
      downComparisonChain twoArcs Bool.false_ne_true false := by
  apply downComparisonChain_of_coefficient
  rw [down_entry_eq, down_opposite _ _ _ _ (twoArcs_adm id) (Ne.symm Bool.false_ne_true)]
  simp only [id_eq, ← mul_pow, Units.inv_mul, one_pow]

/-- The reverse band at the parallel resolution, with its subdivision cylinder. -/
def splitCircle (X : FoamCat P k C) (a : X.E) :
    X ⟶ (X.shiftBy 1).circleObject := (subdivisionIso X a).hom ≫ unjoin X a

/-- Reverse the band on the nonparallel resolution. Both saddles raise the
raw quantum shift by one in their respective directions. -/
def splitThrough (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    X.surgery a b ⟶ (X.shiftBy 1).shiftBy 1 :=
  homMk (X.web.saddleMat P a b) (by
    simpa [shiftBy, FoamCat.surgery, Web.surgery_surgery, Web.surgery_saddleMat] using
      IsFoam.saddle (P := P) (k := k) (X.web.surgery a b) a b h)

/-- The reverse saddle square is checked on the two complete resolutions. -/
theorem split_square (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    X.saddle h ≫ splitThrough X h = splitCircle X a ≫ merge (X.shiftBy 1) b := by
  apply hom_ext
  change X.web.saddleMat P a b ⬝ X.web.saddleMat P a b =
    (X.web.insertMat a ⬝ (X.web.subdivide a).saddleMat P (some a) none) ⬝
      (X.web.addCircle.saddleMat P (some b) none ⬝ (X.web.insertMat b).transpose)
  rw [Web.subdivide, surgery_saddleMat, Matrix.mul_assoc]
  ext σ τ
  rw [insertMat_mul_apply]
  simp only [saddleMat, Matrix.diagonal_mul, Matrix.diagonal_apply, Matrix.transpose_apply,
    insertMat, eq_extend_iff, extend_comp_some, extend_none, addCircle_adm]
  simp only [show ∀ c : X.E, extend (σ a) σ (some c) = σ c from fun _ => rfl]
  by_cases he : σ = τ <;> by_cases ha : X.web.Adm σ <;> by_cases hc : σ a = σ b <;>
    simp_all [chi, eq_comm]

/-- The reverse saddle on both resolutions. The through band and the
detached-circle band use the positive signs of the right collar. -/
def saddleUp (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    X.negCrossing h ⟶ Cx.twoTerm (merge (X.shiftBy 1) b) 0 :=
  ofSquare _ _ (morseSign .parallel (-6) • splitCircle X a)
    (morseSign .zipped (-6) • splitThrough X h) (by
      simpa only [(event_signs .parallel).2.2.2, (event_signs .zipped).2.2.2,
        one_smul] using split_square X h)

/-- Right R1 removal uses the undotted cap with the sign at the death point. -/
def removal (X : FoamCat P k C) (b : X.E) :
    Cx.twoTerm (merge (X.shiftBy 1) b) 0 ⟶ Cx.single X 0 :=
  MM12.firstProjection _ (morseSign .parallel (-3) • cap X)

/-- Independently read the reverse parallel entry from the split and cap. -/
theorem up_entry_eq (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    (saddleUp X h ≫ removal X b).f false () = 𝟙 X := by
  change (∑ l : Bool, (saddleUp X h).f false l ≫ (removal X b).f l ()) = _
  simpa only [Fintype.sum_bool, saddleUp, removal, MM12.firstProjection, ofSquare,
    squareEntries, Limits.zero_comp, zero_add, (event_signs .parallel).2.2.1,
    (event_signs .parallel).2.2.2, one_smul, splitCircle, Category.assoc, up] using up_eq X a

/-- The sign test in the reverse movie is computed by cancelling the split
circle with the undotted cap, then applying the upward detector of #389. -/
theorem upward :
    saddleUp (twoArcs (P := P) (k := k)) Bool.false_ne_true ≫ removal twoArcs true =
      upComparisonChain twoArcs Bool.false_ne_true false := by
  apply upComparisonChain_of_coefficient
  rw [up_entry_eq, id_val, proj_apply_self, chi_pos (twoArcs_adm id)]

end ExoticS4.Gl2.Tangle.MovieMove.R10.RightEvents
