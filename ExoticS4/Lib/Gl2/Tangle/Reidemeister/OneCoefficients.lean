/-
Generic-fibre R1 coefficients, toward ETW Lemma 3.18 (lines 1400–1410).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.One
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.DotDictionary

/-!
# R1 coefficients in bare-circle coordinates

ETW Lemmas 2.30–2.31 (shared text lines 910–931) give, for two roots and a singleton
color, the factor `r(A) = λ - μ`. Lemma 3.18 (lines 1400–1410) uses this factor on
simple resolutions. Here the roots are the two dot eigenvalues, and the surviving
shaded curl state has opposite pigments on the strand and circle.

These computations concern the actual named R1 maps, transported by the proved
subdivision and relabeling cylinders. They do not identify the shaded circle pigment
with ETW's geometric color `A`, or fix oriented/mirrored writhe conventions.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Pigments

variable {R : Type*} [CommRing R] [Invertible (2 : R)] (P : Pigments R)

/-- ETW's singleton two-root factor (Lemma 2.30, lines 910–926), using dot eigenvalues. -/
def singletonFactor (s : Bool) : R :=
  P.dot () (fun _ : Unit => s) - P.dot () (fun _ : Unit => !s)

/-- For two opposite dot roots the ETW singleton factor is the squared pigment. -/
theorem singletonFactor_eq (s : Bool) : P.singletonFactor s = (P.r s : R) ^ 2 := by
  simp only [singletonFactor, dot, sq_not, mul_neg, sub_neg_eq_add, ← two_mul,
    ← mul_assoc, mul_invOf_self, one_mul]

end ExoticS4.Gl2.Pigments

namespace ExoticS4.Gl2.Tangle.FoamCat.RI

open CategoryTheory Web
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Positive insertion, expressed using the core strand and the bare circle. -/
def positiveInsertion : (curlCore (P := P) (k := k)).shiftBy 1 ⟶ curlCore.circleObject :=
  (curlStrandIso 1).hom ≫ positiveCurlInclusion.f () true ≫
    eqToHom posCurl_last ≫ (curlCircleIso 0).inv

/-- Positive removal, expressed using the same presentation cylinders. -/
def positiveRemoval : (curlCore (P := P) (k := k)).circleObject ⟶ curlCore.shiftBy 1 :=
  (curlCircleIso 0).hom ≫ eqToHom posCurl_last.symm ≫
    positiveCurlProjection.f true () ≫ (curlStrandIso 1).inv

/-- Negative insertion in bare-circle coordinates. -/
def negativeInsertion : (curlCore (P := P) (k := k)).shiftBy (-1) ⟶ curlCore.circleObject :=
  (curlStrandIso (-1)).hom ≫ negativeCurlInclusion.f () false ≫
    eqToHom negCurl_first ≫ (curlCircleIso 0).inv

/-- Negative removal in bare-circle coordinates. -/
def negativeRemoval : (curlCore (P := P) (k := k)).circleObject ⟶ curlCore.shiftBy (-1) :=
  (curlCircleIso 0).hom ≫ eqToHom negCurl_first.symm ≫
    negativeCurlProjection.f false () ≫ (curlStrandIso (-1)).inv

/-- The transported positive insertion is exactly the undotted cup. -/
theorem positiveInsertion_eq : positiveInsertion (P := P) (k := k) = curlCore.circleCup := by
  simp [positiveInsertion, positiveCurlInclusion, positiveCurlInclusionFoam, Category.assoc]

/-- The transported positive removal is the dotted-cap minus strand-dot correction. -/
theorem positiveRemoval_eq : positiveRemoval (P := P) (k := k) =
    curlCore.circleDotCap - curlCore.circleCap ≫ curlCoreDot := by
  simp [positiveRemoval, positiveCurlProjection, positiveCurlProjectionFoam, Category.assoc]

/-- The transported negative insertion is the dotted-cup minus strand-dot correction. -/
theorem negativeInsertion_eq : negativeInsertion (P := P) (k := k) =
    curlCore.circleDotCup - curlCoreDot ≫ curlCore.circleCup := by
  simp [negativeInsertion, negativeCurlInclusion, negativeCurlInclusionFoam, Category.assoc]

/-- The transported negative removal is exactly the undotted cap. -/
theorem negativeRemoval_eq : negativeRemoval (P := P) (k := k) = curlCore.circleCap := by
  simp [negativeRemoval, negativeCurlProjection, negativeCurlProjectionFoam, Category.assoc]

/-- The core strand state with pigment `s`. -/
def strandState (s : Bool) : Unit → Bool := fun _ => s

/-- A circle state with independently specified strand and circle pigments. -/
def circleState (s t : Bool) : Option Unit → Bool := extend t (strandState s)

/-- The actual positive insertion has undotted coefficient `r_t⁻¹` on either circle pigment. -/
theorem positiveInsertion_entry (s t : Bool) :
    (positiveInsertion (P := P) (k := k)).val (strandState s) (circleState s t) =
      ((P.r t)⁻¹ : Rˣ) := by
  simp only [positiveInsertion_eq, circleCup, homMk_val, birthMat,
    chi_pos (show (curlCore (P := P) (k := k)).web.Adm (strandState s) ∧
      circleState s t ∘ some = strandState s from ⟨fun _ _ => rfl, rfl⟩), one_mul,
    show circleState s t none = t from rfl]

/-- The actual negative removal has the same undotted coefficient. -/
theorem negativeRemoval_entry (s t : Bool) :
    (negativeRemoval (P := P) (k := k)).val (circleState s t) (strandState s) =
      ((P.r t)⁻¹ : Rˣ) := by
  simp only [negativeRemoval_eq, circleCap, homMk_val, deathMat,
    chi_pos (show (curlCore (P := P) (k := k)).web.Adm (strandState s) ∧
      circleState s t ∘ some = strandState s from ⟨fun _ _ => rfl, rfl⟩), one_mul,
    show circleState s t none = t from rfl]

/-- The positive removal coefficient before choosing the surviving circle pigment. -/
theorem positiveRemoval_raw (s t : Bool) :
    (positiveRemoval (P := P) (k := k)).val (circleState s t) (strandState s) =
      (⅟2 * (P.r t : R) ^ 2 - ⅟2 * (P.r s : R) ^ 2) * ((P.r t)⁻¹ : Rˣ) := by
  simp only [positiveRemoval_eq, sub_eq_add_neg, add_val, neg_val, circleDotCap, circleCap, curlCoreDot,
    homMk_val, comp_val, Matrix.add_apply, Matrix.neg_apply, dotMat, Matrix.diagonal_mul,
    Matrix.mul_diagonal, deathMat,
    chi_pos (show (curlCore (P := P) (k := k)).web.addCircle.Adm (circleState s t)
      from addCircle_adm.mpr (fun _ _ => rfl)),
    chi_pos (show (curlCore (P := P) (k := k)).web.Adm (strandState s)
      from fun _ _ => rfl),
    chi_pos (show (curlCore (P := P) (k := k)).web.Adm (strandState s) ∧
      circleState s t ∘ some = strandState s from ⟨fun _ _ => rfl, rfl⟩),
    one_mul, Pigments.dot, show circleState s t none = t from rfl,
    show strandState s () = s from rfl]
  ring

/-- Reflection exchanges the two decorated components in these fixed coordinates. -/
theorem negativeInsertion_val : (negativeInsertion (P := P) (k := k)).val =
    (positiveRemoval (P := P) (k := k)).val.transpose := by
  simp only [negativeInsertion_eq, positiveRemoval_eq, sub_eq_add_neg, add_val, neg_val,
    circleDotCup, circleDotCap, circleCup, circleCap, curlCoreDot, homMk_val, comp_val,
    Matrix.transpose_add, Matrix.transpose_neg, Matrix.transpose_mul,
    dotMat, Matrix.diagonal_transpose,
    show ((curlCore (P := P) (k := k)).web.deathMat P).transpose =
      (curlCore (P := P) (k := k)).web.birthMat P from rfl]
  rfl

/-- On the surviving opposite-pigment state the decorated cap is the undotted cap
multiplied by the singleton ETW factor of the circle pigment (ETW lines 1400–1410).
Identifying that pigment with ETW's geometric `A` remains separate. -/
theorem positiveRemoval_factor (s : Bool) :
    (positiveRemoval (P := P) (k := k)).val (circleState s (!s)) (strandState s) =
      P.singletonFactor (!s) * ((P.r (!s))⁻¹ : Rˣ) := by
  simp only [positiveRemoval_raw, Pigments.singletonFactor, Pigments.dot, Bool.not_not]

/-- The surviving decorated-cap coefficient is `r_(not s)`, including its sign. -/
theorem positiveRemoval_entry (s : Bool) :
    (positiveRemoval (P := P) (k := k)).val (circleState s (!s)) (strandState s) =
      (P.r (!s) : R) := by
  rw [positiveRemoval_factor, P.singletonFactor_eq, pow_two, mul_assoc,
    Units.mul_inv, mul_one]

/-- The actual negative insertion has the reflected decorated coefficient. -/
theorem negativeInsertion_entry (s : Bool) :
    (negativeInsertion (P := P) (k := k)).val (strandState s) (circleState s (!s)) =
      (P.r (!s) : R) := by
  simpa only [negativeInsertion_val, Matrix.transpose_apply] using
    positiveRemoval_entry (P := P) (k := k) s

/-- Equal pigments contribute zero to the decorated positive removal. -/
theorem positiveRemoval_equal_zero (s : Bool) :
    (positiveRemoval (P := P) (k := k)).val (circleState s s) (strandState s) = 0 := by
  simp only [positiveRemoval_raw, sub_self, zero_mul]

/-- Equal pigments likewise contribute zero to the decorated negative insertion. -/
theorem negativeInsertion_equal_zero (s : Bool) :
    (negativeInsertion (P := P) (k := k)).val (strandState s) (circleState s s) = 0 := by
  simpa only [negativeInsertion_val, Matrix.transpose_apply] using
    positiveRemoval_equal_zero (P := P) (k := k) s

end ExoticS4.Gl2.Tangle.FoamCat.RI
