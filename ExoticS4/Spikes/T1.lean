/- Closed detectors for the signed downward MM13 entries. -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.R10Comparison

/-!
# Detecting the downward MM13 phase

Close each through arc by its own cup and cap, with an exterior dot on the
right cap. This is the two-disk detector of BHPW §4.2, lines 1150–1155 and
1183–1185, in the shaded foam lattice. The closed test uses ordinary cups and
caps; the oriented comparison on the inserted circle uses the dot and cap
conventions in BHPW Example 4.4. See `blueprint/spikes/T1.md` for the bordered
comparison and the scope of the calculation on ETW's simple resolutions.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Gl2.Tangle.MovieMove.R10

open CategoryTheory FoamCat Web

/-- Before the branch event the two regular tips point up. At `y = 0`
in the MM13 graph of S8 §2.4, the height is `-x²+s*x` and the vertical
component of the projected oriented level tangent is `x*(2*x-s)`. -/
theorem beforeCurl_tangent_up (s x t : ℝ) (ht : t < 0) (h : t = -x ^ 2 + s * x) :
    0 < x * (2 * x - s) := by
  nlinarith [sq_nonneg x]

/-- The rightmost tip of the left circle points down, with white to its west. -/
theorem leftCurl_tip_dual (s x : ℝ) (hx : 0 < x) (hs : x < s / 2) :
    normalArea (0, x * (2 * x - s)) (-1, 0) < 0 := by
  simpa [normalArea] using mul_neg_of_pos_of_neg hx (show 2 * x - s < 0 by linarith)

/-- The leftmost tip of the right circle points down, with white to its east. -/
theorem rightCurl_tip_ordinary (s x : ℝ) (hx : x < 0) (hs : s / 2 < x) :
    0 < normalArea (0, x * (2 * x - s)) (1, 0) := by
  simpa [normalArea] using neg_pos.mpr (mul_neg_of_neg_of_pos hx (show 0 < 2 * x - s by linarith))

variable {R : Type} [CommRing R] (P : Pigments R) [Invertible (2 : R)]

variable {C E : Type} [Fintype E] [DecidableEq E]

/-- Close two bare circles, with exactly one exterior dot on the right.
The old circle has label `some none` and the right circle has label `none`. -/
def closeOnRight (W : Web C E)
    (M : Matrix (Option (Option E) → Bool) (Option (Option E) → Bool) R) :
    Matrix (E → Bool) (E → Bool) R :=
  W.birthMat P ⬝
    (((W.addCircle.birthMat P ⬝ M) ⬝ W.addCircle.addCircle.dotMat P none) ⬝
      W.addCircle.deathMat P) ⬝ W.deathMat P

/-- With an interior dot on the left, the detecting closure has two once-dotted spheres. -/
theorem closeOnRight_leftDot (W : Web C E) :
    closeOnRight P W (W.addCircle.addCircle.dotMat P (some none)) = W.proj := by
  simp only [closeOnRight, birthMat_dotMat_some, Matrix.mul_assoc (W.addCircle.dotMat P none),
    birthMat_mul_dotMat_mul_deathMat, (supported_dotMat P W.addCircle none).mul_proj]

/-- With an interior dot on the right, the closure has an undotted left sphere. -/
theorem closeOnRight_rightDot (W : Web C E) :
    closeOnRight P W (W.addCircle.addCircle.dotMat P none) = 0 := by
  simp only [closeOnRight, birthMat_mul_dotMat_mul_dotMat_mul_deathMat,
    Matrix.mul_zero, Matrix.zero_mul]

/-- The same detecting closure is linear in the interior dot difference. -/
theorem closeOnRight_sub (W : Web C E)
    (M N : Matrix (Option (Option E) → Bool) (Option (Option E) → Bool) R) :
    closeOnRight P W (M - N) = closeOnRight P W M - closeOnRight P W N := by
  simp only [closeOnRight, Matrix.mul_sub, Matrix.sub_mul]

private theorem closeOnRight_neg (W : Web C E)
    (M : Matrix (Option (Option E) → Bool) (Option (Option E) → Bool) R) :
    closeOnRight P W (-M) = -closeOnRight P W M := by
  simp only [closeOnRight, Matrix.mul_neg, Matrix.neg_mul]

private theorem sub_val {k : Type} [CommRing k] [Algebra k R]
    {X Y : FoamCat P k C} (f g : X ⟶ Y) : (f - g).val = f.val - g.val := rfl

/-- Closing the raw left and right composites gives opposite scalars in the
same exterior. The two components are reduced separately to dot differences. -/
theorem closeOnRight_raw {k : Type} [CommRing k] [Algebra k R] (Y : FoamCat P k C) :
    let X := Y.circleObject.circleObject
    closeOnRight P Y.web (down X (some none) none).val = -Y.web.proj ∧
      closeOnRight P Y.web (down X none (some none)).val = Y.web.proj := by
  constructor <;> rw [down_eq, sub_val]
  all_goals simp only [dot, homMk_val, circleObject]
  · rw [closeOnRight_sub, closeOnRight_rightDot, closeOnRight_leftDot, zero_sub]
  · rw [closeOnRight_sub, closeOnRight_leftDot, closeOnRight_rightDot, sub_zero]

/-- The closure evaluates each candidate transported path before using the movie
equality. Its two numerator values are both the vacuum cylinder. -/
theorem closeOnRight_compared {k : Type} [CommRing k] [Algebra k R] (Y : FoamCat P k C) :
    let X := Y.circleObject.circleObject
    closeOnRight P Y.web (downComparison X (some none) none false).val = Y.web.proj ∧
      closeOnRight P Y.web (downComparison X (some none) none true).val = Y.web.proj := by
  constructor
  · dsimp only [downComparison]
    rw [insertionComparison_left, Preadditive.neg_comp, ← down, neg_val,
      closeOnRight_neg, (closeOnRight_raw P Y).1, neg_neg]
  · dsimp only [downComparison]
    rw [insertionComparison_right, ← down, (closeOnRight_raw P Y).2]

/-- Use the left curl circle's comparison again for the dotted sphere.
Its cap has phase −1, as detected by closing against the comparison of a dotted cup
(BHPW lines 1172–1185 and 490–492). -/
theorem comparedLeftSphere {k : Type} [CommRing k] [Algebra k R] (X : FoamCat P k C) :
    (X.circleDotCup ≫ (circleComparisonIso X false).hom) ≫ (-X.circleCap) =
      𝟙 (X.shiftBy (-1)) := by
  simp only [circleComparisonIso, (chart_conventions false).2, Bool.false_eq_true, ite_false,
    reversedCircleIso, circleDotCup_reversedCircle, Preadditive.neg_comp, Preadditive.comp_neg,
    neg_neg, circleDotCup_cap]

/-- A dot on the inserted arc in the recut collar has the original normal convention.
Removing the recut leaves exactly the original marked cylinder, even for a dual dot. -/
theorem recut_markedCylinder (W : Web C E) (a : E) (c : DotConvention) :
    W.insertMat a ⬝ ((W.subdivide a).conventionDotMat P c none ⬝ (W.insertMat a).transpose) =
      W.conventionDotMat P c a := by
  rw [← Matrix.mul_assoc, ← conventionDotMat_subdivide_new, Matrix.mul_assoc,
    insertMat_mul_transpose]
  cases c <;> simp only [conventionDotMat, Matrix.neg_mul, (supported_dotMat P W a).mul_proj]

end ExoticS4.Gl2.Tangle.MovieMove.R10
