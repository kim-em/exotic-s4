/- Orientation and Morse-phase constraints for the R10/k7 dictionary. -/
module

public import Mathlib.Basic.Real.Basic
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.DotDictionary
public import ExoticS4.Lib.Gl2.Tangle.Movie.R10

/-!
# What a geometric orientation dictionary must preserve

BHPW, `k7-bhpw.txt` l.805–824, orients the reference blue curve as the
boundary of the white regions. In an oriented plane this puts white on the
left. The local chart below compares an independent blue arrow with that
orientation. It defines the *normal-comparison convention*, not a functor
from oriented foams: red-completion cylinders and their signs still need to
be constructed (BHPW l.1136–1196).

We prove consequences for the actual shaded matrices. Reversing the
comparison dualizes a dot; dualizing a circle dot forces a compensating
cup/cap phase if the dotted sphere is to remain +1. For R1, the saddle and
sphere tests determine the dot coefficients after those phases are fixed.
The final theorem isolates the required relative phase for the two R10
placements. None of these tests identifies a geometric MM13 clip.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2

namespace DotConvention

/-- Reverse the normal comparison. At h=0 this negates the dot. -/
def flip : DotConvention → DotConvention
  | .ordinary => .dual
  | .dual => .ordinary

/-- Normal-comparison signs are involutive. -/
@[simp] theorem flip_flip (c : DotConvention) : c.flip.flip = c := by
  cases c <;> rfl

/-- At general h the dual dot is h-X (BHPW (2.12), l.532–536). -/
def dualValue {A : Type*} [Sub A] (h x : A) : A := h - x

/-- No extra sign is introduced by dualizing twice. -/
theorem dualValue_involutive {A : Type*} [AddCommGroup A] (h x : A) :
    dualValue h (dualValue h x) = x := by
  simp [dualValue]

end DotConvention

/-- Signed area of an ordered tangent/normal pair in the oriented diagram plane. -/
def normalArea (t w : ℝ × ℝ) : ℝ := t.1 * w.2 - t.2 * w.1

/-- A straight local oriented strand and a transverse vector into the white region.
The affine strand germ is `u ↦ p + u • tangent`; the selected white half-plane
has the sign of `normalArea tangent white`. No red surface is supplied here. -/
structure PlanarNormalChart where
  /-- Positive tangent for the independent blue orientation. -/
  tangent : ℝ × ℝ
  /-- Transverse vector pointing into the white side of the reference shading. -/
  white : ℝ × ℝ
  /-- White and black are on opposite open sides of the strand. -/
  transverse : normalArea tangent white ≠ 0

/-- An actual linear change of plane coordinates. Translation does not affect normals. -/
structure PlaneChange where
  /-- Upper left matrix entry. -/
  xx : ℝ
  /-- Upper right matrix entry. -/
  xy : ℝ
  /-- Lower left matrix entry. -/
  yx : ℝ
  /-- Lower right matrix entry. -/
  yy : ℝ

namespace PlaneChange

/-- The usual oriented determinant. -/
def det (A : PlaneChange) : ℝ := A.xx * A.yy - A.xy * A.yx

/-- Act on actual tangent and transverse vectors. -/
def map (A : PlaneChange) (v : ℝ × ℝ) : ℝ × ℝ :=
  (A.xx * v.1 + A.xy * v.2, A.yx * v.1 + A.yy * v.2)

/-- A coordinate change multiplies the oriented normal comparison by its determinant. -/
theorem normalArea_map (A : PlaneChange) (t w : ℝ × ℝ) :
    normalArea (A.map t) (A.map w) = A.det * normalArea t w := by
  dsimp [normalArea, map, det]; ring

end PlaneChange

namespace PlanarNormalChart

/-- Ordinary exactly when white is on the left of the actual positive tangent.
This computes a geometric normal comparison; realizing it by red foams remains open. -/
def convention (q : PlanarNormalChart) : DotConvention :=
  if 0 < normalArea q.tangent q.white then .ordinary else .dual

/-- Transport both vectors by a nonsingular coordinate change. -/
def map (q : PlanarNormalChart) (A : PlaneChange) (hA : A.det ≠ 0) :
    PlanarNormalChart :=
  ⟨A.map q.tangent, A.map q.white,
    by simpa only [PlaneChange.normalArea_map] using mul_ne_zero hA q.transverse⟩

/-- Every orientation-preserving affine chart change preserves the comparison.
For a planar isotopy, its derivative must be connected to the recut arc charts
by the independent geometric witness; a finite permutation is not such a witness. -/
theorem convention_map_pos (q : PlanarNormalChart) (A : PlaneChange) (hA : 0 < A.det) :
    (q.map A (ne_of_gt hA)).convention = q.convention := by
  simp only [convention, map, PlaneChange.normalArea_map, mul_pos_iff_of_pos_left hA]

/-- Reversing the tangent reverses its comparison with the fixed white side. -/
theorem normalArea_neg (t w : ℝ × ℝ) : normalArea (-t) w = -normalArea t w := by
  dsimp [normalArea]; ring

/-- Reverse the independent blue orientation while retaining its embedded strand. -/
def reverse (q : PlanarNormalChart) : PlanarNormalChart :=
  ⟨-q.tangent, q.white, by simpa only [normalArea_neg, neg_ne_zero] using q.transverse⟩

/-- A normal comparison changes to its dual under actual blue-arrow reversal. -/
theorem convention_reverse (q : PlanarNormalChart) :
    q.reverse.convention = q.convention.flip := by
  rcases lt_or_gt_of_ne q.transverse with h | h <;>
    simp [convention, reverse, normalArea_neg, h, not_lt_of_gt h, DotConvention.flip]

/-- Every orientation-reversing linear chart change toggles the convention.
This is a covariant spatial operation, independent of movie time. -/
theorem convention_map_neg (q : PlanarNormalChart) (A : PlaneChange) (hA : A.det < 0) :
    (q.map A (ne_of_lt hA)).convention = q.convention.flip := by
  rcases lt_or_gt_of_ne q.transverse with h | h <;>
    simp [convention, map, PlaneChange.normalArea_map, mul_pos_iff,
      hA, h, not_lt_of_gt hA, not_lt_of_gt h, DotConvention.flip]

end PlanarNormalChart

namespace Tangle.Web

variable {C E E' : Type} {R : Type*} [CommRing R]
  [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
  [Invertible (2 : R)] (P : Pigments R)

omit [DecidableEq E] in
/-- Reversing the normal comparison negates the actual shaded dot matrix. -/
theorem conventionDotMat_flip (W : Web C E) (c : DotConvention) (a : E) :
    W.conventionDotMat P c.flip a = -W.conventionDotMat P c a := by
  cases c <;> simp [DotConvention.flip, conventionDotMat]

omit [DecidableEq E] in
/-- Algebraic foam duality transposes these matrices and preserves the convention.
It cannot itself implement the toggled convention of a spatial reflection. -/
theorem conventionDotMat_transpose (W : Web C E) (c : DotConvention) (a : E) :
    (W.conventionDotMat P c a).transpose = W.conventionDotMat P c a := by
  cases c <;> simp only [conventionDotMat, dotMat, Matrix.transpose_neg,
    Matrix.diagonal_transpose]

omit [DecidableEq E] in
/-- The normal comparison for a spatial reflection requires the negative dot,
whereas algebraic duality alone preserves its diagonal matrix. -/
theorem conventionDotMat_mirror (W : Web C E) (a : E) (q : PlanarNormalChart)
    (A : PlaneChange) (hA : A.det < 0) :
    W.conventionDotMat P (q.map A (ne_of_lt hA)).convention a =
      -W.conventionDotMat P q.convention a := by
  rw [q.convention_map_neg A hA, conventionDotMat_flip]

/-- Marked-dot naturality for every actual recut cylinder once it is proved to
preserve both the marked pigment and the normal comparison. No geometric
preservation property is inferred from an arbitrary permutation of labels. -/
theorem Supported.conventionDotMat_of_eq {W : Web C E} {W' : Web C E'}
    {M : Matrix (E → Bool) (E' → Bool) R} (hM : Supported W W' M)
    (a : E) (b : E') (c c' : DotConvention) (hc : c = c')
    (hcolour : ∀ σ τ, M σ τ ≠ 0 → σ a = τ b) :
    W.conventionDotMat P c a ⬝ M = M ⬝ W'.conventionDotMat P c' b := by
  cases c <;> cases c' <;>
    simp_all [conventionDotMat, Matrix.neg_mul, Matrix.mul_neg,
      hM.dotMat_of_eq P a b hcolour]

/-- The computed renaming cylinder transports the same normal convention at
exactly the renamed marked arc. This is the relabel generator of mmB's recuts. -/
theorem conventionDotMat_relabel (W : Web C E) (e : E ≃ E') (a : E)
    (c : DotConvention) :
    W.conventionDotMat P c a ⬝ W.relabelMat e =
      W.relabelMat e ⬝ (W.relabel e).conventionDotMat P c (e a) :=
  (supported_relabelMat (R := R) W e).conventionDotMat_of_eq P a (e a) c c rfl
    (fun σ τ h => (congrFun
      (of_chi_mul_ne_zero (R := R) (x := 1)
        (p := W.Adm σ ∧ τ ∘ e = σ)
        (by simpa only [mul_one, relabelMat] using h)).2 a).symm)

/-- Subdivision preserves the normal comparison and pigment on each retained arc.
The actual cylinder is birth followed by saddle, not a supplied isomorphism. -/
theorem conventionDotMat_subdivide (W : Web C E) (a b : E) (c : DotConvention) :
    W.conventionDotMat P c b ⬝ W.insertMat a =
      W.insertMat a ⬝ (W.subdivide a).conventionDotMat P c (some b) :=
  (IsFoam.insertMat (P := P) (k := ℤ) W a).supported.conventionDotMat_of_eq
    P b (some b) c c rfl
    (fun σ τ h => (congrFun
      (of_chi_mul_ne_zero (R := R) (x := 1)
        (p := W.Adm σ ∧ τ = extend (σ a) σ)
        (by simpa only [mul_one, insertMat] using h)).2 (some b)).symm)

/-- The new arc inherits the convention of the subdivided arc; assigning a new
independent orientation bit to `none` would not describe a geometric recut. -/
theorem conventionDotMat_subdivide_new (W : Web C E) (a : E) (c : DotConvention) :
    W.conventionDotMat P c a ⬝ W.insertMat a =
      W.insertMat a ⬝ (W.subdivide a).conventionDotMat P c none :=
  (IsFoam.insertMat (P := P) (k := ℤ) W a).supported.conventionDotMat_of_eq
    P a none c c rfl
    (fun σ τ h => (congrFun
      (of_chi_mul_ne_zero (R := R) (x := 1)
        (p := W.Adm σ ∧ τ = extend (σ a) σ)
        (by simpa only [mul_one, insertMat] using h)).2 none).symm)

/-- Inverse subdivision transports the same retained dot. Thus subdivision,
inverse subdivision and relabeling all have explicit marked-dot squares. -/
theorem conventionDotMat_unsubdivide (W : Web C E) (a b : E) (c : DotConvention) :
    (W.subdivide a).conventionDotMat P c (some b) ⬝ (W.insertMat a).transpose =
      (W.insertMat a).transpose ⬝ W.conventionDotMat P c b := by
  simpa only [Matrix.transpose_mul, conventionDotMat_transpose] using
    congrArg Matrix.transpose (conventionDotMat_subdivide P W a b c).symm

/-- The saddle and sphere tests pass for actual normal pairs with negative
strand area and positive circle area. Realizing MWW's red-web resolution by
these particular normal pairs is an additional, unsolved geometric obligation. -/
theorem normal_r1_tests (W : Web C E) (a : E) (strand circle : PlanarNormalChart)
    (hs : normalArea strand.tangent strand.white < 0)
    (hc : 0 < normalArea circle.tangent circle.white) :
    W.birthMat P ⬝ (W.r1DotDecoration P strand.convention circle.convention a ⬝
      W.addCircle.saddleMat P (some a) none) = 0 ∧
    W.birthMat P ⬝ (W.r1DotDecoration P strand.convention circle.convention a ⬝
      W.deathMat P) = W.proj := by
  simpa only [PlanarNormalChart.convention, ite_true, ite_false, hc, not_lt_of_gt hs]
    using r1DotDecoration_tests P W a

/-- A Morse comparison phase acts on the existing matrix, with no new evaluator. -/
def phaseMat {I J : Type*} (negative : Bool) (M : Matrix I J R) : Matrix I J R :=
  if negative then -M else M

/-- Sphere normalization records the dot convention AND the cup/cap phases.
Dualizing the circle dot while keeping both Morse maps fixed gives -identity. -/
theorem phase_sphere (W : Web C E) (cup cap : Bool) (c : DotConvention) :
    phaseMat cup (W.birthMat P) ⬝
      (W.addCircle.conventionDotMat P c none ⬝ phaseMat cap (W.deathMat P)) =
      phaseMat (Bool.xor (Bool.xor cup cap) (c == .dual)) W.proj := by
  cases cup <;> cases cap <;> cases c <;>
    simp [phaseMat, conventionDotMat, Matrix.neg_mul, Matrix.mul_neg,
      ← Matrix.mul_assoc, birthMat_mul_dotMat_mul_deathMat]

/-- Two algebraic phase choices have identical dotted-sphere normalization.
The dot rule cannot choose between them; neither choice is geometrically realized here. -/
theorem dual_sphere_two_gauges (W : Web C E) :
    phaseMat true (W.birthMat P) ⬝
      (W.addCircle.conventionDotMat P .dual none ⬝ W.deathMat P) = W.proj ∧
    W.birthMat P ⬝
      (W.addCircle.conventionDotMat P .dual none ⬝ phaseMat true (W.deathMat P)) =
        W.proj := by
  constructor <;>
    simp [phaseMat, conventionDotMat, Matrix.neg_mul, Matrix.mul_neg,
      ← Matrix.mul_assoc, birthMat_mul_dotMat_mul_deathMat]

/-- A dualized dot with unchanged cup/cap has a genuinely different sphere map.
This rules out dot-only transport with fixed Morse maps and this +1 normalization,
including over rings with zero divisors. It does not prescribe which geometric
Morse map changes sign. -/
theorem dual_sphere_ne [Nontrivial R] (W : Web C E) :
    W.birthMat P ⬝ (W.addCircle.conventionDotMat P .dual none ⬝ W.deathMat P) ≠
      W.proj := by
  intro h
  have hn : -(W.proj : Matrix (E → Bool) (E → Bool) R) = W.proj := by
    simpa only [conventionDotMat, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc,
      birthMat_mul_dotMat_mul_deathMat] using h
  have he : -(1 : R) = 1 := by
    simpa only [Matrix.neg_apply, proj_apply_self,
      chi_pos (show W.Adm (fun _ => false) from fun _ _ => rfl)] using
      congrArg (fun M => M (fun _ => false) (fun _ => false)) hn
  exact Invertible.ne_zero (2 : R) (by linear_combination -he)

end Tangle.Web

namespace Tangle.MovieMove.R10

open CategoryTheory FoamCat

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)] {C : Type}

/-- A diagnostic phase on the computed R10 component. This is not an oriented
movie evaluator: the phase is an input whose geometric value must be proved. -/
def testPhase (negative : Bool) (X : FoamCat P k C) (a b : X.E) :
    X.shiftBy (-1) ⟶ X.shiftBy 1 :=
  if negative then -down X a b else down X a b

/-- Opposite phases reconcile the two raw placements. Geometry, not this identity,
must say which oriented event receives either phase. -/
theorem testPhase_opposite (p : Bool) (X : FoamCat P k C) (a b : X.E) :
    testPhase p X a b = testPhase (!p) X b a := by
  cases p <;> simp [testPhase, down_exchange X a b]

/-- Equal phases cannot reconcile the two placements at a nonzero pigment test. -/
theorem testPhase_same_ne [Nontrivial R] (p : Bool) (X : FoamCat P k C)
    (a b : X.E) (σ : X.E → Bool) (hσ : X.web.Adm σ) (h : σ a ≠ σ b) :
    testPhase p X a b ≠ testPhase p X b a := by
  cases p with
  | false => exact down_ne_exchange X a b σ hσ h
  | true => exact fun he => down_ne_exchange X a b σ hσ h (by
      simpa only [testPhase, ite_true, neg_neg] using congrArg Neg.neg he)

end Tangle.MovieMove.R10

end ExoticS4.Gl2
