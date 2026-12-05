/-
The algebraic dual-dot dictionary for MWW's gl₂ R1 decoration.
-/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.DotTransport

/-!
# Ordinary and dual dots in the sweep calculation

MWW arXiv:1907.12194, §3.3 (`k7-mww.txt`, lines 505–509), decorates with the
oriented polynomial `X+Y`. BHPW arXiv:1903.12194, equation (2.12)
(`k7-bhpw.txt`, lines 532–536), defines the dual dot as `h-X`, hence `-X` at
`h=0`. Its evaluation also exchanges the two dot eigenvalues (BHPW §2.5,
lines 716–721). We formalize this algebraic dictionary, without treating
reversal of an arrow alone as a proof that a dot must be dualized.

The two local tests are independent: the saddle kernel forces opposite dot
conventions, whereas the sphere coefficient fixes the circle dot's sign.
Together they select a dual strand dot and an ordinary circle dot, namely
`Y-X` in shaded coordinates. In particular, simply interpreting both of MWW's
dots as ordinary shaded dots is incompatible with the actual curl saddle.

A geometric comparison still has to show that MWW's strand dot is dual and
its circle dot ordinary in the chosen shaded presentation, including the
sign of the undotted cup/cap. No oriented-foam comparison functor or geometric
R1 clip is constructed here. This module reuses the existing kernel and
normalization calculations and defines no new Reidemeister maps.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2

/-- Whether a geometric dot is compared with an ordinary shaded dot or its BHPW dual.
This is comparison data, not an orientation or a geometric comparison certificate. -/
inductive DotConvention
  | ordinary
  | dual
  deriving DecidableEq

namespace Pigments

variable {R : Type*} [CommRing R] (P : Pigments R)

/-- Exchanging pigments negates the dot eigenvalue (BHPW (2.12), at `h=0`). -/
theorem sq_not (s : Bool) : (P.r (!s) : R) ^ 2 = -(P.r s : R) ^ 2 := by
  cases s <;> simp only [Bool.not_false, Bool.not_true]
  all_goals linear_combination P.sq_add_sq

/-- The BHPW dual dot is pigment complementation, not an independent eigenvalue. -/
theorem dot_complement {E : Type*} [Invertible (2 : R)] (a : E) (σ : E → Bool) :
    P.dot a (fun p => !σ p) = -P.dot a σ := by
  simp only [dot, sq_not, mul_neg]

end Pigments

namespace Tangle.Web

variable {C E : Type} {R : Type*} [CommRing R] [Fintype E] [DecidableEq E]
  [Invertible (2 : R)] (P : Pigments R)

/-- Evaluate an ordinary or dual dot in the actual shaded matrix lattice, at `h=0`. -/
def conventionDotMat (W : Web C E) (c : DotConvention) (a : E) :
    Matrix (E → Bool) (E → Bool) R :=
  match c with
  | .ordinary => W.dotMat P a
  | .dual => -W.dotMat P a

omit [DecidableEq E] in
/-- The dual matrix evaluates the same dot after complementing the pigment labels. -/
theorem conventionDotMat_dual_eq (W : Web C E) (a : E) :
    W.conventionDotMat P .dual a =
      Matrix.diagonal (fun σ => chi (W.Adm σ) * P.dot a (fun p => !σ p)) := by
  simp only [conventionDotMat, Pigments.dot_complement, mul_neg, Matrix.diagonal_neg, dotMat]

/-- The gl₂ polynomial `X+Y` after supplying each dot's comparison convention.
The first convention belongs to the old strand and the second to the added circle. -/
def r1DotDecoration (W : Web C E) (strand circle : DotConvention) (a : E) :
    Matrix (Option E → Bool) (Option E → Bool) R :=
  W.addCircle.conventionDotMat P strand (some a) +
    W.addCircle.conventionDotMat P circle none

omit [DecidableEq E] in
/-- A dual strand dot and ordinary circle dot turn MWW's `X+Y` into shaded `Y-X`.
The geometric identification of these two conventions is a separate obligation. -/
theorem r1DotDecoration_dual_ordinary (W : Web C E) (a : E) :
    W.r1DotDecoration P .dual .ordinary a =
      W.addCircle.dotMat P none - W.addCircle.dotMat P (some a) := by
  simp only [r1DotDecoration, conventionDotMat, neg_add_eq_sub]

/-- Arbitrary linear dot coefficients, for classifying the two independent R1 tests.
These are matrices over `R`; lattice coefficients must additionally come from `k`. -/
def r1LinearDecoration (W : Web C E) (u v : R) (a : E) :
    Matrix (Option E → Bool) (Option E → Bool) R :=
  u • W.addCircle.dotMat P (some a) + v • W.addCircle.dotMat P none

/-- The sphere sees only the circle coefficient; this alone cannot detect the R1 sign. -/
theorem r1LinearDecoration_normalization (W : Web C E) (u v : R) (a : E) :
    W.birthMat P ⬝ (W.r1LinearDecoration P u v a ⬝ W.deathMat P) = v • W.proj := by
  simp only [r1LinearDecoration, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, ← Matrix.mul_assoc, birthMat_dotMat_some_deathMat,
    birthMat_mul_dotMat_mul_deathMat, smul_zero, zero_add]

/-- Retaining the circle pigment detects the sum of the two coefficients.
This is the information lost by the sphere computation (MWW lines 505–509). -/
theorem r1LinearDecoration_saddle_entry (W : Web C E) (u v : R) (a : E) (s : Bool) :
    (W.birthMat P ⬝ (W.r1LinearDecoration P u v a ⬝
      W.addCircle.saddleMat P (some a) none)) (fun _ => s) (fun _ => s) =
        (u + v) * ⅟2 * (P.r s : R) ^ 2 := by
  simp only [r1LinearDecoration, Matrix.add_mul, Matrix.smul_mul, dotMat, saddleMat,
    Matrix.diagonal_mul_diagonal, Matrix.mul_add, Matrix.mul_smul]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal, birthMat,
    Function.comp_def, eq_self, and_true,
    chi_pos (show W.Adm (fun _ => s) from fun _ _ => rfl),
    chi_pos (show W.addCircle.Adm (fun _ => s) from fun _ _ => rfl), one_mul,
    Pigments.dot, smul_eq_mul]
  linear_combination (u + v) * ⅟(2 : R) * (P.r s : R) ^ 2 * (Units.inv_mul (P.r s))

/-- A decorated cup can kill the curl saddle only when its dot coefficients sum to zero.
The unit pigment detects this even over rings with zero divisors. -/
theorem r1LinearDecoration_kernel_coeff (W : Web C E) (u v : R) (a : E)
    (h : W.birthMat P ⬝ (W.r1LinearDecoration P u v a ⬝
      W.addCircle.saddleMat P (some a) none) = 0) : u + v = 0 := by
  exact (isUnit_of_invertible (⅟(2 : R))).mul_left_eq_zero.mp
    (((P.r false).isUnit.pow 2).mul_left_eq_zero.mp
      ((r1LinearDecoration_saddle_entry P W u v a false).symm.trans
        (congrArg (fun M => M (fun _ => false) (fun _ => false)) h)))

/-- The normalization to +identity forces circle coefficient +1. -/
theorem r1LinearDecoration_normalization_coeff (W : Web C E) (u v : R) (a : E)
    (h : W.birthMat P ⬝ (W.r1LinearDecoration P u v a ⬝ W.deathMat P) = W.proj) :
    v = 1 := by
  simpa only [Matrix.smul_apply, proj_apply_self,
    chi_pos (show W.Adm (fun _ => false) from fun _ _ => rfl), smul_eq_mul, mul_one] using
    congrArg (fun M => M (fun _ => false) (fun _ => false))
      ((r1LinearDecoration_normalization P W u v a).symm.trans h)

/-- The two tests together force the relative and overall R1 signs: `u=-1`, `v=1`.
The sphere test by itself leaves `u` completely undetermined. -/
theorem r1LinearDecoration_unique (W : Web C E) (u v : R) (a : E)
    (hkernel : W.birthMat P ⬝ (W.r1LinearDecoration P u v a ⬝
      W.addCircle.saddleMat P (some a) none) = 0)
    (hnorm : W.birthMat P ⬝ (W.r1LinearDecoration P u v a ⬝ W.deathMat P) = W.proj) :
    u = -1 ∧ v = 1 := by
  exact ⟨(add_eq_zero_iff_eq_neg.mp (r1LinearDecoration_kernel_coeff P W u v a hkernel)).trans
    (congrArg Neg.neg (r1LinearDecoration_normalization_coeff P W u v a hnorm)),
    r1LinearDecoration_normalization_coeff P W u v a hnorm⟩

/-- With the comparison conventions established geometrically, the translated `X+Y`
passes both independent R1 tests, before specialization of `T`. -/
theorem r1DotDecoration_tests (W : Web C E) (a : E) :
    W.birthMat P ⬝ (W.r1DotDecoration P .dual .ordinary a ⬝
      W.addCircle.saddleMat P (some a) none) = 0 ∧
    W.birthMat P ⬝ (W.r1DotDecoration P .dual .ordinary a ⬝ W.deathMat P) = W.proj := by
  exact ⟨by simpa only [r1DotDecoration_dual_ordinary, ← Matrix.mul_assoc] using
      decoratedCup_saddleMat P W a,
    by simpa only [r1DotDecoration_dual_ordinary] using cup_shadedDecoratedCap P W a⟩

/-- The reflected old-strand dot slide, used to compare with the rmaps cap correction. -/
theorem deathMat_dotMat_some (W : Web C E) (a : E) :
    W.addCircle.dotMat P (some a) ⬝ W.deathMat P = W.deathMat P ⬝ W.dotMat P a := by
  simpa only [Matrix.transpose_mul, dotMat, Matrix.diagonal_transpose,
    show (W.birthMat P).transpose = W.deathMat P from rfl] using
    congrArg Matrix.transpose (birthMat_dotMat_some P W a)

/-- The translated MWW cap decoration is exactly the rmaps dotted-cap minus core-dot
correction, before the actual curl's relabelling/subdivision cylinders
(`Reidemeister/One.lean`, `positiveCurlProjectionFoam`). -/
theorem r1DotDecoration_cap_correction (W : Web C E) (a : E) :
    W.r1DotDecoration P .dual .ordinary a ⬝ W.deathMat P =
      W.addCircle.dotMat P none ⬝ W.deathMat P - W.deathMat P ⬝ W.dotMat P a := by
  rw [r1DotDecoration_dual_ordinary, Matrix.sub_mul, deathMat_dotMat_some]

/-- The analogous rmaps dotted-cup minus core-dot correction, before the actual curl's
presentation cylinders (`Reidemeister/One.lean`, `negativeCurlInclusionFoam`). -/
theorem r1DotDecoration_cup_correction (W : Web C E) (a : E) :
    W.birthMat P ⬝ W.r1DotDecoration P .dual .ordinary a =
      W.birthMat P ⬝ W.addCircle.dotMat P none - W.dotMat P a ⬝ W.birthMat P := by
  rw [r1DotDecoration_dual_ordinary, Matrix.mul_sub, birthMat_dotMat_some]

end Tangle.Web

end ExoticS4.Gl2
