module

public import ExoticS4.Lib.Gluing.SweepAlgebra.SquareRootDescent

/-!
# Two translates of the vacuum for a cyclic sweep

For a primitive annular generator, the two vacuum lifts have displacement
zero and one. The trace of an oriented loop shifts the lift, and powers of
the determinant correct the displacement by even integers
(F l.2457–2468, 2612–2619, 2704–2710).
-/

@[expose] public section

namespace ExoticS4.SweepAlgebra.SingleLiftedAnnulus

open Matrix

variable {R : Type*} [CommRing R]

/-- The matrix factor for a positive turn, with rows indexed by target lifts
and columns by source lifts. The arrow from lift one to lift zero requires
an inverse determinant (F l.2612–2619, 2704–2710). -/
def translation (D : Rˣ) : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![0, (↑D⁻¹ : R); 1, 0]
  inv := !![0, 1; (↑D : R), 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]


/-- A homogeneous coefficient multiplied by the translation for its winding.
The inverse powers retain the orientation of the original trace
(F l.2467–2468, 2704–2710). -/
def translate (D : Rˣ) (n : ℤ) (r : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.scalar (Fin 2) r * (↑(translation D ^ n) : Matrix (Fin 2) (Fin 2) R)

private theorem translate_mul (D : Rˣ) (m n : ℤ) (r s : R) :
    translate D m r * translate D n s = translate D (m + n) (r * s) := by
  rw [translate, translate, translate, _root_.zpow_add, Units.val_mul, map_mul,
    (Matrix.scalar_commute s (fun x => Commute.all s x) _).symm.mul_mul_mul_comm]

private theorem translation_sq (D : Rˣ) :
    translation D ^ (2 : ℤ) = (Units.map (Matrix.scalar (Fin 2)).toMonoidHom) D⁻¹ := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [zpow_ofNat, pow_two, translation, Matrix.mul_apply, Fin.sum_univ_two]

private theorem translation_even (D : Rˣ) (m : ℤ) :
    (↑(translation D ^ (2 * m)) : Matrix (Fin 2) (Fin 2) R) =
      Matrix.scalar (Fin 2) (↑(D ^ (-m)) : R) := by
  rw [_root_.zpow_mul, translation_sq, ← map_zpow, _root_.inv_zpow, ← _root_.zpow_neg]
  rfl

/-- An even winding stays at the same lift and uses the indicated inverse
power of the determinant (F l.2612–2619, 2704–2710). -/
theorem translate_even (D : Rˣ) (m : ℤ) (r : R) :
    translate D (2 * m) r = Matrix.scalar (Fin 2) (r * (↑(D ^ (-m)) : R)) := by
  rw [translate, translation_even, map_mul]

/-- An odd winding exchanges the lifts. From lift zero to lift one the
determinant exponent is `-m`, and from lift one to lift zero it is
`-m-1`. These exponents give the displacements `1` and `-1`,
respectively (F l.2612–2619, 2704–2710). -/
theorem translate_odd (D : Rˣ) (m : ℤ) (r : R) :
    translate D (2 * m + 1) r =
      !![0, r * (↑(D ^ (-m - 1)) : R); r * (↑(D ^ (-m)) : R), 0] := by
  rw [translate, _root_.zpow_add, Units.val_mul, translation_even, zpow_one, ← mul_assoc,
    ← map_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [translation, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg,
      _root_.zpow_add, mul_assoc]

/-- The product of the two oriented insertions is the scalar diagonal, with
the original paired trace at the distinguished vacuum (F l.2467–2468, 2704–2710). -/
theorem translate_pair (D : Rˣ) (n : ℤ) (r s : R) :
    translate D n r * translate D (-n) s = Matrix.scalar (Fin 2) (r * s) := by
  rw [translate_mul, add_neg_cancel]; simp [translate]

/-- Compression to the first lift is performed after composing the two
oriented insertions (F l.2467–2468, 2704–2710). -/
theorem translate_pair_apply_zero (D : Rˣ) (n : ℤ) (r s : R) :
    (translate D n r * translate D (-n) s) 0 0 = r * s := by
  simp [translate_pair, Matrix.scalar_apply]

private theorem translate_add (D : Rˣ) (n : ℤ) (r s : R) :
    translate D n (r + s) = translate D n r + translate D n s := by
  simp only [translate, map_add, add_mul]

private theorem translate_sub (D : Rˣ) (n : ℤ) (r s : R) :
    translate D n (r - s) = translate D n r - translate D n s := by
  simp only [translate, map_sub, sub_mul]

/-- On the two translated vacua, each annular trace coefficient retains
its winding before the determinant correction is applied (F l.2457–2468). -/
def trace (T : RankTwoTrace (Multiplicative ℤ) R) (D : Rˣ) (n : ℤ) :
    Matrix (Fin 2) (Fin 2) R :=
  translate D n (T.trace (Multiplicative.ofAdd n))

/-- The normalized annular trace at winding zero of the trivial loop
is twice the identity of the enlarged vacuum (F l.2462). -/
theorem trace_zero (T : RankTwoTrace (Multiplicative ℤ) R) (D : Rˣ) :
    trace T D 0 = 2 := by
  simp only [trace, ofAdd_zero, T.one, translate, zpow_zero, Units.val_one,
    mul_one, map_ofNat]

/-- For a cyclic group the translated trace entries commute
(F l.2460–2462). -/
theorem trace_commute (T : RankTwoTrace (Multiplicative ℤ) R) (D : Rˣ) (m n : ℤ) :
    Commute (trace T D m) (trace T D n) := by
  simp only [Commute, SemiconjBy, trace, translate_mul, add_comm m n,
    mul_comm (T.trace (Multiplicative.ofAdd m))]

/-- Each of the six terms of the polarized relation has the same winding
and therefore the same matrix translation factor (F l.2462–2464). -/
theorem trace_polarized (T : RankTwoTrace (Multiplicative ℤ) R) (D : Rˣ) (a b c : ℤ) :
    trace T D a * trace T D b * trace T D c -
      trace T D a * trace T D (b + c) - trace T D b * trace T D (c + a) -
      trace T D c * trace T D (a + b) + trace T D (a + b + c) + trace T D (a + c + b) = 0 := by
  have h := congrArg (translate D (a + b + c))
    (T.polarized (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) (Multiplicative.ofAdd c))
  simp only [trace, translate_mul, ofAdd_add]
  simpa only [translate_add, translate_sub,
    show a + (b + c) = a + b + c by omega, show b + (c + a) = a + b + c by omega,
    show c + (a + b) = a + b + c by omega, show a + c + b = a + b + c by omega,
    show translate D (a + b + c) 0 = 0 by simp [translate]] using h

/-- An odd sweep has zero compression to the original vacuum. The
paired sweep can have nonzero compression because composition uses
the other lift as its intermediate object (F l.2467–2468, 2704–2710). -/
theorem trace_odd_apply_zero (T : RankTwoTrace (Multiplicative ℤ) R) (D : Rˣ) (m : ℤ) :
    trace T D (2 * m + 1) 0 0 = 0 := by
  simp [trace, translate_odd]

private theorem detHom_eq_pow [Invertible (2 : R)]
    (T : RankTwoTrace (Multiplicative ℤ) R) (n : ℤ) :
    T.detHom (Multiplicative.ofAdd n) = T.detHom (Multiplicative.ofAdd 1) ^ n := by
  rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]

/-- The corrected traces obey the determinant-one skein recurrence.
The correction for the term with winding `m-n` absorbs the original
factor `d(n)` (F l.2612–2619). -/
theorem trace_skein [Invertible (2 : R)] (T : RankTwoTrace (Multiplicative ℤ) R) (m n : ℤ) :
    let D := T.detHom (Multiplicative.ofAdd 1)
    trace T D m * trace T D n = trace T D (m + n) + trace T D (m - n) := by
  let D := T.detHom (Multiplicative.ofAdd 1)
  have hrec := T.recurrence (Multiplicative.ofAdd (m - n)) (Multiplicative.ofAdd n)
  rw [← ofAdd_add, ← ofAdd_add, sub_add_cancel] at hrec
  have hrewrite :
      T.trace (Multiplicative.ofAdd m) * T.trace (Multiplicative.ofAdd n) =
      T.trace (Multiplicative.ofAdd (m + n)) +
        (↑(D ^ n) : R) * T.trace (Multiplicative.ofAdd (m - n)) := by
    rw [← detHom_eq_pow, RankTwoTrace.detHom_val]
    linear_combination -hrec
  have htranslate (r : R) :
      translate D (m + n) ((↑(D ^ n) : R) * r) = translate D (m - n) r := by
    rw [show m + n = 2 * n + (m - n) by omega, ← translate_mul,
      translate_even, _root_.zpow_neg, Units.mul_inv, map_one, one_mul]
  change trace T D m * trace T D n = trace T D (m + n) + trace T D (m - n)
  rw [trace, trace, translate_mul, hrewrite, translate_add, htranslate]
  rfl

/-- Correcting by the determinant of the annular generator makes the
determinant numerator of every translated trace twice the identity
(F l.2612–2619). -/
theorem trace_twiceDet [Invertible (2 : R)] (T : RankTwoTrace (Multiplicative ℤ) R) (n : ℤ) :
    let D := T.detHom (Multiplicative.ofAdd 1)
    trace T D n ^ 2 - trace T D (2 * n) = 2 := by
  let D := T.detHom (Multiplicative.ofAdd 1)
  have hD : D ^ n = T.detHom (Multiplicative.ofAdd n) := (detHom_eq_pow T n).symm
  have hcancel : T.det (Multiplicative.ofAdd n) * (↑(D ^ (-n)) : R) = 1 := by
    rw [_root_.zpow_neg, ← RankTwoTrace.detHom_val, ← hD, Units.mul_inv]
  change trace T D n ^ 2 - trace T D (2 * n) = 2
  simp only [trace, pow_two, translate_mul, two_mul n, ← translate_sub]
  rw [← two_mul n, translate_even,
    show Multiplicative.ofAdd (2 * n) = Multiplicative.ofAdd n * Multiplicative.ofAdd n by
      rw [two_mul, ofAdd_add],
    ← pow_two, ← RankTwoTrace.twiceDet, ← T.two_mul_det, mul_assoc, hcancel, mul_one,
    map_ofNat]

section Displacement

open DirectSum

variable [Algebra ℚ R] (G : ℤ → Submodule ℚ R) [GradedRing G]

/-- The determinant of a trace of displacement `n` has displacement `2n`.
Both terms in the determinant numerator have that displacement, and
division by two is scalar multiplication (F l.2612–2618, 2704–2710). -/
theorem det_mem [Invertible (2 : R)] (T : RankTwoTrace (Multiplicative ℤ) R) (n : ℤ)
    (h : ∀ j : ℤ, T.trace (Multiplicative.ofAdd j) ∈ G j) :
    T.det (Multiplicative.ofAdd n) ∈ G (n + n) := by
  have hhalf : ⅟(2 : R) = algebraMap ℚ R (1 / 2) := by
    apply invOf_eq_right_inv
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  rw [RankTwoTrace.det, hhalf, ← Algebra.smul_def, RankTwoTrace.twiceDet, pow_two, ← ofAdd_add]
  exact (G _).smul_mem (1 / 2) ((G _).sub_mem (SetLike.mul_mem_graded (h n) (h n)) (h _))

private theorem unit_inv_mem {D : Rˣ} {d : ℤ} (hD : (D : R) ∈ G d) :
    (↑D⁻¹ : R) ∈ G (-d) := by
  have h := coe_decompose_mul_add_of_left_mem G (b := (↑D⁻¹ : R)) (j := -d) hD
  rw [Units.mul_inv, add_neg_cancel, decompose_of_mem_same G (SetLike.one_mem_graded G)] at h
  have he := D.isUnit.mul_left_cancel (h.symm.trans D.mul_inv.symm)
  exact he ▸ (decompose G (↑D⁻¹ : R) (-d)).property

private theorem unit_zpow_mem {D : Rˣ} {d : ℤ} (hD : (D : R) ∈ G d) (m : ℤ) :
    (↑(D ^ m) : R) ∈ G (d * m) := by
  induction m using Int.induction_on with
  | zero => simpa only [zpow_zero, Units.val_one, mul_zero] using SetLike.one_mem_graded G
  | succ n ih =>
    rw [_root_.zpow_add, zpow_one, Units.val_mul, mul_add, mul_one]
    exact SetLike.mul_mem_graded ih hD
  | pred n ih =>
    rw [sub_eq_add_neg, _root_.zpow_add, _root_.zpow_neg_one, Units.val_mul, mul_add]
    simp only [mul_neg, mul_one] at ih ⊢
    exact SetLike.mul_mem_graded ih (unit_inv_mem G hD)

/-- Every matrix entry belongs to the Hom component whose displacement is
target minus source. The two rows are the original lift and its translate
by one (F l.971–983, 2704–2710). -/
theorem translate_mem {D : Rˣ} {r : R} {n : ℤ} (hD : (D : R) ∈ G 2) (hr : r ∈ G n)
    (i j : Fin 2) : translate D n r i j ∈ G ((i.val : ℤ) - (j.val : ℤ)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
  rcases hm with rfl | rfl
  · have h := SetLike.mul_mem_graded hr (unit_zpow_mem G hD (-m))
    rw [show 2 * m + 2 * (-m) = 0 by omega] at h
    rw [translate_even]
    by_cases hij : i = j
    · subst j
      simpa [Matrix.scalar_apply] using h
    · simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij]
  · have hup := SetLike.mul_mem_graded hr (unit_zpow_mem G hD (-m - 1))
    have hdown := SetLike.mul_mem_graded hr (unit_zpow_mem G hD (-m))
    rw [show 2 * m + 1 + 2 * (-m - 1) = -1 by omega] at hup
    rw [show 2 * m + 1 + 2 * (-m) = 1 by omega] at hdown
    rw [translate_odd]
    fin_cases i <;> fin_cases j
    · exact (G _).zero_mem
    · exact hup
    · exact hdown
    · exact (G _).zero_mem

/-- Using the actual determinant unit of the primitive annular trace,
each normalized entry has the displacement of its two specified lifts
(F l.2612–2619, 2704–2710). -/
theorem trace_mem [Invertible (2 : R)] (T : RankTwoTrace (Multiplicative ℤ) R)
    (h : ∀ n : ℤ, T.trace (Multiplicative.ofAdd n) ∈ G n) (n : ℤ) (i j : Fin 2) :
    trace T (T.detHom (Multiplicative.ofAdd 1)) n i j ∈ G ((i.val : ℤ) - (j.val : ℤ)) :=
  translate_mem G (by simpa using det_mem G T 1 h) (h n) i j

end Displacement

end ExoticS4.SweepAlgebra.SingleLiftedAnnulus
