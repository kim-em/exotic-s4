/- Smooth square arcs with fixed radial collars (F l.1189–1195, 1281–1282). -/
module

public import ExoticS4.Lib.Movie.SquareCollarCoefficient

/-!
# Both planar smoothings with fixed radial collars

The original adjacent port pairings are unchanged. The coefficient is
linear at one end and zero at the other on fixed parameter intervals.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti Topology
open scoped ContDiff

/-- A smoothing arc agreeing with radial segments near both original
ports (F l.1189–1195, 1281–1282). -/
def squareCollaredArc (a : ℝ × ℝ) (δ : ℝ) (oriented : Bool) (i : Fin 2)
    (t : ℝ) : ℝ × ℝ :=
  a + (δ * squareCollarCoefficient (1 - t)) • squareOutward (squareSmoothingStart i) +
    (δ * squareCollarCoefficient t) •
      squareOutward (squareSmoothingMate oriented (squareSmoothingStart i))

/-- The continuation is smooth at both collar joins
(F l.1189–1195, 1281–1282). -/
theorem contDiff_squareCollaredArc (a : ℝ × ℝ) (δ : ℝ) (oriented : Bool) (i : Fin 2) :
    ContDiff ℝ ∞ (squareCollaredArc a δ oriented i) :=
  contDiff_const.add ((contDiff_const.mul
    (contDiff_squareCollarCoefficient.comp (contDiff_const.sub contDiff_id))).smul contDiff_const)
    |>.add ((contDiff_const.mul contDiff_squareCollarCoefficient).smul contDiff_const)

/-- An entire initial neighborhood is the unchanged radial branch
(F l.1189–1195, 1281–1282). -/
theorem squareCollaredArc_initial (a : ℝ × ℝ) (δ : ℝ) (oriented : Bool) (i : Fin 2)
    {t : ℝ} (ht : t ≤ 1 / 4) :
    squareCollaredArc a δ oriented i t =
      a + (δ * (1 - t)) • squareOutward (squareSmoothingStart i) := by
  simp [squareCollaredArc, squareCollarCoefficient_zero ht,
    squareCollarCoefficient_eq (t := 1 - t) (by linarith)]

/-- An entire final neighborhood is the unchanged radial branch
(F l.1189–1195, 1281–1282). -/
theorem squareCollaredArc_final (a : ℝ × ℝ) (δ : ℝ) (oriented : Bool) (i : Fin 2)
    {t : ℝ} (ht : 3 / 4 ≤ t) :
    squareCollaredArc a δ oriented i t =
      a + (δ * t) • squareOutward (squareSmoothingMate oriented (squareSmoothingStart i)) := by
  simp [squareCollaredArc, squareCollarCoefficient_zero (t := 1 - t) (by linarith),
    squareCollarCoefficient_eq (by linarith : 1 / 2 ≤ t)]

/-- The initial endpoint is the exact original even port
(F l.1189–1195, 1281–1282). -/
theorem squareCollaredArc_zero (a : ℝ × ℝ) (δ : ℝ) (oriented : Bool) (i : Fin 2) :
    squareCollaredArc a δ oriented i 0 = squarePort a δ (squareSmoothingStart i) := by
  simpa using (squareCollaredArc_initial a δ oriented i (t := 0) (by norm_num)).trans
    (by simpa using (squarePort_eq_add_smul a δ (squareSmoothingStart i)).symm)

/-- The final endpoint is the exact original adjacent odd port
(F l.1189–1195, 1281–1282). -/
theorem squareCollaredArc_one (a : ℝ × ℝ) (δ : ℝ) (oriented : Bool) (i : Fin 2) :
    squareCollaredArc a δ oriented i 1 =
      squarePort a δ (squareSmoothingMate oriented (squareSmoothingStart i)) := by
  simpa using (squareCollaredArc_final a δ oriented i (t := 1) (by norm_num)).trans
    (by simpa using (squarePort_eq_add_smul a δ
      (squareSmoothingMate oriented (squareSmoothingStart i))).symm)

/-- Every whole collared interval is injective, including its ports
(F l.1189–1195, 1281–1282). -/
theorem injective_squareCollaredArc (a : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ)
    (oriented : Bool) (i : Fin 2) :
    Injective (fun t : unitInterval => squareCollaredArc a δ oriented i t) := by
  intro t u h
  apply Subtype.ext
  apply squareCollarCoefficient_pair_injective t.property u.property
  all_goals cases oriented <;> fin_cases i <;>
    simp only [squareCollaredArc, squareOutward, squareSmoothingStart, Fin.isValue, Fin.zero_eta,
      Matrix.cons_val_zero, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.add_def, add_zero,
      squareSmoothingMate, Bool.false_eq_true, ↓reduceIte, Equiv.coe_fn_mk, Matrix.cons_val,
      Prod.mk.injEq, add_right_inj, mul_eq_mul_left_iff, hδ.ne', or_false, Fin.mk_one,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg, neg_inj] at h
  all_goals first | exact h.1 | exact h.2

/-- The entire new interval stays in its original coordinate square
(F l.1189–1195, 1281–1282). -/
theorem squareCollaredArc_mem_closedBall (a : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ)
    (oriented : Bool) (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    squareCollaredArc a δ oriented i t ∈ Metric.closedBall a δ := by
  cases oriented <;> fin_cases i <;> simp only [squareCollaredArc, squareOutward,
      squareSmoothingStart, Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, Prod.smul_mk,
      smul_eq_mul, mul_one, mul_zero, squareSmoothingMate, Bool.false_eq_true, ↓reduceIte,
      Equiv.coe_fn_mk, Matrix.cons_val, Metric.mem_closedBall, Prod.dist_eq, Prod.fst_add,
      add_zero, dist_self_add_left, norm_mul, Real.norm_eq_abs, abs_of_pos hδ, Prod.snd_add,
      max_le_iff, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg, norm_neg]
  all_goals rw [abs_of_nonneg (squareCollarCoefficient_nonneg (sub_nonneg.mpr ht.2)),
    abs_of_nonneg (squareCollarCoefficient_nonneg ht.1)]
  all_goals exact ⟨mul_le_of_le_one_right hδ.le
    ((squareCollarCoefficient_le (sub_nonneg.mpr ht.2)).trans (by linarith [ht.1])),
    mul_le_of_le_one_right hδ.le ((squareCollarCoefficient_le ht.1).trans ht.2)⟩

/-- The open interval lies strictly inside its original coordinate square
(F l.1189–1195, 1281–1282). -/
theorem squareCollaredArc_mem_ball (a : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ)
    (oriented : Bool) (i : Fin 2) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    squareCollaredArc a δ oriented i t ∈ Metric.ball a δ := by
  cases oriented <;> fin_cases i <;> simp only [squareCollaredArc, squareOutward,
      squareSmoothingStart, Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, Prod.smul_mk,
      smul_eq_mul, mul_one, mul_zero, squareSmoothingMate, Bool.false_eq_true, ↓reduceIte,
      Equiv.coe_fn_mk, Matrix.cons_val, Metric.mem_ball, Prod.dist_eq, Prod.fst_add,
      add_zero, dist_self_add_left, norm_mul, Real.norm_eq_abs, abs_of_pos hδ, Prod.snd_add,
      max_lt_iff, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg, norm_neg]
  all_goals rw [abs_of_nonneg (squareCollarCoefficient_nonneg (sub_nonneg.mpr ht.2.le)),
    abs_of_nonneg (squareCollarCoefficient_nonneg ht.1.le)]
  all_goals exact ⟨mul_lt_of_lt_one_right hδ
    ((squareCollarCoefficient_le (sub_nonneg.mpr ht.2.le)).trans_lt (by linarith [ht.1])),
    mul_lt_of_lt_one_right hδ ((squareCollarCoefficient_le ht.1.le).trans_lt ht.2)⟩

/-- The two whole collared arcs have disjoint closed images
(F l.1189–1195, 1281–1282). -/
theorem disjoint_squareCollaredArc (a : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ)
    (oriented : Bool) {i j : Fin 2} (hij : i ≠ j) :
    Disjoint (range fun t : unitInterval => squareCollaredArc a δ oriented i t)
      (range fun t : unitInterval => squareCollaredArc a δ oriented j t) := by
  apply disjoint_left.mpr
  rintro _ ⟨t, rfl⟩ ⟨u, h⟩
  cases oriented <;> fin_cases i <;> fin_cases j <;>
    simp_all [squareCollaredArc, squareSmoothingStart, squareSmoothingMate, squareOutward,
      Prod.add_def, Prod.mk.injEq]
  all_goals nlinarith
    [mul_nonneg hδ.le (squareCollarCoefficient_nonneg (sub_nonneg.mpr u.property.2)),
      mul_nonneg hδ.le (squareCollarCoefficient_nonneg u.property.1),
      mul_pos hδ (squareCollarCoefficient_sum_pos t.property)]

/-- The derivative retains both explicit radial components
(F l.1189–1195, 1281–1282). -/
theorem hasDerivAt_squareCollaredArc (a : ℝ × ℝ) (δ : ℝ) (oriented : Bool)
    (i : Fin 2) (t : ℝ) :
    HasDerivAt (squareCollaredArc a δ oriented i)
      ((-δ * deriv squareCollarCoefficient (1 - t)) • squareOutward (squareSmoothingStart i) +
        (δ * deriv squareCollarCoefficient t) •
          squareOutward (squareSmoothingMate oriented (squareSmoothingStart i))) t := by
  convert ((hasDerivAt_const t a).add
    ((((contDiff_squareCollarCoefficient.differentiable (by simp) (1 - t)).hasDerivAt).comp t
      ((hasDerivAt_id t).const_sub 1)).const_mul δ |>.smul_const
        (squareOutward (squareSmoothingStart i)))).add
      (((contDiff_squareCollarCoefficient.differentiable (by simp) t).hasDerivAt).const_mul δ
        |>.smul_const
        (squareOutward (squareSmoothingMate oriented (squareSmoothingStart i)))) using 1
  all_goals first | rfl | simp [mul_comm]

/-- The whole pair of collared intervals in the original square
(F l.1189–1195, 1281–1282). -/
def squareCollaredMap (a : ℝ × ℝ) (δ : ℝ) (oriented : Bool)
    (x : Fin 2 × unitInterval) : ℝ × ℝ := squareCollaredArc a δ oriented x.1 x.2

/-- Both closed intervals together are embedded, including all ports
(F l.1189–1195, 1281–1282). -/
theorem injective_squareCollaredMap (a : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ)
    (oriented : Bool) : Injective (squareCollaredMap a δ oriented) :=
  fun ⟨i, t⟩ ⟨j, u⟩ h =>
    have hij : i = j := Classical.byContradiction fun hij =>
      disjoint_left.mp (disjoint_squareCollaredArc a hδ oriented hij) ⟨t, rfl⟩ ⟨u, h.symm⟩
    Prod.ext hij (injective_squareCollaredArc a hδ oriented j
      (by simpa only [squareCollaredMap, hij] using h))

/-- The entire two-interval parametrization is continuous
(F l.1189–1195, 1281–1282). -/
theorem continuous_squareCollaredMap (a : ℝ × ℝ) (δ : ℝ) (oriented : Bool) :
    Continuous (squareCollaredMap a δ oriented) :=
  continuous_prod_of_discrete_left.mpr fun i =>
    (contDiff_squareCollaredArc a δ oriented i).continuous.comp continuous_subtypeVal

/-- The whole pair is closed embedded in the plane
(F l.1189–1195, 1281–1282). -/
theorem isClosedEmbedding_squareCollaredMap (a : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ)
    (oriented : Bool) : IsClosedEmbedding (squareCollaredMap a δ oriented) :=
  (continuous_squareCollaredMap a δ oriented).isClosedEmbedding
    (injective_squareCollaredMap a hδ oriented)

/-- Each endpoint retains its exact original coordinate label
(F l.1189–1195, 1281–1282). -/
theorem squareCollaredMap_endpoint (a : ℝ × ℝ) (δ : ℝ) (oriented : Bool)
    (x : Fin 2 × Bool) :
    squareCollaredMap a δ oriented (x.1, if x.2 then 1 else 0) =
      squarePort a δ (squareSmoothingEndpointOrder oriented x) :=
  Bool.rec (motive := fun e =>
    squareCollaredMap a δ oriented (x.1, if e then 1 else 0) =
      squarePort a δ (squareSmoothingEndpointOrder oriented (x.1, e)))
    (squareCollaredArc_zero a δ oriented x.1)
    (squareCollaredArc_one a δ oriented x.1) x.2

/-- The collared arc is regular throughout its entire closed interval
(F l.1189–1195, 1281–1282). -/
theorem squareCollaredVelocity_ne_zero {δ t : ℝ} (hδ : 0 < δ)
    (oriented : Bool) (i : Fin 2) :
    (-δ * deriv squareCollarCoefficient (1 - t)) • squareOutward (squareSmoothingStart i) +
      (δ * deriv squareCollarCoefficient t) •
        squareOutward (squareSmoothingMate oriented (squareSmoothingStart i)) ≠ 0 := by
  cases oriented <;> fin_cases i <;>
    simp only [neg_mul, squareOutward, squareSmoothingStart, Fin.isValue, Fin.zero_eta,
      Matrix.cons_val_zero, neg_smul, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.neg_mk,
      neg_zero, squareSmoothingMate, Bool.false_eq_true, ↓reduceIte, Equiv.coe_fn_mk,
      Matrix.cons_val, Prod.mk_add_mk, add_zero, zero_add, ne_eq, Prod.mk_eq_zero, neg_eq_zero,
      mul_eq_zero, hδ.ne', false_or, not_and, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_neg, neg_neg]
  all_goals intro h₀ h₁
  all_goals by_cases hh : 1 / 2 ≤ t
  all_goals first
    | linarith [one_le_deriv_squareCollarCoefficient hh]
    | linarith [one_le_deriv_squareCollarCoefficient (t := 1 - t) (by linarith)]

end ExoticS4.Movie.SmoothSphericalCrossings
