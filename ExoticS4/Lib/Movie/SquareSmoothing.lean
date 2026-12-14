/- Planar smoothings at the original square ports (F l.1189–1195, 1281–1282). -/
module

public import ExoticS4.Lib.Movie.SquareSectorCurves
public import ExoticS4.Lib.Movie.SmoothCrossingMarkedBoundary

/-!
# Two embedded smoothings in the coordinate square

Quadratic arcs join adjacent axis ports. Their tangents at the endpoints
are radial. In the original positive over/under coordinates the oriented
smoothing pairs ports 0 with 1 and 2 with 3; the other smoothing pairs
0 with 3 and 2 with 1.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti Topology
open scoped ContDiff

/-- The two planar pairings of the original coordinate ports. True is
the oriented smoothing (F l.1189–1195, 1281–1282). -/
def squareSmoothingMate (oriented : Bool) : Equiv.Perm (Fin 4) where
  toFun := if oriented then ![1, 0, 3, 2] else ![3, 2, 1, 0]
  invFun := if oriented then ![1, 0, 3, 2] else ![3, 2, 1, 0]
  left_inv := by cases oriented <;> decide
  right_inv := by cases oriented <;> decide

/-- Each smoothed arc joins distinct physical ports
(F l.1189–1195, 1281–1282). -/
theorem squareSmoothingMate_ne : ∀ oriented j, squareSmoothingMate oriented j ≠ j := by
  decide

/-- The oriented smoothing joins exactly opposite blue arrows of the
original crossing (F l.1189–1195, 1281–1282). -/
theorem squareSmoothingMate_blue : ∀ j,
    coordinatePortBlueIn (squareSmoothingMate true j) = !coordinatePortBlueIn j := by
  decide

/-- The two possible starting ports, one for each smoothed arc
(F l.1189–1195, 1281–1282). -/
def squareSmoothingStart : Fin 2 → Fin 4 := ![0, 2]

/-- A polynomial arc between adjacent original ports, with radial
endpoint tangents (F l.1189–1195, 1281–1282). -/
def squareSmoothingArc (a : ℝ × ℝ) (δ : ℝ) (oriented : Bool) (i : Fin 2)
    (t : ℝ) : ℝ × ℝ :=
  a + (δ * (1 - t) ^ 2) • squareOutward (squareSmoothingStart i) +
    (δ * t ^ 2) • squareOutward (squareSmoothingMate oriented (squareSmoothingStart i))

/-- The initial endpoint is the original even coordinate port
(F l.1189–1195, 1281–1282). -/
theorem squareSmoothingArc_zero (a : ℝ × ℝ) (δ : ℝ) (oriented : Bool) (i : Fin 2) :
    squareSmoothingArc a δ oriented i 0 = squarePort a δ (squareSmoothingStart i) := by
  simpa only [squareSmoothingArc, sub_zero, one_pow, mul_one, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_smul, add_zero] using
      (squarePort_eq_add_smul a δ (squareSmoothingStart i)).symm

/-- The final endpoint is the adjacent original odd coordinate port
(F l.1189–1195, 1281–1282). -/
theorem squareSmoothingArc_one (a : ℝ × ℝ) (δ : ℝ) (oriented : Bool) (i : Fin 2) :
    squareSmoothingArc a δ oriented i 1 =
      squarePort a δ (squareSmoothingMate oriented (squareSmoothingStart i)) := by
  simpa only [squareSmoothingArc, sub_self, one_pow, mul_one,
    zero_pow (by decide : 2 ≠ 0), mul_zero, zero_smul, add_zero] using
      (squarePort_eq_add_smul a δ
        (squareSmoothingMate oriented (squareSmoothingStart i))).symm

/-- The entire smoothing continuation is smooth
(F l.1189–1195, 1281–1282). -/
theorem contDiff_squareSmoothingArc (a : ℝ × ℝ) (δ : ℝ) (oriented : Bool) (i : Fin 2) :
    ContDiff ℝ ∞ (squareSmoothingArc a δ oriented i) := by
  unfold squareSmoothingArc; fun_prop

/-- The polynomial arcs stay in the original coordinate square
(F l.1189–1195, 1281–1282). -/
theorem squareSmoothingArc_mem_closedBall (a : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ)
    (oriented : Bool) (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    squareSmoothingArc a δ oriented i t ∈ Metric.closedBall a δ := by
  cases oriented <;> fin_cases i <;> simp [squareSmoothingArc, squareSmoothingStart,
    squareSmoothingMate, squareOutward, Metric.mem_closedBall, Prod.dist_eq,
    max_le_iff, abs_of_pos hδ]
  all_goals
    constructor <;>
      nlinarith [mul_nonneg (mul_nonneg hδ.le ht.1) (sub_nonneg.mpr ht.2),
        mul_nonneg hδ.le ht.1, mul_nonneg hδ.le (sub_nonneg.mpr ht.2)]

/-- Each whole smoothed interval is injectively parametrized, including
its endpoints (F l.1189–1195, 1281–1282). -/
theorem injective_squareSmoothingArc (a : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ)
    (oriented : Bool) (i : Fin 2) :
    Injective (fun t : unitInterval => squareSmoothingArc a δ oriented i t) := by
  intro t u h
  apply Subtype.ext
  suffices hs : (1 - (t : ℝ)) ^ 2 = (1 - (u : ℝ)) ^ 2 by
    linarith [(sq_eq_sq₀ (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr u.property.2)).mp hs]
  apply mul_left_cancel₀ hδ.ne'
  cases oriented <;> fin_cases i <;> simpa [squareSmoothingArc, squareSmoothingStart,
    squareSmoothingMate, squareOutward] using congrArg Prod.fst h

/-- Distinct smoothed intervals have disjoint entire closed images
(F l.1189–1195, 1281–1282). -/
theorem disjoint_squareSmoothingArc (a : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ)
    (oriented : Bool) {i j : Fin 2} (hij : i ≠ j) :
    Disjoint (range fun t : unitInterval => squareSmoothingArc a δ oriented i t)
      (range fun t : unitInterval => squareSmoothingArc a δ oriented j t) := by
  apply disjoint_left.mpr
  rintro _ ⟨t, rfl⟩ ⟨u, h⟩
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  cases oriented <;> fin_cases i <;> fin_cases j <;>
    simp_all [squareSmoothingArc, squareSmoothingStart, squareSmoothingMate, squareOutward,
      Prod.mk.injEq, Prod.add_def]
  all_goals
    nlinarith [mul_nonneg hδ.le (sq_nonneg (1 - (u : ℝ))),
      mul_nonneg hδ.le (sq_nonneg (u : ℝ)),
      (mul_pos hδ (show 0 < (1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2 by
        nlinarith [sq_nonneg ((t : ℝ) - 1 / 2)]))]

/-- The whole pair of smoothed intervals is parametrized in its actual
coordinate square (F l.1189–1195, 1281–1282). -/
def squareSmoothingMap (a : ℝ × ℝ) (δ : ℝ) (oriented : Bool)
    (x : Fin 2 × unitInterval) : ℝ × ℝ :=
  squareSmoothingArc a δ oriented x.1 x.2

/-- Both closed arcs together are injective; their endpoints are retained
(F l.1189–1195, 1281–1282). -/
theorem injective_squareSmoothingMap (a : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ)
    (oriented : Bool) : Injective (squareSmoothingMap a δ oriented) := by
  rintro ⟨i, t⟩ ⟨j, u⟩ h
  have hij : i = j := Classical.byContradiction fun hij =>
    disjoint_left.mp (disjoint_squareSmoothingArc a hδ oriented hij) ⟨t, rfl⟩ ⟨u, h.symm⟩
  exact Prod.ext hij (injective_squareSmoothingArc a hδ oriented j
    (by simpa only [squareSmoothingMap, hij] using h))

/-- The pair of polynomial intervals is continuous
(F l.1189–1195, 1281–1282). -/
theorem continuous_squareSmoothingMap (a : ℝ × ℝ) (δ : ℝ) (oriented : Bool) :
    Continuous (squareSmoothingMap a δ oriented) :=
  continuous_prod_of_discrete_left.mpr fun i =>
    (contDiff_squareSmoothingArc a δ oriented i).continuous.comp continuous_subtypeVal

/-- Both whole closed smoothing arcs form a closed embedded planar
one-manifold with boundary (F l.1189–1195, 1281–1282). -/
theorem isClosedEmbedding_squareSmoothingMap (a : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ)
    (oriented : Bool) : IsClosedEmbedding (squareSmoothingMap a δ oriented) :=
  (continuous_squareSmoothingMap a δ oriented).isClosedEmbedding
    (injective_squareSmoothingMap a hδ oriented)

/-- Away from their two endpoints the smoothing arcs are strictly inside
the coordinate square (F l.1189–1195, 1281–1282). -/
theorem squareSmoothingArc_mem_ball (a : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ)
    (oriented : Bool) (i : Fin 2) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    squareSmoothingArc a δ oriented i t ∈ Metric.ball a δ := by
  cases oriented <;> fin_cases i <;> simp [squareSmoothingArc, squareSmoothingStart,
    squareSmoothingMate, squareOutward, Metric.mem_ball, Prod.dist_eq,
    max_lt_iff, abs_of_pos hδ]
  all_goals
    constructor <;>
      nlinarith [mul_pos (mul_pos hδ ht.1) (sub_pos.mpr ht.2),
        mul_pos hδ ht.1, mul_pos hδ (sub_pos.mpr ht.2)]

/-- The actual derivative of a smoothing arc; the initial and final
velocities are radial (F l.1189–1195, 1281–1282). -/
theorem hasDerivAt_squareSmoothingArc (a : ℝ × ℝ) (δ : ℝ) (oriented : Bool)
    (i : Fin 2) (t : ℝ) :
    HasDerivAt (squareSmoothingArc a δ oriented i)
      ((-2 * δ * (1 - t)) • squareOutward (squareSmoothingStart i) +
        (2 * δ * t) • squareOutward
          (squareSmoothingMate oriented (squareSmoothingStart i))) t := by
  convert ((hasDerivAt_const t a).add
    (((((hasDerivAt_id t).const_sub 1).pow 2).const_mul δ).smul_const
      (squareOutward (squareSmoothingStart i)))).add
        ((((hasDerivAt_id t).pow 2).const_mul δ).smul_const
          (squareOutward (squareSmoothingMate oriented (squareSmoothingStart i)))) using 1
  all_goals first | rfl | simp [mul_left_comm, mul_comm]

/-- The smoothing derivative never vanishes, even on its continuation
beyond the endpoints (F l.1189–1195, 1281–1282). -/
theorem squareSmoothingVelocity_ne_zero {δ : ℝ} (hδ : 0 < δ)
    (oriented : Bool) (i : Fin 2) (t : ℝ) :
    (-2 * δ * (1 - t)) • squareOutward (squareSmoothingStart i) +
      (2 * δ * t) • squareOutward
        (squareSmoothingMate oriented (squareSmoothingStart i)) ≠ 0 := by
  cases oriented <;> fin_cases i <;>
    simp [squareOutward, squareSmoothingStart, squareSmoothingMate,
      hδ.ne', mul_eq_zero]
  all_goals grind

/-- The four endpoints of either smoothing are precisely the four
original coordinate ports (F l.1189–1195, 1281–1282). -/
def squareSmoothingEndpointOrder (oriented : Bool) : Fin 2 × Bool ≃ Fin 4 :=
  Equiv.ofBijective (fun x => if x.2 then squareSmoothingMate oriented
    (squareSmoothingStart x.1) else squareSmoothingStart x.1)
      (by cases oriented <;> decide)

/-- Each endpoint is identified with its exact original coordinate port,
not just with the same four-element set (F l.1189–1195, 1281–1282). -/
theorem squareSmoothingMap_endpoint (a : ℝ × ℝ) (δ : ℝ) (oriented : Bool)
    (x : Fin 2 × Bool) :
    squareSmoothingMap a δ oriented (x.1, if x.2 then 1 else 0) =
      squarePort a δ (squareSmoothingEndpointOrder oriented x) := by
  exact Bool.rec (motive := fun e =>
    squareSmoothingMap a δ oriented (x.1, if e then 1 else 0) =
      squarePort a δ (squareSmoothingEndpointOrder oriented (x.1, e)))
    (squareSmoothingArc_zero a δ oriented x.1)
    (squareSmoothingArc_one a δ oriented x.1) x.2

end ExoticS4.Movie.SmoothSphericalCrossings
