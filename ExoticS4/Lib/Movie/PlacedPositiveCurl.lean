/- A fixed-collar positive curl in a closed projected band (F l.1272–1283). -/
module

public import ExoticS4.Lib.Movie.MM7ReferenceReading
public import ExoticS4.Lib.Movie.SplitBirth
public import ExoticS4.Spikes.MM7CompletedCup
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse

/-! # The positive Reidemeister I band with stationary exterior -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings.PositiveCurl

open Set
open scoped ContDiff Manifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The reference path crosses the branch height with negative first parameter.
Its two end levels are the strand and first curl of the MM7 reference
(F l.596–601, 1272–1283). -/
def parameter (t : ℝ) : ℝ × ℝ := (-(t + 1 / 16) * 8 / 9, t)

/-- The active arc is on the negative side of the closing circle. The two
depth collars separate it from a stationary return arc (F l.1272–1275). -/
def cutoff (v : ℝ) : ℝ := Real.smoothTransition (-v)

/-- Close the reference arc on the circle `v² + u² = 4`, where `v` is the
second planar coordinate and `u` is depth (F l.1272–1275). -/
def horizontal (t v u : ℝ) : ℝ :=
  cutoff v * T6.horizontal (parameter t) u - (1 - cutoff v) * u

/-- The two ordered normal equations extend the T6 graph over the entire
closing circle in the same projection (F l.1274–1279). -/
def normal (b : ℝ) (z : SlabSpace E3) : ℝ × ℝ :=
  (z.2 0 - (b + 100) - horizontal z.1 (z.2 1) (z.2 2), 4 - (z.2 1) ^ 2 - (z.2 2) ^ 2)

/-- Parametrize the closed band using height and the two circle coordinates
(F l.1272–1279). -/
def graph (b : ℝ) (z : ℝ × (ℝ × ℝ)) : SlabSpace E3 :=
  (z.1, WithLp.toLp 2 ![b + 100 + horizontal z.1 z.2.1 z.2.2, z.2.1, z.2.2])

/-- The closed band's carrier has exactly the stated ordered equations
(F l.1272–1279). -/
theorem normal_graph (b t v u : ℝ) :
    normal b (graph b (t, v, u)) = (0, 4 - v ^ 2 - u ^ 2) := by
  simp [normal, graph]

/-- In both depth collars the full normal equation is independent of the
reference height parameter (F l.1272–1275). -/
theorem horizontal_collar (t r v u : ℝ) (hu : 2 ≤ u ^ 2) :
    horizontal t v u = horizontal r v u := by
  simp only [horizontal, T6.horizontal_collar _ _ hu]

/-- The positive side is a stationary return arc (F l.1272–1275). -/
theorem horizontal_return (t v u : ℝ) (hv : 0 ≤ v) :
    horizontal t v u = -u := by
  simp [horizontal, cutoff, Real.smoothTransition.zero_of_nonpos (neg_nonpos.mpr hv)]

/-- The active part is exactly the fixed-collar T6 arc (F l.1272–1275). -/
theorem horizontal_active (t v u : ℝ) (hv : v ≤ -1) :
    horizontal t v u = T6.horizontal (parameter t) u := by
  simp [horizontal, cutoff, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ -v)]

/-- In the active region the second planar coordinate changes from `v`
to `4 - v²`. Both ordered normal offsets then agree with the fixed-collar
reference, including off the surface (F l.1272–1279). -/
theorem normal_active (b : ℝ) (z : SlabSpace E3) (hv : z.2 1 ≤ -1) :
    normal b z = T6.normal (parameter z.1)
      ((z.2 0 - (b + 100), 4 - (z.2 1) ^ 2, z.1), z.2 2) := by
  simp only [normal, T6.normal, horizontal_active _ _ _ hv]

/-- The planar projection may be singular but the height and the last
two coordinates form a smooth left inverse to the surface parametrization
(F l.1272–1279). -/
theorem graph_isSmoothEmbedding (b : ℝ) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, SlabSpace E3) ∞ (graph b) :=
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have hf : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) =>
      ![b + 100 + horizontal z.1 z.2.1 z.2.2, z.2.1, z.2.2]) :=
    contDiff_pi.mpr (fun i => by
      fin_cases i
      · change ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) =>
          b + 100 + horizontal z.1 z.2.1 z.2.2)
        fun_prop [horizontal, cutoff, parameter, T6.horizontal, ProjectionBranch.MM7.depthCutoff]
      · exact contDiff_fst.comp contDiff_snd
      · exact contDiff_snd.comp contDiff_snd)
  have hg : ContDiff ℝ ∞ (graph b) := contDiff_fst.prodMk (e.symm.contDiff.comp hf)
  have hl : ContDiff ℝ ∞ (fun z : SlabSpace E3 =>
      (z.1, EuclideanSpace.proj 1 z.2, EuclideanSpace.proj 2 z.2)) :=
    contDiff_fst.prodMk (((EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).contDiff.comp contDiff_snd).prodMk
      ((EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).contDiff.comp contDiff_snd))
  hg.contMDiff.isSmoothEmbedding_of_leftInverse (by simp) (hl.of_le (by simp)).contMDiff
    (fun z => by simp [graph])

/-- A continued closed band with the standard time coordinate
(F l.1272–1279). -/
def core (b : ℝ) : SurfaceData (SlabSpace E3) :=
  ⟨{z | |z.1| < 1 ∧ normal b z = (0, 0)},
    fun z => WithLp.toLp 2 ![(normal b z).1, (normal b z).2]⟩

/-- The core has precisely the graph of the closing circle over its
continued height interval (F l.1272–1279). -/
theorem core_carrier (b : ℝ) :
    (core b).carrier =
      graph b '' {z | |z.1| < 1 ∧ z.2.1 ^ 2 + z.2.2 ^ 2 = 4} :=
  Set.ext fun z =>
    ⟨fun hz =>
      have hx : z.2 0 - (b + 100) - horizontal z.1 (z.2 1) (z.2 2) = 0 :=
        congrArg Prod.fst hz.2
      have hr : 4 - (z.2 1) ^ 2 - (z.2 2) ^ 2 = 0 := congrArg Prod.snd hz.2
      ⟨(z.1, z.2 1, z.2 2), ⟨hz.1, by linarith⟩,
        Prod.ext rfl (PiLp.ext fun i => by
          fin_cases i <;> simp [graph]; linarith)⟩,
      fun ⟨u, hu, hu'⟩ => hu' ▸
        ⟨hu.1, by
          rw [normal_graph]
          exact Prod.ext rfl (show 4 - u.2.1 ^ 2 - u.2.2 ^ 2 = 0 by linarith [hu.2])⟩⟩

private theorem abs_horizontal_le {t v u : ℝ} (ht : |t| ≤ 1) (hu : |u| ≤ 2) :
    |horizontal t v u| ≤ 44 := by
  have hs : |(parameter t).1| ≤ 1 := abs_le.mpr (by
    obtain ⟨hl, hr⟩ := abs_le.mp ht
    change -1 ≤ -(t + 1 / 16) * 8 / 9 ∧ -(t + 1 / 16) * 8 / 9 ≤ 1
    constructor <;> linarith)
  have hχ : |ProjectionBranch.MM7.depthCutoff u| ≤ 1 :=
    abs_le.mpr ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (Real.smoothTransition.nonneg _),
      Real.smoothTransition.le_one _⟩
  have hu₂ : |u ^ 2| ≤ 4 := by
    rw [abs_pow]
    convert pow_le_pow_left₀ (abs_nonneg _) hu 2 using 1; norm_num
  have hu₄ : |u ^ 4| ≤ 16 := by
    rw [abs_pow]
    convert pow_le_pow_left₀ (abs_nonneg _) hu 4 using 1; norm_num
  have hT : |T6.horizontal (parameter t) u| ≤ 42 := calc
    _ ≤ |u| * (|ProjectionBranch.MM7.depthCutoff u| *
        (|t| + |(parameter t).1| * |u ^ 2|) + |u ^ 4|) := by
      simp only [T6.horizontal, abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
      rw [abs_mul]
      refine add_le_add_left (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_)
        (abs_nonneg _)) _
      rw [abs_mul]
      rfl
    _ ≤ 2 * (1 * (1 + 1 * 4) + 16) := by gcongr
    _ = 42 := by norm_num
  have h₁ : |cutoff v| ≤ 1 :=
    abs_le.mpr ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (Real.smoothTransition.nonneg _),
      Real.smoothTransition.le_one _⟩
  have h₂ : |1 - cutoff v| ≤ 1 := by
    unfold cutoff
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
    exact sub_le_self _ (Real.smoothTransition.nonneg _)
  calc
    _ ≤ |cutoff v| * |T6.horizontal (parameter t) u| + |1 - cutoff v| * |u| := by
      exact (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul])
    _ ≤ 1 * 42 + 1 * 2 := by gcongr
    _ = 44 := by norm_num

/-- The entire continued circle lies on the opposite side of the
placement line from the physical spectator (F l.1272–1275). -/
theorem core_separated (b : ℝ) (z : SlabSpace E3) (hz : z ∈ (core b).carrier) :
    b + 1 < z.2 0 := by
  rw [core_carrier] at hz
  obtain ⟨⟨t, v, u⟩, hu, rfl⟩ := hz
  have hub : |u| ≤ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [hu.2, sq_nonneg v]
  have hx := (abs_le.mp (abs_horizontal_le (v := v) hu.1.le hub)).1
  change b + 1 < b + 100 + horizontal t v u
  linarith

/-- The return arc is stationary, including its full normal equation near
the two cuts of the open clip (F l.1272–1275). -/
theorem horizontal_return_arc (t r v u : ℝ) (hv : -1 ≤ v) (hu : v ^ 2 + u ^ 2 = 4) :
    horizontal t v u = horizontal r v u :=
  (le_or_gt 0 v).elim
    (fun h => (horizontal_return _ _ _ h).trans (horizontal_return _ _ _ h).symm)
    (fun h =>
      have hprod := mul_nonneg (show 0 ≤ 1 + v by linarith) (show 0 ≤ 1 - v by linarith)
      horizontal_collar t r v u (by nlinarith))

/-- The two physical ports of the active arc are depth-labelled by the
sign of the depth, and both are fixed (F l.1272–1275). -/
theorem port_depths (u : ℝ) :
    (-1 : ℝ) ^ 2 + u ^ 2 = 4 ↔ u = -Real.sqrt 3 ∨ u = Real.sqrt 3 := by
  have h := Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))
  calc
    _ ↔ u ^ 2 = (Real.sqrt 3) ^ 2 := by
      rw [h]
      constructor <;> intro he <;> linarith
    _ ↔ _ := by rw [sq_eq_sq_iff_eq_or_eq_neg, or_comm]

/-- Mirrored planar coordinates for the closed circle, omitting the common
translation (F l.1272–1283). -/
def plane (t v u : ℝ) : ℝ × ℝ := (horizontal t v u, v)

private theorem horizontal_odd (t v u : ℝ) :
    horizontal t v (-u) = -horizontal t v u := by
  simp only [horizontal, T6.horizontal, ProjectionBranch.MM7.depthCutoff, neg_sq]
  rw [show (-u) ^ 4 = u ^ 4 by ring]
  ring

private theorem return_horizontal_ne_zero (t v u : ℝ) (hv : -1 ≤ v)
    (hcircle : v ^ 2 + u ^ 2 = 4) (hu : u ≠ 0) : horizontal t v u ≠ 0 :=
  (le_or_gt 0 v).elim (fun h => (horizontal_return t v u h).symm ▸ neg_ne_zero.mpr hu) (fun h =>
    have hprod := mul_nonneg (show 0 ≤ 1 + v by linarith) (show 0 ≤ 1 - v by linarith)
    have hdepth : 2 ≤ u ^ 2 := by nlinarith
    have hfour : 1 ≤ u ^ 4 := by nlinarith [sq_nonneg (u ^ 2 - 1)]
    have hcut : 0 ≤ cutoff v := Real.smoothTransition.nonneg _
    have hpos : 0 < cutoff v * u ^ 4 + (1 - cutoff v) := calc
      0 < 1 := zero_lt_one
      _ = cutoff v * 1 + (1 - cutoff v) := by ring
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hfour hcut) _
    have hform : horizontal t v u = -u * (cutoff v * u ^ 4 + (1 - cutoff v)) := by
      simp only [horizontal, T6.horizontal_collar _ _ hdepth]
      ring
    hform.symm ▸ mul_ne_zero (neg_ne_zero.mpr hu) hpos.ne')

private theorem parameter_bounds {t : ℝ} (ht : t ∈ Icc (-1 / 16) (1 / 128)) :
    |(parameter t).1| ≤ 1 / 4 ∧ |(parameter t).2| ≤ 1 / 4 :=
  ⟨abs_le.mpr (by constructor <;> dsimp [parameter] <;> linarith [ht.1, ht.2]),
    abs_le.mpr (by constructor <;> dsimp [parameter] <;> linarith [ht.1, ht.2])⟩

/-- Every double point is the pair of opposite depths on the negative
side of the closing circle, with the original T6 crossing equation
(F l.596–601, 1272–1283). -/
theorem double_point_iff {t v w u d : ℝ} (ht : t ∈ Icc (-1 / 16) (1 / 128))
    (hcircle : v ^ 2 + u ^ 2 = 4) (hne : (v, u) ≠ (w, d)) :
    plane t v u = plane t w d ∧ w ^ 2 + d ^ 2 = 4 ↔
      w = v ∧ d = -u ∧ v < -1 ∧ u ^ 2 < 1 ∧
        t = ProjectionBranch.MM7.height ((parameter t).1, u) := by
  constructor
  · rintro ⟨heq, hcircle'⟩
    have hv : v = w := congrArg Prod.snd heq
    subst w
    have hu : u ≠ d := fun h => hne (congrArg (Prod.mk v) h)
    have hd : d = -u :=
      (sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : d ^ 2 = u ^ 2)).resolve_left (Ne.symm hu)
    subst d
    have hz : horizontal t v u = 0 := by
      have hx : horizontal t v u = horizontal t v (-u) := congrArg Prod.fst heq
      rw [horizontal_odd] at hx
      linarith
    have hu₀ : u ≠ 0 := fun h => hu (by simp [h])
    have hv₀ := lt_of_not_ge (fun h => return_horizontal_ne_zero t v u h hcircle hu₀ hz)
    rw [horizontal_active _ _ _ hv₀.le] at hz
    have hsmall : u ^ 2 < 1 := lt_of_not_ge (fun h =>
      MM7Endpoints.referenceHorizontal_ne_zero_outside_core _ (parameter_bounds ht).1
        (parameter_bounds ht).2 u h hz)
    refine ⟨rfl, rfl, hv₀, hsmall, ?_⟩
    have hχ : ProjectionBranch.MM7.depthCutoff u = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    simp only [T6.horizontal, hχ, one_mul, mul_eq_zero, hu₀, false_or] at hz
    change t = u ^ 4 - (parameter t).1 * u ^ 2
    have h : t + (parameter t).1 * u ^ 2 - u ^ 4 = 0 := hz
    linarith
  · rintro ⟨hw, hd, hv, hu, hroot⟩
    subst w d
    have hχ : ProjectionBranch.MM7.depthCutoff u = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    have hzero : horizontal t v u = 0 := by
      rw [horizontal_active _ _ _ hv.le]
      simp only [T6.horizontal, hχ, one_mul]
      have hr : t = u ^ 4 - (parameter t).1 * u ^ 2 := hroot
      change u * (t + (parameter t).1 * u ^ 2 - u ^ 4) = 0
      rw [show t + (parameter t).1 * u ^ 2 - u ^ 4 = 0 by linarith, mul_zero]
    exact ⟨Prod.ext (by
      change horizontal t v u = horizontal t v (-u)
      rw [horizontal_odd, hzero, neg_zero]) rfl, by simpa using hcircle⟩

/-- In the lower still there is no crossing. In the upper still the only
two preimages of a crossing have depths `±1/4` (F l.1272–1282). -/
theorem double_point_depths {t v w u d : ℝ} (ht : t ∈ Icc (-1 / 16) (1 / 128))
    (hcircle : v ^ 2 + u ^ 2 = 4) (hne : (v, u) ≠ (w, d))
    (heq : plane t v u = plane t w d) (hcircle' : w ^ 2 + d ^ 2 = 4) :
    0 < t ∧ w = v ∧ d = -u ∧ v < -1 ∧
      (t = 1 / 128 → u = 1 / 4 ∨ u = -1 / 4) := by
  obtain ⟨rfl, rfl, hv, _, hroot⟩ :=
    (double_point_iff ht hcircle hne).mp ⟨heq, hcircle'⟩
  have hu₀ : u ≠ 0 := fun e => hne (by simp [e])
  have ht₀ : 0 ≤ t + 1 / 16 := by linarith [ht.1]
  have hs : (parameter t).1 ≤ 0 := by
    change -(t + 1 / 16) * 8 / 9 ≤ 0
    linarith
  have hr : t = u ^ 4 - (parameter t).1 * u ^ 2 := hroot
  refine ⟨?_, rfl, rfl, hv, ?_⟩
  · rw [hr]
    exact sub_pos_of_lt ((mul_nonpos_of_nonpos_of_nonneg hs (sq_nonneg _)).trans_lt
      (by positivity))
  · intro e
    subst t
    have hf : (u ^ 2 - 1 / 16) * (u ^ 2 + 1 / 8) = 0 := by
      norm_num [parameter] at hr
      linear_combination -hr
    have hu₂ : u ^ 2 = (1 / 4 : ℝ) ^ 2 := by
      rcases mul_eq_zero.mp hf with hh | hh <;> nlinarith [sq_nonneg u]
    simpa only [neg_div] using sq_eq_sq_iff_eq_or_eq_neg.mp hu₂

/-- Translate the curl horizontally and change the second planar
coordinate to the T6 coordinate. Depth and height stay fixed
(F l.596–601, 1272–1275). -/
def referenceCoordinates (b : ℝ) (z : SlabSpace E3) : ProjectionBranch.HeightGraph.Ambient :=
  ((z.2 0 - (b + 100), 4 - (z.2 1) ^ 2, z.1), z.2 2)

/-- On the negative side this is an increasing change of the second
planar coordinate, so the mirrored crossing determinant keeps its sign
(F l.1272–1282). -/
theorem referenceCoordinates_planar_derivative (v : ℝ) (hv : v < 0) :
    HasDerivAt (fun y : ℝ => 4 - y ^ 2) (-2 * v) v ∧ 0 < -2 * v := by
  refine ⟨?_, by linarith⟩
  convert (hasDerivAt_const v (4 : ℝ)).sub ((hasDerivAt_id v).pow 2) using 1
  · rfl
  · simp [id, neg_mul]

/-- The inverse uses the negative square root, throughout the active
half-plane (F l.1272–1275). -/
theorem referenceCoordinates_inverse (b : ℝ) (z : SlabSpace E3) (hv : z.2 1 < 0) :
    let w := referenceCoordinates b z
    (w.1.2.2, WithLp.toLp 2 ![w.1.1 + (b + 100), -Real.sqrt (4 - w.1.2.1), w.2]) = z := by
  refine Prod.ext (show _ = z.1 from rfl) ?_
  apply PiLp.ext
  intro i
  fin_cases i
  · simp [referenceCoordinates]
  · simp [referenceCoordinates, Real.sqrt_sq_eq_abs, abs_of_neg hv]
  · rfl

/-- The placed arc agrees pointwise with the T6 lift in the active
coordinates, including at both sheets of the endpoint crossing (F l.1272–1283). -/
theorem referenceCoordinates_graph (b t v u : ℝ) (hv : v ≤ -1)
    (hcircle : v ^ 2 + u ^ 2 = 4) :
    referenceCoordinates b (graph b (t, v, u)) =
      MM7Endpoints.referenceLift (parameter t) u := by
  simp only [referenceCoordinates, graph, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, add_sub_cancel_left, MM7Endpoints.referenceLift,
    horizontal_active _ _ _ hv]
  exact congrArg (fun y : ℝ => ((T6.horizontal (parameter t) u, y, t), u))
    (show 4 - v ^ 2 = u ^ 2 by linarith)

/-- Near the branch height the placed arc is the oriented quadratic
R1 model, with the original height and the increasing depth coordinate
(F l.596–601, 1272–1283). -/
theorem referenceCoordinates_R1 (b t v u : ℝ) (ht : -1 / 16 < t)
    (hv : v ≤ -1) (hcircle : v ^ 2 + u ^ 2 = 4) (hu : u ^ 2 ≤ 1) :
    let s := (parameter t).1
    MM7Endpoints.r1Chart s 1 (by norm_num) (referenceCoordinates b (graph b (t, v, u))) =
      ProjectionBranch.HeightGraph.lift (MM7Endpoints.r1Height 1) 0
        (t, Real.sqrt (u ^ 2 - s) * u) := by
  rw [referenceCoordinates_graph b t v u hv hcircle]
  have hs : (parameter t).1 < 0 := by
    change -(t + 1 / 16) * 8 / 9 < 0
    linarith
  rw [show parameter t = ((parameter t).1, t) from rfl]
  simpa only [one_mul] using MM7Endpoints.referenceR1_chart (parameter t).1 1 t u
    (by norm_num) (by linarith [sq_nonneg u]) hu

/-- The same R1 coordinate change transports the ordered normal
equations on a neighbourhood of the active strand (F l.596–601, 1272–1279). -/
theorem referenceCoordinates_R1_normal (b : ℝ) (z : SlabSpace E3)
    (hv : z.2 1 ≤ -1) (hscale : 0 < 4 - (z.2 1) ^ 2 - (parameter z.1).1)
    (hu : (z.2 2) ^ 2 ≤ 1) :
    let s := (parameter z.1).1
    let w := referenceCoordinates b z
    ProjectionBranch.HeightGraph.normal (MM7Endpoints.r1Height 1) 0
      (MM7Endpoints.r1Coords s 1 w) = MM7Endpoints.r1NormalGauge s 1 w (normal b z) := by
  rw [normal_active b z hv]
  exact MM7Endpoints.referenceR1_normal _ 1 _ (by norm_num)
    (show 0 < 1 * (4 - (z.2 1) ^ 2 - (parameter z.1).1) by simpa using hscale) hu

/-- The upper slice really has the positive crossing with the two
MM7 blue branches; the return arc sees no double point (F l.1272–1282). -/
theorem upper_crossing :
    let v := -Real.sqrt (4 - (1 / 4 : ℝ) ^ 2)
    v < -1 ∧ v ^ 2 + (1 / 4 : ℝ) ^ 2 = 4 ∧
      plane (1 / 128) v (1 / 4) = plane (1 / 128) v (-1 / 4) := by
  dsimp
  let r := Real.sqrt (4 - (1 / 4 : ℝ) ^ 2)
  have hr := Real.sq_sqrt (by norm_num : 0 ≤ 4 - (1 / 4 : ℝ) ^ 2)
  have hpos : 0 ≤ r := Real.sqrt_nonneg _
  have hv : -r < -1 := by nlinarith [show r ^ 2 = 4 - (1 / 4 : ℝ) ^ 2 from hr]
  have hc : (-r) ^ 2 + (1 / 4 : ℝ) ^ 2 = 4 := by
    rw [neg_sq, show r ^ 2 = 4 - (1 / 4 : ℝ) ^ 2 from hr]
    ring
  exact ⟨hv, hc, ((double_point_iff (by norm_num) hc (by norm_num)).mpr
    ⟨rfl, by norm_num, hv, by norm_num, by norm_num [parameter, ProjectionBranch.MM7.height]⟩).1⟩

/-- The physical planar profile on the active, negatively placed arc
(F l.1272–1282). -/
def leftPlane (t u : ℝ) : ℝ × ℝ :=
  plane t (-Real.sqrt (4 - u ^ 2)) u

private theorem leftPlane_deriv (u : ℝ) (hu : u = 1 / 4 ∨ u = -1 / 4) :
    HasDerivAt (leftPlane (1 / 128)) (-3 / 128, u / Real.sqrt (4 - u ^ 2)) u := by
  have husq : u ^ 2 = (1 / 16 : ℝ) := by rcases hu with rfl | rfl <;> norm_num
  have hx : HasDerivAt
      (fun w : ℝ => w * (1 / 128 - 1 / 16 * w ^ 2 - w ^ 4)) (-3 / 128) u := by
    convert (hasDerivAt_id u).mul (((hasDerivAt_const u (1 / 128 : ℝ)).sub
      (((hasDerivAt_id u).pow 2).const_mul (1 / 16 : ℝ))).sub
      ((hasDerivAt_id u).pow 4)) using 1
    · rfl
    · rcases hu with rfl | rfl <;> norm_num [id]
  have hy : HasDerivAt (fun w : ℝ => -Real.sqrt (4 - w ^ 2))
      (u / Real.sqrt (4 - u ^ 2)) u := by
    have hd := ((hasDerivAt_const u (4 : ℝ)).sub ((hasDerivAt_id u).pow 2)).sqrt
      (by change 4 - u ^ 2 ≠ 0; rw [husq]; norm_num)
    convert hd.neg using 1
    · rfl
    · have hs : Real.sqrt (4 - u ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr (by rw [husq]; norm_num)).ne'
      change u / Real.sqrt (4 - u ^ 2) =
        -((0 - (2 : ℝ) * u ^ (2 - 1) * 1) / (2 * Real.sqrt (4 - u ^ 2)))
      field_simp
      ring
  refine (hx.prodMk hy).congr_of_eventuallyEq ?_
  filter_upwards [((isOpen_lt (continuous_id.pow 2) continuous_const).mem_nhds
    (show u ^ 2 < 1 by rw [husq]; norm_num))] with w hw
  change w ^ 2 < 1 at hw
  have hv : -Real.sqrt (4 - w ^ 2) ≤ -1 := by
    have h := Real.sq_sqrt (show 0 ≤ 4 - w ^ 2 by linarith)
    nlinarith [Real.sqrt_nonneg (4 - w ^ 2)]
  have hχ : ProjectionBranch.MM7.depthCutoff w = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  simp only [leftPlane, plane, horizontal_active _ _ _ hv, T6.horizontal, hχ, one_mul]
  congr 1
  norm_num [parameter, sub_eq_add_neg]

/-- The actual mirrored endpoint crossing is positive: the overpass
is at depth `1/4`, both tangents follow increasing blue depth, and the
order in the determinant is overpass then underpass (F l.1272–1282). -/
theorem upper_crossing_sign :
    0 < ExceptionalQuadruple.planarDet (deriv (leftPlane (1 / 128)) (1 / 4))
      (deriv (leftPlane (1 / 128)) (-1 / 4)) := by
  rw [(leftPlane_deriv _ (Or.inl rfl)).deriv, (leftPlane_deriv _ (Or.inr rfl)).deriv]
  change 0 < (-3 / 128 : ℝ) * ((-1 / 4) / Real.sqrt (4 - (-1 / 4 : ℝ) ^ 2)) -
    ((1 / 4) / Real.sqrt (4 - (1 / 4 : ℝ) ^ 2)) * (-3 / 128)
  have h₁ : (-1 / 4 : ℝ) / Real.sqrt (4 - (-1 / 4 : ℝ) ^ 2) < 0 := by
    exact div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  have h₂ : 0 < (1 / 4 : ℝ) / Real.sqrt (4 - (1 / 4 : ℝ) ^ 2) :=
    div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  exact sub_pos.mpr ((mul_neg_of_pos_of_neg h₂ (by norm_num)).trans_le
    (mul_pos_of_neg_of_neg (by norm_num) h₁).le)

variable (L : FramedLink) (p : LinkPole L)

/-- The physical stationary exterior and the closed curl use the same
projection coordinates and disjoint half-planes (F l.1272–1275). -/
def continuation (b : ℝ) : SurfaceData (SlabSpace E3) :=
  (SplitBirth.exterior L p b).attach (core b)

/-- Each slice consists exactly of the original link and the closed curl
profile at that height (F l.1272–1279). -/
theorem continuation_mem_iff (b : ℝ) (hb : ∀ a : Parameter L, point L p a 0 < b)
    (t : ℝ) (z : E3) :
    (t, z) ∈ (continuation L p b).carrier ↔
      z ∈ (SplitBirth.profile L p).carrier ∨ (t, z) ∈ (core b).carrier :=
  SplitBirth.attach_mem_iff L p b hb (core b) (core_separated b) t z

/-- The defining germ on the entire stationary exterior is the original
ordered normal equation, including points in its vertex squares
(F l.1272–1279). -/
theorem continuation_exterior (b : ℝ) (z : SlabSpace E3) (hz : z.2 0 < b + 1) :
    (continuation L p b).f z = normalEquation L p z.2 :=
  (TraceExterior.attach_agrees_exterior (SplitBirth.exterior L p b) (core b) (fun w hw =>
    (lt_asymm (show b + 1 < w.2 0 from hw.1) (show w.2 0 < b + 1 from hw.2)).elim) z hz).2

/-- The attached band retains both ordered normal offsets in the curl
half-plane (F l.1272–1279). -/
theorem continuation_core (b : ℝ) (z : SlabSpace E3) (hz : b + 1 < z.2 0) :
    (continuation L p b).f z = (core b).f z :=
  (SplitBirth.attach_agrees_core L p b (core b) z hz).2

private theorem smooth_horizontal (t : ℝ) :
    ContDiff ℝ ∞ (fun w : ℝ × ℝ => horizontal t w.1 w.2) := by
  fun_prop [horizontal, cutoff, parameter, T6.horizontal, ProjectionBranch.MM7.depthCutoff]

private theorem deriv_horizontal_left (t : ℝ) :
    deriv (horizontal t (-2)) 0 = t := by
  have hp : HasDerivAt
      (fun u : ℝ => u * (t + (parameter t).1 * u ^ 2 - u ^ 4)) t 0 := by
    convert (hasDerivAt_id (0 : ℝ)).mul (((hasDerivAt_const 0 t).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (parameter t).1)).sub
      ((hasDerivAt_id (0 : ℝ)).pow 4)) using 1
    · rfl
    · norm_num
  apply HasDerivAt.deriv
  apply hp.congr_of_eventuallyEq
  filter_upwards [((isOpen_lt (continuous_id.pow 2) continuous_const).mem_nhds
    (by norm_num : (0 : ℝ) ^ 2 < 1))] with u hu
  have hχ : ProjectionBranch.MM7.depthCutoff u = 1 :=
    Real.smoothTransition.one_of_one_le (by change u ^ 2 < 1 at hu; linarith)
  rw [horizontal_active _ _ _ (by norm_num : (-2 : ℝ) ≤ -1), T6.horizontal, hχ, one_mul]
  rfl

private theorem deriv_horizontal_right (t : ℝ) : deriv (horizontal t 2) 0 = -1 := by
  have heq : horizontal t 2 = fun u => -u :=
    funext fun u => horizontal_return _ _ _ (by norm_num)
  rw [heq]
  exact (hasDerivAt_id (0 : ℝ)).neg.deriv

/-- The closing circle is oriented by increasing blue depth on its
left-hand arc (F l.1276–1282). -/
def circleCoordinates (z : Circle) : ℝ × ℝ := (-2 * (z : ℂ).re, 2 * (z : ℂ).im)

/-- These oriented coordinates have radius two on the physical circle
(F l.1272–1279). -/
theorem circleCoordinates_sq (z : Circle) :
    (circleCoordinates z).1 ^ 2 + (circleCoordinates z).2 ^ 2 = 4 := by
  have hz : Complex.normSq (z : ℂ) = 1 := by simp
  simp only [Complex.normSq_apply] at hz
  unfold circleCoordinates
  nlinarith

private theorem continuous_circleCoordinates : Continuous circleCoordinates := by
  unfold circleCoordinates
  fun_prop

/-- The normal differential applied to the vertical reference vector
along the physical closing circle (F l.1276–1282). -/
def verticalCoordinate (t : ℝ) : C(Circle, ℂ) where
  toFun z := let w := circleCoordinates z
    ⟨-deriv (horizontal t w.1) w.2, -2 * w.2⟩
  continuous_toFun := by
    have h (w : ℝ × ℝ) :
        deriv (horizontal t w.1) w.2 =
          fderiv ℝ (fun q : ℝ × ℝ => horizontal t q.1 q.2) w (0, 1) := by
      have hg : HasDerivAt (fun u : ℝ => (w.1, u)) (0, 1) w.2 :=
        (hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id w.2)
      have hd := ((smooth_horizontal t).differentiable (by simp) w).hasFDerivAt
      exact (hd.comp_hasDerivAt w.2 hg).deriv
    simp only [h]
    have hD := ((smooth_horizontal t).continuous_fderiv (by simp)).comp
      continuous_circleCoordinates
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (((hD.clm_apply continuous_const).neg).prodMk
        (continuous_const.mul (continuous_snd.comp continuous_circleCoordinates)))

/-- Both ordered components of the actual normal differential give the
displayed complex coordinate (F l.1276–1282). -/
theorem verticalCoordinate_derivative (b t : ℝ) (z : Circle) :
    let w := circleCoordinates z
    HasDerivAt
      (fun u : ℝ =>
        let n := normal b (t, WithLp.toLp 2 ![b + 100 + horizontal t w.1 w.2, w.1, u])
        (⟨n.1, n.2⟩ : ℂ))
      (verticalCoordinate t z) w.2 := by
  let w := circleCoordinates z
  have h := ((smooth_horizontal t).differentiable (by simp) (w.1, w.2)).comp w.2
    ((differentiable_const w.1).prodMk differentiable_id w.2)
  have h₁ := (hasDerivAt_const w.2 (horizontal t w.1 w.2)).sub h.hasDerivAt
  have h₂ := (hasDerivAt_const w.2 (4 - w.1 ^ 2)).sub ((hasDerivAt_id w.2).pow 2)
  let e := (Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ)
  convert e.hasFDerivAt.comp_hasDerivAt w.2 (h₁.prodMk h₂) using 1
  · funext u
    apply Complex.ext
    · change b + 100 + horizontal t w.1 w.2 - (b + 100) - horizontal t w.1 u = _
      change _ = horizontal t w.1 w.2 - horizontal t w.1 u
      ring
    · rfl
  · apply Complex.ext
    · change -deriv (horizontal t w.1) w.2 = 0 - deriv (horizontal t w.1) w.2
      rw [zero_sub]
    · change -2 * w.2 = 0 - 2 * w.2 ^ (2 - 1) * 1
      ring

private theorem circle_re_eq_of_im_zero (z : Circle) (h : (z : ℂ).im = 0) :
    (z : ℂ).re = 1 ∨ (z : ℂ).re = -1 := by
  have hz : Complex.normSq (z : ℂ) = 1 := by simp
  rw [Complex.normSq_apply, h, zero_mul, add_zero] at hz
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith : (z : ℂ).re ^ 2 = (1 : ℝ) ^ 2)

private theorem verticalCoordinate_im (t : ℝ) (z : Circle) :
    (verticalCoordinate t z).im = -4 * (z : ℂ).im := by
  change -2 * (2 * (z : ℂ).im) = _
  ring

private theorem verticalCoordinate_re_left (t : ℝ) (z : Circle)
    (hr : (z : ℂ).re = 1) (hi : (z : ℂ).im = 0) :
    (verticalCoordinate t z).re = -t := by
  change -deriv (horizontal t (-2 * (z : ℂ).re)) (2 * (z : ℂ).im) = _
  simp [hr, hi, deriv_horizontal_left]

private theorem verticalCoordinate_re_right (t : ℝ) (z : Circle)
    (hr : (z : ℂ).re = -1) (hi : (z : ℂ).im = 0) :
    (verticalCoordinate t z).re = 1 := by
  change -deriv (horizontal t (-2 * (z : ℂ).re)) (2 * (z : ℂ).im) = _
  norm_num [hr, hi, deriv_horizontal_right]

/-- The projected tangent is vertical only at the branch height and the
leftmost point, where the two depths coalesce (F l.596–601, 1272–1282). -/
theorem verticalCoordinate_eq_zero_iff (t : ℝ) (z : Circle) :
    verticalCoordinate t z = 0 ↔ t = 0 ∧ z = 1 := by
  constructor
  · intro h
    have hi : (z : ℂ).im = 0 := by
      have hh := verticalCoordinate_im t z
      rw [h, Complex.zero_im] at hh
      linarith
    have hre := congrArg Complex.re h
    rcases circle_re_eq_of_im_zero z hi with hr | hr
    · rw [verticalCoordinate_re_left t z hr hi, Complex.zero_re] at hre
      exact ⟨by linarith, Circle.ext (Complex.ext hr hi)⟩
    · rw [verticalCoordinate_re_right t z hr hi, Complex.zero_re] at hre
      norm_num at hre
  · rintro ⟨rfl, rfl⟩
    exact Complex.ext (by
      rw [verticalCoordinate_re_left _ _ (by simp) (by simp)]
      simp) (by simp [verticalCoordinate_im])

/-- The two regular cuts of the positive Reidemeister band (F l.1272–1282). -/
def endpointHeight (upper : Bool) : ℝ := if upper then 1 / 128 else -1 / 16

/-- At the exact cuts the point and its signed depth are those of the
MM7 reference still, on the entire active crossing patch
(F l.1272–1283). -/
theorem referenceCoordinates_endpoint (upper : Bool) (b v u : ℝ) (hv : v ≤ -1)
    (hc : v ^ 2 + u ^ 2 = 4) (hu : u ^ 2 ≤ 1) :
    referenceCoordinates b (graph b (endpointHeight upper, v, u)) =
      (if upper then MM7Endpoints.Scene.curl else MM7Endpoints.Scene.strand).arc u := by
  rw [referenceCoordinates_graph b _ v u hv hc]
  let scene := if upper then MM7Endpoints.Scene.curl else MM7Endpoints.Scene.strand
  have hp : parameter (endpointHeight upper) = scene.level := by
    cases upper <;> norm_num [parameter, endpointHeight, scene, MM7Endpoints.Scene.level]
  rw [hp]
  exact MM7Endpoints.referenceLift_scene scene u hu

private def referencePhase (upper : Bool) : C(Circle, Circle) :=
  if upper then ContinuousMap.const Circle (-1) * ContinuousMap.id Circle
  else ContinuousMap.const Circle 1

private def interpolation (upper : Bool) : C(unitInterval × Circle, ℂ) where
  toFun p := (1 - (p.1 : ℝ)) • verticalCoordinate (endpointHeight upper) p.2 +
    (p.1 : ℝ) • (referencePhase upper p.2 : ℂ)
  continuous_toFun :=
    ((continuous_const.sub continuous_fst.subtypeVal).smul
      ((verticalCoordinate _).continuous.comp continuous_snd)).add
      (continuous_fst.subtypeVal.smul
        (continuous_subtypeVal.comp ((referencePhase _).continuous.comp continuous_snd)))

private theorem interpolation_ne_zero (upper : Bool) (p : unitInterval × Circle) :
    interpolation upper p ≠ 0 := by
  rcases p with ⟨a, z⟩
  have h₀ := a.property.1
  have h₁ := a.property.2
  have him : (interpolation upper (a, z)).im =
      (1 - (a : ℝ)) * (-4 * (z : ℂ).im) +
        (a : ℝ) * (if upper then -(z : ℂ).im else 0) := by
    cases upper <;>
      simp [interpolation, referencePhase, verticalCoordinate_im]
  intro h
  have hz : (z : ℂ).im = 0 := by
    rw [h, Complex.zero_im] at him
    cases upper
    · have ha : (a : ℝ) ≠ 1 := fun e => by
        have e' : a = 1 := Subtype.ext e
        subst a
        simp [interpolation, referencePhase] at h
      simp only [Bool.false_eq_true, ite_false, mul_zero, add_zero] at him
      rcases mul_eq_zero.mp him.symm with he | he
      · exact (ha (by linarith)).elim
      · linarith
    · simp only [ite_true] at him
      have hcoeff : (4 - 3 * (a : ℝ)) * (z : ℂ).im = 0 := by linarith
      exact (mul_eq_zero.mp hcoeff).resolve_left (by linarith)
  have hre := congrArg Complex.re h
  simp only [interpolation, ContinuousMap.coe_mk, Complex.add_re, Complex.smul_re,
    smul_eq_mul, Complex.zero_re] at hre
  rcases circle_re_eq_of_im_zero z hz with hr | hr
  · rw [verticalCoordinate_re_left _ z hr hz] at hre
    cases upper <;> norm_num [endpointHeight, referencePhase, Circle.coe_mul, hr, hz] at hre <;>
      linarith
  · rw [verticalCoordinate_re_right _ z hr hz] at hre
    cases upper <;> norm_num [referencePhase, Circle.coe_mul, hr, hz] at hre

/-- At the two regular cuts the vertical vector is transverse (F l.1276–1282). -/
theorem verticalCoordinate_ne_zero (upper : Bool) (z : Circle) :
    verticalCoordinate (endpointHeight upper) z ≠ 0 :=
  fun h => interpolation_ne_zero upper (0, z) (by simpa [interpolation] using h)

/-- The physical normal phase has degree zero before the insertion and
degree one afterwards. Thus the actual framing correction changes from
zero to minus one in the convention of F l.1276–1282. -/
theorem verticalPhase_degree (upper : Bool) :
    ((verticalCoordinate (endpointHeight upper)).normalizeToCircle
      (verticalCoordinate_ne_zero upper)).circleDegree = if upper then 1 else 0 := by
  have homotopy :
      ((verticalCoordinate (endpointHeight upper)).normalizeToCircle
        (verticalCoordinate_ne_zero upper)).Homotopic (referencePhase upper) :=
    ⟨{ toContinuousMap := (interpolation upper).normalizeToCircle (interpolation_ne_zero upper)
       map_zero_left := fun z => Circle.ext (by simp [interpolation])
       map_one_left := fun z => Circle.ext (by simp [interpolation]) }⟩
  rw [homotopy.circleDegree_eq]
  cases upper
  · exact ContinuousMap.circleDegree_const (1 : Circle)
  · simp [referencePhase, ContinuousMap.circleDegree_mul,
      ContinuousMap.circleDegree_const, ContinuousMap.circleDegree_id]

section Film

open CategoryTheory Gl2.Tangle MM7Endpoints

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Gl2.Pigments R}

local notation "B₀" => MorseModel.closedBoundary

/-- The stationary return arc identifies the two oriented ends of the
curl. It closes the local diagram without any further crossing
(F l.1272–1279). -/
def closingContext : DiagramContext P k Unit Empty :=
  .close Function.Embedding.ofIsEmpty .hole

/-- Close the curl using its unique physical return arc and keep the
original projected link in the other factor (F l.1272–1279). -/
def context (D : Diagram P k Empty) : DiagramContext P k Unit Empty :=
  .close Function.Embedding.ofIsEmpty
    (.reglue (Equiv.refl _) (.right D closingContext))

/-- The single port pair of the curl belongs to one component. The
closure preserves the labels and corrections of that component and of
the original exterior (F l.1272–1279). -/
def framedContext (D : FramedDiagram P k B₀) : FramedContext P k boundary B₀ where
  algebra := context D.diagram
  decorate E :=
    (SplitBirth.framedContext D).decorate
      { diagram := closingContext.plug E.diagram
        decoration :=
          { components := E.decoration.components
            boundaryComponent := Sum.elim Empty.elim Empty.elim
            boundary_shape := fun _ => Or.inl (fun x => nomatch x)
            overComponent := E.decoration.overComponent
            underComponent := E.decoration.underComponent
            correction := E.decoration.correction } }

/-- The closed positive curl is placed on the right of the physical
spectator and all its vertex squares (F l.1272–1279). -/
inductive Exterior : {C C' : Type} → {B : DiagramBoundary C} →
    {B' : DiagramBoundary C'} → FramedContext P k B B' → Type
  | split {L : FramedLink} {p : LinkPole L} {K : projectionVertices L p → Set (ℝ × ℝ)}
      (hK : ∀ v, IsVertexSquare L p v (K v))
      (hdisj : Pairwise (fun v w => Disjoint (K v) (K w)))
      (b : ℝ) (hb : ∀ a : Parameter L, point L p a 0 < b) :
      Exterior (framedContext (globalFramedDiagram hK hdisj P k))

/-- The continuation through the two levels of the placed band
(F l.1272–1279). -/
def Exterior.continued {C C' : Type} {B : DiagramBoundary C} {B' : DiagramBoundary C'}
    {H : FramedContext P k B B'} : Exterior H → SurfaceData (SlabSpace E3)
  | .split (L := L) (p := p) _ _ b _ => continuation L p b

/-- The two time directions of this reference positive curl with the
specified ordered normal frame (F l.1272–1283). -/
inductive Cell : {C : Type} → (B : DiagramBoundary C) → AdditionalKind Empty →
    FramedDiagram P k B → FramedDiagram P k B → Type
  | insert : Cell boundary (.reidemeisterOne .positive .create)
      (Presentation.initial.decorated 0) (Presentation.firstCurl.decorated 0)
  | remove : Cell boundary (.reidemeisterOne .positive .remove)
      (Presentation.firstCurl.decorated 0) (Presentation.initial.decorated 0)

/-- The vocabulary for the positive curl and its time reverse
(F l.1272–1283). -/
def templates : LocalTemplates P k Empty where
  additional := Cell
  morse _ _ _ _ := Empty
  exterior := Exterior

/-- Transport the same component in the reverse direction. The writhe
decreases by one and its normal correction increases by one
(F l.1276–1282). -/
def removeFraming :
    CurlTransport (Presentation.firstCurl.decorated (P := P) (k := k) 0)
      (Presentation.initial.decorated 0) .positive .remove :=
  { component := Equiv.refl (Fin 1)
    boundary := fun _ => rfl
    active := (0 : Fin 1)
    writhe := fun i => by
      have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      rw [hi]
      change (0 : ℤ) = 1 + (if (0 : Fin 1) = 0 then -1 else 0)
      norm_num
    correction := fun i => by
      have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      rw [hi]
      change (0 : ℤ) = -1 - (if (0 : Fin 1) = 0 then -1 else 0)
      norm_num }

/-- The placed positive insertion uses the same decorated ends as the
first clip of the MM7 reference (F l.1272–1283). -/
def insertion : AdditionalTemplate (templates (P := P) (k := k)) boundary
    (.reidemeisterOne .positive .create)
    (Presentation.initial.decorated 0) (Presentation.firstCurl.decorated 0) :=
  ⟨ReferenceClip.framing 0 .positiveCurl, .insert⟩

/-- The positive-curl insertion in its physical closing arc and
stationary spectator (F l.1272–1283). -/
def film (D : FramedDiagram P k B₀) (ext : Exterior (framedContext D)) :
    FramedMovie templates ((framedContext D).plug (Presentation.initial.decorated 0))
      ((framedContext D).plug (Presentation.firstCurl.decorated 0)) :=
  .inContext (framedContext D) ext (.additional (.reidemeisterOne .positive .create) insertion)

/-- The inverse clip uses the same geometric template in reverse time
(F l.1272–1283). -/
def removal : AdditionalTemplate (templates (P := P) (k := k)) boundary
    (.reidemeisterOne .positive .remove)
    (Presentation.firstCurl.decorated 0) (Presentation.initial.decorated 0) :=
  ⟨removeFraming, .remove⟩

/-- The same placed band traversed from the curled end to the straight
end (F l.1272–1283). -/
def reverseFilm (D : FramedDiagram P k B₀) (ext : Exterior (framedContext D)) :
    FramedMovie templates ((framedContext D).plug (Presentation.firstCurl.decorated 0))
      ((framedContext D).plug (Presentation.initial.decorated 0)) :=
  .inContext (framedContext D) ext (.additional (.reidemeisterOne .positive .remove) removal)

/-- The first positive insertion uses the positive cup of the red
completion, with its signed projection for the time reverse
(F l.1272–1283). -/
def evaluator : (templates (P := P) (k := k)).SignedEvaluator :=
  fun g => match g.model with
  | .insert => FoamCat.positiveCurlInclusion
  | .remove => FoamCat.positiveCurlProjection

/-- The signed coefficient on the oriented surviving resolution is the
positive undotted cup of the completed reference, for either pigment
of the newly closed circle (F l.1272–1283). -/
theorem insertion_entry (s t : Bool) :
    ((evaluator (insertion (P := P) (k := k))).f () true).val
      (fun _ => s) (MovieTool.MM7Recut.curlState s t) = ((P.r t)⁻¹ : Rˣ) := by
  change (FoamCat.positiveCurlInclusionFoam (P := P) (k := k)).val
    (fun _ => s) (MovieTool.MM7Recut.curlState s t) = _
  rw [← ExoticS4.Spikes.MM7CompletedCup.outer_entry,
    ExoticS4.Spikes.MM7CompletedCup.other_signs.1, one_smul]

/-- The local recut acts on the spectator and leaves the physical
return arc and the active clip unchanged (F l.1272–1283). -/
def recut {D E : Diagram P k Empty} (r : MovieTool.Recut D E) (U : Diagram P k Unit) :
    MovieTool.Recut ((context D).plug U) ((context E).plug U) :=
  SplitBirth.recut r (closingContext.plug U)

/-- Before or after the return arc is closed, the same local map
commutes with recutting the stationary spectator (F l.1272–1283). -/
theorem recut_map {D E : Diagram P k Empty} {U V : Diagram P k Unit}
    (r : MovieTool.Recut D E) (f : U.complex ⟶ V.complex) :
    (context D).map f ≫ (recut r V).iso.hom =
      (recut r U).iso.hom ≫ (context E).map f :=
  SplitBirth.recut_map r (closingContext.map f)

/-- In the untwisted reference framing the raw curl and the raw strand
both receive the same offset `-1`. The degree-zero movie map therefore
uses the effective correction at each end (F l.1276–1283). -/
def normalizedMap (D : FramedDiagram P k B₀) (ext : Exterior (framedContext D)) :
    (FoamCat.shiftCx (-1)).obj
      ((context D.diagram).plug ReidemeisterDiagram.positiveStrand).complex ⟶
    (FoamCat.shiftCx (-1)).obj
      ((context D.diagram).plug ReidemeisterDiagram.positiveCurl).complex :=
  (FoamCat.shiftCx (-1)).map
    ((film D ext).rawMap (LocalTemplates.SignedEvaluator.eventMap evaluator))

/-- For the time reverse the same common offset gives the projection in
the same framed grading (F l.1276–1283). -/
def normalizedReverseMap (D : FramedDiagram P k B₀) (ext : Exterior (framedContext D)) :
    (FoamCat.shiftCx (-1)).obj
      ((context D.diagram).plug ReidemeisterDiagram.positiveCurl).complex ⟶
    (FoamCat.shiftCx (-1)).obj
      ((context D.diagram).plug ReidemeisterDiagram.positiveStrand).complex :=
  (FoamCat.shiftCx (-1)).map
    ((reverseFilm D ext).rawMap (LocalTemplates.SignedEvaluator.eventMap evaluator))

/-- The chain-map square for recutting the stationary exterior of the
positive curl, in the common framing shift (F l.1272–1283). -/
def recutSquare {D E : Diagram P k Empty} {U V : Diagram P k Unit}
    (r : MovieTool.Recut D E) (f : U.complex ⟶ V.complex) : Prop :=
  let F := FoamCat.shiftCx (P := P) (k := k) (C := Empty) (-1)
  F.map ((context D).map f) ≫ F.map (recut r V).iso.hom =
    F.map (recut r U).iso.hom ≫ F.map ((context E).map f)

private theorem recut_normalized_map {D E : Diagram P k Empty} {U V : Diagram P k Unit}
    (r : MovieTool.Recut D E) (f : U.complex ⟶ V.complex) : recutSquare r f := by
  dsimp only [recutSquare]
  rw [← Functor.map_comp, ← Functor.map_comp, recut_map]

/-- The normalized inclusion and projection commute with the recut
cylinder before passing to homology (F l.1272–1283). -/
def RecutCommutes {D E : Diagram P k Empty} (r : MovieTool.Recut D E) : Prop :=
  recutSquare (U := Presentation.initial.diagram) (V := Presentation.firstCurl.diagram)
    r (evaluator insertion) ∧
  recutSquare (U := Presentation.firstCurl.diagram) (V := Presentation.initial.diagram)
    r (evaluator removal)

/-- Recutting through a stationary physical port commutes with either
normalized map (F l.1272–1283). -/
theorem recut_normalized {D E : Diagram P k Empty} (r : MovieTool.Recut D E) :
    RecutCommutes r :=
  ⟨recut_normalized_map (U := Presentation.initial.diagram)
      (V := Presentation.firstCurl.diagram) r (evaluator insertion),
    recut_normalized_map (U := Presentation.firstCurl.diagram)
      (V := Presentation.initial.diagram) r (evaluator removal)⟩

/-- The two time directions use the actual signed inclusion and
projection of the positive curl after the same common shift
(F l.1272–1283). -/
def normalizedEquiv (D : FramedDiagram P k B₀) :
    Cx.HEquiv
      ((FoamCat.shiftCx (-1)).obj
        ((context D.diagram).plug ReidemeisterDiagram.positiveStrand).complex)
      ((FoamCat.shiftCx (-1)).obj
        ((context D.diagram).plug ReidemeisterDiagram.positiveCurl).complex) :=
  ((context D.diagram).mapHEquiv
    (X := ReidemeisterDiagram.positiveStrand) (Y := ReidemeisterDiagram.positiveCurl)
    FoamCat.reidemeisterOnePos.symm).map (FoamCat.shiftFunctor P k Empty (-1))

/-- The homotopy equivalence retains the placed maps in both directions
(F l.1272–1283). -/
theorem normalizedEquiv_maps (D : FramedDiagram P k B₀) (ext : Exterior (framedContext D)) :
    (normalizedEquiv D).hom = normalizedMap D ext ∧
    (normalizedEquiv D).inv = normalizedReverseMap D ext :=
  ⟨rfl, rfl⟩

/-- The endpoint decoration uses the negative degree of the actual
vertical normal phase at each end of the reference band (F l.1276–1282). -/
theorem endpoint_correction (upper : Bool) (i : Fin 1) :
    ((if upper then Presentation.firstCurl else Presentation.initial).decorated
      (P := P) (k := k) 0).ledger.correction i =
      -((verticalCoordinate (endpointHeight upper)).normalizeToCircle
        (verticalCoordinate_ne_zero upper)).circleDegree := by
  rw [verticalPhase_degree]
  cases upper <;> rfl

end Film

end ExoticS4.Movie.SmoothSphericalCrossings.PositiveCurl


namespace ExoticS4.Movie.SphericalCobordism

open Set SmoothSphericalCrossings

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I" => Icc (PositiveCurl.endpointHeight false) (PositiveCurl.endpointHeight true)

variable {L : FramedLink} {p : LinkPole L} {K : projectionVertices L p → Set (ℝ × ℝ)}
  (hK : ∀ v, IsVertexSquare L p v (K v))

local notation "b₀" => Classical.choose (SplitBirth.exists_exterior_bound L p hK)

/-- The first positive Reidemeister I band in the original pole
coordinates, cut at the reference strand and curl (F l.1272–1283). -/
def positiveCurlBandTrace : SurfaceData (SlabSpace E3) :=
  traceOn (PositiveCurl.continuation L p b₀) I

/-- Every point of the critical band lies on the original stationary link
or the placed graph over the closing circle (F l.1272–1279). -/
theorem positiveCurlBandTrace_carrier :
    (positiveCurlBandTrace hK).carrier =
      (I ×ˢ (SplitBirth.profile L p).carrier) ∪
        PositiveCurl.graph b₀ '' {z | z.1 ∈ I ∧ z.2.1 ^ 2 + z.2.2 ^ 2 = 4} := by
  ext ⟨t, z⟩
  change ((t, z) ∈ (PositiveCurl.continuation L p b₀).carrier ∧ t ∈ I) ↔ _
  rw [PositiveCurl.continuation_mem_iff L p b₀
    (SplitBirth.exists_exterior_bound L p hK).choose_spec.1, PositiveCurl.core_carrier]
  constructor
  · rintro ⟨hs | ⟨u, hu, he⟩, ht⟩
    · exact Or.inl ⟨ht, hs⟩
    · exact Or.inr ⟨u, ⟨show u.1 ∈ I from congrArg Prod.fst he ▸ ht, hu.2⟩, he⟩
  · rintro (⟨ht, hs⟩ | ⟨u, hu, he⟩)
    · exact ⟨Or.inl hs, ht⟩
    · have he' : u.1 = t := congrArg Prod.fst he
      have ht : t ∈ I := he' ▸ hu.1
      have ht' : |u.1| < 1 := abs_lt.mpr ⟨by
        have h : -1 / 16 ≤ u.1 := hu.1.1
        linarith, by
        have h : u.1 ≤ 1 / 128 := hu.1.2
        linarith⟩
      exact ⟨Or.inr ⟨u, ⟨ht', hu.2⟩, he⟩, ht⟩

/-- Reverse the same placed trace by reflecting the height interval. The
spatial coordinates and both normal offsets are carried without change
(F l.1272–1283). -/
def positiveCurlReverseBandTrace : SurfaceData (SlabSpace E3) :=
  let flip := fun z : SlabSpace E3 =>
    (PositiveCurl.endpointHeight false + PositiveCurl.endpointHeight true - z.1, z.2)
  ⟨flip ⁻¹' (positiveCurlBandTrace hK).carrier, (positiveCurlBandTrace hK).f ∘ flip⟩

/-- The two levels exchange their complete defining equations as well
as their carriers when the positive curl is removed (F l.1272–1283). -/
theorem positiveCurlReverseBandTrace_endpoint (upper : Bool) (z : E3) :
    let tr := positiveCurlBandTrace hK
    let rev := positiveCurlReverseBandTrace hK
    ((PositiveCurl.endpointHeight upper, z) ∈ rev.carrier ↔
      (PositiveCurl.endpointHeight (!upper), z) ∈ tr.carrier) ∧
    rev.f (PositiveCurl.endpointHeight upper, z) =
      tr.f (PositiveCurl.endpointHeight (!upper), z) := by
  have he :
      PositiveCurl.endpointHeight false + PositiveCurl.endpointHeight true -
        PositiveCurl.endpointHeight upper = PositiveCurl.endpointHeight (!upper) := by
    cases upper <;> simp
  simp only [positiveCurlReverseBandTrace, mem_preimage, Function.comp_apply, he, and_self]

/-- The critical band has the same ordered normal equation throughout all
the original vertex squares (F l.1272–1279). -/
theorem positiveCurlBandTrace_exterior (z : SlabSpace (EuclideanSpace ℝ (Fin 3)))
    (v : projectionVertices L p) (hz : plane z.2 ∈ K v) :
    (positiveCurlBandTrace hK).f z = normalEquation L p z.2 :=
  PositiveCurl.continuation_exterior L p b₀ z
    (((SplitBirth.exists_exterior_bound L p hK).choose_spec.2 v _ hz).trans (lt_add_one b₀))

end ExoticS4.Movie.SphericalCobordism
