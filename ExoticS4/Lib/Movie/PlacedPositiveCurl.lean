/- A fixed-collar positive curl in a closed projected band (F l.1272–1283). -/
module

public import ExoticS4.Lib.Movie.MM7ReferenceReading
public import ExoticS4.Lib.Movie.SplitBirth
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

end ExoticS4.Movie.SmoothSphericalCrossings.PositiveCurl
