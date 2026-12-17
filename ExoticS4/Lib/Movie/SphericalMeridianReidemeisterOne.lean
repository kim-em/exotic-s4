/- Projected Reidemeister I events of the meridional cylinder (MWW (3.1), l.433–437). -/
module

public import ExoticS4.Lib.Movie.SphericalMeridianShear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Reidemeister I events of the meridional cylinder

The projected core can lose immersion only at the two extrema of its
second coordinate. The horizontal shear separates the two critical
heights, and both lie in the interior of the time cutoff's unit set.
For a sufficiently small transverse disk the second projection coordinate
is strictly monotone along each outer branch through its joining arc.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SphericalMeridianChart.MeridianSweep

open Set Metric PolePlacement
open scoped Real Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {L : FramedLink} {p : LinkPole L} {x : p.support}
  {C : SphericalMeridianChart p x} (A : C.MeridianSweep)

/-- The factor in the horizontal tangent at the parameter `σ * A.radius`
for `σ = ±1` (MWW (3.1), l.433–437). -/
def cuspEquation (σ t : ℝ) : ℝ :=
  Real.cos (2 * π * t) + σ * (A.shearCoefficient t * Real.sin (2 * π * t)) / (2 * A.radius)

private theorem sign_eq (σ : ℝ) (hσ : |σ| = 1) : σ = 1 ∨ σ = -1 := by
  simpa using (abs_eq (show (0 : ℝ) ≤ 1 by norm_num)).mp hσ

private theorem signed_radius_height {r σ : ℝ} (hr : 0 < r) (hσ : |σ| = 1) :
    σ * r / ((σ * r) ^ 2 + r ^ 2) = σ / (2 * r) := by
  rcases sign_eq σ hσ with rfl | rfl <;> field_simp <;> ring

private theorem deriv_eq_zero_iff {t u : ℝ} (hu : |u| < A.outer / 2) :
    deriv (A.shearedProjection t) u = 0 ↔
      ∃ σ : ℝ, |σ| = 1 ∧ u = σ * A.radius ∧ A.cuspEquation σ t = 0 := by
  let r := A.radius
  let ε := A.shearCoefficient t
  have hr : 0 < r := A.radius_pos
  have hd : u ^ 2 + r ^ 2 ≠ 0 := by positivity
  have he : deriv (A.shearedProjection t) u =
      deriv (fun v => meridianProjection ε r v t) u := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hu] with v hv
    exact A.shearedProjection_core t (show |v| < A.outer / 2 from hv).le
  rw [he, (hasDerivAt_meridianProjection hr).deriv]
  change (_, _) = ((0 : ℝ), 0) ↔ _
  rw [Prod.mk.injEq]
  have hy : (r ^ 2 - u ^ 2) / (u ^ 2 + r ^ 2) ^ 2 = 0 ↔ u = r ∨ u = -r := by
    rw [div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hd), sub_eq_zero, eq_comm (a := r ^ 2),
      sq_eq_sq_iff_eq_or_eq_neg]
  have htangent (σ : ℝ) (hσ : |σ| = 1) (huσ : u = σ * r) :
      Real.cos (2 * π * t) + ε * (u / (u ^ 2 + r ^ 2)) * Real.sin (2 * π * t) =
        A.cuspEquation σ t := by
    rw [huσ, signed_radius_height hr hσ, cuspEquation]
    simp only [ε, r]
    ring
  constructor
  · rintro ⟨hx, hzero⟩
    have hu0 : u ≠ 0 := by
      rcases hy.mp hzero with h | h
      · rw [h]
        exact hr.ne'
      · rw [h, neg_ne_zero]
        exact hr.ne'
    obtain ⟨σ, hσ, huσ⟩ : ∃ σ : ℝ, |σ| = 1 ∧ u = σ * r := by
      rcases hy.mp hzero with h | h
      · exact ⟨1, abs_one, by simpa using h⟩
      · exact ⟨-1, by simp, by simpa using h⟩
    refine ⟨σ, hσ, huσ, ?_⟩
    simp only [hzero, mul_zero, zero_mul, zero_sub, htangent σ hσ huσ] at hx
    have hm := neg_eq_zero.mp ((div_eq_zero_iff.mp hx).resolve_right (pow_ne_zero 2 hd))
    have hrc := (mul_eq_zero.mp hm).resolve_right (mul_ne_zero two_ne_zero hu0)
    exact (mul_eq_zero.mp hrc).resolve_left hr.ne'
  · rintro ⟨σ, hσ, huσ, h⟩
    have hzero := hy.mpr (by
      rw [huσ]
      rcases sign_eq σ hσ with rfl | rfl
      · exact Or.inl (one_mul r)
      · exact Or.inr (neg_one_mul r))
    simp [hzero, htangent σ hσ huσ, h]

private def plateauCuspEquation (σ t : ℝ) : ℝ :=
  Real.cos (2 * π * t) + (σ * (A.shearAmplitude / (2 * A.radius))) * Real.sin (2 * π * t) ^ 2

private theorem cuspEquation_eq_plateau {σ t : ℝ} (ht : |t - 1 / 4| ≤ 1 / 16) :
    A.cuspEquation σ t = A.plateauCuspEquation σ t := by
  rw [cuspEquation, plateauCuspEquation, A.shearCoefficient_eq_of_abs_le ht]
  ring

private theorem abs_plateau_coefficient {σ : ℝ} (hσ : |σ| = 1) :
    |σ * (A.shearAmplitude / (2 * A.radius))| ≤ 1 / 4 := by
  have hr := A.radius_pos
  have ha := A.shearAmplitude_pos
  rw [abs_mul, hσ, one_mul, abs_of_pos (div_pos ha (by positivity)), div_le_iff₀ (by positivity)]
  linarith [A.shearAmplitude_le]

/-- The cosine at the start of the constant part of the time cutoff
exceeds the bound for contacts with the exterior (MWW (3.1)). -/
theorem cos_at_plateau_start : 3 / 8 < Real.cos (2 * π * (3 / 16)) := by
  rw [show 2 * π * (3 / 16) = π / 2 - π / 8 by ring, Real.cos_pi_div_two_sub,
    Real.sin_pi_div_eight]
  have := Real.lt_sqrt_of_sq_lt (show (3 / 4 : ℝ) ^ 2 < 2 - √2 by
    have hstrict : √(2 : ℝ) < 23 / 16 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith)
  linarith

/-- The cosine at the end of the constant part of the time cutoff
is the negative of its value at the start (MWW (3.1)). -/
theorem cos_at_plateau_end : Real.cos (2 * π * (5 / 16)) < -3 / 8 := by
  rw [show 2 * π * (5 / 16) = π - 2 * π * (3 / 16) by ring, Real.cos_pi_sub]
  linarith [cos_at_plateau_start]

/-- The cosine of the meridian angle decreases strictly through the
front transfer (MWW (3.1)). -/
theorem strictAntiOn_cos_height : StrictAntiOn (fun t : ℝ => Real.cos (2 * π * t))
    (Icc 0 (1 / 2)) := by
  intro s hs t ht hst
  have hp : 0 < 2 * π := by positivity
  have hmem {z : ℝ} (hz : z ∈ Icc (0 : ℝ) (1 / 2)) : 2 * π * z ∈ Icc 0 π :=
    ⟨mul_nonneg hp.le hz.1, by nlinarith [mul_le_mul_of_nonneg_left hz.2 hp.le]⟩
  exact Real.strictAntiOn_cos (hmem hs) (hmem ht) (mul_lt_mul_of_pos_left hst hp)

/-- At a core cusp the cosine of the meridian angle has absolute value
at most one quarter (MWW (3.1), l.433–437). -/
theorem abs_cos_le_of_cuspEquation {σ t : ℝ} (hσ : |σ| = 1)
    (ht : t ∈ Icc (0 : ℝ) (1 / 2)) (h : A.cuspEquation σ t = 0) :
    |Real.cos (2 * π * t)| ≤ 1 / 4 := by
  have hB := A.shearCoefficient_mul_sin_mem_Icc ht
  have hr := A.radius_pos
  rw [cuspEquation, add_eq_zero_iff_eq_neg] at h
  rw [h, abs_neg, abs_div, abs_mul, hσ, one_mul, abs_of_nonneg hB.1,
    abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
  linarith [hB.2, A.shearAmplitude_le]

private theorem cuspEquation_mem_plateau {σ t : ℝ} (hσ : |σ| = 1)
    (ht : t ∈ Icc (0 : ℝ) (1 / 2)) (h : A.cuspEquation σ t = 0) :
    t ∈ Ioo (3 / 16) (5 / 16) := by
  have hb := abs_le.mp (A.abs_cos_le_of_cuspEquation hσ ht h)
  constructor
  · by_contra! hle
    have hcos := strictAntiOn_cos_height.antitoneOn ht (by norm_num : (3 / 16 : ℝ) ∈
      Icc 0 (1 / 2)) hle
    linarith [cos_at_plateau_start, hb.2]
  · by_contra! hle
    have hcos := strictAntiOn_cos_height.antitoneOn (by norm_num : (5 / 16 : ℝ) ∈
      Icc 0 (1 / 2)) ht hle
    linarith [cos_at_plateau_end, hb.1]

private theorem hasDerivAt_plateauCuspEquation (σ t : ℝ) :
    let b := σ * (A.shearAmplitude / (2 * A.radius))
    HasDerivAt (A.plateauCuspEquation σ)
      (-(2 * π) * Real.sin (2 * π * t) * (1 - 2 * b * Real.cos (2 * π * t))) t := by
  let b := σ * (A.shearAmplitude / (2 * A.radius))
  have h := (hasDerivAt_id t).const_mul (2 * π)
  have hs := (Real.hasDerivAt_sin (2 * π * t)).comp t h
  have hc := (Real.hasDerivAt_cos (2 * π * t)).comp t h
  convert hc.add ((hs.pow 2).const_mul b) using 1
  · rfl
  · simp only [Function.comp_apply, b]
    ring

private theorem plateauCuspEquation_deriv_neg {σ t : ℝ} (hσ : |σ| = 1)
    (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) : deriv (A.plateauCuspEquation σ) t < 0 := by
  let b := σ * (A.shearAmplitude / (2 * A.radius))
  have hp : 0 < 2 * π := by positivity
  have hs : 0 < Real.sin (2 * π * t) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hp ht.1)
      (by nlinarith [mul_lt_mul_of_pos_left ht.2 hp])
  have hprod : |2 * b * Real.cos (2 * π * t)| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have h := mul_le_mul_of_nonneg_left (A.abs_plateau_coefficient hσ) (by norm_num : (0 : ℝ) ≤ 2)
    exact (mul_le_mul h (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [(A.hasDerivAt_plateauCuspEquation σ t).deriv]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hp) hs)
    (by linarith [(abs_le.mp hprod).2])

private theorem plateauCuspEquation_strictAntiOn {σ : ℝ} (hσ : |σ| = 1) :
    StrictAntiOn (A.plateauCuspEquation σ) (Icc 0 (1 / 2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun t _ => (A.hasDerivAt_plateauCuspEquation σ t).continuousAt.continuousWithinAt
  · rw [interior_Icc]
    exact fun _ ht => A.plateauCuspEquation_deriv_neg hσ ht

/-- For each sign the cusp equation has exactly one zero in the front
transfer (MWW (3.1), l.433–437). -/
theorem existsUnique_front_core_cusp {σ : ℝ} (hσ : |σ| = 1) :
    ∃! t : ℝ, t ∈ Icc 0 (1 / 2) ∧ A.cuspEquation σ t = 0 := by
  let g := A.plateauCuspEquation σ
  let b := σ * (A.shearAmplitude / (2 * A.radius))
  have hterm (t : ℝ) : |b * Real.sin (2 * π * t) ^ 2| ≤ 1 / 4 := by
    have hs : Real.sin (2 * π * t) ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (2 * π * t), sq_nonneg (Real.cos (2 * π * t))]
    rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.sin (2 * π * t)))]
    exact (mul_le_of_le_one_right (abs_nonneg b) hs).trans (A.abs_plateau_coefficient hσ)
  have hlo : 0 < g (3 / 16) := by
    change 0 < Real.cos (2 * π * (3 / 16)) + b * Real.sin (2 * π * (3 / 16)) ^ 2
    linarith [cos_at_plateau_start, (abs_le.mp (hterm (3 / 16))).1]
  have hhi : g (5 / 16) < 0 := by
    change Real.cos (2 * π * (5 / 16)) + b * Real.sin (2 * π * (5 / 16)) ^ 2 < 0
    linarith [cos_at_plateau_end, (abs_le.mp (hterm (5 / 16))).2]
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun t =>
    (A.hasDerivAt_plateauCuspEquation σ t).continuousAt
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Ioo' (by norm_num : (3 / 16 : ℝ) ≤ 5 / 16)
    hc.continuousOn (show (0 : ℝ) ∈ Ioo (g (5 / 16)) (g (3 / 16)) from ⟨hhi, hlo⟩)
  have ht' : t ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hEq {z : ℝ} (hz : z ∈ Ioo (3 / 16 : ℝ) (5 / 16)) : A.cuspEquation σ z = g z :=
    A.cuspEquation_eq_plateau (abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  refine ⟨t, ⟨ht', (hEq ht).trans hgt⟩, ?_⟩
  intro z hz
  exact (A.plateauCuspEquation_strictAntiOn hσ).injOn hz.1 ht'
    (((hEq (A.cuspEquation_mem_plateau hσ hz.1 hz.2)).symm.trans hz.2).trans hgt.symm)

private theorem quarter_plateauCuspEquation (σ : ℝ) :
    A.plateauCuspEquation σ (1 / 4) = σ * (A.shearAmplitude / (2 * A.radius)) := by
  rw [plateauCuspEquation, show 2 * π * (1 / 4) = π / 2 by ring,
    Real.cos_pi_div_two, Real.sin_pi_div_two, one_pow, mul_one, zero_add]

/-- The front transfer has exactly two nonimmersed core parameters. They
occur at the negative and positive extrema in that order, with the time
cutoff constant near both (MWW (3.1), l.433–437). -/
private theorem front_core_critical_heights :
    ∃ tNeg ∈ Ioo (3 / 16) (1 / 4), ∃ tPos ∈ Ioo (1 / 4) (5 / 16),
      A.cuspEquation (-1) tNeg = 0 ∧ A.cuspEquation 1 tPos = 0 ∧
      ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ u : ℝ, |u| < A.outer / 2 →
        (deriv (A.shearedProjection t) u = 0 ↔
          (t = tNeg ∧ u = -A.radius) ∨ (t = tPos ∧ u = A.radius)) := by
  have hn : |(-1 : ℝ)| = 1 := by simp
  obtain ⟨tNeg, ⟨hNeg, heNeg⟩, huNeg⟩ := A.existsUnique_front_core_cusp hn
  obtain ⟨tPos, ⟨hPos, hePos⟩, huPos⟩ := A.existsUnique_front_core_cusp (abs_one (α := ℝ))
  have hpNeg := A.cuspEquation_mem_plateau hn hNeg heNeg
  have hpPos := A.cuspEquation_mem_plateau (abs_one (α := ℝ)) hPos hePos
  have hb {t : ℝ} (h : t ∈ Ioo (3 / 16 : ℝ) (5 / 16)) : |t - 1 / 4| ≤ 1 / 16 :=
    abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  have hm : (1 / 4 : ℝ) ∈ Icc 0 (1 / 2) := by norm_num
  have hb₀ : 0 < A.shearAmplitude / (2 * A.radius) :=
    div_pos A.shearAmplitude_pos (mul_pos two_pos A.radius_pos)
  have hoNeg : tNeg < 1 / 4 := by
    by_contra! h
    have hi := (A.plateauCuspEquation_strictAntiOn hn).antitoneOn hm hNeg h
    rw [← A.cuspEquation_eq_plateau (hb hpNeg), heNeg, A.quarter_plateauCuspEquation] at hi
    linarith
  have hoPos : 1 / 4 < tPos := by
    by_contra! h
    have hi := (A.plateauCuspEquation_strictAntiOn (abs_one (α := ℝ))).antitoneOn hPos hm h
    rw [← A.cuspEquation_eq_plateau (hb hpPos), hePos, A.quarter_plateauCuspEquation] at hi
    linarith
  refine ⟨tNeg, ⟨hpNeg.1, hoNeg⟩, tPos, ⟨hoPos, hpPos.2⟩, heNeg, hePos, ?_⟩
  intro t ht u hu
  rw [A.deriv_eq_zero_iff hu]
  constructor
  · rintro ⟨σ, hσ, huσ, hc⟩
    rcases sign_eq σ hσ with rfl | rfl
    · exact Or.inr ⟨huPos t ⟨ht, hc⟩, by simpa using huσ⟩
    · exact Or.inl ⟨huNeg t ⟨ht, hc⟩, by simpa using huσ⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨-1, hn, (neg_one_mul _).symm, heNeg⟩
    · exact ⟨1, abs_one, (one_mul _).symm, hePos⟩

/-- Reflection of the movie height carries this list of nonimmersed core
parameters to the back transfer (MWW (3.1), l.433–437). -/
theorem shearedProjection_reflect (t u : ℝ) :
    A.shearedProjection (1 - t) u = A.shearedProjection t u := by
  unfold shearedProjection
  rw [A.shearedRead_axis_reflect]
  rfl

/-- The two transfers encounter the same two cusp parameters when run in
the common direction of MWW (3.1), l.433–437. -/
theorem core_critical_heights :
    ∃ tNeg ∈ Ioo (3 / 16) (1 / 4), ∃ tPos ∈ Ioo (1 / 4) (5 / 16),
      A.cuspEquation (-1) tNeg = 0 ∧ A.cuspEquation 1 tPos = 0 ∧
      ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ u : ℝ, |u| < A.outer / 2 →
        (deriv (A.shearedProjection t) u = 0 ↔
          (t = tNeg ∧ u = -A.radius) ∨ (t = tPos ∧ u = A.radius)) ∧
        (deriv (A.shearedProjection (1 - t)) u = 0 ↔
          (t = tNeg ∧ u = -A.radius) ∨ (t = tPos ∧ u = A.radius)) := by
  obtain ⟨tNeg, hNeg, tPos, hPos, heNeg, hePos, h⟩ := A.front_core_critical_heights
  refine ⟨tNeg, hNeg, tPos, hPos, heNeg, hePos, fun t ht u hu => ⟨h t ht u hu, ?_⟩⟩
  rw [show A.shearedProjection (1 - t) = A.shearedProjection t from
    funext (A.shearedProjection_reflect t)]
  exact h t ht u hu

private theorem axisRadius_eq_of_abs_le {u : ℝ} (hu : |u| ≤ A.outer / 2) :
    A.axisRadius u = A.radius := by
  unfold axisRadius
  rw [A.cutoff.one (by rw [mem_closedBall_zero_iff, norm_axis_eq_abs]; exact hu),
    Pi.one_apply, one_mul]

private theorem abs_vertical_lt_on_join (t : ℝ) {u : ℝ} (hu : A.outer / 2 ≤ |u|) :
    |(A.shearedProjection t u).2| < 1 / (2 * A.radius) := by
  have hr := A.radius_pos
  have h₂ : 2 * A.radius ≤ |u| := by linarith [A.radius_le]
  have hu₀ : u ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) h₂)
  have hd : 0 < u ^ 2 + A.axisRadius u ^ 2 := by positivity
  rw [A.shearedProjection_snd, abs_div, abs_of_pos hd, div_lt_div_iff₀ hd (by positivity)]
  rcases h₂.eq_or_lt with h | h
  · rw [A.axisRadius_eq_of_abs_le (by linarith [A.radius_le])]
    nlinarith [sq_abs u, sq_pos_of_pos hr]
  · nlinarith [mul_pos (sub_pos.mpr h) (abs_pos.mpr hu₀), sq_abs u,
      sq_nonneg (A.axisRadius u)]

private theorem core_vertical_eq_iff {u σ : ℝ} (hσ : |σ| = 1) :
    u / (u ^ 2 + A.radius ^ 2) = σ / (2 * A.radius) ↔ u = σ * A.radius := by
  have hr := A.radius_pos
  constructor
  · intro h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    rcases sign_eq σ hσ with rfl | rfl
    · have hs : (u - A.radius) ^ 2 = 0 := by linear_combination -h
      rw [one_mul]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
    · have hs : (u + A.radius) ^ 2 = 0 := by linear_combination h
      rw [neg_one_mul]
      exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hs)
  · rintro rfl
    exact signed_radius_height hr hσ

/-- At either extremal second coordinate of the core, its point is the
unique material point in the projected still. This excludes any joining
arc or stationary exterior at the projected cusp of the actual meridional
cylinder (MWW (3.1), l.433–437 and Lemma 4.11). -/
theorem eq_axis_of_extremal_projection {z : E3} (hz : z ∈ C.sourceData.carrier)
    {σ : ℝ} (hσ : |σ| = 1) (t : ℝ)
    (hy : A.shearedRead t z 1 = σ / (2 * A.radius)) :
    z = WithLp.toLp 2 ![σ * A.radius, 0, 0] := by
  have hr := A.radius_pos
  have htarget : |σ / (2 * A.radius)| = 1 / (2 * A.radius) := by
    rw [abs_div, hσ, abs_of_pos (by positivity)]
  by_cases he : A.outer ≤ ‖z‖
  · have hl := A.meridianRead_exterior_bound he
    rw [(A.sheared_stationary_exterior t he).1] at hy
    have hv : |meridianRead 0 0 z 1| ≤ ‖meridianRead 0 0 z‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (meridianRead 0 0 z) 1
    rw [hy, htarget] at hv
    exact ((one_div_lt_one_div_of_lt (mul_pos two_pos hr)
      (by linarith [A.radius_le, A.outer_pos] : 2 * A.radius < A.outer)).not_ge
      (hv.trans hl)).elim
  · rw [A.source_axis hz (lt_of_not_ge he)] at hy ⊢
    change (A.shearedProjection t (z 0)).2 = _ at hy
    by_cases hu : |z 0| ≤ A.outer / 2
    · rw [A.shearedProjection_core t hu, meridianProjection_eq_coords] at hy
      rw [(A.core_vertical_eq_iff hσ).mp hy]
    · have hi := A.abs_vertical_lt_on_join t (lt_of_not_ge hu).le
      rw [hy, htarget] at hi
      exact (lt_irrefl _ hi).elim

private theorem continuous_vertical :
    Continuous (fun u : ℝ => u / (u ^ 2 + A.axisRadius u ^ 2)) := by
  have haxis : Continuous (fun u : ℝ => (WithLp.toLp 2 ![u, 0, 0] : E3)) := by fun_prop
  have ha : Continuous A.axisRadius :=
    (A.cutoff.smooth.continuous.comp haxis).mul continuous_const
  have hden (u : ℝ) : u ^ 2 + A.axisRadius u ^ 2 ≠ 0 := by
    by_cases hu : u = 0
    · rw [hu, A.axisRadius_eq_of_abs_le (by simpa using (half_pos A.outer_pos).le)]
      have := A.radius_pos
      positivity
    · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg _)).ne'
  exact continuous_id.div ((continuous_id.pow 2).add (ha.pow 2)) hden

/-- An arbitrarily short open material interval about the projected cusp
contains the entire preimage of a sufficiently small open interval of
second coordinates. The interval works uniformly in movie height and
excludes both joins and the stationary exterior. The points of the physical
sheared trace retain their original ordered defining values
(MWW (3.1), l.433–437 and Lemma 4.11). -/
theorem exists_cusp_projection_neighborhood {σ : ℝ} (hσ : |σ| = 1)
    {U : Set ℝ} (hU : IsOpen U) (hσU : σ * A.radius ∈ U) :
    ∃ V : Set ℝ, IsOpen V ∧ σ / (2 * A.radius) ∈ V ∧
      ∀ (t : ℝ) (y : E3), (t, y) ∈ A.shearedTrace.carrier → y 1 ∈ V →
        ∃ u ∈ U, |u| < A.outer / 2 ∧
          y = A.shearedRead t (WithLp.toLp 2 ![u, 0, 0]) ∧
          A.shearedTrace.f (t, y) = C.sourceData.f (WithLp.toLp 2 ![u, 0, 0]) := by
  let r := A.radius
  let ρ := A.outer
  let y₀ := σ / (2 * r)
  let J := U ∩ {u : ℝ | |u| < ρ / 2}
  let f (u : ℝ) := u / (u ^ 2 + A.axisRadius u ^ 2)
  let K := Icc (-ρ) ρ \ J
  have hr : 0 < r := A.radius_pos
  have hρ : 0 < ρ := A.outer_pos
  have hJ : IsOpen J := hU.inter (isOpen_lt continuous_abs continuous_const)
  have hK : IsCompact K := isCompact_Icc.diff hJ
  have hσJ : σ * r ∈ J := by
    refine ⟨hσU, ?_⟩
    change |σ * r| < ρ / 2
    rw [abs_mul, hσ, one_mul, abs_of_pos hr]
    linarith [A.radius_le]
  have hy₀ : |y₀| = 1 / (2 * r) := by
    unfold y₀
    rw [abs_div, hσ, abs_of_pos (by positivity)]
  have hyNot : y₀ ∉ f '' K := by
    rintro ⟨u, hu, hy⟩
    let z : E3 := WithLp.toLp 2 ![u, 0, 0]
    have hb : ‖z‖ < C.radius := by
      rw [show ‖z‖ = |u| from norm_axis_eq_abs u]
      exact (abs_le.mpr hu.1).trans_lt A.outer_lt
    have hz : z ∈ C.sourceData.carrier := by
      apply (C.lift_mem_link_iff (mem_ball_zero_iff.mpr hb)).mpr
      ext i
      fin_cases i <;> rfl
    have hcoord : A.shearedRead 0 z 1 = y₀ := (A.shearedProjection_snd 0 u).trans hy
    have he := A.eq_axis_of_extremal_projection hz hσ 0 hcoord
    have hueq : u = σ * r := congrArg (fun w : E3 => w 0) he
    exact hu.2 (hueq.symm ▸ hσJ)
  let V := {y : ℝ | 1 / ρ < |y|} ∩ (f '' K)ᶜ
  refine ⟨V, (isOpen_lt continuous_const continuous_abs).inter
    ((hK.image A.continuous_vertical).isClosed.isOpen_compl), ⟨?_, hyNot⟩, ?_⟩
  · change 1 / ρ < |y₀|
    rw [hy₀]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith [A.radius_le])
  intro t y hy hyV
  obtain ⟨q, hq⟩ := A.shear.surjective (t, y)
  change A.shear q = (t, y) at hq
  have he : q.1 = t := (A.shear_fst q).symm.trans (congrArg Prod.fst hq)
  have hq₀ : (t, q.2) = q := Prod.ext he.symm rfl
  have hq' : A.shear (t, q.2) = (t, y) := (congrArg A.shear hq₀).trans hq
  have hm := A.shearedTrace_at_shear (t, q.2)
  rw [hq'] at hm
  obtain ⟨z, hz, hzq, hf⟩ := A.trace_exists_source (hm.1.mp hy)
  have hsyz : A.shearedRead t z = y := by
    unfold shearedRead
    rw [hzq, hq']
  have hsmall : ‖z‖ < ρ := by
    by_contra! h
    have hb := A.meridianRead_exterior_bound h
    rw [(A.sheared_stationary_exterior t h).1] at hsyz
    have hnorm : |y 1| ≤ ‖y‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y 1
    exact (not_lt_of_ge (hnorm.trans (hsyz ▸ hb))) hyV.1
  let u := z 0
  have hzAxis : z = WithLp.toLp 2 ![u, 0, 0] := A.source_axis hz hsmall
  have hproj : f u = y 1 := by
    have hp := A.shearedProjection_snd t u
    change A.shearedRead t (WithLp.toLp 2 ![u, 0, 0]) 1 = f u at hp
    rwa [← hzAxis, hsyz, eq_comm] at hp
  have huBound : u ∈ Icc (-ρ) ρ := by
    rw [hzAxis, norm_axis_eq_abs] at hsmall
    exact abs_le.mp hsmall.le
  have huJ : u ∈ J := by
    by_contra huJ
    exact hyV.2 ⟨u, ⟨huBound, huJ⟩, hproj⟩
  exact ⟨u, huJ.1, huJ.2, hsyz.symm.trans (congrArg (A.shearedRead t) hzAxis),
    hm.2.trans (hf.trans (congrArg C.sourceData.f hzAxis))⟩

private theorem mobius_meridian_coordinates {r σ v : ℝ} (hr : 0 < r)
    (hσ : |σ| = 1) (hv : v ≠ 1) :
    let u := σ * r * ((1 + v) / (1 - v))
    u / (u ^ 2 + r ^ 2) = σ / r * (1 / 2 - v ^ 2 / (1 + v ^ 2)) ∧
      r / (u ^ 2 + r ^ 2) = (1 / 2 - v / (1 + v ^ 2)) / r := by
  intro u
  have hd : u ^ 2 + r ^ 2 ≠ 0 := by positivity
  have hv₁ : 1 - v ≠ 0 := sub_ne_zero.mpr hv.symm
  have hv₂ : 1 + v ^ 2 ≠ 0 := by positivity
  constructor
  · field_simp [hd, hr.ne', hv₂]
    dsimp [u]
    rcases sign_eq σ hσ with rfl | rfl <;> field_simp [hv₁] <;> ring
  · field_simp [hd, hr.ne', hv₂]
    dsimp [u]
    rcases sign_eq σ hσ with rfl | rfl <;> field_simp [hv₁] <;> ring

/-- Rational coordinates for the two Reidemeister I germs in a sweep
(MWW (3.1), l.433–437). The source parameter is Möbius about the extremum.
In the target use `Y = 1/2 - σ r y` and subtract the displayed function
of `y` from `x`. The rescaling of this difference is invertible locally
where `Y < 1` and the shear factor `B` is nonzero. With the further
coordinate `w = v / √(1 + v²)` the planar germ is
`(w², w * (w² - σ r * cuspEquation / B))`, after multiplying the
second target coordinate by `√(1 - Y)`. The last equality retains the
depth for the oriented crossing comparison. -/
private theorem core_cusp_coordinates {σ t v : ℝ} (hσ : |σ| = 1) (hv : v ≠ 1)
    (hu : |σ * A.radius * ((1 + v) / (1 - v))| ≤ A.outer / 2)
    (hB : A.shearCoefficient t * Real.sin (2 * π * t) ≠ 0) :
    let u := σ * A.radius * ((1 + v) / (1 - v))
    let q := A.shearedProjection t u
    let B := A.shearCoefficient t * Real.sin (2 * π * t)
    let Y := 1 / 2 - σ * A.radius * q.2
    Y = v ^ 2 / (1 + v ^ 2) ∧
      σ * A.radius ^ 2 / (B * (1 - Y)) *
        (q.1 - (Real.cos (2 * π * t) + B * q.2) / (2 * A.radius)) =
          v * (Y - σ * A.radius * A.cuspEquation σ t / B) ∧
      A.shearedRead t (WithLp.toLp 2 ![u, 0, 0]) 2 =
        Real.sin (2 * π * t) / A.radius * (1 / 2 - v / (1 + v ^ 2)) := by
  intro u q B Y
  let r := A.radius
  have hr : 0 < r := A.radius_pos
  have hσ₂ : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  have hv₂ : 1 + v ^ 2 ≠ 0 := by positivity
  obtain ⟨hy, hn⟩ := mobius_meridian_coordinates hr hσ hv
  change u / (u ^ 2 + r ^ 2) = _ at hy
  change r / (u ^ 2 + r ^ 2) = _ at hn
  have hu' : |u| ≤ A.outer / 2 := hu
  have hyq : q.2 = σ / r * (1 / 2 - v ^ 2 / (1 + v ^ 2)) := by
    change (A.shearedProjection t u).2 = _
    rw [A.shearedProjection_core t hu', meridianProjection_eq_coords]
    exact hy
  have hxq : q.1 = (1 / 2 - v / (1 + v ^ 2)) / r *
      (Real.cos (2 * π * t) + B * q.2) := by
    change (A.shearedProjection t u).1 = _ * (_ + B * (A.shearedProjection t u).2)
    rw [show (1 / 2 - v / (1 + v ^ 2)) / r = r / (u ^ 2 + r ^ 2) from hn.symm]
    rw [A.shearedProjection_core t hu', meridianProjection_eq_coords]
    dsimp only [B]
    ring
  have hY : Y = v ^ 2 / (1 + v ^ 2) := by
    have hk : σ * r * (σ / r) = 1 := by field_simp [hr.ne']; nlinarith
    change 1 / 2 - σ * r * q.2 = _
    rw [hyq, ← mul_assoc, hk, one_mul]
    ring
  have hY₀ : 1 - Y ≠ 0 := by
    rw [hY]
    exact sub_ne_zero.mpr ((div_lt_one (by positivity)).mpr (by linarith)).ne'
  refine ⟨hY, ?_, ?_⟩
  · rw [hxq, cuspEquation, hyq, hY]
    change σ * r ^ 2 / (B * (1 - v ^ 2 / (1 + v ^ 2))) *
        ((1 / 2 - v / (1 + v ^ 2)) / r *
          (Real.cos (2 * π * t) + B * (σ / r * (1 / 2 - v ^ 2 / (1 + v ^ 2)))) -
          (Real.cos (2 * π * t) + B * (σ / r * (1 / 2 - v ^ 2 / (1 + v ^ 2)))) /
            (2 * r)) =
      v * (v ^ 2 / (1 + v ^ 2) - σ * r * (Real.cos (2 * π * t) + σ * B / (2 * r)) / B)
    have hy₀ : 1 - v ^ 2 / (1 + v ^ 2) ≠ 0 := hY ▸ hY₀
    have hB₀ : B ≠ 0 := hB
    rcases sign_eq σ hσ with rfl | rfl <;> field_simp [hB₀, hr.ne', hv₂, hy₀] <;> ring
  · rw [A.shearedRead_core t hu]
    change r * Real.sin (2 * π * t) / (u ^ 2 + r ^ 2) =
      Real.sin (2 * π * t) / r * (1 / 2 - v / (1 + v ^ 2))
    rw [mul_div_right_comm, hn]
    ring

/-- The time coordinate in the cubic Reidemeister I model
(MWW (3.1), l.433–437). -/
def cuspTimeParameter (σ t : ℝ) : ℝ :=
  σ * A.radius * A.cuspEquation σ t / (A.shearCoefficient t * Real.sin (2 * π * t))

/-- In local source and target coordinates the projected germ of the actual
meridional core has the cubic Reidemeister I form. The formula also gives
the depth inherited from the sheared spatial strand
(MWW (3.1), l.433–437). -/
theorem core_cusp_cubic {σ t v : ℝ} (hσ : |σ| = 1) (hv : v ≠ 1)
    (hu : |σ * A.radius * ((1 + v) / (1 - v))| ≤ A.outer / 2)
    (hB : A.shearCoefficient t * Real.sin (2 * π * t) ≠ 0) :
    let u := σ * A.radius * ((1 + v) / (1 - v))
    let w := v / √(1 + v ^ 2)
    let q := A.shearedProjection t u
    let B := A.shearCoefficient t * Real.sin (2 * π * t)
    let Y := 1 / 2 - σ * A.radius * q.2
    let X := √(1 - Y) * (σ * A.radius ^ 2 / (B * (1 - Y)) *
      (q.1 - (Real.cos (2 * π * t) + B * q.2) / (2 * A.radius)))
    Y = w ^ 2 ∧ X = w * (w ^ 2 - A.cuspTimeParameter σ t) ∧
      A.shearedRead t (WithLp.toLp 2 ![u, 0, 0]) 2 =
        Real.sin (2 * π * t) / A.radius * (1 / 2 - v / (1 + v ^ 2)) := by
  intro u w q B Y X
  obtain ⟨hY, hX, hz⟩ := A.core_cusp_coordinates hσ hv hu hB
  change Y = _ at hY
  have hW : w ^ 2 = Y := by
    change (v / √(1 + v ^ 2)) ^ 2 = Y
    rw [div_pow, Real.sq_sqrt (by positivity), hY]
  have hS : √(1 - Y) = (√(1 + v ^ 2))⁻¹ := by
    rw [hY, ← Real.sqrt_inv]
    congr 1
    have hv₂ : 1 + v ^ 2 ≠ 0 := by positivity
    field_simp [hv₂]
    ring
  refine ⟨hW.symm, ?_, hz⟩
  change √(1 - Y) * _ = _
  change σ * A.radius ^ 2 / (B * (1 - Y)) *
    (q.1 - (Real.cos (2 * π * t) + B * q.2) / (2 * A.radius)) =
      v * (Y - A.cuspTimeParameter σ t) at hX
  rw [hX, hS, hW]
  change _ = (v / √(1 + v ^ 2)) * _
  ring

private theorem shearFactor_pos_of_plateau {t : ℝ} (ht : |t - 1 / 4| ≤ 1 / 16) :
    0 < A.shearCoefficient t * Real.sin (2 * π * t) := by
  have hp : 0 < 2 * π := by positivity
  have h0 : 0 < t := by linarith [(abs_le.mp ht).1]
  have h1 : t < 1 / 2 := by linarith [(abs_le.mp ht).2]
  have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos hp h0)
    (by nlinarith [mul_lt_mul_of_pos_left h1 hp])
  rw [A.shearCoefficient_eq_of_abs_le ht]
  exact mul_pos (mul_pos A.shearAmplitude_pos hs) hs

/-- The time parameter of the projected cubic model crosses zero with
positive derivative at the negative extremum and negative derivative at
the positive extremum. These are the entrance and exit Reidemeister I
germs of the front transfer (MWW (3.1), l.433–437). -/
theorem front_cuspTimeParameter_deriv_sign {σ t : ℝ} (hσ : |σ| = 1)
    (ht : t ∈ Icc (0 : ℝ) (1 / 2)) (hc : A.cuspEquation σ t = 0) :
    0 < -σ * deriv (A.cuspTimeParameter σ) t := by
  let g := A.plateauCuspEquation σ
  let B (s : ℝ) := A.shearCoefficient s * Real.sin (2 * π * s)
  have hr := A.radius_pos
  have htp := A.cuspEquation_mem_plateau hσ ht hc
  have hab : |t - 1 / 4| < 1 / 16 := abs_lt.mpr ⟨by linarith [htp.1], by linarith [htp.2]⟩
  have ho : IsOpen {s : ℝ | |s - 1 / 4| < 1 / 16} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  have hN := ho.mem_nhds hab
  have he : A.cuspEquation σ =ᶠ[𝓝 t] g := by
    filter_upwards [hN] with s hs
    exact A.cuspEquation_eq_plateau (show |s - 1 / 4| < 1 / 16 from hs).le
  have hB : B =ᶠ[𝓝 t] fun s => A.shearAmplitude * Real.sin (2 * π * s) ^ 2 := by
    filter_upwards [hN] with s hs
    change A.shearCoefficient s * Real.sin (2 * π * s) = _
    rw [A.shearCoefficient_eq_of_abs_le (show |s - 1 / 4| < 1 / 16 from hs).le, pow_two,
      mul_assoc]
  have hgp : HasDerivAt g (deriv g t) t := by
    rw [(A.hasDerivAt_plateauCuspEquation σ t).deriv]
    exact A.hasDerivAt_plateauCuspEquation σ t
  have hg := hgp.congr_of_eventuallyEq he
  have hsin := (Real.hasDerivAt_sin (2 * π * t)).comp t
    ((hasDerivAt_id t).const_mul (2 * π))
  have hBd := ((hsin.pow 2).const_mul A.shearAmplitude).congr_of_eventuallyEq hB
  have hBp : 0 < B t := A.shearFactor_pos_of_plateau hab.le
  have hd := ((hg.const_mul (σ * A.radius)).div hBd hBp.ne').deriv
  have hgd : deriv g t < 0 :=
    A.plateauCuspEquation_deriv_neg hσ ⟨by linarith [htp.1], by linarith [htp.2]⟩
  unfold cuspTimeParameter
  change 0 < -σ * deriv ((fun s => σ * A.radius * A.cuspEquation σ s) / B) t
  rw [hd, hc, mul_zero, zero_mul, sub_zero]
  have hv : -σ * (σ * A.radius * deriv g t * B t / (B t) ^ 2) =
      -(A.radius * deriv g t / B t) := by
    rcases sign_eq σ hσ with rfl | rfl <;> field_simp [hBp.ne']
  rw [hv]
  exact neg_pos.mpr (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hr hgd) hBp)

/-- The inner branch is over the outer branch at each of the two front
curls and under it at the reflected back curls. The determinant of the
projected tangents in inner-outer order is negative in the fixed planar
axes. Thus ordering the two tangents by depth reverses the determinant
sign between the two transfers (MWW (3.1), l.433–437). -/
theorem cusp_crossing_depth_and_tangent {t u v : ℝ} (ht : |t - 1 / 4| ≤ 1 / 16)
    (hu : |u| < A.radius) (hv : A.radius < |v|) (hvCore : |v| < A.outer / 2)
    (hproj : A.shearedProjection t u = A.shearedProjection t v) :
    let z (s w : ℝ) := A.shearedRead s (WithLp.toLp 2 ![w, 0, 0]) 2
    let U := deriv (A.shearedProjection t) u
    let V := deriv (A.shearedProjection t) v
    z t v < z t u ∧ z (1 - t) u < z (1 - t) v ∧ U.1 * V.2 - V.1 * U.2 < 0 := by
  intro z U V
  let r := A.radius
  let ε := A.shearCoefficient t
  let s := Real.sin (2 * π * t)
  let d (w : ℝ) := w ^ 2 + r ^ 2
  let e (w : ℝ) := (r ^ 2 - w ^ 2) / d w ^ 2
  have hr : 0 < r := A.radius_pos
  have huCore : |u| < A.outer / 2 := by linarith [A.radius_le, A.outer_pos]
  have hs : 0 < s := by
    have hp : 0 < 2 * π := by positivity
    have hlo : 0 < t := by linarith [(abs_le.mp ht).1]
    have hhi : t < 1 / 2 := by linarith [(abs_le.mp ht).2]
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos hp hlo) (by
      nlinarith [mul_lt_mul_of_pos_left hhi hp])
  have hB : 0 < ε * s := A.shearFactor_pos_of_plateau ht
  have hdu : 0 < d u := by unfold d; positivity
  have hdv : 0 < d v := by unfold d; positivity
  have husq : u ^ 2 < r ^ 2 := by
    rw [← sq_abs]
    exact pow_lt_pow_left₀ hu (abs_nonneg _) two_ne_zero
  have hvsq : r ^ 2 < v ^ 2 := by
    rw [← sq_abs v]
    exact pow_lt_pow_left₀ hv hr.le two_ne_zero
  have hD : d u < d v := add_lt_add_of_lt_of_le (husq.trans hvsq) le_rfl
  have hform (w : ℝ) (hw : |w| ≤ A.outer / 2) : z t w = r * s / d w := by
    unfold z
    rw [A.shearedRead_core t hw]
    rfl
  have hz : z t v < z t u := by
    rw [hform v hvCore.le, hform u huCore.le]
    exact div_lt_div_of_pos_left (mul_pos hr hs) hdu hD
  have hreflect (w : ℝ) : z (1 - t) w = -z t w := by
    unfold z
    rw [A.shearedRead_axis_reflect]
    rfl
  refine ⟨hz, by rw [hreflect u, hreflect v]; exact neg_lt_neg hz, ?_⟩
  have hp := hproj
  rw [A.shearedProjection_core t huCore.le, A.shearedProjection_core t hvCore.le] at hp
  have hne : u ≠ v := fun h => (hu.trans hv).ne (congrArg abs h)
  have hx := ((meridianProjection_eq_iff hr hne).mp hp).2
  have hy := ((meridianProjection_eq_iff hr hne.symm).mp hp.symm).2
  have hd (w : ℝ) (hw : |w| < A.outer / 2)
      (hxw : Real.cos (2 * π * t) + ε * (w / d w) * s = 0) :
      deriv (A.shearedProjection t) w = (r * (ε * e w * s) / d w, e w) := by
    have he : A.shearedProjection t =ᶠ[𝓝 w] fun j => meridianProjection ε r j t := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hw] with j hj
      exact A.shearedProjection_core t (show |j| < A.outer / 2 from hj).le
    exact he.deriv_eq.trans (hasDerivAt_meridianProjection_at_zero hr hxw).deriv
  change (deriv (A.shearedProjection t) u).1 * (deriv (A.shearedProjection t) v).2 -
    (deriv (A.shearedProjection t) v).1 * (deriv (A.shearedProjection t) u).2 < 0
  rw [hd u huCore hx, hd v hvCore hy]
  change r * (ε * e u * s) / d u * e v - r * (ε * e v * s) / d v * e u < 0
  rw [show r * (ε * e u * s) / d u * e v - r * (ε * e v * s) / d v * e u =
    (r * (ε * s) * e u * e v) * (1 / d u - 1 / d v) by ring]
  have heu : 0 < e u := div_pos (sub_pos.mpr husq) (sq_pos_of_pos hdu)
  have hev : e v < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hvsq) (sq_pos_of_pos hdv)
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (mul_pos hr hB) heu) hev)
    (sub_pos.mpr (one_div_lt_one_div_of_lt hdu hD))

/-- All projected contacts with the stationary exterior use the central
part of the meridional strand. The joining arcs and the two outer parts of
the core have second coordinate outside the exterior ball whenever they
are strictly inside the support radius (MWW (3.1), l.433–437). -/
theorem abs_lt_radius_of_matches_exterior {t u : ℝ} {z : E3}
    (hu : |u| < A.outer) (hz : A.outer ≤ ‖z‖)
    (h : (A.shearedProjection t u).2 = A.shearedRead t z 1) : |u| < A.radius := by
  let ρ := A.outer
  let r := A.radius
  let b := |u|
  let a := A.axisRadius u
  have hr : 0 < r := A.radius_pos
  have hρ : 0 < ρ := A.outer_pos
  have hnorm : |A.shearedRead t z 1| ≤ 1 / ρ := by
    rw [(A.sheared_stationary_exterior t hz).1]
    have hcoord : |meridianRead 0 0 z 1| ≤ ‖meridianRead 0 0 z‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (meridianRead 0 0 z) 1
    exact hcoord.trans (A.meridianRead_exterior_bound hz)
  by_contra! hb
  have hb₀ : 0 < b := hr.trans_le hb
  have hu₀ : u ≠ 0 := abs_pos.mp hb₀
  have ha : 0 ≤ a := A.axisRadius_nonneg u
  have hden : 0 < u ^ 2 + a ^ 2 := add_pos_of_pos_of_nonneg
    (sq_pos_of_ne_zero hu₀) (sq_nonneg _)
  have hsq : b ^ 2 + a ^ 2 < b * ρ := by
    by_cases hc : b ≤ ρ / 2
    · have hcore : a = r := A.axisRadius_eq_of_abs_le hc
      rw [hcore]
      rcases hc.eq_or_lt with he | he
      · have hlt : r < b := by linarith [A.radius_le, hρ]
        have hrsq := pow_lt_pow_left₀ hlt hr.le (by decide : (2 : ℕ) ≠ 0)
        nlinarith [congrArg (fun v : ℝ => v * b) he]
      · have hrsq := pow_le_pow_left₀ hr.le hb 2
        have hlt := mul_lt_mul_of_pos_left he hb₀
        nlinarith
    · have hau : a ≤ ρ - b := A.join_cutoff_upper hu.le
      have hrem : 0 < ρ - b := sub_pos.mpr hu
      have htail : ρ - b < b := by linarith
      have hsquare := pow_le_pow_left₀ ha hau 2
      have hmul := mul_lt_mul_of_pos_left htail hrem
      nlinarith
  have hs : 1 / ρ < |(A.shearedProjection t u).2| := by
    rw [A.shearedProjection_snd, abs_div, abs_of_pos hden,
      div_lt_div_iff₀ hρ hden, one_mul, ← sq_abs]
    exact hsq
  rw [h] at hs
  exact hs.not_ge hnorm

/-- Each second coordinate in the exterior ball selects exactly one
central material parameter, independent of movie height
(MWW (3.1), l.433–437). -/
theorem existsUnique_central_parameter {y : ℝ} (hy : |y| ≤ 1 / A.outer) :
    ∃! u : ℝ, |u| < A.radius ∧ ∀ t : ℝ, (A.shearedProjection t u).2 = y := by
  let r := A.radius
  let f (u : ℝ) := u / (u ^ 2 + r ^ 2)
  have hr : 0 < r := A.radius_pos
  have hf : Continuous f := continuous_id.div
    ((continuous_id.pow 2).add continuous_const) (fun u => by positivity)
  have hbound : |y| < 1 / (2 * r) := hy.trans_lt
    (one_div_lt_one_div_of_lt (by positivity) (by linarith [A.radius_le, A.outer_pos]))
  have hNeg : f (-r) = -(1 / (2 * r)) := by
    simpa only [f, neg_one_mul, neg_div] using signed_radius_height hr (by simp : |(-1 : ℝ)| = 1)
  have hPos : f r = 1 / (2 * r) := by
    simpa only [f, one_mul] using signed_radius_height hr (abs_one (α := ℝ))
  obtain ⟨u, hu, huY⟩ := intermediate_value_Ioo (by linarith : -r ≤ r) hf.continuousOn
    (by rw [hNeg, hPos]; exact abs_lt.mp hbound)
  have huAbs : |u| < r := abs_lt.mpr hu
  have hcore (w : ℝ) (hw : |w| < r) (t : ℝ) : (A.shearedProjection t w).2 = f w := by
    have hw' : |w| ≤ A.outer / 2 := by linarith [A.radius_le, A.outer_pos]
    rw [A.shearedProjection_core t hw', meridianProjection_eq_coords]
  refine ⟨u, ⟨huAbs, fun t => (hcore u huAbs t).trans huY⟩, ?_⟩
  rintro v ⟨hv, hvY⟩
  have he : f v = f u := ((hcore v hv 0).symm.trans (hvY 0)).trans huY.symm
  rcases (meridianProjection_snd_eq_iff hr).mp he with h | h
  · exact h
  · have hp : |v * u| < r ^ 2 := by
      rw [abs_mul, pow_two]
      exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hv huAbs.le (abs_nonneg v) hr
    rw [h, abs_of_nonneg (sq_nonneg _)] at hp
    exact (lt_irrefl _ hp).elim

private theorem abs_projection_snd_signed {σ w : ℝ} (hσ : |σ| = 1) (hw : 0 < w) (t : ℝ) :
    |(A.shearedProjection t (σ * w)).2| =
      w / (w ^ 2 + A.axisRadius (σ * w) ^ 2) := by
  have ha : |σ * w| = w := by rw [abs_mul, hσ, one_mul, abs_of_pos hw]
  have ha₂ : (σ * w) ^ 2 = w ^ 2 := (sq_abs _).symm.trans (congrArg (· ^ 2) ha)
  rw [A.shearedProjection_snd, abs_div, ha, ha₂, abs_of_pos (by positivity)]

private theorem join_axisRadius_le {σ w : ℝ} (hσ : |σ| = 1) (hlo : A.outer / 2 ≤ w)
    (hhi : w ≤ A.outer) (hr : A.radius ≤ A.outer / 16) :
    A.axisRadius (σ * w) ≤ 2 / 5 * w := by
  have hw : 0 < w := (half_pos A.outer_pos).trans_le hlo
  have hAbs : |σ * w| = w := by rw [abs_mul, hσ, one_mul, abs_of_pos hw]
  have hB : |σ * (A.outer / 2)| = A.outer / 2 := by
    rw [abs_mul, hσ, one_mul, abs_of_pos (half_pos A.outer_pos)]
  have hlip := A.axisRadius_lipschitz (σ * w) (σ * (A.outer / 2))
  rw [A.axisRadius_eq_of_abs_le hB.le, ← mul_sub, abs_mul, hσ, one_mul,
    abs_of_nonneg (sub_nonneg.mpr hlo)] at hlip
  have h1 := (le_abs_self _).trans hlip
  have h2 := A.join_cutoff_upper (hAbs.symm ▸ hhi)
  rw [hAbs] at h2
  by_cases hw' : w ≤ 5 / 7 * A.outer
  · linarith only [h1, hw', hr, A.outer_pos]
  · linarith only [h2, not_le.mp hw']

/-- With the smaller transverse disk, the absolute second coordinate
strictly decreases along each outer branch from the cusp parameter
through its joining arc. The bound covers the whole joining interval
up to its stationary end (MWW (3.1), l.433–437). -/
theorem strictAntiOn_abs_projection_snd_outer_branch (hr : A.radius ≤ A.outer / 16)
    {σ : ℝ} (hσ : |σ| = 1) (t : ℝ) :
    StrictAntiOn (fun w => |(A.shearedProjection t (σ * w)).2|) (Icc A.radius A.outer) := by
  have hf {w : ℝ} (hw : A.radius ≤ w) := A.abs_projection_snd_signed hσ (A.radius_pos.trans_le hw) t
  have hCore {u v : ℝ} (hu : A.radius ≤ u) (hv : v ≤ A.outer / 2) (huv : u < v) :
      |(A.shearedProjection t (σ * v)).2| < |(A.shearedProjection t (σ * u)).2| := by
    have hu₀ := A.radius_pos.trans_le hu
    have hv₀ := hu₀.trans huv
    have ha : |σ * u| ≤ A.outer / 2 := by
      rw [abs_mul, hσ, one_mul, abs_of_pos hu₀]
      exact huv.le.trans hv
    have hb : |σ * v| ≤ A.outer / 2 := by rwa [abs_mul, hσ, one_mul, abs_of_pos hv₀]
    rw [hf (hu.trans huv.le), hf hu, A.axisRadius_eq_of_abs_le ha, A.axisRadius_eq_of_abs_le hb,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    have hprod : A.radius ^ 2 < u * v := by
      rw [pow_two]
      exact mul_lt_mul_of_le_of_lt_of_pos_of_nonneg hu (hu.trans_lt huv) A.radius_pos hv₀.le
    nlinarith only [mul_pos (sub_pos.mpr huv) (sub_pos.mpr hprod)]
  have hJoin {u v : ℝ} (hu : A.outer / 2 ≤ u) (hv : v ≤ A.outer) (huv : u < v) :
      |(A.shearedProjection t (σ * v)).2| < |(A.shearedProjection t (σ * u)).2| := by
    have hu₀ := (half_pos A.outer_pos).trans_le hu
    have hv₀ := hu₀.trans huv
    let a := A.axisRadius (σ * u)
    let b := A.axisRadius (σ * v)
    have ha : 0 ≤ a := A.axisRadius_nonneg _
    have hb : 0 ≤ b := A.axisRadius_nonneg _
    have ha' : a ≤ 2 / 5 * u := A.join_axisRadius_le hσ hu (huv.le.trans hv) hr
    have hb' : b ≤ 2 / 5 * v := A.join_axisRadius_le hσ (hu.trans huv.le) hv hr
    have hLip : a - b ≤ v - u := by
      have h := A.axisRadius_lipschitz (σ * u) (σ * v)
      rw [← mul_sub, abs_mul, hσ, one_mul, abs_of_neg (sub_neg.mpr huv), neg_sub] at h
      exact (le_abs_self _).trans h
    have hc : 0 < u * v - a ^ 2 - u * (a + b) := by
      nlinarith only [pow_le_pow_left₀ ha ha' 2,
        mul_le_mul_of_nonneg_left (add_le_add ha' hb') hu₀.le,
        mul_le_mul_of_nonneg_left huv.le hu₀.le, sq_pos_of_pos hu₀]
    have hLess := mul_pos (sub_pos.mpr huv) hc
    have hDiff := mul_le_mul_of_nonneg_left hLip (mul_nonneg hu₀.le (add_nonneg ha hb))
    rw [hf (by linarith [A.radius_le, A.outer_pos]),
      hf (by linarith [A.radius_le, A.outer_pos]), div_lt_div_iff₀ (by positivity) (by positivity)]
    change v * (u ^ 2 + a ^ 2) < u * (v ^ 2 + b ^ 2)
    nlinarith only [hLess, hDiff]
  intro u hu v hv huv
  by_cases hvCore : v ≤ A.outer / 2
  · exact hCore hu.1 hvCore huv
  by_cases huJoin : A.outer / 2 ≤ u
  · exact hJoin huJoin hv.2 huv
  exact (hJoin le_rfl hv.2 (lt_of_not_ge hvCore)).trans (hCore hu.1 le_rfl (lt_of_not_ge huJoin))

private theorem eq_of_outer_projection_snd_eq (hr : A.radius ≤ A.outer / 16) {t u v : ℝ}
    (hu : |u| ∈ Icc A.radius A.outer) (hv : |v| ∈ Icc A.radius A.outer)
    (he : (A.shearedProjection t u).2 = (A.shearedProjection t v).2) : u = v := by
  have hu₀ := abs_pos.mp (A.radius_pos.trans_le hu.1)
  have hv₀ := abs_pos.mp (A.radius_pos.trans_le hv.1)
  have hsign (w : ℝ) (hw : w ≠ 0) : 0 < (A.shearedProjection t w).2 ↔ 0 < w := by
    rw [A.shearedProjection_snd, div_pos_iff_of_pos_right (by positivity)]
  have hP : 0 < u ↔ 0 < v := by rw [← hsign u hu₀, he, hsign v hv₀]
  have compare {σ : ℝ} (hσ : |σ| = 1) (huσ : u = σ * |u|) (hvσ : v = σ * |v|) : u = v := by
    have hEq := congrArg abs he
    conv at hEq => lhs; rw [huσ]
    conv at hEq => rhs; rw [hvσ]
    have hAbs := (A.strictAntiOn_abs_projection_snd_outer_branch hr hσ t).injOn hu hv hEq
    exact huσ.trans ((congrArg (σ * ·) hAbs).trans hvσ.symm)
  rcases lt_or_gt_of_ne hu₀ with hneg | hpos
  · have hvNeg : v < 0 := lt_of_le_of_ne (le_of_not_gt (hneg.not_gt ∘ hP.mpr)) hv₀
    exact compare (σ := -1) (by norm_num) (by simp [abs_of_neg hneg]) (by simp [abs_of_neg hvNeg])
  · exact compare abs_one (by simp [abs_of_pos hpos]) (by simp [abs_of_pos (hP.mp hpos)])

/-- For the smaller meridian, at most two material points of the
moving strand have any given second coordinate throughout the sweep.
In particular no triple point can be formed by the moving strand
and its two joins alone (MWW (3.1), l.433–437). -/
theorem not_injective_same_projection_snd_moving_triple (hr : A.radius ≤ A.outer / 16)
    {t : ℝ} {u : Fin 3 → ℝ} (hu : ∀ i, |u i| ≤ A.outer)
    (he : ∀ i j, (A.shearedProjection t (u i)).2 = (A.shearedProjection t (u j)).2) :
    ¬ Function.Injective u := by
  intro hInj
  let half (i : Fin 3) := decide (|u i| < A.radius)
  have hHalf : Function.Injective half := by
    intro i j hij
    have hcase : |u i| < A.radius ↔ |u j| < A.radius := by
      simpa only [half, decide_eq_decide] using hij
    apply hInj
    by_cases hi : |u i| < A.radius
    · have hj := hcase.mp hi
      have hc (k : Fin 3) (hk : |u k| < A.radius) :
          (A.shearedProjection t (u k)).2 = u k / (u k ^ 2 + A.radius ^ 2) := by
        rw [A.shearedProjection_core t (by linarith [A.radius_le, A.outer_pos]),
          meridianProjection_eq_coords]
      rcases (meridianProjection_snd_eq_iff A.radius_pos).mp
          ((hc i hi).symm.trans ((he i j).trans (hc j hj))) with h | h
      · exact h
      · have hlt : |u i * u j| < A.radius ^ 2 := by
          rw [abs_mul, pow_two]
          exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hi hj.le (abs_nonneg _) A.radius_pos
        rw [h, abs_of_nonneg (sq_nonneg _)] at hlt
        exact (lt_irrefl _ hlt).elim
    · exact A.eq_of_outer_projection_snd_eq hr ⟨le_of_not_gt hi, hu i⟩
        ⟨le_of_not_gt (hi ∘ hcase.mpr), hu j⟩ (he i j)
  have hcard := Fintype.card_le_of_injective half hHalf
  norm_num at hcard

end ExoticS4.Movie.SphericalMeridianChart.MeridianSweep
