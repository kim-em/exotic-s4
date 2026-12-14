import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Interpolation with linear inward depth near an annulus boundary

A nondecreasing cutoff interpolates between linear inward depth and the
given inward depth while preserving a positive normal derivative
(X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open Set Topology
open scoped ContDiff

noncomputable section

namespace ExoticS4.KnotBar.Satellite

/-- A smooth cutoff from zero at and below `b` to one at and above `c`,
for the annular collars of X, §2.2, lines 652–656, and §2.4, lines 864–883. -/
def annularCollarCutoff (b c t : ℝ) : ℝ :=
  Real.smoothTransition ((t - b) / (c - b))

theorem annularCollarCutoff_contDiff (b c : ℝ) :
    ContDiff ℝ ∞ (annularCollarCutoff b c) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem annularCollarCutoff_monotone {b c : ℝ} (hbc : b < c) :
    Monotone (annularCollarCutoff b c) := by
  intro x y hxy
  exact Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right hxy b) (sub_pos.mpr hbc).le)

theorem annularCollarCutoff_zero {b c t : ℝ} (hbc : b < c) (ht : t ≤ b) :
    annularCollarCutoff b c t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hbc).le)

theorem annularCollarCutoff_one {b c t : ℝ} (hbc : b < c) (ht : c ≤ t) :
    annularCollarCutoff b c t = 1 :=
  Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr hbc)).2 (sub_le_sub_right ht b))

theorem annularCollarCutoff_mem_Icc (b c t : ℝ) : annularCollarCutoff b c t ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The interpolation between linear inward depth and the prescribed inward
depth (X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
def annularCollarInterpolate (a : ℝ) (χ u : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 - χ t) * (a * t) + χ t * u t

theorem annularCollarInterpolate_bounds {a t : ℝ} {χ u : ℝ → ℝ}
    (hχ : χ t ∈ Icc 0 1) (hu : a * t ≤ u t) :
    a * t ≤ annularCollarInterpolate a χ u t ∧ annularCollarInterpolate a χ u t ≤ u t := by
  have hlo := mul_le_mul_of_nonneg_left hu hχ.1
  have hhi := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hχ.2)
  constructor <;> unfold annularCollarInterpolate <;> linarith only [hlo, hhi]

/-- The normal derivative of the interpolation includes the derivative of the
cutoff times the difference of the two depth functions
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem hasDerivAt_annularCollarInterpolate {a t dc d : ℝ} {χ u : ℝ → ℝ}
    (hχ : HasDerivAt χ dc t) (hu : HasDerivAt u d t) :
    HasDerivAt (annularCollarInterpolate a χ u)
      ((1 - χ t) * a + χ t * d + dc * (u t - a * t)) t := by
  convert ((hχ.const_sub 1).mul ((hasDerivAt_id' t).const_mul a)).add (hχ.mul hu)
    using 1
  · rfl
  · ring

/-- Given a monotone differentiable cutoff `χ` with values in `[0, 1]`, `0 < a < m`, `0 ≤ t`, and
lower bounds `m * t ≤ u t` and `m ≤ d` on the depth and its normal derivative, the interpolated
depth has positive derivative at `t` (X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem deriv_annularCollarInterpolate_pos {a m t d : ℝ} {χ u : ℝ → ℝ}
    (hχ : χ t ∈ Icc 0 1) (hχm : Monotone χ) (hχd : DifferentiableAt ℝ χ t)
    (ha : 0 < a) (ham : a < m) (ht : 0 ≤ t) (hu : m * t ≤ u t)
    (hud : HasDerivAt u d t) (hd : m ≤ d) :
    0 < deriv (annularCollarInterpolate a χ u) t := by
  rw [(hasDerivAt_annularCollarInterpolate hχd.hasDerivAt hud).deriv]
  have hval : a * t ≤ u t := (mul_le_mul_of_nonneg_right ham.le ht).trans hu
  have hcut : 0 ≤ deriv χ t * (u t - a * t) := mul_nonneg hχm.deriv_nonneg (sub_nonneg.mpr hval)
  have hlin : χ t * a ≤ χ t * d := mul_le_mul_of_nonneg_left (ham.le.trans hd) hχ.1
  have hsum : a ≤ (1 - χ t) * a + χ t * d := by linarith only [hlin]
  exact ha.trans_le (hsum.trans (le_add_of_nonneg_right hcut))

/-- Given a monotone differentiable cutoff `χ` with values in `[0, 1]`, `0 < a < m`, `0 ≤ t`, and
lower bounds `m * t ≤ 1 - u t` and `m ≤ -d` on the upper inward depth and its derivative, the
interpolated upper-collar depth has strictly negative derivative in the inward coordinate
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem deriv_one_sub_annularCollarInterpolate_neg {a m t d : ℝ} {χ u : ℝ → ℝ}
    (hχ : χ t ∈ Icc 0 1) (hχm : Monotone χ) (hχd : DifferentiableAt ℝ χ t)
    (ha : 0 < a) (ham : a < m) (ht : 0 ≤ t) (hu : m * t ≤ 1 - u t)
    (hud : HasDerivAt u d t) (hd : m ≤ -d) :
    deriv (fun s ↦ 1 - annularCollarInterpolate a χ (fun q ↦ 1 - u q) s) t < 0 := by
  have h := hasDerivAt_annularCollarInterpolate (a := a) hχd.hasDerivAt (hud.const_sub 1)
  rw [(h.const_sub 1).deriv, ← h.deriv, neg_lt_zero]
  exact deriv_annularCollarInterpolate_pos hχ hχm hχd ha ham ht hu (hud.const_sub 1) hd

/-- Given a compact nonempty base `B`, a continuous depth `u` vanishing at `t = 0`, and a
continuous inward derivative `d` positive on `B × {0}`, there exist a smaller collar width
`r ∈ (0, R)` and a uniform lower bound `m > 0` such that `m ≤ d (w, t)` and `m * t ≤ u (w, t)` on
`B × [0, r]` (X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_annularCollar_inward_deriv_lower_bound {B : Type*}
    [TopologicalSpace B] [CompactSpace B] [Nonempty B]
    {R : ℝ} (hR : 0 < R) {u d : B × ℝ → ℝ}
    (hd : ContinuousOn d ((univ : Set B) ×ˢ Icc 0 R))
    (hzero : ∀ w, u (w, 0) = 0) (hpos : ∀ w, 0 < d (w, 0))
    (hcont : ∀ w, ContinuousOn (fun t ↦ u (w, t)) (Icc 0 R))
    (hderiv : ∀ w t, t ∈ Ioo 0 R → HasDerivAt (fun s ↦ u (w, s)) (d (w, t)) t) :
    ∃ r ∈ Ioo 0 R, ∃ m > 0, ∀ w t, t ∈ Icc 0 r → m ≤ d (w, t) ∧ m * t ≤ u (w, t) := by
  let e (q : B × Icc (0 : ℝ) R) := d (q.1, q.2)
  let z : Icc (0 : ℝ) R := ⟨0, le_rfl, hR.le⟩
  have he : Continuous e := hd.comp_continuous
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
    (fun q ↦ ⟨mem_univ _, q.2.property⟩)
  have hez : Continuous (fun w : B ↦ e (w, z)) :=
    he.comp (continuous_id.prodMk continuous_const)
  obtain ⟨w₀, -, hw₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hez.continuousOn
  let m := e (w₀, z) / 2
  have hm : 0 < m := half_pos (hpos w₀)
  let W := {q : B × Icc (0 : ℝ) R | m < e q}
  have hW : IsOpen W := isOpen_lt continuous_const he
  have hprod : (univ : Set B) ×ˢ {z} ⊆ W := by
    rintro ⟨w, s⟩ ⟨-, hs⟩
    change s = z at hs
    subst s
    exact (half_lt_self (hpos w₀)).trans_le (hw₀ (mem_univ w))
  obtain ⟨P, V, -, hV, hP, hzV, hPV⟩ :=
    generalized_tube_lemma isCompact_univ (isCompact_singleton (x := z)) hW hprod
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hzV (mem_singleton z)))
  let r := min R ε / 2
  have hr : 0 < r := half_pos (lt_min hR hε)
  have hrR : r < R := (half_lt_self (lt_min hR hε)).trans_le (min_le_left _ _)
  have hrε : r < ε := (half_lt_self (lt_min hR hε)).trans_le (min_le_right _ _)
  have hbound (w : B) (t : ℝ) (ht : t ∈ Icc 0 r) : m ≤ d (w, t) := by
    let s : Icc (0 : ℝ) R := ⟨t, ht.1, ht.2.trans hrR.le⟩
    have hs : s ∈ Metric.ball z ε := by
      change dist t 0 < ε
      simpa [Real.dist_eq, abs_of_nonneg ht.1] using ht.2.trans_lt hrε
    exact (hPV ⟨hP (mem_univ w), hεV hs⟩ : m < e (w, s)).le
  refine ⟨r, ⟨hr, hrR⟩, m, hm, fun w t ht ↦ ⟨hbound w t ht, ?_⟩⟩
  have hsub : Icc 0 r ⊆ Icc 0 R := fun s hs ↦ ⟨hs.1, hs.2.trans hrR.le⟩
  have hsub' : interior (Icc 0 r) ⊆ Ioo 0 R := by
    rw [interior_Icc]
    exact fun s hs ↦ ⟨hs.1, hs.2.trans hrR⟩
  have hgrow := (convex_Icc 0 r).mul_sub_le_image_sub_of_le_deriv
    ((hcont w).mono hsub)
    (fun s hs ↦ (hderiv w s (hsub' hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [(hderiv w s (hsub' hs)).deriv]
      exact hbound w s (interior_subset hs))
    0 ⟨le_rfl, hr.le⟩ t ht ht.1
  simpa [hzero w] using hgrow

end ExoticS4.KnotBar.Satellite
