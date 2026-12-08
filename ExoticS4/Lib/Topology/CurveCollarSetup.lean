/-
Fixing a smooth collar of the endpoints of a neat curve.
-/
module

public import ExoticS4.Lib.Topology.NeatCollar
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Differential
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Opens
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Prod
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Restriction
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.WithSeminorms
public import TauCeti.Geometry.Manifold.Diffeomorph.Family
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
public import TauCeti.Topology.Homotopy.GenLoop.Homotopic
public import TauCeti.Topology.Homotopy.GenLoop.Map
public import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno

/-!
# Fixing a smooth collar of the endpoints of a neat curve

This file proves that for a compact neat curve `ref : NeatCurve M N` with nonempty boundary in a
compact 3-manifold `N` and a smooth collar `c : SmoothCollar 0 ∞ M`, the inclusion of neat curves
agreeing with `ref` on the closed half-collar `c(∂M × [0, 1/2])` into `ref.FixedEnds` is a weak
homotopy equivalence (`ExoticS4.CurveCollar.isWeakHomotopyEquivalence_fixCurveCollar_of_nonempty`).

The proof is completely elementary and organized into five sections:
1. Explicit 1D collar isotopies and global collar diffeomorphism lifts.
2. An adapted global target collar `cw : SmoothCollar 2 ∞ N` matching `c` on `[0, 3/4]`, and
   homotopy equivalence `B_{1/2} ≃ₕ B_δ` for all `0 < δ ≤ 1/2`.
3. Compact-family 1D depth normalization on `M` (Step B1).
4. Compact-family horizontal graph straightening in `cw` and `∂N` charts (Step B2).
5. Assembly of the weak homotopy equivalence.
-/

@[expose] public noncomputable section

namespace ExoticS4.CurveCollar

open Set Function Filter Topology Bundle Manifold TauCeti TauCeti.EuclideanHalfSpace
open scoped ContDiff Manifold Topology unitInterval ContinuousMap TauCeti.ManifoldWeakWhitney

/-! ### Section 1: Explicit 1D collar isotopies and global collar diffeomorphisms -/

section OneDimIsotopy

/-- Smooth cutoff equal to `1` on `(-∞, a]` and `0` on `[b, ∞)`. -/
def smoothCutoff (a b : ℝ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((b - t) / (b - a))

theorem contDiff_smoothCutoff (a b : ℝ) : ContDiff ℝ ∞ (smoothCutoff a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

theorem smoothCutoff_nonneg (a b t : ℝ) : 0 ≤ smoothCutoff a b t :=
  Real.smoothTransition.nonneg _

theorem smoothCutoff_le_one (a b t : ℝ) : smoothCutoff a b t ≤ 1 :=
  Real.smoothTransition.le_one _

theorem smoothCutoff_eq_one {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : smoothCutoff a b t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hab)).2 (by linarith))

theorem smoothCutoff_eq_zero {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : smoothCutoff a b t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (sub_pos.2 hab).le)

/-- A nonnegative smooth bump supported in `(a, b)`. -/
def normBumpRaw (a b : ℝ) (hab : a < b) : ContDiffBump ((a + b) / 2) where
  rIn := (b - a) / 4
  rOut := (b - a) / 2
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

theorem normBumpRaw_integral_pos {a b : ℝ} (hab : a < b) :
    0 < ∫ t in a..b, normBumpRaw a b hab t := by
  let ρ := normBumpRaw a b hab
  have hpos : 0 < ρ ((a + b) / 2) := by
    have := ρ.one_of_mem_closedBall (Metric.mem_closedBall_self ρ.rIn_pos.le)
    linarith
  exact intervalIntegral.integral_pos hab ρ.continuous.continuousOn
    (fun t _ ↦ ρ.nonneg) ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, hpos⟩

/-- A nonnegative smooth bump supported in `(a, b)` with unit integral over `[a, b]`. -/
def normBump (a b : ℝ) (hab : a < b) (t : ℝ) : ℝ :=
  (∫ u in a..b, normBumpRaw a b hab u)⁻¹ * normBumpRaw a b hab t

theorem contDiff_normBump {a b : ℝ} (hab : a < b) : ContDiff ℝ ∞ (normBump a b hab) :=
  contDiff_const.mul (normBumpRaw a b hab).contDiff

theorem normBump_nonneg {a b : ℝ} (hab : a < b) (t : ℝ) : 0 ≤ normBump a b hab t :=
  mul_nonneg (inv_nonneg.2 (normBumpRaw_integral_pos hab).le) (normBumpRaw a b hab).nonneg

theorem normBump_eq_zero {a b t : ℝ} (hab : a < b) (ht : t ≤ a ∨ b ≤ t) :
    normBump a b hab t = 0 := by
  have hdist : (normBumpRaw a b hab).rOut ≤ dist t ((a + b) / 2) := by
    rw [Real.dist_eq]
    change (b - a) / 2 ≤ |t - (a + b) / 2|
    rcases ht with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  simp [normBump, (normBumpRaw a b hab).zero_of_le_dist hdist]

theorem integral_normBump {a b : ℝ} (hab : a < b) : ∫ t in a..b, normBump a b hab t = 1 := by
  simp only [normBump, intervalIntegral.integral_const_mul]
  exact inv_mul_cancel₀ (normBumpRaw_integral_pos hab).ne'

/-- The primitive `t ↦ ∫ u in 0..t, g u` of a smooth function `g : ℝ → ℝ` is smooth. -/
theorem contDiff_intervalIntegral_zero {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, g u) := by
  have hderiv (t : ℝ) : HasDerivAt (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, g u) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable 0 t)
      (hg.continuous.stronglyMeasurableAtFilter _ _) hg.continuous.continuousAt
  have hdiff : Differentiable ℝ (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, g u) :=
    fun t ↦ (hderiv t).differentiableAt
  have hdeq : deriv (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, g u) = g :=
    funext fun t ↦ (hderiv t).deriv
  rw [contDiff_infty]
  intro n
  cases n with
  | zero => exact contDiff_zero.2 hdiff.continuous
  | succ k =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    exact ⟨hdiff, by simp, by rw [hdeq]; exact hg.of_le (by simp)⟩

/-- A smooth function `f : ℝ → ℝ` with everywhere positive derivative and surjective image is a
global `C^∞` diffeomorphism of `ℝ`. -/
def realDiffeomorphOfDerivPos {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hpos : ∀ t, 0 < deriv f t) (hsurj : Surjective f) : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ := by
  have hmono : StrictMono f := strictMono_of_deriv_pos hpos
  let e : ℝ ≃o ℝ := hmono.orderIsoOfSurjective f hsurj
  have he : ⇑e = f := hmono.coe_orderIsoOfSurjective f hsurj
  have hsymm : ContDiff ℝ ∞ e.symm := by
    have h := e.toHomeomorph.contDiff_symm_deriv (n := ∞) (fun x ↦ (hpos x).ne')
      (fun x ↦ by
        rw [OrderIso.coe_toHomeomorph, he]
        exact (hf.differentiable (by simp) x).hasDerivAt)
      (by rw [OrderIso.coe_toHomeomorph, he]; exact hf)
    rwa [OrderIso.coe_toHomeomorph_symm] at h
  exact
    { toEquiv := e.toEquiv
      contMDiff_toFun := by
        change ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ ⇑e
        rw [he]
        exact hf.contMDiff
      contMDiff_invFun := hsymm.contMDiff }

@[simp]
theorem realDiffeomorphOfDerivPos_apply {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hpos : ∀ t, 0 < deriv f t) (hsurj : Surjective f) (t : ℝ) :
    realDiffeomorphOfDerivPos hf hpos hsurj t = f t := by
  change (strictMono_of_deriv_pos hpos).orderIsoOfSurjective f hsurj t = f t
  exact congrFun ((strictMono_of_deriv_pos hpos).coe_orderIsoOfSurjective f hsurj) t

/-- Velocity profile `g` for shrinking `[0, 1/2]` linearly to `[0, δ]` while keeping `[3/4, ∞)`
fixed. -/
def shrinkDeriv (δ : ℝ) (t : ℝ) : ℝ :=
  let ψ := smoothCutoff (1 / 2) (5 / 8)
  let b := normBump (5 / 8) (3 / 4) (by norm_num)
  let C := ∫ u in (0 : ℝ)..(5 / 8), ψ u * (1 - 2 * δ)
  1 - ψ t * (1 - 2 * δ) + C * b t

theorem contDiff_shrinkDeriv (δ : ℝ) : ContDiff ℝ ∞ (shrinkDeriv δ) :=
  (contDiff_const.sub ((contDiff_smoothCutoff _ _).mul contDiff_const)).add
    (contDiff_const.mul (contDiff_normBump _))

theorem shrinkDeriv_ge {δ : ℝ} (hδ2 : δ ≤ 1 / 2) (t : ℝ) : 2 * δ ≤ shrinkDeriv δ t := by
  dsimp only [shrinkDeriv]
  have h1 : 0 ≤ 1 - 2 * δ := by linarith
  have hC : 0 ≤ ∫ u in (0 : ℝ)..(5 / 8), smoothCutoff (1 / 2) (5 / 8) u * (1 - 2 * δ) :=
    intervalIntegral.integral_nonneg (by norm_num) fun u _ ↦
      mul_nonneg (smoothCutoff_nonneg _ _ _) h1
  have hb : 0 ≤ normBump (5 / 8) (3 / 4) (by norm_num) t := normBump_nonneg _ _
  have hψ : smoothCutoff (1 / 2) (5 / 8) t ≤ 1 := smoothCutoff_le_one _ _ _
  nlinarith

theorem shrinkDeriv_eq_two_mul_of_le {δ t : ℝ} (ht : t ≤ 1 / 2) :
    shrinkDeriv δ t = 2 * δ := by
  dsimp only [shrinkDeriv]
  rw [smoothCutoff_eq_one (by norm_num) ht, normBump_eq_zero (by norm_num) (Or.inl (by linarith))]
  ring

theorem shrinkDeriv_eq_one_of_ge {δ t : ℝ} (ht : 3 / 4 ≤ t) :
    shrinkDeriv δ t = 1 := by
  dsimp only [shrinkDeriv]
  rw [smoothCutoff_eq_zero (by norm_num) (by linarith),
    normBump_eq_zero (by norm_num) (Or.inr ht)]
  ring

/-- Target 1D shrinking diffeomorphism `α₁` mapping `[0, 1/2]` onto `[0, δ]` and fixing
`[3/4, ∞)`. -/
def shrinkMapOne (δ : ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, shrinkDeriv δ u

theorem contDiff_shrinkMapOne (δ : ℝ) : ContDiff ℝ ∞ (shrinkMapOne δ) :=
  contDiff_intervalIntegral_zero (contDiff_shrinkDeriv δ)

theorem hasDerivAt_shrinkMapOne (δ t : ℝ) :
    HasDerivAt (shrinkMapOne δ) (shrinkDeriv δ t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((contDiff_shrinkDeriv δ).continuous.intervalIntegrable 0 t)
    ((contDiff_shrinkDeriv δ).continuous.stronglyMeasurableAtFilter _ _)
    (contDiff_shrinkDeriv δ).continuous.continuousAt

theorem shrinkMapOne_zero (δ : ℝ) : shrinkMapOne δ 0 = 0 :=
  intervalIntegral.integral_same

theorem shrinkMapOne_eq_two_mul_of_le {δ t : ℝ} (ht : t ≤ 1 / 2) :
    shrinkMapOne δ t = 2 * δ * t := by
  unfold shrinkMapOne
  have hcongr : EqOn (shrinkDeriv δ) (fun _ ↦ 2 * δ) (uIcc 0 t) := by
    intro u hu
    refine shrinkDeriv_eq_two_mul_of_le ?_
    exact hu.2.trans (max_le (by norm_num) ht)
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, mul_comm]

theorem shrinkMapOne_three_quarters (δ : ℝ) : shrinkMapOne δ (3 / 4) = 3 / 4 := by
  unfold shrinkMapOne shrinkDeriv
  set ψ := smoothCutoff (1 / 2) (5 / 8)
  set b := normBump (5 / 8) (3 / 4) (by norm_num)
  set C := ∫ u in (0 : ℝ)..(5 / 8), ψ u * (1 - 2 * δ)
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) MeasureTheory.volume 0 (3 / 4) :=
    continuous_const.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun u : ℝ ↦ ψ u * (1 - 2 * δ)) MeasureTheory.volume 0 (3 / 4) :=
    ((contDiff_smoothCutoff _ _).continuous.mul continuous_const).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun u : ℝ ↦ C * b u) MeasureTheory.volume 0 (3 / 4) :=
    (continuous_const.mul (contDiff_normBump _).continuous).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    intervalIntegral.integral_const_mul]
  have hψ : ∫ u in (0 : ℝ)..(3 / 4), ψ u * (1 - 2 * δ) = C := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (f := fun u : ℝ ↦ ψ u * (1 - 2 * δ)) (μ := MeasureTheory.volume)
      (a := (0 : ℝ)) (b := (5 / 8 : ℝ)) (c := (3 / 4 : ℝ))
      (((contDiff_smoothCutoff _ _).continuous.mul continuous_const).intervalIntegrable 0 (5 / 8))
      (((contDiff_smoothCutoff _ _).continuous.mul continuous_const).intervalIntegrable (5 / 8)
        (3 / 4))
    have hzero : ∫ u in (5 / 8 : ℝ)..(3 / 4), ψ u * (1 - 2 * δ) = 0 := by
      have hcongr : EqOn (fun u : ℝ ↦ ψ u * (1 - 2 * δ)) (fun _ ↦ 0) (uIcc (5 / 8) (3 / 4)) := by
        intro u hu
        rw [uIcc_of_le (by norm_num)] at hu
        dsimp only [ψ]
        rw [smoothCutoff_eq_zero (by norm_num) hu.1, zero_mul]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    linarith
  have hb : ∫ u in (0 : ℝ)..(3 / 4), b u = 1 := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (f := b) (μ := MeasureTheory.volume)
      (a := (0 : ℝ)) (b := (5 / 8 : ℝ)) (c := (3 / 4 : ℝ))
      ((contDiff_normBump _).continuous.intervalIntegrable 0 (5 / 8))
      ((contDiff_normBump _).continuous.intervalIntegrable (5 / 8) (3 / 4))
    have hzero : ∫ u in (0 : ℝ)..(5 / 8), b u = 0 := by
      have hcongr : EqOn b (fun _ ↦ 0) (uIcc 0 (5 / 8)) := by
        intro u hu
        rw [uIcc_of_le (by norm_num)] at hu
        exact normBump_eq_zero (by norm_num) (Or.inl hu.2)
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    rw [← hadd, hzero, zero_add, integral_normBump]
  rw [hψ, hb]
  ring

theorem shrinkMapOne_eq_self_of_ge {δ t : ℝ} (ht : 3 / 4 ≤ t) : shrinkMapOne δ t = t := by
  unfold shrinkMapOne
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((contDiff_shrinkDeriv δ).continuous.intervalIntegrable 0 (3 / 4))
    ((contDiff_shrinkDeriv δ).continuous.intervalIntegrable (3 / 4) t)]
  change shrinkMapOne δ (3 / 4) + _ = t
  rw [shrinkMapOne_three_quarters]
  have hcongr : EqOn (shrinkDeriv δ) (fun _ ↦ (1 : ℝ)) (uIcc (3 / 4) t) := by
    intro u hu
    rw [uIcc_of_le ht] at hu
    exact shrinkDeriv_eq_one_of_ge hu.1
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

theorem shrinkMapOne_le_self {δ t : ℝ} (hδ2 : δ ≤ 1 / 2) (ht : 0 ≤ t) :
    shrinkMapOne δ t ≤ t := by
  by_cases h1 : t ≤ 5 / 8
  · unfold shrinkMapOne
    have hle : ∀ u ∈ Icc (0 : ℝ) t, shrinkDeriv δ u ≤ 1 := by
      intro u hu
      dsimp only [shrinkDeriv]
      rw [normBump_eq_zero (by norm_num) (Or.inl (hu.2.trans h1)), mul_zero, add_zero]
      have : 0 ≤ smoothCutoff (1 / 2) (5 / 8) u * (1 - 2 * δ) :=
        mul_nonneg (smoothCutoff_nonneg _ _ _) (by linarith)
      linarith
    have hint := intervalIntegral.integral_mono_on ht
      ((contDiff_shrinkDeriv δ).continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
      (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 t) hle
    simpa using hint
  · push Not at h1
    by_cases h2 : t ≤ 3 / 4
    · have hge : ∀ u ∈ Icc t (3 / 4), (1 : ℝ) ≤ shrinkDeriv δ u := by
        intro u hu
        dsimp only [shrinkDeriv]
        rw [smoothCutoff_eq_zero (by norm_num) (h1.le.trans hu.1), zero_mul, sub_zero]
        have hC : 0 ≤ ∫ v in (0 : ℝ)..(5 / 8), smoothCutoff (1 / 2) (5 / 8) v * (1 - 2 * δ) :=
          intervalIntegral.integral_nonneg (by norm_num) fun v _ ↦
            mul_nonneg (smoothCutoff_nonneg _ _ _) (by linarith)
        have := mul_nonneg hC (normBump_nonneg (by norm_num : (5 / 8 : ℝ) < 3 / 4) u)
        linarith
      have hsplit : shrinkMapOne δ t + ∫ u in t..(3 / 4), shrinkDeriv δ u =
          shrinkMapOne δ (3 / 4) :=
        intervalIntegral.integral_add_adjacent_intervals
          ((contDiff_shrinkDeriv δ).continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
          ((contDiff_shrinkDeriv δ).continuous.intervalIntegrable (μ := MeasureTheory.volume)
            t (3 / 4))
      have hint := intervalIntegral.integral_mono_on h2
        (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) t (3 / 4))
        ((contDiff_shrinkDeriv δ).continuous.intervalIntegrable (μ := MeasureTheory.volume)
          t (3 / 4)) hge
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hint
      rw [shrinkMapOne_three_quarters] at hsplit
      linarith
    · push Not at h2
      rw [shrinkMapOne_eq_self_of_ge h2.le]

/-- Smooth 1-parameter isotopy `α(s, t)` from `id` at `s = 0` to `shrinkMapOne δ` at `s = 1`. -/
def shrinkIso (δ s t : ℝ) : ℝ :=
  (1 - Real.smoothTransition s) * t + Real.smoothTransition s * shrinkMapOne δ t

theorem contDiff_shrinkIso (δ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ shrinkIso δ p.1 p.2) :=
  ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul contDiff_snd).add
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((contDiff_shrinkMapOne δ).comp contDiff_snd))

theorem hasDerivAt_shrinkIso (δ s t : ℝ) :
    HasDerivAt (shrinkIso δ s)
      ((1 - Real.smoothTransition s) + Real.smoothTransition s * shrinkDeriv δ t) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 - Real.smoothTransition s) * x)
      ((1 - Real.smoothTransition s) * 1) t :=
    (hasDerivAt_id t).const_mul (1 - Real.smoothTransition s)
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.smoothTransition s * shrinkMapOne δ x)
      (Real.smoothTransition s * shrinkDeriv δ t) t :=
    (hasDerivAt_shrinkMapOne δ t).const_mul (Real.smoothTransition s)
  have h3 := h1.add h2
  rw [mul_one] at h3
  exact h3

theorem deriv_shrinkIso_pos {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (s t : ℝ) :
    0 < deriv (shrinkIso δ s) t := by
  rw [(hasDerivAt_shrinkIso δ s t).deriv]
  have hθ0 := Real.smoothTransition.nonneg s
  have hθ1 := Real.smoothTransition.le_one s
  have hg := shrinkDeriv_ge hδ2 t
  nlinarith

theorem shrinkIso_zero_left (δ t : ℝ) : shrinkIso δ 0 t = t := by
  simp [shrinkIso, Real.smoothTransition.zero_of_nonpos le_rfl]

theorem shrinkIso_one_left (δ t : ℝ) : shrinkIso δ 1 t = shrinkMapOne δ t := by
  simp [shrinkIso, Real.smoothTransition.one_of_one_le le_rfl]

theorem shrinkIso_zero_right (δ s : ℝ) : shrinkIso δ s 0 = 0 := by
  simp [shrinkIso, shrinkMapOne_zero]

theorem shrinkIso_eq_self_of_ge {δ s t : ℝ} (ht : 3 / 4 ≤ t) : shrinkIso δ s t = t := by
  rw [shrinkIso, shrinkMapOne_eq_self_of_ge ht]
  ring

theorem shrinkIso_eq_linear_of_le {δ s t : ℝ} (ht : t ≤ 1 / 2) :
    shrinkIso δ s t = ((1 - Real.smoothTransition s) + Real.smoothTransition s * (2 * δ)) * t := by
  rw [shrinkIso, shrinkMapOne_eq_two_mul_of_le ht]
  ring

theorem shrinkIso_le_self {δ s t : ℝ} (hδ2 : δ ≤ 1 / 2) (ht : 0 ≤ t) :
    shrinkIso δ s t ≤ t := by
  unfold shrinkIso
  have hθ0 := Real.smoothTransition.nonneg s
  have h1 := shrinkMapOne_le_self hδ2 ht
  nlinarith

theorem shrinkIso_nonneg {δ s t : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (ht : 0 ≤ t) :
    0 ≤ shrinkIso δ s t := by
  have hmono : StrictMono (shrinkIso δ s) :=
    strictMono_of_deriv_pos (deriv_shrinkIso_pos hδ hδ2 s)
  rw [← shrinkIso_zero_right δ s]
  exact hmono.monotone ht

theorem shrinkIso_lt_one {δ s t : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (ht : t < 1) :
    shrinkIso δ s t < 1 := by
  have hmono : StrictMono (shrinkIso δ s) :=
    strictMono_of_deriv_pos (deriv_shrinkIso_pos hδ hδ2 s)
  calc shrinkIso δ s t < shrinkIso δ s 1 := hmono ht
    _ = 1 := shrinkIso_eq_self_of_ge (by norm_num)

theorem shrinkIso_surjective {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (s : ℝ) :
    Surjective (shrinkIso δ s) := by
  have hcont : Continuous (shrinkIso δ s) :=
    ((contDiff_shrinkIso δ).comp (contDiff_const.prodMk contDiff_id)).continuous
  have htop : Tendsto (shrinkIso δ s) atTop atTop :=
    tendsto_id.congr' ((eventually_ge_atTop (3 / 4 : ℝ)).mono fun t ht ↦
      (shrinkIso_eq_self_of_ge ht).symm)
  set c := (1 - Real.smoothTransition s) + Real.smoothTransition s * (2 * δ)
  have hc : 0 < c := by
    have hθ0 := Real.smoothTransition.nonneg s
    have hθ1 := Real.smoothTransition.le_one s
    nlinarith
  have hbot : Tendsto (shrinkIso δ s) atBot atBot :=
    (Tendsto.const_mul_atBot hc tendsto_id).congr'
      ((eventually_le_atBot (1 / 2 : ℝ)).mono fun t ht ↦
        (shrinkIso_eq_linear_of_le ht).symm)
  exact hcont.surjective htop hbot

/-- The 1D shrinking isotopy as a smooth family of global diffeomorphisms of `ℝ`. -/
def shrinkIsoDiffeomorph {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (s : ℝ) :
    ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ :=
  realDiffeomorphOfDerivPos
    ((contDiff_shrinkIso δ).comp (contDiff_const.prodMk contDiff_id))
    (deriv_shrinkIso_pos hδ hδ2 s)
    (shrinkIso_surjective hδ hδ2 s)

@[simp]
theorem shrinkIsoDiffeomorph_apply {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (s t : ℝ) :
    shrinkIsoDiffeomorph hδ hδ2 s t = shrinkIso δ s t :=
  realDiffeomorphOfDerivPos_apply _ _ _ t

/-- The inverse 1D isotopy `β(s, t) := (shrinkIsoDiffeomorph s).symm t`. -/
def shrinkIsoInv {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (s t : ℝ) : ℝ :=
  (shrinkIsoDiffeomorph hδ hδ2 s).symm t

theorem contDiff_shrinkIsoInv {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ shrinkIsoInv hδ hδ2 p.1 p.2) := by
  have hfwd : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × ℝ ↦ shrinkIsoDiffeomorph hδ hδ2 p.1 p.2) := by
    have h : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × ℝ ↦ shrinkIsoDiffeomorph hδ hδ2 p.1 p.2) := by
      have heq : (fun p : ℝ × ℝ ↦ shrinkIsoDiffeomorph hδ hδ2 p.1 p.2) =
          fun p : ℝ × ℝ ↦ shrinkIso δ p.1 p.2 :=
        funext fun p ↦ shrinkIsoDiffeomorph_apply hδ hδ2 p.1 p.2
      rw [heq]
      exact contMDiff_iff_contDiff.2 (contDiff_shrinkIso δ)
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  have hinv := Diffeomorph.contMDiff_symm_family (f := shrinkIsoDiffeomorph hδ hδ2) hfwd (by simp)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hinv
  exact contMDiff_iff_contDiff.1 hinv

theorem shrinkIso_shrinkIsoInv {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (s t : ℝ) :
    shrinkIso δ s (shrinkIsoInv hδ hδ2 s t) = t := by
  rw [← shrinkIsoDiffeomorph_apply hδ hδ2]
  exact (shrinkIsoDiffeomorph hδ hδ2 s).apply_symm_apply t

theorem shrinkIsoInv_shrinkIso {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (s t : ℝ) :
    shrinkIsoInv hδ hδ2 s (shrinkIso δ s t) = t := by
  rw [← shrinkIsoDiffeomorph_apply hδ hδ2]
  exact (shrinkIsoDiffeomorph hδ hδ2 s).symm_apply_apply t

theorem shrinkIsoInv_zero_left {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (t : ℝ) :
    shrinkIsoInv hδ hδ2 0 t = t := by
  have := shrinkIsoInv_shrinkIso hδ hδ2 0 t
  rwa [shrinkIso_zero_left] at this

theorem shrinkIsoInv_zero_right {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (s : ℝ) :
    shrinkIsoInv hδ hδ2 s 0 = 0 := by
  have := shrinkIsoInv_shrinkIso hδ hδ2 s 0
  rwa [shrinkIso_zero_right] at this

theorem shrinkIsoInv_eq_self_of_ge {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) {s t : ℝ}
    (ht : 3 / 4 ≤ t) : shrinkIsoInv hδ hδ2 s t = t := by
  have := shrinkIsoInv_shrinkIso hδ hδ2 s t
  rwa [shrinkIso_eq_self_of_ge ht] at this

theorem shrinkIsoInv_nonneg {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) {s t : ℝ} (ht : 0 ≤ t) :
    0 ≤ shrinkIsoInv hδ hδ2 s t := by
  have hmono : StrictMono (shrinkIso δ s) :=
    strictMono_of_deriv_pos (deriv_shrinkIso_pos hδ hδ2 s)
  by_contra hlt
  push Not at hlt
  have := hmono hlt
  rw [shrinkIso_shrinkIsoInv, shrinkIso_zero_right] at this
  linarith

theorem shrinkIsoInv_lt_one {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) {s t : ℝ} (ht : t < 1) :
    shrinkIsoInv hδ hδ2 s t < 1 := by
  have hmono : StrictMono (shrinkIso δ s) :=
    strictMono_of_deriv_pos (deriv_shrinkIso_pos hδ hδ2 s)
  by_contra hge
  push Not at hge
  have := hmono.monotone hge
  rw [shrinkIso_shrinkIsoInv, shrinkIso_eq_self_of_ge (by norm_num)] at this
  linarith

end OneDimIsotopy

section CollarLift

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (n + 1)) X]
  [IsManifold (𝓡∂ (n + 1)) ∞ X] [T2Space X] [CompactSpace X]

/-- Construct a `normalIioOpens 1` element from a real `t < 1` (clamped at `0` by `normalRay`). -/
def mkNormalIio (t : ℝ) (ht1 : t < 1) : normalIioOpens 1 :=
  ⟨normalRay t, by
    rw [mem_normalIioOpens, normalRay_coe_apply]
    exact max_lt ht1 zero_lt_one⟩

@[simp]
theorem mkNormalIio_coord {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (mkNormalIio t ht1).val.val 0 = t := by
  simp [mkNormalIio, normalRay_coe_apply_of_nonneg ht0]

theorem mkNormalIio_eq_of_coord {t : normalIioOpens 1} {r : ℝ} {hr1 : r < 1}
    (h : r = t.val.val 0) : mkNormalIio r hr1 = t := by
  apply Subtype.ext
  change normalRay r = t.val
  rw [h]
  exact normalRay_normalCoord t.val

/-- Smoothness of lifting a smooth family `γ : ℝ × ℝ → ℝ` sending `[0, 1)` into `[0, 1)` to a
smooth map `ℝ × normalIioOpens 1 → normalIioOpens 1`. -/
theorem contMDiff_mkNormalIio_family {γ : ℝ → ℝ → ℝ}
    (hγ : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ γ p.1 p.2))
    (h0 : ∀ s t, 0 ≤ t → t < 1 → 0 ≤ γ s t)
    (h1 : ∀ s t, 0 ≤ t → t < 1 → γ s t < 1) :
    ContMDiff (𝓘(ℝ).prod (𝓡∂ 1)) (𝓡∂ 1) ∞
      (fun p : ℝ × normalIioOpens 1 ↦
        mkNormalIio (γ p.1 (p.2.val.val 0))
          (h1 p.1 (p.2.val.val 0) p.2.val.property (mem_normalIioOpens.1 p.2.property))) := by
  intro p₀
  refine (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U := normalIioOpens 1) _ univ p₀).mp ?_
  change ContMDiffAt (𝓘(ℝ).prod (𝓡∂ 1)) (𝓡∂ 1) ∞
    (fun p : ℝ × normalIioOpens 1 ↦ normalRay (γ p.1 (p.2.val.val 0))) p₀
  have hcoord : ContMDiff (𝓘(ℝ).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      (fun p : ℝ × normalIioOpens 1 ↦ p.2.val.val 0) := by
    have hproj : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (fun t : EuclideanHalfSpace 1 ↦ t.val 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).contMDiff.comp (ModelWithCorners.contMDiff (𝓡∂ 1))
    exact hproj.comp (contMDiff_subtypeVal.comp contMDiff_snd)
  have hval : ContMDiff (𝓘(ℝ).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      (fun p : ℝ × normalIioOpens 1 ↦ γ p.1 (p.2.val.val 0)) := by
    have hγm : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : ℝ × ℝ ↦ γ q.1 q.2) := by
      have h := contMDiff_iff_contDiff.2 hγ
      rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
    exact hγm.comp (contMDiff_fst.prodMk hcoord)
  have hsingle : ContMDiff (𝓘(ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
      (fun p : ℝ × normalIioOpens 1 ↦ EuclideanSpace.single (0 : Fin 1) (γ p.1 (p.2.val.val 0))) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap.contMDiff.comp
      (contMDiff_pi_module_iff.2 fun i ↦ by fin_cases i; exact hval))
  rw [contMDiffAt_iff]
  refine ⟨(continuous_normalRay.comp hval.continuous).continuousAt, ?_⟩
  have hchart := (contMDiffAt_iff.1 (hsingle p₀)).2
  refine hchart.congr_of_eventuallyEq ?_ ?_
  · have hmem : (extChartAt (𝓘(ℝ).prod (𝓡∂ 1)) p₀).target ∈
        𝓝[range (𝓘(ℝ).prod (𝓡∂ 1))] (extChartAt (𝓘(ℝ).prod (𝓡∂ 1)) p₀ p₀) :=
      extChartAt_target_mem_nhdsWithin p₀
    filter_upwards [hmem] with z _
    set q : ℝ × normalIioOpens 1 := (extChartAt (𝓘(ℝ).prod (𝓡∂ 1)) p₀).symm z
    have hγ0 : 0 ≤ γ q.1 (q.2.val.val 0) :=
      h0 q.1 (q.2.val.val 0) q.2.val.property (mem_normalIioOpens.1 q.2.property)
    ext i
    fin_cases i
    change (normalRay (γ q.1 (q.2.val.val 0))).val 0 =
      (EuclideanSpace.single (0 : Fin 1) (γ q.1 (q.2.val.val 0))) 0
    simp [normalRay_coe_apply_of_nonneg hγ0]
  · set q : ℝ × normalIioOpens 1 :=
      (extChartAt (𝓘(ℝ).prod (𝓡∂ 1)) p₀).symm (extChartAt (𝓘(ℝ).prod (𝓡∂ 1)) p₀ p₀)
    have hγ0 : 0 ≤ γ q.1 (q.2.val.val 0) :=
      h0 q.1 (q.2.val.val 0) q.2.val.property (mem_normalIioOpens.1 q.2.property)
    ext i
    fin_cases i
    change (normalRay (γ q.1 (q.2.val.val 0))).val 0 =
      (EuclideanSpace.single (0 : Fin 1) (γ q.1 (q.2.val.val 0))) 0
    simp [normalRay_coe_apply_of_nonneg hγ0]

omit [T2Space X] in
/-- The closed subcollar `c(∂X × [0, r])` is compact, hence closed in `X`. -/
theorem isCompact_collarClosed (c : SmoothCollar n ∞ X) (r : ℝ) (hr1 : r < 1) :
    IsCompact (c '' {p : ↥((𝓡∂ (n + 1)).boundary X) × normalIioOpens 1 | p.2.val.val 0 ≤ r}) := by
  have hB : IsCompact (univ : Set ↥((𝓡∂ (n + 1)).boundary X)) :=
    isCompact_iff_isCompact_univ.1 ((𝓡∂ (n + 1)).isClosed_boundary one_ne_zero).isCompact
  let ι : Icc (0 : ℝ) r → normalIioOpens 1 := fun s ↦ mkNormalIio s.val (s.property.2.trans_lt hr1)
  have hι : Continuous ι :=
    (continuous_normalRay.comp continuous_subtypeVal).subtype_mk _
  have hI : IsCompact (range ι) := isCompact_range hι
  have hset : c '' {p : ↥((𝓡∂ (n + 1)).boundary X) × normalIioOpens 1 | p.2.val.val 0 ≤ r} =
      c '' ((univ : Set ↥((𝓡∂ (n + 1)).boundary X)) ×ˢ range ι) := by
    ext y
    constructor
    · rintro ⟨⟨x, t⟩, ht, rfl⟩
      refine ⟨(x, t), ⟨mem_univ _, ⟨t.val.val 0, t.val.property, ht⟩, ?_⟩, rfl⟩
      exact mkNormalIio_eq_of_coord rfl
    · rintro ⟨⟨x, _⟩, ⟨-, ⟨s, hs⟩, rfl⟩, rfl⟩
      exact ⟨(x, ι ⟨s, hs⟩), by simp [ι, mkNormalIio_coord hs.1, hs.2], rfl⟩
  rw [hset]
  exact (hB.prod hI).image c.continuous

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] [T2Space X] [CompactSpace X] in
/-- Lift a 1D collar reparametrization `γ(s, t)` (fixing `0` and `[3/4, ∞)`) along a smooth collar
`c : SmoothCollar n ∞ X` to a global map `ℝ → X → X`. -/
def liftCollarMap (c : SmoothCollar n ∞ X) (γ : ℝ → ℝ → ℝ)
    (h1 : ∀ s t, 0 ≤ t → t < 1 → γ s t < 1) (s : ℝ) (y : X) : X :=
  open scoped Classical in
  if h : y ∈ c.opensRange then
    let p := c.diffeomorphOpensRange.symm ⟨y, h⟩
    c (p.1, mkNormalIio (γ s (p.2.val.val 0))
      (h1 s (p.2.val.val 0) p.2.val.property (mem_normalIioOpens.1 p.2.property)))
  else y

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] [T2Space X] [CompactSpace X] in
theorem liftCollarMap_apply_collar (c : SmoothCollar n ∞ X) (γ : ℝ → ℝ → ℝ)
    (h1 : ∀ s t, 0 ≤ t → t < 1 → γ s t < 1)
    (s : ℝ) (x : ↥((𝓡∂ (n + 1)).boundary X)) (t : normalIioOpens 1) :
    liftCollarMap c γ h1 s (c (x, t)) =
      c (x, mkNormalIio (γ s (t.val.val 0))
        (h1 s (t.val.val 0) t.val.property (mem_normalIioOpens.1 t.property))) := by
  classical
  have hmem : c (x, t) ∈ c.opensRange := c.apply_mem_opensRange (x, t)
  simp only [liftCollarMap, dite_eq_left hmem]
  have hsymm : c.diffeomorphOpensRange.symm ⟨c (x, t), hmem⟩ = (x, t) :=
    c.diffeomorphOpensRange.symm_apply_eq.2 (Subtype.ext (by simp))
  simp only [hsymm]

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] [T2Space X] [CompactSpace X] in
theorem liftCollarMap_eq_self_of_notMem_opensRange (c : SmoothCollar n ∞ X) (γ : ℝ → ℝ → ℝ)
    (h1 : ∀ s t, 0 ≤ t → t < 1 → γ s t < 1) (s : ℝ) {y : X} (hy : y ∉ c.opensRange) :
    liftCollarMap c γ h1 s y = y := by
  classical
  simp only [liftCollarMap, dite_eq_right hy]

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] [T2Space X] [CompactSpace X] in
theorem liftCollarMap_eq_self_of_notMem (c : SmoothCollar n ∞ X) (γ : ℝ → ℝ → ℝ)
    (h1 : ∀ s t, 0 ≤ t → t < 1 → γ s t < 1)
    (hfix : ∀ s t, 3 / 4 ≤ t → γ s t = t) (s : ℝ) {y : X}
    (hy : y ∉ c '' {p : ↥((𝓡∂ (n + 1)).boundary X) × normalIioOpens 1 | p.2.val.val 0 ≤ 3 / 4}) :
    liftCollarMap c γ h1 s y = y := by
  by_cases hmem : y ∈ c.opensRange
  · obtain ⟨⟨x, t⟩, rfl⟩ := c.mem_opensRange.1 hmem
    have hgt : 3 / 4 < t.val.val 0 := by
      by_contra hle
      push Not at hle
      exact hy ⟨(x, t), hle, rfl⟩
    rw [liftCollarMap_apply_collar]
    exact congrArg (fun u ↦ c (x, u)) (mkNormalIio_eq_of_coord (hfix s _ hgt.le))
  · exact liftCollarMap_eq_self_of_notMem_opensRange c γ h1 s hmem

theorem contMDiff_liftCollarMap (c : SmoothCollar n ∞ X) {γ : ℝ → ℝ → ℝ}
    (hγ : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ γ p.1 p.2))
    (h0 : ∀ s t, 0 ≤ t → t < 1 → 0 ≤ γ s t)
    (h1 : ∀ s t, 0 ≤ t → t < 1 → γ s t < 1)
    (hfix : ∀ s t, 3 / 4 ≤ t → γ s t = t) :
    ContMDiff (𝓘(ℝ).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) ∞
      (fun q : ℝ × X ↦ liftCollarMap c γ h1 q.1 q.2) := by
  let _ := isManifold_boundary (n := n) (k := ∞) X
  intro ⟨s₀, y₀⟩
  by_cases hy : y₀ ∈ c.opensRange
  · let ψ : ℝ × c.opensRange → X := fun q ↦
      let p := c.diffeomorphOpensRange.symm q.2
      c (p.1, mkNormalIio (γ q.1 (p.2.val.val 0))
        (h1 q.1 (p.2.val.val 0) p.2.val.property (mem_normalIioOpens.1 p.2.property)))
    have hψ : ContMDiff (𝓘(ℝ).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) ∞ ψ := by
      have hsymm : ContMDiff (𝓘(ℝ).prod (𝓡∂ (n + 1))) ((𝓡 n).prod (𝓡∂ 1)) ∞
          (fun q : ℝ × c.opensRange ↦ c.diffeomorphOpensRange.symm q.2) :=
        c.diffeomorphOpensRange.symm.contMDiff.comp contMDiff_snd
      have hfst : ContMDiff (𝓘(ℝ).prod (𝓡∂ (n + 1))) (𝓡 n) ∞
          (fun q : ℝ × c.opensRange ↦ (c.diffeomorphOpensRange.symm q.2).1) :=
        contMDiff_fst.comp hsymm
      have hsnd : ContMDiff (𝓘(ℝ).prod (𝓡∂ (n + 1))) (𝓡∂ 1) ∞
          (fun q : ℝ × c.opensRange ↦
            mkNormalIio (γ q.1 ((c.diffeomorphOpensRange.symm q.2).2.val.val 0))
              (h1 q.1 ((c.diffeomorphOpensRange.symm q.2).2.val.val 0)
                (c.diffeomorphOpensRange.symm q.2).2.val.property
                (mem_normalIioOpens.1 (c.diffeomorphOpensRange.symm q.2).2.property))) :=
        (contMDiff_mkNormalIio_family hγ h0 h1).comp
          (contMDiff_fst.prodMk (contMDiff_snd.comp hsymm))
      exact c.contMDiff.comp (hfst.prodMk hsnd)
    have hsub : ContMDiffAt (𝓘(ℝ).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) ∞
        (fun q : ℝ × c.opensRange ↦ liftCollarMap c γ h1 q.1 q.2) (s₀, ⟨y₀, hy⟩) :=
      (hψ (s₀, ⟨y₀, hy⟩)).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
        classical
        simp [ψ, liftCollarMap])
    have hinc : IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡∂ (n + 1))) (𝓘(ℝ).prod (𝓡∂ (n + 1))) ∞
        (Prod.map id (Subtype.val : c.opensRange → X)) (s₀, ⟨y₀, hy⟩) :=
      ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph s₀).prodMap
        (isLocalDiffeomorph_subtype_val ⟨y₀, hy⟩)
    exact (hinc.contMDiffAt_comp_iff le_rfl).1 hsub
  · set K := c '' {p : ↥((𝓡∂ (n + 1)).boundary X) × normalIioOpens 1 | p.2.val.val 0 ≤ 3 / 4}
    have hKclosed : IsClosed K := (isCompact_collarClosed c (3 / 4) (by norm_num)).isClosed
    have hyK : y₀ ∉ K := by
      rintro ⟨p, -, rfl⟩
      exact hy (c.apply_mem_opensRange p)
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [prod_mem_nhds univ_mem (hKclosed.isOpen_compl.mem_nhds hyK)] with q hq
    exact liftCollarMap_eq_self_of_notMem c γ h1 hfix q.1 hq.2

/-- The global collar shrinking diffeomorphism family `σ_s : X ≃ₘ^∞ X` associated to
`δ ∈ (0, 1/2]`. -/
def collarShrinkDiffeomorph (c : SmoothCollar n ∞ X) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (s : ℝ) : X ≃ₘ^∞⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ X where
  toFun := liftCollarMap c (shrinkIso δ) (fun _ _ _ ht1 ↦ shrinkIso_lt_one hδ hδ2 ht1) s
  invFun := liftCollarMap c (shrinkIsoInv hδ hδ2)
    (fun _ _ _ ht1 ↦ shrinkIsoInv_lt_one hδ hδ2 ht1) s
  left_inv y := by
    by_cases hy : y ∈ c.opensRange
    · obtain ⟨⟨x, t⟩, rfl⟩ := c.mem_opensRange.1 hy
      rw [liftCollarMap_apply_collar, liftCollarMap_apply_collar]
      refine congrArg (fun u ↦ c (x, u)) (mkNormalIio_eq_of_coord ?_)
      rw [mkNormalIio_coord (shrinkIso_nonneg hδ hδ2 t.val.property), shrinkIsoInv_shrinkIso]
    · rw [liftCollarMap_eq_self_of_notMem_opensRange _ _ _ _ hy,
        liftCollarMap_eq_self_of_notMem_opensRange _ _ _ _ hy]
  right_inv y := by
    by_cases hy : y ∈ c.opensRange
    · obtain ⟨⟨x, t⟩, rfl⟩ := c.mem_opensRange.1 hy
      rw [liftCollarMap_apply_collar, liftCollarMap_apply_collar]
      refine congrArg (fun u ↦ c (x, u)) (mkNormalIio_eq_of_coord ?_)
      rw [mkNormalIio_coord (shrinkIsoInv_nonneg hδ hδ2 t.val.property), shrinkIso_shrinkIsoInv]
    · rw [liftCollarMap_eq_self_of_notMem_opensRange _ _ _ _ hy,
        liftCollarMap_eq_self_of_notMem_opensRange _ _ _ _ hy]
  contMDiff_toFun :=
    (contMDiff_liftCollarMap c (contDiff_shrinkIso δ)
      (fun _ _ ht0 _ ↦ shrinkIso_nonneg hδ hδ2 ht0)
      (fun _ _ _ ht1 ↦ shrinkIso_lt_one hδ hδ2 ht1)
      (fun _ _ ht ↦ shrinkIso_eq_self_of_ge ht)).comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun :=
    (contMDiff_liftCollarMap c (contDiff_shrinkIsoInv hδ hδ2)
      (fun _ _ ht0 _ ↦ shrinkIsoInv_nonneg hδ hδ2 ht0)
      (fun _ _ _ ht1 ↦ shrinkIsoInv_lt_one hδ hδ2 ht1)
      (fun _ _ ht ↦ shrinkIsoInv_eq_self_of_ge hδ hδ2 ht)).comp
        (contMDiff_const.prodMk contMDiff_id)

@[simp]
theorem collarShrinkDiffeomorph_apply (c : SmoothCollar n ∞ X) {δ : ℝ} (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) (s : ℝ) (y : X) :
    collarShrinkDiffeomorph c hδ hδ2 s y =
      liftCollarMap c (shrinkIso δ) (fun _ _ _ ht1 ↦ shrinkIso_lt_one hδ hδ2 ht1) s y := rfl

@[simp]
theorem collarShrinkDiffeomorph_symm_apply (c : SmoothCollar n ∞ X) {δ : ℝ} (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) (s : ℝ) (y : X) :
    (collarShrinkDiffeomorph c hδ hδ2 s).symm y =
      liftCollarMap c (shrinkIsoInv hδ hδ2)
        (fun _ _ _ ht1 ↦ shrinkIsoInv_lt_one hδ hδ2 ht1) s y := rfl

theorem continuous_collarShrinkDiffeomorph (c : SmoothCollar n ∞ X) {δ : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    Continuous (fun s : ℝ ↦ (collarShrinkDiffeomorph c hδ hδ2 s).toContMDiffMap) :=
  (contMDiff_liftCollarMap c (contDiff_shrinkIso δ)
    (fun _ _ ht0 _ ↦ shrinkIso_nonneg hδ hδ2 ht0)
    (fun _ _ _ ht1 ↦ shrinkIso_lt_one hδ hδ2 ht1)
    (fun _ _ ht ↦ shrinkIso_eq_self_of_ge ht)).continuous_manifoldWeakWhitney

theorem continuous_collarShrinkDiffeomorph_symm (c : SmoothCollar n ∞ X) {δ : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    Continuous (fun s : ℝ ↦ (collarShrinkDiffeomorph c hδ hδ2 s).symm.toContMDiffMap) :=
  (contMDiff_liftCollarMap c (contDiff_shrinkIsoInv hδ hδ2)
    (fun _ _ ht0 _ ↦ shrinkIsoInv_nonneg hδ hδ2 ht0)
    (fun _ _ _ ht1 ↦ shrinkIsoInv_lt_one hδ hδ2 ht1)
    (fun _ _ ht ↦ shrinkIsoInv_eq_self_of_ge hδ hδ2 ht)).continuous_manifoldWeakWhitney

theorem collarShrinkDiffeomorph_zero (c : SmoothCollar n ∞ X) {δ : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (y : X) :
    collarShrinkDiffeomorph c hδ hδ2 0 y = y := by
  rw [collarShrinkDiffeomorph_apply]
  by_cases hy : y ∈ c.opensRange
  · obtain ⟨⟨x, t⟩, rfl⟩ := c.mem_opensRange.1 hy
    rw [liftCollarMap_apply_collar]
    exact congrArg (fun u ↦ c (x, u)) (mkNormalIio_eq_of_coord (shrinkIso_zero_left δ _))
  · exact liftCollarMap_eq_self_of_notMem_opensRange _ _ _ _ hy

theorem collarShrinkDiffeomorph_symm_zero (c : SmoothCollar n ∞ X) {δ : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (y : X) :
    (collarShrinkDiffeomorph c hδ hδ2 0).symm y = y := by
  have := (collarShrinkDiffeomorph c hδ hδ2 0).symm_apply_apply y
  rwa [collarShrinkDiffeomorph_zero] at this

theorem collarShrinkDiffeomorph_boundary (c : SmoothCollar n ∞ X) {δ : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (s : ℝ) (x : ↥((𝓡∂ (n + 1)).boundary X)) :
    collarShrinkDiffeomorph c hδ hδ2 s x = x := by
  rw [← c.apply_zero x, collarShrinkDiffeomorph_apply, liftCollarMap_apply_collar]
  refine congrArg (fun u ↦ c (x, u)) (mkNormalIio_eq_of_coord ?_)
  simp [shrinkIso_zero_right]

theorem collarShrinkDiffeomorph_symm_boundary (c : SmoothCollar n ∞ X) {δ : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (s : ℝ) (x : ↥((𝓡∂ (n + 1)).boundary X)) :
    (collarShrinkDiffeomorph c hδ hδ2 s).symm x = x := by
  have := (collarShrinkDiffeomorph c hδ hδ2 s).symm_apply_apply x
  rwa [collarShrinkDiffeomorph_boundary] at this

end CollarLift

/-! ### Section 2: Adapted global target collar `cw` and homotopy equivalence `B_{1/2} ≃ₕ B_δ` -/

section AdaptedTargetCollar

/-- Neat curves are embedded, meet the bank precisely at their endpoints, and are transverse
there. Definitionally identical to `ExoticS4.External.DiffTop.NeatCurve`. -/
abbrev NeatCurve (M N : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] :=
  {f : C^∞⟮𝓡∂ 1, M; 𝓡∂ 3, N⟯ // IsSmoothEmbedding (𝓡∂ 1) (𝓡∂ 3) ∞ f ∧
    (∀ x, (𝓡∂ 3).IsBoundaryPoint (f x) ↔ (𝓡∂ 1).IsBoundaryPoint x) ∧
    ∀ x (hx : (𝓡∂ 3).IsBoundaryPoint (f x)),
      (mfderiv (𝓡∂ 1) (𝓡∂ 3) f x).toLinearMap.range ⊔
        (mfderiv (𝓡 2) (𝓡∂ 3) (Subtype.val : ↥((𝓡∂ 3).boundary N) → N)
          ⟨f x, hx⟩).toLinearMap.range = ⊤}

/-- Neat embeddings with the prescribed endpoints of a reference curve. -/
abbrev NeatCurve.FixedEnds {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] (ref : NeatCurve M N) :=
  {f : NeatCurve M N // EqOn f.val ref.val ((𝓡∂ 1).boundary M)}

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
  [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N] [T2Space N] [SecondCountableTopology N]

omit [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M] [T2Space M] in
/-- The 0-dimensional boundary of a compact 1-manifold with boundary is discrete. -/
theorem discreteTopology_boundary_one :
    DiscreteTopology ↥((𝓡∂ 1).boundary M) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  let e := chartAt (EuclideanSpace ℝ (Fin 0)) x
  have he : e.source = {x} := by
    ext y
    constructor
    · intro hy
      have hsub : e y = e x := Subsingleton.elim _ _
      exact e.injOn hy (mem_chart_source _ x) hsub
    · rintro rfl
      exact mem_chart_source _ y
  rw [← he]
  exact e.open_source

omit [T2Space M] in
/-- The boundary of a compact 1-manifold with boundary is finite. -/
theorem finite_boundary_one : ((𝓡∂ 1).boundary M).Finite := by
  have : DiscreteTopology ↥((𝓡∂ 1).boundary M) := discreteTopology_boundary_one
  have hc : IsCompact (univ : Set ↥((𝓡∂ 1).boundary M)) :=
    isCompact_iff_isCompact_univ.1 ((𝓡∂ 1).isClosed_boundary one_ne_zero).isCompact
  have hfin : (univ : Set ↥((𝓡∂ 1).boundary M)).Finite := hc.finite_of_discrete
  simpa [Subtype.range_coe] using hfin.image (Subtype.val : ↥((𝓡∂ 1).boundary M) → M)

omit [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M] [T2Space M] in
/-- The canonical inward vector field `u_c` on `M` equal to `c_*(∂/∂t)` on `c(∂M × [0, 3/4])`
and vanishing outside `c(∂M × [0, 7/8])`. -/
def collarVectorField (c : SmoothCollar 0 ∞ M) (y : M) : TangentSpace (𝓡∂ 1) y :=
  open scoped Classical in
  if h : y ∈ c.opensRange then
    let p := c.diffeomorphOpensRange.symm ⟨y, h⟩
    smoothCutoff (3 / 4) (7 / 8) (p.2.val.val 0) •
      mfderiv ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) c p (0, EuclideanSpace.single (0 : Fin 1) 1)
  else 0

omit [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M] [T2Space M] in
theorem collarVectorField_apply_collar (c : SmoothCollar 0 ∞ M)
    (x : ↥((𝓡∂ 1).boundary M)) (t : normalIioOpens 1) :
    collarVectorField c (c (x, t)) =
      smoothCutoff (3 / 4) (7 / 8) (t.val.val 0) •
        mfderiv ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) c (x, t) (0, EuclideanSpace.single (0 : Fin 1) 1) := by
  have hmem : c (x, t) ∈ c.opensRange := c.apply_mem_opensRange (x, t)
  simp only [collarVectorField, hmem, ↓reduceDIte]
  have hsymm : c.diffeomorphOpensRange.symm ⟨c (x, t), hmem⟩ = (x, t) :=
    c.diffeomorphOpensRange.symm_apply_eq.2 (Subtype.ext (by simp))
  suffices ∀ p : ↥((𝓡∂ 1).boundary M) × normalIioOpens 1, p = (x, t) →
      smoothCutoff (3 / 4) (7 / 8) (p.2.val.val 0) •
        (mfderiv ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) c p (0, EuclideanSpace.single (0 : Fin 1) 1) :
          EuclideanSpace ℝ (Fin 1)) =
      smoothCutoff (3 / 4) (7 / 8) (t.val.val 0) •
        (mfderiv ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) c (x, t) (0, EuclideanSpace.single (0 : Fin 1) 1) :
          EuclideanSpace ℝ (Fin 1)) from this _ hsymm
  rintro _ rfl
  rfl

omit [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M] [T2Space M] in
theorem collarVectorField_eq_pushforward (c : SmoothCollar 0 ∞ M)
    (x : ↥((𝓡∂ 1).boundary M)) (t : normalIioOpens 1) (ht : t.val.val 0 ≤ 3 / 4) :
    collarVectorField c (c (x, t)) =
      mfderiv ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) c (x, t) (0, EuclideanSpace.single (0 : Fin 1) 1) := by
  rw [collarVectorField_apply_collar, smoothCutoff_eq_one (by norm_num) ht, one_smul]

omit [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M] [T2Space M] in
theorem collarVectorField_eq_zero_of_notMem (c : SmoothCollar 0 ∞ M) {y : M}
    (hy : y ∉ c '' {p : ↥((𝓡∂ 1).boundary M) × normalIioOpens 1 | p.2.val.val 0 ≤ 7 / 8}) :
    collarVectorField c y = 0 := by
  by_cases hmem : y ∈ c.opensRange
  · obtain ⟨⟨x, t⟩, rfl⟩ := c.mem_opensRange.1 hmem
    have hgt : 7 / 8 < t.val.val 0 := by
      by_contra hle
      push Not at hle
      exact hy ⟨(x, t), hle, rfl⟩
    rw [collarVectorField_apply_collar, smoothCutoff_eq_zero (by norm_num) hgt.le, zero_smul]
  · simp only [collarVectorField, hmem, ↓reduceDIte]

/-- The collar vector field `collarVectorField c` is smooth. -/
theorem contMDiff_collarVectorField (c : SmoothCollar 0 ∞ M) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1).tangent ∞
      (fun y : M ↦ (⟨y, collarVectorField c y⟩ : TangentBundle (𝓡∂ 1) M)) := by
  let _ := isManifold_boundary (n := 0) (k := ∞) M
  have : DiscreteTopology ↥((𝓡∂ 1).boundary M) := discreteTopology_boundary_one
  intro y₀
  by_cases hy : y₀ ∈ c.opensRange
  · -- Smooth on the collar image via `tangentMap c`.
    let vf : (p : ↥((𝓡∂ 1).boundary M) × normalIioOpens 1) →
        TangentSpace ((𝓡 0).prod (𝓡∂ 1)) p :=
      fun p ↦ ((0 : EuclideanSpace ℝ (Fin 0)),
        EuclideanSpace.single (0 : Fin 1) (smoothCutoff (3 / 4) (7 / 8) (p.2.val.val 0)))
    have hV : ContMDiff ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)).tangent ∞
        (fun p ↦ (⟨p, vf p⟩ : TangentBundle ((𝓡 0).prod (𝓡∂ 1))
          (↥((𝓡∂ 1).boundary M) × normalIioOpens 1))) := by
      intro p₀
      rw [Bundle.contMDiffAt_section_iff]
      have hcoord : ContMDiff ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
          (fun p : ↥((𝓡∂ 1).boundary M) × normalIioOpens 1 ↦ p.2.val.val 0) :=
        ((EuclideanSpace.proj (0 : Fin 1)).contMDiff.comp
          (ModelWithCorners.contMDiff (𝓡∂ 1))).comp (contMDiff_subtypeVal.comp contMDiff_snd)
      have hcut : ContMDiff ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
          (fun p : ↥((𝓡∂ 1).boundary M) × normalIioOpens 1 ↦
            smoothCutoff (3 / 4) (7 / 8) (p.2.val.val 0)) :=
        (contDiff_smoothCutoff (3 / 4) (7 / 8)).contMDiff.comp hcoord
      have hsingle : ContMDiff ((𝓡 0).prod (𝓡∂ 1))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)) ∞
          (fun p : ↥((𝓡∂ 1).boundary M) × normalIioOpens 1 ↦
            ((0 : EuclideanSpace ℝ (Fin 0)),
              EuclideanSpace.single (0 : Fin 1) (smoothCutoff (3 / 4) (7 / 8) (p.2.val.val 0)))) :=
        contMDiff_const.prodMk_space
          ((PiLp.continuousLinearEquiv 2 ℝ
              (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap.contMDiff.comp
            (contMDiff_pi_module_iff.2 fun i ↦ by fin_cases i; exact hcut))
      refine (hsingle p₀).congr_of_eventuallyEq ?_
      filter_upwards [prod_mem_nhds (isOpen_discrete {p₀.1} |>.mem_nhds rfl) univ_mem] with q hq
      have hq1 : q.1 = p₀.1 := hq.1
      have hch : chartAt (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) q =
          chartAt (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) p₀ := by
        have h1 : chartAt (EuclideanSpace ℝ (Fin 0)) q.1 =
            chartAt (EuclideanSpace ℝ (Fin 0)) p₀.1 := by rw [hq1]
        have h2 : chartAt (EuclideanHalfSpace 1) q.2 =
            chartAt (EuclideanHalfSpace 1) p₀.2 := rfl
        change (chartAt _ q.1).prod (chartAt _ q.2) = (chartAt _ p₀.1).prod (chartAt _ p₀.2)
        rw [h1, h2]
      have hqsrc : q ∈
          (chartAt (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) p₀).source := by
        rw [← hch]; exact mem_chart_source _ q
      change (trivializationAt (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1))
        (TangentSpace ((𝓡 0).prod (𝓡∂ 1))) p₀ ⟨q, vf q⟩).2 = vf q
      rw [TangentBundle.trivializationAt_apply]
      have hqmem : q ∈ (extChartAt ((𝓡 0).prod (𝓡∂ 1)) p₀).source := by
        simpa [extChartAt_source] using hqsrc
      have htriv : fderivWithin ℝ
          ((extChartAt ((𝓡 0).prod (𝓡∂ 1)) p₀) ∘ (extChartAt ((𝓡 0).prod (𝓡∂ 1)) p₀).symm)
          (range ((𝓡 0).prod (𝓡∂ 1))) (extChartAt ((𝓡 0).prod (𝓡∂ 1)) p₀ q) =
          ContinuousLinearMap.id ℝ _ := by
        have hmem : (extChartAt ((𝓡 0).prod (𝓡∂ 1)) p₀).target ∈
            𝓝[range ((𝓡 0).prod (𝓡∂ 1))] (extChartAt ((𝓡 0).prod (𝓡∂ 1)) p₀ q) :=
          extChartAt_target_mem_nhdsWithin_of_mem
            ((extChartAt ((𝓡 0).prod (𝓡∂ 1)) p₀).map_source hqmem)
        have heq : (extChartAt ((𝓡 0).prod (𝓡∂ 1)) p₀ ∘ (extChartAt ((𝓡 0).prod (𝓡∂ 1)) p₀).symm)
            =ᶠ[𝓝[range ((𝓡 0).prod (𝓡∂ 1))] (extChartAt ((𝓡 0).prod (𝓡∂ 1)) p₀ q)] id :=
          Filter.eventually_of_mem hmem fun v hv ↦ (extChartAt ((𝓡 0).prod (𝓡∂ 1)) p₀).right_inv hv
        rw [heq.fderivWithin_eq ((extChartAt ((𝓡 0).prod (𝓡∂ 1)) p₀).right_inv
          ((extChartAt ((𝓡 0).prod (𝓡∂ 1)) p₀).map_source hqmem))]
        exact fderivWithin_id (((𝓡 0).prod (𝓡∂ 1)).uniqueDiffOn _
          (extChartAt_target_subset_range p₀
            ((extChartAt ((𝓡 0).prod (𝓡∂ 1)) p₀).map_source hqmem)))
      have hext : extChartAt ((𝓡 0).prod (𝓡∂ 1)) q = extChartAt ((𝓡 0).prod (𝓡∂ 1)) p₀ := by
        simp only [extChartAt, hch]
      change fderivWithin ℝ
          ((extChartAt ((𝓡 0).prod (𝓡∂ 1)) p₀) ∘ (extChartAt ((𝓡 0).prod (𝓡∂ 1)) q).symm)
          (range ((𝓡 0).prod (𝓡∂ 1))) (extChartAt ((𝓡 0).prod (𝓡∂ 1)) q q) (vf q) = vf q
      rw [hext, htriv, ContinuousLinearMap.id_apply]
    have hT : ContMDiff ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1).tangent ∞
        (fun p ↦ tangentMap ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) c ⟨p, vf p⟩) :=
      (c.contMDiff.contMDiff_tangentMap le_rfl).comp hV
    have hsub : ContMDiffAt (𝓡∂ 1) (𝓡∂ 1).tangent ∞
        (fun z : c.opensRange ↦
          (⟨(z : M), collarVectorField c z⟩ : TangentBundle (𝓡∂ 1) M)) ⟨y₀, hy⟩ := by
      refine ((hT.comp c.diffeomorphOpensRange.symm.contMDiff) ⟨y₀, hy⟩).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ ?_)
      have hproj : c (c.diffeomorphOpensRange.symm z) = z := by
        calc c (c.diffeomorphOpensRange.symm z)
            = (c.diffeomorphOpensRange (c.diffeomorphOpensRange.symm z) : M) :=
                (c.coe_diffeomorphOpensRange_apply _).symm
          _ = z := congrArg Subtype.val (c.diffeomorphOpensRange.apply_symm_apply z)
      have hsmul : vf (c.diffeomorphOpensRange.symm z) =
          smoothCutoff (3 / 4) (7 / 8) ((c.diffeomorphOpensRange.symm z).2.val.val 0) •
            (((0 : EuclideanSpace ℝ (Fin 0)), EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :
              TangentSpace ((𝓡 0).prod (𝓡∂ 1)) (c.diffeomorphOpensRange.symm z)) := by
        apply Prod.ext
        · exact Subsingleton.elim _ _
        · ext i; fin_cases i; simp [vf]
      have hsnd : mfderiv ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) c (c.diffeomorphOpensRange.symm z)
          (vf (c.diffeomorphOpensRange.symm z)) = collarVectorField c z := by
        simp only [collarVectorField, z.property, ↓reduceDIte]
        have hmap :=
          (mfderiv ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) c (c.diffeomorphOpensRange.symm z)).map_smul
          (smoothCutoff (3 / 4) (7 / 8) ((c.diffeomorphOpensRange.symm z).2.val.val 0))
          (((0 : EuclideanSpace ℝ (Fin 0)), EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :
            TangentSpace ((𝓡 0).prod (𝓡∂ 1)) (c.diffeomorphOpensRange.symm z))
        exact (congrArg (mfderiv ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) c (c.diffeomorphOpensRange.symm z))
          hsmul).trans hmap
      ext
      · exact hproj.symm
      · exact (heq_of_eq hsnd).symm
    exact ((isLocalDiffeomorph_subtype_val ⟨y₀, hy⟩).contMDiffAt_comp_iff le_rfl).1 hsub
  · set K := c '' {p : ↥((𝓡∂ 1).boundary M) × normalIioOpens 1 | p.2.val.val 0 ≤ 7 / 8}
    have hKclosed : IsClosed K := (isCompact_collarClosed c (7 / 8) (by norm_num)).isClosed
    have hyK : y₀ ∉ K := by
      rintro ⟨p, -, rfl⟩
      exact hy (c.apply_mem_opensRange p)
    refine (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ 1)) y₀).congr_of_eventuallyEq ?_
    filter_upwards [hKclosed.isOpen_compl.mem_nhds hyK] with y hy'
    change (⟨y, collarVectorField c y⟩ : TangentBundle (𝓡∂ 1) M) = ⟨y, 0⟩
    rw [collarVectorField_eq_zero_of_notMem c hy']

omit [CompactSpace M] [T2Space M] in
/-- Derivative of the collar ray `s ↦ (x, mkNormalIio (min s r) _)` on `[0, r]`. -/
private theorem hasMFDerivWithinAt_collarRay_param (x : ↥((𝓡∂ 1).boundary M)) {r t : ℝ}
    (hr : r < 1) (ht : t ∈ Icc (0 : ℝ) r) :
    HasMFDerivWithinAt 𝓘(ℝ) ((𝓡 0).prod (𝓡∂ 1))
      (fun s : ℝ ↦ (x, mkNormalIio (min s r) (min_lt_iff.2 (Or.inr hr))))
      (Icc 0 r) t
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        ((0 : EuclideanSpace ℝ (Fin 0)), EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) := by
  let _ := isManifold_boundary (n := 0) (k := ∞) M
  let ι : ℝ → ↥((𝓡∂ 1).boundary M) × normalIioOpens 1 :=
    fun s ↦ (x, mkNormalIio (min s r) (min_lt_iff.2 (Or.inr hr)))
  refine ⟨(continuous_const.prodMk
    ((continuous_normalRay.comp
      (continuous_id.min continuous_const)).subtype_mk _)).continuousWithinAt,
    ?_⟩
  have hF : HasFDerivWithinAt
      (fun s : ℝ ↦ ((0 : EuclideanSpace ℝ (Fin 0)), EuclideanSpace.single (0 : Fin 1) s))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        ((0 : EuclideanSpace ℝ (Fin 0)), EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
      (Icc 0 r) t := by
    have h1 : HasFDerivWithinAt (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 0)))
        (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 0)) (Icc 0 r) t :=
      hasFDerivWithinAt_const _ _ _
    have h2 : HasFDerivWithinAt (fun s : ℝ ↦ s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) (Icc 0 r) t :=
      (hasFDerivWithinAt_id (𝕜 := ℝ) t (Icc 0 r)).smul_const _
    convert h1.prodMk h2 using 1
    · funext s
      apply Prod.ext
      · exact Subsingleton.elim _ _
      · ext i; fin_cases i; simp
    · apply ContinuousLinearMap.ext; intro v
      apply Prod.ext
      · exact Subsingleton.elim _ _
      · ext i; fin_cases i; simp
  have hset : (extChartAt 𝓘(ℝ) t).symm ⁻¹' Icc 0 r ∩ range 𝓘(ℝ) = Icc 0 r := by simp
  rw [hset, extChartAt_model_space_eq_id]
  refine hF.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · ext i; fin_cases i
      change (extChartAt (𝓡∂ 1) (ι t).2 (ι s).2) 0 = s
      rw [TopologicalSpace.Opens.extChartAt_apply]
      simp [ι, extChartAt, mkNormalIio, min_eq_left hs.2, normalRay_coe_apply_of_nonneg hs.1]
  · apply Prod.ext
    · exact Subsingleton.elim _ _
    · ext i; fin_cases i
      change (extChartAt (𝓡∂ 1) (ι t).2 (ι t).2) 0 = t
      rw [TopologicalSpace.Opens.extChartAt_apply]
      simp [ι, extChartAt, mkNormalIio, min_eq_left ht.2, normalRay_coe_apply_of_nonneg ht.1]

omit [CompactSpace M] [T2Space M] in
/-- Along `∂M`, `collarVectorField c` points inward into `M`. -/
theorem isOutwardPointing_neg_collarVectorField (c : SmoothCollar 0 ∞ M)
    (x : ↥((𝓡∂ 1).boundary M)) :
    IsOutwardPointing (x : M) (-collarVectorField c x) := by
  let _ := isManifold_boundary (n := 0) (k := ∞) M
  set φ := chartAt (EuclideanHalfSpace 1) (x : M)
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 1) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      (IsManifold.chart_mem_maximalAtlas (x : M))
  rw [ExoticS4.isOutwardPointing_neg_iff_of_mem_maximalAtlas hφ (mem_chart_source _ _) x.property]
  set p₀ : ↥((𝓡∂ 1).boundary M) × normalIioOpens 1 := (x, normalIioOpensZero one_pos)
  have hcp₀ : c p₀ = x := c.apply_zero x
  have hu : collarVectorField c x =
      mfderiv ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) c p₀ (0, EuclideanSpace.single (0 : Fin 1) 1) := by
    rw [← hcp₀]
    refine collarVectorField_eq_pushforward c x (normalIioOpensZero one_pos) ?_
    rw [coe_normalIioOpensZero]
    norm_num
  let ι : ℝ → ↥((𝓡∂ 1).boundary M) × normalIioOpens 1 :=
    fun s ↦ (x, mkNormalIio (min s (1 / 2)) (min_lt_iff.2 (Or.inr (by norm_num))))
  have hι0 : ι 0 = p₀ := by
    refine congrArg (x, ·) (mkNormalIio_eq_of_coord ?_)
    rw [coe_normalIioOpensZero]
    norm_num
  let γ : ℝ → M := c ∘ ι
  have hγ0 : γ 0 = x := by simp [γ, hι0, hcp₀]
  have hι_deriv := hasMFDerivWithinAt_collarRay_param x (r := 1 / 2) (by norm_num)
    (left_mem_Icc.2 (by norm_num))
  have hc_deriv : HasMFDerivAt ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) c (ι 0)
      (mfderiv ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) c (ι 0)) :=
    (c.contMDiff.mdifferentiable (by simp) (ι 0)).hasMFDerivAt
  have hγ_deriv : HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 1) γ (Icc 0 (1 / 2)) 0
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (collarVectorField c x)) := by
    have hcomp := hc_deriv.comp_hasMFDerivWithinAt 0 hι_deriv
    have hsmul : (mfderiv ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) c (ι 0)).comp
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          ((0 : EuclideanSpace ℝ (Fin 0)), EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (collarVectorField c x) := by
      apply ContinuousLinearMap.ext
      intro v
      have h1 := (mfderiv ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) c (ι 0)).map_smul v
        (((0 : EuclideanSpace ℝ (Fin 0)), EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :
          TangentSpace ((𝓡 0).prod (𝓡∂ 1)) (ι 0))
      have h2 : (mfderiv ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) c (ι 0)
            (0, EuclideanSpace.single (0 : Fin 1) 1) : EuclideanSpace ℝ (Fin 1)) =
          collarVectorField c x := by
        suffices ∀ p : ↥((𝓡∂ 1).boundary M) × normalIioOpens 1, p = p₀ →
            (mfderiv ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) c p (0, EuclideanSpace.single (0 : Fin 1) 1) :
              EuclideanSpace ℝ (Fin 1)) = collarVectorField c x from this _ hι0
        rintro _ rfl
        exact hu.symm
      change (mfderiv ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) c (ι 0))
          (v • (((0 : EuclideanSpace ℝ (Fin 0)), EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :
            TangentSpace ((𝓡 0).prod (𝓡∂ 1)) (ι 0))) =
        v • collarVectorField c x
      exact h1.trans (congrArg (v • ·) h2)
    exact hsmul ▸ hcomp
  have hφ_deriv : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (φ.extend (𝓡∂ 1)) (γ 0)
      (mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (φ.extend (𝓡∂ 1)) (γ 0)) :=
    (φ.mdifferentiableAt_extend hφ (by rw [hγ0]; exact mem_chart_source _ _)).hasMFDerivAt
  let f : ℝ → ℝ := fun s ↦ (φ.extend (𝓡∂ 1) (γ s)) 0
  have hf_deriv : HasDerivWithinAt f
      (EuclideanSpace.proj (0 : Fin 1)
        (mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (φ.extend (𝓡∂ 1)) x
          (collarVectorField c x))) (Icc 0 (1 / 2)) 0 := by
    have h1 := ((EuclideanSpace.proj (0 : Fin 1)).hasMFDerivAt.comp (γ 0)
      hφ_deriv).comp_hasMFDerivWithinAt 0 hγ_deriv
    rw [hasMFDerivWithinAt_iff_hasFDerivWithinAt] at h1
    have h1' : HasFDerivWithinAt f
        ((EuclideanSpace.proj (0 : Fin 1)).comp
          ((mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (φ.extend (𝓡∂ 1)) (γ 0)).comp
            (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (collarVectorField c x))))
        (Icc 0 (1 / 2)) 0 := h1
    have h2 := h1'.hasDerivWithinAt
    have hval : ((EuclideanSpace.proj (0 : Fin 1)).comp
        ((mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (φ.extend (𝓡∂ 1)) (γ 0)).comp
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (collarVectorField c x)))) 1 =
        EuclideanSpace.proj (0 : Fin 1)
          (mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (φ.extend (𝓡∂ 1)) x
            (collarVectorField c x)) := by
      change EuclideanSpace.proj (0 : Fin 1)
          (mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (φ.extend (𝓡∂ 1)) (γ 0)
            ((1 : ℝ) • collarVectorField c x)) = _
      rw [one_smul]
      suffices ∀ y : M, y = x →
          EuclideanSpace.proj (0 : Fin 1)
            (mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (φ.extend (𝓡∂ 1)) y
              (collarVectorField c x)) = _ from this _ hγ0
      rintro _ rfl
      rfl
    rwa [hval] at h2
  have hnonneg : 0 ≤ EuclideanSpace.proj (0 : Fin 1)
      (mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (φ.extend (𝓡∂ 1)) x
        (collarVectorField c x)) := by
    have h0 : f 0 = 0 := by
      rw [show f 0 = (φ.extend (𝓡∂ 1) x) 0 from by simp [f, hγ0]]
      exact (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff (mem_chart_source _ _)).1
        x.property
    have hge : ∀ᶠ s in 𝓝[Icc (0 : ℝ) (1 / 2)] 0, f 0 ≤ f s := by
      filter_upwards [hγ_deriv.continuousWithinAt.preimage_mem_nhdsWithin
        (φ.open_source.mem_nhds (by rw [hγ0]; exact mem_chart_source _ _))] with s _
      rw [h0]
      exact (φ (γ s)).property
    have hle_filt : 𝓝[Ioi (0 : ℝ)] 0 ≤ 𝓝[Icc (0 : ℝ) (1 / 2)] 0 :=
      nhdsWithin_le_iff.2 (Icc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
    have hge' : ∀ᶠ s in 𝓝[Ioi (0 : ℝ)] 0, f 0 ≤ f s := hge.filter_mono hle_filt
    have hf' : HasDerivWithinAt f
        (EuclideanSpace.proj (0 : Fin 1)
          (mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (φ.extend (𝓡∂ 1)) x
            (collarVectorField c x))) (Ioi 0) 0 :=
      hf_deriv.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
    by_contra hlt
    push Not at hlt
    have hslope := hasDerivWithinAt_iff_tendsto_slope.1 hf'
    rw [sdiff_singleton_eq_self (lt_irrefl (0 : ℝ))] at hslope
    have hev : ∀ᶠ s in 𝓝[Ioi (0 : ℝ)] 0, slope f 0 s < 0 :=
      hslope.eventually (Iio_mem_nhds hlt)
    obtain ⟨s, ⟨hneg, hle⟩, hs0⟩ := ((hev.and hge').and self_mem_nhdsWithin).exists
    have hpos : (0 : ℝ) < s := hs0
    have hslope_nn : 0 ≤ slope f 0 s := by
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.2 hle) (by linarith)
    linarith
  refine lt_of_le_of_ne hnonneg (Ne.symm fun h0 ↦ ?_)
  have hvec0 : mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (φ.extend (𝓡∂ 1)) x
      (collarVectorField c x) = 0 := by
    apply PiLp.ext
    intro i
    fin_cases i
    exact h0
  have hu0 : collarVectorField c x = 0 :=
    (isInvertible_mfderiv_extend hφ (mem_chart_source _ _)).injective
      (by rw [map_zero]; exact hvec0)
  rw [hu] at hu0
  have hcinv := (c.isLocalDiffeomorph p₀).isInvertible_mfderiv (by simp)
  have hzero : (((0 : EuclideanSpace ℝ (Fin 0)), EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :
      TangentSpace ((𝓡 0).prod (𝓡∂ 1)) p₀) = 0 :=
    hcinv.injective (hu0.trans (mfderiv ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) c p₀).map_zero.symm)
  have h10 : (1 : ℝ) = 0 := by
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1) ↦ p.2 0) hzero
    simp at this
  exact one_ne_zero h10

omit [CompactSpace M] [T2Space M] in
/-- The collar ray `t ↦ c (x, t)` is an integral curve of `collarVectorField c` on `[0, 3/4]`. -/
theorem isMIntegralCurveOn_collarRay (c : SmoothCollar 0 ∞ M) (x : ↥((𝓡∂ 1).boundary M)) :
    IsMIntegralCurveOn
      (fun t : ℝ ↦ c (x, mkNormalIio (min t (3 / 4)) (min_lt_iff.2 (Or.inr (by norm_num)))))
      (collarVectorField c) (Icc 0 (3 / 4)) := by
  let _ := isManifold_boundary (n := 0) (k := ∞) M
  intro t ht
  set ι : ℝ → ↥((𝓡∂ 1).boundary M) × normalIioOpens 1 :=
    fun s ↦ (x, mkNormalIio (min s (3 / 4)) (min_lt_iff.2 (Or.inr (by norm_num))))
  have ht_eq : (ι t).2.val.val 0 = t := by
    simp [ι, mkNormalIio_coord ht.1, min_eq_left ht.2]
  have hu : collarVectorField c (c (ι t)) =
      mfderiv ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) c (ι t) (0, EuclideanSpace.single (0 : Fin 1) 1) :=
    collarVectorField_eq_pushforward c x (ι t).2 (by rw [ht_eq]; exact ht.2)
  have hι_deriv := hasMFDerivWithinAt_collarRay_param x (r := 3 / 4) (by norm_num) ht
  have hc_deriv : HasMFDerivAt ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) c (ι t)
      (mfderiv ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) c (ι t)) :=
    (c.contMDiff.mdifferentiable (by simp) (ι t)).hasMFDerivAt
  have hcomp := hc_deriv.comp_hasMFDerivWithinAt t hι_deriv
  have hsmul : (mfderiv ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) c (ι t)).comp
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        ((0 : EuclideanSpace ℝ (Fin 0)), EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (collarVectorField c (c (ι t))) := by
    apply ContinuousLinearMap.ext
    intro v
    have h1 := (mfderiv ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) c (ι t)).map_smul v
      (((0 : EuclideanSpace ℝ (Fin 0)), EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :
        TangentSpace ((𝓡 0).prod (𝓡∂ 1)) (ι t))
    change (mfderiv ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) c (ι t))
        (v • (((0 : EuclideanSpace ℝ (Fin 0)), EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :
          TangentSpace ((𝓡 0).prod (𝓡∂ 1)) (ι t))) =
      v • collarVectorField c (c (ι t))
    exact h1.trans (congrArg (v • ·) hu.symm)
  exact hsmul ▸ hcomp

omit [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N]
  [SecondCountableTopology N] in
/-- Local inward extension of `ref_*(collarVectorField c)` near `ref x₀` when `x₀ ∈ ∂M`. -/
private theorem exists_local_inward_field_boundary [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M]
    [T2Space M] (ref : NeatCurve M N) (c : SmoothCollar 0 ∞ M)
    {x₀ : M} (hx₀ : x₀ ∈ (𝓡∂ 1).boundary M) :
    ∃ U ∈ 𝓝 (ref.val x₀), ∃ s : (y : N) → TangentSpace (𝓡∂ 3) y,
      ContMDiffOn (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun y ↦ (⟨y, s y⟩ : TangentBundle (𝓡∂ 3) N)) U ∧
      ∀ y ∈ U, (y ∈ (𝓡∂ 3).boundary N → IsOutwardPointing y (-s y)) ∧
        ∀ x : M, ref.val x = y →
          s y = mfderiv (𝓡∂ 1) (𝓡∂ 3) ref.val x (collarVectorField c x) := by
  set u := collarVectorField c
  have hu := contMDiff_collarVectorField c
  have he := ref.property.1
  have hb := ref.property.2.1
  have h := he.isImmersion.isImmersionOfComplement_complement.isImmersionAt x₀
  have hψ := h.codChart_mem_maximalAtlas
  have hψ1 : h.codChart ∈ IsManifold.maximalAtlas (𝓡∂ 3) 1 N :=
    IsManifold.maximalAtlas_subset_of_le (by simp) hψ
  have hφ := h.domChart_mem_maximalAtlas
  have hφ1 : h.domChart ∈ IsManifold.maximalAtlas (𝓡∂ 1) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) hφ
  obtain ⟨O, hO, hOe⟩ := he.isEmbedding.isInducing.isOpen_iff.1 h.domChart.open_source
  let wM : M → EuclideanSpace ℝ (Fin 3) := fun x ↦
    mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (h.codChart.extend (𝓡∂ 3)) (ref.val x)
      (mfderiv (𝓡∂ 1) (𝓡∂ 3) ref.val x (u x))
  have hwM : ContMDiffOn (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ wM h.domChart.source := by
    have htan : ContMDiff (𝓡∂ 1) (𝓡∂ 3).tangent ∞
        (fun x ↦ (⟨ref.val x, mfderiv (𝓡∂ 1) (𝓡∂ 3) ref.val x (u x)⟩ :
          TangentBundle (𝓡∂ 3) N)) :=
      (ref.val.contMDiff.contMDiff_tangentMap le_rfl).comp hu
    exact ExoticS4.contMDiffOn_mfderiv_extend_apply hψ htan.contMDiffOn
      fun x hx ↦ h.source_subset_preimage_source hx
  obtain ⟨k, hk, hkL⟩ := ExoticS4.exists_pos_equiv_inl_apply_zero h hb hx₀
  let r : N → ℝ := fun y ↦ k⁻¹ * (h.codChart.extend (𝓡∂ 3) y) 0
  let rVec : N → EuclideanSpace ℝ (Fin 1) := fun y ↦ EuclideanSpace.single (0 : Fin 1) (r y)
  let projM : N → M := fun y ↦ (h.domChart.extend (𝓡∂ 1)).symm (rVec y)
  have hr0 : r (ref.val x₀) = 0 := by
    have hb0 := (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff
      h.mem_codChart_source).1 ((hb x₀).2 hx₀)
    simp [r, hb0]
  have hdom0 : rVec (ref.val x₀) = h.domChart.extend (𝓡∂ 1) x₀ := by
    ext i; fin_cases i
    have hb0 := (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff
      h.mem_domChart_source).1 hx₀
    simp [rVec, hr0, hb0]
  have hr_cont : ContinuousOn r h.codChart.source :=
    continuousOn_const.mul ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp_continuousOn
      (h.codChart.contMDiffOn_extend hψ).continuousOn)
  set U₁ : Set N := h.codChart.source ∩ (fun y ↦ normalRay (r y)) ⁻¹' h.domChart.target
  have hU₁open : IsOpen U₁ :=
    (continuous_normalRay.comp_continuousOn hr_cont).isOpen_inter_preimage
      h.codChart.open_source h.domChart.open_target
  have hy₀U₁ : ref.val x₀ ∈ U₁ := by
    refine ⟨h.mem_codChart_source, ?_⟩
    rw [mem_preimage, hr0]
    have h0 : normalRay (0 : ℝ) = h.domChart x₀ := by
      rw [← normalRay_normalCoord (h.domChart x₀),
        (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff h.mem_domChart_source).1 hx₀]
    rw [h0]
    exact h.domChart.map_source h.mem_domChart_source
  have hrVec_target : MapsTo rVec U₁ (h.domChart.extend (𝓡∂ 1)).target := by
    intro y hy
    have hrnn : 0 ≤ r y := mul_nonneg (inv_nonneg.2 hk.le) (h.codChart y).property
    have hrv : rVec y = (𝓡∂ 1) (normalRay (r y)) := by
      ext i; fin_cases i
      simp [rVec, normalRay_coe_apply_of_nonneg hrnn]
    have hmem : rVec y ∈ (𝓡∂ 1).target := by
      rw [ModelWithCorners.target_eq, hrv]; exact mem_range_self _
    refine ⟨hmem, ?_⟩
    rw [mem_preimage, hrv]
    have hli : (𝓡∂ 1).symm ((𝓡∂ 1) (normalRay (r y))) = normalRay (r y) :=
      ModelWithCorners.left_inv (𝓡∂ 1) (normalRay (r y))
    exact hli.symm ▸ hy.2
  have hproj_maps : MapsTo projM U₁ h.domChart.source := fun y hy ↦ by
    have hm := (h.domChart.extend (𝓡∂ 1)).map_target (hrVec_target hy)
    rw [h.domChart.extend_source] at hm
    exact hm
  have hproj_smooth : ContMDiffOn (𝓡∂ 3) (𝓡∂ 1) ∞ projM U₁ := by
    have hrm : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ) ∞ r h.codChart.source :=
      contMDiffOn_const.mul ((EuclideanSpace.proj (0 : Fin 3)).contMDiff.comp_contMDiffOn
        (h.codChart.contMDiffOn_extend hψ))
    have hrVec_smooth : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ rVec U₁ :=
      ((PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap.contMDiff.comp_contMDiffOn
        (contMDiffOn_pi_module_iff.2 fun i ↦ by fin_cases i; exact hrm.mono inter_subset_left))
    have hsymm := contMDiffOn_extend_symm hφ
    rw [← h.domChart.extend_target'] at hsymm
    exact hsymm.comp hrVec_smooth hrVec_target
  have hproj_ref : ∀ y ∈ U₁, ∀ x : M, ref.val x = y → x ∈ h.domChart.source → projM y = x := by
    intro y _ x hxy hxs
    have hu_mem : h.domChart.extend (𝓡∂ 1) x ∈ (h.domChart.extend (𝓡∂ 1)).target :=
      (h.domChart.extend (𝓡∂ 1)).map_source (by simpa using hxs)
    have hcod : h.codChart.extend (𝓡∂ 3) y = h.equiv (h.domChart.extend (𝓡∂ 1) x, 0) := by
      rw [← hxy]
      have hleft : (h.domChart.extend (𝓡∂ 1)).symm (h.domChart.extend (𝓡∂ 1) x) = x :=
        (h.domChart.extend (𝓡∂ 1)).left_inv (by simpa using hxs)
      have hw := h.writtenInCharts hu_mem
      simp only [Function.comp_apply] at hw
      rw [hleft] at hw
      exact hw
    have hrVec_eq : rVec y = h.domChart.extend (𝓡∂ 1) x := by
      ext i; fin_cases i
      have hk' := hkL (h.domChart.extend (𝓡∂ 1) x)
      change (EuclideanSpace.single (0 : Fin 1) (k⁻¹ * (h.codChart.extend (𝓡∂ 3) y) 0)) 0 = _
      rw [hcod, hk']
      have hmul : k⁻¹ * (k * (h.domChart.extend (𝓡∂ 1) x) 0) = (h.domChart.extend (𝓡∂ 1) x) 0 := by
        field_simp [hk.ne']
      rw [hmul]
      simp
    simp only [projM, hrVec_eq]
    exact (h.domChart.extend (𝓡∂ 1)).left_inv (by simpa using hxs)
  have hw0_pos : 0 < wM x₀ 0 := by
    have hA := DFunLike.congr_fun
      (ExoticS4.mfderiv_codChart_extend_comp_mfderiv h (by simp) h.mem_domChart_source) (u x₀)
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at hA
    have hwM_eq : wM x₀ = h.equiv (mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        (h.domChart.extend (𝓡∂ 1)) x₀ (u x₀), 0) := hA
    have hk' := hkL (mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      (h.domChart.extend (𝓡∂ 1)) x₀ (u x₀))
    rw [hwM_eq, hk']
    have hu_in : 0 < EuclideanSpace.proj (0 : Fin 1)
        (mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (h.domChart.extend (𝓡∂ 1)) x₀ (u x₀)) :=
      (ExoticS4.isOutwardPointing_neg_iff_of_mem_maximalAtlas hφ1 h.mem_domChart_source hx₀
        (u x₀)).1 (isOutwardPointing_neg_collarVectorField c ⟨x₀, hx₀⟩)
    exact mul_pos hk hu_in
  have hw_smooth : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (wM ∘ projM) U₁ :=
    hwM.comp hproj_smooth hproj_maps
  set U₂ : Set N := U₁ ∩ O ∩ (fun y ↦ (wM (projM y)) 0) ⁻¹' Ioi 0
  have hU₂open : IsOpen U₂ :=
    (((EuclideanSpace.proj (0 : Fin 3)).continuous.comp_continuousOn
      hw_smooth.continuousOn).mono inter_subset_left).isOpen_inter_preimage
      (hU₁open.inter hO) isOpen_Ioi
  have hy₀U₂ : ref.val x₀ ∈ U₂ := by
    refine ⟨⟨hy₀U₁, ?_⟩, ?_⟩
    · rw [← mem_preimage, hOe]; exact h.mem_domChart_source
    · rw [mem_preimage, mem_Ioi, hproj_ref _ hy₀U₁ x₀ rfl h.mem_domChart_source]
      exact hw0_pos
  let s : (y : N) → TangentSpace (𝓡∂ 3) y := fun y ↦
    mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3)
      (h.codChart.extend (𝓡∂ 3)).symm (range (𝓡∂ 3))
      (h.codChart.extend (𝓡∂ 3) y) (wM (projM y))
  refine ⟨U₂, hU₂open.mem_nhds hy₀U₂, s, ?_, fun y hy ↦ ⟨fun hyB ↦ ?_, fun x hxy ↦ ?_⟩⟩
  · have hG := ExoticS4.contMDiffOn_mfderivWithin_extend_symm hψ (K := 𝓡∂ 3)
      (g := h.codChart.extend (𝓡∂ 3)) (c := wM ∘ projM) (U := U₂)
      ((h.codChart.contMDiffOn_extend hψ).mono (fun z hz ↦ hz.1.1.1))
      (hw_smooth.mono (fun z hz ↦ hz.1.1))
      (fun z hz ↦ (h.codChart.extend (𝓡∂ 3)).map_source (by simpa using hz.1.1.1))
    refine hG.congr fun z hz ↦ ?_
    have hz' : (h.codChart.extend (𝓡∂ 3)).symm (h.codChart.extend (𝓡∂ 3) z) = z :=
      (h.codChart.extend (𝓡∂ 3)).left_inv (by simpa using hz.1.1.1)
    ext
    · exact hz'.symm
    · rfl
  · rw [ExoticS4.isOutwardPointing_neg_iff_of_mem_maximalAtlas hψ1 hy.1.1.1 hyB]
    have hread : mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (h.codChart.extend (𝓡∂ 3)) y (s y) = wM (projM y) :=
      DFunLike.congr_fun
        (mfderiv_extend_comp_mfderivWithin_extend_symm' hψ1 (by simpa using hy.1.1.1)) _
    rw [hread]
    exact hy.2
  · have hxs : x ∈ h.domChart.source := by
      rw [← hOe, mem_preimage, hxy]; exact hy.1.2
    have hpx : projM y = x := hproj_ref y hy.1.1 x hxy hxs
    apply (isInvertible_mfderiv_extend hψ1 hy.1.1.1).injective
    have hread : mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (h.codChart.extend (𝓡∂ 3)) y (s y) = wM (projM y) :=
      DFunLike.congr_fun
        (mfderiv_extend_comp_mfderivWithin_extend_symm' hψ1 (by simpa using hy.1.1.1)) _
    rw [hread, hpx]
    subst hxy
    rfl

omit [CompactSpace N] [T2Space N] [SecondCountableTopology N] in
/-- Local extension of `ref_*(collarVectorField c)` near `ref x₀` when `x₀ ∉ ∂M`. -/
private theorem exists_local_inward_field_interior (ref : NeatCurve M N) (c : SmoothCollar 0 ∞ M)
    {x₀ : M} (hx₀ : x₀ ∉ (𝓡∂ 1).boundary M) :
    ∃ U ∈ 𝓝 (ref.val x₀), ∃ s : (y : N) → TangentSpace (𝓡∂ 3) y,
      ContMDiffOn (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun y ↦ (⟨y, s y⟩ : TangentBundle (𝓡∂ 3) N)) U ∧
      ∀ y ∈ U, (y ∈ (𝓡∂ 3).boundary N → IsOutwardPointing y (-s y)) ∧
        ∀ x : M, ref.val x = y →
          s y = mfderiv (𝓡∂ 1) (𝓡∂ 3) ref.val x (collarVectorField c x) := by
  set u := collarVectorField c
  have hu := contMDiff_collarVectorField c
  have he := ref.property.1
  have hb := ref.property.2.1
  have hB : IsClosed ((𝓡∂ 3).boundary N) := (𝓡∂ 3).isClosed_boundary one_ne_zero
  have hy₀B : ref.val x₀ ∉ (𝓡∂ 3).boundary N := fun h' ↦ hx₀ ((hb x₀).1 h')
  have h := he.isImmersion.isImmersionOfComplement_complement.isImmersionAt x₀
  have hψ := h.codChart_mem_maximalAtlas
  have hψ1 : h.codChart ∈ IsManifold.maximalAtlas (𝓡∂ 3) 1 N :=
    IsManifold.maximalAtlas_subset_of_le (by simp) hψ
  have hφ := h.domChart_mem_maximalAtlas
  obtain ⟨O, hO, hOe⟩ := he.isEmbedding.isInducing.isOpen_iff.1 h.domChart.open_source
  let wM : M → EuclideanSpace ℝ (Fin 3) := fun x ↦
    mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (h.codChart.extend (𝓡∂ 3)) (ref.val x)
      (mfderiv (𝓡∂ 1) (𝓡∂ 3) ref.val x (u x))
  have hwM : ContMDiffOn (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ wM h.domChart.source := by
    have htan : ContMDiff (𝓡∂ 1) (𝓡∂ 3).tangent ∞
        (fun x ↦ (⟨ref.val x, mfderiv (𝓡∂ 1) (𝓡∂ 3) ref.val x (u x)⟩ :
          TangentBundle (𝓡∂ 3) N)) :=
      (ref.val.contMDiff.contMDiff_tangentMap le_rfl).comp hu
    exact ExoticS4.contMDiffOn_mfderiv_extend_apply hψ htan.contMDiffOn
      fun x hx ↦ h.source_subset_preimage_source hx
  let pVec : N → EuclideanSpace ℝ (Fin 1) := fun y ↦
    (h.equiv.symm (h.codChart.extend (𝓡∂ 3) y)).1
  let projM : N → M := fun y ↦ (h.domChart.extend (𝓡∂ 1)).symm (pVec y)
  have hpVec_x₀ : pVec (ref.val x₀) = h.domChart.extend (𝓡∂ 1) x₀ := by
    have hu_mem := (h.domChart.extend (𝓡∂ 1)).map_source (by simpa using h.mem_domChart_source)
    have hleft : (h.domChart.extend (𝓡∂ 1)).symm (h.domChart.extend (𝓡∂ 1) x₀) = x₀ :=
      (h.domChart.extend (𝓡∂ 1)).left_inv (by simpa using h.mem_domChart_source)
    have hcod : h.codChart.extend (𝓡∂ 3) (ref.val x₀) =
        h.equiv (h.domChart.extend (𝓡∂ 1) x₀, 0) := by
      have hw := h.writtenInCharts hu_mem
      simp only [Function.comp_apply] at hw
      rw [hleft] at hw
      exact hw
    simp only [pVec, hcod, ContinuousLinearEquiv.symm_apply_apply]
  have hdom_int : h.domChart.extend (𝓡∂ 1) x₀ ∈ interior (h.domChart.extend (𝓡∂ 1)).target := by
    have hpos : 0 < (h.domChart x₀).val 0 :=
      lt_of_le_of_ne (h.domChart x₀).property (Ne.symm fun h0 ↦ hx₀
        ((ModelWithCorners.mem_boundary_euclideanHalfSpace_iff h.mem_domChart_source).2 h0))
    have hopen : IsOpen (Subtype.val '' (h.domChart.target ∩
        {q : EuclideanHalfSpace 1 | 0 < q.val 0})) := by
      have hT : IsOpen (h.domChart.target ∩ {q : EuclideanHalfSpace 1 | 0 < q.val 0}) :=
        h.domChart.open_target.inter (isOpen_lt continuous_const
          ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtypeVal))
      obtain ⟨W, hW, hWeq⟩ := isOpen_induced_iff.1 hT
      have heq : Subtype.val '' (h.domChart.target ∩
          {q : EuclideanHalfSpace 1 | 0 < q.val 0}) =
          W ∩ {v : EuclideanSpace ℝ (Fin 1) | 0 < v 0} := by
        ext v
        constructor
        · rintro ⟨q, hq, rfl⟩
          have hqW : q.val ∈ W := by rw [← mem_preimage, hWeq]; exact hq
          exact ⟨hqW, hq.2⟩
        · rintro ⟨hvW, hv0⟩
          refine ⟨⟨v, hv0.le⟩, ?_, rfl⟩
          rw [← hWeq]; exact hvW
      rw [heq]
      exact hW.inter (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous)
    refine mem_interior.2 ⟨_, ?_, hopen, ⟨h.domChart x₀,
      ⟨h.domChart.map_source h.mem_domChart_source, hpos⟩, rfl⟩⟩
    rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
    refine ⟨q.property, ?_⟩
    change (𝓡∂ 1).symm ((𝓡∂ 1) q) ∈ h.domChart.target
    rw [(𝓡∂ 1).left_inv]
    exact hq
  have hpVec_smooth : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
      pVec h.codChart.source :=
    ((ContinuousLinearMap.fst ℝ _ _).contMDiff.comp
      h.equiv.symm.toContinuousLinearMap.contMDiff).comp_contMDiffOn
      (h.codChart.contMDiffOn_extend hψ)
  set V₀ : Set N := h.codChart.source ∩ ((𝓡∂ 3).boundary N)ᶜ ∩ O
  have hV₀ : IsOpen V₀ := (h.codChart.open_source.inter hB.isOpen_compl).inter hO
  have hV₀sub : V₀ ⊆ h.codChart.source := fun _ hz ↦ hz.1.1
  set U₁ : Set N := V₀ ∩ pVec ⁻¹' interior (h.domChart.extend (𝓡∂ 1)).target
  have hU₁open : IsOpen U₁ :=
    (hpVec_smooth.continuousOn.mono hV₀sub).isOpen_inter_preimage hV₀ isOpen_interior
  have hy₀U₁ : ref.val x₀ ∈ U₁ := by
    refine ⟨⟨⟨h.mem_codChart_source, hy₀B⟩, ?_⟩, ?_⟩
    · rw [← mem_preimage, hOe]; exact h.mem_domChart_source
    · rw [mem_preimage, hpVec_x₀]; exact hdom_int
  have hproj_maps : MapsTo projM U₁ h.domChart.source := fun y hy ↦ by
    have hm := (h.domChart.extend (𝓡∂ 1)).map_target (interior_subset hy.2)
    rw [h.domChart.extend_source] at hm
    exact hm
  have hproj_smooth : ContMDiffOn (𝓡∂ 3) (𝓡∂ 1) ∞ projM U₁ := by
    have hsymm := contMDiffOn_extend_symm hφ
    rw [← h.domChart.extend_target'] at hsymm
    exact hsymm.comp (hpVec_smooth.mono fun _ hz ↦ hz.1.1.1) fun z (hz : z ∈ U₁) ↦
      show pVec z ∈ (h.domChart.extend (𝓡∂ 1)).target from interior_subset hz.2
  have hw_smooth : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (wM ∘ projM) U₁ :=
    hwM.comp hproj_smooth hproj_maps
  let s : (y : N) → TangentSpace (𝓡∂ 3) y := fun y ↦
    mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3)
      (h.codChart.extend (𝓡∂ 3)).symm (range (𝓡∂ 3))
      (h.codChart.extend (𝓡∂ 3) y) (wM (projM y))
  refine ⟨U₁, hU₁open.mem_nhds hy₀U₁, s, ?_, fun y hy ↦ ⟨fun hyB ↦ (hy.1.1.2 hyB).elim,
    fun x hxy ↦ ?_⟩⟩
  · have hG := ExoticS4.contMDiffOn_mfderivWithin_extend_symm hψ (K := 𝓡∂ 3)
      (g := h.codChart.extend (𝓡∂ 3)) (c := wM ∘ projM) (U := U₁)
      ((h.codChart.contMDiffOn_extend hψ).mono fun _ hz ↦ hz.1.1.1)
      hw_smooth
      (fun _ hz ↦ (h.codChart.extend (𝓡∂ 3)).map_source (by simpa using hz.1.1.1))
    refine hG.congr fun z hz ↦ ?_
    have hz' : (h.codChart.extend (𝓡∂ 3)).symm (h.codChart.extend (𝓡∂ 3) z) = z :=
      (h.codChart.extend (𝓡∂ 3)).left_inv (by simpa using hz.1.1.1)
    ext
    · exact hz'.symm
    · rfl
  · have hxs : x ∈ h.domChart.source := by
      rw [← hOe, mem_preimage, hxy]; exact hy.1.2
    have hu_mem := (h.domChart.extend (𝓡∂ 1)).map_source (by simpa using hxs)
    have hleft : (h.domChart.extend (𝓡∂ 1)).symm (h.domChart.extend (𝓡∂ 1) x) = x :=
      (h.domChart.extend (𝓡∂ 1)).left_inv (by simpa using hxs)
    have hcod : h.codChart.extend (𝓡∂ 3) y = h.equiv (h.domChart.extend (𝓡∂ 1) x, 0) := by
      rw [← hxy]
      have hw := h.writtenInCharts hu_mem
      simp only [Function.comp_apply] at hw
      rw [hleft] at hw
      exact hw
    have hpx : projM y = x := by
      simp only [projM, pVec, hcod, ContinuousLinearEquiv.symm_apply_apply]
      exact hleft
    apply (isInvertible_mfderiv_extend hψ1 hy.1.1.1).injective
    have hread : mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (h.codChart.extend (𝓡∂ 3)) y (s y) = wM (projM y) :=
      DFunLike.congr_fun
        (mfderiv_extend_comp_mfderivWithin_extend_symm' hψ1 (by simpa using hy.1.1.1)) _
    rw [hread, hpx]
    subst hxy
    rfl

omit [SecondCountableTopology N] in
/-- Extend the pushforward `ref_*(collarVectorField c)` to a smooth inward-pointing vector field
`v` on `N`. -/
theorem exists_inward_field_extending_collar (ref : NeatCurve M N) (c : SmoothCollar 0 ∞ M) :
    ∃ v : (y : N) → TangentSpace (𝓡∂ 3) y,
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun y ↦ (⟨y, v y⟩ : TangentBundle (𝓡∂ 3) N)) ∧
      (∀ y ∈ (𝓡∂ 3).boundary N, IsOutwardPointing y (-v y)) ∧
      ∀ x : M, v (ref.val x) = mfderiv (𝓡∂ 1) (𝓡∂ 3) ref.val x (collarVectorField c x) := by
  set B := (𝓡∂ 3).boundary N
  set u := collarVectorField c
  let t : (y : N) → Set (TangentSpace (𝓡∂ 3) y) := fun y ↦
    {w | (y ∈ B → IsOutwardPointing y (-w)) ∧
      ∀ x : M, ref.val x = y → w = mfderiv (𝓡∂ 1) (𝓡∂ 3) ref.val x (u x)}
  have ht (y : N) : Convex ℝ (t y) := by
    intro w₁ h₁ w₂ h₂ a b ha hb' hab
    refine ⟨fun hy ↦ ?_, fun x hx ↦ ?_⟩
    · have := IsOutwardPointing.convex (n := 2) y (h₁.1 hy) (h₂.1 hy) ha hb' hab
      simpa [neg_add, smul_neg, add_comm] using this
    · have h1x := h₁.2 x hx
      have h2x := h₂.2 x hx
      rw [h1x, h2x]
      change a • (mfderiv (𝓡∂ 1) (𝓡∂ 3) ref.val x (u x)) +
          b • (mfderiv (𝓡∂ 1) (𝓡∂ 3) ref.val x (u x)) = _
      rw [← add_smul, hab, one_smul]
  have hB : IsClosed B := (𝓡∂ 3).isClosed_boundary one_ne_zero
  have hR : IsClosed (range ref.val) :=
    (isCompact_range ref.property.1.contMDiff.continuous).isClosed
  have hloc : ∀ y₀ : N, ∃ U ∈ 𝓝 y₀, ∃ s : (y : N) → TangentSpace (𝓡∂ 3) y,
      ContMDiffOn (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun y ↦ (⟨y, s y⟩ : TangentBundle (𝓡∂ 3) N)) U ∧ ∀ y ∈ U, s y ∈ t y := by
    intro y₀
    by_cases hr : y₀ ∈ range ref.val
    · obtain ⟨x₀, rfl⟩ := hr
      by_cases hx₀ : x₀ ∈ (𝓡∂ 1).boundary M
      · exact exists_local_inward_field_boundary ref c hx₀
      · exact exists_local_inward_field_interior ref c hx₀
    · by_cases hy₀ : y₀ ∈ B
      · set ψ := chartAt (EuclideanHalfSpace 3) y₀
        have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ N := IsManifold.chart_mem_maximalAtlas y₀
        refine ⟨ψ.source ∩ (range ref.val)ᶜ, inter_mem (ψ.open_source.mem_nhds
            (mem_chart_source _ y₀)) (hR.isOpen_compl.mem_nhds hr),
          ExoticS4.chartField ψ (EuclideanSpace.single 0 1),
          (ExoticS4.contMDiffOn_chartField hψ _).mono inter_subset_left,
          fun y hy ↦ ⟨fun hyB ↦ ExoticS4.isOutwardPointing_neg_chartField hψ _ (by simp) hy.1 hyB,
            fun x hx ↦ (hy.2 ⟨x, hx⟩).elim⟩⟩
      · refine ⟨Bᶜ ∩ (range ref.val)ᶜ,
          inter_mem (hB.isOpen_compl.mem_nhds hy₀) (hR.isOpen_compl.mem_nhds hr),
          fun _ ↦ 0,
          (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ 3))).contMDiffOn,
          fun y hy ↦ ⟨fun h ↦ (hy.1 h).elim, fun x hx ↦ (hy.2 ⟨x, hx⟩).elim⟩⟩
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (𝓡∂ 3) (TangentSpace (𝓡∂ 3)) t ht hloc
  exact ⟨fun y ↦ s y, s.contMDiff, fun y hy ↦ (hs y).1 hy, fun x ↦ (hs (ref.val x)).2 x rfl⟩

omit [SecondCountableTopology N] in
/-- **Adapted global target collar.** Given a neat curve `ref : NeatCurve M N` and a smooth collar
`c : SmoothCollar 0 ∞ M`, there exists a global smooth collar `cw : SmoothCollar 2 ∞ N` matching
`c` along `ref` on `[0, 3/4]`. -/
theorem exists_adaptedTargetCollar (ref : NeatCurve M N) (c : SmoothCollar 0 ∞ M) :
    ∃ cw : SmoothCollar 2 ∞ N,
      ∀ (x : ↥((𝓡∂ 1).boundary M)) (t : normalIioOpens 1), (t.val.val 0 : ℝ) ≤ 3 / 4 →
        ref.val (c (x, t)) = cw (⟨ref.val x, (ref.property.2.1 x).2 x.property⟩, t) := by
  let _ := isManifold_boundary (n := 2) (k := ∞) N
  obtain ⟨v, hv, hvin, hvref⟩ := exists_inward_field_extending_collar ref c
  let ι : ↥((𝓡∂ 3).boundary N) × normalIioOpens 1 →
      ↥((𝓡∂ 3).boundary N) × EuclideanHalfSpace 1 := Prod.map id Subtype.val
  have hι : IsLocalDiffeomorph ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod (𝓡∂ 1)) ∞ ι :=
    (Diffeomorph.refl (𝓡 2) _ ∞).isLocalDiffeomorph.prodMap isLocalDiffeomorph_subtype_val
  have hinj := injOn_forwardIntegralCurve_of_isOutwardPointing_neg hv hvin
  let cw : SmoothCollar 2 ∞ N :=
    { toFun := fun p ↦ forwardIntegralCurve v p.1 (p.2.val.val 0)
      isLocalDiffeomorph' := fun p ↦
        (hι p).comp _ _ (ExoticS4.isLocalDiffeomorphAt_forwardFlowOut hv hvin (ι p))
      injective' := fun p q hpq ↦ by
        have hmem (r : ↥((𝓡∂ 3).boundary N) × normalIioOpens 1) :
            ((r.1 : N), r.2.val.val 0) ∈ (𝓡∂ 3).boundary N ×ˢ Ici 0 :=
          ⟨r.1.property, r.2.val.property⟩
        have h := hinj (hmem p) (hmem q) hpq
        exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
          (Subtype.ext (by
            simpa only [normalRay_normalCoord] using
              congrArg (fun z : N × ℝ ↦ normalRay z.2) h))
      apply_zero' := fun y ↦ by simp [forwardIntegralCurve_zero] }
  refine ⟨cw, fun x t ht ↦ ?_⟩
  set γ : ℝ → M :=
    fun s ↦ c (x, mkNormalIio (min s (3 / 4)) (min_lt_iff.2 (Or.inr (by norm_num))))
  have hγ : IsMIntegralCurveOn (ref.val ∘ γ) v (Icc 0 (3 / 4)) :=
    (isMIntegralCurveOn_collarRay c x).map_of_mfderiv_eq
      (fun _ _ ↦ ref.val.contMDiff.mdifferentiableAt (by simp))
      (fun _ _ ↦ (hvref _).symm)
  have hγ0 : ref.val (γ 0) = ref.val x := by
    simp only [γ]
    rw [← c.apply_zero x]
    refine congrArg (fun u ↦ ref.val (c (x, u))) (mkNormalIio_eq_of_coord ?_)
    rw [coe_normalIioOpensZero]
    norm_num
  have hflow : IsMIntegralCurveOn (forwardIntegralCurve v (ref.val x)) v (Icc 0 (3 / 4)) :=
    (isMIntegralCurveOn_forwardIntegralCurve_of_isOutwardPointing_neg hv hvin
      (ref.val x)).mono Icc_subset_Ici_self
  have heq := hγ.eqOn_of_isPreconnected hflow isPreconnected_Icc (left_mem_Icc.2 (by norm_num))
    (fun _ _ ↦ (hv _).of_le (by simp)) (by simp [forwardIntegralCurve_zero, hγ0])
  have hmem : t.val.val 0 ∈ Icc (0 : ℝ) (3 / 4) := ⟨t.val.property, ht⟩
  have hres := heq hmem
  have hγt : γ (t.val.val 0) = c (x, t) := by
    simp only [γ]
    exact congrArg (fun u ↦ c (x, u)) (mkNormalIio_eq_of_coord (min_eq_left ht))
  change ref.val (c (x, t)) = forwardIntegralCurve v (ref.val x) (t.val.val 0)
  simpa only [Function.comp_apply, hγt] using hres

/-- The subset `B_δ ⊆ ref.FixedEnds` of neat curves agreeing with `ref` on `c(∂M × [0, δ])`. -/
def collarFixedSet (ref : NeatCurve M N) (c : SmoothCollar 0 ∞ M) (δ : ℝ) :
    Set ref.FixedEnds :=
  {f : ref.FixedEnds | ∀ x (t : normalIioOpens 1), (t.val.val 0 : ℝ) ≤ δ →
    f.val.val (c (x, t)) = ref.val (c (x, t))}

omit [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N] [SecondCountableTopology N] in
/-- Conjugating a neat curve in `ref.FixedEnds` by boundary-fixing diffeomorphisms of `M` and `N`
produces a neat curve in `ref.FixedEnds`. -/
def conjugateFixedEnds (ref : NeatCurve M N) (sM : M ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ M)
    (hsM : ∀ x : ↥((𝓡∂ 1).boundary M), sM x = x)
    (tN : N ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ N)
    (htN : ∀ y : ↥((𝓡∂ 3).boundary N), tN y = y)
    (f : ref.FixedEnds) : ref.FixedEnds := by
  have hsMb : ∀ x : M, (𝓡∂ 1).IsBoundaryPoint (sM x) ↔ (𝓡∂ 1).IsBoundaryPoint x := by
    intro x
    constructor
    · intro h
      have h1 : sM (⟨sM x, h⟩ : ↥((𝓡∂ 1).boundary M)) = sM x := hsM ⟨sM x, h⟩
      have h2 : (⟨sM x, h⟩ : ↥((𝓡∂ 1).boundary M)).val = x := sM.injective h1
      exact h2 ▸ h
    · intro h
      have h1 : sM x = x := hsM ⟨x, h⟩
      rwa [h1]
  have htNb : ∀ y : N, (𝓡∂ 3).IsBoundaryPoint (tN y) ↔ (𝓡∂ 3).IsBoundaryPoint y := by
    intro y
    constructor
    · intro h
      have h1 : tN (⟨tN y, h⟩ : ↥((𝓡∂ 3).boundary N)) = tN y := htN ⟨tN y, h⟩
      have h2 : (⟨tN y, h⟩ : ↥((𝓡∂ 3).boundary N)).val = y := tN.injective h1
      exact h2 ▸ h
    · intro h
      have h1 : tN y = y := htN ⟨y, h⟩
      rwa [h1]
  let g : C^∞⟮𝓡∂ 1, M; 𝓡∂ 3, N⟯ :=
    tN.toContMDiffMap.comp (f.val.val.comp sM.toContMDiffMap)
  have hg_emb : IsSmoothEmbedding (𝓡∂ 1) (𝓡∂ 3) ∞ g :=
    isSmoothEmbedding_diffeomorph_comp
      (isSmoothEmbedding_comp_diffeomorph sM f.val.property.1) tN
  have hg_bd : ∀ x, (𝓡∂ 3).IsBoundaryPoint (g x) ↔ (𝓡∂ 1).IsBoundaryPoint x := fun x ↦
    (htNb _).trans ((f.val.property.2.1 _).trans (hsMb x))
  have hg_ends : EqOn g ref.val ((𝓡∂ 1).boundary M) := by
    intro x hx
    have h1 : sM x = x := hsM ⟨x, hx⟩
    have h2 : f.val.val x = ref.val x := f.property hx
    have h3 : ref.val x ∈ (𝓡∂ 3).boundary N := (ref.property.2.1 x).2 hx
    change tN (f.val.val (sM x)) = ref.val x
    rw [h1, h2]
    exact htN ⟨ref.val x, h3⟩
  have hg_trans : ∀ x (hx : (𝓡∂ 3).IsBoundaryPoint (g x)),
      (mfderiv (𝓡∂ 1) (𝓡∂ 3) g x).toLinearMap.range ⊔
        (mfderiv (𝓡 2) (𝓡∂ 3) (Subtype.val : ↥((𝓡∂ 3).boundary N) → N)
          ⟨g x, hx⟩).toLinearMap.range = ⊤ := by
    intro x hx
    have hxM : (𝓡∂ 1).IsBoundaryPoint x := (hg_bd x).1 hx
    have hsMx : sM x = x := hsM ⟨x, hxM⟩
    have hfx : (𝓡∂ 3).IsBoundaryPoint (f.val.val x) := (f.val.property.2.1 x).2 hxM
    have hgx : g x = f.val.val x := by
      change tN (f.val.val (sM x)) = f.val.val x
      rw [hsMx]
      exact htN ⟨f.val.val x, hfx⟩
    let _ := isManifold_boundary (n := 2) (k := ∞) N
    have hdg_apply : ∀ v : TangentSpace (𝓡∂ 1) x,
        mfderiv (𝓡∂ 1) (𝓡∂ 3) g x v =
          mfderiv (𝓡∂ 3) (𝓡∂ 3) tN (f.val.val x)
            (mfderiv (𝓡∂ 1) (𝓡∂ 3) f.val.val x (mfderiv (𝓡∂ 1) (𝓡∂ 1) sM x v)) := by
      intro v
      have h1 := mfderiv_comp x
        (tN.contMDiff.mdifferentiableAt (by simp))
        ((f.val.val.contMDiff.comp sM.contMDiff).mdifferentiableAt (by simp))
      have h2 := mfderiv_comp x
        (f.val.val.contMDiff.mdifferentiableAt (by simp))
        (sM.contMDiff.mdifferentiableAt (by simp))
      have h3 : mfderiv (𝓡∂ 1) (𝓡∂ 3) g x v =
          mfderiv (𝓡∂ 3) (𝓡∂ 3) tN (f.val.val (sM x))
            (mfderiv (𝓡∂ 1) (𝓡∂ 3) f.val.val (sM x) (mfderiv (𝓡∂ 1) (𝓡∂ 1) sM x v)) := by
        change mfderiv (𝓡∂ 1) (𝓡∂ 3) (tN ∘ (f.val.val ∘ sM)) x v = _
        rw [h1, h2]
        rfl
      rw [h3]
      let G : M → EuclideanSpace ℝ (Fin 3) := fun y ↦
        mfderiv (𝓡∂ 3) (𝓡∂ 3) tN (f.val.val y)
          (mfderiv (𝓡∂ 1) (𝓡∂ 3) f.val.val y (mfderiv (𝓡∂ 1) (𝓡∂ 1) sM x v))
      exact congrArg G hsMx
    have hdtN_bd : (mfderiv (𝓡∂ 3) (𝓡∂ 3) tN (f.val.val x)).comp
        (mfderiv (𝓡 2) (𝓡∂ 3) (Subtype.val : ↥((𝓡∂ 3).boundary N) → N) ⟨f.val.val x, hfx⟩) =
        mfderiv (𝓡 2) (𝓡∂ 3) (Subtype.val : ↥((𝓡∂ 3).boundary N) → N) ⟨f.val.val x, hfx⟩ := by
      have hcomp := mfderiv_comp (⟨f.val.val x, hfx⟩ : ↥((𝓡∂ 3).boundary N))
        (tN.contMDiff.mdifferentiableAt (by simp))
        ((isSmoothEmbedding_subtypeVal_boundary (n := 2) (k := ∞)
            (M := N)).contMDiff.mdifferentiableAt (by simp))
      rw [← hcomp]
      have heq : (tN ∘ (Subtype.val : ↥((𝓡∂ 3).boundary N) → N)) = Subtype.val := funext htN
      rw [heq]
    have hsM_surj : Surjective (mfderiv (𝓡∂ 1) (𝓡∂ 1) sM x) :=
      (sM.isInvertible_mfderiv (by simp)).surjective
    have htN_surj : Surjective (mfderiv (𝓡∂ 3) (𝓡∂ 3) tN (f.val.val x)) :=
      (tN.isInvertible_mfderiv (by simp)).surjective
    have hspan := f.val.property.2.2 x hfx
    rw [eq_top_iff]
    intro v _
    obtain ⟨w, rfl⟩ := htN_surj v
    have hw : w ∈ (mfderiv (𝓡∂ 1) (𝓡∂ 3) f.val.val x).toLinearMap.range ⊔
        (mfderiv (𝓡 2) (𝓡∂ 3) (Subtype.val : ↥((𝓡∂ 3).boundary N) → N)
          ⟨f.val.val x, hfx⟩).toLinearMap.range := by
      rw [hspan]; trivial
    obtain ⟨w₁, ⟨a, rfl⟩, w₂, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨a', rfl⟩ := hsM_surj a
    rw [map_add]
    refine Submodule.add_mem_sup ?_ ?_
    · refine ⟨a', hdg_apply a'⟩
    · refine ⟨b, ?_⟩
      have hb' := DFunLike.congr_fun hdtN_bd b
      have hsub_eq : (⟨g x, hx⟩ : ↥((𝓡∂ 3).boundary N)) = ⟨f.val.val x, hfx⟩ :=
        Subtype.ext hgx
      rw [hsub_eq]
      exact hb'.symm
  exact ⟨⟨g, hg_emb, hg_bd, hg_trans⟩, hg_ends⟩

omit [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N] [SecondCountableTopology N] in
@[simp]
theorem coe_conjugateFixedEnds (ref : NeatCurve M N) (sM : M ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ M)
    (hsM : ∀ x : ↥((𝓡∂ 1).boundary M), sM x = x)
    (tN : N ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ N)
    (htN : ∀ y : ↥((𝓡∂ 3).boundary N), tN y = y)
    (f : ref.FixedEnds) :
    (conjugateFixedEnds ref sM hsM tN htN f).val.val =
      tN.toContMDiffMap.comp (f.val.val.comp sM.toContMDiffMap) := rfl

omit [SecondCountableTopology N] in
/-- **Part A (`B_{1/2} ≃ₕ B_δ`).** For every `0 < δ ≤ 1/2`, the inclusion `B_{1/2} ↪ B_δ` is a
homotopy equivalence. -/
theorem homotopyEquiv_collarFixedSet (ref : NeatCurve M N) (c : SmoothCollar 0 ∞ M)
    {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∃ e : ContinuousMap.HomotopyEquiv (collarFixedSet ref c (1 / 2)) (collarFixedSet ref c δ),
      ∀ f : collarFixedSet ref c (1 / 2), (e f : ref.FixedEnds) = (f : ref.FixedEnds) := by
  obtain ⟨cw, hcw⟩ := exists_adaptedTargetCollar ref c
  let sM (s : ℝ) := collarShrinkDiffeomorph c hδ hδ2 s
  let tN (s : ℝ) := (collarShrinkDiffeomorph cw hδ hδ2 s).symm
  let act (s : ℝ) (f : ref.FixedEnds) : ref.FixedEnds :=
    conjugateFixedEnds ref (sM s) (collarShrinkDiffeomorph_boundary c hδ hδ2 s)
      (tN s) (collarShrinkDiffeomorph_symm_boundary cw hδ hδ2 s) f
  have hact_cont : Continuous (fun p : ℝ × ref.FixedEnds ↦ act p.1 p.2) := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hsMc : Continuous (fun p : ℝ × ref.FixedEnds ↦ (sM p.1).toContMDiffMap) :=
      (continuous_collarShrinkDiffeomorph c hδ hδ2).comp continuous_fst
    have htNc : Continuous (fun p : ℝ × ref.FixedEnds ↦ (tN p.1).toContMDiffMap) :=
      (continuous_collarShrinkDiffeomorph_symm cw hδ hδ2).comp continuous_fst
    have hfc : Continuous (fun p : ℝ × ref.FixedEnds ↦ p.2.val.val) :=
      continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd)
    exact ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
      (htNc.prodMk (ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp (hfc.prodMk hsMc)))
  have hact_zero (f : ref.FixedEnds) : act 0 f = f := by
    apply Subtype.ext; apply Subtype.ext; apply ContMDiffMap.ext; intro y
    change (tN 0) (f.val.val (sM 0 y)) = f.val.val y
    rw [collarShrinkDiffeomorph_zero, collarShrinkDiffeomorph_symm_zero]
  have hact_pres {r : ℝ} (hr : r ≤ 3 / 4) (s : ℝ) {f : ref.FixedEnds}
      (hf : f ∈ collarFixedSet ref c r) : act s f ∈ collarFixedSet ref c r := by
    intro x t ht
    change (tN s) (f.val.val (sM s (c (x, t)))) = ref.val (c (x, t))
    have hα0 : 0 ≤ shrinkIso δ s (t.val.val 0) := shrinkIso_nonneg hδ hδ2 t.val.property
    have hα1 : shrinkIso δ s (t.val.val 0) < 1 :=
      shrinkIso_lt_one hδ hδ2 (mem_normalIioOpens.1 t.property)
    have hαle : shrinkIso δ s (t.val.val 0) ≤ r :=
      (shrinkIso_le_self hδ2 t.val.property).trans ht
    have hsM_eq : sM s (c (x, t)) = c (x, mkNormalIio (shrinkIso δ s (t.val.val 0)) hα1) := by
      rw [collarShrinkDiffeomorph_apply, liftCollarMap_apply_collar]
    rw [hsM_eq, hf x _ (by rw [mkNormalIio_coord hα0]; exact hαle),
      hcw x _ (by rw [mkNormalIio_coord hα0]; exact hαle.trans hr),
      collarShrinkDiffeomorph_symm_apply, liftCollarMap_apply_collar,
      hcw x t (ht.trans hr)]
    refine congrArg (fun u ↦ cw (⟨ref.val x, _⟩, u)) (mkNormalIio_eq_of_coord ?_)
    rw [mkNormalIio_coord hα0, shrinkIsoInv_shrinkIso]
  have hact_one {f : ref.FixedEnds} (hf : f ∈ collarFixedSet ref c δ) :
      act 1 f ∈ collarFixedSet ref c (1 / 2) := by
    intro x t ht
    change (tN 1) (f.val.val (sM 1 (c (x, t)))) = ref.val (c (x, t))
    have hα0 : 0 ≤ shrinkIso δ 1 (t.val.val 0) := shrinkIso_nonneg hδ hδ2 t.val.property
    have hα1 : shrinkIso δ 1 (t.val.val 0) < 1 :=
      shrinkIso_lt_one hδ hδ2 (mem_normalIioOpens.1 t.property)
    have hαle : shrinkIso δ 1 (t.val.val 0) ≤ δ := by
      rw [shrinkIso_one_left, shrinkMapOne_eq_two_mul_of_le ht]
      nlinarith
    have hsM_eq : sM 1 (c (x, t)) = c (x, mkNormalIio (shrinkIso δ 1 (t.val.val 0)) hα1) := by
      rw [collarShrinkDiffeomorph_apply, liftCollarMap_apply_collar]
    rw [hsM_eq, hf x _ (by rw [mkNormalIio_coord hα0]; exact hαle),
      hcw x _ (by rw [mkNormalIio_coord hα0]; linarith),
      collarShrinkDiffeomorph_symm_apply, liftCollarMap_apply_collar,
      hcw x t (by linarith)]
    refine congrArg (fun u ↦ cw (⟨ref.val x, _⟩, u)) (mkNormalIio_eq_of_coord ?_)
    rw [mkNormalIio_coord hα0, shrinkIsoInv_shrinkIso]
  let incl : C(collarFixedSet ref c (1 / 2), collarFixedSet ref c δ) :=
    ⟨fun f ↦ ⟨f.val, fun x t ht ↦ f.property x t (ht.trans hδ2)⟩,
      continuous_subtypeVal.subtype_mk _⟩
  let retr : C(collarFixedSet ref c δ, collarFixedSet ref c (1 / 2)) :=
    ⟨fun f ↦ ⟨act 1 f.val, hact_one f.property⟩,
      (hact_cont.comp (continuous_const.prodMk continuous_subtypeVal)).subtype_mk _⟩
  have hleft : (retr.comp incl).Homotopic (ContinuousMap.id _) :=
    ⟨{ toFun := fun p ↦ ⟨act (1 - (p.1 : ℝ)) p.2.val, hact_pres (by norm_num) _ p.2.property⟩
       continuous_toFun :=
         (hact_cont.comp ((continuous_const.sub
           (continuous_subtypeVal.comp continuous_fst)).prodMk
             (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
       map_zero_left := fun f ↦ Subtype.ext (by simp [retr, incl])
       map_one_left := fun f ↦ Subtype.ext (by simpa using hact_zero f.val) }⟩
  have hright : (incl.comp retr).Homotopic (ContinuousMap.id _) :=
    ⟨{ toFun := fun p ↦ ⟨act (1 - (p.1 : ℝ)) p.2.val, hact_pres (by linarith) _ p.2.property⟩
       continuous_toFun :=
         (hact_cont.comp ((continuous_const.sub
           (continuous_subtypeVal.comp continuous_fst)).prodMk
             (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
       map_zero_left := fun f ↦ Subtype.ext (by simp [retr, incl])
       map_one_left := fun f ↦ Subtype.ext (by simpa using hact_zero f.val) }⟩
  exact ⟨⟨incl, retr, hleft, hright⟩, fun _ ↦ rfl⟩

end AdaptedTargetCollar

/-! ### Section 3: Compact-family 1D depth normalization on `M` (Step B1) -/

section WeakWhitneyLocality

/-- Construct an element of `normalIioOpens r` from a real `t < r` (clamped at `0`). -/
def mkNormalIioR (r : ℝ) (hr : 0 < r) (t : ℝ) (htr : t < r) : normalIioOpens r :=
  ⟨normalRay t, by
    rw [mem_normalIioOpens, normalRay_coe_apply]
    exact max_lt htr hr⟩

@[simp]
theorem mkNormalIioR_coord {r t : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t) (htr : t < r) :
    (mkNormalIioR r hr t htr).val.val 0 = t := by
  simp [mkNormalIioR, normalRay_coe_apply_of_nonneg ht0]

theorem mkNormalIioR_eq_of_coord {r : ℝ} {hr : 0 < r} {t : normalIioOpens r} {u : ℝ}
    {hur : u < r} (h : u = t.val.val 0) : mkNormalIioR r hr u hur = t := by
  apply Subtype.ext
  change normalRay u = t.val
  rw [h]
  exact normalRay_normalCoord t.val

/-- Continuity of a family of `C^n` maps into a general manifold `N` can be checked on an open
cover of the source manifold `X`. -/
theorem continuous_manifoldWeakWhitney_of_forall_continuous_restrict
    {E H X F G Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
    [TopologicalSpace X] [ChartedSpace H X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] {JN : ModelWithCorners ℝ F G}
    [TopologicalSpace Y] [ChartedSpace G Y]
    {n : ℕ∞ω} [IsManifold IM n X] [IsManifold JN n Y]
    {ι : Type*} (U : ι → TopologicalSpace.Opens X) (hU : ∀ x : X, ∃ i, x ∈ U i)
    {P : Type*} [TopologicalSpace P] {g : P → C^n⟮IM, X; JN, Y⟯}
    (hg : ∀ i, Continuous (fun p ↦ (g p).restrict (U i))) : Continuous g := by
  refine continuous_iff_continuousAt.2 fun p₀ ↦ ?_
  refine ContMDiffMap.tendsto_manifoldWeakWhitney_iff.2 fun x y m hm K hK V hV h₀ ↦ ?_
  simp_rw [ContMDiffMap.mem_chartJetSet]
  refine hK.eventually_forall_of_forall_eventually fun w hw ↦ ?_
  set q : X := (extChartAt IM x).symm w
  obtain ⟨i, hi⟩ := hU q
  set q' : U i := ⟨q, hi⟩
  have h0w := (ContMDiffMap.mem_chartJetSet.1 h₀) w hw
  have hgp₀_src : (g p₀).restrict (U i) ((extChartAt IM q').symm (extChartAt IM q' q')) ∈
      (extChartAt JN y).source := by
    rw [(extChartAt IM q').left_inv (mem_extChartAt_source q'), ContMDiffMap.restrict_apply]
    exact h0w.1
  let τ : E → E := extChartAt IM (q' : X) ∘ (extChartAt IM x).symm
  have hτw : τ w = extChartAt IM q' q' := by
    change extChartAt IM q ((extChartAt IM x).symm w) = extChartAt IM q' q'
    rw [(U i).extChartAt_apply q' q']
  have hq'_src : q ∈ (extChartAt IM q).source := mem_extChartAt_source q
  have hτ_cont : ContinuousWithinAt τ (extChartAt IM x).target (w : E) := by
    change ContinuousWithinAt ((extChartAt IM q) ∘ (extChartAt IM x).symm)
      (extChartAt IM x).target (w : E)
    exact (continuousAt_extChartAt q).comp_continuousWithinAt
      (f := (extChartAt IM x).symm) (continuousOn_extChartAt_symm x (w : E) w.property)
  have hτ_tend : Tendsto (fun z : E ↦ τ z) (𝓝[(extChartAt IM x).target] (w : E))
      (𝓝[(extChartAt IM q').target] (extChartAt IM q' q')) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hτw ▸ hτ_cont, ?_⟩
    have hmemU : (extChartAt IM x).symm ⁻¹' ((U i : Set X) ∩ (extChartAt IM q).source) ∈
        𝓝[(extChartAt IM x).target] (w : E) :=
      (continuousOn_extChartAt_symm x (w : E) w.property).preimage_mem_nhdsWithin
        (((U i).isOpen.inter (isOpen_extChartAt_source q)).mem_nhds ⟨hi, hq'_src⟩)
    filter_upwards [hmemU] with z hz
    rw [(U i).extChartAt_target_eq q']
    refine ⟨(extChartAt IM q).map_source hz.2, ?_⟩
    change (extChartAt IM q).symm (extChartAt IM q ((extChartAt IM x).symm z)) ∈ (U i : Set X)
    rw [(extChartAt IM q).left_inv hz.2]
    exact hz.1
  have hrest_tend : Tendsto (fun z : P × E ↦ ((g z.1).restrict (U i), τ z.2))
      (𝓝 p₀ ×ˢ 𝓝[(extChartAt IM x).target] (w : E))
      (𝓝 ((g p₀).restrict (U i)) ×ˢ 𝓝[(extChartAt IM q').target] (extChartAt IM q' q')) :=
    (((hg i).continuousAt (x := p₀)).tendsto.comp tendsto_fst).prodMk
      (hτ_tend.comp tendsto_snd)
  have hsrc_ev : ∀ᶠ z : P × E in 𝓝 p₀ ×ˢ 𝓝[(extChartAt IM x).target] (w : E),
      (g z.1).restrict (U i) ((extChartAt IM q').symm (τ z.2)) ∈ (extChartAt JN y).source :=
    hrest_tend.eventually
      (ContMDiffMap.eventually_mem_extChartAt_source (mem_extChartAt_target q') hgp₀_src)
  have hjg (k : ℕ) (hk : k ≤ m) :=
    (ContMDiffMap.tendsto_iteratedFDerivWithin_extChartAt (mem_extChartAt_target q') hgp₀_src
      ((Nat.cast_le.2 hk).trans hm)).comp hrest_tend
  have hjp (k : ℕ) (hk : k ≤ m) : Tendsto (fun z : P × E ↦
      ftaylorSeriesWithin ℝ τ (extChartAt IM x).target z.2 k)
      (𝓝 p₀ ×ˢ 𝓝[(extChartAt IM x).target] (w : E))
      (𝓝 (ftaylorSeriesWithin ℝ τ (extChartAt IM x).target (w : E) k)) :=
    (TauCeti.continuousWithinAt_ftaylorSeriesWithin_extChartAt_comp_symm x q w.property
      hq'_src ((Nat.cast_le.2 hk).trans hm)).tendsto.comp tendsto_snd
  have hmemU : ∀ᶠ z : P × E in 𝓝 p₀ ×ˢ 𝓝[(extChartAt IM x).target] (w : E),
      (extChartAt IM x).symm z.2 ∈ (U i : Set X) ∩ (extChartAt IM q).source :=
    tendsto_snd.eventually
      ((continuousOn_extChartAt_symm x (w : E) w.property).preimage_mem_nhdsWithin
        (((U i).isOpen.inter (isOpen_extChartAt_source q)).mem_nhds ⟨hi, hq'_src⟩))
  have hcomp_eq : ∀ᶠ z : P × E in 𝓝 p₀ ×ˢ 𝓝[(extChartAt IM x).target] (w : E),
      (g z.1) ((extChartAt IM x).symm z.2) ∈ (extChartAt JN y).source ∧
      (ftaylorSeriesWithin ℝ (extChartAt JN y ∘ (g z.1).restrict (U i) ∘ (extChartAt IM q').symm)
          (extChartAt IM q').target (τ z.2)).taylorComp
        (ftaylorSeriesWithin ℝ τ (extChartAt IM x).target z.2) m =
        iteratedFDerivWithin ℝ m (extChartAt JN y ∘ g z.1 ∘ (extChartAt IM x).symm)
          (extChartAt IM x).target z.2 := by
    filter_upwards [hmemU, hsrc_ev, tendsto_snd.eventually self_mem_nhdsWithin] with z hz hsrc hzw
    have hτmem : τ z.2 ∈ (extChartAt IM q').target := by
      rw [(U i).extChartAt_target_eq q']
      refine ⟨(extChartAt IM q).map_source hz.2, ?_⟩
      change (extChartAt IM q).symm (extChartAt IM q ((extChartAt IM x).symm z.2)) ∈ (U i : Set X)
      rw [(extChartAt IM q).left_inv hz.2]
      exact hz.1
    have hpt : ((extChartAt IM q').symm (τ z.2) : X) = (extChartAt IM x).symm z.2 := by
      rw [(U i).coe_extChartAt_symm_apply q' hτmem]
      exact (extChartAt IM q).left_inv hz.2
    have hsrc' : g z.1 ((extChartAt IM x).symm z.2) ∈ (extChartAt JN y).source := by
      simpa only [ContMDiffMap.restrict_apply, hpt] using hsrc
    refine ⟨hsrc', ?_⟩
    have h1 := ContMDiffMap.iteratedFDerivWithin_extChartAt_comp (g z.1)
      (ContMDiffMap.id : C^n⟮IM, X; IM, X⟯) (x := x) (y := q) (z := y)
      hzw hz.2 hsrc' hm
    have h2 : ftaylorSeriesWithin ℝ
        (extChartAt JN y ∘ (g z.1).restrict (U i) ∘ (extChartAt IM q').symm)
        (extChartAt IM q').target (τ z.2) =
        ftaylorSeriesWithin ℝ (extChartAt JN y ∘ g z.1 ∘ (extChartAt IM q).symm)
          (extChartAt IM q).target (τ z.2) := by
      have hfn : extChartAt JN y ∘ (g z.1).restrict (U i) ∘ (extChartAt IM q').symm =
          ((extChartAt JN y ∘ g z.1) ∘ Subtype.val) ∘ (extChartAt IM q').symm :=
        funext fun _ ↦ by simp
      rw [hfn]
      exact ContMDiffMap.ftaylorSeriesWithin_restrict_extChartAt
        (extChartAt JN y ∘ g z.1) (U i) q' hτmem
    rw [h2]
    exact h1.symm
  have htay := Filter.Tendsto.taylorComp hjg (fun k _ hk ↦ hjp k hk)
  change Tendsto (fun z : P × E ↦
      (ftaylorSeriesWithin ℝ (extChartAt JN y ∘ (g z.1).restrict (U i) ∘ (extChartAt IM q').symm)
        (extChartAt IM q').target (τ z.2)).taylorComp
      (ftaylorSeriesWithin ℝ τ (extChartAt IM x).target z.2) m)
    (𝓝 p₀ ×ˢ 𝓝[(extChartAt IM x).target] (w : E))
    (𝓝 ((ftaylorSeriesWithin ℝ
      (extChartAt JN y ∘ (g p₀).restrict (U i) ∘ (extChartAt IM q').symm)
      (extChartAt IM q').target (extChartAt IM q' q')).taylorComp
      (ftaylorSeriesWithin ℝ τ (extChartAt IM x).target w) m)) at htay
  have hval0 : (ftaylorSeriesWithin ℝ
      (extChartAt JN y ∘ (g p₀).restrict (U i) ∘ (extChartAt IM q').symm)
      (extChartAt IM q').target (extChartAt IM q' q')).taylorComp
      (ftaylorSeriesWithin ℝ τ (extChartAt IM x).target w) m =
      iteratedFDerivWithin ℝ m (extChartAt JN y ∘ g p₀ ∘ (extChartAt IM x).symm)
        (extChartAt IM x).target w := by
    have h1 := ContMDiffMap.iteratedFDerivWithin_extChartAt_comp (g p₀)
      (ContMDiffMap.id : C^n⟮IM, X; IM, X⟯) (x := x) (y := q) (z := y)
      w.property hq'_src h0w.1 hm
    have h2 : ftaylorSeriesWithin ℝ
        (extChartAt JN y ∘ (g p₀).restrict (U i) ∘ (extChartAt IM q').symm)
        (extChartAt IM q').target (extChartAt IM q' q') =
        ftaylorSeriesWithin ℝ (extChartAt JN y ∘ g p₀ ∘ (extChartAt IM q).symm)
          (extChartAt IM q).target (extChartAt IM q' q') := by
      have hfn : extChartAt JN y ∘ (g p₀).restrict (U i) ∘ (extChartAt IM q').symm =
          ((extChartAt JN y ∘ g p₀) ∘ Subtype.val) ∘ (extChartAt IM q').symm :=
        funext fun _ ↦ by simp
      rw [hfn]
      exact ContMDiffMap.ftaylorSeriesWithin_restrict_extChartAt
        (extChartAt JN y ∘ g p₀) (U i) q' (mem_extChartAt_target q')
    rw [h2, ← hτw]
    exact h1.symm
  rw [hval0] at htay
  have hV_ev : ∀ᶠ z : P × E in 𝓝 p₀ ×ˢ 𝓝[(extChartAt IM x).target] (w : E),
      g z.1 ((extChartAt IM x).symm z.2) ∈ (extChartAt JN y).source ∧
      iteratedFDerivWithin ℝ m (extChartAt JN y ∘ g z.1 ∘ (extChartAt IM x).symm)
        (extChartAt IM x).target z.2 ∈ V := by
    filter_upwards [hcomp_eq, htay.eventually (hV.mem_nhds h0w.2)] with z hz1 hz2
    exact ⟨hz1.1, hz1.2 ▸ hz2⟩
  rw [nhds_prod_eq]
  have hpull := (tendsto_id.prodMap (map_nhds_subtypeVal w).le).eventually hV_ev
  simpa only [Prod.map_fst, Prod.map_snd, id_eq] using hpull

/-- Lifting a continuous family of `C^m` real functions taking values in `[0, r)` to a continuous
family of `C^m` maps into `normalIioOpens r`. -/
theorem continuous_mkNormalIioR_manifoldWeakWhitney
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
    [TopologicalSpace X] [ChartedSpace H X]
    {n : ℕ∞ω} [IsManifold IM n X]
    {r : ℝ} (hr : 0 < r) {P : Type*} [TopologicalSpace P]
    {f : P → C^n⟮IM, X; 𝓘(ℝ), ℝ⟯} (hf : Continuous f)
    (hf0 : ∀ p x, 0 ≤ f p x) (hfr : ∀ p x, f p x < r) :
    ∃ g : P → C^n⟮IM, X; 𝓡∂ 1, normalIioOpens r⟯,
      Continuous g ∧ ∀ p x, g p x = mkNormalIioR r hr (f p x) (hfr p x) := by
  let toE1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ).symm.toContinuousLinearMap
  have hsmooth (p : P) : ContMDiff IM (𝓡∂ 1) n
      (fun x : X ↦ mkNormalIioR r hr (f p x) (hfr p x)) := by
    intro x₀
    refine (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
      (U := normalIioOpens r) _ univ x₀).mp ?_
    change ContMDiffAt IM (𝓡∂ 1) n (fun x : X ↦ normalRay (f p x)) x₀
    have hsingle : ContMDiff IM 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) n (fun x ↦ toE1 (f p x)) :=
      toE1.contMDiff.comp (f p).contMDiff
    rw [contMDiffAt_iff]
    refine ⟨(continuous_normalRay.comp (f p).contMDiff.continuous).continuousAt, ?_⟩
    have hch := (contMDiffAt_iff.1 (hsingle x₀)).2
    refine hch.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [extChartAt_target_mem_nhdsWithin x₀] with z _
      ext i; fin_cases i
      change (normalRay (f p ((extChartAt IM x₀).symm z))).val 0 =
        toE1 (f p ((extChartAt IM x₀).symm z)) 0
      simp [toE1, normalRay_coe_apply_of_nonneg (hf0 p _)]
    · ext i; fin_cases i
      change (normalRay (f p ((extChartAt IM x₀).symm (extChartAt IM x₀ x₀)))).val 0 =
        toE1 (f p ((extChartAt IM x₀).symm (extChartAt IM x₀ x₀))) 0
      simp [toE1, normalRay_coe_apply_of_nonneg (hf0 p _)]
  let g : P → C^n⟮IM, X; 𝓡∂ 1, normalIioOpens r⟯ :=
    fun p ↦ ⟨fun x ↦ mkNormalIioR r hr (f p x) (hfr p x), hsmooth p⟩
  refine ⟨g, ?_, fun _ _ ↦ rfl⟩
  refine ContMDiffMap.continuous_manifoldWeakWhitney_iff.2 fun x y m hm K hK V hV ↦ ?_
  have hmem_iff (p : P) : g p ∈ ContMDiffMap.chartJetSet x y m K V ↔
      MapsTo (ContMDiffMap.chartIteratedFDeriv (f p) x m hm) K
        ((toE1.compContinuousMultilinearMap :
          (E [×m]→L[ℝ] ℝ) → E [×m]→L[ℝ] EuclideanSpace ℝ (Fin 1)) ⁻¹' V) := by
    have hchart : extChartAt (𝓡∂ 1) y ∘ g p ∘ (extChartAt IM x).symm =
        toE1 ∘ (f p ∘ (extChartAt IM x).symm) := by
      funext z
      ext i; fin_cases i
      change (extChartAt (𝓡∂ 1) y
          (mkNormalIioR r hr (f p ((extChartAt IM x).symm z)) (hfr p _))) 0 =
        toE1 (f p ((extChartAt IM x).symm z)) 0
      rw [TopologicalSpace.Opens.extChartAt_apply]
      simp [toE1, extChartAt, mkNormalIioR, normalRay_coe_apply_of_nonneg (hf0 p _)]
    have hfc : ContDiffOn ℝ n (f p ∘ (extChartAt IM x).symm) (extChartAt IM x).target :=
      ((f p).contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn
    simp only [ContMDiffMap.mem_chartJetSet, MapsTo, mem_preimage]
    refine forall_congr' fun z ↦ imp_congr_right fun _ ↦ ?_
    have hsrc : g p ((extChartAt IM x).symm z) ∈ (extChartAt (𝓡∂ 1) y).source := by
      rw [TopologicalSpace.Opens.mem_extChartAt_source_iff]
      simp [extChartAt]
    simp only [hsrc, true_and]
    rw [hchart, toE1.iteratedFDerivWithin_comp_left (hfc z z.property)
      (uniqueDiffOn_extChartAt_target x) z.property hm,
      ContMDiffMap.chartIteratedFDeriv_self_target_apply]
  have hpre : g ⁻¹' ContMDiffMap.chartJetSet x y m K V =
      (fun p ↦ ContMDiffMap.chartIteratedFDeriv (f p) x m hm) ⁻¹'
        {φ | MapsTo φ K ((toE1.compContinuousMultilinearMap :
          (E [×m]→L[ℝ] ℝ) → E [×m]→L[ℝ] EuclideanSpace ℝ (Fin 1)) ⁻¹' V)} := by
    ext p
    exact hmem_iff p
  rw [hpre]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo hK
    (hV.preimage
      (ContinuousLinearMap.compContinuousMultilinearMapL ℝ _ _ _ toE1).continuous)).preimage
    ((ContMDiffMap.continuous_chartIteratedFDeriv x m hm).comp hf)

end WeakWhitneyLocality

section HalfIntervalCalculus

/-- Equivalence between `ℝ` and `EuclideanSpace ℝ (Fin 1)`. -/
def coordToE1 : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 1 ↦ ℝ).symm

@[simp]
theorem coordToE1_apply (t : ℝ) : (coordToE1 t : EuclideanSpace ℝ (Fin 1)) 0 = t := rfl

@[simp]
theorem coordToE1_symm_apply (v : EuclideanSpace ℝ (Fin 1)) : coordToE1.symm v = v 0 := rfl

theorem coe_modelWithCornersHalfSpace_symm_apply {v : EuclideanSpace ℝ (Fin 1)} (hv : 0 ≤ v 0) :
    ((𝓡∂ 1).symm v).val 0 = v 0 := by
  have hmem : v ∈ range (𝓡∂ 1) := by
    rw [range_modelWithCornersEuclideanHalfSpace]; exact hv
  have h := (𝓡∂ 1).right_inv hmem
  exact congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) h

/-- The target of any chart of `normalIioOpens r` is `{v | 0 ≤ v 0 ∧ v 0 < r}`. -/
theorem extChartAt_normalIioOpens_target {r : ℝ} (t₀ : normalIioOpens r) :
    (extChartAt (𝓡∂ 1) t₀).target = {v : EuclideanSpace ℝ (Fin 1) | 0 ≤ v 0 ∧ v 0 < r} := by
  rw [(normalIioOpens r).extChartAt_target_eq t₀]
  ext v
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have hv0 : 0 ≤ v 0 := by
      simpa [extChartAt, range_modelWithCornersEuclideanHalfSpace] using h1
    have hvr : v 0 < r := by
      have h2' : ((𝓡∂ 1).symm v).val 0 < r := by simpa [extChartAt, mem_normalIioOpens] using h2
      rwa [coe_modelWithCornersHalfSpace_symm_apply hv0] at h2'
    exact ⟨hv0, hvr⟩
  · rintro ⟨hv0, hvr⟩
    refine ⟨?_, ?_⟩
    · simpa [extChartAt, range_modelWithCornersEuclideanHalfSpace] using hv0
    · simpa [extChartAt, mem_normalIioOpens, coe_modelWithCornersHalfSpace_symm_apply hv0] using hvr

/-- Reading a map `f : normalIioOpens r → ℝ` as a real function on `ℝ` via `mkNormalIioR`. -/
def realOfNormalIio {r : ℝ} (hr : 0 < r) (f : normalIioOpens r → ℝ) (t : ℝ) : ℝ :=
  if ht : t < r then f (mkNormalIioR r hr t ht) else 0

theorem realOfNormalIio_eq_comp_extChartAt_symm {r : ℝ} (hr : 0 < r)
    (f : normalIioOpens r → ℝ) (t₀ : normalIioOpens r) {u : ℝ} (hu : u ∈ Ico 0 r) :
    realOfNormalIio hr f u = f ((extChartAt (𝓡∂ 1) t₀).symm (coordToE1 u)) := by
  simp only [realOfNormalIio, hu.2, ↓reduceDIte]
  congr 1
  apply Subtype.ext
  have hmem : coordToE1 u ∈ (extChartAt (𝓡∂ 1) t₀).target := by
    rw [extChartAt_normalIioOpens_target]; exact ⟨hu.1, hu.2⟩
  rw [(normalIioOpens r).coe_extChartAt_symm_apply t₀ hmem]
  apply Subtype.ext; ext i; fin_cases i
  have hsymm := coe_modelWithCornersHalfSpace_symm_apply (v := coordToE1 u) hu.1
  simp [mkNormalIioR, extChartAt, normalRay_coe_apply_of_nonneg hu.1, hsymm]

/-- Taking the 1D derivative `f'` of a `C^∞` function on `normalIioOpens r` produces a `C^∞`
function on `normalIioOpens r`. -/
theorem exists_deriv_normalIio_infty {r : ℝ} (hr : 0 < r)
    (f : C^∞⟮𝓡∂ 1, normalIioOpens r; 𝓘(ℝ), ℝ⟯) :
    ∃ g : C^∞⟮𝓡∂ 1, normalIioOpens r; 𝓘(ℝ), ℝ⟯,
      ∀ t : normalIioOpens r,
        HasDerivWithinAt (realOfNormalIio hr f) (g t) (Ico 0 r) (t.val.val 0) := by
  let t₀ : normalIioOpens r := normalIioOpensZero hr
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := f ∘ (extChartAt (𝓡∂ 1) t₀).symm
  have hFc : ContDiffOn ℝ ∞ F (extChartAt (𝓡∂ 1) t₀).target :=
    (f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm t₀)).contDiffOn
  let df : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦
    fderivWithin ℝ F (extChartAt (𝓡∂ 1) t₀).target v (coordToE1 1)
  have hdf : ContDiffOn ℝ ∞ df (extChartAt (𝓡∂ 1) t₀).target := by
    have h1 : ContDiffOn ℝ ∞ (fderivWithin ℝ F (extChartAt (𝓡∂ 1) t₀).target)
        (extChartAt (𝓡∂ 1) t₀).target :=
      hFc.fderivWithin (uniqueDiffOn_extChartAt_target t₀) (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ (coordToE1 1)).contDiff.comp_contDiffOn h1
  have hg_smooth : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞
      (fun t : normalIioOpens r ↦ df (extChartAt (𝓡∂ 1) t₀ t)) := by
    intro t
    have hsrc : t ∈ (chartAt (EuclideanHalfSpace 1) t₀).source := by
      rw [← extChartAt_source (𝓡∂ 1), TopologicalSpace.Opens.mem_extChartAt_source_iff]
      simp [extChartAt]
    have h1 := hdf.contMDiffOn.comp (contMDiffOn_extChartAt (x := t₀))
      (fun u hu ↦ (extChartAt (𝓡∂ 1) t₀).map_source (by rwa [extChartAt_source]))
    exact (h1 t hsrc).contMDiffAt (((chartAt (EuclideanHalfSpace 1) t₀).open_source).mem_nhds hsrc)
  let g : C^∞⟮𝓡∂ 1, normalIioOpens r; 𝓘(ℝ), ℝ⟯ :=
    ⟨fun t ↦ df (extChartAt (𝓡∂ 1) t₀ t), hg_smooth⟩
  refine ⟨g, fun t ↦ ?_⟩
  have htI : t.val.val 0 ∈ Ico 0 r := ⟨t.val.property, mem_normalIioOpens.1 t.property⟩
  have htT : coordToE1 (t.val.val 0) ∈ (extChartAt (𝓡∂ 1) t₀).target := by
    rw [extChartAt_normalIioOpens_target]; exact ⟨htI.1, htI.2⟩
  have hFdiff : HasFDerivWithinAt F
      (fderivWithin ℝ F (extChartAt (𝓡∂ 1) t₀).target (coordToE1 (t.val.val 0)))
      (extChartAt (𝓡∂ 1) t₀).target (coordToE1 (t.val.val 0)) :=
    (hFc.differentiableOn (by simp) _ htT).hasFDerivWithinAt
  have hcomp := hFdiff.comp (t.val.val 0) coordToE1.toContinuousLinearMap.hasFDerivWithinAt
    (fun u (hu : u ∈ Ico 0 r) ↦ by rw [extChartAt_normalIioOpens_target]; exact ⟨hu.1, hu.2⟩)
  have hderiv : HasDerivWithinAt (F ∘ coordToE1) (df (coordToE1 (t.val.val 0))) (Ico 0 r)
      (t.val.val 0) := by
    simpa [df, ContinuousLinearMap.comp_apply] using hcomp.hasDerivWithinAt
  have hcoord_eq : extChartAt (𝓡∂ 1) t₀ t = coordToE1 (t.val.val 0) := by
    ext i; fin_cases i
    rw [TopologicalSpace.Opens.extChartAt_apply]
    simp [extChartAt]
  change HasDerivWithinAt (realOfNormalIio hr f) (df (extChartAt (𝓡∂ 1) t₀ t)) (Ico 0 r)
    (t.val.val 0)
  rw [hcoord_eq]
  refine hderiv.congr (fun u hu ↦ ?_) ?_
  · exact realOfNormalIio_eq_comp_extChartAt_symm hr f t₀ hu
  · exact realOfNormalIio_eq_comp_extChartAt_symm hr f t₀ htI

/-- The derivative `f ↦ f'` on `normalIioOpens r` is continuous in the weak Whitney topology
from `C^(m+1)` to `C^m`. -/
theorem continuous_deriv_normalIio {r : ℝ} (hr : 0 < r) {m : ℕ}
    {P : Type*} [TopologicalSpace P]
    {f : P → C^((m + 1 : ℕ) : ℕ∞ω)⟮𝓡∂ 1, normalIioOpens r; 𝓘(ℝ), ℝ⟯} (hf : Continuous f)
    {g : P → C^(m : ℕ∞ω)⟮𝓡∂ 1, normalIioOpens r; 𝓘(ℝ), ℝ⟯}
    (hg : ∀ p (t : normalIioOpens r),
      HasDerivWithinAt (realOfNormalIio hr (f p)) (g p t) (Ico 0 r) (t.val.val 0)) :
    Continuous g := by
  rw [ContMDiffMap.continuous_manifoldWeakWhitney_iff_chartIteratedFDeriv]
  intro x k hk
  have hk_le : k ≤ m := by exact_mod_cast hk
  have hfk := (ContMDiffMap.continuous_chartIteratedFDeriv x (k + 1)
    (by exact_mod_cast Nat.succ_le_succ hk_le)).comp hf
  let evalRight : (EuclideanSpace ℝ (Fin 1) [×(k + 1)]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin 1) [×k]→L[ℝ] ℝ) :=
    (ContinuousLinearMap.compContinuousMultilinearMapL ℝ _ _ _
      (ContinuousLinearMap.apply ℝ ℝ (coordToE1 1))).comp
      (continuousMultilinearCurryRightEquiv' ℝ k (EuclideanSpace ℝ (Fin 1)) ℝ).toContinuousLinearMap
  have heq : (fun p ↦ ContMDiffMap.chartIteratedFDeriv (g p) x k hk) =
      fun p ↦ (ContinuousMap.mk evalRight evalRight.continuous).comp
        (ContMDiffMap.chartIteratedFDeriv (f p) x (k + 1)
          (by exact_mod_cast Nat.succ_le_succ hk_le)) := by
    funext p
    apply ContinuousMap.ext
    intro z
    rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, ContMDiffMap.chartIteratedFDeriv_self_target_apply]
    let T := (extChartAt (𝓡∂ 1) x).target
    have hT : UniqueDiffOn ℝ T := uniqueDiffOn_extChartAt_target x
    have hT_eq : T = {v : EuclideanSpace ℝ (Fin 1) | 0 ≤ v 0 ∧ v 0 < r} :=
      extChartAt_normalIioOpens_target x
    have hfg_eq : EqOn (g p ∘ (extChartAt (𝓡∂ 1) x).symm)
        (fun v ↦ fderivWithin ℝ (f p ∘ (extChartAt (𝓡∂ 1) x).symm) T v (coordToE1 1)) T := by
      intro v hv
      have hvI : v 0 ∈ Ico 0 r := by rwa [hT_eq] at hv
      set t : normalIioOpens r := (extChartAt (𝓡∂ 1) x).symm v
      have ht_coord : t.val.val 0 = v 0 := by
        have h1 := (normalIioOpens r).coe_extChartAt_symm_apply x hv
        have h2 := congrArg (fun u : EuclideanHalfSpace 1 ↦ u.val 0) h1
        have h3 := coe_modelWithCornersHalfSpace_symm_apply hvI.1
        simpa [t, extChartAt, h3] using h2
      have hFc : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) (f p ∘ (extChartAt (𝓡∂ 1) x).symm) T :=
        ((f p).contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn
      have hne : ((m + 1 : ℕ) : ℕ∞ω) ≠ 0 := by norm_cast
      have hFdiff : HasFDerivWithinAt (f p ∘ (extChartAt (𝓡∂ 1) x).symm)
          (fderivWithin ℝ (f p ∘ (extChartAt (𝓡∂ 1) x).symm) T v) T v :=
        (hFc.differentiableOn hne v hv).hasFDerivWithinAt
      have hv_eq : coordToE1 (v 0) = v := by ext i; fin_cases i; simp
      have hcomp := (hv_eq ▸ hFdiff).comp (v 0) coordToE1.toContinuousLinearMap.hasFDerivWithinAt
        (fun u (hu : u ∈ Ico 0 r) ↦ by rw [hT_eq]; exact ⟨hu.1, hu.2⟩)
      have hderiv0 : HasDerivWithinAt ((f p ∘ (extChartAt (𝓡∂ 1) x).symm) ∘ coordToE1)
          (fderivWithin ℝ (f p ∘ (extChartAt (𝓡∂ 1) x).symm) T v (coordToE1 1))
          (Ico 0 r) (v 0) := by
        simpa [ContinuousLinearMap.comp_apply, hv_eq] using hcomp.hasDerivWithinAt
      have hderiv1 : HasDerivWithinAt (realOfNormalIio hr (f p))
          (fderivWithin ℝ (f p ∘ (extChartAt (𝓡∂ 1) x).symm) T v (coordToE1 1))
          (Ico 0 r) (v 0) :=
        hderiv0.congr (fun u hu ↦ realOfNormalIio_eq_comp_extChartAt_symm hr (f p) x hu)
          (realOfNormalIio_eq_comp_extChartAt_symm hr (f p) x hvI)
      have hderiv2 : HasDerivWithinAt (realOfNormalIio hr (f p)) (g p t) (Ico 0 r) (v 0) :=
        ht_coord ▸ hg p t
      have huI := uniqueDiffOn_Ico 0 r (v 0) hvI
      exact (hderiv2.derivWithin huI).symm.trans (hderiv1.derivWithin huI)
    change iteratedFDerivWithin ℝ k (g p ∘ (extChartAt (𝓡∂ 1) x).symm) T z =
      evalRight (iteratedFDerivWithin ℝ (k + 1) (f p ∘ (extChartAt (𝓡∂ 1) x).symm) T z)
    rw [iteratedFDerivWithin_congr hfg_eq z.property]
    have hFc : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) (f p ∘ (extChartAt (𝓡∂ 1) x).symm) T :=
      (((f p).contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn).of_le
        (by exact_mod_cast Nat.succ_le_succ hk_le)
    have h1 : ContDiffOn ℝ (k : ℕ∞ω) (fderivWithin ℝ (f p ∘ (extChartAt (𝓡∂ 1) x).symm) T) T :=
      hFc.fderivWithin hT (by simp)
    have hcomp_left := (ContinuousLinearMap.apply ℝ ℝ (coordToE1 1)).iteratedFDerivWithin_comp_left
      (h1 z z.property) hT z.property le_rfl
    ext v
    have happly : evalRight (iteratedFDerivWithin ℝ (k + 1)
        (f p ∘ (extChartAt (𝓡∂ 1) x).symm) T z) v =
        iteratedFDerivWithin ℝ (k + 1) (f p ∘ (extChartAt (𝓡∂ 1) x).symm) T z
          (Fin.snoc v (coordToE1 1)) := rfl
    rw [happly, iteratedFDerivWithin_succ_apply_right hT z.property, Fin.init_snoc, Fin.snoc_last]
    have hcomp_v := congrArg (fun M ↦ M v) hcomp_left
    exact hcomp_v
  rw [heq]
  exact (ContinuousMap.continuous_postcomp ⟨evalRight, evalRight.continuous⟩).comp hfk

/-- Conversely, if `u : P → C^(m+1)⟮𝓡∂ 1, normalIioOpens r; 𝓘(ℝ), ℝ⟯` is jointly continuous on
`P × normalIioOpens r` and its derivative `v : P → C^m⟮...⟯` is continuous, then `u` is continuous
in `C^(m+1)`. -/
theorem continuous_succ_of_continuous_deriv_normalIio {r : ℝ} (hr : 0 < r) {m : ℕ}
    {P : Type*} [TopologicalSpace P]
    {u : P → C^((m + 1 : ℕ) : ℕ∞ω)⟮𝓡∂ 1, normalIioOpens r; 𝓘(ℝ), ℝ⟯}
    (hu0 : Continuous (fun q : P × normalIioOpens r ↦ u q.1 q.2))
    {v : P → C^(m : ℕ∞ω)⟮𝓡∂ 1, normalIioOpens r; 𝓘(ℝ), ℝ⟯} (hv : Continuous v)
    (huv : ∀ p (t : normalIioOpens r),
      HasDerivWithinAt (realOfNormalIio hr (u p)) (v p t) (Ico 0 r) (t.val.val 0)) :
    Continuous u := by
  rw [ContMDiffMap.continuous_manifoldWeakWhitney_iff_chartIteratedFDeriv]
  intro x k hk
  have hk_le : k ≤ m + 1 := by exact_mod_cast hk
  cases k with
  | zero =>
    let toF0 : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 1) [×0]→L[ℝ] ℝ) :=
      (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin 1)) ℝ).symm.toContinuousLinearMap
    have hcont : Continuous (fun q : P × (extChartAt (𝓡∂ 1) x).target ↦
        ContMDiffMap.chartIteratedFDeriv (u q.1) x 0 (by simp) q.2) := by
      have heq : (fun q : P × (extChartAt (𝓡∂ 1) x).target ↦
          ContMDiffMap.chartIteratedFDeriv (u q.1) x 0 (by simp) q.2) =
          fun q ↦ toF0 (u q.1 ((extChartAt (𝓡∂ 1) x).symm q.2)) := by
        funext q
        ext w
        rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply]
        simp [toF0]
      rw [heq]
      exact toF0.continuous.comp (hu0.comp (continuous_fst.prodMk
        (((continuousOn_extChartAt_symm x).domRestrict).comp continuous_snd)))
    exact ContinuousMap.continuous_of_continuous_uncurry _ hcont
  | succ j =>
    have hj_le : j ≤ m := Nat.le_of_succ_le_succ hk_le
    have hvj := (ContMDiffMap.continuous_chartIteratedFDeriv x j (by exact_mod_cast hj_le)).comp hv
    let toDual : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
      ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.proj (0 : Fin 1))
    let liftRight : (EuclideanSpace ℝ (Fin 1) [×j]→L[ℝ] ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin 1) [×(j + 1)]→L[ℝ] ℝ) :=
      (continuousMultilinearCurryRightEquiv' ℝ j
          (EuclideanSpace ℝ (Fin 1)) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.compContinuousMultilinearMapL ℝ _ _ _ toDual)
    have heq : (fun p ↦ ContMDiffMap.chartIteratedFDeriv (u p) x (j + 1) hk) =
        fun p ↦ (ContinuousMap.mk liftRight liftRight.continuous).comp
          (ContMDiffMap.chartIteratedFDeriv (v p) x j (by exact_mod_cast hj_le)) := by
      funext p
      apply ContinuousMap.ext
      intro z
      rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, ContMDiffMap.chartIteratedFDeriv_self_target_apply]
      let T := (extChartAt (𝓡∂ 1) x).target
      have hT : UniqueDiffOn ℝ T := uniqueDiffOn_extChartAt_target x
      have hT_eq : T = {w : EuclideanSpace ℝ (Fin 1) | 0 ≤ w 0 ∧ w 0 < r} :=
        extChartAt_normalIioOpens_target x
      have huv_eq : EqOn (v p ∘ (extChartAt (𝓡∂ 1) x).symm)
          (fun w ↦ fderivWithin ℝ (u p ∘ (extChartAt (𝓡∂ 1) x).symm) T w (coordToE1 1)) T := by
        intro w hw
        have hwI : w 0 ∈ Ico 0 r := by rwa [hT_eq] at hw
        set t : normalIioOpens r := (extChartAt (𝓡∂ 1) x).symm w
        have ht_coord : t.val.val 0 = w 0 := by
          have h1 := (normalIioOpens r).coe_extChartAt_symm_apply x hw
          have h2 := congrArg (fun a : EuclideanHalfSpace 1 ↦ a.val 0) h1
          have h3 := coe_modelWithCornersHalfSpace_symm_apply hwI.1
          simpa [t, extChartAt, h3] using h2
        have huc : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) (u p ∘ (extChartAt (𝓡∂ 1) x).symm) T :=
          ((u p).contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn
        have hne : ((m + 1 : ℕ) : ℕ∞ω) ≠ 0 := by norm_cast
        have huDiff : HasFDerivWithinAt (u p ∘ (extChartAt (𝓡∂ 1) x).symm)
            (fderivWithin ℝ (u p ∘ (extChartAt (𝓡∂ 1) x).symm) T w) T w :=
          (huc.differentiableOn hne w hw).hasFDerivWithinAt
        have hw_eq : coordToE1 (w 0) = w := by ext i; fin_cases i; simp
        have hcomp := (hw_eq ▸ huDiff).comp (w 0) coordToE1.toContinuousLinearMap.hasFDerivWithinAt
          (fun a (ha : a ∈ Ico 0 r) ↦ by rw [hT_eq]; exact ⟨ha.1, ha.2⟩)
        have hd0 : HasDerivWithinAt ((u p ∘ (extChartAt (𝓡∂ 1) x).symm) ∘ coordToE1)
            (fderivWithin ℝ (u p ∘ (extChartAt (𝓡∂ 1) x).symm) T w (coordToE1 1))
            (Ico 0 r) (w 0) := by
          simpa [ContinuousLinearMap.comp_apply, hw_eq] using hcomp.hasDerivWithinAt
        have hd1 : HasDerivWithinAt (realOfNormalIio hr (u p))
            (fderivWithin ℝ (u p ∘ (extChartAt (𝓡∂ 1) x).symm) T w (coordToE1 1))
            (Ico 0 r) (w 0) :=
          hd0.congr (fun a ha ↦ realOfNormalIio_eq_comp_extChartAt_symm hr (u p) x ha)
            (realOfNormalIio_eq_comp_extChartAt_symm hr (u p) x hwI)
        have hd2 : HasDerivWithinAt (realOfNormalIio hr (u p)) (v p t) (Ico 0 r) (w 0) :=
          ht_coord ▸ huv p t
        have huI := uniqueDiffOn_Ico 0 r (w 0) hwI
        exact (hd2.derivWithin huI).symm.trans (hd1.derivWithin huI)
      change iteratedFDerivWithin ℝ (j + 1) (u p ∘ (extChartAt (𝓡∂ 1) x).symm) T z =
        liftRight (iteratedFDerivWithin ℝ j (v p ∘ (extChartAt (𝓡∂ 1) x).symm) T z)
      have huc : ContDiffOn ℝ ((j + 1 : ℕ) : ℕ∞ω) (u p ∘ (extChartAt (𝓡∂ 1) x).symm) T :=
        (((u p).contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn).of_le
          (by exact_mod_cast Nat.succ_le_succ hj_le)
      have h1 : ContDiffOn ℝ (j : ℕ∞ω) (fderivWithin ℝ (u p ∘ (extChartAt (𝓡∂ 1) x).symm) T) T :=
        huc.fderivWithin hT (by simp)
      have hcomp_left :=
        (ContinuousLinearMap.apply ℝ ℝ (coordToE1 1)).iteratedFDerivWithin_comp_left
          (h1 z z.property) hT z.property le_rfl
      ext w
      have hwlast : w (Fin.last j) = (w (Fin.last j) 0) • coordToE1 1 := by
        ext i; fin_cases i; simp
      rw [iteratedFDerivWithin_succ_apply_right hT z.property, hwlast, map_smul, smul_eq_mul]
      have hcomp_w := congrArg (fun M ↦ M (Fin.init w)) hcomp_left
      rw [iteratedFDerivWithin_congr huv_eq z.property]
      have hcomp_w' : iteratedFDerivWithin ℝ j
          (fun v ↦ fderivWithin ℝ (u p ∘ (extChartAt (𝓡∂ 1) x).symm) T v (coordToE1 1))
          T z (Fin.init w) =
          iteratedFDerivWithin ℝ j (fderivWithin ℝ (u p ∘ (extChartAt (𝓡∂ 1) x).symm) T)
            T z (Fin.init w) (coordToE1 1) := hcomp_w
      have hlift : liftRight (iteratedFDerivWithin ℝ j
          (fun v ↦ fderivWithin ℝ (u p ∘ (extChartAt (𝓡∂ 1) x).symm) T v (coordToE1 1)) T z) w =
          (w (Fin.last j) 0) * iteratedFDerivWithin ℝ j
            (fun v ↦ fderivWithin ℝ (u p ∘ (extChartAt (𝓡∂ 1) x).symm) T v (coordToE1 1))
            T z (Fin.init w) := by
        simp only [liftRight, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.compContinuousMultilinearMapL_apply, toDual]
        change ((continuousMultilinearCurryRightEquiv' ℝ j (EuclideanSpace ℝ (Fin 1)) ℝ).symm
          ((ContinuousLinearMap.toSpanSingleton ℝ
              (EuclideanSpace.proj (0 : Fin 1))).compContinuousMultilinearMap
            (iteratedFDerivWithin ℝ j _ T z))) w = _
        rw [continuousMultilinearCurryRightEquiv_symm_apply']
        simp [mul_comm]
      rw [hlift, hcomp_w']
    rw [heq]
    exact (ContinuousMap.continuous_postcomp ⟨liftRight, liftRight.continuous⟩).comp hvj

/-- A `C^∞` map `normalIioOpens r → ℝ` has `ContDiffOn ℝ ∞` real representation on `Ico 0 r`. -/
theorem contDiffOn_realOfNormalIio {r : ℝ} (hr : 0 < r)
    (f : C^∞⟮𝓡∂ 1, normalIioOpens r; 𝓘(ℝ), ℝ⟯) :
    ContDiffOn ℝ ∞ (realOfNormalIio hr f) (Ico 0 r) := by
  let t₀ : normalIioOpens r := normalIioOpensZero hr
  have hFc : ContDiffOn ℝ ∞ (f ∘ (extChartAt (𝓡∂ 1) t₀).symm) (extChartAt (𝓡∂ 1) t₀).target :=
    (f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm t₀)).contDiffOn
  have hcomp : ContDiffOn ℝ ∞ ((f ∘ (extChartAt (𝓡∂ 1) t₀).symm) ∘ coordToE1) (Ico 0 r) :=
    hFc.comp coordToE1.toContinuousLinearMap.contDiff.contDiffOn
      (fun u hu ↦ by rw [extChartAt_normalIioOpens_target]; exact ⟨hu.1, hu.2⟩)
  exact hcomp.congr fun u hu ↦ realOfNormalIio_eq_comp_extChartAt_symm hr f t₀ hu

/-- Conversely, a function `normalIioOpens r → ℝ` whose real representation is `ContDiffOn ℝ ∞`
on `Ico 0 r` is `ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞`. -/
theorem contMDiff_of_contDiffOn_realOfNormalIio {r : ℝ} (hr : 0 < r)
    {f : normalIioOpens r → ℝ} (hf : ContDiffOn ℝ ∞ (realOfNormalIio hr f) (Ico 0 r)) :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ f := by
  let t₀ : normalIioOpens r := normalIioOpensZero hr
  have hT : ContDiffOn ℝ ∞ (realOfNormalIio hr f ∘ coordToE1.symm)
      (extChartAt (𝓡∂ 1) t₀).target :=
    hf.comp coordToE1.symm.toContinuousLinearMap.contDiff.contDiffOn
      (fun v hv ↦ by rw [extChartAt_normalIioOpens_target] at hv; exact ⟨hv.1, hv.2⟩)
  have hfn_eq (t : normalIioOpens r) :
      f t = (realOfNormalIio hr f ∘ coordToE1.symm) (extChartAt (𝓡∂ 1) t₀ t) := by
    have hcoord : extChartAt (𝓡∂ 1) t₀ t = coordToE1 (t.val.val 0) := by
      ext i; fin_cases i
      rw [TopologicalSpace.Opens.extChartAt_apply]
      simp [extChartAt]
    rw [hcoord, Function.comp_apply, coordToE1.symm_apply_apply]
    simp only [realOfNormalIio, mem_normalIioOpens.1 t.property, ↓reduceDIte]
    congr 1
    exact (mkNormalIioR_eq_of_coord rfl).symm
  intro t
  have hsrc : t ∈ (chartAt (EuclideanHalfSpace 1) t₀).source := by
    rw [← extChartAt_source (𝓡∂ 1), TopologicalSpace.Opens.mem_extChartAt_source_iff]
    simp [extChartAt]
  have h1 := hT.contMDiffOn.comp (contMDiffOn_extChartAt (x := t₀))
    (fun u hu ↦ (extChartAt (𝓡∂ 1) t₀).map_source (by rwa [extChartAt_source]))
  have h2 := (h1 t hsrc).contMDiffAt
    (((chartAt (EuclideanHalfSpace 1) t₀).open_source).mem_nhds hsrc)
  exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall hfn_eq)

/-- Fundamental theorem of calculus for `realOfNormalIio hr g` on `Ico 0 r`. -/
theorem hasDerivWithinAt_integral_normalIio {r : ℝ} (hr : 0 < r)
    (g : C^∞⟮𝓡∂ 1, normalIioOpens r; 𝓘(ℝ), ℝ⟯) {u : ℝ} (hu : u ∈ Ico 0 r) :
    HasDerivWithinAt (fun x : ℝ ↦ ∫ v in (0 : ℝ)..x, realOfNormalIio hr g v)
      (realOfNormalIio hr g u) (Ico 0 r) u := by
  have hg_cont : ContinuousOn (realOfNormalIio hr g) (Ico 0 r) :=
    (contDiffOn_realOfNormalIio hr g).continuousOn
  let gext : ℝ → ℝ := fun x ↦ realOfNormalIio hr g (max 0 x)
  have hgext_cont : ContinuousOn gext (Iio r) :=
    hg_cont.comp (continuous_const.max continuous_id).continuousOn
      fun x hx ↦ ⟨le_max_left 0 x, max_lt hr hx⟩
  have hgext_int : IntervalIntegrable gext MeasureTheory.volume 0 u :=
    (hgext_cont.mono fun v (hv : v ∈ Icc 0 u) ↦
      lt_of_le_of_lt hv.2 hu.2).intervalIntegrable_of_Icc hu.1
  have hca : ContinuousAt gext u := hgext_cont.continuousAt (isOpen_Iio.mem_nhds hu.2)
  have hd_ext : HasDerivWithinAt (fun x ↦ ∫ v in (0 : ℝ)..x, gext v) (gext u) (Ico 0 r) u :=
    (intervalIntegral.integral_hasDerivAt_right hgext_int
      (hgext_cont.stronglyMeasurableAtFilter isOpen_Iio u hu.2) hca).hasDerivWithinAt
  have hgu : gext u = realOfNormalIio hr g u := by simp [gext, max_eq_right hu.1]
  rw [hgu] at hd_ext
  refine hd_ext.congr (fun x hx ↦ ?_) ?_
  · refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le hx.1] at hv
    simp [gext, max_eq_right hv.1]
  · refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le hu.1] at hv
    simp [gext, max_eq_right hv.1]

/-- Integrating a continuous family of `C^∞` functions on `normalIioOpens r` from `0` to `t`
produces a continuous family of `C^∞` functions on `normalIioOpens r`. -/
theorem continuous_integral_normalIio {r : ℝ} (hr : 0 < r) {P : Type*} [TopologicalSpace P]
    {g : P → C^∞⟮𝓡∂ 1, normalIioOpens r; 𝓘(ℝ), ℝ⟯} (hg : Continuous g) :
    ∃ F : P → C^∞⟮𝓡∂ 1, normalIioOpens r; 𝓘(ℝ), ℝ⟯,
      Continuous F ∧
      (∀ p (t : normalIioOpens r),
        F p t = ∫ v in (0 : ℝ)..(t.val.val 0), realOfNormalIio hr (g p) v) ∧
      (∀ p (t : normalIioOpens r),
        HasDerivWithinAt (realOfNormalIio hr (F p)) (g p t) (Ico 0 r) (t.val.val 0)) := by
  have hg_cont (p : P) : ContinuousOn (realOfNormalIio hr (g p)) (Ico 0 r) :=
    (contDiffOn_realOfNormalIio hr (g p)).continuousOn
  have hg_int (p : P) {u : ℝ} (hu : u ∈ Ico 0 r) :
      IntervalIntegrable (realOfNormalIio hr (g p)) MeasureTheory.volume 0 u :=
    ((hg_cont p).mono (fun v (hv : v ∈ Icc 0 u) ↦
      ⟨hv.1, lt_of_le_of_lt hv.2 hu.2⟩)).intervalIntegrable_of_Icc hu.1
  have hderiv (p : P) {u : ℝ} (hu : u ∈ Ico 0 r) :=
    hasDerivWithinAt_integral_normalIio hr (g p) hu
  have hsmooth (p : P) : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞
      (fun t : normalIioOpens r ↦ ∫ v in (0 : ℝ)..(t.val.val 0), realOfNormalIio hr (g p) v) := by
    refine contMDiff_of_contDiffOn_realOfNormalIio hr ?_
    have heq : EqOn (realOfNormalIio hr (fun t : normalIioOpens r ↦
        ∫ v in (0 : ℝ)..(t.val.val 0), realOfNormalIio hr (g p) v))
        (fun x ↦ ∫ v in (0 : ℝ)..x, realOfNormalIio hr (g p) v) (Ico 0 r) := by
      intro u hu
      simp only [realOfNormalIio, hu.2, ↓reduceDIte, mkNormalIioR_coord hr hu.1 hu.2]
    refine (?_ : ContDiffOn ℝ ∞ (fun x ↦ ∫ v in (0 : ℝ)..x, realOfNormalIio hr (g p) v)
      (Ico 0 r)).congr heq
    rw [contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Ico 0 r)]
    refine ⟨fun u hu ↦ (hderiv p hu).differentiableWithinAt, ?_⟩
    exact (contDiffOn_realOfNormalIio hr (g p)).congr fun u hu ↦
      (hderiv p hu).derivWithin (uniqueDiffOn_Ico 0 r u hu)
  let F : P → C^∞⟮𝓡∂ 1, normalIioOpens r; 𝓘(ℝ), ℝ⟯ :=
    fun p ↦ ⟨fun t ↦ ∫ v in (0 : ℝ)..(t.val.val 0), realOfNormalIio hr (g p) v, hsmooth p⟩
  have hF_deriv (p : P) (t : normalIioOpens r) :
      HasDerivWithinAt (realOfNormalIio hr (F p)) (g p t) (Ico 0 r) (t.val.val 0) := by
    have htI : t.val.val 0 ∈ Ico 0 r := ⟨t.val.property, mem_normalIioOpens.1 t.property⟩
    have hval : realOfNormalIio hr (g p) (t.val.val 0) = g p t := by
      simp only [realOfNormalIio, htI.2, ↓reduceDIte]
      congr 1
      exact mkNormalIioR_eq_of_coord rfl
    rw [← hval]
    refine (hderiv p htI).congr (fun u hu ↦ ?_) ?_
    · simp only [realOfNormalIio, hu.2, ↓reduceDIte]
      change (∫ v in (0 : ℝ)..((mkNormalIioR r hr u hu.2).val.val 0),
        realOfNormalIio hr (g p) v) = _
      rw [mkNormalIioR_coord hr hu.1 hu.2]
      rfl
    · simp only [realOfNormalIio, htI.2, ↓reduceDIte]
      change (∫ v in (0 : ℝ)..((mkNormalIioR r hr (t.val.val 0) htI.2).val.val 0),
        realOfNormalIio hr (g p) v) = _
      rw [mkNormalIioR_coord hr htI.1 htI.2]
      rfl
  have hF_joint : Continuous (fun q : P × normalIioOpens r ↦ F q.1 q.2) := by
    have hg_eval : Continuous (fun q : P × normalIioOpens r ↦ g q.1 q.2) :=
      ContMDiffMap.continuous_eval_manifoldWeakWhitney.comp (hg.prodMap continuous_id)
    rw [continuous_iff_continuousAt]
    rintro ⟨p₀, t₀⟩
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let b : ℝ := (t₀.val.val 0 + r) / 2
    have htb : t₀.val.val 0 < b := by
      have : t₀.val.val 0 < r := mem_normalIioOpens.1 t₀.property
      dsimp only [b]; linarith
    have hbr : b < r := by
      have : t₀.val.val 0 < r := mem_normalIioOpens.1 t₀.property
      dsimp only [b]; linarith
    have hb0 : 0 < b := lt_of_le_of_lt t₀.val.property htb
    have hmk_cont : Continuous (fun v : Icc (0 : ℝ) b ↦
        mkNormalIioR r hr v.val (lt_of_le_of_lt v.property.2 hbr)) := by
      refine Continuous.subtype_mk ?_ _
      exact continuous_normalRay.comp continuous_subtypeVal
    have hgv_cont : Continuous (fun q : P × Icc (0 : ℝ) b ↦
        g q.1 (mkNormalIioR r hr q.2.val (lt_of_le_of_lt q.2.property.2 hbr))) :=
      hg_eval.comp (continuous_fst.prodMk (hmk_cont.comp continuous_snd))
    have hIcc_comp : IsCompact (univ : Set (Icc (0 : ℝ) b)) := isCompact_univ
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b)).exists_bound_of_continuousOn
      ((hg_cont p₀).mono fun v hv ↦ ⟨hv.1, lt_of_le_of_lt hv.2 hbr⟩)
    let M' : ℝ := max M 1
    have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hδp_ev : ∀ᶠ p in 𝓝 p₀, ∀ v : Icc (0 : ℝ) b,
        |realOfNormalIio hr (g p) v.val - realOfNormalIio hr (g p₀) v.val| < ε / (2 * b) := by
      have hopen : IsOpen {q : P × Icc (0 : ℝ) b |
          |g q.1 (mkNormalIioR r hr q.2.val (lt_of_le_of_lt q.2.property.2 hbr)) -
            g p₀ (mkNormalIioR r hr q.2.val (lt_of_le_of_lt q.2.property.2 hbr))| <
            ε / (2 * b)} :=
        isOpen_lt ((hgv_cont.sub (hgv_cont.comp (continuous_const.prodMk continuous_snd))).abs)
          continuous_const
      have hsub : {p₀} ×ˢ (univ : Set (Icc (0 : ℝ) b)) ⊆ {q : P × Icc (0 : ℝ) b |
          |g q.1 (mkNormalIioR r hr q.2.val (lt_of_le_of_lt q.2.property.2 hbr)) -
            g p₀ (mkNormalIioR r hr q.2.val (lt_of_le_of_lt q.2.property.2 hbr))| <
            ε / (2 * b)} := by
        rintro ⟨p, v⟩ ⟨rfl, _⟩
        simp only [mem_ofPred_eq, sub_self, abs_zero]
        positivity
      obtain ⟨U, V, hUopen, _, hp₀U, hVuniv, hUsub⟩ :=
        generalized_tube_lemma isCompact_singleton hIcc_comp hopen hsub
      filter_upwards [hUopen.mem_nhds (hp₀U rfl)] with p hp v
      have hlt := hUsub (a := (p, v)) ⟨hp, hVuniv (mem_univ v)⟩
      have hvr : v.val < r := lt_of_le_of_lt v.property.2 hbr
      simpa only [mem_ofPred_eq, realOfNormalIio, hvr, ↓reduceDIte] using hlt
    have ht_ev : ∀ᶠ t : normalIioOpens r in 𝓝 t₀,
        t.val.val 0 ≤ b ∧ |t.val.val 0 - t₀.val.val 0| < ε / (2 * M') := by
      have hcoord_cont : Continuous (fun t : normalIioOpens r ↦ (t.val.val 0 : ℝ)) :=
        (EuclideanSpace.proj (0 : Fin 1)).continuous.comp
          (continuous_subtypeVal.comp continuous_subtypeVal)
      have h1 : ∀ᶠ t : normalIioOpens r in 𝓝 t₀, t.val.val 0 < b :=
        (isOpen_Iio.preimage hcoord_cont).mem_nhds htb
      have h2 : ∀ᶠ t : normalIioOpens r in 𝓝 t₀, |t.val.val 0 - t₀.val.val 0| < ε / (2 * M') :=
        (isOpen_lt ((hcoord_cont.sub continuous_const).abs) continuous_const).mem_nhds (by
          change |t₀.val.val 0 - t₀.val.val 0| < ε / (2 * M')
          rw [sub_self, abs_zero]; positivity)
      filter_upwards [h1, h2] with t h1t h2t
      exact ⟨h1t.le, h2t⟩
    obtain ⟨U, hU, hUopen, hUp⟩ := eventually_nhds_iff.1 hδp_ev
    obtain ⟨V, hV, hVopen, hVt⟩ := eventually_nhds_iff.1 ht_ev
    refine Filter.mem_of_superset (IsOpen.mem_nhds (hUopen.prod hVopen) ⟨hUp, hVt⟩) ?_
    rintro ⟨p, t⟩ ⟨hpU, htV⟩
    have hp := hU p hpU
    have ht := hV t htV
    have htI : t.val.val 0 ∈ Ico 0 r := ⟨t.val.property, mem_normalIioOpens.1 t.property⟩
    have ht₀I : t₀.val.val 0 ∈ Ico 0 r := ⟨t₀.val.property, mem_normalIioOpens.1 t₀.property⟩
    have hsplit : F p t - F p₀ t₀ =
        (∫ v in (0 : ℝ)..(t.val.val 0),
          (realOfNormalIio hr (g p) v - realOfNormalIio hr (g p₀) v)) +
        (∫ v in (t₀.val.val 0)..(t.val.val 0), realOfNormalIio hr (g p₀) v) := by
      change (∫ v in (0 : ℝ)..(t.val.val 0), realOfNormalIio hr (g p) v) -
        (∫ v in (0 : ℝ)..(t₀.val.val 0), realOfNormalIio hr (g p₀) v) = _
      rw [intervalIntegral.integral_sub (hg_int p htI) (hg_int p₀ htI)]
      have hadd := intervalIntegral.integral_add_adjacent_intervals (hg_int p₀ ht₀I)
        ((hg_cont p₀).mono (fun v (hv : v ∈ uIcc (t₀.val.val 0) (t.val.val 0)) ↦
          ⟨le_trans (le_min ht₀I.1 htI.1) hv.1,
            lt_of_le_of_lt hv.2 (max_lt ht₀I.2 htI.2)⟩)).intervalIntegrable
      linarith
    have hterm1 : |∫ v in (0 : ℝ)..(t.val.val 0),
        (realOfNormalIio hr (g p) v - realOfNormalIio hr (g p₀) v)| ≤
        (ε / (2 * b)) * |t.val.val 0 - 0| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun v ↦ realOfNormalIio hr (g p) v - realOfNormalIio hr (g p₀) v)
          (C := ε / (2 * b)) fun v hv ↦ by
            rw [Real.norm_eq_abs]
            rw [uIoc_of_le htI.1] at hv
            exact (hp ⟨v, ⟨hv.1.le, le_trans hv.2 ht.1⟩⟩).le
    have hterm1' : |∫ v in (0 : ℝ)..(t.val.val 0),
        (realOfNormalIio hr (g p) v - realOfNormalIio hr (g p₀) v)| ≤ ε / 2 := by
      have habs : |t.val.val 0 - 0| ≤ b := by
        rw [sub_zero, abs_of_nonneg htI.1]; exact ht.1
      calc |∫ v in (0 : ℝ)..(t.val.val 0),
              (realOfNormalIio hr (g p) v - realOfNormalIio hr (g p₀) v)|
          ≤ (ε / (2 * b)) * |t.val.val 0 - 0| := hterm1
        _ ≤ (ε / (2 * b)) * b := mul_le_mul_of_nonneg_left habs (by positivity)
        _ = ε / 2 := by field_simp
    have hterm2 : |∫ v in (t₀.val.val 0)..(t.val.val 0), realOfNormalIio hr (g p₀) v| < ε / 2 := by
      have hle : |∫ v in (t₀.val.val 0)..(t.val.val 0), realOfNormalIio hr (g p₀) v| ≤
          M' * |t.val.val 0 - t₀.val.val 0| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_of_norm_le_const
            (f := realOfNormalIio hr (g p₀)) (C := M') fun v hv ↦ by
              have hvIcc : v ∈ Icc (0 : ℝ) b := by
                have h1 : min (t₀.val.val 0) (t.val.val 0) ≤ v := (uIoc_subset_uIcc hv).1
                have h2 : v ≤ max (t₀.val.val 0) (t.val.val 0) := (uIoc_subset_uIcc hv).2
                exact ⟨le_trans (le_min ht₀I.1 htI.1) h1, le_trans h2 (max_le htb.le ht.1)⟩
              exact le_trans (hM v hvIcc) (le_max_left M 1)
      calc |∫ v in (t₀.val.val 0)..(t.val.val 0), realOfNormalIio hr (g p₀) v|
          ≤ M' * |t.val.val 0 - t₀.val.val 0| := hle
        _ < M' * (ε / (2 * M')) := mul_lt_mul_of_pos_left ht.2 hM'
        _ = ε / 2 := by field_simp
    change dist (F p t) (F p₀ t₀) < ε
    rw [Real.dist_eq, hsplit]
    calc |(∫ v in (0 : ℝ)..(t.val.val 0),
            (realOfNormalIio hr (g p) v - realOfNormalIio hr (g p₀) v)) +
            (∫ v in (t₀.val.val 0)..(t.val.val 0), realOfNormalIio hr (g p₀) v)|
        ≤ |∫ v in (0 : ℝ)..(t.val.val 0),
            (realOfNormalIio hr (g p) v - realOfNormalIio hr (g p₀) v)| +
          |∫ v in (t₀.val.val 0)..(t.val.val 0), realOfNormalIio hr (g p₀) v| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hterm1' hterm2
      _ = ε := by ring
  refine ⟨F, ?_, fun _ _ ↦ rfl, hF_deriv⟩
  rw [ContMDiffMap.continuous_manifoldWeakWhitney_iff_chartIteratedFDeriv]
  intro x k hk
  let Fk : P → C^((k + 1 : ℕ) : ℕ∞ω)⟮𝓡∂ 1, normalIioOpens r; 𝓘(ℝ), ℝ⟯ :=
    fun p ↦ ⟨F p, (F p).contMDiff.of_le (by simp)⟩
  let gk : P → C^(k : ℕ∞ω)⟮𝓡∂ 1, normalIioOpens r; 𝓘(ℝ), ℝ⟯ :=
    fun p ↦ ⟨g p, (g p).contMDiff.of_le (by simp)⟩
  have hgk : Continuous gk :=
    (ContMDiffMap.continuous_mk_of_le_manifoldWeakWhitney (n₁ := ∞) (n₂ := (k : ℕ∞ω))
      (by simp)).comp hg
  have hFk : Continuous Fk :=
    continuous_succ_of_continuous_deriv_normalIio hr hF_joint hgk hF_deriv
  have hchart := (ContMDiffMap.continuous_chartIteratedFDeriv (n := ((k + 1 : ℕ) : ℕ∞ω))
    x k (by exact_mod_cast Nat.le_succ k)).comp hFk
  exact hchart.congr fun p ↦ ContinuousMap.ext fun z ↦ by
    rw [Function.comp_apply, ContMDiffMap.chartIteratedFDeriv_self_target_apply,
      ContMDiffMap.chartIteratedFDeriv_self_target_apply]
    rfl

/-- Lower Lipschitz bound on `Ico 0 t₁` for a `C^∞` map whose derivative is bounded below by
`c₀`. -/
theorem mvt_abs_of_deriv_ge_normalIio {t₁ c₀ : ℝ} (ht₁ : 0 < t₁)
    {z z' : C^∞⟮𝓡∂ 1, normalIioOpens t₁; 𝓘(ℝ), ℝ⟯}
    (hz_deriv : ∀ t : normalIioOpens t₁,
      HasDerivWithinAt (realOfNormalIio ht₁ z) (z' t) (Ico 0 t₁) (t.val.val 0))
    (hz'_ge : ∀ t : normalIioOpens t₁, c₀ ≤ z' t)
    {a b : ℝ} (ha : a ∈ Ico 0 t₁) (hb : b ∈ Ico 0 t₁) :
    c₀ * |a - b| ≤ |realOfNormalIio ht₁ z a - realOfNormalIio ht₁ z b| := by
  have hmvt {x y : ℝ} (hx : x ∈ Ico 0 t₁) (hy : y ∈ Ico 0 t₁) (hxy : x ≤ y) :
      c₀ * (y - x) ≤ realOfNormalIio ht₁ z y - realOfNormalIio ht₁ z x := by
    have hcont : ContinuousOn (fun w ↦ realOfNormalIio ht₁ z w - c₀ * w) (Icc x y) :=
      (((contDiffOn_realOfNormalIio ht₁ z).continuousOn).mono
        (fun w (hw : w ∈ Icc x y) ↦ ⟨le_trans hx.1 hw.1, lt_of_le_of_lt hw.2 hy.2⟩)).sub
        (continuousOn_const.mul continuousOn_id)
    have hmono : MonotoneOn (fun w ↦ realOfNormalIio ht₁ z w - c₀ * w) (Icc x y) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc x y) hcont ?_ ?_
      · intro w hw
        have hwI : w ∈ Ico 0 t₁ := ⟨le_trans hx.1 (interior_subset hw).1,
          lt_of_le_of_lt (interior_subset hw).2 hy.2⟩
        have hd := hz_deriv (mkNormalIioR t₁ ht₁ w hwI.2)
        rw [mkNormalIioR_coord ht₁ hwI.1 hwI.2] at hd
        have hd' := hd.hasDerivAt (Ico_mem_nhds
          (lt_of_le_of_lt hx.1 (by rw [interior_Icc] at hw; exact hw.1))
          (lt_trans (by rw [interior_Icc] at hw; exact hw.2) hy.2))
        exact (hd'.sub ((hasDerivAt_id w).const_mul c₀)).differentiableAt.differentiableWithinAt
      · intro w hw
        have hwI : w ∈ Ico 0 t₁ := ⟨le_trans hx.1 (interior_subset hw).1,
          lt_of_le_of_lt (interior_subset hw).2 hy.2⟩
        have hd := hz_deriv (mkNormalIioR t₁ ht₁ w hwI.2)
        rw [mkNormalIioR_coord ht₁ hwI.1 hwI.2] at hd
        have hd' := hd.hasDerivAt (Ico_mem_nhds
          (lt_of_le_of_lt hx.1 (by rw [interior_Icc] at hw; exact hw.1))
          (lt_trans (by rw [interior_Icc] at hw; exact hw.2) hy.2))
        have hdsub : HasDerivAt (fun w ↦ realOfNormalIio ht₁ z w - c₀ * w)
            (z' (mkNormalIioR t₁ ht₁ w hwI.2) - c₀) w := by
          have h := hd'.fun_sub ((hasDerivAt_id' w).const_mul c₀)
          simpa only [mul_one] using h
        rw [hdsub.deriv]
        linarith [hz'_ge (mkNormalIioR t₁ ht₁ w hwI.2)]
    have hle := hmono ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
    linarith
  rcases le_total a b with hab | hba
  · have h1 := hmvt ha hb hab
    rw [abs_of_nonpos (sub_nonpos.2 hab), neg_sub]
    calc c₀ * (b - a) ≤ realOfNormalIio ht₁ z b - realOfNormalIio ht₁ z a := h1
      _ ≤ |realOfNormalIio ht₁ z b - realOfNormalIio ht₁ z a| := le_abs_self _
      _ = |realOfNormalIio ht₁ z a - realOfNormalIio ht₁ z b| := abs_sub_comm _ _
  · have h1 := hmvt hb ha hba
    rw [abs_of_nonneg (sub_nonneg.2 hba)]
    exact h1.trans (le_abs_self _)

/-- Pointwise smooth inverse on `normalIioOpens s₀` of a strictly increasing `C^∞` map
on `normalIioOpens t₁`. -/
theorem invNormalIio_single {t₁ c₀ s₀ : ℝ} (ht₁ : 0 < t₁) (hc₀ : 0 < c₀) (hs₀ : 0 < s₀)
    (hs₀_lt : s₀ < c₀ * t₁) {z z' : C^∞⟮𝓡∂ 1, normalIioOpens t₁; 𝓘(ℝ), ℝ⟯}
    (hz0 : z (normalIioOpensZero ht₁) = 0)
    (hz_deriv : ∀ t : normalIioOpens t₁,
      HasDerivWithinAt (realOfNormalIio ht₁ z) (z' t) (Ico 0 t₁) (t.val.val 0))
    (hz'_ge : ∀ t : normalIioOpens t₁, c₀ ≤ z' t) :
    ∃ u : C^∞⟮𝓡∂ 1, normalIioOpens s₀; 𝓘(ℝ), ℝ⟯,
      (∀ s : normalIioOpens s₀, 0 ≤ u s ∧ u s < t₁) ∧
      (∀ (s : normalIioOpens s₀) (hlt : u s < t₁),
        z (mkNormalIioR t₁ ht₁ (u s) hlt) = s.val.val 0) ∧
      (∀ (s : normalIioOpens s₀) (hlt : u s < t₁),
        HasDerivWithinAt (realOfNormalIio hs₀ u)
          (z' (mkNormalIioR t₁ ht₁ (u s) hlt))⁻¹ (Ico 0 s₀) (s.val.val 0)) := by
  have hmvt_abs {a b : ℝ} (ha : a ∈ Ico 0 t₁) (hb : b ∈ Ico 0 t₁) :=
    mvt_abs_of_deriv_ge_normalIio ht₁ hz_deriv hz'_ge ha hb
  let t₂ : ℝ := (s₀ / c₀ + t₁) / 2
  have ht₂_gt : s₀ / c₀ < t₂ := by
    have : s₀ / c₀ < t₁ := (div_lt_iff₀ hc₀).2 (by linarith); dsimp only [t₂]; linarith
  have ht₂_lt : t₂ < t₁ := by
    have : s₀ / c₀ < t₁ := (div_lt_iff₀ hc₀).2 (by linarith); dsimp only [t₂]; linarith
  have ht₂_pos : 0 < t₂ := lt_trans (div_pos hs₀ hc₀) ht₂_gt
  have hz_at_0 : realOfNormalIio ht₁ z 0 = 0 := by
    simp only [realOfNormalIio, ht₁, ↓reduceDIte]
    rw [show mkNormalIioR t₁ ht₁ 0 ht₁ = normalIioOpensZero ht₁ from
      mkNormalIioR_eq_of_coord (by simp [coe_normalIioOpensZero])]
    exact hz0
  have hz_mono {a b : ℝ} (ha : a ∈ Ico 0 t₁) (hb : b ∈ Ico 0 t₁) (hab : a ≤ b) :
      c₀ * (b - a) ≤ realOfNormalIio ht₁ z b - realOfNormalIio ht₁ z a := by
    have hcont : ContinuousOn (fun w ↦ realOfNormalIio ht₁ z w - c₀ * w) (Icc a b) :=
      (((contDiffOn_realOfNormalIio ht₁ z).continuousOn).mono
        (fun w (hw : w ∈ Icc a b) ↦ ⟨le_trans ha.1 hw.1, lt_of_le_of_lt hw.2 hb.2⟩)).sub
        (continuousOn_const.mul continuousOn_id)
    have hmono : MonotoneOn (fun w ↦ realOfNormalIio ht₁ z w - c₀ * w) (Icc a b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont ?_ ?_
      · intro w hw
        have hwI : w ∈ Ico 0 t₁ := ⟨le_trans ha.1 (interior_subset hw).1,
          lt_of_le_of_lt (interior_subset hw).2 hb.2⟩
        have hd := hz_deriv (mkNormalIioR t₁ ht₁ w hwI.2)
        rw [mkNormalIioR_coord ht₁ hwI.1 hwI.2] at hd
        exact ((hd.hasDerivAt (Ico_mem_nhds
          (lt_of_le_of_lt ha.1 (by rw [interior_Icc] at hw; exact hw.1))
          (lt_trans (by rw [interior_Icc] at hw; exact hw.2) hb.2))).sub
            ((hasDerivAt_id w).const_mul c₀)).differentiableAt.differentiableWithinAt
      · intro w hw
        have hwI : w ∈ Ico 0 t₁ := ⟨le_trans ha.1 (interior_subset hw).1,
          lt_of_le_of_lt (interior_subset hw).2 hb.2⟩
        have hd := hz_deriv (mkNormalIioR t₁ ht₁ w hwI.2)
        rw [mkNormalIioR_coord ht₁ hwI.1 hwI.2] at hd
        have hd' : HasDerivAt (fun w ↦ realOfNormalIio ht₁ z w - c₀ * w)
            (z' (mkNormalIioR t₁ ht₁ w hwI.2) - c₀) w := by
          have h := (hd.hasDerivAt (Ico_mem_nhds
            (lt_of_le_of_lt ha.1 (by rw [interior_Icc] at hw; exact hw.1))
            (lt_trans (by rw [interior_Icc] at hw; exact hw.2) hb.2))).fun_sub
              ((hasDerivAt_id' w).const_mul c₀)
          simpa only [mul_one] using h
        rw [hd'.deriv]; linarith [hz'_ge (mkNormalIioR t₁ ht₁ w hwI.2)]
    linarith [hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab]
  have hex (s : ℝ) (hs : s ∈ Ico 0 s₀) :
      ∃ a ∈ Icc (0 : ℝ) t₂, realOfNormalIio ht₁ z a = s := by
    have hcont : ContinuousOn (realOfNormalIio ht₁ z) (Icc 0 t₂) :=
      ((contDiffOn_realOfNormalIio ht₁ z).continuousOn).mono
        fun x hx ↦ ⟨hx.1, lt_of_le_of_lt hx.2 ht₂_lt⟩
    have hge : s₀ < realOfNormalIio ht₁ z t₂ := by
      have h1 := hz_mono ⟨le_rfl, ht₁⟩ ⟨ht₂_pos.le, ht₂_lt⟩ ht₂_pos.le
      rw [hz_at_0, sub_zero, sub_zero] at h1
      have h2 : s₀ < c₀ * t₂ := (div_lt_iff₀' hc₀).1 ht₂_gt
      linarith
    exact intermediate_value_Icc ht₂_pos.le hcont
      ⟨by rw [hz_at_0]; exact hs.1, le_trans hs.2.le hge.le⟩
  let uRaw (s : normalIioOpens s₀) : ℝ :=
    Classical.choose (hex (s.val.val 0) ⟨s.val.property, mem_normalIioOpens.1 s.property⟩)
  have huRaw_mem (s : normalIioOpens s₀) : uRaw s ∈ Icc (0 : ℝ) t₂ :=
    (Classical.choose_spec (hex (s.val.val 0) ⟨s.val.property, mem_normalIioOpens.1 s.property⟩)).1
  have huRaw_lt (s : normalIioOpens s₀) : uRaw s < t₁ := lt_of_le_of_lt (huRaw_mem s).2 ht₂_lt
  have huRaw_eq (s : normalIioOpens s₀) : realOfNormalIio ht₁ z (uRaw s) = s.val.val 0 :=
    (Classical.choose_spec (hex (s.val.val 0) ⟨s.val.property, mem_normalIioOpens.1 s.property⟩)).2
  have huR_mem {x : ℝ} (hx : x ∈ Ico 0 s₀) : realOfNormalIio hs₀ uRaw x ∈ Ico 0 t₁ := by
    simp only [realOfNormalIio, hx.2, ↓reduceDIte]
    exact ⟨(huRaw_mem _).1, huRaw_lt _⟩
  have huR_z {x : ℝ} (hx : x ∈ Ico 0 s₀) :
      realOfNormalIio ht₁ z (realOfNormalIio hs₀ uRaw x) = x := by
    have hval : realOfNormalIio hs₀ uRaw x = uRaw (mkNormalIioR s₀ hs₀ x hx.2) := by
      simp only [realOfNormalIio, hx.2, ↓reduceDIte]
    rw [hval, huRaw_eq, mkNormalIioR_coord hs₀ hx.1 hx.2]
  have huR_lip {x y : ℝ} (hx : x ∈ Ico 0 s₀) (hy : y ∈ Ico 0 s₀) :
      c₀ * |realOfNormalIio hs₀ uRaw x - realOfNormalIio hs₀ uRaw y| ≤ |x - y| := by
    have h1 := hmvt_abs (huR_mem hx) (huR_mem hy)
    rwa [huR_z hx, huR_z hy] at h1
  have huR_cont : ContinuousOn (realOfNormalIio hs₀ uRaw) (Ico 0 s₀) := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨c₀ * ε, mul_pos hc₀ hε, fun y hy hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have h1 := huR_lip hy hx
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 hdist) hc₀.le
  have huR_deriv {x : ℝ} (hx : x ∈ Ico 0 s₀) :
      HasDerivWithinAt (realOfNormalIio hs₀ uRaw)
        (realOfNormalIio ht₁ z' (realOfNormalIio hs₀ uRaw x))⁻¹ (Ico 0 s₀) x := by
    set a := realOfNormalIio hs₀ uRaw x
    have ha : a ∈ Ico 0 t₁ := huR_mem hx
    set d := realOfNormalIio ht₁ z' a
    have hd_pos : 0 < d := by
      simp only [d, realOfNormalIio, ha.2, ↓reduceDIte]
      exact lt_of_lt_of_le hc₀ (hz'_ge _)
    have hzd : HasDerivWithinAt (realOfNormalIio ht₁ z) d (Ico 0 t₁) a := by
      have h := hz_deriv (mkNormalIioR t₁ ht₁ a ha.2)
      rw [mkNormalIioR_coord ht₁ ha.1 ha.2] at h
      simpa only [d, realOfNormalIio, ha.2, ↓reduceDIte] using h
    rw [hasDerivWithinAt_iff_tendsto_slope] at hzd ⊢
    have hu_tend : Tendsto (realOfNormalIio hs₀ uRaw)
        (𝓝[Ico 0 s₀ \ {x}] x) (𝓝[Ico 0 t₁ \ {a}] a) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(huR_cont x hx).mono sdiff_subset, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy
      refine ⟨huR_mem hy.1, fun heq ↦ hy.2 ?_⟩
      have h1 := congrArg (realOfNormalIio ht₁ z) heq
      rw [huR_z hy.1, huR_z hx] at h1
      exact h1
    have hinv : Tendsto (fun y ↦ (slope (realOfNormalIio ht₁ z) a (realOfNormalIio hs₀ uRaw y))⁻¹)
        (𝓝[Ico 0 s₀ \ {x}] x) (𝓝 d⁻¹) :=
      (hzd.comp hu_tend).inv₀ hd_pos.ne'
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [a, slope_def_field, huR_z hy.1, huR_z hx, inv_div]
  have huR_smooth : ContDiffOn ℝ ∞ (realOfNormalIio hs₀ uRaw) (Ico 0 s₀) := by
    rw [contDiffOn_infty]
    intro n
    induction n with
    | zero => simpa using huR_cont
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 by norm_cast,
        contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ico 0 s₀)]
      refine ⟨fun x hx ↦ (huR_deriv hx).differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
      have hderiv_eq : EqOn (derivWithin (realOfNormalIio hs₀ uRaw) (Ico 0 s₀))
          (fun x ↦ (realOfNormalIio ht₁ z' (realOfNormalIio hs₀ uRaw x))⁻¹) (Ico 0 s₀) :=
        fun x hx ↦ (huR_deriv hx).derivWithin (uniqueDiffOn_Ico 0 s₀ x hx)
      refine ContDiffOn.congr ?_ hderiv_eq
      have hcomp : ContDiffOn ℝ (k : ℕ∞ω)
          (fun x ↦ realOfNormalIio ht₁ z' (realOfNormalIio hs₀ uRaw x)) (Ico 0 s₀) :=
        ((contDiffOn_realOfNormalIio ht₁ z').of_le (by simp)).comp ih (fun x hx ↦ huR_mem hx)
      exact hcomp.inv fun x hx ↦ by
        have hmem := huR_mem hx
        rw [realOfNormalIio]
        simp only [hmem.2, ↓reduceDIte]
        exact (lt_of_lt_of_le hc₀ (hz'_ge _)).ne'
  let u : C^∞⟮𝓡∂ 1, normalIioOpens s₀; 𝓘(ℝ), ℝ⟯ :=
    ⟨uRaw, contMDiff_of_contDiffOn_realOfNormalIio hs₀ huR_smooth⟩
  refine ⟨u, fun s ↦ ⟨(huRaw_mem s).1, huRaw_lt s⟩, fun s hlt ↦ ?_, fun s hlt ↦ ?_⟩
  · have h : realOfNormalIio ht₁ z (u s) = s.val.val 0 := huRaw_eq s
    simpa only [realOfNormalIio, hlt, ↓reduceDIte] using h
  · have hsI : s.val.val 0 ∈ Ico 0 s₀ := ⟨s.val.property, mem_normalIioOpens.1 s.property⟩
    have hd := huR_deriv hsI
    have hval : realOfNormalIio hs₀ uRaw (s.val.val 0) = u s := by
      simp only [realOfNormalIio, hsI.2, ↓reduceDIte]
      change uRaw (mkNormalIioR s₀ hs₀ (s.val.val 0) hsI.2) = uRaw s
      congr 1; exact mkNormalIioR_eq_of_coord rfl
    rw [hval] at hd
    have hz'eq : realOfNormalIio ht₁ z' (u s) = z' (mkNormalIioR t₁ ht₁ (u s) hlt) := by
      simp only [realOfNormalIio, hlt, ↓reduceDIte]
    rw [hz'eq] at hd
    exact hd

/-- Inverse of a continuous family of strictly increasing `C^∞` maps on `normalIioOpens t₁`
with uniform lower derivative bound `c₀ > 0` and `z p 0 = 0`, producing a continuous family of
`C^∞` maps on `normalIioOpens s₀` (`0 < s₀ < c₀ * t₁`). -/
theorem invNormalIio_continuous {t₁ c₀ s₀ : ℝ} (ht₁ : 0 < t₁) (hc₀ : 0 < c₀) (hs₀ : 0 < s₀)
    (hs₀_lt : s₀ < c₀ * t₁) {P : Type*} [TopologicalSpace P]
    {z z' : P → C^∞⟮𝓡∂ 1, normalIioOpens t₁; 𝓘(ℝ), ℝ⟯}
    (hz : Continuous z) (hz' : Continuous z')
    (hz0 : ∀ p, z p (normalIioOpensZero ht₁) = 0)
    (hz_deriv : ∀ p (t : normalIioOpens t₁),
      HasDerivWithinAt (realOfNormalIio ht₁ (z p)) (z' p t) (Ico 0 t₁) (t.val.val 0))
    (hz'_ge : ∀ p (t : normalIioOpens t₁), c₀ ≤ z' p t) :
    ∃ u : P → C^∞⟮𝓡∂ 1, normalIioOpens s₀; 𝓘(ℝ), ℝ⟯,
      Continuous u ∧
      (∀ p (s : normalIioOpens s₀), 0 ≤ u p s ∧ u p s < t₁) ∧
      (∀ p (s : normalIioOpens s₀) (hlt : u p s < t₁),
        z p (mkNormalIioR t₁ ht₁ (u p s) hlt) = s.val.val 0) ∧
      (∀ p (s : normalIioOpens s₀) (hlt : u p s < t₁),
        HasDerivWithinAt (realOfNormalIio hs₀ (u p))
          (z' p (mkNormalIioR t₁ ht₁ (u p s) hlt))⁻¹ (Ico 0 s₀) (s.val.val 0)) ∧
      (∀ p, (∀ t : normalIioOpens t₁, z p t = t.val.val 0) →
        ∀ s : normalIioOpens s₀, u p s = s.val.val 0) := by
  have hex (p : P) := invNormalIio_single ht₁ hc₀ hs₀ hs₀_lt (hz0 p) (hz_deriv p) (hz'_ge p)
  let u : P → C^∞⟮𝓡∂ 1, normalIioOpens s₀; 𝓘(ℝ), ℝ⟯ := fun p ↦ Classical.choose (hex p)
  have hu_mem (p : P) (s : normalIioOpens s₀) : 0 ≤ u p s ∧ u p s < t₁ :=
    (Classical.choose_spec (hex p)).1 s
  have hu_z (p : P) (s : normalIioOpens s₀) (hlt : u p s < t₁) :
      z p (mkNormalIioR t₁ ht₁ (u p s) hlt) = s.val.val 0 :=
    (Classical.choose_spec (hex p)).2.1 s hlt
  have hu_deriv (p : P) (s : normalIioOpens s₀) (hlt : u p s < t₁) :
      HasDerivWithinAt (realOfNormalIio hs₀ (u p))
        (z' p (mkNormalIioR t₁ ht₁ (u p s) hlt))⁻¹ (Ico 0 s₀) (s.val.val 0) :=
    (Classical.choose_spec (hex p)).2.2 s hlt
  have hu_id (p : P) (hid : ∀ t : normalIioOpens t₁, z p t = t.val.val 0)
      (s : normalIioOpens s₀) : u p s = s.val.val 0 := by
    have h1 := hu_z p s (hu_mem p s).2
    rw [hid, mkNormalIioR_coord ht₁ (hu_mem p s).1 (hu_mem p s).2] at h1
    exact h1
  -- Joint continuity of `(p, s) ↦ u p s`.
  have hz_eval : Continuous (fun q : P × normalIioOpens t₁ ↦ z q.1 q.2) :=
    ContMDiffMap.continuous_eval_manifoldWeakWhitney.comp (hz.prodMap continuous_id)
  have hu_joint : Continuous (fun q : P × normalIioOpens s₀ ↦ u q.1 q.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨p₀, s₀'⟩
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let a₀ : normalIioOpens t₁ := mkNormalIioR t₁ ht₁ (u p₀ s₀') (hu_mem p₀ s₀').2
    have hp_ev : ∀ᶠ p in 𝓝 p₀, |z p a₀ - z p₀ a₀| < c₀ * ε / 2 := by
      have hc : Continuous (fun p : P ↦ |z p a₀ - z p₀ a₀|) :=
        ((hz_eval.comp (continuous_id.prodMk continuous_const)).sub continuous_const).abs
      exact (isOpen_Iio.preimage hc).mem_nhds
        (by simp only [mem_preimage, mem_Iio, sub_self, abs_zero]; positivity)
    have hs_ev : ∀ᶠ s : normalIioOpens s₀ in 𝓝 s₀', |s.val.val 0 - s₀'.val.val 0| < c₀ * ε / 2 := by
      have hc : Continuous (fun s : normalIioOpens s₀ ↦ |s.val.val 0 - s₀'.val.val 0|) :=
        (((EuclideanSpace.proj (0 : Fin 1)).continuous.comp
          (continuous_subtypeVal.comp continuous_subtypeVal)).sub continuous_const).abs
      exact (isOpen_Iio.preimage hc).mem_nhds
        (by simp only [mem_preimage, mem_Iio, sub_self, abs_zero]; positivity)
    obtain ⟨U, hU, hUopen, hUp⟩ := eventually_nhds_iff.1 hp_ev
    obtain ⟨V, hV, hVopen, hVs⟩ := eventually_nhds_iff.1 hs_ev
    refine Filter.mem_of_superset (IsOpen.mem_nhds (hUopen.prod hVopen) ⟨hUp, hVs⟩) ?_
    rintro ⟨p, s⟩ ⟨hpU, hsV⟩
    have h1 := mvt_abs_of_deriv_ge_normalIio ht₁ (hz_deriv p) (hz'_ge p)
      ⟨(hu_mem p s).1, (hu_mem p s).2⟩ ⟨(hu_mem p₀ s₀').1, (hu_mem p₀ s₀').2⟩
    have hzp_s : realOfNormalIio ht₁ (z p) (u p s) = s.val.val 0 := by
      simp only [realOfNormalIio, (hu_mem p s).2, ↓reduceDIte]
      exact hu_z p s (hu_mem p s).2
    have hza₀ : realOfNormalIio ht₁ (z p) (u p₀ s₀') = z p a₀ := by
      simp only [realOfNormalIio, (hu_mem p₀ s₀').2, ↓reduceDIte, a₀]
    have hzp₀ : z p₀ a₀ = s₀'.val.val 0 := hu_z p₀ s₀' (hu_mem p₀ s₀').2
    rw [hzp_s, hza₀] at h1
    have htri : |s.val.val 0 - z p a₀| ≤ |s.val.val 0 - s₀'.val.val 0| + |z p a₀ - z p₀ a₀| := by
      rw [← hzp₀]
      calc |s.val.val 0 - z p a₀| = |(s.val.val 0 - z p₀ a₀) - (z p a₀ - z p₀ a₀)| := by ring_nf
        _ ≤ |s.val.val 0 - z p₀ a₀| + |z p a₀ - z p₀ a₀| := abs_sub _ _
    have hlt : c₀ * |u p s - u p₀ s₀'| < c₀ * ε := by linarith [hU p hpU, hV s hsV]
    change dist (u p s) (u p₀ s₀') < ε
    rw [Real.dist_eq]
    exact lt_of_mul_lt_mul_left hlt hc₀.le
  -- Induction on `m : ℕ` for `C^m` continuity of `u`.
  let um (m : ℕ) : P → C^(m : ℕ∞ω)⟮𝓡∂ 1, normalIioOpens s₀; 𝓘(ℝ), ℝ⟯ :=
    fun p ↦ ⟨u p, (u p).contMDiff.of_le (by simp)⟩
  have hum_cont (m : ℕ) : Continuous (um m) := by
    induction m with
    | zero =>
      rw [ContMDiffMap.continuous_manifoldWeakWhitney_iff_chartIteratedFDeriv]
      intro x k hk
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hk)
      subst hk0
      let toF0 : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 1) [×0]→L[ℝ] ℝ) :=
        (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin 1)) ℝ).symm.toContinuousLinearMap
      have hcont : Continuous (fun q : P × (extChartAt (𝓡∂ 1) x).target ↦
          ContMDiffMap.chartIteratedFDeriv (um 0 q.1) x 0 (by simp) q.2) := by
        have heq : (fun q : P × (extChartAt (𝓡∂ 1) x).target ↦
            ContMDiffMap.chartIteratedFDeriv (um 0 q.1) x 0 (by simp) q.2) =
            fun q ↦ toF0 (u q.1 ((extChartAt (𝓡∂ 1) x).symm q.2)) := by
          funext q; ext w
          rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply]
          simp [toF0, um]
        rw [heq]
        exact toF0.continuous.comp (hu_joint.comp (continuous_fst.prodMk
          (((continuousOn_extChartAt_symm x).domRestrict).comp continuous_snd)))
      exact ContinuousMap.continuous_of_continuous_uncurry _ hcont
    | succ k ih =>
      obtain ⟨U, hU_cont, hU_eq⟩ := continuous_mkNormalIioR_manifoldWeakWhitney ht₁ ih
        (fun p s ↦ (hu_mem p s).1) (fun p s ↦ (hu_mem p s).2)
      let z'k : P → C^(k : ℕ∞ω)⟮𝓡∂ 1, normalIioOpens t₁; 𝓘(ℝ), ℝ⟯ :=
        fun p ↦ ⟨z' p, (z' p).contMDiff.of_le (by simp)⟩
      have hz'k : Continuous z'k :=
        (ContMDiffMap.continuous_mk_of_le_manifoldWeakWhitney
          (n₁ := ∞) (n₂ := (k : ℕ∞ω)) (by simp)).comp hz'
      let comp_k : P → C^(k : ℕ∞ω)⟮𝓡∂ 1, normalIioOpens s₀; 𝓘(ℝ), ℝ⟯ :=
        fun p ↦ (z'k p).comp (U p)
      have hcomp_cont : Continuous comp_k :=
        ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp (hz'k.prodMk hU_cont)
      have hcomp_pos (p : P) (s : normalIioOpens s₀) : comp_k p s ∈ Ioi (0 : ℝ) := by
        change 0 < z' p (U p s)
        exact lt_of_lt_of_le hc₀ (hz'_ge p _)
      let inv_k : P → C^(k : ℕ∞ω)⟮𝓡∂ 1, normalIioOpens s₀; 𝓘(ℝ), ℝ⟯ := fun p ↦
        ⟨fun s ↦ (comp_k p s)⁻¹, fun s ↦
          (contDiffAt_inv ℝ (hcomp_pos p s).ne').contMDiffAt.comp s ((comp_k p).contMDiff s)⟩
      have hinv_cont : Continuous inv_k :=
        ContMDiffMap.continuous_manifoldWeakWhitney_of_apply_eq_of_contDiffOn isOpen_Ioi
          (fun x hx ↦ (contDiffAt_inv ℝ hx.ne').contDiffWithinAt)
          hcomp_cont hcomp_pos (fun _ _ ↦ rfl)
      refine continuous_succ_of_continuous_deriv_normalIio hs₀ hu_joint hinv_cont fun p s ↦ ?_
      have hd := hu_deriv p s (hu_mem p s).2
      have hval : inv_k p s = (z' p (mkNormalIioR t₁ ht₁ (u p s) (hu_mem p s).2))⁻¹ := by
        change (z' p (U p s))⁻¹ = _
        rw [hU_eq p s]
        rfl
      rw [hval]
      exact hd
  refine ⟨u, ?_, hu_mem, hu_z, hu_deriv, hu_id⟩
  rw [ContMDiffMap.continuous_manifoldWeakWhitney_iff_chartIteratedFDeriv]
  intro x k hk
  have hchart := (ContMDiffMap.continuous_chartIteratedFDeriv (n := (k : ℕ∞ω))
    x k le_rfl).comp (hum_cont k)
  exact hchart.congr fun p ↦ ContinuousMap.ext fun z ↦ by
    rw [Function.comp_apply, ContMDiffMap.chartIteratedFDeriv_self_target_apply,
      ContMDiffMap.chartIteratedFDeriv_self_target_apply]
    rfl

end HalfIntervalCalculus

end ExoticS4.CurveCollar
