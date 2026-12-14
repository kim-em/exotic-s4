import TauCeti.Analysis.Complex.Conformal.Jordan.Approach
import TauCeti.Analysis.Complex.Conformal.Jordan.Domain
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.Order

/-! # Harmonic peak functions for Jordan domains and round holes

The peak functions provide barriers for the Dirichlet problem on the side annuli
associated to the cuff marking in X, §2.2, lines 652–656, and §2.4, lines 864–883. -/

open ComplexConjugate Function InnerProductSpace Metric Set Topology TauCeti

namespace ExoticS4.KnotBar.Satellite

/-- Given a bounded Jordan domain, the inverse Riemann map is holomorphic in the domain
and extends continuously and injectively to its closure, taking the frontier to the
unit circle. This uses Carathéodory's boundary correspondence
(`TauCeti.Analysis.Complex.Conformal.Jordan.Approach`, lines 222–232). -/
private theorem exists_inverseRiemannMap_continuousOn_closure {U : Set ℂ}
    (hU : IsJordanDomain U) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ ContinuousOn f (closure U) ∧
      InjOn f (closure U) ∧ MapsTo f (closure U) (closedBall 0 1) ∧
      MapsTo f (frontier U) (sphere 0 1) := by
  classical
  obtain ⟨g, -, hgd, hgb, e, he⟩ :=
    exists_homeomorph_closedBall_closure_of_isJordanCurve_frontier
      hU.isOpen hU.isConnected hU.isBounded hU.isJordanCurve_frontier
  let f (z : ℂ) : ℂ := if h : z ∈ closure U then (e.symm ⟨z, h⟩ : ℂ) else 0
  have hf (z : closure U) : f z = (e.symm z : ℂ) := dite_eq_left z.property
  have hfg (z : closure U) : g (f z) = z := by
    rw [hf z, ← he, e.apply_symm_apply]
  have hmaps : MapsTo f (closure U) (closedBall 0 1) := by
    intro z hz
    rw [hf ⟨z, hz⟩]
    exact (e.symm ⟨z, hz⟩).property
  have hd : DifferentiableOn ℂ (invFunOn g (ball 0 1)) (g '' ball 0 1) :=
    DifferentiableOn.invFunOn hgd isOpen_ball hgb.injOn
  rw [hgb.image_eq] at hd
  refine ⟨f, hd.congr ?_, continuousOn_iff_continuous_domRestrict.mpr ?_, ?_, hmaps, ?_⟩
  · intro z hz
    obtain ⟨w, hw, hgw⟩ := hgb.surjOn hz
    have hcl := subset_closure hz
    have hfz : f z = w := by
      have heq : e ⟨w, ball_subset_closedBall hw⟩ = ⟨z, hcl⟩ :=
        Subtype.ext ((he ⟨w, ball_subset_closedBall hw⟩).trans hgw)
      rw [hf ⟨z, hcl⟩, ← heq, e.symm_apply_apply]
    rw [hfz, ← hgw, hgb.injOn.leftInvOn_invFunOn hw]
  · exact (continuous_subtypeVal.comp e.symm.continuous).congr fun z ↦ (hf z).symm
  · intro z hz w hw hzw
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext
      ((hf ⟨z, hz⟩).symm.trans (hzw.trans (hf ⟨w, hw⟩)))))
  · intro z hz
    have hz' : z ∈ closure U := frontier_subset_closure hz
    have heq : g (f z) = z := hfg ⟨z, hz'⟩
    rw [frontier, hU.isOpen.interior_eq] at hz
    rw [← closedBall_sdiff_ball]
    exact ⟨hmaps hz', fun hin ↦ hz.2 (heq ▸ hgb.mapsTo hin)⟩

/-- Given a point of the closed unit disk distinct from `1`, its real part is less than `1`. -/
private theorem re_lt_one_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) (hne : z ≠ 1) :
    z.re < 1 := by
  refine ((Complex.re_le_norm z).trans hz).lt_of_ne (fun he ↦ hne ?_)
  have hn : ‖z‖ = 1 := le_antisymm hz (he ▸ Complex.re_le_norm z)
  apply Complex.ext he
  simp only [Complex.one_im]
  exact Complex.abs_re_eq_norm.mp (by rw [he, hn, abs_one])

/-- Given a holomorphic map on an open set with a continuous injective extension from its
closure into the closed unit disk, take a point of the closure that maps to the unit circle.
Subtracting the real part of the rotated map from `1` gives a harmonic function continuous
on the closure, zero at the prescribed point and positive everywhere else in the closure. -/
theorem exists_harmonic_peak_function {U : Set ℂ} {f : ℂ → ℂ} {ξ : ℂ}
    (hU : IsOpen U) (hξ : ξ ∈ closure U) (hd : DifferentiableOn ℂ f U)
    (hc : ContinuousOn f (closure U)) (hi : InjOn f (closure U))
    (hm : MapsTo f (closure U) (closedBall 0 1)) (hξf : f ξ ∈ sphere (0 : ℂ) 1) :
    ∃ w : ℂ → ℝ, HarmonicOnNhd w U ∧ ContinuousOn w (closure U) ∧ w ξ = 0 ∧
      ∀ z ∈ closure U, z ≠ ξ → 0 < w z := by
  let w (z : ℂ) := 1 - (conj (f ξ) * f z).re
  have hnξ : ‖f ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξf
  have hξne : f ξ ≠ 0 := by intro he; simp [he] at hnξ
  have hmul : conj (f ξ) * f ξ = 1 := by
    rw [Complex.conj_mul', hnξ]
    norm_num
  have hh : HarmonicOnNhd (fun z ↦ (conj (f ξ) * f z).re) U := by
    intro z hz
    have hd' : DifferentiableOn ℂ (fun z ↦ conj (f ξ) * f z) U :=
      (differentiableOn_const (c := conj (f ξ))).mul hd
    exact (hd'.analyticOnNhd hU z hz).harmonicAt_re
  refine ⟨w, (harmonicOnNhd_const 1).sub hh, continuousOn_const.sub ?_, ?_, ?_⟩
  · exact Complex.continuous_re.comp_continuousOn (continuousOn_const.mul hc)
  · change 1 - (conj (f ξ) * f ξ).re = 0
    rw [hmul, Complex.one_re, sub_self]
  · intro z hz hne
    have hn : ‖conj (f ξ) * f z‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_conj, hnξ, one_mul]
      exact mem_closedBall_zero_iff.mp (hm hz)
    have hprod : conj (f ξ) * f z ≠ 1 := by
      intro he
      exact hne (hi hz hξ (mul_left_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr hξne)
        (he.trans hmul.symm)))
    exact sub_pos.mpr (re_lt_one_of_norm_le_one hn hprod)

/-- Given a bounded Jordan domain and a point of its frontier, the inverse Riemann map
gives a harmonic function continuous on the closure, zero at the prescribed point
and positive everywhere else in the closure. -/
theorem exists_harmonic_peak_function_of_isJordanDomain {U : Set ℂ} {ξ : ℂ}
    (hU : IsJordanDomain U) (hξ : ξ ∈ frontier U) :
    ∃ w : ℂ → ℝ, HarmonicOnNhd w U ∧ ContinuousOn w (closure U) ∧ w ξ = 0 ∧
      ∀ z ∈ closure U, z ≠ ξ → 0 < w z := by
  obtain ⟨f, hd, hc, hi, hm, hf⟩ := exists_inverseRiemannMap_continuousOn_closure hU
  exact exists_harmonic_peak_function hU.isOpen (frontier_subset_closure hξ) hd hc hi hm (hf hξ)

/-- Given an open set whose closure avoids the open disk of radius `r > 0` about zero
and meets the circle of radius `r` at a prescribed point, the map `z ↦ r / z` gives a
harmonic function continuous on the closure, zero at that point and positive everywhere
else in the closure. -/
theorem exists_harmonic_peak_function_of_round_hole {U : Set ℂ} {ξ : ℂ} {r : ℝ}
    (hU : IsOpen U) (hr : 0 < r) (hsub : closure U ⊆ (ball (0 : ℂ) r)ᶜ)
    (hξ : ξ ∈ closure U) (hξr : ξ ∈ sphere (0 : ℂ) r) :
    ∃ w : ℂ → ℝ, HarmonicOnNhd w U ∧ ContinuousOn w (closure U) ∧ w ξ = 0 ∧
      ∀ z ∈ closure U, z ≠ ξ → 0 < w z := by
  let f (z : ℂ) : ℂ := (r : ℂ) / z
  have hlower (z : ℂ) (hz : z ∈ closure U) : r ≤ ‖z‖ :=
    le_of_not_gt (fun hn ↦ hsub hz (mem_ball_zero_iff.mpr hn))
  have hne (z : ℂ) (hz : z ∈ closure U) : z ≠ 0 := norm_pos_iff.mp (hr.trans_le (hlower z hz))
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hf_norm (z : ℂ) : ‖f z‖ = r / ‖z‖ := by
    change ‖(r : ℂ) / z‖ = _
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  refine exists_harmonic_peak_function (f := f) hU hξ ?_ ?_ ?_ ?_ ?_
  · exact (differentiableOn_const (c := (r : ℂ))).div differentiableOn_id
      (fun z hz ↦ hne z (subset_closure hz))
  · exact continuousOn_const.div continuousOn_id hne
  · intro z _ w _ hzw
    simp only [f, div_eq_mul_inv] at hzw
    exact inv_injective (mul_left_cancel₀ hrc hzw)
  · intro z hz
    rw [mem_closedBall_zero_iff, hf_norm]
    exact (div_le_one (hr.trans_le (hlower z hz))).mpr (hlower z hz)
  · rw [mem_sphere_zero_iff_norm, hf_norm, mem_sphere_zero_iff_norm.mp hξr, div_self hr.ne']

end ExoticS4.KnotBar.Satellite
