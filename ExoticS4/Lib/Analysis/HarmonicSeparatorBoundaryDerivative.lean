module

public import ExoticS4.Lib.Analysis.HarmonicSeparatorCriticalPoints
import ExoticS4.Lib.Analysis.RegularSublevelTangentBall
import TauCeti.Analysis.Calculus.Deriv.Slope

/-!
# Transverse derivatives of a harmonic separator

At a regular boundary level, the Hopf sign holds in every strictly inward
direction. The intended application is to the inward collars used to compare cuff markings in the
formalization of Paper X, §2.2, lines 652–656, and §2.4, lines 864–883.
-/

public section

open Filter InnerProductSpace Set
open scoped Topology

namespace ExoticS4

private theorem fderiv_pos_of_strictSublevel {ρ u : ℂ → ℝ} {p v : ℂ}
    (hρ : DifferentiableAt ℝ ρ p) (hu : DifferentiableAt ℝ u p)
    (hle : ∀ᶠ z in 𝓝 p, ρ z < ρ p → u p ≤ u z)
    (hne : fderiv ℝ u p ≠ 0) (hv : fderiv ℝ ρ p v < 0) :
    0 < fderiv ℝ u p v := by
  have hnonneg (w : ℂ) (hw : fderiv ℝ ρ p w < 0) : 0 ≤ fderiv ℝ u p w := by
    by_contra! h
    have hρ' : HasDerivAt (fun t : ℝ ↦ p + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
    have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), ρ (p + t • w) < ρ p := by
      have hρ₀ : HasFDerivAt ρ (fderiv ℝ ρ p) (p + (0 : ℝ) • w) := by
        simpa only [zero_smul, add_zero] using hρ.hasFDerivAt
      simpa only [Function.comp_apply, zero_smul, add_zero] using
        ((hρ₀.comp_hasDerivAt 0 hρ').hasDerivWithinAt.eventually_lt_of_neg hw)
    have hult : ∀ᶠ t in 𝓝[>] (0 : ℝ), u (p + t • w) < u p := by
      have hu₀ : HasFDerivAt u (fderiv ℝ u p) (p + (0 : ℝ) • w) := by
        simpa only [zero_smul, add_zero] using hu.hasFDerivAt
      simpa only [Function.comp_apply, zero_smul, add_zero] using
        ((hu₀.comp_hasDerivAt 0 hρ').hasDerivWithinAt.eventually_lt_of_neg h)
    have hlim : Tendsto (fun t : ℝ ↦ p + t • w) (𝓝[>] 0) (𝓝 p) := by
      simpa only [zero_smul, add_zero] using
        (hρ'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    exact ((hlt.and (hult.and (hlim.eventually hle))).exists.elim
      fun _ ⟨hl, hul, hle'⟩ ↦ hul.not_ge (hle' hl))
  obtain ⟨e, he⟩ : ∃ e, fderiv ℝ u p e < 0 := by
    have hn : ∃ e, fderiv ℝ u p e ≠ 0 := by
      by_contra! h
      exact hne (ContinuousLinearMap.ext h)
    obtain ⟨e, he⟩ := hn
    rcases he.lt_or_gt with he | he
    · exact ⟨e, he⟩
    · exact ⟨-e, by simpa only [map_neg, neg_lt_zero] using he⟩
  by_contra! hv'
  have hc : Continuous (fun t : ℝ ↦ fderiv ℝ ρ p (v + t • e)) :=
    (fderiv ℝ ρ p).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), fderiv ℝ ρ p (v + t • e) < 0 := by
    apply (hc.continuousAt.eventually_lt (g := fun _ ↦ 0) continuousAt_const ?_).filter_mono
      nhdsWithin_le_nhds
    simpa only [zero_smul, add_zero] using hv
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, htρ⟩ := (hpos.and hnear).exists
  have h := hnonneg (v + t • e) htρ
  rw [map_add, map_smul, smul_eq_mul] at h
  exact (not_lt_of_ge h) (add_neg_of_nonpos_of_neg hv' (mul_neg_of_pos_of_neg ht he))

/-- Given a harmonic function `u` on `U` continuous on `closure U` with `u p = 0`, `0 < u` on `U`,
differentiable at `p`, and a local `C²` defining function `ρ` whose strict sublevel near `p` lies
in `U`, the derivative of `u` at `p` is positive in every direction `v` with `fderiv ℝ ρ p v < 0`.
-/
theorem harmonicSeparator_inwardDerivative_pos {U : Set ℂ} {ρ u : ℂ → ℝ} {p v : ℂ}
    (hp : p ∈ closure U) (hρ : ContDiffAt ℝ 2 ρ p)
    (hside : ∀ᶠ z in 𝓝 p, ρ z < ρ p → z ∈ U) (hv : fderiv ℝ ρ p v < 0)
    (hu : HarmonicOnNhd u U) (hc : ContinuousOn u (closure U))
    (hd : DifferentiableAt ℝ u p) (h0 : u p = 0) (hpos : ∀ z ∈ U, 0 < u z) :
    0 < fderiv ℝ u p v := by
  have hreg : fderiv ℝ ρ p ≠ 0 := fun h ↦ hv.ne (by simp [h])
  obtain ⟨c, e, R, hR, he, hpc, hball⟩ :=
    exists_puncturedClosedBall_subset_regularSublevel hρ hreg hside
  have hneg := harmonicSeparator_outwardDerivative_neg hR he hpc hp
    (hball.trans fun _ hz ↦ hz.2 hz.1) hu hc hd h0 hpos
  refine fderiv_pos_of_strictSublevel (hρ.differentiableAt (by norm_num)) hd ?_
    (fun h ↦ hneg.ne (by simp [h])) hv
  filter_upwards [hside] with z hz hzp
  rw [h0]
  exact (hpos z (hz hzp)).le

/-- Given a harmonic function `u` on `U` continuous on `closure U` with `u p = 1`, `u < 1` on `U`,
differentiable at `p`, and a local `C²` defining function `ρ` whose strict sublevel near `p` lies
in `U`, the derivative of `u` at `p` is negative in every direction `v` with `fderiv ℝ ρ p v < 0`.
-/
theorem harmonicSeparator_inwardDerivative_neg {U : Set ℂ} {ρ u : ℂ → ℝ} {p v : ℂ}
    (hp : p ∈ closure U) (hρ : ContDiffAt ℝ 2 ρ p)
    (hside : ∀ᶠ z in 𝓝 p, ρ z < ρ p → z ∈ U) (hv : fderiv ℝ ρ p v < 0)
    (hu : HarmonicOnNhd u U) (hc : ContinuousOn u (closure U))
    (hd : DifferentiableAt ℝ u p) (h1 : u p = 1) (hlt : ∀ z ∈ U, u z < 1) :
    fderiv ℝ u p v < 0 := by
  have h := harmonicSeparator_inwardDerivative_pos hp hρ hside hv
    ((harmonicOnNhd_const 1).sub hu) (continuousOn_const.sub hc) (hd.const_sub 1)
    (by change 1 - u p = 0; rw [h1, sub_self]) fun z hz ↦ sub_pos.mpr (hlt z hz)
  change 0 < fderiv ℝ (fun z ↦ 1 - u z) p v at h
  rwa [fderiv_const_sub, neg_apply, neg_pos] at h

end ExoticS4
