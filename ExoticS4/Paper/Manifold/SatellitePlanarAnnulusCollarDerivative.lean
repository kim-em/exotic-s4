import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import ExoticS4.Lib.Analysis.HarmonicSeparatorBoundaryDerivative

/-!
# Hopf signs along the inward collars of the planar annuli

The negative inverse collar coordinate is a smooth defining function near
the boundary. Its derivative on the inward collar velocity is `-1`
(X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open Filter Function InnerProductSpace Set
open scoped ContDiff Manifold Topology

namespace ExoticS4.KnotBar.Satellite

/-- A smooth partial diffeomorphism from the cylinder to the complex plane
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
abbrev PlanarBicollar :=
  PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) (Circle × ℝ) ℂ ∞

private theorem planarBicollar_definingFunction (b : PlanarBicollar) (hs : b.source = univ)
    {K : Set ℂ} (hside : ∀ z ∈ b.target, z ∈ K ↔ 0 ≤ (b.symm z).2) (w : Circle) :
    let p := b (w, 0)
    let ρ := fun z ↦ -(b.symm z).2
    p ∈ closure (interior K) ∧ ContDiffAt ℝ 2 ρ p ∧
      (∀ᶠ z in 𝓝 p, ρ z < ρ p → z ∈ interior K) ∧
      fderiv ℝ ρ p (deriv (fun t : ℝ ↦ b (w, t)) 0) = -1 := by
  let g (t : ℝ) := b (w, t)
  let p := g 0
  let ρ (z : ℂ) := -(b.symm z).2
  have hsource (t : ℝ) : (w, t) ∈ b.source := hs ▸ mem_univ _
  have htarget (t : ℝ) : g t ∈ b.target := b.map_source (hsource t)
  have hleft (t : ℝ) : b.symm (g t) = (w, t) := b.left_inv (hsource t)
  have hg : ContDiffAt ℝ ∞ g 0 := by
    have hb := b.contMDiffOn.contMDiffAt (b.open_source.mem_nhds (hsource 0))
    exact (hb.comp 0 (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt
  have hρ' : ContDiffAt ℝ ∞ ρ p := by
    have hb := b.symm.contMDiffOn.contMDiffAt (b.open_target.mem_nhds (htarget 0))
    exact (contDiff_neg.comp_contMDiffAt hb.snd).contDiffAt
  have hpos : b.target ∩ (fun z ↦ (b.symm z).2) ⁻¹' Ioi 0 ⊆ interior K := by
    apply interior_maximal
    · exact fun z hz ↦ (hside z hz.1).2 hz.2.le
    · exact (continuous_snd.comp_continuousOn b.symm.contMDiffOn.continuousOn)
        |>.isOpen_inter_preimage b.open_target isOpen_Ioi
  have hρg (t : ℝ) : ρ (g t) = -t := by simp only [ρ, hleft]
  have hderiv : fderiv ℝ ρ p (deriv g 0) = -1 := by
    have hd := (hρ'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      ((hg.differentiableAt (by simp)).hasDerivAt)
    rw [show ρ ∘ g = (fun t : ℝ ↦ -t) from funext hρg] at hd
    exact hd.unique (hasDerivAt_neg 0)
  refine ⟨?_, hρ'.of_le (by simp), ?_, hderiv⟩
  · have hzero : (0 : ℝ) ∈ closure (Ioi 0) := by rw [closure_Ioi]; exact self_mem_Ici
    apply closure_mono (t := interior K) _
      (hg.continuousAt.continuousWithinAt.mem_closure_image hzero)
    rintro z ⟨t, ht, rfl⟩
    exact hpos ⟨htarget t, by simpa only [mem_preimage, hleft] using ht⟩
  · filter_upwards [b.open_target.mem_nhds (htarget 0)] with z hz hlt
    apply hpos ⟨hz, ?_⟩
    change ρ z < ρ p at hlt
    rw [show ρ p = 0 by simpa only [p, neg_zero] using hρg 0] at hlt
    exact neg_neg_iff_pos.mp hlt

/-- Given a global planar bicollar `b` describing `K` locally by `0 ≤ (b.symm z).2` and a
harmonic function `u` on `interior K` continuous on `closure (interior K)`, differentiable
at `b (w, 0)` with value `0`, and strictly positive on `interior K`, its derivative along the
inward collar velocity at `b (w, 0)` is strictly positive
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem planarBicollar_harmonicSeparator_inwardDerivative_pos
    (b : PlanarBicollar) (hs : b.source = univ) {K : Set ℂ}
    (hside : ∀ z ∈ b.target, z ∈ K ↔ 0 ≤ (b.symm z).2) {u : ℂ → ℝ} (w : Circle)
    (hu : HarmonicOnNhd u (interior K)) (hc : ContinuousOn u (closure (interior K)))
    (hd : DifferentiableAt ℝ u (b (w, 0))) (h0 : u (b (w, 0)) = 0)
    (hpos : ∀ z ∈ interior K, 0 < u z) :
    0 < fderiv ℝ u (b (w, 0)) (deriv (fun t : ℝ ↦ b (w, t)) 0) := by
  obtain ⟨hp, hρ, hlocal, hderiv⟩ := planarBicollar_definingFunction b hs hside w
  exact harmonicSeparator_inwardDerivative_pos hp hρ hlocal
    (hderiv.trans_lt (by norm_num)) hu hc hd h0 hpos

/-- Given a global planar bicollar `b` describing `K` locally by `0 ≤ (b.symm z).2` and a
harmonic function `u` on `interior K` continuous on `closure (interior K)`, differentiable
at `b (w, 0)` with value `1`, and strictly less than `1` on `interior K`, its derivative along
the inward collar velocity at `b (w, 0)` is strictly negative
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem planarBicollar_harmonicSeparator_inwardDerivative_neg
    (b : PlanarBicollar) (hs : b.source = univ) {K : Set ℂ}
    (hside : ∀ z ∈ b.target, z ∈ K ↔ 0 ≤ (b.symm z).2) {u : ℂ → ℝ} (w : Circle)
    (hu : HarmonicOnNhd u (interior K)) (hc : ContinuousOn u (closure (interior K)))
    (hd : DifferentiableAt ℝ u (b (w, 0))) (h1 : u (b (w, 0)) = 1)
    (hlt : ∀ z ∈ interior K, u z < 1) :
    fderiv ℝ u (b (w, 0)) (deriv (fun t : ℝ ↦ b (w, t)) 0) < 0 := by
  obtain ⟨hp, hρ, hlocal, hderiv⟩ := planarBicollar_definingFunction b hs hside w
  exact harmonicSeparator_inwardDerivative_neg hp hρ hlocal
    (hderiv.trans_lt (by norm_num)) hu hc hd h1 hlt

end ExoticS4.KnotBar.Satellite
