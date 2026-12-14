import ExoticS4.Paper.Manifold.SatellitePreferredTransitionGerms
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionTransportedBands

/-!
# Nonsmooth locus outside the signed source annuli

The combined comparison has the rim-corrected germ outside the transported closed
band. Inside that band, the strict central strip has the smooth preferred germ
off the rim support (X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open TauCeti Set Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite StandardMarking BarAtlas CornerRounding CutPants DrilledTube

variable {p : ℕ} {hp : Odd p}

/-- The compact bar atlas used in the preferred boundary comparison
(X, §2.4, lines 857–860). -/
local instance residualBarCharts : ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) :=
  barChartedSpace p hp

/-- The smooth structure of the compact bar (X, §2.4, lines 857–860). -/
local instance residualBarManifold : IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) :=
  barIsManifold p hp

/-- The induced boundary smooth structure (X, §2.4, lines 857–860). -/
local instance residualBoundaryManifold :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev Boundary := ↥((𝓡∂ 3).boundary (Bar p hp))
private abbrev Comparison := MarkedSurface ≃ₜ Boundary (p := p) (hp := hp)

/-- Given a preferred bicollar comparison `K` relative to `T`, a combined comparison
`Q` postcomposed with `T.symm.trans T'`, a closed rim support `F` off which `T'`
agrees with `T`, and a strict central strip `|t| < r` (`0 < r < R`, `r < K.radius`)
whose collar image avoids `F`, the nonsmooth locus of `Q` off the two signed annuli
is exactly the nonsmooth locus of `T'` outside its transported closed band
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem combinedPreferredTransition_nonsmooth_diff_of_transportedBand
    {T T' : Comparison (p := p) (hp := hp)} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (K : ActualPreferredBicollarComparison p hp T R)
    (hrK : r < K.radius)
    (Q : PositiveSatelliteBoundaryComparison p hp (preferredSmoothCuff p hp))
    (hQ : Q.homeomorph = K.comparison.homeomorph.trans (T.symm.trans T'))
    {F : Set Boundary} (hF : IsClosed F) (hfix : EqOn T' T (T ⁻¹' F)ᶜ)
    (hcentral : ∀ (w : Circle) (t : ℝ), |t| < r → (K.collar (w, t)).val ∉ F) :
    let S := preferredTransitionAnnularBand T' (-R) R
    let B := preferredTransitionAnnularBand Q.homeomorph (-R) (-r) ∪
      preferredTransitionAnnularBand Q.homeomorph r R
    positiveBoundaryNonsmoothLocus p hp Q.homeomorph \ B =
      positiveBoundaryNonsmoothLocus p hp T' \ S := by
  let A := T.symm.trans T'
  let S := preferredTransitionAnnularBand T' (-R) R
  let B := preferredTransitionAnnularBand Q.homeomorph (-R) (-r) ∪
    preferredTransitionAnnularBand Q.homeomorph r R
  change positiveBoundaryNonsmoothLocus p hp Q.homeomorph \ B =
    positiveBoundaryNonsmoothLocus p hp T' \ S
  obtain ⟨hQS, hAS⟩ := combinedPreferredTransition_transportedClosedBand_of_le
    (L := R) le_rfl K Q hQ
  have hband : preferredTransitionAnnularBand Q.homeomorph (-R) R = S := hQS.trans hAS
  have hBS : B ⊆ S := by
    rw [← hband]
    refine union_subset ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨q, ⟨hq.1, hq.2.1, hq.2.2.trans (by linarith)⟩, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨q, ⟨hq.1, (by linarith : -R ≤ r).trans hq.2.1, hq.2.2⟩, rfl⟩
  have houter (y : Boundary) (hy : y ∉ S) : BoundaryComparisonGermEq Q.homeomorph T' y := by
    have hs : A.symm y ∉ K.transitionSupport := by
      intro hs
      obtain ⟨_, ⟨q, hq, rfl⟩, he⟩ := K.transitionSupport_properties.2 hs
      apply hy
      change y ∈ preferredTransitionAnnularBand T' (-R) R
      rw [← hAS]
      exact ⟨A.symm y, ⟨q, ⟨mem_univ _, abs_le.mp (show |q.2| < R from hq).le⟩, he⟩,
        A.apply_symm_apply y⟩
    have hT : T.trans A = T' := by
      apply Homeomorph.ext
      intro x
      change T' (T.symm (T x)) = T' x
      rw [T.symm_apply_apply]
    obtain ⟨hpre, hEq⟩ := K.germ_of_not_mem_transitionSupport hs
    have hgerm : BoundaryComparisonGermEq (K.comparison.homeomorph.trans A) (T.trans A) y := by
      refine ⟨hpre, ?_⟩
      filter_upwards [hEq] with x hx
      exact congrArg A hx
    rw [hT] at hgerm
    rw [hQ]
    exact hgerm
  have hext (w : Circle) (t : ℝ) (ht : |t| < r) :
      Q.homeomorph (positiveSatelliteBoundaryMarking.cuffCollar 2 (w, t)) =
        (K.collar (w, -t)).val := by
    have hc : K.comparison.homeomorph (positiveSatelliteBoundaryMarking.cuffCollar 2 (w, t)) =
        (K.collar (w, -t)).val :=
      K.external_collar w t (ht.trans hrK).le
    have hmiss : (K.collar (w, -t)).val ∉ F := hcentral w (-t) (by rwa [abs_neg])
    have hTinv : T.symm (K.collar (w, -t)).val ∈ (T ⁻¹' F)ᶜ := by
      simpa only [mem_compl_iff, mem_preimage, T.apply_symm_apply] using hmiss
    rw [hQ]
    change T' (T.symm (K.comparison.homeomorph
      (positiveSatelliteBoundaryMarking.cuffCollar 2 (w, t)))) = (K.collar (w, -t)).val
    rw [hc, hfix hTinv, T.apply_symm_apply]
  have hcenter (q : Circle × ℝ) (hq : |q.2| < r) :
      (K.collar (q.1⁻¹, q.2)).val ∉ positiveBoundaryNonsmoothLocus p hp Q.homeomorph := by
    let C := K.comparison.homeomorph
    let x := positiveSatelliteBoundaryMarking.cuffCollar 2 (q.1⁻¹, -q.2)
    have hdepth : |(-q.2 : ℝ)| < r := by simpa only [abs_neg] using hq
    have he : Q.homeomorph x = (K.collar (q.1⁻¹, q.2)).val := by
      simpa only [x, neg_neg] using hext q.1⁻¹ (-q.2) hdepth
    have hc : C x = (K.collar (q.1⁻¹, q.2)).val := by
      simpa only [x, neg_neg] using K.external_collar q.1⁻¹ (-q.2) (hdepth.trans hrK).le
    have hlocal : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ C x :=
      K.external_local_at_cuff (q.1⁻¹, -q.2) (hdepth.trans hrK)
    have hmiss : C x ∈ Fᶜ := by
      rw [hc]
      exact hcentral q.1⁻¹ q.2 hq
    have hgerm : (Q.homeomorph : MarkedSurface → Boundary) =ᶠ[𝓝 x] C := by
      have hU : IsOpen (C ⁻¹' Fᶜ) := hF.isOpen_compl.preimage C.continuous
      filter_upwards [hU.mem_nhds hmiss] with z hz
      have hAz : A (C z) = C z := by
        change T' (T.symm (C z)) = C z
        have hz' : T.symm (C z) ∈ (T ⁻¹' F)ᶜ := by
          simpa only [mem_compl_iff, mem_preimage, T.apply_symm_apply] using hz
        rw [hfix hz', T.apply_symm_apply]
      rw [hQ]
      exact hAz
    rw [← he]
    change ¬ ¬ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ Q.homeomorph
      (Q.homeomorph.symm (Q.homeomorph x))
    rw [Q.homeomorph.symm_apply_apply]
    exact fun hn ↦ hn (hlocal.congr_of_eventuallyEq hgerm)
  ext y
  constructor
  · rintro ⟨hy, hyB⟩
    have hyS : y ∉ S := by
      rw [← hband]
      rintro ⟨q, hq, rfl⟩
      by_cases hneg : q.2 ≤ -r
      · exact hyB (Or.inl ⟨q, ⟨hq.1, hq.2.1, hneg⟩, rfl⟩)
      by_cases hpos : r ≤ q.2
      · exact hyB (Or.inr ⟨q, ⟨hq.1, hpos, hq.2.2⟩, rfl⟩)
      have hq' := abs_lt.mpr ⟨lt_of_not_ge hneg, lt_of_not_ge hpos⟩
      have he := hext q.1⁻¹ (-q.2) (by rwa [abs_neg])
      rw [GenusTwoMarking.reverseSelfCuffPhases_externalCollar,
        GenusTwoMarking.swapSelfCuffs_cuffCollar_two, inv_inv, neg_neg] at he
      exact hcenter q hq' (he ▸ hy)
    exact ⟨fun h ↦ hy ((houter y hyS).isLocalDiffeomorphAt_iff.mpr h), hyS⟩
  · rintro ⟨hy, hyS⟩
    exact ⟨fun h ↦ hy ((houter y hyS).isLocalDiffeomorphAt_iff.mp h), fun h ↦ hyS (hBS h)⟩

end ExoticS4.KnotBar.Satellite
