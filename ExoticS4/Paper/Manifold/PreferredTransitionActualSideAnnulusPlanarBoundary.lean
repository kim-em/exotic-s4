import ExoticS4.Paper.Manifold.PreferredTransitionActualSideHarmonicSeparators
import ExoticS4.Paper.Manifold.PreferredTransitionSideAnnulusPlanarBoundary

/-!
# Planar regular defining functions for cylinder sublevels

Exponential polar coordinates transport regular defining functions from the
target cylinder to the plane. This supplies an auxiliary regularity result for
the annuli used in X, §2.2, lines 649–656, and §2.4, lines 857–875.
-/

open Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold NNReal unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)

open private exists_signed_actualSideAnnulus
  from ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualSideAnnuliAssembly

/-- Given an open embedding of the preferred transition cuff buffer fixing its
zero circle and smooth embedded parametrizations of its two outer levels at
depths `±R`, there is a selected latitude on each side. In signed exponential
polar coordinates its round disk lies in the bounded complementary component of
the corresponding outer Jordan curve. The planar annulus between the two curves
has `C^{2,α}` boundary in orthonormal real coordinates for every `α ≤ 1`.
This regularity result supports the annular constructions in X, §2.2,
lines 649–656, and §2.4, lines 857–875. -/
theorem exists_preferredTransition_actualSideAnnuli_planarRegularBoundary
    {L R : ℝ} (hR : 0 < R) (hRL : R < L)
    {E : preferredTransitionCuffBuffer L → Cylinder} (hE : IsOpenEmbedding E)
    (hE₀ : ∀ (w : Circle) (h₀ : |(0 : ℝ)| < L), E ⟨(w, 0), h₀⟩ = (w, 0))
    (hSmooth : ∀ s : ℝ, s = 1 ∨ s = -1 →
      ∃ f : SmoothEmbedding (𝓡 1) CylinderModel ∞ Circle Cylinder,
        ∀ w, f w = preferredTransitionCuffCoordinates E (w, s * R)) :
    let P := preferredTransitionCuffCoordinates E
    ∃ orientation d : ℝ, (orientation = 1 ∨ orientation = -1) ∧ 0 < d ∧
      (∀ w : Circle, (w, orientation * (-d)) ∈ P '' Prod.snd ⁻¹' Ioo (-R) 0) ∧
      (∀ w : Circle, (w, orientation * d) ∈ P '' Prod.snd ⁻¹' Ioo 0 R) ∧
      ∀ s : ℝ, (s = 1 ∨ s = -1) →
        let C := range (fun w : Circle ↦
          let p := P (w, s * R)
          Real.exp ((s * orientation) * p.2) • (p.1 : ℂ))
        let r := Real.exp d
        let Ω := (filledHull C \ C) \ Metric.closedBall (0 : ℂ) r
        IsJordanCurve C ∧ Metric.closedBall (0 : ℂ) r ⊆ filledHull C \ C ∧
          ∀ α : ℝ≥0, α ≤ 1 →
            (Complex.orthonormalBasisOneI.repr.symm ⁻¹' Ω).HasC2HolderBoundary α := by
  obtain ⟨orientation, d, horientation, hd, hlower, hupper, hl, hu, hneg, hpos⟩ :=
    exists_preferredTransition_actualSideLatitudes hR hRL hE hE₀
  refine ⟨orientation, d, horientation, hd, hlower, hupper, fun s hs ↦ ?_⟩
  have ho (w : Circle) : d < (s * orientation) * (preferredTransitionCuffCoordinates E
      (w, s * R)).2 := by
    rcases hs with rfl | rfl
    · simpa only [one_mul] using hu w
    · simpa only [neg_one_mul, neg_mul, one_mul, neg_neg] using neg_lt_neg (hl w)
  obtain ⟨K, _, _, hdepth, F, hF₀, hF₁⟩ :=
    exists_signed_actualSideAnnulus hR hRL hd hs horientation hE hE₀ hneg hpos ho
  obtain ⟨f, hf⟩ := hSmooth s hs
  have hs₀ : s * orientation ≠ 0 := by
    rcases hs with rfl | rfl <;> rcases horientation with rfl | rfl <;> norm_num
  have hs₂ : (s * orientation) * (s * orientation) = 1 := by
    rcases hs with rfl | rfl <;> rcases horientation with rfl | rfl <;> norm_num
  have hF₁' (w : Circle) : (F (w, 1)).val = (w, (s * orientation)⁻¹ * d) := by
    rw [hF₁, inv_eq_of_mul_eq_one_right hs₂]
  obtain ⟨hC, hsub, _, _, _, _⟩ := planarSideAnnulus_region_of_parametrization F hs₀ hdepth hF₁'
  refine ⟨?_, ?_, fun α hα ↦ ?_⟩
  · simpa only [sideAnnulusPolar, hF₀] using hC
  · simpa only [sideAnnulusPolar, hF₀] using hsub
  · simpa only [hF₀] using preferredTransition_sideAnnulus_planarHolderBoundary F hs₀ hdepth hF₁'
      f (fun w ↦ (hF₀ w).trans (hf w).symm) hα

end ExoticS4.KnotBar.Satellite
