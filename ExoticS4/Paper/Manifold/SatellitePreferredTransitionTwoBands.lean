import ExoticS4.Paper.Manifold.SatellitePreferredCollarRimMargin
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionBand
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionGerms

/-!
# The two physical annular bands of the preferred collar transition

One uniformly thin closed band in the original marked cylinder lies
entirely in the preferred smooth collar. The exact transition support
outside this collar is contained in the two compact bands beyond that
inner band, with unchanged reference germs at the outer circles.
-/

open TauCeti Set Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite StandardMarking BarAtlas CornerRounding CutPants DrilledTube

/-- The compact bar atlas used in the preferred transition bands (X, lines 861–867). -/
local instance preferredBandsBarChart (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

local instance preferredBandsBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

local instance preferredBandsBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev BandBoundary (p : ℕ) (hp : Odd p) := ↥((𝓡∂ 3).boundary (Bar p hp))

variable {p : ℕ} {hp : Odd p}

/-- The part of the exact transition support outside the strict smooth
collar is confined to two disjoint compact old cylinder bands. Their
inner circles lie in the preferred smooth collar, and their outer
circles keep the reference germ (X, lines 652–656 and 864–883). -/
theorem ActualPreferredBicollarComparison.exists_two_transition_annularBands
    {T : MarkedSurface ≃ₜ BandBoundary p hp} {R : ℝ} (hR : 0 < R)
    (K : ActualPreferredBicollarComparison p hp T R)
    (hcenter : ∀ w : Circle, T (cuffInclusion 2 (w, 0)) ∈
      smoothCuffSet p hp longitudeWinding) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧
      (∀ q : Circle × ℝ, |q.2| ≤ r →
        T (cuffInclusion 2 q) ∈ K.smoothCollarImage) ∧
      Disjoint (preferredTransitionAnnularBand T (-R) (-r))
        (preferredTransitionAnnularBand T r R) ∧
      (K.transitionSupport ∩ K.smoothCollarImageᶜ ⊆
        preferredTransitionAnnularBand T (-R) (-r) ∪ preferredTransitionAnnularBand T r R) ∧
      ∀ w : Circle, ∀ t : ℝ, |t| = R →
        BoundaryComparisonGermEq K.comparison.homeomorph T (T (cuffInclusion 2 (w, t))) := by
  let f : Circle × ℝ → BandBoundary p hp := T ∘ cuffInclusion 2
  have hf : Continuous f := T.continuous.comp (isOpenEmbedding_cuffInclusion 2).continuous
  have hN : IsOpen (f ⁻¹' K.smoothCollarImage) := K.isOpen_smoothCollarImage.preimage hf
  have hline : (univ : Set Circle) ×ˢ ({0} : Set ℝ) ⊆ f ⁻¹' K.smoothCollarImage := by
    rintro ⟨w, t⟩ ⟨_, ht⟩
    obtain rfl : t = 0 := Set.mem_singleton_iff.mp ht
    exact K.smoothCuffSet_subset_smoothCollarImage (hcenter w)
  obtain ⟨A, B, _, hB, hA, h₀, hAB⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hN hline
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hB 0 (h₀ (by simp))
  let r := min (δ / 2) (R / 2)
  have hr : 0 < r := lt_min (half_pos hδ) (half_pos hR)
  have hrR : r < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  have hinner (q : Circle × ℝ) (hq : |q.2| ≤ r) : f q ∈ K.smoothCollarImage := by
    refine hAB ⟨hA (mem_univ _), hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hq.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
  refine ⟨r, hr, hrR, hinner, disjoint_preferredTransitionAnnularBand T hr, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, ⟨q, hq, rfl⟩, rfl⟩ := K.transitionSupport_properties.2 hy.1
    have hg : r < |q.2| := lt_of_not_ge (fun h ↦ hy.2 (hinner q h))
    change |q.2| < R at hq
    by_cases h : q.2 ≤ 0
    · rw [abs_of_nonpos h] at hq hg
      exact Or.inl ⟨q, ⟨mem_univ _, ⟨by linarith, by linarith⟩⟩, rfl⟩
    · rw [abs_of_nonneg (le_of_not_ge h)] at hq hg
      exact Or.inr ⟨q, ⟨mem_univ _, ⟨hg.le, hq.le⟩⟩, rfl⟩
  · intro w t ht
    apply K.germ_of_not_mem_transitionSupport
    intro hy
    obtain ⟨x, ⟨q, hq, rfl⟩, he⟩ := K.transitionSupport_properties.2 hy
    have h : q = (w, t) := (isOpenEmbedding_cuffInclusion 2).injective (T.injective he)
    subst q
    change |t| < R at hq
    exact (ne_of_lt hq) ht

end ExoticS4.KnotBar.Satellite
