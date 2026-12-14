import ExoticS4.Paper.Manifold.SatelliteBoundaryComparisonGerm
import ExoticS4.Paper.Manifold.SatellitePositiveBoundaryNonsmoothLocus
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionSupport

/-!
# Germs of the preferred exterior transition

The preferred comparison agrees with the reference comparison as a germ off the
physical transition support. Its nonsmooth locus is contained in the union of
that support and the reference nonsmooth locus, outside the strict smooth collar
(X, lines 652–656 and 864–883).
-/

open TauCeti Set Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite StandardMarking BarAtlas CutPants CornerRounding DrilledTube

/-- The compact bar atlas used in the preferred exterior transition
(X, lines 652–656 and 864–883). -/
local instance preferredTransitionBarChart (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

local instance preferredTransitionBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

local instance preferredTransitionBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev TransitionBoundary (p : ℕ) (hp : Odd p) := ↥((𝓡∂ 3).boundary (Bar p hp))

variable {p : ℕ} {hp : Odd p} {T : MarkedSurface ≃ₜ TransitionBoundary p hp} {R : ℝ}

/-- Given a preferred exterior bicollar comparison `K` relative to `T` and a boundary
point outside its physical transition support, both comparisons have the same inverse
image and agree on a neighborhood of it (X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem ActualPreferredBicollarComparison.germ_of_not_mem_transitionSupport
    (K : ActualPreferredBicollarComparison p hp T R) {y : TransitionBoundary p hp}
    (hy : y ∉ K.transitionSupport) :
    BoundaryComparisonGermEq K.comparison.homeomorph T y := by
  let C := K.comparison.homeomorph
  let M := {x : MarkedSurface | C x ≠ T x}
  have hx : T.symm y ∉ closure M := by
    intro hm
    exact hy ⟨T.symm y, hm, T.apply_symm_apply _⟩
  have he : C (T.symm y) = T (T.symm y) := by
    by_contra hn
    exact hx (subset_closure hn)
  have hpre : C.symm y = T.symm y := C.symm_apply_eq.mpr (he.trans (T.apply_symm_apply _)).symm
  refine ⟨hpre, ?_⟩
  change (C : MarkedSurface → TransitionBoundary p hp) =ᶠ[𝓝 (C.symm y)] T
  rw [hpre]
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
    (show T.symm y ∈ (closure M)ᶜ from hx)] with x hx'
  by_contra hn
  exact hx' (subset_closure hn)

/-- The smooth image of the strict smaller exterior collar with the preferred
phase and signed depth (X, lines 652–656 and 864–883). -/
def ActualPreferredBicollarComparison.smoothCollarImage
    (K : ActualPreferredBicollarComparison p hp T R) : Set (TransitionBoundary p hp) :=
  {y | ∃ q : Circle × ℝ, |q.2| < K.radius ∧ (K.collar q).val = y}

/-- Given a preferred exterior bicollar comparison `K` relative to `T`, its strict smooth
collar image is open (X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem ActualPreferredBicollarComparison.isOpen_smoothCollarImage
    (K : ActualPreferredBicollarComparison p hp T R) : IsOpen K.smoothCollarImage := by
  let V : Set (Circle × ℝ) := {q | |q.2| < K.radius}
  have hV : IsOpen V := isOpen_Iio.preimage continuous_snd.abs
  change IsOpen ((Subtype.val ∘ K.collar) '' V)
  exact (K.image.isOpen.isOpenEmbedding_subtypeVal.isOpenMap.comp
    K.collar.toHomeomorph.isOpenMap) _ hV

/-- Given a preferred exterior bicollar comparison `K` relative to `T`, the rounded exterior
cuff is contained in its strict smooth collar image
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem ActualPreferredBicollarComparison.smoothCuffSet_subset_smoothCollarImage
    (K : ActualPreferredBicollarComparison p hp T R) :
    smoothCuffSet p hp longitudeWinding ⊆ K.smoothCollarImage := by
  intro y hy
  rw [← (preferredSmoothCuff p hp).range_toContinuousMap] at hy
  obtain ⟨w, rfl⟩ := hy
  refine ⟨(w⁻¹, 0), by simpa using K.radius_pos, ?_⟩
  have hc := K.external_collar w⁻¹ 0 (by simpa using K.radius_pos.le)
  rw [neg_zero] at hc
  have he := K.comparison.external w⁻¹
  rw [inv_inv] at he
  exact hc.symm.trans he

private theorem ActualPreferredBicollarComparison.local_at_smoothCollarImage
    (K : ActualPreferredBicollarComparison p hp T R) {y : TransitionBoundary p hp}
    (hy : y ∈ K.smoothCollarImage) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ K.comparison.homeomorph
      (K.comparison.homeomorph.symm y) := by
  obtain ⟨⟨w, t⟩, ht, rfl⟩ := hy
  have hq : |(-t : ℝ)| < K.radius := by simpa only [abs_neg] using ht
  have he := K.external_collar w (-t) hq.le
  rw [neg_neg] at he
  have hpre := K.comparison.homeomorph.eq_symm_apply.mpr he
  rw [← hpre]
  exact K.external_local_at_cuff (w, -t) hq

/-- Given a preferred exterior bicollar comparison `K` relative to `T`, its nonsmooth locus
is contained in the union of the reference nonsmooth locus and the physical transition support,
with the strict smooth collar image removed (X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem ActualPreferredBicollarComparison.nonsmooth_subset_reference_union_transition
    (K : ActualPreferredBicollarComparison p hp T R) :
    positiveBoundaryNonsmoothLocus p hp K.comparison.homeomorph ⊆
      (positiveBoundaryNonsmoothLocus p hp T ∪ K.transitionSupport) ∩
        K.smoothCollarImageᶜ := by
  classical
  intro y hy
  refine ⟨?_, fun hc ↦ hy (K.local_at_smoothCollarImage hc)⟩
  by_cases hs : y ∈ K.transitionSupport
  · exact Or.inr hs
  · exact Or.inl (fun hT ↦
      hy ((K.germ_of_not_mem_transitionSupport hs).isLocalDiffeomorphAt_iff.mpr hT))

end ExoticS4.KnotBar.Satellite
