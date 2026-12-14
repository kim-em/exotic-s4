import ExoticS4.Paper.Manifold.GenusTwoSurface
import ExoticS4.Paper.Manifold.SatelliteBarAtlas

/-!
# Signed annular bands of the preferred collar transition

The standard exterior cuff cylinder determines compact annular bands in the
marked boundary of the satellite bar. Bands separated by a positive distance
from the central circle on opposite sides have disjoint images
(X, lines 652–656 and 864–883).
-/

open TauCeti Set Topology Manifold
open scoped Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite StandardMarking BarAtlas

private abbrev BandBoundary (p : ℕ) (hp : Odd p) := ↥((𝓡∂ 3).boundary (Bar p hp))

variable {p : ℕ} {hp : Odd p}

/-- The reference image of a closed annular band between two signed heights
of the standard exterior cuff cylinder (X, lines 652–656 and 864–883). -/
def preferredTransitionAnnularBand (T : MarkedSurface ≃ₜ BandBoundary p hp)
    (a b : ℝ) : Set (BandBoundary p hp) :=
  (T ∘ cuffInclusion 2) '' ((univ : Set Circle) ×ˢ Icc a b)

/-- Given a boundary comparison `T`, each signed reference band is compact
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem isCompact_preferredTransitionAnnularBand (T : MarkedSurface ≃ₜ BandBoundary p hp)
    (a b : ℝ) : IsCompact (preferredTransitionAnnularBand T a b) :=
  (isCompact_univ.prod isCompact_Icc).image
    (T.continuous.comp (isOpenEmbedding_cuffInclusion 2).continuous)

/-- Given a boundary comparison `T` and `0 < r`, the signed reference bands for `[-R, -r]` and
`[r, R]` are disjoint (X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem disjoint_preferredTransitionAnnularBand (T : MarkedSurface ≃ₜ BandBoundary p hp)
    {r R : ℝ} (hr : 0 < r) :
    Disjoint (preferredTransitionAnnularBand T (-R) (-r))
      (preferredTransitionAnnularBand T r R) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨q, hq, rfl⟩ ⟨v, hv, he⟩
  have h : v = q := (isOpenEmbedding_cuffInclusion 2).injective (T.injective he)
  subst v
  exact (not_le_of_gt (show -r < r by linarith)) (hv.2.1.trans hq.2.2)

end ExoticS4.KnotBar.Satellite
