import ExoticS4.Paper.Manifold.GenusTwoSmooth
import ExoticS4.Paper.Manifold.SatelliteBarAtlas

/-!
# Nonsmooth locus of the positive boundary comparison

For a homeomorphism from the marked genus-two surface to the intrinsic boundary
of the satellite bar, the set of target points where the map is not a local
diffeomorphism at the inverse image is closed and compact
(X, lines 652–656 and 864–883).
-/

open TauCeti Set Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite StandardMarking BarAtlas

variable (p : ℕ) (hp : Odd p)

private abbrev IntrinsicBoundary := ↥((𝓡∂ 3).boundary (Bar p hp))
private abbrev Comparison := MarkedSurface ≃ₜ IntrinsicBoundary p hp

/-- Boundary points where the comparison is not a local diffeomorphism at the
inverse image (X, lines 652–656 and 864–883). -/
def positiveBoundaryNonsmoothLocus (K : Comparison p hp) : Set (IntrinsicBoundary p hp) :=
  {y | ¬ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ K (K.symm y)}

/-- Given a homeomorphism `K` from the marked genus-two surface to the intrinsic boundary of the
satellite bar, local smooth invertibility persists on the open domain of a partial diffeomorphism,
so its failure defines a closed target set (X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem isClosed_positiveBoundaryNonsmoothLocus (K : Comparison p hp) :
    IsClosed (positiveBoundaryNonsmoothLocus p hp K) := by
  have hopen : IsOpen {x : MarkedSurface |
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ K x} := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro x hx
    obtain ⟨Φ, hx, he⟩ := hx
    exact Filter.mem_of_superset (Φ.open_source.mem_nhds hx) fun z hz ↦ ⟨Φ, hz, he⟩
  apply isOpen_compl_iff.mp
  rw [positiveBoundaryNonsmoothLocus, compl_ofPred]
  simp only [not_not]
  exact hopen.preimage K.symm.continuous

/-- Given a homeomorphism `K` from the marked genus-two surface to the intrinsic boundary of the
satellite bar, the closed nonsmooth locus is compact in the intrinsic boundary
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem isCompact_positiveBoundaryNonsmoothLocus (K : Comparison p hp) :
    IsCompact (positiveBoundaryNonsmoothLocus p hp K) := by
  have hu := isCompact_univ.image K.continuous
  rw [image_univ, K.surjective.range_eq] at hu
  exact hu.of_isClosed_subset (isClosed_positiveBoundaryNonsmoothLocus p hp K) (subset_univ _)

end ExoticS4.KnotBar.Satellite
