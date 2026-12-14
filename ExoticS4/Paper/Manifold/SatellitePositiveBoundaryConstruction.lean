import ExoticS4.Paper.Manifold.SatellitePositiveBoundaryComparison
import ExoticS4.Paper.Manifold.SatellitePreferredPhaseRelativeAdapter

/-!
# Construction of the positive satellite boundary comparison

The exchanged genus-two marking with reversed self phases is compared to the
intrinsic satellite boundary with its positive self parameters and reversed
preferred exterior parameter. Paper X, §2.2, lines 648–656, specifies the
three marked annuli. Section 2.4, lines 864–883, specifies the two strand
meridians and the exterior circle defined using the preferred longitude.
The equations below give the parametrized comparison for a supplied
preferred smooth exterior cuff.
-/

open TauCeti Set Topology Manifold
open scoped Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CornerRounding.PreferredSmoothCuff

open CutPants DrilledTube StandardMarking BarAtlas

/-- With the self cuffs exchanged and their phases reversed, one boundary
homeomorphism realizes the two positive native self parameters and the
reversed preferred exterior parameter
(X, lines 652–656 and 864–883). -/
theorem exists_positiveSelfPreferredBoundary {p : ℕ} {hp : Odd p}
    (D : PreferredSmoothCuff p hp) (R : ℝ) (hR : 0 < R) :
    let M := orientedGenusTwoMarking.swapSelfCuffs.reverseSelfCuffPhases
    ∃ (H₀ : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp))
      (K : M.carrier ≃ₜ (𝓡∂ 3).boundary (Bar p hp)),
      (∀ w, K (M.cuff 2 w) = D.toContinuousMap w⁻¹) ∧
      (∀ (i : Fin 2) w, physicalBar p hp (K (M.cuff i.castSucc w)).val =
        (threeCuffs p hp longitudeWinding 1 (1-i).castSucc w).val) ∧
      (∀ (i : Fin 2) (w : Circle) (t : ℝ), K (M.cuffCollar i.castSucc (w,t)) =
        H₀ (cuffInclusion (1-i).castSucc (Circle.exp (Real.pi*t)*w⁻¹,-t))) ∧
      ∀ x ∉ cuffInclusion 2 '' (univ ×ˢ Icc (-(R/2)) (R/2)), K x = H₀ x := by
  dsimp only
  obtain ⟨H₀,K,he,hs,hc,ho⟩ := D.exists_swappedPreferredBoundary R hR
  refine ⟨H₀,K,he,fun i w ↦ ?_,fun i w t ↦ ?_,ho⟩
  · rw [GenusTwoMarking.reverseSelfCuffPhases_self]
    have hh := hs i w⁻¹
    rw [inv_inv] at hh
    exact hh
  · rw [GenusTwoMarking.reverseSelfCuffPhases_selfCollar]
    exact hc i _

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CornerRounding.PreferredSmoothCuff

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite CornerRounding

variable (p : ℕ) (hp : Odd p)

/-- Given a preferred smooth cuff `D` and a positive support bound, a boundary
homeomorphism realizes the two positive strand meridians and the reversed
parameter of `D` (Paper X, §2.2, lines 648–656 and §2.4, lines 864–883). -/
theorem nonempty_positiveSatelliteBoundaryComparison (D : PreferredSmoothCuff p hp)
    (r : ℝ) (hr : 0 < r) : Nonempty (PositiveSatelliteBoundaryComparison p hp D) := by
  obtain ⟨_, K, he, hs, _, _⟩ := D.exists_positiveSelfPreferredBoundary r hr
  refine ⟨⟨K, ?_, ?_, he⟩⟩
  · intro w
    exact hs 0 w
  · intro w
    exact hs 1 w

end ExoticS4.KnotBar.Satellite
