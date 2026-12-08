import ExoticS4.Paper.Manifold.CompanionExteriorRetract
import ExoticS4.Paper.Manifold.SatelliteCompanion
import ExoticS4.Paper.Manifold.SatelliteExteriorConnected
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.HomologyLift

/-!
# Reading the preferred longitude from the geometric fiber

The preferred loop of the actual selected companion tube is killed by
every homomorphism to the infinite cyclic group. In the torus-knot
presentation, a null-homologous longitude satisfying the fiber relation
is uniquely determined even when the meridian is first known only up to
its orientation.
-/

open TauCeti TauCeti.HurewiczOne Set Topology Multiplicative

noncomputable section

namespace ExoticS4.KnotBar.Satellite

/-- The selected preferred peripheral loop is killed by every abelian-valued
homomorphism from the fundamental group of the actual companion complement. -/
theorem torusCompanionLongitudeLoop_abelian {H : Type*} [AddCommGroup H] (p : ℕ) (hp : Odd p)
    (f : FundamentalGroup ↥((range (companionKnot p hp))ᶜ)
      ((companionTube (companionKnot p hp)).torusInComplement (1,1)) →* Multiplicative H) :
    f (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (torusCompanionLongitudeLoop p hp))) = 1 := by
  let _ := MarkedSatellite.companion_pathConnected p hp
  let _ := (MarkedSatellite.companionExteriorHomotopyEquiv p hp).pathConnectedSpace
  apply toAdd.injective
  change _ = 0
  rw [← homologyLift_H₁AddEquivHomology_loopClass f,
    (companionTube (companionKnot p hp)).longitudeLoop_nullHomologous, map_zero]

private theorem companionAbelianization_fiber (p : ℕ) :
    companionAbelianization p (companionFiber p) = ofAdd (2 * (p : ℤ)) := by
  rw [companionFiber, map_pow, companionAbelianization_b]
  apply toAdd.injective
  simp [toAdd_pow, two_mul]

/-- The null-homologous preferred longitude is forced by the geometric fiber relation.
Either sign for the meridian in that relation gives the same preferred longitude. -/
theorem companionLongitude_of_fiber_and_abelian (p : ℕ) (hp : Odd p)
    {m l : TorusKnotGroup p} (n : ℤ)
    (hm : m = companionMeridian p ∨ m = (companionMeridian p)⁻¹)
    (hl : companionAbelianization p l = 1)
    (hf : l * m ^ n = companionFiber p) : l = companionLongitude p := by
  have hn : n * (companionAbelianization p m).toAdd = 2 * (p : ℤ) := by
    have h := congrArg (fun x ↦ (companionAbelianization p x).toAdd) hf
    simpa [map_mul, map_zpow, hl, companionAbelianization_fiber, toAdd_zpow,
      zsmul_eq_mul, mul_comm] using h
  have hpow : m ^ n = companionMeridian p ^ (2 * p) := by
    have hc : 2 * (p : ℤ) = ((2 * p : ℕ) : ℤ) := by push_cast; rfl
    rcases hm with rfl | rfl
    · rw [companionAbelianization_meridian hp, toAdd_ofAdd, mul_one] at hn
      rw [hn, hc, zpow_natCast]
    · rw [map_inv, companionAbelianization_meridian hp, toAdd_inv, toAdd_ofAdd,
        mul_neg, mul_one] at hn
      rw [inv_zpow, ← zpow_neg, hn, hc, zpow_natCast]
  calc
    l = (l * m ^ n) * (m ^ n)⁻¹ := by simp
    _ = companionLongitude p := by rw [hf, hpow, companionLongitude]

end ExoticS4.KnotBar.Satellite
