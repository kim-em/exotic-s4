import ExoticS4.Paper.Manifold.FourPlatExteriorRetract
import ExoticS4.Paper.Manifold.MarkedSatelliteGluing

/-!
# Comparing the actual compact companion exterior with its core complement

The companion in X l.956–989 occurs both as the round embedded knot and as a
compact exterior with preferred boundary coordinates. The actual inclusion
is a homotopy equivalence. In particular it induces an equivalence on based
fundamental groups at the preferred boundary basepoint.
-/

open TauCeti Set Topology

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite

open TauCeti.IsSolidTorusLinkNeighborhood

variable (p : ℕ) (hp : Odd p)

private abbrev tube := (companionTube (companionKnot p hp)).collaredTube

private theorem singleTube :
    IsSolidTorusLinkNeighborhood (fun _ : Unit ↦ (companionKnot p hp : Circle → CompanionSphere))
      (fun _ : Unit ↦ tube p hp) where
  neighborhood _ := (companionTube (companionKnot p hp)).collaredTube_isNeighborhood
  pairwiseDisjoint_range := fun i j h ↦ False.elim (h (Subsingleton.elim i j))

private theorem exterior_eq :
    linkExterior (fun _ : Unit ↦ tube p hp) = knotExterior (Φ := tube p hp) :=
  linkExterior_unique _

private theorem complement_eq :
    coreComplement (fun _ : Unit ↦ (companionKnot p hp : Circle → CompanionSphere)) =
      (range (companionKnot p hp))ᶜ := by
  ext x
  simp

/-- The selected compact companion exterior includes into the complement of the embedded
core, by an equivalence whose geometric map is the original point in the sphere. -/
def companionExteriorHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (Companion p hp) ↥((range (companionKnot p hp))ᶜ) := by
  let ex := (singleTube p hp).exterior_deformationRetract
  let r := ex.choose
  let hr := ex.choose_spec
  let f := ContinuousMap.inclusion (singleTube p hp).linkExterior_subset_coreComplement
  let e := ContinuousMap.HomotopyEquiv.ofDeformationRetraction f r hr.1 ⟨hr.2.some.symm.toHomotopy⟩
  exact (Homeomorph.setCongr (exterior_eq p hp).symm).toHomotopyEquiv.trans
    (e.trans (Homeomorph.setCongr (complement_eq p hp)).toHomotopyEquiv)

theorem companionExteriorHomotopyEquiv_apply (x : Companion p hp) :
    (companionExteriorHomotopyEquiv p hp x : CompanionSphere) = x.val :=
  rfl

/-- The actual companion exterior inclusion induces the based group equivalence at each
point of the compact exterior, with its original ambient image as the basepoint. -/
def companionExteriorFundamentalGroupEquiv (x : Companion p hp) :
    FundamentalGroup (Companion p hp) x ≃*
      FundamentalGroup ↥((range (companionKnot p hp))ᶜ) (companionExteriorHomotopyEquiv p hp x) :=
  MulEquiv.ofBijective _ ((companionExteriorHomotopyEquiv p hp).fundamentalGroup_map_bijective x)

end ExoticS4.KnotBar.Satellite.MarkedSatellite
