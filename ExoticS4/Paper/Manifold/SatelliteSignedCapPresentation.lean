import ExoticS4.Paper.Manifold.FourPlatCrossingCompactMeridian
import ExoticS4.Paper.Manifold.SatelliteCapSlopeMarking

/-!
# The signed presentation of the compact satellite exterior

The cap presentation and the measured compact meridian sign give a
based van Kampen comparison preserving both constituent inclusions
(X, lines 953–961, 1009–1027 and 1034–1039).
-/

open TauCeti Multiplicative

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite

open FourPlat

noncomputable section

/-- The path from the spherical cap to the compact marking that simultaneously
compares its meridian and preferred longitude (X, lines 953–961 and 1034–1039). -/
def signedCapConnector :
    Path capTwistBase (exteriorInComplement (boundaryMap 1 (1, 1))) :=
  twistToCrossingParallel.trans capExteriorRead_common_signed_boundary.choose

variable (p : ℕ) (hp : Odd p)

private abbrev S := exteriorTorusCover p hp

variable (e : PathGroup LinkComplement capTwistBase ≃* LinkGroup)
  (hm : e capCrossingMeridian = LinkGroup.mJ⁻¹)
  (hl : e (PathGroup.conjPath twistToCrossingParallel (pathClass crossingDiskParallel)) =
    LinkGroup.lJ)

/-- The cap presentation determines both overlap slopes at one compact connector.
The meridian keeps its measured sign and the preferred longitude is inverted by
the change of fundamental group multiplication convention (X, lines 953–961
and 1034–1039). -/
def signedCapPeripheralMarking :
    PeripheralMarkingOf (S p hp) p (LinkGroup.mJ ^ crossingCompactMeridianSign) LinkGroup.lJ⁻¹ :=
  let hc := exists_companionCover_words p hp
  { linkEquiv := capLinkCoverEquiv p hp e signedCapConnector
    companionEquiv := hc.choose
    link_meridian := by
      rw [capLinkCoverEquiv_meridian, capLinkBoundaryMeridian_eq]
      change e (capExteriorRead signedCapConnector exteriorCrossingRawMeridian) = _
      rw [signedCapConnector, capExteriorRead_common_signed_boundary.choose_spec.1,
        map_zpow, hm, inv_zpow, zpow_neg, inv_inv]
    link_longitude := by
      rw [capLinkCoverEquiv_longitude, signedCapConnector,
        capExteriorRead_common_signed_boundary.choose_spec.2, map_inv, ← crossingParallel_word, hl]
    companion_longitude := hc.choose_spec.1
    companion_meridian := hc.choose_spec.2 }

/-- Based van Kampen for the actual compact satellite exterior with the
cap-calibrated signed slopes (X, lines 953–961 and 1009–1027). -/
def signedCapGroupEquiv :
    FundamentalGroup (Exterior p hp) (S p hp).base ≃*
      GroupOf (LinkGroup.mJ ^ crossingCompactMeridianSign) LinkGroup.lJ⁻¹
        (companionMeridian p) (companionLongitude p) :=
  (signedCapPeripheralMarking p hp e hm hl).groupEquiv

/-- The signed presentation preserves the based link inclusion
(X, lines 953–961 and 1009–1027). -/
theorem signedCapGroupEquiv_link (g : FundamentalGroup _ (S p hp).linkBase) :
    signedCapGroupEquiv p hp e hm hl ((S p hp).fromLink g) =
      link (LinkGroup.mJ ^ crossingCompactMeridianSign) LinkGroup.lJ⁻¹
        (companionMeridian p) (companionLongitude p)
        (capLinkCoverEquiv p hp e signedCapConnector g) :=
  (signedCapPeripheralMarking p hp e hm hl).groupEquiv_link g

/-- The signed presentation preserves the based companion inclusion
(X, lines 953–961 and 1009–1027). -/
theorem signedCapGroupEquiv_companion (g : FundamentalGroup _ (S p hp).companionBase) :
    signedCapGroupEquiv p hp e hm hl ((S p hp).fromCompanion g) =
      companion (LinkGroup.mJ ^ crossingCompactMeridianSign) LinkGroup.lJ⁻¹
        (companionMeridian p) (companionLongitude p)
        ((signedCapPeripheralMarking p hp e hm hl).companionEquiv g) :=
  (signedCapPeripheralMarking p hp e hm hl).groupEquiv_companion g

variable (hs : crossingCompactMeridianSign = -1)

/-- When the compact meridian sign is negative, the inverse-slope marking
gives the positive satellite peripheral marking on the same cover
(X, lines 953–961 and 1034–1039). -/
def positiveCapPeripheralMarking : PeripheralMarking (S p hp) p :=
  let M := signedCapPeripheralMarking p hp e hm hl
  PeripheralMarking.ofInverseLinkSlopes M.linkEquiv M.companionEquiv
    (by simpa only [hs, zpow_neg, zpow_one] using M.link_meridian)
    M.link_longitude M.companion_longitude M.companion_meridian

/-- The signed presentation for negative compact meridian sign gives the
positive satellite presentation by inverting both link slopes
(X, lines 953–961 and 1009–1027). -/
def signedCapToPositive :
    GroupOf (LinkGroup.mJ ^ crossingCompactMeridianSign) LinkGroup.lJ⁻¹
      (companionMeridian p) (companionLongitude p) ≃* SatelliteKnotGroup p :=
  (signedCapGroupEquiv p hp e hm hl).symm.trans
    (positiveCapPeripheralMarking p hp e hm hl hs).groupEquiv

/-- On the exterior the comparison recovers the based equivalence from the
positive peripheral marking (X, lines 953–961 and 1009–1027). -/
theorem signedCapToPositive_groupEquiv (g : FundamentalGroup (Exterior p hp) (S p hp).base) :
    signedCapToPositive p hp e hm hl hs (signedCapGroupEquiv p hp e hm hl g) =
      (positiveCapPeripheralMarking p hp e hm hl hs).groupEquiv g := by
  simp only [signedCapToPositive, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]

/-- Passing to the positive presentation acts by the peripheral involution on
the link constituent (X, lines 953–961 and 1034–1039). -/
theorem signedCapToPositive_link (g : LinkGroup) :
    signedCapToPositive p hp e hm hl hs
      (link (LinkGroup.mJ ^ crossingCompactMeridianSign) LinkGroup.lJ⁻¹
        (companionMeridian p) (companionLongitude p) g) =
      satelliteLinkHom p (LinkGroup.peripheralInversion g) := by
  let M := signedCapPeripheralMarking p hp e hm hl
  have he := signedCapGroupEquiv_link p hp e hm hl (M.linkEquiv.symm g)
  change _ = link (LinkGroup.mJ ^ crossingCompactMeridianSign) LinkGroup.lJ⁻¹
    (companionMeridian p) (companionLongitude p) (M.linkEquiv (M.linkEquiv.symm g)) at he
  rw [MulEquiv.apply_symm_apply] at he
  rw [← he, signedCapToPositive_groupEquiv, PeripheralMarking.groupEquiv_link]
  change satelliteLinkHom p (LinkGroup.peripheralInversion (M.linkEquiv (M.linkEquiv.symm g))) = _
  rw [MulEquiv.apply_symm_apply]

/-- Passing to the positive presentation preserves the companion constituent
(X, lines 953–961 and 1009–1027). -/
theorem signedCapToPositive_companion (g : TorusKnotGroup p) :
    signedCapToPositive p hp e hm hl hs
      (companion (LinkGroup.mJ ^ crossingCompactMeridianSign) LinkGroup.lJ⁻¹
        (companionMeridian p) (companionLongitude p) g) =
      satelliteCompanionHom p g := by
  let M := signedCapPeripheralMarking p hp e hm hl
  have he := signedCapGroupEquiv_companion p hp e hm hl (M.companionEquiv.symm g)
  rw [MulEquiv.apply_symm_apply] at he
  rw [← he, signedCapToPositive_groupEquiv, PeripheralMarking.groupEquiv_companion]
  change satelliteCompanionHom p (M.companionEquiv (M.companionEquiv.symm g)) = _
  rw [MulEquiv.apply_symm_apply]

end

end ExoticS4.KnotBar.Satellite.MarkedSatellite
