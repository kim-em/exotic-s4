import ExoticS4.Paper.Manifold.FourPlatCrossingCompactMeridian
import ExoticS4.Paper.Manifold.SatelliteCapSlopeMarking

/-!
# The signed presentation of the compact satellite exterior

Given a cap-based presentation and its crossing-circle meridian and longitude
images, the compact boundary comparison identifies the two link-side slopes
at the same basepoint. Based van Kampen gives the signed amalgamated product
with both constituent inclusions (X, lines 947–961 and 1009–1039).
-/

open TauCeti Multiplicative

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite

open FourPlat

noncomputable section

/-- The path from the spherical cap basepoint to the compact boundary basepoint
used for both crossing-circle slopes (X, lines 947–958 and 1027–1039). -/
def signedCapBasepointPath :
    Path capTwistBase (exteriorInComplement (boundaryMap 1 (1, 1))) :=
  twistToCrossingParallel.trans capExteriorRead_common_signed_boundary.choose

variable (p : ℕ) (hp : Odd p)

private abbrev S := exteriorTorusCover p hp

variable (e : PathGroup LinkComplement capTwistBase ≃* LinkGroup)
  (hm : e capCrossingMeridian = LinkGroup.mJ⁻¹)
  (hl : e (PathGroup.conjPath twistToCrossingParallel (pathClass crossingDiskParallel)) =
    LinkGroup.lJ)

/-- Given a cap-based equivalence sending the cap meridian to `m_J⁻¹` and the
based disk parallel to `l_J`, the first link slope is `m_J` raised to the compact
meridian sign and the second is `l_J⁻¹`. Both comparisons use the same path to
the compact boundary basepoint (X, lines 947–961 and 1027–1039). -/
def signedCapPeripheralMarking :
    PeripheralMarkingOf (S p hp) p (LinkGroup.mJ ^ crossingCompactMeridianSign) LinkGroup.lJ⁻¹ :=
  let hc := exists_companionCover_words p hp
  { linkEquiv := capLinkCoverEquiv p hp e signedCapBasepointPath
    companionEquiv := hc.choose
    link_meridian := by
      rw [capLinkCoverEquiv_meridian, capLinkBoundaryMeridian_eq]
      change e (capExteriorRead signedCapBasepointPath exteriorCrossingRawMeridian) = _
      rw [signedCapBasepointPath, capExteriorRead_common_signed_boundary.choose_spec.1,
        map_zpow, hm, inv_zpow, zpow_neg, inv_inv]
    link_longitude := by
      rw [capLinkCoverEquiv_longitude, signedCapBasepointPath,
        capExteriorRead_common_signed_boundary.choose_spec.2, map_inv, ← crossingParallel_word, hl]
    companion_longitude := hc.choose_spec.1
    companion_meridian := hc.choose_spec.2 }

/-- Given the cap-based equivalence and its two cap slope images, based van
Kampen identifies the compact satellite exterior group with the amalgamated
product for the signed link slopes (X, lines 947–961 and 1009–1039). -/
def signedCapGroupEquiv :
    FundamentalGroup (Exterior p hp) (S p hp).base ≃*
      GroupOf (LinkGroup.mJ ^ crossingCompactMeridianSign) LinkGroup.lJ⁻¹
        (companionMeridian p) (companionLongitude p) :=
  (signedCapPeripheralMarking p hp e hm hl).groupEquiv

/-- Given the cap-based equivalence and its two cap slope images, the signed
presentation preserves the based link inclusion (X, lines 955–961 and 1024–1039). -/
theorem signedCapGroupEquiv_link (g : FundamentalGroup _ (S p hp).linkBase) :
    signedCapGroupEquiv p hp e hm hl ((S p hp).fromLink g) =
      link (LinkGroup.mJ ^ crossingCompactMeridianSign) LinkGroup.lJ⁻¹
        (companionMeridian p) (companionLongitude p)
        (capLinkCoverEquiv p hp e signedCapBasepointPath g) :=
  (signedCapPeripheralMarking p hp e hm hl).groupEquiv_link g

/-- Given the cap-based equivalence and its two cap slope images, the signed
presentation preserves the based companion inclusion (X, lines 955–961 and 1014–1026). -/
theorem signedCapGroupEquiv_companion (g : FundamentalGroup _ (S p hp).companionBase) :
    signedCapGroupEquiv p hp e hm hl ((S p hp).fromCompanion g) =
      companion (LinkGroup.mJ ^ crossingCompactMeridianSign) LinkGroup.lJ⁻¹
        (companionMeridian p) (companionLongitude p)
        ((signedCapPeripheralMarking p hp e hm hl).companionEquiv g) :=
  (signedCapPeripheralMarking p hp e hm hl).groupEquiv_companion g

variable (hs : crossingCompactMeridianSign = -1)

/-- Given the cap-based equivalence and its two cap slope images, and given
that the compact meridian sign is negative, the peripheral involution gives the
positive marking on the same cover (X, lines 947–961 and 1027–1039). -/
def positiveCapPeripheralMarking : PeripheralMarking (S p hp) p :=
  let M := signedCapPeripheralMarking p hp e hm hl
  PeripheralMarking.ofInverseLinkSlopes M.linkEquiv M.companionEquiv
    (by simpa only [hs, zpow_neg, zpow_one] using M.link_meridian)
    M.link_longitude M.companion_longitude M.companion_meridian

/-- Given the cap-based equivalence, its two cap slope images, and negative
compact meridian sign, the peripheral involution gives an equivalence from
the signed to the positive presentation (X, lines 947–961 and 1009–1039). -/
def signedCapToPositive :
    GroupOf (LinkGroup.mJ ^ crossingCompactMeridianSign) LinkGroup.lJ⁻¹
      (companionMeridian p) (companionLongitude p) ≃* SatelliteKnotGroup p :=
  (signedCapGroupEquiv p hp e hm hl).symm.trans
    (positiveCapPeripheralMarking p hp e hm hl hs).groupEquiv

/-- Given the cap-based equivalence, its two cap slope images, and negative
compact meridian sign, the comparison recovers the positive based equivalence
on the exterior group (X, lines 955–961 and 1009–1039). -/
theorem signedCapToPositive_groupEquiv (g : FundamentalGroup (Exterior p hp) (S p hp).base) :
    signedCapToPositive p hp e hm hl hs (signedCapGroupEquiv p hp e hm hl g) =
      (positiveCapPeripheralMarking p hp e hm hl hs).groupEquiv g := by
  simp only [signedCapToPositive, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]

/-- Given the cap-based equivalence, its two cap slope images, and negative
compact meridian sign, the comparison acts by the peripheral involution on
the link constituent (X, lines 955–961 and 1027–1039). -/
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

/-- Given the cap-based equivalence, its two cap slope images, and negative
compact meridian sign, the comparison preserves the companion constituent
(X, lines 955–961 and 1014–1026). -/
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
