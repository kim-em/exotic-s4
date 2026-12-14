# Signed transport of compact satellite exterior paths

Paper X §2.4, lines 857–898, attaches the knot exterior along a meridional
annulus and uses a preferred longitude for the external circle. In §3.1,
lines 953–961, the satellite gluing matches the crossing-circle meridian to
the companion longitude and the crossing-circle longitude to the companion
meridian. The surviving component retains the peripheral classes of `D(0)`.
Paper X §3.2, lines 1009–1039, describes the twist filling and fixes the
top-cap presentation conventions for the link constituent.

Fix an odd `p` and write `s = crossingCompactMeridianSign`. The signed
amalgam `SignedSatelliteKnotGroup p` identifies `m_J ^ s` with the companion
longitude and `l_J⁻¹` with the companion meridian. The homomorphism
`signedSatelliteLinkHom p` is the canonical map from `LinkGroup` into this
amalgam. The signed exterior comparison uses the landed
`signedCapGroupEquiv` with three given inputs.

- A cap-based group equivalence `e : PathGroup LinkComplement capTwistBase ≃* LinkGroup`.
- The equality `e capCrossingMeridian = LinkGroup.mJ⁻¹`.
- The equality
  `e (PathGroup.conjPath twistToCrossingParallel (pathClass crossingDiskParallel)) = LinkGroup.lJ`.

The landed `signedCapBasepointPath` goes from the spherical cap basepoint to
the image of `boundaryMap 1 (1, 1)`, the compact crossing-torus basepoint.
`FourPlat.exists_exteriorPath_homotopic` gives a compact representative of
any spherical path between images of compact exterior points. Its homotopy
fixes both endpoints. The proof uses path-connectedness and surjectivity of
the map on based fundamental groups induced by compact exterior inclusion.

Given a compact path `a` from the crossing-torus basepoint to `y` and a loop
`m` at `y`, `signedFromLinkAccess` maps `a` into the satellite exterior and
identifies its initial point with the base of `exteriorTorusCover p hp`.
`signedCapGroupEquiv_fromLink_conjPath` identifies the signed image of `m`
after this change of basepoint with `signedSatelliteLinkHom p` applied to
the value of `e` on the spherical loop. That loop follows
`signedCapBasepointPath` and the spherical image of `a`, traverses the
spherical image of `m`, and returns along the reverse paths. The conversion
from traversal order to composition order reverses the compact loop, and
`capExteriorRead_path` inverts its conjugated spherical class again. The
formula holds with the same `s` used in the signed amalgam for either sign.

For a given spherical access `δ` from the cap basepoint to the image of
`knotMeridianBase 1`, lift `signedCapBasepointPath.symm.trans δ` to the
compact exterior. Its spherical image gives the same change of basepoint
as `δ` after prepending `signedCapBasepointPath`, since change of basepoint
depends only on the relative-endpoint path class.

The path lift occurs in `SatelliteSignedAnnulusCalibration.lean` at
`357dd4b5`, and the compact link loop comparison is in the same file at
`0396d0c2`. The port uses the landed `signedCapBasepointPath` for the older
`signedCapConnector`. The two signed amalgam abbreviations are as in
`SatelliteCompactBarSignedPresentation.lean` at `357dd4b5`, which made the
earlier private `signedLink` public as `signedSatelliteLinkHom`.
