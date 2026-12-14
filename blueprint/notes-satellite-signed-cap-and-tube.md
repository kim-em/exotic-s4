# Signed satellite cap presentation and the compact boundary meridian

Paper X, §3.1, lines 947–961, uses the slopes `μ_J = λ_T` and
`λ_J = μ_T` to glue the companion exterior and retains the peripheral
classes of `D(0)` on the surviving component. Lines 1009–1039 relate the
crossing-circle slopes to twist filling and specify the top-cap meridians.
The word `w = [u, (u⁻¹ v)²]` represents the crossing-circle longitude up
to conjugacy and inversion.

`SatelliteSignedCapPresentation` takes a cap-based link-group equivalence
and the two given cap words. The cap crossing meridian maps to `m_J⁻¹`,
and the based crossing-disk parallel maps to `l_J` in path order.
Using one basepoint path for both slopes, the positive overlap generators
map to `m_J ^ crossingCompactMeridianSign` and `l_J⁻¹` on the link side,
and to `λ_T` and `μ_T` on the companion side. Based van Kampen identifies
the compact satellite exterior group with the corresponding amalgam and
preserves both constituent inclusions. Given crossing meridian sign `−1`,
the signed presentation maps to the positive presentation by peripheral
inversion on the link constituent and the identity on the companion.

`FourPlatCapLocalMeridian` identifies the inverse of the first top-cap
meridian with a based small circle in an interior plane of the twist box.
`FourPlatCapTubeComparison` compares that circle with the actual positive
meridian of the surviving component. At a given tube longitude over an
interior point of the left inner strand, the local winding degree is
`±1` and is constant for all sufficiently small positive radii. At the
midpoint of the twist parameter, any positive radius bound admits a tube
circle for which change of basepoint in the spherical link complement
sends the compact boundary meridian to the first top-cap meridian raised
to the negative of that degree in path order.
In composition order the formula uses the reversed first top-cap loop.
This comparison uses the boundary meridian and its transport to the tube
from `SatelliteCompactBoundaryMeridian`.
