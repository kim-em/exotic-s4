# Satellite peripheral basing and cap slopes

Paper X, §2.4, lines 860–878, identifies the attaching slope in the knot
exterior with the meridian and uses the preferred longitude for the
external circle. Section 3.1, lines 952–960, specifies the two
crossing-circle slopes for the satellite gluing and identifies the
surviving component's peripheral classes with those of D(0). Section 3.2,
lines 1027–1039, fixes the top-cap presentation conventions.

`SatelliteCompactMeridianCalibration` identifies the attaching-annulus
loop with the image of a positive compact boundary meridian of D(0).
In the spherical link complement, the punctured tube homotopy identifies
this meridian with the positive tube meridian at a prescribed longitude
and positive radius, after change of basepoint along the homotopy.
The radius can be chosen to put the meridian circle in any neighborhood
of the corresponding core point. Passing from path order to composition
order uses the reversed loop.

`SatelliteCapSlopeMarking` transports a cap-based presentation to the
link region of the satellite torus cover. It evaluates both positive
overlap generators using the same connector, as the compact meridian
and framing-corrected longitude of the crossing circle. Given their
inverse presentation words at that connector, it constructs the positive
peripheral marking using the companion slope comparison.

`SatelliteBarMeridianBasing` proves that changing the access path acts by
conjugation and that an exact meridian image can be obtained precisely
when the initial image is conjugate to the presentation meridian.
The images of the inverted D(0) meridian and longitude are conjugated by
the same element. Given these two initial slope identifications, one
prepended loop makes both images equal to the satellite peripheral words.
The cap slope and surviving-component slope hypotheses are inputs to
these results.
