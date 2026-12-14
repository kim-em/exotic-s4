# Relative topology of satellite rim rectangles

Claim `I.10.satellite-relative-rim-rectangle-topology-full-gate` supplies local
topological results for the boundary marking in Paper X, §2.2, lines 652–656,
and §2.4, lines 864–883.

- `SatelliteRimRectangleAmbientCorrection.lean` extends a boundary-fixing
  rectangle homeomorphism by the identity when the rectangle is embedded in a
  Hausdorff space and its interior image is open. For continuous height functions
  strictly increasing in depth and agreeing at the depth endpoints, a smooth
  angular cutoff realizes the new height on any closed interior angular
  subinterval. The ambient homeomorphism fixes the complement of the interior
  image, including any prescribed set disjoint from that image.
- `SatelliteNontriangularRimRectangleReplacement.lean` proves that two
  embeddings into a Hausdorff space have the same interior image and the same
  range if they agree on the boundary and their open interior images intersect.
  An ambient homeomorphism carries the first parametrization to the second and
  fixes the complement of the common interior image.
- `SatelliteTwoBankRimRectangleGlue.lean` pastes two half-rectangle embeddings
  that fix the common zero-depth edge and preserve strict depth signs. Relative
  openness of the images with the outer edges removed gives an open interior
  image for the pasted embedding when the depth interval straddles zero. For
  two such parametrizations agreeing on the outer edges, the midpoint of the
  common edge witnesses intersection of their interior images when the angular
  interval has positive length. The ambient replacement then applies.
- `SatelliteRimHalfRectangleRelativeOpenness.lean` proves relative openness
  from ambient smooth local diffeomorphism hypotheses at every point of each
  half-rectangle with its outer edges removed, together with the zero-edge and
  strict sign conditions. The constructor also takes embeddings on the closed
  half-rectangles.

Application to the satellite boundary requires verifying these hypotheses for
the proposed geometric parametrizations.
