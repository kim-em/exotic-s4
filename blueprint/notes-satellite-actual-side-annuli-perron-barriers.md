# Planar domains and Perron barriers for the satellite side annuli

Claim `I.10.satellite-planar-perron-barrier-publication-prep` uses the compact
annuli and their smooth defining functions from #2246. Paper X, §2.2, lines
648–655, describes the boundary marking by three annuli and two attaching
pairs of pants. Section 2.4, lines 867–874, specifies the external circle
that separates the two self circles into different punctured tori. These
line numbers refer to the layout-preserving text extraction of Paper X.
The Lean modules below supply the planar geometry and Perron barriers for
the annuli on the two sides of the external circle.

- A differentiable function with nonzero differential gives an exterior cone
  for a set that lies locally in its strict sublevel. The unit outward normal
  is the normalized Riesz representative of the differential. The Fréchet
  remainder gives `⟪e, x - ξ⟫ < (1/2) * ‖x - ξ‖` near the vertex for points
  in the set. For an open set in a finite-dimensional real inner product
  space, `exists_isBarrier_of_hasFDerivAt` applies TauCeti's exterior-cone
  theorem to obtain a Perron barrier.
  [ExteriorCone](../ExoticS4/Paper/Manifold/ExteriorCone.lean)
- The signed exponential polar diffeomorphism `signedSideAnnulusPolar`
  identifies the cylinder with the punctured plane. It transfers the
  interior, closure and frontier of the cylindrical annulus to the plane.
  Composing the cylindrical defining function with the inverse
  diffeomorphism gives a smooth local defining function with nonzero
  differential at each frontier point. The planar interior is bounded and
  open, its closure is the image of the compact annulus, and its frontier is
  the disjoint union of the images of the two parametrized boundary circles.
  Every frontier point has a Perron barrier.
  [SatellitePreferredTransitionActualSideAnnulusPlanar](../ExoticS4/Paper/Manifold/SatellitePreferredTransitionActualSideAnnulusPlanar.lean)
- These results apply to both actual side annuli. On side `s`, exponential
  polar coordinates use signed depth `(s * orientation) * t`. Since
  `(s * orientation)² = 1`, the horizontal latitude at cylindrical depth
  `(s * orientation) * d` maps to the circle of radius `exp d`. The other
  frontier component is the image of the actual outer circle, with its
  prescribed parametrization. The parametrization of the interior by the
  circle times the open interval proves connectedness.
  [SatellitePreferredTransitionActualSideAnnuliPerron](../ExoticS4/Paper/Manifold/SatellitePreferredTransitionActualSideAnnuliPerron.lean)

Subsequent planar arguments can use `interior_sideAnnulusPolar_image` and
`sideAnnulusPolar_closure_frontier` for the set identities, and
`exists_planar_regularDefiningFunction` for the local strict-sublevel
description. When zero is a regular value and its level set is the
frontier, surjectivity of the differential to the real line gives the
nonzero differential required by this theorem. The theorem
`sideAnnulusPolar_perronGeometry` supplies the exact
frontier decomposition, disjointness and barriers together for use in a
Perron problem with separate boundary values on the two circles.
