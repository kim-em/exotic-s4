# Regular boundaries of the two satellite side annuli

Claim `I.10.satellite-side-annuli-regular-boundary-publication-prep` builds on
the compact annuli of draft #2234 (`103ccf1f`). Paper X §2.2, lines 648–655,
describes the marking by three annuli and the two attaching pairs of pants.
Section 2.4, lines 856–874, describes the strand exterior and the external
circle that separates the two self circles into different punctured tori.
The line numbers refer to the layout-preserving text extraction of Paper X.
The lemmas below supply the regular-boundary argument for this geometry.

- [SatelliteCylinderNormalBicollar](../ExoticS4/Paper/Manifold/SatelliteCylinderNormalBicollar.lean)
  constructs a smooth bicollar of a smoothly embedded circle in any given open
  neighborhood of its image. The zero section preserves the given
  parametrization. The normal coordinate can be reversed while fixing that
  parametrization.
- [SatelliteSideAnnulusBoundary](../ExoticS4/Paper/Manifold/SatelliteSideAnnulusBoundary.lean)
  uses invariance of domain to identify the ambient interior with the image of
  the circle times the open interval and the frontier with the two boundary
  circles. In a bicollar whose inverse image of the frontier is exactly the
  zero section, the inverse image of the annulus is one of the two closed
  half-cylinders.
- [SatellitePreferredTransitionBoundaryDepth](../ExoticS4/Paper/Manifold/SatellitePreferredTransitionBoundaryDepth.lean)
  uses smooth cutoffs to extend the inward collar coordinates. The defining
  function `ρ` equals minus the inward coordinate near each boundary circle,
  is negative in the interior, and is positive outside the annulus. The depth
  equals the inward coordinate near the first circle and one minus the inward
  coordinate near the second. It takes strictly intermediate values throughout
  the interior.
- [SatellitePreferredTransitionActualSideAnnulusBoundary](../ExoticS4/Paper/Manifold/SatellitePreferredTransitionActualSideAnnulusBoundary.lean)
  applies these results to the two compact annuli between the given smooth
  outer circles and the chosen horizontal latitudes. For each annulus `K`,
  the result gives `K = {ρ ≤ 0}`, `ρ⁻¹({0}) = frontier K`, and zero as a
  regular value of `ρ`. The depth is zero on the outer circle and one on the
  latitude. Both functions have nonzero differential on a common open
  neighborhood of the frontier.

The regularity assertions concern neighborhoods of the two boundary circles.
The depth can have critical points in the interior away from these
neighborhoods. The signed defining function attains its negative minimum
in the interior of the compact annulus, where its differential vanishes.
