# Marked satellite boundary from straightening isotopies

Paper X, §2.2, lines 652–656, specifies the three marked cuffs, and §2.4,
lines 864–883, describes the satellite comparison and exterior cuff.
[`exists_actualPreferredAnnuli_diffeomorph_of_sideIsotopies`](../ExoticS4/Paper/Manifold/SatelliteMarkedBoundaryDiffeomorphismOnActualSideAnnuli.lean)
uses one `ActualPreferredTransitionWitness` and the two annuli of a single
`PreferredTransitionSideAnnuli` selected for its buffer coordinates. The
isotopy tracks are exactly the selected annuli, with the actual smooth
outer level and the prescribed horizontal latitude as endpoints on each side.

The depth and image bounds place the two tracks in disjoint open subsets of
the buffer image that avoid its zero section. The signed corrections of the
same comparison `A.Q` use a common inner half-width below `A.η`. Their
expanded annuli stay inside the buffer. Each correction fixes its prescribed
levels and preserves the closed annulus image. Assembly gives the two signed
meridian maps and the inverse preferred exterior cuff phase. The resulting
diffeomorphism has the correction germs on the original and expanded closed
annuli. It agrees pointwise with `A.Q` off the preimage of the expanded annuli
and has the `A.Q` germ at each target point off their union.
