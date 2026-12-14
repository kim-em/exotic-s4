# Smoothness on four closed rounded satellite rim rectangles

Paper X, §2.2, lines 652–656, describes the three marking annuli and the two
attaching pairs of pants. Section 2.4, lines 864–883, describes the attachment
along the outer cuff and the separating curve defined using the preferred
longitude. The four rectangles use the two ends of the bar and the two
angular sides of the separating line in the normalized coordinates.
[Paper X, December 4, 2026](https://github.com/openai/math/blob/main/preprints/Exotic-four-spheres-detected-by-Khovanov-homology-December-4-2026/paper.pdf)

`exists_actual_four_rounded_rim_corrections_closed_nonzero` takes the
radially rescaled marked comparison, its exact physical cuff equations, and
the selected angular intervals with their smooth cutoffs. It gives one
corrected homeomorphism with one closed rectangle at each end and side. The
theorem also proves that each closed rectangle maps into its regular rim
support and that twice the common support width is less than `1 / 8`. The
native seam parametrizations preserve signed depth. The corrected comparison
is a local diffeomorphism at the inverse image of every target of nonzero
depth, including points on the edges. On each selected closed angular core,
it also has a smooth local inverse in a common open depth interval about
zero whose radius is less than the prescribed bound. This includes the
depth-zero points over both endpoints of the core.
[Simultaneous correction](../ExoticS4/Paper/Manifold/SatelliteActualFourRoundedRimClosedNonzero.lean) ·
[Protected angular intervals](notes-satellite-rim-angular-cutoffs-and-protected-intervals.md)

The comparison preserves the three literal cuff maps and the original germs
off the four compact supports, including on both closed puncture walls. The
frontier of each open marked patch is parametrized by the four edges, where
the comparison and its inverse have their original germs. Within the target
image of an individual closed rectangle, `failure_locus_eq` identifies the
failure set with the image of the zero-depth parameters outside the selected
core where the individual correction fails to be a local diffeomorphism.
[Rectangle witnesses](../ExoticS4/Paper/Manifold/SatelliteActualFourRoundedRimWitness.lean) ·
[Frontier germs](../ExoticS4/Paper/Manifold/SatelliteFourRimFrontier.lean)

`exists_rescaled_four_rounded_rim_corrections_closed_nonzero` supplies the
original comparison and the selected angular intervals at any rounding time
when the angular margin satisfies `0 < ε < 1 / 8` and the requested depth
bound is positive. Its conclusions give the support inclusion and the width
bound for the same comparison and rectangles.
