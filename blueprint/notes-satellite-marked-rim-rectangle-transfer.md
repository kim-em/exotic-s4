# Transfer of satellite rim rectangle parametrizations

Paper X, §2.2, lines 652–656, specifies the two self cuffs and the external
cuff. Section 2.4, lines 864–883, describes the product with the pair of pants
and the separating curve on its boundary.

[`SatelliteRimPatchMarkedTransfer.lean`](../ExoticS4/Paper/Manifold/SatelliteRimPatchMarkedTransfer.lean)
gives a relative replacement of a marked homeomorphism to the intrinsic bar
boundary. Given two embeddings of the same closed rectangle in one normalized
pair of pants that agree on the boundary and have open, intersecting interior
images, the replacement sends each point of the new rectangle to the original
image at the same parameter. It agrees with the original comparison off the
old interior image and at every phase of all three cuffs.

Given the rescaled radial boundary formula for the original comparison and a
native seam parametrization in the source of the normalized pants replacement
that parametrizes the old rectangle through that replacement, the seam formula
transfers to the new rectangle. The topology also applies to pasted signed
half-rectangle embeddings with relatively open images after removing the outer
edges. Given positive angular length, a depth interval straddling zero,
agreement on the outer edges, and images in the source of a supplied open
partial homeomorphism, the midpoint of the common edge witnesses intersection.
The transfer uses the prescribed seam equality on the old rectangle after
composition with the partial homeomorphism. In common real coordinates
where the new rectangle map and native seam domain map are local
diffeomorphisms at the chosen point, the transferred comparison is locally a
diffeomorphism there.

Application to the rounded satellite rim requires constructing the geometric
parametrizations and verifying these hypotheses.
