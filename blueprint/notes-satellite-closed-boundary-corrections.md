# Closed supports for the satellite boundary comparison

Paper X, §2.2, lines 652–656, uses a genus-two boundary marked by two
pairs of pants for the attachment of the bar $S^1 \times H$. In the
satellite construction of §2.4, lines 864–883, the comparison identifies the
two self cuffs and the separating exterior cuff on the compact bar. The
[positive comparison](../ExoticS4/Paper/Manifold/SatellitePositiveBoundaryComparison.lean)
uses the positive meridians of strands `true` and `false` on cuffs $0$
and $1$, respectively. On cuff $2$ it sends $w$ to $D(w^{-1})$, where $D$
is the preferred smooth exterior cuff parametrization.

The [closed-support theorem](../ExoticS4/Paper/Manifold/SatelliteTwoClosedSupportedCorrections.lean)
starts with this positive comparison $Q$, two disjoint closed sets $B_b$
in the intrinsic boundary, and replacement homeomorphisms $C_b$ from the
marked surface to that boundary. Each $C_b$ agrees with $Q$ off
$Q^{-1}(B_b)$ and is a smooth local diffeomorphism at $C_b^{-1}(y)$ for
every $y \in B_b$. The union $U$ of the supports must avoid all three
physical cuff circles. The resulting comparison $J$ agrees pointwise
with $C_b$ on $Q^{-1}(B_b)$ and with $Q$ off $Q^{-1}(U)$. Over each
target point in $B_b$, $J$ and $C_b$ have the same inverse image and
agree on a neighborhood of it. Over each point outside $U$, the same
holds for $J$ and $Q$. All three parametrized cuff maps are therefore
preserved pointwise, including the inverse exterior phase.

Write $N(F)$ for the target points where $F$ fails to be a smooth
local diffeomorphism at the inverse image. The exact conclusion is
$N(J) = N(Q) \setminus U$. If $N(Q) \subseteq U$, then $J$ is a smooth
local diffeomorphism everywhere. For a reference comparison $T$, the
[signed annular bands](../ExoticS4/Paper/Manifold/SatellitePreferredTransitionBand.lean)
are the images under $T \circ \mathrm{cuffInclusion}_2$ of the
exterior cuff cylinder at depths $[-R,-r]$ and $[r,R]$. They are compact
and disjoint for $0 < r$, and hence closed in the intrinsic boundary.
Applying the theorem to the satellite requires a positive comparison $Q$
with the three cuff formulas and a choice of $T$, $r$, and $R$ whose bands
avoid the physical cuffs and cover $N(Q)$. It also requires constructing
the two replacement homeomorphisms with the stated agreement and local
diffeomorphism properties up to and including the edges of the bands.

Given two `PreferredPhysicalAnnulusCorrection` records for the same
preferred comparison $Q$, the enlarged closed bands lie at strictly
negative and strictly positive depths, respectively. Their images under
$Q$ avoid the three physical cuffs and are disjoint. The exact assembly
theorem gives a positive comparison preserving the three literal cuff
maps, with the replacement germs on the enlarged closed bands. It agrees
pointwise with $Q$ off the preimage of their union and has the germ of $Q$
at each target point outside the union. Its nonsmooth locus is $N(Q)$
minus that union. Thus containment of $N(Q)$ in the original two bands
suffices for a local diffeomorphism everywhere.
[Lean theorem](../ExoticS4/Paper/Manifold/SatelliteActualPreferredAnnuliAssembly.lean)
