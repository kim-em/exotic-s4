# Actual preferred transition in the rim-corrected boundary

Paper X, §2.2, lines 652–656, specifies the marked genus-two boundary.
Section 2.4, lines 864–883, specifies the satellite exterior and the
preferred longitude used to construct the exterior cuff.

The [actual preferred transition witness](../ExoticS4/Paper/Manifold/SatelliteActualPreferredTransitionWitness.lean)
ports the construction in `86554126` to the quantitative fixed-level comparison
with the definitions from #2420.
The self-smoothed reference comparison $T$ determines a smooth cylinder $c\colon S^1\times\mathbb R\to W$ and a closed
exterior band of half-width $L$. A single four-rim correction with rectangle
depths below the prescribed bound gives $T'$, its compact rim support $F$, and
smooth local inverses at the levels of depth $\pm R$. The physical union of the four
closed native rectangles is compact and disjoint from the exterior cuff. The
comparison $T'$ retains all three marked cuffs of $T$. The induced target
homeomorphism $T'\circ T^{-1}$ takes the closed reference band into $W$ and
postcomposes the preferred comparison to give $Q$.

In the same cylinder, the open embedding $E$ recovers $Q$ on the open cuff
buffer and fixes the zero section pointwise. Its image under $c$ is exactly
the open band of $T'$, and the closed band of $Q$ is the transported closed
reference band. On a smaller closed strip, the preferred collar misses $F$,
$Q$ has the exact signed collar formula, and $E$ has smooth local inverses
throughout the strip. On a neighborhood of both corrected outer levels,
$Q$ has the germ of $T'$. Off $F$ it has the preferred germ, and off both
$F$ and the reference preferred transition support it has the germ of $T$.
