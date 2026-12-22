# Compact cuff image at fixed satellite outer levels

Paper X, §2.2, lines 652–656, describes the marked attaching surface as two
pairs of pants and three annuli. Section 2.4, lines 864–883, describes the
satellite product and its attachment along the exterior cuff.

Fix the self-smoothed reference comparison \(T\), a compact subset \(C\) of
the marked exterior cylinder, and an open neighborhood \(W\) of its reference
image \(K\). The proof removes \(K\times W^{\complement}\) from the prescribed
open diagonal neighborhood before choosing the four-rim correction. Both
directions of the induced target homeomorphism therefore carry \(K\) into
\(W\). Taking \(C=S^1\times[-L,L]\) places the corrected image of the whole
closed band in \(W\).
[Fixed-reference theorem](../ExoticS4/Paper/Manifold/SatelliteActualSameRimWitnessSmoothOuterLevels.lean)

The same comparison preserves the three cuff maps and the smooth self-band
formula and has smooth local inverses at the prescribed signed outer levels.
Each closed rectangle lies in its constructed regular rim support. The union
of the physical images of the four closed rectangles is compact and disjoint
from the exterior cuff. The corrected and reference comparisons agree away
from the reference preimage of this union.
[Combined theorem](../ExoticS4/Paper/Manifold/SatelliteActualSameRimWitnessWithPhysicalSupport.lean)
