# Relative correction on one rounded satellite rim patch

Paper X, §2.2, lines 649–656, specifies the two self cuffs and the external
cuff. Section 2.4, lines 860–875, describes the product with the pair of pants
and the separating curve on its boundary. The signed-depth coordinates and
the relative correction on a rim patch are constructions of the formalization.

Given an odd parameter `p`, a choice `e` of bar end, a choice `i : Fin 2` of
normalized pair of pants, a winding integer `n`, and a rounding time `s`,
fix a smooth diffeomorphism `E` of the complex plane over the reals fixing
zero and one. The supplied homeomorphism `M` goes from the marked surface to
the intrinsic boundary of the bar. On the chosen pair of pants, its physical
image must equal the radially rescaled boundary comparison composed with
the inverse normalization determined by `p`, `n`, `s`, `i`, and `E`.

The lifted angles satisfy $l < L \le U < u$. The exponential into the unit
circle is injective on $[l,u]$. Throughout that interval, the real part of
the circle point is strictly greater than $1/4$ if `i = 1` and strictly
less than $1/4$ otherwise. The supplied smooth cutoff takes values in $[0,1]$,
equals zero near $l$ and $u$, and equals one on a neighborhood of each point
of $[L,U]$. The prescribed upper bound $R$ for signed depth is positive.

Under these hypotheses, `exists_actual_rounded_single_rim_patch` gives a
homeomorphism `M'`, an open patch, and $0 < d < R$. The homeomorphism agrees
with `M` on the complement of the patch and at every phase of all three
literal cuff parametrizations. The original image of every point in the
patch lies on the physical outer seam at a lifted angle in $(l,u)$ and absolute
signed depth at most $d$. For every supplied physical seam point with angle
in $[L,U]$ and absolute signed depth less than $d/4$, `M'` is a smooth
local diffeomorphism at its preimage. This gives a smooth local inverse there
and includes both endpoints of the angular interval.

The construction uses [uniform angular compression](notes-satellite-uniform-rim-compression.md),
[relative half-rectangle pasting](notes-satellite-rim-rectangle-topology.md),
and [marked rim transfer](notes-satellite-marked-rim-rectangle-transfer.md).
The result is in [SatelliteActualRoundedMarkedRimCorrection.lean](../ExoticS4/Paper/Manifold/SatelliteActualRoundedMarkedRimCorrection.lean).
