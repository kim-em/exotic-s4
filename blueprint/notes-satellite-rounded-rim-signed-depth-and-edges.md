# Signed depth and edge germs for one rounded satellite rim

Paper X, §2.2, lines 652–656, specifies the two self cuffs and the external
cuff. Section 2.4, lines 864–883, describes the product with the pair of pants
and the separating curve on its boundary.

Fix an odd bar parameter, a bar end, one normalized pair of pants, a winding
integer, a rounding time, and a real smooth diffeomorphism of the complex
plane fixing zero and one. The marked homeomorphism to the intrinsic bar
boundary has the prescribed radially rescaled boundary formula on the chosen
pair of pants. For lifted angles $l < L \le U < u$, the circle exponential
is injective on $[l,u]$, and the real part of its image stays strictly on
the side of $1/4$ prescribed by the chosen pair of pants. The smooth angular
cutoff takes values in $[0,1]$, vanishes near $l$ and $u$, and equals one on
$[L,U]$. The upper bound $R$ for signed depth is positive.

The [marked correction](../ExoticS4/Paper/Manifold/SatelliteActualRoundedMarkedRimCorrection.lean)
chooses $l < A < L \le U < Z < u$ and $0 < d < R$. The replacement agrees
with the original comparison off the open patch and along all three cuff
parametrizations. The marked image of the edges of $[A,Z]\times[-d,d]$ is
the frontier of the patch. At each edge parameter the two comparisons agree
on an ambient neighborhood of the common marked preimage. Their inverses
agree on an ambient neighborhood of its intrinsic seam image. The angular
cutoff vanishes near the angular edges, and the depth compression is the
identity near the outer depth edges. Compactness of the closed rectangle
extends these relative equalities to ambient neighborhoods.

At every nonzero signed depth in the closed rectangle, including its edges,
both comparisons are smooth local diffeomorphisms at the corresponding
preimages of the intrinsic seam point. The original signed branches have
smooth local inverses there. Smoothness of the corrected comparison follows
from the compressed coordinates in the interior and equality of germs on
the frontier. When the cutoff is one on a neighborhood of each point of
$[L,U]$, the same replacement is also a smooth local diffeomorphism over the
central seam at lifted angles in $[L,U]$ and absolute depth less than $d/4$,
including at depth zero.
