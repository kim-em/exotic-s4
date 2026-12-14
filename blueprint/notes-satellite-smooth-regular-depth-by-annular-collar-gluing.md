# Regular depth by annular collar gluing

Claim `I.10.satellite-smooth-regular-depth-by-annular-collar-gluing`, based on
`44038bf0` (X, §2.2, lines 652–656, and §2.4, lines 864–883).

On the lower collar let $u$ be the inward depth. On the upper collar use
$1-u$ as the inward depth. A continuous extension of the inward derivative
with positive values on the boundary circle gives a uniform lower bound
$m>0$ on a smaller inward collar. Continuity of the depth at zero and the
mean value theorem give $u(w,t)\ge mt$ in the lower collar, with the
corresponding bound for $1-u$ in the upper collar.

The [interpolation](../ExoticS4/Paper/Manifold/SatelliteAnnularCollarInterpolation.lean)
uses a nondecreasing smooth cutoff $\chi$ which is zero near $t=0$ and
one near the inner edge. For $h=(1-\chi)at+\chi u$ and $0<a<m$, the normal
derivative is

$$
\partial_t h=(1-\chi)a+\chi\partial_t u+\chi'(u-at)>0.
$$

The [gluing theorem](../ExoticS4/Paper/Manifold/SatelliteAnnularCollarGluing.lean)
uses the images of two disjoint open collar strips and the interior with
the smaller closed collar strips removed. The formulas agree on the
overlaps. The depth is $at$ at the lower boundary and $1-at$ at the
upper boundary on intervals crossing $t=0$. Exterior points have depth
less than zero or greater than one, respectively. A nonzero normal
derivative on each collar and the assumed regularity of the supplied
interior depth give a nonzero differential throughout the open manifold.

The [annulus theorem](../ExoticS4/Paper/Manifold/SatelliteAnnularRegularDepth.lean)
uses the actual inward bicollars from `44038bf0`. It returns an open
submanifold on which the full preimage of $[0,1]$ is compact and projects
exactly to the given annulus, and the two end levels project to the prescribed
boundary circles. This supplies the compact regular band for
[`exists_normalizedDepthFlow`](../ExoticS4/Lib/Topology/RegularDepthFlow.lean)
from `621b50cf`. Interior regularity and the continuous positive inward
derivatives are hypotheses on the supplied depth.

The three Lean modules were checked with Lean `4.37.0-rc1` and the manifest
pins. Scoped Batteries lint passed, and the exported declarations use only
`propext`, `Classical.choice`, and `Quot.sound`. A focused Lean check applied
`exists_normalizedDepthFlow` directly to the returned depth and compact band,
using smooth Riemannian metric existence on the open submanifold.
