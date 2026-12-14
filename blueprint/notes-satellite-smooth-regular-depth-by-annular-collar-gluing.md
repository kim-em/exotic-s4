# Regular depth by annular collar gluing

Paper X describes the attaching annuli and pairs of pants in §2.2, lines
652–656, and the satellite construction in §2.4, lines 864–883. For the side
annuli, the regular boundary construction in #2246 (`03e0ac11`) supplies the
inward bicollars and identifies the frontier with the two prescribed smooth
boundary circles.

Given a compact annulus $K$ with these boundary circles, assume a depth $u$
continuous on $K$, with boundary values $0$ and $1$. On the interior, assume
$u$ is smooth, lies in $(0,1)$, and has nonzero differential. For any pair of
inward bicollars defined on the full cylinder with the prescribed zero sections,
assume the inward $t$-derivatives of $u$ at the lower end and $1-u$ at the upper
end extend continuously from $0<t<S$ to $0\le t\le S$ for some $S>0$ and are
positive at $t=0$.

Compactness of the boundary circles gives a uniform lower bound $m>0$ for
both inward derivatives on smaller collars. Continuity of the depth at zero
and the mean value theorem give $u(w,t)\ge mt$ in the lower collar, with the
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

The [annulus theorem `exists_sideAnnulus_regularDepth`](../ExoticS4/Paper/Manifold/SatelliteAnnularRegularDepth.lean)
uses `exists_sideAnnulus_inwardBicollars` and `frontier_sideAnnulus` from the
[regular boundary construction](notes-satellite-side-annuli-regular-boundary.md).
It gives a smooth depth on an open submanifold containing $K$, with nonzero
differential everywhere. The full preimage of $[0,1]$ is compact in that
submanifold and has image exactly $K$ under inclusion into the cylinder. The
levels at $0$ and $1$ have images exactly the prescribed boundary circles.
