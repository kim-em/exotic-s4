# Weight two and intermediate tangles in the thickened pants

Use the marked Hom from the empty link to the two parallels of the cuff about zero, at
$T=0$. The matching cut bar and every factorization within one marked aperture are
acyclic at $q=4$. A returning torus about the other hole shows exactly where extending
that calculation to the exterior coend requires a new map. On that fixed surface there
is a nonzero integral two-dot cycle in degree $-4$. Its explicitly defined longitude
reading vanishes on normalized chains. Its status in the independent Hom of F 354–368
is open. [Primary cuff and sign conventions](U08.md#a-full-hom-and-the-signs-in-ptimes-i)

## Entire matching slice and varying disk objects

With the conventions of [the signed double bar](U08.md#a-full-hom-and-the-signs-in-ptimes-i),
use the bases $(e_{20},e_{11},e_{02})$, $(ue_{10},ve_{10},ue_{01},ve_{01})$ and
$(uv e_{00})$. Counting vertex dots and letters exhausts weight two. In these bases the
three columns of $d_2$ are $(1,1,0,0)$, $(-1,1,1,-1)$ and $(0,0,1,1)$.
The last differential is $(-1,1,-1,1)$. Send the last basis element to the second
length-one word and send $(x,y,z,w)$ to $(x+(z-w)/2,(z-w)/2,(z+w)/2)$.
Lean checks the contraction in all degrees over any characteristic-zero field.
[Cut matrices](../../ExoticS4/Paper/Manifold/PantsCuffCutFour.lean)

A different calculation allows arbitrary intermediate reduced foam complexes *within*
an actual zero- or two-foot disk. Form the two-sided bar of the two endpoint representables
on the full dg category of any small family of such complexes with the matching adjoined.
Include every Hom, internal differential, end action and bar length. Inserting the
endpoint identity gives $dH+Hd=1-i\epsilon$. The endpoint Hom has zero $(h,4)$ part
for every $h$ by the reduced matching rank formula. Projecting $H$ to $(h-1,4)$ gives a
contraction on all homogeneous chains. The foam calculation uses the existing
transcendental auxiliary pigment and invertible two hypotheses. For **any** strict dg
functor the wordwise map is homotopic to evaluation, application of the endpoint Hom
map and reinsertion. It is a quasi-isomorphism precisely when that endpoint map is.
[Factorization bars](../../ExoticS4/Paper/Manifold/PantsCuffFactorizations.lean)

There is also a word comparison for perfect intermediate **disk** objects on the cut
side. Here is the algebraic argument, over a field with direct-sum bars. Let $G$ be
the full matching subcategory of $P=\operatorname{Perf}(G)$, with inclusion $i$. For
an exact right dg module $M$ and left module $N$, resolve the first end at $x$ by
$E(x)=B(Mi,G,P(x,i-))$. Composition evaluates $E(x)\to M(x)$ at length zero and
is zero on positive lengths. Cancellation of the two length-one end faces makes
this a chain map. Precomposition makes it natural in $x$. On each matching it is
bar–Yoneda. Both sides are exact as contravariant functors on $P$: for $E$, Hom
takes a cone to the shifted cone and totalizing the direct-sum tensor bar preserves that
cone. Thus its equivalence locus contains shifts, finite sums, cones and homotopy
retracts of the matchings. This proves objectwise quasi-isomorphism on $P$.

Now $B(E,P,N)\to B(M,P,N)$ is a quasi-isomorphism. In the cone, each fixed-length
internal complex is acyclic by the field Künneth theorem. Any cycle has finite length
support. Lift its highest component there and subtract its boundary, lowering the
maximal length until the cycle is exhausted. In the other order the same double
bar contracts $B(P(-,ig),P,N)$ to $N(ig)$ for each $g$. Exchanging lengths $r,s$
contributes $(-1)^{rs}$ in addition to the Koszul signs for moving coefficients.
The two evaluations give a chain-level zigzag from the full disk bar to the matching
bar. For a cyclic bar resolve the diagonal bimodule by
$B(P(i-,y),G,P(x,i-))\to P(x,y)$; the same closure argument in $x$ applies, followed
by rotating the two bars and evaluating the representable. This works one seam at a
time for separately exact chamber modules, including the two successive self-cuts.
This is a written argument for F 216–219. It compares different indexing categories **after the chamber actions are supplied**.
It does not construct those actions from arbitrary exteriors. [F 254–266, 427–438,
569–576, 1201–1212; disk generator conventions](U08.md#the-first-cup-requires-the-perfect-closure)

## Retaining separate cuts on a string

At the four successive stages use the proper marked balls with polar centers
$\pi/4,3\pi/4,-3\pi/4,-\pi/4$ and angular radius one. Their open strand diameters
cover the outer cuff because $\pi/4<1$. A common ambient isotopy preserves the
degree-one angular projection of this circuit about zero. Hence the transported
supports still meet every ray, including every nearby negative real cut from hole zero
to the outside boundary. An example uses a birth and dotted cap of a small extra circle
near $+\pi/2$ in the first two charts, followed by one primary strand dot in each of
the last two. In the overlap the once-dotted sphere evaluates to the identity; the last
two dots can be taken near $-\pi/2$ and composed in a smaller chart. This example
obstructs keeping the four *specified* charts and using a common level. Independent
shrinking removes the obstruction. F 386–398 explicitly allows such shrinking.
For a finite diagram already reduced to infinitesimal inputs, the earlier common-level
theorem applies when each stage has open dense good levels: their finite intersection
meets every open collar interval. The separate-edge theorem below needs only an open
cover. [Four successive supports](../../ExoticS4/Paper/Manifold/PantsCuffCutLevels.lean)
· [Common regular levels after shrinking](../../ExoticS4/Lib/Annular/MeridionalRefinement.lean)

For a simplicial space of strings and an open cover of its arrow space, choose a cut
on each edge $[1]\to[n]$, including the long edges and identities. The condition that a
singular parameter simplex be contained in the corresponding open for every edge is a
finite intersection of open conditions. Any simplicial operator pulls an assignment
back by composition. In particular the cut for a new adjacent edge under deletion of
an intermediate object is already present. The resulting small-singular-chain
inclusion, with simplicial coefficients, is a quasi-isomorphism after totalizing the
singular and string differentials. The theorem allows a coefficient map at each string
face. Its hypotheses include an actual simplicial space, a cover of its arrows, and
coefficients constant in the singular direction at fixed string degree. It gives no
identification of the geometric banks associated to two different cuts at a shared
intermediate tangle. [Comparison on strings](../../ExoticS4/Lib/Annular/IntermediateStringCuts.lean)

## A return about the other hole

Write the torus with longitude $u$ and meridian $v$, both unit complex numbers. Its
pants coordinate, page depth, and movie time are
$$
 z=1+(11+\Re v)u/32,\qquad h=1/2,\qquad t=(28+\Im v)/32.
$$
Adjoin this closed surface to the marked annulus at depth $3/4$. It is wholly inside
the stationary output collar. Its radial and time coordinates recover $v$, then the
angular projection about one recovers $u$. At $t=7/8$ the added circles have radii
$5/16$ and $3/8$, with opposite induced orientations. Each has winding one up to
orientation about the missing hole. Neither can be put in a ball. The two halves of
the torus therefore factor the original source and target through an actual different
link. For Morse slices perturb the time numerator by
$\varepsilon(\Im v)^2\Re u$, $0<\varepsilon<1/2$. It is strictly increasing in
$\Im v$ at fixed longitude, and keeps the middle slice. In angular coordinates its
critical points are exactly $v=\pm i,u=\pm1$; the two diagonal Hessian entries there
are nonzero and the mixed entry is zero. The ends stay fixed. This perturbation is a
written geometric check. Lean verifies the embedding data, winding obstruction, middle
slice and both real cuts for the displayed parametrization.
The return also carries a lift relative to the original marked ends. Write
$Q=(32|z-1|-11)^2+(32t-28)^2$. Below depth $9/16$ the normal disk is
$(2+(Q-1)/2,-4(h-1/2))$; above $11/16$ it is the original annulus disk.
Interpolate by the smooth depth cutoff in between. Both second coordinates are
at most $-1/4$ on the transition strip, so the whole Thom path there is zero.
The inverse image of the disk centers is precisely the annulus union the
parametrized torus. Pull back the single marked disk lift along this map.
For $t\le13/16$ or $t\ge15/16$ the resulting path agrees everywhere with
the original one, including outside the primary sheet. Its restrictions to both
new meridians and their common endpoints come from this single path.
[Return geometry and common Thom lift](../../ExoticS4/Paper/Manifold/PantsCuffReturn.lean)

At $u=-1$ the whole meridian is in the middle cut $f$ and at $u=1$ it is in the
right cut $o$. These are the only real intersections. The meridian bounds the
radial/time disk at depth $1/2$ in each cut, disjoint from the primary cup. The two
complementary angular intervals give product cylinders on the meridian with the bank
orientation taken into account. Thus the cut has an actual counterpart for this
intermediate object. Deloop the bare meridian as the vacuum and dotted vacuum, in
quantum shifts $-1,+1$. Its unshifted matrix trace is $2$ on the identity, zero on a
single dot and zero on two dots. A single dot acts as $X=E_{+,-}$.

At any cyclic word length split the distinguished matrix unit $E_{ij}$ as
$E_{is}[E_{sj}|\cdots]$ for a fixed state $s$. Its first face is the original word.
Every other face splits the corresponding original face, including last-to-first
multiplication. At length zero the remainder is $\delta_{ij}E_{ss}$. The resulting
linear homotopy preserves total quantum degree and contracts all nonzero quantum
degrees, including the **entire** quantum-four cyclic matrix complex. Inserting a
bar unit gives a degenerate word after the split, so the same identity descends to
normalized matrix chains. This calculation applies to the added bare meridian;
the primary cup at $f$ is a separate factor. [All matrix words](../../ExoticS4/Lib/Annular/MeridianMatrixTrace.lean)

## What survives the collision quotient

Put two unordered dots anywhere on the auxiliary fixed torus. Its collision pair is
$(\mathrm{Sym}^2(T^2),\Delta)$. Model the circle by $\Delta^1/\partial\Delta^1$.
A torus point in simplicial degree $n$ is a pair of jump indices between $0$ and $n$,
where zero means constant. Discard equal points and pairs sharing a degeneracy. This
models the topological pair: realization preserves finite products of simplicial sets
in compactly generated spaces and preserves the symmetric quotient; the realized
simplicial diagonal is the usual diagonal. A nondegenerate pair uses every index
$1,\ldots,n$ among its four coordinates, so there is no incoming five-simplex.
Take all permutations of $1,2,3,4$, with their signs, group into pairs of ordered
coordinates, sort the two points and divide the resulting coefficients by two.
Swapping the two blocks has even sign. The resulting integral chain has twelve terms.
Lean checks that each boundary coefficient cancels and one top coefficient is $+1$.
It therefore gives a nonzero class at $(h,q)=(-4,4)$ **on this fixed surface**.
[Integral certificate](../../ExoticS4/Paper/Manifold/PantsCuffReturnChains.lean)

For the longitude reading send $(u,v)$ to $u$ on both dots. In simplicial degree $n$
read dot multiplication in each of the $n+1$ longitude slots, using the identity in
empty slots. Equality of two slots evaluates to $X^2=0$, and degeneracies insert a
bar unit. Multiplying adjacent slots gives exactly the projected face, including the
cyclic face. The only normalized longitude words are $X[X]$ and $1[X|X]$ with
boundary $2X[X]$; this identity also holds in the unreduced matrix chains.
The relative longitude map kills the displayed top chain and its entire target contracts
over the characteristic-zero field. Lean checks this chain map on all simplicial generators, including degenerate and colliding inputs. The exact finite check gives dimensions
$(0,6,24,30,12)$ and rational Betti numbers $(0,0,1,2,1)$ for the torus pair. It
checks the longitude projection against every face differential.
[Reproduce with Python](../../scripts/check-pants-return-dots.py)

## Remaining comparison, PI-005x

The missing map must compare the independent space-tensored categorical coend at
F 354–368 to the chamber cut bar on the chosen Hom, compatibly with substitution
on intermediate objects. Even on the return torus one must identify the *geometric*
placement of every two-dot family with the meridian matrix reading through changes of
charts and critical times. A cohomology marking of individual fillings (F 578–586)
does not specify that comparison. For unrestricted strings F 427–438 pairs a proposed
right-module resolution with the disk algebra, and F 498–530 compares divisions on
flags of band strings. An aritywise or open-cover quasi-isomorphism of singular parameter
chains alone does not identify Homs in that colimit of perfect categories. The missing
interface includes the coefficient maps for changing exterior charts, their two end
actions and higher compatibilities at shared intermediate tangles. Neither an unpaired
fixed-chart obstruction nor the integral torus cycle is an established counterexample
to excision. No intermediate class has been shown to survive the full Hom without a
cut counterpart. The full-target vanishing, the marked comparison at all weights, and
F 1.1(1)–(3) for this example remain open.

The strict chart comparison here transports supplied dg operators at all bar lengths.
The rotating-chart work supplies further transports on its geometric domain, and the
signed two-wire calculation supplies operators in diagram exteriors and for a supplied
strict bimodule. Neither supplies the unrestricted exterior cocone. The independent
existence statement also needs a coherent disk algebra, an ordinary lasagna theory and
their signed ball marking. [Chart transport, #1090](https://github.com/kim-em/exotic-s4/pull/1090)
· [Disk assembly, #1091](https://github.com/kim-em/exotic-s4/pull/1091)
· [Local existence statement](../../ExoticS4/Lib/Gluing/Theory.lean)
