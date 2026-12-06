VERDICT: REPAIR. A common cut at every vertex resolves an entire simplicial
family of substitution strings on ordinary chains. Positive-radius input
supports preserve cuts under insertion and admit a continuous shrinking
comparison on metrizable charts. TRL 4 for these two comparisons. TRL 3
for the enriched disk action, chamber excision, and marked annular Hom.

# C9 · Meridional cut resolution and the enriched disk action

[F] is *Gluing, sweep operators and skein width in dimension four*.
[X] is *Exotic four-spheres detected by Khovanov homology*.

## What the augmentation compares

[#614](https://github.com/kim-em/exotic-s4/pull/614) constructs the cut solid
torus, proves cutting and sewing inverse on supports with matched banks, and
identifies signed bank counts with longitudinal degree. Transverse placement
of the form `(z, x) ↦ (z, e(x))` preserves both the supports and the signed
count. [#664](https://github.com/kim-em/exotic-s4/pull/664) constructs the
ordered resolution for compact strand charts with finitely many infinitesimal
input centers. The good-level relation is open, the fixed levels cover each
chart, and the ordered nerve of choices in each fiber is contractible. The
augmentation proved there is from the Čech–singular chains of that cover to
the ordinary singular chains of the chart, with constant coefficients
(F 399–404, 421–426).

F 354–368 takes the disk action as input to the coend. F 378–385 resolves the
**exterior right module** before pairing it with that action. In F 427–438
the disk action is already needed to identify the chamber expressions with
terms and faces of the relative tensor product. Therefore even an aritywise
weak equivalence of all exterior spaces proves the required descent only
after constructing it in right modules over the disk operad. The Lean
augmentation on individual charts supplies a chain-level piece of this
comparison. The general ball-to-framed-center comparison, relative
straightening of collared families, and the chamber gluing over moving
boundary configurations are further geometric steps (F 382–384,
386–398, 427–435).

## A level that fails under substitution

The finite-radius and center conditions behave differently under a fixed
substitution. If the closed input ball misses a level, every child ball
inside it misses that level. In the center model, take an input centered
at longitudinal coordinate $1/4$ in the interval $(0,1)$ and use a
representative ball of radius $1/8$. The level $5/16$ avoids the input
center. An affine child with center at longitudinal coordinate $1/2$ in the
normalized input ball has image center $1/4+(1/8)(1/2)=5/16$. Its child
radius can be chosen strictly below half the parent radius. Other exterior
data can be taken empty. Thus the level cannot be carried through this
fixed substitution from the center condition alone. Shrinking the ball
first while keeping the level changes the placement of the child. This
rules out treating the center-only level condition as a right-module
condition for fixed finite-radius representatives. It is consistent with
F 386–398, which compares the spaces with levels fixed arity by arity.

A candidate repair is to retain the actual positive-radius balls in the
cut exterior right module. Substitution inside balls missing all listed
levels leaves a neighborhood of each level intact, so it preserves the
product-collar restrictions. Forgetting levels commutes with substitution
in that model. To show this augmentation is an equivalence in each arity,
one can use shrinking to compare its source and target with the two
infinitesimal models, as in F 386–398. This uses the infinitesimal model
to prove an aritywise equivalence of the existing augmentation. The
right-module structure comes from substitution of actual balls.

On a fixed finite diagram of smooth compact-strand charts over a common
parameter, take the union of the finite collections of strand and center
tests. A level exists in every open collar interval by applying the same
good-level theorem to the dependent sums of those collections. The opens
for a shared level lie in each individual cover. When two such covers
have the same base and use the same level labels, the refinement map
commutes with augmentation and is a quasi-isomorphism by two-out-of-three.
For a continuous map of different chart bases the ordered Čech
augmentation is natural whenever each source fixed-level open maps into
the target open for that label. This proves comparison on a diagram
whose chart maps and common representatives have already been supplied.
It leaves the construction of those representatives and their face maps
on the space of all substitutions open. See
[MeridionalRefinement.lean](../../ExoticS4/Lib/Annular/MeridionalRefinement.lean)
for the shared level, the same-base refinement, and the insertion example.

## Substitution strings and positive-radius inputs

**Coherent cuts.** Let $X_n$ parameterize $n$ successive substitutions,
with the partial composite exterior at each vertex. Given the fixed-level
open $U_t$ on vertices, take the intersection of its pullbacks at **all**
$n+1$ vertices. For any simplicial operator $a:[m]\to[n]$, vertex $i$
of the restricted string is vertex $a(i)$ of the original. Thus the same
cut works on every face, including deletion of the first exterior,
composition of adjacent stages, and repetition of a stage. The ordered
Čech complexes form a simplicial chain complex. Its augmentation to
ordinary singular chains is natural. When the intersections cover each
string space, taking alternating faces and totalizing preserves the
quasi-isomorphism. All complexes here are first-quadrant chain complexes.
For an exterior read in a smooth compact-strand chart, openness and
density of the admissible levels at each of finitely many vertices give
the required cover in every prescribed open collar interval. Transport
of strings preserving the vertex opens gives a commuting augmentation
square. [SubstitutionLevels.lean](../../ExoticS4/Lib/Annular/SubstitutionLevels.lean)

This construction takes a simplicial space and its vertex readings as
input. A degree-one simplex records both the original and substituted
exterior; a vertex cut can require refinement before that edge can be
used. The proof supplies higher face identities on constant-coefficient
exterior chains. Applying it to F 339–352 requires the geometric operator
spaces, their inert projections, and the corresponding partial composites.
An enriched action additionally assigns an exact multilinear functor and
identifies the induced Hom maps under substitution (F 354–368). The
contractibility of the cut choices does not supply those functors.

**Strict selection.** A hierarchical choice depending on one fixed forest
can use the intersection above. A single choice depending only on the
exterior already fails for a unary empty-port ball capped by the nullary
empty tangle. Every center $c$ in the collar interval caps to the same
empty exterior. Preservation would force its cut to equal the cut $t$
of that exterior for every $c$, including $c=t$.
`no_cap_invariant_center_selector` proves this contradiction. The earlier
$5/16$ example exhibits failure even for two positive-radius stages
carrying a specified cut.

**Positive-radius model.** On a metrizable parameter chart $B$, let $K$
be the compact union of the model balls and let $e(b,s,z)$ evaluate their
charts after common scaling by $s$. Take as forbidden the pairs $(b,s)$
with $s\ge1$ or with some $z\in K$ on the cut. This is closed by compact
projection. If all centers miss the cut, half the distance from $(b,0)$
to the forbidden set gives a continuously varying positive radius. Every
shell through this radius misses the cut. At fixed $b$ the safe radii form
a convex interval, so linear interpolation gives a homotopy inverse to
forgetting the positive radius. A child ball inside the retained parent
misses the same cut pointwise. This also handles several levels by taking
their finite union. A chosen fixed radius is unnecessary. The chart
evaluation still retains its unshrunk parametrizations and this proof
only varies scale. Comparing actual framed tangle extensions and the
limiting direction spheres remains the geometric input at F 388–397.
[CutRadii.lean](../../ExoticS4/Lib/Annular/CutRadii.lean)

**Downstream verdict.** F 427–430 uses the factorization of substitutions
*inside a chamber*. An infinitesimal input center at $1/4$ and its child
at $5/16$ need not belong to one open chamber at the specified level.
The failed step would be to use this strictly transported center cut in
the Day convolution, then obtain the faces of the annular Hochschild bar
from it at F 434–438. The positive-ball statement at F 380–385 and the
aritywise argument at F 386–398 survive this test. To obtain
`exists_annularComparison`, the chamber identifications still have to
give a map from the full disk Hochschild complex to the geometric annular
Hom, compatible with bar faces, signs, and moving configurations. Neither
the comparison of exterior chains nor a choice of clear radius defines
that map.

## The signed Hom comparison still needed

At a positive-radius, product-collared cut, forgetting a level must
concatenate the two neighboring chambers and identify the two banks with
opposite boundary orientations. The cut signs in #614 track the longitudinal
orientation of strands. They do not give the signs of a bar differential.
On a Hom chain, each forgotten level must give the composition or the
appropriate left or right action, with sign $(-1)^i$ at the $i$th face.
Closing the last chamber includes the Koszul sign for moving the last
homogeneous factor past the others. In the convention of X 4420–4425 the
internal differential also has the sign $(-1)^j$ in length $j$. F 433–438
identifies these maps via collar transport; the ordinary support equivalence
does not identify their effects on enriched Homs.

The first required map is the cut-compatible placement on chamber Hom
complexes, natural in the moving bank configuration and in the input
complexes. For a two-level resolution its two concatenations must give the
two length-one faces, and for three levels the ordered face identities
must hold under the same collar identifications. Length zero must send the
cut product cylinder to the actual annular identity. The maps must extend
over the higher faces and commute with input substitution and with
transverse front placement. F 1307–1454 gives a separate construction of
the marked disk action through ribbon motions and elementary rows. Its
lift and pasting checks (F 1328–1383, 1395–1411) are not supplied by the
aritywise cut resolution.

The current Lean `CoherentDiskAlgebra` carries a disk-turn dg functor and
its quasi-full faithfulness. `IdentityBandCut` supplies the full signed
bar comparison for identity bands in a given strict dg bicategory, and
`ReducedRecut` supplies natural inverse cylinders for two banks of the
reduced planar foam model. These give the algebraic faces and a recut
test. The pending geometric comparison must identify them with the
chamber operations on the actual exterior over families. No contradiction
was found in the aritywise excision argument of F 386–438. The concrete
failure is the extension of its center-only condition to fixed
substitutions, and the use of the resulting aritywise chain comparison as
a construction of the disk action in F 354–368.

## First marked test

For X 4406–4435 use the two opposite ports with ordered colors $0,\eta$.
The test is a comparison from the full relative Hochschild bar over
$k[\eta]/(\eta^2)$ to the geometric Hom from the constant to the moving
closed wire. Its derived reduction must be the ordinary cut of those
same wires at the residue. In the common residue disk containing the
straight strand and the specialized bead, the straight identity class
must go to the closed-wire identity and evaluate to one under the
$X=0$ trace. The specialized bead identity has supertrace zero, since
its two summands have opposite parity. The matrix detector lives on the
disk side of this square.
For the proposed handoff to [#630](https://github.com/kim-em/exotic-s4/pull/630),
identify the constant wire over $A$ with $A\otimes_k V$ and let $V_2$ be
the moving wire. Under extension and restriction of scalars, the map
on degree-zero Homs must agree with postcomposition by
`HeartReconstruction.reduction 0` followed by `residueIso.hom`.
That identifies the geometric obstruction with the extension class in
the repaired heart interface.
The coefficient grading matters in Lean. In `GComplex A` the bidegree
pieces are `A`-submodules, so all scalars preserve both degrees. Here
$\eta$ has bidegree $(2,-2)$ in $(h,q)$ and degree zero only after
regrading by $\delta=h+q$. The relative bar needs either a graded
coefficient action on a `GComplex k` with tensor relations over $A$, or
a complex over $A$ in the $\delta$-grading with the remaining grading
retained on the underlying $k$-modules. In the two-port test the dot,
parameter, and the relative quantum shift between bead summands all
have even quantum degree (F 1594–1611). Thus the homological and
$\delta$ parities agree here, including after the bar suspension.

The U08 front test asks that the comparison commute with the geometric
front transport on that same marked reading. The supported transverse
isotopy of [#687](https://github.com/kim-em/exotic-s4/pull/687) fixes the
longitudinal coordinate and transports both banks by the same map. It
preserves the ordered bank signs. The corresponding morphism on Hom
chains is still needed. See [the finite Artin calculation](T-annular-defect.md),
[U07](U07.md), and [U08](U08.md).
