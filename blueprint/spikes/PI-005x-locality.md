# The two readings of the return torus (PI-005x)

This note examines the tension recorded in
[the intermediate-string spike](U08-intermediate-strings.md#what-survives-the-collision-quotient):
the two-dot collision pair of the return torus has a nonzero integral class in degree four,
and the longitude reading kills it.

**Verdict.** The two readings do not conflict. The nonzero class lives in the homology of a
parameter space, and F defines no map from that space to a Hom complex. The same class occurs
verbatim inside one ball chart, where the independent target is known and is zero in that
bidegree. Any family reading that is local in ball charts along the longitude factors through
the longitude reading. Whether the class vanishes in the independent Hom of F 354–368 is
equivalent to the simplest instance of excision, the self-gluing of a ball along a disk with
empty configuration. That instance is not proved here. No finite Khovanov or foam computation
can decide it, for the reasons in the last two sections. The row stays open, as a restatement
of excision and no longer as a separate obstruction.

Status of each statement below: **checked** means Lean or the script, **argued** means a
written proof in this note, **conditional** names its hypothesis.

## What each reading is

Write $T=S^1_u\times S^1_v$ for the return torus, with longitude $u$ about the second hole
and meridian $v$ in the radial and time plane, as in
[the return geometry](../../ExoticS4/Paper/Manifold/PantsCuffReturn.lean).

* The *source* is the relative chain complex of $(\operatorname{Sym}^2T,\Delta)$. The
  twelve-term chain $Z$ is a cycle there with a unit coefficient and no incoming chains
  (checked, [integral certificate](../../ExoticS4/Paper/Manifold/PantsCuffReturnChains.lean)).
* The *longitude reading* is a chain map from the source to cyclic matrix chains of the
  meridian object at a radial cut. It is the cut bar of F 254–266 restricted to this
  surface (checked, same file and
  [matrix words](../../ExoticS4/Lib/Annular/MeridianMatrixTrace.lean)).
* F does not define a chain map from the source to the Hom complex of the coend. F 247–249
  and 578–586 assign a cohomology class to each single cylinder filling. Isotopy invariance
  there says that the cycles of two isotopic fillings are homologous. Nothing in Theorem 1.1
  assigns a class to a family of fillings of positive dimension.

So "nonzero on the fixed surface" is a statement about the source. It says nothing about
either target until a chain map out of the source is given.

## The same class in one ball chart

Take an unknotted torus $T_0$ in a four-ball chart $B^3\times I$, viewed as a cylinder
filling from the empty link to itself. Its two-dot pair is $(\operatorname{Sym}^2T_0,\Delta)$,
the same simplicial pair, with the same twelve-term cycle at $(h,q)=(-4,4)$. Here the
independent target is known. By F 369 the coend on a ball is the disk category, and for the
zero-foot disk the Hom from the empty web to itself vanishes in every homological degree
other than zero (checked, `Gl2DiskTheory.hom_h` in
[the disk interface](../../ExoticS4/Lib/Interfaces/Gl2Disk.lean)). Every chain map from the
source into that complex kills $Z$.

The one-dot version is smaller. Let $U$ be an unknot in a ball and move one dot once around
the cylinder $U\times I$. The source class generates $H_1(S^1)$ at $(h,q)=(-1,2)$. The
target is $\operatorname{End}(V)$ for the two-state module $V$ of F 1211–1212, in homological
degree zero. The class dies because a dotted cylinder over a circle that bounds a disk is a
sum of products of dotted cups and caps, and those do not see the angle.

So relative chains of dots on a fixed sheet are not a summand of the Hom complex in general.
They compute the right answer for a product sheet over an essential strand. There the cut
meets the strand in one point, the disk category at the cut is perfect modules over
$k[x]/(x^2)$ by the rank formula of F 1201–1247, and the self-gluing integrand of F 262–264
is Hochschild homology of that algebra. The script computes it by weight: zero in positive
even weight, and rank one in degrees $j$ and $j-1$ in odd weight $j$. These are the ranks
found on the cuff annulus in
[the signed words section](U08.md#signed-words-on-the-marked-cuff-annulus) (checked,
[script](../../scripts/check-return-torus-locality.py)). On the return torus the cut meets
the sheet in a circle that bounds a disk, the algebra at the cut is a matrix algebra, and
its Hochschild homology is the ground field in degree zero. The difference between the two
cases is the algebra at the cut, which records whether the meridian bounds. The parameter
space does not record it.

## Which relation kills the class

Let $W\subset\operatorname{Sym}^2T$ be the locus where the two dots have the same longitude.
It contains $\Delta$.

* $Z$ is still a nonzero class relative to $W$: all twelve simplices have distinct
  longitudes, and the relative Betti numbers of $(\operatorname{Sym}^2T,W)$ are
  $(0,0,1,2,1)$ (checked, script; the first half is also `top_supported` in Lean). So the
  relation $X^2=0$ does not kill the class, even when applied to all pairs of dots on one
  meridian circle.
* After projection to the longitudes the target $(\operatorname{Sym}^2S^1,\Delta)$ has
  chain ranks $(0,1,1,0,0)$ (checked, script and `longitude_chain`).

The relation that kills $Z$ is the contraction of the meridian.

**Proposition (meridian filling; argued).** Let $N=S^1_u\times D^2$ be the solid torus
bounded by $T$ and let $\widehat W\subset\operatorname{Sym}^2N$ be the pairs with equal
longitude. Suppose a chain map $\Phi$ from the relative chains of
$(\operatorname{Sym}^2T,\Delta)$ to a complex $H$ extends to the relative chains of
$(\operatorname{Sym}^2N,\widehat W)$. Then $\Phi(Z)$ is a boundary.

*Proof.* The fiberwise scaling $(u,v)\mapsto(u,sv)$, $s\in[0,1]$, acts on pairs and
preserves $\widehat W$. It is a deformation retraction of the pair
$(\operatorname{Sym}^2N,\widehat W)$ onto $(\operatorname{Sym}^2S^1,\Delta)$. The latter
is a Möbius band relative to its boundary circle, so its relative homology vanishes above
degree two. The image of $Z$ in $H_4(\operatorname{Sym}^2N,\widehat W)$ is zero and
$\Phi$ factors through it. ∎

**When the hypothesis holds (argued).** Cover the longitude circle by arcs $J$. Each
$J\times D^2$ lies in a four-ball chart $B_J$ meeting the sheet in the annulus
$J\times S^1_v$, with boundary link two unknots. Suppose the reading of every family
supported in $B_J$ factors through the evaluation of $B_J$ on that boundary link,
compatibly with inclusions of arcs. The evaluation has cohomology in degree zero only.
Over a field such a complex is homotopy equivalent to its degree zero cohomology, so a
chain map into it from the chains of a space factors, up to a homotopy unique up to higher
homotopy, through the chains of the set of components. On the fiber over a longitude this
contracts the meridian circle to a point, which is the extension over the disk. Two dots
on one meridian disk lie in one chart, where their product is $X^2=0$. The compatibility
over arcs makes the contractions a map of local systems over the longitude. This gives the
extension required by the proposition.

So a reading that is local in ball charts along the longitude factors through the
longitude reading up to homotopy. In F this locality is the statement that
$\hom_{\mathcal C(M)}(x,y)$ is the evaluation of $M\times I$ and that evaluations paste
along ball charts (F 267–283). The longitude reading is therefore not a second,
competing answer. It is the only answer compatible with substitution in four-ball charts.

## Reduction of the independent statement

The torus has $|z-1|\in[5/16,3/8]$ and depth $1/2$. The marked annulus is at depth $3/4$.
For small $\varepsilon>0$ let $M'$ be the part of the thickened pants $M$ with
$5/16-\varepsilon\le|z-1|\le3/8+\varepsilon$ and depth within $\varepsilon$ of $1/2$.
It is a solid torus, $T\subset M'\times I$, and $M'$ misses the link $L$ and its
cylinder throughout the stationary output collar that contains the return.

By F 366–368 the placement of the collared input manifold $M'$ in the exterior
$M\setminus M'$ with the tangle $L$ is an exact functor
$\mathcal C(M';\varnothing)\to\mathcal C(M;\varnothing)$ taking the empty link to $L$. Any
reading of the dotted return torus that respects this placement lies in the image of
$$
 H^{-4,4}\operatorname{End}_{\mathcal C(M')}(\varnothing)\longrightarrow
 H^{-4,4}\operatorname{End}_{\mathcal C(M)}(L).
$$

**Reduction (conditional on excision for one self-gluing).** Cut $M'$ along a meridian
disk, which misses the empty link. Formula (1.1) for a self-gluing (F 262–264) gives
$$
 \operatorname{End}_{\mathcal C(M')}(\varnothing)\simeq
 \int^{a\in\mathcal C(D^2\times I;\varnothing)}\hom(a,a).
$$
The index category is the zero-foot disk category, generated by the empty web with
endomorphisms $k$. The coend is the Hochschild complex of $k$, which is $k$ in bidegree
$(0,0)$. The matrix contraction already in Lean is this statement on the generators that
occur. So the left side vanishes at $(-4,4)$ and the return class is zero in the
independent Hom.

Conversely the question cannot be answered from a cocone on the exterior diagram alone. A
cocone gives maps into the face category. It gives no upper bound on a Hom complex of the
target. A bound needs the universal property of the coend, and the universal property
enters F only through the excision argument. This is why PI-005x is equivalent to an
instance of excision and is not a separate comparison problem.

## What excision uses

Here is the logical structure of F 378–438 and 549–576, to locate the content.

1. **Spaces of exteriors (F 385–426).** The exterior right module with $r+1$ levels
   realizes, arity by arity, to the exterior right module. This is a statement about
   spaces of embedded tangles and balls. It involves no Khovanov complex, dot or Hom chain.
   Its open points are PI-004.
2. **Chambers (F 427–438).** At fixed levels the exterior module is the Day convolution of
   the chamber modules over the configuration spaces of the cuts.
3. **Formal step (argued).** The coend with the disk algebra is a colimit in perfect
   categories indexed by the category of elements of the right module. A natural weak
   equivalence of right modules induces an equivalence of these colimits, and the coend
   commutes with realization and takes Day convolution to the tensor product. Hom
   complexes of the result are determined by the diagram. No separate chain-level
   comparison at shared intermediate tangles is an input. An intermediate tangle that is
   not transverse to a cut is a point of the exterior space, and step 1 is exactly the
   statement that the levelled exteriors see all such points, their paths and their higher
   families.
4. **Hom formula (F 549–576; argued).** I read the proof line by line and found no gap. A presheaf on the relative
   tensor product is a balanced pairing. The coend in (1.1) is balanced by co-Yoneda and
   the adjoints of Theorem 1.1(2). Composition maps it to the representable, and the pair
   of identities gives the inverse. This is the usual formula for Homs in a relative
   tensor product over a rigid base.

Once the cut bar exists, its independence of the cut is formal as well. Sliding a band
across the cut is co-Yoneda with the adjunction, and enlarging the generating set at a cut
is Morita invariance (the perfect-closure comparison in
[the intermediate-string spike](U08-intermediate-strings.md#entire-matching-slice-and-varying-disk-objects)).
All cut bars for the return torus therefore agree, and all vanish at $(-4,4)$.

It follows that explicit computations with matchings, foams or dots can test the algebra
of the cut bar, and there they pass, but they cannot separate the cut bar from the
independent Hom. A failure of excision would have to come from step 1, or from the
existence of the coherent disk algebra that the coend takes as input (F Section 2). In
that input the delicate case is an exterior tangle that is knotted: its endomorphism
complex has cohomology in negative degrees, so coherence of the action of isotopy
families is not automatic there, while for crossingless webs it is.

## Values of F's formulas in the smallest cases

These follow from (1.1) and (1.2) and are conditional on Theorem F 1.1. They are recorded
as test values for any construction of the face category.

| manifold and objects | value | source |
| --- | --- | --- |
| ball, empty link | $k$ at $(0,0)$ | F 369, `hom_h`, `hom_rank` |
| solid torus, empty link | $k$ at $(0,0)$ | Hochschild complex of $k$ |
| solid torus, core circle | Hochschild homology of $k[x]/(x^2)$: rank two in degree zero, then rank one at $(h,q)=(-n,2n)$ for odd $n$ and $(-n,2n+2)$ for even $n\ge2$ | script |
| pants, return torus families | image of the solid torus with empty link, so zero off $(0,0)$ | this note |

The third row shows that the derived Hom of the core circle is infinite dimensional. A dot
moved once around an essential circle is a nonzero class at $(-1,2)$. The same motion around
a circle that bounds a disk is zero. A construction of the independent Hom must reproduce
both.

## Consequences for the Lean development

* An evaluation of fixed-sheet dot chains (the input `ExteriorEvaluation` of
  [the signed words section](U08.md#signed-words-on-the-marked-cuff-annulus)) is a
  quasi-isomorphism onto its part of the Hom only for product sheets over strands. For a
  sheet with a compressible curve its source is too large. Comparisons for general strings
  should have the cut bar as source.
* The face interface after [#1111](https://github.com/kim-em/exotic-s4/pull/1111) is a
  cocone, and `Excision.glue_quasiIso` in
  [the gluing interface](../../ExoticS4/Lib/Gluing/Theory.lean) is a field. No amount of
  further cocone data can produce that field, by the remark on upper bounds above. There
  are two ways to obtain it. One is the universal property of the cocone among perfect
  categories, stated for quasi-functors and not strict dg functors, followed by the formal
  steps 3 and 4. The other is to define the face category of a fixed decomposition as its
  iterated cut bar, so that excision along the chosen cuts holds by definition, and to
  prove directly that isotopic transverse fillings give cohomologous bar cycles. F 284–286
  permits the second for the map on fillings. Comparisons between different cuts then
  reduce to the formal statements of the previous section.
* On either route the reduction above is a short calculation with the existing matrix
  contraction once the Hom formula for one self-gluing is available.
* The remaining mathematical risk is in PI-004 and in F Section 2, not in this cycle.
  This note does not audit F Section 2.

## Reproduce

```
python3 scripts/check-return-torus-locality.py
```
