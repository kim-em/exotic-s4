# GM.3 exceptional projection models

Use `(x,y,t,w)` for the ambient chart, with `t` the movie height and `w` the
forgotten depth. `s` is the outer isotopy parameter. Number the moves by the
`MM1`–`MM15` convention in Queffelec–Walker, §4.9, using the same local
incidences as Carter–Saito. [Framed movie moves](https://arxiv.org/pdf/2205.14947)

## Worked checks for the multiple-point and branch models

- **MM10.** Use four sheets of respective depths `0,1,2,3`. At fixed `(s,t)`
  their projected lines are `y=0`, `x=0`, `y=x+t`, and `y=m x-t+s` for `m>1`.
  Each pair is transverse. Omitting the sheets `0,1,2,3` in turn gives triple
  heights `s/2`, `s/(m+1)`, `s`, `0`. For `s>0` the order of omitted sheets is
  `3,1,0,2`. For `s<0` it is the reverse. Simultaneous four-sheet incidence
  forces `s=t=x=y=0`. The four defining equations in `(s,t,x,y)` have invertible
  linear part. This gives a transverse quadruple incidence with four R3 events
  on each side, uniformly in `m>1`.
- **MM5.** Use the lines `y=0`, `x=0`, and `y=x+t²-s`, at distinct depths.
  Triple incidence occurs at `x=y=0`, `s=t²`. The two R3 events for `s>0` have
  opposite directions because `∂t(t²-s)=2t` changes sign between the two roots.
  There are no triple incidences for `s<0`.
- **MM6.** Use `y=0`, `y=x²+t`, and `x=s`, at distinct depths. The first two
  have a simple tangency at `(x,t)=(0,0)`. The third meets them both at
  `x=s,t=-s²` and is transverse to both. For `s≠0` it passes through the crossing
  on the `x=s` side of the tangency. Thus each side has one R3 followed by one
  R2 removal, involving opposite crossings in the pair. The sign of `s` decides
  which crossing participates in R3.
- **MM8.** Use the Whitney branch `(x,y,t,w)=(u²,u(t-u²),t,u)` and the extra
  sheet `x=s-t` at depth `2`, restricting the branch to `|u|<1`. They meet in the
  projection where `u²=s-t`. The R2 tangency with the extra sheet has `u=0,t=s`.
  The branch's R1 has `t=0`. A triple point with the two distinct branch sources
  `±u` has `u²=t>0` and `t=s/2`. For `s<0` the order is R2 removal, R1 creation.
  For `s>0` it is R1 creation, R3, R2 removal. The third sheet is transverse to
  the branch's two regular projected strands at the R3, since the first
  planar coordinate on each branch has derivative `±2u≠0`.
- **MM7.** Use `ProjectionBranch.HeightGraph.lift ProjectionBranch.MM7.height`.
  In the unordered double-point coordinate `ξ=u²`, the height is `ξ²-sξ`.
  At `s<0` it is increasing on `ξ≥0`, so the R1 creates at `t=0`. At `s>0`
  the interior minimum occurs at `ξ=s/2`, `t=-s²/4` and the inward slope at
  `ξ=0` is `-s<0`. Hence the R2 creates two crossings and the R1 removes the
  inner one. At an opposite pair the projected crossing determinant, for
  branch coordinate increasing on both source arcs, is `-8uξ(2ξ-s)` in the
  order `(u²,u(t+s u²-u⁴))`, up to the order of the two tangent columns.
  Its sign distinguishes the outer crossing from the inner crossing.

The event orders specify incidence data. Identifying a side with a `FramedMovie`
requires actual decorated levels, fixed endpoint germs, recorded planar paths,
and the framing transport and support charts required by `FramedVocabulary`.
In particular the MM7 cut data in `MM7Recut.lean` and the two branch-chart critical
values do not provide the path connecting the decorated endpoints.

## Remaining entries in the finite catalogue

This table is the working convention agreed with GM.3g. In formulas with two
ordinary sheets, use separate constant depths. An orientation or depth variant
and a placement in the ball require their own geometric data. Planar-isotopy
relations retain the regular-strip paths in the existing syntax.

| Move | Condition at the exceptional parameter | Representative and worked incidence |
| --- | --- | --- |
| MM1, MM2 | Definite or indefinite confluence at the branch boundary | `(u²,u(u²±t²-s),t,u)`. Branches satisfy `u=0,s=±t²`; the interior intersection has `u²=s∓t²`. |
| MM3, MM4 | Definite or indefinite critical point of `s` on the double locus | `y=0` and `y=x²±t²-s`. The R2 levels satisfy `x=0,s=±t²`. |
| MM5 | Fold of `s` on the triple locus | The three affine level lines above give the fold `s=t²`. |
| MM6 | Triple point meets the height critical locus of one pair | The parabolic and vertical model above gives R3 at `t=-s²` and R2 at `t=0`. |
| MM7 | Horizontal branch ray with transverse variation and nonzero next inward derivative | The unordered height is `ξ²-sξ` with `ξ≥0`. |
| MM8 | Whitney branch passes through a regular sheet | The branch-plus-sheet model above gives the triple at `t=s/2` only on the positive side. |
| MM9 | Cusp of `(s,t)` on a transverse double locus | Use `y=0` and `y=t-(x³-sx)`. The R2 locus is `3x²=s`, with two levels on the positive side. |
| MM10 | Transverse four-sheet coincidence | The four lines above give two opposite orders of the four R3 events. |
| MM11 | Birth–death of surface height critical points | Use the graph `t=x³-sx±y²`. For `s>0` the two critical points have `y=0,x=±√(s/3)` and adjacent Morse indices. |
| MM12, MM13 | A height extremum or saddle lies on the Whitney branch | Use `(xy,x,y²±x²+sx,y)`. The branch has height zero, while the critical source is `(∓s/2,0)` and its height is `∓s²/4`. |
| MM14, MM15 | A height extremum or saddle lies on an ordinary double curve | Use the graph `t=x²±y²` and the regular sheet `x=s`. The Morse event is at height zero and the restricted double curve has one R2 at `t=s²`. |
| Distant exchange | Crossing of two ordinary event heights at distinct projected locations | Use the product of ordinary charts with disjoint geometric supports and values `t_1(s)=s`, `t_2(s)=-s`. |

The table lists representative geometries. `ExceptionalModel.charts` uses the
finite `ExceptionalKind` catalogue from GM.3g, with a real MM10 parameter and
the two ordinary event types for exchanges. `smooth_charts` proves joint
smoothness of every representative. Branch and double confluences, height
birth–death, mixed Morse cases and distant exchanges still need their geometric
incidence and boundary proofs. [Queffelec–Walker, §§4.4–4.5, 4.9](https://ems.press/content/serial-article-files/53108)

## Exact smooth coordinates and the finite catalogue

At the central height of MM10 the planar tangent directions are `(1,0)`,
`(0,1)`, `(1,1)`, `(1,m)`. The derivative of any smooth flag-preserving
ambient equivalence induces a common invertible planar linear map on these
four directions. Their ordered projective cross-ratio varies with `m`.
Allowing arbitrary permutations gives at most 24 orderings for any target
configuration. Compact support, orientation variants, exterior decorations and
normal framings cannot remove this obstruction to a finite list of fixed
smooth germs. The finite types index movie comparisons. An exact smooth
normal-form approach must retain the continuous parameters, or the comparison
can be proved by a deformation within the stratum followed by regular-strip
comparison. F applies the geometric marking to ball isotopies at lines 599–601
and makes no claim that these exact smooth equivalence classes are finite.

There is also a support constraint when the flag condition is imposed globally.
If a map `(P,w) ↦ (g(P),w')` is the identity off a compact ambient set, then
`g` is the identity. For each `P`, evaluate the map at a sufficiently large
`w`. Lean records this as `projection_eq_of_compact_support`. To permit
projected coordinate changes, require flag compatibility on the smaller
comparison germ while imposing the support condition on an ambient extension.
The flag condition on the transition region must be addressed separately if
the intended comparison needs it there.

For the **scalar reduced MM7 chart**, suppose `h(s,ξ)` is smooth across `ξ=0`,
`h_ξ(0,0)=0`, and `h_sξ(0,0)` and `h_ξξ(0,0)` are nonzero. The implicit
function theorem gives the critical graph `ξ=c(s)`. Taylor's integral formula
writes `h(s,ξ)=h(s,c(s))+(ξ-c(s))²Q(s,ξ)` with `Q` of constant sign `ε` near
the origin. Put `v=(ξ-c(s))√(εQ(s,ξ))`, `u=v(s,ξ)-v(s,0)` and
`σ=-2v(s,0)`. Then `ε(h(s,ξ)-h(s,0))=u²-σu`, and `u=0` precisely at
`ξ=0` locally with positive inward derivative. Further, `σ'(0)≠0` follows
from `c'(0)=-h_sξ(0,0)/h_ξξ(0,0)`. Lean now constructs this change of coordinates in
`ProjectionBranch.MM7.exists_reduced_height_chart` using TauCeti’s normalized
parametric Morse chart. It also constructs an inverse and proves smoothness in neighborhoods
on both sides. Extending these coordinates to a supported ambient map on the two
source branches, with full normal framing, remains a separate geometric step.

In the original S8 lines 7 and 136, once `s` is normalized to the parameter, the `ξ²`
coefficient in the reduced height is `c/24` for `c=∂u⁴h`. Thus
`∂ξ J=c/12`, and since `∂s J=b'/2`, the absolute slope of the implicit graph
at the base point is `|c/(6b')|`. A uniform lower bound on a neighborhood needs
a strictly smaller positive constant. Line 119 overstates necessity for bare
finiteness. For example `h=u⁶-su²` has zero fourth derivative at the origin
and no accumulating off-diagonal cusps.

The original S8 lines 115–119 label the cusp of a transverse double-curve flag as `MM3`/`MM4`.
In the frozen Bar-Natan and Queffelec–Walker numbering it is `MM9`. `MM3`/`MM4`
are the definite and indefinite double confluences. S8 line 158 also groups
`MM8` with this cusp, whereas `MM8` is a branch passing through a separate sheet. GM.3g corrected
these items in PR 344.

### Supported framed MM7 lift

In a centered `HeightGraph` chart with branch height `q(s,w)=h(s,w²)`, divide
the normalized inward coordinate by `ξ` using Hadamard's lemma. Its value at
`ξ=0` is the positive inward derivative. Taking the positive square root lifts
the reduced coordinate to signed depth and preserves the ordering of the
two sheets. The ambient formula lifts the source chart while retaining its
two ordered normal coordinates on a whole neighborhood of the branch point.
Its projection on the sheet depends only on the original projected point.

Retain the constant depth scale and the first-order boundary-height slope
in the target. The resulting ambient displacement has zero derivative at
the centered germ. A controlled bump cutoff and small-displacement isotopy
then produce a diffeotopy supported in any prescribed neighborhood in the
ambient time track. The motion preserves the outer parameter everywhere.
The source of this theorem is the adapted framed branch graph; obtaining
that graph from the general `FlagBranchChart` and identifying the boundary
movies with the decorated R1/R2 reference clips are further steps.

### An MM7 reduced flag does not imply a Whitney second jet

Take projected coordinates and depth
`((t − h)uQ, u², t; u)` with `h = u⁴ − su²` and `Q = s² + t² + u²`.
Since the physical coordinates include height and depth, the lifted surface is embedded.
The squared coordinate forces any distinct pair to have depths `u` and `−u`.
At those pairs `Q > 0`, so the actual unordered double curve is exactly
`t = ξ² − sξ`, where `ξ = u² > 0`. Its signed resolution and reduced MM7 flag agree
with the reference. The projected derivative drops rank exactly at `t = u = 0`.
For nonzero outer time, division of the first planar coordinate by `s² + t² + ξ`
is a smooth increasing planar coordinate change on a neighborhood of both real sheets.
Thus it gives the same ordinary boundary movies.

At the central point the projection on the fixed outer slice has kernel `∂u` and image
the height line. Consider the map taking `v` to the class of `D²P(∂u,v)` modulo
that line. Its rank is invariant under smooth source and projected target coordinate
changes: terms from the second derivative of the source change lie in the image, and
terms from the second derivative of the target change contain `DP(∂u) = 0`.
The rank here is one, from the second coordinate `u²`. The ordinary Whitney projection
has rank two for this test, from `u²` and the mixed term `tu`. Hence the reduced flag
alone cannot produce an exact Whitney chart on the central slice. A nonzero transverse
height derivative of the odd coefficient is a sufficient extra hypothesis for the
split-chart adapter in `ProjectionMM7SplitGraph.lean`. The example requires no further
movie move in F lines 596–601.

### MM7 reference sides

The three reference scenes from GM.1's `MM7Endpoints` fit in any neighborhood
of the standard germ by a single weighted dilation. It scales depth by
`a`, planar coordinates by `a^5,a^2`, height by `a^4` and outer parameter by
`a^2`, with `a>0`. The oriented crossing determinants acquire the positive
factor `a^7` when read using the original blue depth parameter. The two
ordered normal coordinates scale by `a^5,a^2` throughout the central depth
band. The signed rescaled model from the supported lift uses the actual
local time inverse and an additional explicit signed normal gauge.

On the negative reference parameter there is only the branch at height zero.
On the positive parameter the tangency at `−s²/4` lies strictly below the
bigon scene, which lies strictly below the branch at zero. These are the
relative model's actual event levels, including exclusion of tangencies in
the cutoff region. On the lower crossingless strip, a smooth positive ratio
of the two planar coefficients transports the oriented arc and fixes its
depth collars. Building the upper transport and the two decorated
R1/R2 clip realizations with compatible full germs is still required to
apply the ambient pasting theorem and identify the complete boundary movies.

### MM8 transversality check

The extra nonzero second derivative in S8 l.158 is a separate unfolding check.
For a negative control, use the standard branch of height `w²` and a regular
sheet of depth 2 with planar equation `y = s + t`. The resolved double locus
has projection `(0,w²,w²)`, so its coincidence with the regular sheet is
`s=0, t=w², x=0`. Its incidence equations are transverse in `(s,t,x)` and
the resulting curve is transverse to `w=0`, but its outer parameter is
constant. This does not satisfy the required quadratic unfolding.


### Second-order obstruction in MM10

The two-parameter affine chamber is also insufficient for exact smooth flag
changes. Replace the fourth sheet's equation by
`y - 2*x + t - s - t² = 0`. The other three sheets are unchanged. The quadratic
correction leaves all spacetime first jets at the quadruple point unchanged.
In particular it preserves the central still directions, the invertible
quadruple-incidence matrix and the distinct first derivatives of the four
R3 heights. If the original slope was `a ∈ {1/2, 1/3, 1, 0}`, its curved
track has coordinates `(u - a²*u², a*u)`. These are exactly the projected
three-sheet incidences.

Suppose a smooth flag change `(s,t) ↦ (σ(s),T(s,t))` takes these tracks to
lines of slopes `b(a)`. Its first derivatives give
`T_s + a*T_t = b(a)*σ'`. The second derivatives give
`H_T[(1,a),(1,a)] = b(a)*σ'' - 2*a³*T_t`, with all derivatives at the
origin. The left side is quadratic in `a`. Eliminating `b(a)` and taking
the third divided difference over the four slopes gives `σ'*T_t = 0`.
Thus this germ cannot be taken to any affine triple-height arrangement
by a smooth flag diffeomorphism, even allowing relabeling. Lean checks
the incidences, first jets and obstruction in
`ExceptionalQuadrupleCurvature.lean`.

The current quadruple rank test in `FlagGeneric.lean` (the `.quadruple`
case of `IsExceptional`) also permits a different degeneracy. The affine
sheets `x=0`, `x=t`, `y=0`, and `x+y+t=s` have independent spacetime
normals and transverse fixed-time triples, but the first two central still
directions agree. The triples containing both have the same height zero.
Pairwise still transversality is an independent flag condition. The
curvature obstruction persists with this condition imposed.

F l.599–601 asks for a comparison of movies under a one-parameter change.
It does not require a smooth exact affine normal form. A classification
can instead compare a germ and its linearization through a deformation
that keeps the flag conditions on both boundary movies, and transport
actual framed clips and their collars. The existing classification and
finite-cover interfaces still take the corresponding local geometry as
input.

### MM15 can lose the R2 on both sides

The mixed-saddle clause of [FlagGeneric.lean](../../ExoticS4/Lib/Movie/FlagGeneric.lean) tests the Morse index of one sheet, coincidence with a second immersed sheet, and regular height on that second sheet. These hypotheses allow the fixed-time double curve to be tangent to a null direction of the saddle Hessian. The two boundary movies can then both lack the R2 required by the [reference MM15](../../ExoticS4/Lib/Movie/ExceptionalModel.lean).

Use projected coordinates `(x,y,t)` and give the sheets constant depths 0 and 1. Take the first sheet to be the saddle `t=x²−y²` and the second to be the vertical plane `y=m x+s`, where outer time `s` is centered in the interior of the interval. These are slice embeddings on two disjoint plane sources. The projected sheets meet transversely even at the central point: the normal to the saddle has nonzero height component and the normal to the vertical plane has zero height component. At each fixed outer time their complete double curve is parametrized by `x`, with height

```
h(s,x) = (1−m²)x² − 2msx − s².
```

For `m²≠1`, the unique R2 occurs at `x=ms/(1−m²)`, height `−s²/(1−m²)`, on each sufficiently small noncentral slice. At **m = 1** the restricted height is `−2sx−s²`. Thus there is no R2 anywhere for either sign of nonzero `s`. At zero outer time the entire double curve has height zero. The saddle center crosses the vertical plane with nonzero outer velocity, as its signed normal displacement is `−s`. Lack of transversality of this crossing cannot explain the lost event.

For the whole certificate, take compact disk cores containing both central sources in their interiors. Neither sheet has a projection branch. Height on the second sheet is a coordinate; the first has exactly one isolated Morse saddle per slice. All ordered double incidences are regular and admit `(s,x)` charts, and there are no triples. Thus at each noncentral time the regular slice has only the Morse event. At the central time there is exactly the mixed saddle configuration. The constant-height double curve has vanishing second and third height derivatives, so it gives neither ordinary R2 points nor an MM9 cusp. Outer time on that double locus is a submersion. There is no distant exchange. This witnesses the post-#516 certificate mathematically, also with the proposed quadruple conditions of #603, which are vacuous here.

At a Morse critical point `p` on a regular fixed-time double curve `γ`, the second derivative of its restricted height is `Hessₚ(t)(γ′,γ′)` because `dtₚ=0`. Require this scalar to be nonzero, as well as transverse passage of the moving Morse point through the other sheet. Definiteness supplies the scalar condition in the MM14 case. For a saddle it is independent: the two null lines in the projective tangent line space are simple zeros, seen here from `∂ₘ(1−m²)=−2m` at `m=±1`. A local rotation of the second sheet changes the tangent while keeping the central incidence and its outer unfolding. This is an extra codimension-one condition on the mixed-saddle incidence and is avoided in generic one-outer-parameter movie comparisons. This example obstructs a general chamber-preserving comparison under the current certificate. It gives no counterexample to F lines 587–589 or 596–601, which call for generic choices.
