# S3-01. Can an R2/R3 exchange accumulate at MM6?

VERDICT: PASS for the interior MM6 face under the rank, Hessian and transverse-passage tests in [GM3-existence](GM3-existence.md). The two event heights have quadratic contact with a nonzero coefficient. This supplies one local hypothesis of diagonal excision. The weaker Lean incidence predicate alone needs a repair.

## Which configurations?

Fix one smooth family in a Design B fragment and an interior point of its continued core. At outer time $s_0$ let three **distinct** regular, movie-height-submersive projected source patches meet. In the still, the first two strands are tangent and the third is transverse to both. Restrict the two event configurations to these patches, with R2 on sheets 0,1 and R3 on sheets 0,1,2. In the ordered product of the two event configurations, two pairs of entries become equal at the limit, one pair on each shared sheet. Within the triple all sources stay distinct. Finite permutations give the other labellings.

For every such germ satisfying the following tests there is a neighborhood of the limiting configuration with no punctured equal-height pair of these types. The estimates are uniform on compact interior families of these tested charts, allowing the center to vary. Relative existence of such charts, a comparison between different admissible flags and selection of end heights are separate inputs. No exceptional times or number of branches away from this neighborhood are prescribed. [T4](T4.md) · [T4b](T4b.md)

## Solve at the same outer time

Translate the center to $s=t=x=y=0$, keeping $t$ as the actual movie height. Use a planar $x$ nonconstant on the common tangent. On the first two sheets $(t,x)$ are coordinates by the inverse function theorem (IFT), so their images are $y=f_i(s,t,x)$. For the third sheet use any local submersive defining equation $q(s,t,x,y)=0$. This includes a vertical third strand. Put $g=f_1-f_0$. All unmarked derivatives below are at the center.

At the tangency $g=g_x=0$. Fixed-time regular double incidence gives $g_t\ne0$ since the spatial difference covector is $(g_t,g_x)$. Solve $g(s,H(s,x),x)=0$ uniquely for $t=H(s,x)$. Then
$$
 H_s=-g_s/g_t,\qquad H_x=0,\qquad
 A=H_{xx}=-g_{xx}/g_t\ne0.
$$
The last inequality is precisely the Morse Hessian on the fixed-$s$ double fiber. On that fiber the R2 equation is $H_x(s,x)=0$. The IFT gives its unique solution $x=a(s)$ and **$t_2(s)=H(s,a(s))$**.

Restrict the third sheet equation to the double:
$$
 B(s,x)=q(s,H(s,x),x,f_0(s,H(s,x),x)).
$$
Here $B_x=q_x+q_y(f_0)_x\ne0$ because the third strand crosses the common still tangent. Equivalently, after the double elimination this is the fixed-$s$ triple rank test. Solve $B(s,b(s))=0$ uniquely. Thus **$t_3(s)=H(s,b(s))$**. Both solves use the same $s$; neither height is an independent outer parameter.

Write $L=(d/ds)H_x(s,b(s))|_0$. The rank test for the triple crossing the R2 locus inside the double surface is $L\ne0$: the determinant of $d(H_x,B)$ in $(s,x)$ is $B_x L$. In particular
$$
 a'=-H_{xs}/A,\quad b'=-B_s/B_x,\quad
 v=b'-a'=L/A.
$$
These are actual graph jets. For example $H_{xs}=-(g_{xs}+g_{xt}H_s)/g_t$ at the collision. Changing the double-fiber coordinate multiplies the Hessian and the squared relative speed by reciprocal factors. Scaling the third defining equation by a unit leaves $b'$ unchanged.

Set $d=b-a$. Taylor's integral identity in the fiber, based at the moving R2, gives the **exact** difference
$$
 t_3(s)-t_2(s)=d(s)^2\int_0^1 (1-u)H_{xx}(s,a(s)+u d(s))\,du
 =\frac{L^2}{2A}s^2+O(|s|^3).
$$
Both heights start with the same drift $H_s s$. More explicitly, with $T=H_{ss}-H_{xs}^2/A$, their quadratic coefficients are $T/2$ and $(T+L^2/A)/2$, respectively. The sign of the gap is the sign of $A$, on **both** punctured sides. Reversing outer time negates $v$ and preserves the coefficient. Reversing movie height negates $A$ and the gap, reversing the order of the two events. In the [reference](../../ExoticS4/Lib/Movie/ExceptionalTriple.lean), $H=-x^2$, $a=0$, $b=s$, so the coefficient is $-1$.

Shrink to an interior box where $H_{xx}$ keeps its sign and $|H_{xx}|\ge |A|/2$, and $(b-a)'$ keeps its sign with magnitude at least $|v|/2$. The segment in the integral stays inside the box. The mean value theorem gives $|d(s)|\ge |v|\,|s|/2$ and hence
$$
 |t_3(s)-t_2(s)|\ \ge\ |A|\,|v|^2 |s|^2/16.
$$
The IFT uniqueness neighborhoods contain every solution of the respective equations in the restricted charts; the other pairs stay transverse. Thus there is no distant exchange approaching this face, even if every off-diagonal crossing elsewhere is isolated. Including the central MM6 itself leaves a singleton in this chart for the combined MM6/associated-exchange set.

For a uniform version take a compact parameter set of centers with jointly smooth graph data on an open interior extension (a single center is allowed). Center $s,x,t$ at each collision. The parameter IFT, or the uniform nonzero minors on slightly smaller boxes, gives the two branches throughout each such box. On a finite subcover take the minimum of the positive time radii and gap constants after shrinking inside the graph domains. Equivalently use positive lower bounds for $|A|,|v|$ on the compact centers and uniform continuity on the buffered boxes. This yields a common radius and bound measured from **each center's own time**. No common radius follows for an unbounded collection of germs approaching a failed minor.

**Test of the weaker contract.** In [FlagGeneric](../../ExoticS4/Lib/Movie/FlagGeneric.lean), `tripleAtDoubleExtremum` requires a triple containing a regular double extremum. Take $y=0$, $y=x^2+t$, $x=\phi(s)$ at distinct depths, with $\phi(s)=e^{-1/s^2}\sin(1/s)$ extended by zero. All fixed-time ranks above and the Hessian hold at the center, but $L=0$. The gap is $-\phi(s)^2$ and has infinitely many zeros approaching zero. Those zeros are repeated same-site coincidences, not transverse distant exchanges. This refutes local isolation from the bare predicate; it satisfies neither the full passage test at the limit nor the strengthened hypothesis of this spike.

## Partial diagonals for finite extraction

Use configurations of ordinary sites (Morse, R1, R2, R3) in a product at **common outer time**, quotienting finite sheet orderings or taking one fixed labelling at a time. A collision can identify sources *inside* one site, *between* sites, or both. Four distinct sources above a projected point give a quadruple; three sources converging to one immersed source are a different face. The rows list local obligations; a normal form for a representative need not give a local bound for perturbed germs.

| Limiting configuration | Candidate(s) | Control needed for the exceptional/exchange set |
|---|---|---|
| Separated projected sites, no repeated entries | Distant exchange, any unordered pair of ordinary types | Ordinary continuation and simple zero of the height difference isolate the crossing. Joint tests exclude a third event at that height, simultaneous exceptions or simultaneous exchanges. Relative closedness on this open stratum is also needed. |
| Two entries of one site approach one source | Ordinary R1; MM1/2, MM7; MM12/13 if the source height is critical | Immersion excludes at regular projections. On the resolved branch use the reduced Jacobian and fifth-jet tests. For exchanges compare the two R1 heights at a time fold, the boundary R1 with the interior R2 at MM7, or the critical height with the branch at MM12/13. [S8](S8.md) gives local bounds for the branch-fold/horizontal/cusp equations. |
| Repeated event sites on the same immersed sheets | MM3/4 (two R2); MM5 (two R3); MM9 (two R2); MM11 (two Morse) | Need separated heights of the two roots on the born side. Use the height slope along the time fold, including the non-null kernel-of-height test for MM4; for height cusps/births compare the critical values on the two sides of the fiber extremum of the critical locus. |
| Singleton and double share one source at a regular projection | MM14/15 (Morse and R2) | Need restricted double Hessian nonzero even at a saddle, transverse passage, and an actual Morse/R2 critical-value separation estimate. |
| Double and triple share two entries, three distinct limiting sources | MM6 (R2 and R3) | The bound above supplies local finiteness of this component, with either labelling or time orientation. |
| Two entries of a triple coalesce, third stays separate | MM8 (R1, R2 with separate sheet, and one-sided R3) | First mixed singular-source face after MM6. Use the squared-separation half-chart and compare **all** pairs of its ordinary heights on their common domains. |
| Two different triples limit to one projected quadruple | MM10 (four R3s) | Fixed-time triple rank continues each triple. At equal height their two common transverse sheets have a unique local planar crossing, so both triples would give a quadruple. Total quadruple rank isolates that incidence. Need this argument in actual charts for all six pairs. |
| Further clusters or extra sheets/events at an exception | Higher multiplicity or simultaneous limits | A convex component of the second kernel derivative excludes a three-source cluster. Two branch clusters, branch plus two separate sheets, five distinct sheets, and extra independent incidences require the respective rank/avoidance tests. Apply to each cluster of a multisite configuration, including separated sites at a limiting exceptional height. |
| Core edge, closed protected set or stationary end | Relative versions of all rows | Use the continuation beyond a core edge and admitted ordinary protected/end profiles, including mixed active/frozen configurations. A fixed global flag need not admit the endpoints. |

**Next face in the pair/triple calculation.** At $\Delta_{12}\setminus\Delta_{123}$ of a triple, the graph coordinate $x$ above is no longer a coordinate on two distinct immersed patches. In the MM8 quotient let $\xi$ be squared half-separation. Invertibility of the boundary incidence matrix gives an inward triple curve, and its nonzero time slope lets it be read at fixed $s$ on one side. The normal tests on the separate sheet also govern its R2 with the branch patch. These are inputs to the remaining height comparisons. The model heights $0,s,s/2$ do not prove separation for nearby graphs. [Mixed-branch analysis](../notes-gm3-squared-separation.md) · [Reference and slope tests](GM3-existence.md)

Precisely, for **each** such limit $z$ in a compact continued configuration core $K$, one needs a neighborhood $U\in\mathcal N(z)$ for which $(E\cap U)$ is finite. Here $E$ on this face includes the branch-through-sheet exceptions and exchanges between the R1, the branch/separate R2 and the inward triple, wherever both tracks exist. A sufficient estimate gives at most the central MM8 and no pairwise equality of distinct sites in its punctured chart. The MM6 bound supplies this same hypothesis for the regular double/triple face only. To apply [finite_of_diagonal_excision](../../ExoticS4/Lib/Movie/FlagDiagonalFiniteness.lean) to the union, use a closed union $D$ of limiting faces in the compact core, local finiteness on **every** face (including their intersections), $E\setminus D=C\cap(K\setminus D)$ for some closed $C$, and isolated events off $D$. Finiteness of the projected set of outer times then follows by taking an image.

**Ledger.** S3-01 interior MM6 height exclusion moves from TRL 4 to 5 for the graph calculation. GM.3s branch-chart work retains its existing local rating; GM.3 global exhaustiveness stays at TRL 4. The calculation neither constructs a generic relative family nor identifies decorated clips. F 578–586 specify a geometric marking and slicing; F 587–598 allow generic choices and local frame transport; F 599–601 use geometric comparisons. No statement in those lines is contradicted. Deriving their finite diagrammatic realization still requires the other faces and the relative existence and reading results.
