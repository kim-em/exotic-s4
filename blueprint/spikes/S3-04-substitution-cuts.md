# S3-04. Shrinking a framed shell across a graft

VERDICT: PASS for the unary, positive-scale axial graph chart below. The two orders of one shrink and one graft are isotopic through actual framed exteriors relative to the cut collars. On a three-level tree, a triangle of such exteriors fills the two composite paths and restricts to the two-level comparison on the contracted face. The input derivative is constant throughout. A compact-family comparison on the full exterior right module remains open.

## The chart and its straightening

Use coordinates $(x,y,z)$ in a slab with room for the closed unit ball $P=B(0,1)$, and take cuts at $x=2,3$. Run one positive strand to the outer boundary at $x=4$. On both sides of each cut it is the axis with frame $(e_y,e_z)$. Cutting there gives two specified bank germs per cut, including the boundary sign on each copy. More generally take any finite ordered list whose closed collars miss the modification region and on which the given exterior is already product. Keep the exterior fixed off that region. The disk colors at the spherical ports have one framed point at the positive $x$ pole, in the radial product trivialization.

An operation in $P$ has input $C=B(ae_x,b)$ with $0<a$, $0<b$, $a+b<1$. Write $p=a+b$. Its shell strand, oriented by increasing $x$, is
$$
  (x,f(x),0),\qquad p\le x\le1 .
$$
Take any smooth $f$ compactly supported in $(p,1)$ with $x^2+f(x)^2<1$ in the interior. The strict axial inequality $x>p$ puts the interior outside $C$. In the oriented normal plane use
$$
  N_f=(-f',1,0)/\sqrt{1+(f')^2},\quad Z=(0,0,1),\qquad
  (N_f\cos\theta+Z\sin\theta,\;-N_f\sin\theta+Z\cos\theta).
$$
Here $\theta$ is a specified smooth **real lift**, zero on both end collars. Thus damping the lift keeps both port framings. For a concrete nonconstant test take $a=b=1/4$, a smooth nonnegative bump $h$ supported in $(5/8,7/8)$ with $h(3/4)=\max h=1$, and $(f,\theta)=(h/16,\pi h/3)$. At the peak the strand leaves the axis and the first normal has $Z$ component $\sqrt3/2$. One can also put a graph bump on the original exterior in $1<x<3/2$, with the same type of framing and axial collars. All formulas below allow it. The interval starts at the spherical pole, so an axial collar really is radial there.

For $0<t\le1$ define $R_t$ on these exteriors with a terminal round input. Shrink its radius about its own center by $t$, fill the newly exposed pole interval by the axis with its product frame, and damp the old graph data in the chart to $(t f,t\theta)$. Recompute the normal pair by the displayed formula using $(t f)'$. Use the identity on the prescribed product collars and on the fixed exterior beyond the chart. This is a particular simultaneous shrink and straightening choice. The path $t\uparrow1$ exhibits it as collar extension with a relative framed isotopy. Graph projection to $x$ proves embeddedness at every intermediate time, including when a bend is removed completely. The compact support at the joins gives equality on open germs and smooth gluing. Composition of two such choices is $R_s R_t=R_{st}$, since all inserted pole segments have zero graph and angle.

## Two orders on the same final input scale

Fix $0<q<1$. The first endpoint shrinks the exterior's input $P$ by $q$ and grafts the unchanged operation into $qP$. The second grafts into $P$ and applies $R_q$ to the composite at $C$. To pass between them, for **every** $q\le s\le1$ shrink the parent by $s$, graft by the positive similarity $u\mapsto su$, and apply the remaining shrink $q/s$ to the child of the composite. The original exterior bump is damped by $q$ in either order. In world coordinates the rest is

| Interval in $x$ | Height $y$ | Angle in the displayed normal pair |
|---|---|---|
| $[s,1]$ | $0$ | $0$ |
| $[sp,s]$ | $q f(x/s)$ | $(q/s)\theta(x/s)$ |
| $[sa+qb,sp]$ | $0$ | $0$ |

The terminal input is parametrized by $v\mapsto sa e_x+qb v$. Thus its actual derivative matrix is $qb I$ for **all** $s$, and its sphere of directions has the original ordered frame. Its center travels from $qa$ to $a$. Comparing pointwise over a single untransported center would give different endpoints. The shell in the table stays inside $sP$ on the middle interval by $q/s\le1$, and outside the child by axial order. Every changed point is in the original chamber. The outer and inner radial germs match to all orders, and the full framed restrictions to the two sides of each cut are constant.

For example at $q=1/2$ the peak of the graft moves from $x=3/8$ to $x=3/4$. It keeps height $1/32$ while the angle changes from $\pi/3$ to $\pi/6$. This distinguishes the two actual framed readings. The table gives a smooth family in the moving-input chart: extend $f,\theta$ by zero, evaluate the middle formula on the whole moving interval, and use an affine identification of its endpoints to trivialize the strand domain. The zero extensions are smooth across the moving seams, also at the parameter values where a product interval has length zero. The pole collars at the leaf are product in the moving input coordinates. One may continue that last product ray down to radius zero at each **fixed** $q>0$ and read the same direction and normals on the real blowup at $sa e_x$. This assertion uses the retained positive parent representative.

If a common physical leaf is wanted, identify the moving fibers by translation back to the leaf centered at $a$. For example flow the centers along the reverse track from $sa$ to $a$, using an $x$-translation vector field equal to the center velocity on a neighborhood of each moving closed leaf and cut off inside $P$. Such a uniform neighborhood exists since $a+qb<1$. The flow is literal translation near the leaf, with derivative $I$, and fixes the cut collars. Applying it to the table compares the transported first reading with the second relative to the same parametrized leaf.

## The three-level tree and its two composites

Insert a second shell with center $d e_x$, radius $e$, height $g$ and angle $\eta$ in the child's unit coordinates. Impose the same hypotheses, in particular $0<d$, $0<e$, $d+e<1$. Extend all profiles by zero. Write $E$ for the original exterior and $A,B$ for the two apertures. For $q\le v\le u\le1$, use the factors $u,v/u,q/v$ in order:
$$
  T(u,v)=R_{q/v}\big(R_{v/u}(R_u(E)\circ A)\circ B\big).
$$
The intermediate child's center is $ua$ and its radius before the last graft is $vb$. In the final exterior the leaf chart is $z\mapsto(ua+vbd)e_x+qbe\,z$. Its positive stretch and direction frame are constant on the whole triangle. In addition to the damped exterior profile, the world height and angle are
$$
  Y(x)=q f(x/u)+qb\,g((x-ua)/(vb)),\qquad
  K(x)=(q/u)\theta(x/u)+(q/v)\eta((x-ua)/(vb)).
$$
The two active intervals are $[u(a+b),u]$ and $[ua+vb(d+e),ua+vb]$. The inner one ends at or before the outer one starts because $v\le u$. The leaf pole is at or before the inner interval since $q\le v$. The gaps are the actual product rays exposed by the three shrinks. On each shell the local height attenuation is at most one, so the ball inequality proved for one shell applies there. Projection to $x$ is a smooth inverse on the strand image. Normalizing $(-Y',1,0)$ and rotating by $K$ gives both actual normal vectors, including on a disappearing gap. These formulas are smooth on a neighborhood of the parameter triangle since $u,v>0$ and the profiles are smoothly zero-extended.

| Edge | Reading of the whole shell |
|---|---|
| $v=q$ | The parent-to-child comparison for $E,A$, followed by grafting $B$. |
| $u=1$ | Graft $A$ first, then use the child-to-leaf comparison for $E\circ A,B$. |
| $u=v$ | The middle shrink factor is one. Forget the middle tree level by replacing $A,B$ with $A\circ B$. This gives precisely the two-level comparison for $E,A\circ B$. |

For the last row, in parent coordinates $A\circ B$ has center $a+bd$, radius $be$, height $f(w)+b\,g((w-a)/b)$ and angle $\theta(w)+\eta((w-a)/b)$. Substitution of $w=x/u$ into the two-level formula recovers $Y,K$ with $v=u$, including their derivatives. Thus the face equality holds pointwise on framed extensions. For the *cut* face, forget e.g. $x=2$ while retaining $x=3$. Sewing the two $x=2$ banks recovers a single straight interval with its original frame. Every $T(u,v)$ has that same open product region and the same two germs at $x=3$. Performing the comparison in the merged chamber gives the identical shell. This also works for deletion from any tested list of buffered cuts.

The staged composite follows $v=q$ and then $u=1$. The direct composite follows $u=v$. For $0\le t\le1$, set $D=q+(1-q)t$, $U=q+(1-q)\min(2t,1)$, $V=q+(1-q)\max(2t-1,0)$. A homotopy of the two comparisons is
$$
  (t,l)\longmapsto T\big((1-l)D+lU,\;(1-l)D+lV\big),\qquad 0\le l\le1 .
$$
Convexity keeps these arguments in the triangle. The endpoints are constant in $l$ and the ambient bank collars are fixed. The piecewise linear time is continuous in the smooth topology of framed strands. For example take both shells to have the bump from the two-level test and $q=1/2$. At $t=1/2$ the direct and staged readings have inner peaks at $21/64$ and $11/32$ with angles $2\pi/9$ and $\pi/3$, respectively. Throughout this homotopy the leaf derivative is $I/32$.

[FramedShellTree.lean](../../ExoticS4/Lib/Annular/FramedShellTree.lean) verifies the three edge identities on the entire coordinate record, the constant radius, joint smoothness of the actual points and ordered normal pairs, and equality of the framed readings throughout the product region above its wall. Smooth support, the embedded shell realization and the path descriptions are checked here. In particular the wall predicate in Lean by itself asserts only a product region and an input pole bound.

This gives a homotopy-coherent right-module comparison **for the unary graph chart at fixed positive shrink**. The triangle is the first composition check. More generally on a unary string use $t_i=q^{w_i}$ for barycentric weights $w_i$ summing to one, successively shrinking by $t_i$ between grafts. A zero inner weight composes the adjacent grafts by associativity, and a zero outer weight gives the corresponding whiskered comparison. For an identity graft, the two adjacent shrink factors multiply, exactly the addition of the corresponding weights. Finite iteration preserves the shell bounds and product germs by the same insertion calculation. The general operad with multiple inputs and moving colors still needs the relative compact-family construction below.

## Scope at the excision handoff

The test ranges over every pair of displayed shells, every fixed $0<q<1$, all parameters of the closed triangle, and the specified product banks. Families staying in these coordinates with common collar buffers and continuously varying smooth data use the same formula. The real lift and the single axial graph are chart hypotheses. For instance damping a lift whose two end values differ by $2\pi$ would rotate the prescribed inner framing. No contraction of arbitrary relative twists is used here.

F 378–398 asks for compact families of parametrized balls and framed tangles, also with the levels fixed. For F 427–438 the relative test is this. For every disk pair $(D^k,\partial D^k)$ carrying a compact family of composable framed exteriors with fixed admissible cuts, extend a compatible straightening already specified on the parameter boundary and the prescribed tree faces over the whole family, allowing collar sizes to shrink. Such choices must cover moving, non-affine input charts, configurations and general framed tangles, including nontrivial relative framing classes. They must extend through zero-radius strata for nested inputs with their relative scales, retain the limiting derivative on direction spheres, the bank germs and uniform positive collar buffers locally in the family, agree on overlaps up to coherent homotopy, and restrict on contracted edges, forgotten cuts and unit collars. An aritywise collar extension does not construct that system. No contradiction to F 378–404 or 421–438 arises here. X 1752–1760 uses enriched excision to identify Homs and their compositions; the shell isotopy alone gives no such identification.

The fixed-chart framed shell step moves from TRL 3 to 4, now including three-level coherence and the cut face. The Lean calculations check the coordinates of this same chart. The positive-radius support and ordinary-chain prerequisites in [C9](C9-cut-action.md) stay at 4. The enclosing II.1a / F.8 enriched comparison stays at TRL 3.
