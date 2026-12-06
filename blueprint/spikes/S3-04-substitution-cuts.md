# S3-04. Shrinking a framed shell across a graft

VERDICT: PASS for the unary, positive-scale axial graph chart below. The two orders of one shrink and one graft are isotopic through actual framed exteriors relative to the cut collars. The input derivative is constant along the comparison. A compact-family comparison on the full exterior right module remains open.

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

## Scope at the excision handoff

This supplies the homotopy for one right action square in this chart. The test ranges over the displayed $a,b,q,f,\theta$ and fixed product banks. Families staying in these coordinates with common collar buffers and continuously varying smooth data use the same formula. The real lift and the single axial graph are chart hypotheses. For instance damping a lift whose two end values differ by $2\pi$ would rotate the prescribed inner framing. No contraction of arbitrary relative twists is used here.

F 378–398 asks for compact families of parametrized balls and framed tangles, also with the levels fixed. To use the comparison under substitution at F 427–438 one still needs compatible choices for compact families of finite trees, relative to already prescribed boundary families. These must cover moving, non-affine input charts, configurations and general framed tangles, including nontrivial relative framing classes. They must retain the limiting derivative on direction spheres, the bank germs and uniform positive collar buffers locally in the family, agree on overlaps up to coherent homotopy, and restrict on contracted edges, forgotten cuts and unit collars. An aritywise collar extension does not construct that system. No contradiction to F 378–404 or 421–438 arises here. X 1752–1760 uses enriched excision to identify Homs and their compositions; the shell isotopy alone gives no such identification.

The two-level framed shell comparison on this chart moves from TRL 3 to 4. The positive-radius support and ordinary-chain prerequisites in [C9](C9-cut-action.md) stay at 4. The enclosing II.1a / F.8 enriched comparison stays at TRL 3.
