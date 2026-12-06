# MM9 with the common three-crossing cube

Bar–Natan Fig. 12 (1298–1319) inserts the right parallel R2 pair and removes the left one through a common three-crossing scene. The two cut diagrams below are the exact `Site.right.expanded` and `Site.left.expanded` from [MM9Endpoints](../../ExoticS4/Lib/Movie/MM9Endpoints.lean). The calculation uses their raw shaded parallel R2 maps. The independently signed oriented comparison required by F 1272–1283 is a separate input.

## Same framed still, two tensor orders

Write a vertex as $((i,j),k)$ and the six arc labels as $P_0,P_1,B_0,B_1,S_0,S_1$, with $P$ the positive crossing, $B$ the paired negative and $S$ the negative spectator. The signs in physical order are $-,+,-$. The left and right cuts permute their tensor order from $(P,B,S)$ to $(P,S,B)$. From left to right the arc relabelling is
$$
P_b\mapsto P_{\neg b},\qquad B_b\mapsto S_b,\qquad S_b\mapsto B_{\neg b}.
$$
This preserves the crossing position, blue sheet and incoming/outgoing arrow at each tab. It conjugates the six-arc successor permutation and preserves the marked boundary cut $b$ on all eight resolutions. These checks against the actual cube objects are in [MM9Cube](../../ExoticS4/Lib/Gl2/Tangle/Movie/MM9Cube.lean).

The signed cylinder is this relabelling on each web with coefficient $(-1)^{jk}$. The two negative factors have degrees $j,k$ and the positive factor has degree $i-1$. The positive edge has sign $+1$ on both sides. A change of $j$ has original sign $(-1)^{i-1}$ and acquires $(-1)^k$ after the exchange. A change of $k$ loses $(-1)^j$. In each case the quotient of the two vertex signs is exactly the change in the edge sign. This accounts for every nonzero block and its inverse. The unsigned saddle entry is diagonal in the six arc colors. It has support when the source state is admissible and the two colors at the changing crossing agree, and its nonzero value is that common pigment unit. Closing the remaining joins imposes the full admissibility condition. Thus the unsigned part is carried to the same entry by the relabelling, including when a pair of tab names is reversed. This proves the signed cube squares over the generated foam matrices.

## The full raw comparison

Use the actual placed parallel inclusion on the right, the inverse middle cylinder, and the actual placed parallel projection on the left. At each one-crossing endpoint there are two vertices $v=0,1$ in degrees $0,1$. Each vertex consists of two open arcs up to subdivision. The resolution at $v=0$ exchanges the retained boundary ends, and at $v=1$ it joins like labels. This can also be seen by tracing the contracted webs. In the following table $F_0,F_1$ denote the two labels from the flat exchanged matching, and each list follows a path from the incoming mark until the outgoing mark.

| Cut | Vertex | Path from incoming mark 0 | Path from incoming mark 1 |
| --- | --- | --- | --- |
| Left | 0 | $F_0,S_0$ | $S_1,F_1$ |
| Right | 0 | $S_0,F_1$ | $F_0,S_1$ |
| Left | 1 | $F_0,S_1,F_1$ | $S_0$ |
| Right | 1 | $S_1$ | $F_0,S_0,F_1$ |

The closing one-crossing cylinder identifies the two resolved webs by the colors at the outgoing marks. At each vertex it is the subdivision cylinder to the two-arc matching followed by the inverse subdivision cylinder for the other cut. The only differential is a saddle and its entry on these identified states is zero unless the two outgoing colors agree. On a common color $x$ its entry is $r_x$ on both cuts. Hence the endpoint comparison commutes with the actual crossing edge, even on the equal-color states.

To compare the moving clip with that cylinder, consider a fixed state specified by the outgoing colors $(x,y)$ at either one-crossing endpoint. Boundary support rules out all coefficients changing either color, and homological degree rules out an off-degree block. Both R2 maps have support only in the pair vertices $(1,0)$ and $(0,1)$. After exchanging the two negatives, the only surviving path from $v=0$ uses $(1,0)$ for both R2 maps. These maps extend and restrict the survivor coloring with coefficient $+1$. There is no Koszul minus sign in this vertex.

For $v=1$ only the other pair vertex $(0,1)$ survives, so the middle resolution is $((0,1),1)$ on both cuts. On the right the two circle components in this resolution have arc labels $\{P_0,B_0\}$ and $\{P_1,S_0\}$. The right insertion forces the pair boundary colors to equal $y$ and creates the first circle of freely chosen color $z$. It contributes $-r_y/r_z$. The relabelling carries that first circle to the component containing the left pair's port $0$. Left removal therefore forces $z=x$, and caps the other circle, now of color $y$, with coefficient $+r_x/r_y$. These entries follow by substituting `gammaActual_val`, `betaActual_val` and the survivor identities into the circle corrections of [ParallelMaps](../../ExoticS4/Lib/Gl2/Tangle/Reidemeister/ParallelMaps.lean). The recut at this vertex contributes $-1$. The full product is
$$
(-r_y/r_x)\,(-1)\,(r_x/r_y)=1.
$$
The same formula applies when $x=y$. This exhausts every block in both degrees and gives the raw closing cylinder on the whole one-crossing complex. Time reversal gives the same calculation with $x$ and $y$ exchanged.

[MM9Clip](../../ExoticS4/Lib/Gl2/Tangle/Movie/MM9Clip.lean) proves `moving_eq_stationary` as an exact chain-map equality in the left-to-right reading and `moving_reverse_comparison` by composing the explicit local R2 homotopies in the geometric order. [MM9Ends](../../ExoticS4/Lib/Gl2/Tangle/Movie/MM9Ends.lean) constructs and verifies the two subdivision cylinders from the common negative crossing. The comparison is entrywise in the generated foam model and needs no crossing peeling or generic-fiber faithfulness conjecture. Bar–Natan 1418–1427 only needs the comparison up to sign. The Koszul convention at F 1283 is essential to getting the same sign in both degrees here. No paper discrepancy follows from this example.
