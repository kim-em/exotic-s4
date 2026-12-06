VERDICT: REPAIR — The framed cylinders give the same marked cohomology class on the characteristic-zero $O$ vacuum. The marked realization of this equality in the sewn Lean model remains an input.

# S3-23 — The integral boundary of the $O$ vacuum

## Relative calculation for the actual side

Fix the outer piece $O$ of X 449–453, 467–474, 514–523 and the cut $Y=\partial O$ of X 1640–1643, 1991–1997. The fiber and base of the original bundle are connected. The solid-torus-times-interval corner filling attaches along a nonempty connected corner, so it preserves connectedness. Its two solid-torus end faces fill the corner holes of seams 0 and 7, with an exceptional fiber on the seam 7 side. The eight resulting seam pieces are connected and their slot graph is connected. For example, $03,06,05,13,23,46,57$ is a spanning tree from X Figure 2 and Table 1 (558–562, 583–591). All of $\partial O$ is this sewn boundary. The four polygon-cap boundaries in X 449–461 belong to the later exterior $W$.

Take $C=Y\times[0,1]$, with time increasing from $O$ towards the free end. Give each level the boundary orientation of $Y$ and take time first for the orientation of $C$. Integral suspension identifies
$$
 H^1(C,Y\times\{0,1\};\mathbb Z)\simeq H^0(Y;\mathbb Z)=\mathbb Z.
$$
The positive generator evaluates to $1$ along every increasing vertical interval. Equivalently its Poincaré–Lefschetz dual is the positively oriented interior slice $[Y\times\{1/2\}]$. The tested quantifier is **every integral cylinder displacement** with those two ends fixed, including the signed generator in X 8114–8117.

The action on the relative lift is the connecting homomorphism $\delta_O:H^0(Y;\mathbb Z)\to H^1(O,Y;\mathbb Z)$ (X 8116–8120). Attach the collar to get $O^+=O\cup_Y C$ with free boundary $Y_1=Y\times\{1\}$, an equivalent pair to $(O,Y)$ by stretching an existing boundary collar. Use the continuous function $t:O^+\to[0,1]$ equal to collar time and zero on $O$. For $n\in\mathbb Z$, take the integral singular zero-cochain $f_n(x)=n$ on $Y_1$, zero elsewhere. Singular zero-cochains are functions on points. The connecting cochain for $n$ is
$$
  df_n(\sigma)=f_n(\sigma(1))-f_n(\sigma(0)).
$$
It vanishes on simplices of $Y_1$ and on the original $O$. On the collar it is relative to both ends and evaluates to $n$ on a vertical interval. Thus this represents the same displacement under the collar-to-side map, with the chosen sign. The zero-cochain $f_n-n$ vanishes on $Y_1$ and $d(f_n-n)=df_n$, so $\delta_O(n)=0$ integrally. Dually the slice represents the boundary of the fundamental chain of the truncated $O^+$. The displacement for $n=1$ is nonzero on the cylinder and exact on the glued side.

In a $K(\mathbb Z,1)$ model of the difference of lifts (F 220–228, 943–945, 964–977), choose a based loop $\ell_n:[0,1]\to K(\mathbb Z,1)$ of winding $n$. The collar displacement capped off by the constant map on $O$ is represented by $x\mapsto\ell_n(t(x))$. The homotopy $(s,x)\mapsto\ell_n((1-s)t(x)+s)$ contracts it to the based map and is constant on $Y_1$ for all $s$. This fixes the actual remaining boundary throughout the lift comparison.

## The two readings of one generator

Fix one color, the empty boundary object with the trivial lift at both ends, and one copy of the volume $u$ of X (10.1), 6367–6379, 8039–8058. Work before ordinary slot or first-jet localization. The marking is the one on ordinary lifted cylinders and $O$-fillings from F 245–250, 263–280, 943–945, 955–962, and the sector comparison is supplied. The marked placement claim quantifies over the choice of disjoint product push-offs for these two readings, with the fixed empty ends and the characteristic-zero marking of this $O$-filling.

Use the eleven slots
$$
  0|3,\ 0|5,\ 0|6,\ 1|3,\ 1|4,\ 1|7,\ 2|3,\ 2|4,\ 2|5,\ 4|6,\ 5|7 .
$$
At each slot $e=i|j$ choose an embedded product collar $D'_e=T_e^2\times[-a_e,a_e]$ in $Y$ with $r$ increasing from the $i$ to the $j$ bank, disjoint from the other collars. Orient $T_e$ by $(\partial_r,\operatorname{or}(T_e))=\operatorname{or}(Y)$. Let $M_i$ be the trimmed seam cores, including the two exceptional solid tori in their respective cores 6 and 7 (X 514–543, 6281–6286, 8098–8106). At this slot the numerator has one positive copy of $T_e$ at $r=-a_e$ and one negative copy at $r=a_e$. These signs follow from the outward normals of the two cores. Use one common slot chart. The linear coordinate identifications act on the torus, and the collar signs come from the chosen common coordinate $r$.

Write $N=\prod_i b_i$ and $D=\prod_e t_e$ for the two unnormalized readings. The numerator places the free-leg boundary sheets of each $M_i$ with its volume as bounding chain (X 6281–6286, 6367–6372, 8042–8053). The solid torus on each cable absorbs the filled leg. The denominator places one opposite pair in each slot, as in X 2268–2273. Horizontally the pair traces the identities on a core and its dual, with readings $\operatorname{tr}(G)$ and $\operatorname{tr}(G^{-1})$. Their product is $t_e$ with coefficient one (X 162–171, 3621–3627). Its bounding three-chain is the torus times an interval joining the push-offs and has sign $-[D'_e]$ in the common bank positions by the order of X 8109–8113. To see that the local lift is determined, let $V=T_e^2\times[-b,b]$ be a slightly larger slot neighborhood, with lateral boundary and both time ends prescribed. Then
$$
  H^1(V\times I,\partial(V\times I);\mathbb Z)
    \cong H^0(V,\partial V;\mathbb Z)=0.
$$
This gives uniqueness up to relative homotopy for a fixed supported pair there. Cutting through the slot retains the whole induced lift path even where the underlying cut tangle is empty (F 943–952, 974–977).

### Framed half-turn and displacement

Place the sheets at an interior cylinder time, using disjoint product push-offs to arrange the factors. Each insertion has bidegree $(0,0)$ from the degree-zero identity trace and the product torus of Euler characteristic zero. On disjoint supports ordered stacking can be moved to simultaneous placement, with the identity traces retained. In a slot chart $T_e^2\times B_R(0)$ in $C$, write $w=(t-\tfrac12)+\mathrm i r$ in the collar–time plane. Choose a disk containing both push-offs $w=\pm\mathrm i a_e$ whose closure misses the cylinder ends. For a smooth cutoff $\rho$ equal to $1$ on a neighborhood of the squared radii $[0,a_e^2]$ and $0$ near $R^2$, use
$$
  F_s(z,w)=\bigl(z,\exp(\mathrm i\pi s\,\rho(|w|^2))w\bigr),\qquad 0\leq s\leq 1 .
$$
Radius is fixed, so the inverse uses the negative angle. This is stationary outside the slot disk, has derivative $R_{\pi s}$ in the normal plane along the two tracks, and exchanges the push-offs at $s=1$. It carries the orientation of each moving sheet. It compares the two ordering conventions by carrying the positive sheet to the positive reading and the negative sheet to the negative reading. Use the product normal frame $J_+=(\partial_t,\partial_r)$ on the positive sheet and $J_-=(\partial_t,-\partial_r)$ on the negative sheet. These give the normal orientations compatible with the signed torus orientations. Along the track the pushed frame is $R_{\pi s}J_\sigma$. To make the ambient motion carry the product frame, postcompose $F_s$ near each center $w_\sigma(s)=F_s(w_\sigma(0))$ in the disk with
$$
 w_\sigma(s)+v\longmapsto w_\sigma(s)+
      \exp(-\mathrm i\pi s\,\beta(|v|^2))v .
$$
Choose the small disks around the centers disjoint and inside the slot disk. The cutoff $\beta$ is $1$ near zero and $0$ near the disk boundaries. The corrected derivative on each track is $R_{-\pi s}R_{\pi s}=1$, so it carries $J_\sigma$ to the matching product frame. Both rotations are constant in $z$, so loops in the torus introduce no normal winding. The eleven motions have disjoint supports, fix both empty ends, and extend by the identity across the attached $O$.

After moving a slot lift with the frames, its transported local bounding chain and the signed straight collar chain have the same sheet boundary. Their difference bounds in the slot neighborhood since $H_3(T_e^2\times B_R)=0$. Thus the local half-turn contributes no additional integral lift class. With the sheets in common position, take fundamental chains from a compatible triangulation at one common cylinder time. Then
$$
 \partial\sum_i[M_i]=-\partial\sum_e[D'_e],
 \qquad
 B_N-B_D=\sum_i[M_i]+\sum_e[D'_e]=[Y\times\{1/2\}].
$$
At each torus the same chain occurs with opposite boundary signs. The rightmost notation denotes the fundamental cycle in this representative. For coincident framed Thom data the difference of the two trivializing paths is dual to the closed difference of their bounding chains (F 220–228, 960–977). Equivalently evaluate the dual cocycle of this cycle on an increasing vertical interval over an interior point of a core. Its one positively oriented transverse intersection gives $+1$. This is numerator minus denominator with the time orientation fixed above. The displacement is therefore the cylinder generator computed in the first section. Its contraction on $O^+$ gives a relative homotopy of the two lifts on the same framed $O$-filling. Reversing the collar convention in the reflected action reverses the displacement and still gives zero on the glued side.

## From the marked action to the sheet boundary

Let $x_0$ be the class of the empty $O$-filling before localization. F 276–285 takes gluing each cylinder to the empty filling to the action of the corresponding boundary class. The two outputs are $[N]x_0$ and $[D]x_0$. The framed homotopy and the relative lift homotopy identify these outputs by F 955–962. This is a relation on the specific vacuum class. The cylinder lifts before gluing retain their nonzero relative displacement. The length-zero marking uses the actual cut tangle with its lift, as in F 263–280 and X 2282–2288.

In a dg realization with the marked localization, the images of $[N],[D],x_0$ must be the placed numerator, placed denominator, and $[M.kOf]$ at $a=M.ptf$. This is the marked comparison required to use the geometric result in Lean. Use the left action $L=M.Kf$, reflecting the glued cylinder through the prescribed collar convention if the boundary presentation takes the opposite variance. F 248–250 reflects both readings with the coorientation carried through. For closed representatives `numerator` and `denominator`, and $x=M.kOf$, the transported equality means
$$
 [\,L.\mathrm{actL}(a,a,\mathrm{numerator},x)
      - L.\mathrm{actL}(a,a,\mathrm{denominator},x)\,]=0 .
$$
The cochain is closed by the dg action rule. By `GComplex.cls_eq_zero_iff_exists` it supplies exactly `sheetDifference` of [`volumeBoundary_of_sheetDifference`](../../ExoticS4/Paper/Page.lean), namely $dy=\mathrm{numerator}\cdot x-\mathrm{denominator}\cdot x$. Projecting a preimage to bidegree $(-1,0)$ suffices. The isotopy and lift homotopy give geometric witnesses and determine a cohomology equality in the marked module. A particular primitive in the sewn dg module depends on a chain-level realization of the marking.

The prescribed normalized volume gives $[N]=[D][u]$, and the chosen localization makes $[D]$ invertible on the module (X 7975–7976, 8003–8008, 8126). In the marked model the lemma then gives the boundary in `PageEstimate.volume_fixes_kO`. With the supplied sector sign, `negativeVacuumPrimitive` and `kO_plus` apply to the marked vacuum, so the class of the lower-path unit factors through the plus sector as used in X 8139–8146, with its pointed cone modeled by the existing primitive.

For X 8121–8125, passage from this fixed characteristic-zero marking equality to reduction requires the two readings and their vacuum action to come from a compatible integral marked model. In such a model their fixed difference is a cocycle that vanishes after tensoring with $\mathbb Q$. Flat rationalization then kills its class by some nonzero integer, and inverting that integer makes it a boundary. Further base change carries the boundary to the reductions. Pure-color placement carries it to the separated lattice when that placement preserves the marking. The characteristic-zero marking theorem in F 237–280 supplies the marking used here. The integral marked action and its compatibility with the chosen reductions remain inputs to that extension of X 8121–8125.

## Readiness

The relative map goes from TRL 4 to 5. The framed, lifted comparison and the marked characteristic-zero calculation on this vacuum go from TRL 4 to 5. The enclosing IV.11/C11 pointed geometric handoff stays TRL 4 → 4. The marked comparison carrying the actual unlocalized readings and unit to the Lean model is still needed, and `PageEstimate.volume_fixes_kO` remains an input. IV.12 remains proved from its fields.
