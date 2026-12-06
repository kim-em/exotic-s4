VERDICT: PASS for the marked positive-width strip calculation and its Lean cyclic identities. The split special-fibre detector is proved in Lean. The placed cap sector and sewing of a bank-local reading to a page Hom are checked below. Identifying the full strip bimodule and constructing the local reading for an arbitrary disk remain open. The strip calculation is TRL 5, geometric K.5c.4 remains TRL 4, and assembled C4 remains TRL 3.

# S3-11. Close the saddle and cap dot around the auxiliary disk

## Marked exterior

Use the two balanced back wires of [T2](T2.md), with the first crossing order positive-first and the second negative-first. The front disk contains the through matching $I$, the turnback $F$, the saddle $s:I\to F$ and the dot $g:F\to F$ on the cap at foot 0. Keep the T2 shade transport, including the dual mark between the back wires. Put the three coupons $s,g,t$ in that order at $1/4,1/2,3/4$ of the circle parameter of the auxiliary disk. Here $t:F\to I$ is the reverse band, normalized by the once-dotted sphere. Realize the two bands in separate disk slabs by the two readings of the Morse chart $uv=0$. The outside strips are products, with the same four parametrized feet on the two banks of each slab. Put the braid transport in the cut chart of T2 and use product parametrizations in the gaps. This gives a closed auxiliary word with cuts before $s$, between $s$ and $g$, and between $g$ and $t$. The return band touches only the auxiliary disk. [T2](T2.md) · [Reverse band and its sign](T7.md)

In an independent product strip keep two oppositely oriented spectator wires with fixed parametrizations. There are two intersections with the active primary cut and two with the disjoint spectator cut throughout. Use product framings and the unlifted, fixed-chart sewing. Work over $A=\mathbb Q[T]$ and test the resulting classes also at $T=0$. The auxiliary disk uses one blue foam parameter. The test concerns these three cuts, their product-collar rotations, the T2 fusion of $s,g$, and the identity at either matching. The back wires and the spectator remain present in both fibres. [Positive-width charts](S5.md) · [Width conventions](R11.md) · F 2485–2496, 2564–2574, 2590–2595.

Write $L$ and $R$ for putting the disk before and after the fixed point braid. Write $\sigma_a:L(a)\to R(a)$ for the signed two-wire slide, acting on columns. Let $C$ be the two-object disk category of the flat matchings $I,F$, with the foam Homs in homological degree zero and their quantum grading retained. The coefficient at two exposed banks is
$$
 P(a,b)=\operatorname{Hom}_{\rm foam}(L(a),R(b))\otimes_A S,
 \qquad S=A[p,v]/(p^2-T,v^2-T).
$$
Here $p,v$ are the two spectator dots. The Hom is the complex of maps between the placed crossing complexes. An exterior coupon has an incoming bank $L(a)$ and an outgoing bank $R(b)$. Adding a slab at the incoming bank precomposes with $L$ of its foam, and adding one at the outgoing bank postcomposes with $R$ of its foam. These are the two actions on $P$. The equality of the two orders follows from composition of the three slabs. The spectator uses disjoint juxtaposition, with the two possible end placements of a dot both acting by multiplication on $S$. Thus all the following chains lie in the same normalized geometric-strip reading $CC(C;P)$, with the marked exterior as its coefficient. [Cyclic coefficient and reduction](../../ExoticS4/Lib/Strict/TraceModules.lean) · [Cyclic differential](../../ExoticS4/Lib/Strict/TraceBoundary.lean)

## The cyclic face and the two-letter primitive

Write $[f;m]$ for the normalized length-one word with $f:a\to b$ and $m\in P(b,a)$, and $[u]_a$ for length zero at $a$. We suppress the tensor with $1\in S$ in the formulas. For a closed even $f$ the differential is
$$
 D[f;m]=-[f;\partial m]+[R(f)m]_b-[mL(f)]_a.
$$
The two faces put the coupon $f$ at the outgoing and incoming banks, respectively. The cyclic face has the leading minus from the bar differential, and the Koszul factor is $+1$ because the rotated letter has homological degree zero. In length two, put $m=\sigma_I L(t):L(F)\to R(I)$. The incoming-bank face of $[g|s;m]$ lands in the $F$ summand and slides the dot into the return slab. In the given order the complete boundary is
$$
 D[g|s;m]=[gs;m]-[g;R(s)m]-[s;mL(g)].
$$
The last term is the cyclic one. It retains the saddle as a bar letter and reads the returning coefficient at the other bank as $mL(g)=\sigma_I L(tg)$. The other end face reads $R(s)m$ with the dot retained as a letter. Both formulas also apply with an arbitrary spectator coefficient in $S$. [Raw face and Koszul rotation](../../ExoticS4/Lib/Strict/TraceBoundary.lean) · [Normalization as a chain map](../../ExoticS4/Lib/Strict/TraceComplex.lean)

For $f:a\to b$ in the tested word, write $\partial H_f=R(f)\sigma_a-\sigma_b L(f)$. Use the balanced T2 homotopies on $s,g,gs$ and write $Q$ for the balanced T2 two-letter primitive. Thus
$$
 \partial Q=H_{gs}-R(g)H_s-H_g L(s).
$$
For a closed return $u:b\to a$ set
$$
 K_f(u)=[f;\sigma_a L(u)]-[H_f L(u)]_b.
$$
Its boundary is exactly $[\sigma_b L(fu)]_b-[\sigma_a L(uf)]_a$. For the fused word $f=gs$, $u=t$, the two placements are the closed readings $C_I=[\sigma_I L(tgs)]_I$ and $C_F^+=[\sigma_F L(gst)]_F$. The intervening cut reads $C_F^-=[\sigma_F L(stg)]_F$. Then
$$
 D K_s(tg)=C_F^--C_I,\qquad D K_g(st)=C_F^+-C_F^-,
 \qquad D K_{gs}(t)=C_F^+-C_I .
$$
Fusing and separating the coupons gives the following equality of chains in the exterior:
$$
 \begin{aligned}
 K_{gs}(t)-K_s(tg)-K_g(st)
   &=D B,\\
 B&=[g|s;m]-[g;H_sL(t)]-[QL(t)]_F.
 \end{aligned}
$$
Indeed $\partial(H_sL(t))=R(s)m-\sigma_F L(st)$, so the internal differential of the second term in $B$ changes the outgoing-bank face of the first term to $-[g;\sigma_F L(st)]$. The cyclic face of the second term is $+[H_s L(tg)]_F$. The remaining length-zero terms are
$[-R(g)H_s L(t)+H_s L(tg)-(\partial Q)L(t)]_F$,
which give exactly the length-zero part of the difference of the three $K$'s. Each $K$ has bidegree $(-1,4)$ and $B$ has bidegree $(-2,4)$ before a spectator dot is added. The dot adds $(0,2)$. These are normalized chains since $s,g,gs$ are in the positive-weight slots, and the length-zero coefficients are unrestricted. [Placed homotopies and signs](T2.md)

## Rotation across the return and the unit

There is also a primitive for rotating across $t$ itself. For this use the outside braid cancellation just in the two displayed objects, over $A$ before specializing. For $P(a,b)$ first postcompose with the reverse slide on $b$. The resulting endpoints both have the braid on the $L$ side. Stack its inverse in the common outside collar, and cancel the adjacent inverse crossing pairs in reverse order by the signed R2 inclusions, projections and homotopies. In the forward and inverse stacks the R2 pairs lie off the disk box. Consequently the collar contractions interchange with foams in that box and the induced left and right actions are the flat ones after cancellation. The output is the flat Hom for the two matchings with the same two outside arcs, tensored with $S$. Applying the reverse stack and the reverse R2 equivalences gives a homotopy inverse. These operations supply an $A$-linear contraction identity $1-\iota\pi=\partial\kappa+\kappa\partial$ on the mixed Hom, with $\pi$ landing in homological degree zero. The construction uses only the fixed braid and its inverse, the cylinder on $I$, and the signed R2 comparisons on $F$. In particular $H^0P(a,b)$ is the flat matching Hom tensored with the dot algebra of the two old arcs and with $S$. [R2 comparisons with a retained context](S5.md) · [Matching normal form](../../ExoticS4/Lib/Gl2/Tangle/MatchingSpanning.lean) · F 1346–1350.

Set $\delta_t=R(t)\sigma_F-\sigma_I L(t)$. By the two closed products for the matching saddles, $st=x_F+y_F$ and $ts=x_I+y_I$, where $x$ is the dot on the marked arc and $y$ the other arc dot. Both dots restrict to the same $z$ on the mixed circle, so $sts=2gs$. Using $H_s$ at the two ends gives
$$
 [R(s)\delta_t L(s)]
   =[R(sts)\sigma_I-\sigma_F L(sts)]
   =2[\partial H_{gs}]=0
$$
in mixed Hom cohomology. Under the collar cancellation this sends $u(z)t$ to $2z u(z)s$. It is injective over $A$ even with the old arcs and spectator coefficients: all their dot algebras are free over $A$, and $z^2=T$ makes $z$ a nonzerodivisor on the mixed-circle module. Thus $\pi\delta_t=0$ and one can take $H_t=\kappa\delta_t$. The contraction is defined by signed foams over $A$, so the resulting equation specializes at $T=0$ without using injectivity in the special fibre. It gives $D K_t(gs)=C_I-C_F^+$. This verifies the three elementary changes of cut on the closed word, including the rotation that reads the return as a letter. The calculation compares closed readings and the two specified pastings. A loop of cut changes with additional marked parameters would require its own higher comparison. [Products of the two opposite saddles](T7.md) · F 2564–2574.

For the disk identity at $a=I,F$, the length-zero reading is $[\sigma_a]_a$. The coupon in the product gap is the straight identity foam, so composing on either side gives the same coefficient. Putting $1_a$ in a positive-length slot gives zero under normalization, consistently with taking $H_{1_a}=0$. The exterior stays attached on both readings. On the through matching the slide component is the product cylinder on the braid. On the turnback it is the chosen signed R2 slide. This checks the identity of each disk object with the same transport and return convention as the word. [T2 slide components](T2.md) · F 1370–1371, 2593–2595.

## Closed checks that retain the spectator

The closed readings can be detected in the full normalized complex of this strip at $T=0$. The preceding contraction gives $H^hP=0$ for $h\ne 0$. Since disk arrows have $h=0$, the good truncation of the coefficient through degree zero is a sub-bimodule, and its quotient to $H^0P$ is a bimodule map. Both comparisons give quasi-isomorphisms on cyclic chains. At fixed bar length this follows by tensoring over $\mathbb Q$. For chains of bounded length use the length filtration, then take the union over lengths. This lets a functional on the length-zero cocenter of $H^0P$ detect classes in the original coefficient.

In this cocenter $\sigma$ identifies the mixed coefficient with the diagonal matching coefficient tensored with the old-arc and spectator algebras. For the two-matchings category, cohomological naturality on $s,t,g$ was checked above. The incoming marked dot is covered by the through-dot homotopy in T2, and each other arc dot is the two-saddle product minus the marked dot. These arrows generate the two diagonal and mixed Hom algebras. The old-arc dots stay in the fixed outside factors. Take the constant coefficient of their two dot variables. On the two matching diagonals sum the coefficients of $x_Iy_I$ and $x_Fy_F$. This is cyclic: a mixed product in either order is $\Delta(uv)$ on the relevant diagonal, and the top-dot coefficient is the coefficient of $z$ in $uv$. Diagonal products commute. Finally take the coefficient of $p$ with no $v$. The resulting closed functional takes value $1$ on each of $C_I,C_F^-,C_F^+$ multiplied by $p$, since the three flat products at $T=0$ are $x_Iy_I,x_Fy_F,x_Fy_F$. [Frobenius product and top coefficient](T7.md)

For the unit, use the same exterior and spectator functional, and on the disk select the degree-zero coefficient of $1_a$ at the chosen matching. It is cyclic since off-diagonal disk letters have positive quantum degree and the diagonal products commute. At each matching it takes value $1$ on $[\sigma_a]_a$ multiplied by $p$. Thus the spectator action by a dot really changes a closed class. On the marked spectator component the corresponding evaluation is undotted cup, one dot, undotted cap, of value $+1$. Pairing with the dotted cap on the second component selects its constant coefficient. As a sign control on the closed word, omitting the cyclic face from $D K_{gs}(t)$ leaves a discrepancy $C_I$ on the same exterior. Changing its sign leaves $2C_I$. The dotted spectator test detects these discrepancies by $1$ and $2$, respectively. [Complementary disk pairings](../../ExoticS4/Lib/Gl2/Tangle/Local.lean)

## Handoff

The test proves descent for the named word, the marked rotations and the unit inside this split strip. The chain comparison lives in the actual normalized bar with the two specified geometric bank actions. The map to arbitrary original-page Homs, the identification with curved mixed-colour passages, and placement for arbitrary disk words and return geometries remain open. F 1337–1340 is used in the cohomological sense. The crossing complexes carry nonzero internal differentials and the cyclic comparison uses the corresponding lower-degree chains. F 2593–2595 passes the fixed marked test. The perfect-hull cone argument in F 2596–2601 still uses the distinct cone primitive, which accounts for the graded inclusion and projection arrows as recorded in T2. No width-zero reduction is used. [Sweep reading interface](../../ExoticS4/Lib/Gluing/SweepWidth.lean) · [Cone primitive](../../ExoticS4/Lib/Strict/TraceConeIdentity.lean)

The tested closed word moves from TRL 4 to TRL 5. The geometric K.5c.4 handoff stays at TRL 4, and C4 assembled stays at TRL 3.


## Lean follow-up

The normalized coefficient complex now checks the boundary of each cut-change chain and the fused-versus-separate comparison. The internal differential on the length-one correction and the negative cyclic face both contribute. The cut changes have bidegree `(-1,4)` and the fusion comparison has bidegree `(-2,4)` before adding the spectator. The relative correction preserves the identity coefficient and kills an identity in a suspended slot. The actual reduced disk letters are the two four-foot saddles and cap dot of T7. The local placed slide components and the three T2 Hom homotopies are inputs to the cyclic calculation. The reverse-saddle theorem derives its primitive from the two marked retractions, the saddle sandwich formula, and injectivity of the projected sandwich. The proof of injectivity reduces multiplication by twice the mixed dot to injectivity of multiplication by its square. The geometric braid cancellation and identification of that sandwich with the projected multiplication still have to be constructed. [Normalized slide](../../ExoticS4/Lib/Strict/TraceSlide.lean) · [Three cuts and return](../../ExoticS4/Spikes/S3CyclicStrip.lean)

The fully dotted disk coefficient is a cyclic linear functional on every normalized chain in the reduced matching category. The proof uses equality of the coloring functions for the two opposite integral products, then reads the same reduced basis coefficient on each diagonal. It takes value one on each of the three reduced cut readings and on the actual doubly dotted foam at either matching. The split detector pairs this coefficient with the undotted old arcs and the singly dotted spectator, with value one after scalar multiplication. The same test gives zero for an undotted spectator. This calculation takes place in the tensor of the matching trace and the two disjoint matching Hom factors. It still needs the marked coefficient comparison from the actual placed mixed Hom to that split calculation. [Detector](../../ExoticS4/Spikes/S3CyclicDetector.lean)

Finite words with supplied elementary homotopies now have a pasted Hom primitive and a cyclic comparison for any two marked gaps. Independent colours can use the tensor bimodule and its two signed actions. The curved mixed-colour crossing comparisons need additional geometric passage maps. The page theorems take the chain map already required by `SignedSweepReading` and carry the cut, fusion and cone primitives to its specified Hom, with the shift sign on the cone identity. Constructing that marked map and the geometric compatibility needed for the lower-width Verdier denominator remains open. [Word and tensor passage](../../ExoticS4/Lib/Strict/TraceSlideWords.lean) · [Page placement](../../ExoticS4/Lib/Gluing/SweepCyclicPlacement.lean)

F 1337–1340 concerns concentration of cohomology. The Hom differential on the placed complexes remains present in the chain calculation. F 2598 needs a chain-level qualification in the perfect hull. The graded projection, twisting arrow and inclusion give a cyclic length-two word. Its boundary cancels the off-diagonal terms from the two block words, proving the stated additivity at F 2599–2601. The disk fusion chain and the cone chain use separate primitives. [Cone identity and exterior primitive](../../ExoticS4/Lib/Strict/TraceConeIdentity.lean)

## The placed cap, mixed colours, and sewing to the original page

In the actual six-foot cap chart, cancel the parallel RII clip and then the antiparallel clip. Each inclusion followed by projection is the identity on its local survivor. Placement preserves that identity even when the attached exterior has its own differential. Applying the cancellations at the two ends gives a deformation retract of the integral foam Hom in every quantum degree, with an independently chosen exterior diagram at each end. The same construction specializes in the reduced foam category. For the return Hom the cap can be cancelled at the source with an arbitrary target complex. With flat exterior diagrams at both ends the cap-to-cap Hom has cohomology only in homological degree zero, as required in F 1337–1350. [Geometric cap Homs](../../ExoticS4/Spikes/T2CapHom.lean)

For the one-wire T2 matrices write $p_L,i_L,p_R,i_R$ for the two survivor pairs and $h_L,h_R$ for the explicit cube contractions. If $d_R f=f d_L$, the Hom boundary of $h_R f+i_R p_R f h_L$ is $f-i_R p_R f i_L p_L$. In the return homotopy the dotted-cup component goes to the initial through matching by the signed saddle, and the last component goes to the through cube's second middle vertex by the negative cylinder. The Hom differential gives the reverse-saddle defect for either cube sign. The dual dot fixes the phase on the intermediate bank through the relation $sts=2gs$. After flat cancellation, sandwiching a mixed matching foam multiplies each supported matrix entry by the square of the common boundary pigment, or twice its dot. This proves injectivity on the generated integral lattice in every quantum degree. The pigment is a unit in the evaluation ring. No inverse dot is applied to a foam, and injectivity is used before specialization. [T2 return and compression](../../ExoticS4/Spikes/T2Return.lean) · [Matching sandwich](../../ExoticS4/Spikes/T2MatchingSandwich.lean)

For the parallel mixed-colour chart, the square of the signed Hom commutator is zero on every supported resolution matrix. The two outgoing port dots commute through any such matrix, so equal boundary potentials cancel across its two ends. The cleared exchanges at the two ends preserve this commutator and their round trip multiplies the coupon by the square of the colour difference. After that difference is inverted, the actual crossing cylinders conjugate the Hom differential. These formulas use the supported matrix realization of the curved foams in F 1628–1661, 1741–1745 and 2574–2576. [Curved crossing Homs](../../ExoticS4/Lib/Gluing/SweepAlgebra/ParallelHom.lean)

For a collared separating cut, a signed reading in the negative-bank coefficient and a closed degree-$(0,0)$ return in the positive-bank coefficient give a reading in the Hom between the two original links. At each Laurent order its value is the relative bar pairing of the two classes at the marked band. Moving a band morphism across this pairing preserves its value in the original page. For a sweep supported on one bank, the product band supplies the spectator cylinder, and its local coefficient at the geometric width determines the shifted arrow used by C4. This uses the marked excision comparison. The full T2 through-braid recut, compatibility of both disk actions with the above cancellation, the general curved disk movie, and its bank-local signed reading still require geometric constructions. In particular the positive-width Verdier cone condition is open. [Page Hom and leading arrow](../../ExoticS4/Paper/NeutralSewing/SweepPlacement.lean)
