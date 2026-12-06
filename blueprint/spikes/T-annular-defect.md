VERDICT: REPAIR. The full family generates the curved alternating matching disk at every finite Artin order, and its trace homotopy detects the one-port defect at every such order and arity. On two parallel cores with the positive core changed from colour zero to $\eta$, the connecting class is $-[1_A[x_A]]$ on the straight identity. It survives both saddle faces. Using a bead on just one four-foot matching fails generation already at $\eta=0$. The first missing input for the geometric and equivariant comparison is a natural mixed-colour cut quasi-isomorphism compatible with reduction and placement.

# Two cores and the mixed-colour annular defect

Take $S=k[\eta]/\eta^2$ in characteristic zero and use the port order and connecting sign of [S7](S7.md). Use the two parallel cores with signs $(+,-)$ and the four labelled feet of [T7](T7.md). In the source both cores have colour zero. In the target the positive core has colour $\eta$ and the other remains at zero. Label the feet so that $A=(01)(23)$ is the pair of straight strands, $B=(03)(12)$ is the nested matching, and the changed outgoing port is on the arc through foot 0 of $A$. Use $x_i$ for the dot on the arc of $i$ at that port and $y_i$ for the other arc dot. Keep the seam and its matching label in the cyclic chains. This is a four-foot extension of X 4406–4418, which itself has two feet and one matching.

## The full bead family

On each matching $i$ put the bead $Q_i$ at the changed port, with differential matrix

$$
 B_i=\begin{pmatrix}0&\eta\\x_i&0\end{pmatrix},\qquad B_i^2=\eta x_i I.
$$

Use the disk Hom between the matching summands in each matrix entry. The dot at the fixed port is natural on these Homs by dot migration. In particular either side acts by the same dot on a mixed saddle. For $f:Q_i\to Q_j$, the internal differential $B_j f-(-1)^{|f|}fB_i$ therefore has square zero. These shifted matrix entries are bounded free $S$-complexes in $\delta$. The bar-length filtration of the direct-sum Hochschild complex has associated graded given by their tensor products, so it is K-flat and commutes with derived reduction. One can use unreduced words here or split off the scalar identities in the relative version. These arguments use the finite curved matrix description of F 1594–1613 and 1623–1640.

At the residue $Q_i$ is, up to the fixed shift, the cone of $x_i$ on matching $i$. The octahedron for $x_i^2=0$ recovers $i$ as a summand of a cone in the thick closure of $Q_i$, as in F 1672–1682. Thus the two beads generate the two-matching residue. In the curved disk model, take the quotient by both beads. Its Hom bar reduces to the zero quotient. The triangle of coefficient modules from $0\to(\eta)\to S\to k\to0$, with $(\eta)\cong k$ up to the quantum shift, implies that a complex with zero derived reduction is zero. This proves generation in the perfect disk model given that model and its scalar-compatible Hom bar. The argument also works with a finite nilpotent filtration whose layers are residue modules.

There is an obstruction to using only $Q_A$. In the residue matching category, project to the weight-zero category and keep only the scalar at $B$. Positive degree is an ideal, so this projection extends to complexes and their perfect closure. It sends $Q_A$ to zero. It sends $Q_B$ to the cone of the zero arrow between two shifts of the scalar module, which is nonzero. This is the failure of the single-generator extrapolation of X 4408–4413. The paper's stated two-port argument has only one matching and passes this check.

## The connecting class and the saddle test

Place the colour-changing bead beside the constant strand. On the planar matrix model this gives a dg functor from the S7 one-strand bead category to the two-object category by sending its generator to $Q_A$. The map on entries sends the one-strand dot to $x_A$ and tensors with the constant strand identity. It commutes with reduction. At the residue, compare the Hochschild inclusions into the full category of the straight matchings and their cones. The matching subcategory and the bead subcategory are each split-generating there. Functoriality of the bar and of the connecting map in $0\to\eta M\to M\to M/\eta\to0$ gives

$$
 \partial[1_A[]] = -[1_A[x_A]]\quad\text{in }HH_1(\operatorname{Arc}_2)_{q=2}.
$$

The representation extension being tested has kernel action $g_1g_0^{-1}\otimes 1$ on the positive core factor. Its identification with the geometric connecting map still needs compatibility of the mixed cut with this placement.

In the residue let $\lambda_i$ be the coefficient of $x_i$ in the diagonal dotted basis, extended by zero outside quantum weight two. It is cyclic on opposite Homs. On each diagonal multiplication is commutative, and the only off-diagonal products of weight two are products of opposite undotted saddles. By T7 those products are $x_A+y_A$ and $x_B+y_B$, and both have value one. Write $E$ for the Euler derivation which multiplies a disk arrow of quantum weight $q$ by $q/2$. The functional

$$
 f[g]\longmapsto \lambda(fE(g))
$$

vanishes on boundaries from length two. On $fg[h]-f[gh]+hf[g]$ the first term cancels the $gE(h)$ term in $E(gh)$ and cyclicity cancels the $E(g)h$ term. It vanishes on scalar bar identities by $E(1)=0$. It takes value one on $1_A[x_A]$, which is a cycle. It assigns $1/2$ to each of the two opposite saddle words, so their sum pairs with the same value as $1_i[x_i+y_i]$. Differentiating the chosen dot while sending both saddles and the other dot to zero would violate this relation.

## The same detector with curvature and more feet

Extend $E$ by $S$-linearity on the disk entries, keeping the basis matrix units fixed, and use the graded matrix supertrace $\operatorname{str}_\lambda$ formed from the cyclic disk trace $\lambda$. On cyclic words set

$$
 H_0(f)=\operatorname{str}_\lambda(E(B)f),\qquad
 H_1(f[g])=-\operatorname{str}_\lambda(fE(g)),\qquad H_{\ge2}=0.
$$

In length zero graded cyclicity gives $H_0(df)=\operatorname{str}_\lambda(E(B^2)f)$. In length one the product rule for $E(dg)$ splits off the two terms with the $E(B)$'s at the ends of $g$. They cancel $H_0 b$ with the internal sign $(-1)^1$. The terms left are the trace of the graded commutator of $B$ and $fE(g)$. In length two the product rule and graded cyclicity cancel the three faces, with sign $(-1)^{|h|(|f|+|g|)}$ on the last. Thus $H d_{\mathrm{tot}}$ is $\eta\operatorname{str}_\lambda(x_i f)$ in length zero and vanishes in positive lengths. On the common residue category the same formulas use $B=0$ at the bare matchings. They pair the lifted connecting class with $+1$, since $\lambda_A(x_A)=1$, in agreement with the sign in the displayed class.

For any alternating even set of bent feet the trace extends by taking, at each matching, the coefficient of the single dot on the arc of the selected foot. To check cyclicity it still suffices to check off-diagonal products of two arrows of weight one. By the formula $m-c$ for the least degree, the union of the two matchings in this case has $m-1$ circles, so exactly two arcs flip and every other arc is fixed. The same local merge followed by split gives the sum of the two changed arc dots on each side. The chosen foot lies among the changed arcs at both ends or at neither, giving equal coefficients. Products of any other total quantum degree have zero trace. The test uses $2\in k^\times$ so that $E$ acts by $q/2$, as in X's first-jet argument.

## Generation and detection at finite Artin orders

Let $R$ be an augmented Artin coefficient algebra over $k$, concentrated in $\delta=0$ with nilpotent augmentation ideal $I$. Give the port colours weights in $I$ of degree $(2,-2)$ in $(h,q)$. This includes the truncations $k[u]/(u^N)$ and the joint truncations by powers of the ideal of colour increments. For a matching $i$, orient its arcs from incoming to outgoing in the alternating boundary. Write $x_a$ for the normalized dot on arc $a$ and $\eta_a=w_{\mathrm{out}(a)}-w_{\mathrm{in}(a)}$. Dot migration identifies the port potential of F (3.1), 1599–1613, with $W_i=\sum_a\eta_a x_a$. Put one bead on each arc whose end labels differ, using the matrix above with $(\eta,x)=(\eta_a,x_a)$, and use the ordinary wire on the other arcs. Keep these choices fixed under coefficient reduction. In the resulting finite matrix $B_i$ on shifted copies of $i$, the signed tensor differential cancels the mixed products of the odd summands on different arcs. Thus $B_i^2=W_i$ over $R$. Every port dot is natural on matching Homs, so $W_jf=fW_i$ and the Hom commutator squares to zero. These equations hold for arbitrary values of the weight differences and contain no truncation error.

At the residue, the bead on an arc becomes the cone of its dot. Starting with a matching with a set of beaded arcs, omit one bead and call the resulting residue object $M$. The original object is the cone of the dot on $M$. That dot commutes with the differentials of the other beads and still squares to zero, so the octahedron argument recovers $M$ as a shifted summand in the thick closure. Iterating recovers every bare matching, including the empty one when there are no feet. By the ordinary matching-generation theorem (F:2.2), these generate the residue disk.

For the finite curved planar model of F:3.1, quotient the perfect disk by the full set of beads. The Hom complexes on its finite matrix generators are bounded in $\delta=h+q$ and finite free on the shifted dotted bases. The direct-sum quotient bar adjoins strings of formal contractions of the beads. Its filtration by string length is preserved by the differential, since a contraction differential replaces that contraction by an identity. Each associated-graded piece is a sum of tensors of the generator Hom complexes and shifts of free coefficient modules. This proves K-flatness by finite filtration stages and their filtered union. The same proof applies to the direct-sum Hochschild bar, filtered by bar length. Consequently these bars compute their derived reductions termwise. The residue quotient vanishes by the preceding generation argument. For any of its Hom complexes $C$, the coefficient filtration of $R$ has layers $I^j/I^{j+1}$ which are sums of shifted residue modules, so $C\otimes_R^{\mathbf L}(I^j/I^{j+1})=0$. Induction along that finite filtration gives $C=0$. This proves generation at each finite order and hence the Hochschild comparison by inclusion of the bead family in the curved perfect disk, using Morita invariance. All the inclusions and bar reductions are compatible with the maps between truncations. When labels are merged, the same comparison uses the specialized cones and the common perfect residue category.

The trace homotopy also works over $R$. Extend $E$ by $R$-linearity on entries, so $E(\eta_a)=0$, $E(x_a)=x_a$, and $E(B_i^2)=W_i$. Use the original homological Koszul signs on matrix shifts and bar faces. Keep a separate trace $\lambda_e$ for each chosen foot $e$. For every port $p$, insertion of its signed dot in the length-zero supertrace and zero on positive lengths defines a cocycle $T_{e,p}$. In fact this insertion is natural on the Hom matrices, so the trace kills both the internal commutator and the cyclic boundary from length one. Thus the all-order identity is

$$
H_e d_{\mathrm{tot}}=\sum_p w_{i(p)} T_{e,p},\qquad
T_{e,p}(f[])=\operatorname{str}_{\lambda_e}(\epsilon_p X_p f).
$$

For a residue identity $1_i[]$, the right hand side evaluated to first order is $\eta_a$ in $I/I^2$, for the arc $a$ of $i$ at foot $e$. Indeed only the two ends of that arc contribute. To see why this calculation works on a representative in the bead bar, use the common residue category containing the bare matchings and their bead cones. The $T_{e,p}$ are cocycles there too, and both inclusions induce Hochschild isomorphisms. Each evaluation on a residue cycle representing $[1_i[]]$ is therefore the same as on the bare identity. For any lift of such a representative, its differential modulo the square of the augmentation ideal gives the first connecting class with coefficients in $I/I^2$. Pairing it with the residue $H_e$ gives the indicated net difference. The same proof gives the first nonzero layer $I^s/I^{s+1}$ when all differences belong to $I^s$: modulo $I^s$ the matrices and bars are scalar extensions of their residue, and the weight differences times changes in the representative over $I$ vanish modulo $I^{s+1}$.

In the one-port displacement the identity reads $H_e d_{\mathrm{tot}}=\eta T_e$ (using the outgoing port convention above). Any cycle lifting $[1_i[]]$ would have $T_e$-value congruent to $1$ modulo $I$, hence a unit, and would force $\eta=0$ in $R$. This works even when $\eta$ first occurs beyond order one. For $R=k[\eta]/(\eta^N)$ with $N\ge2$ it also follows by reduction to $N=2$. With several independent colours the identity is a sum of port contributions, allowing cancellation along an arc. If all weights agree, the potential cancels identically.

X 4406–4418 itself takes $N=2$ and one matching. Its algebraic generation and derived bar-reduction steps therefore extend to every alternating matching and every finite Artin truncation. The nonvanishing used in Lemma 7.4 and X 4718–4742 is a first-jet calculation. X 4355–4365, 4377–4397 and 4763–4786 additionally need a geometrically placed family and natural comparisons at all truncations. The disk model verifies the bar and trace identities at those orders. Identifying them with the geometric Hom and placement requires the annular cut comparison.

## An explicit straight identity in the bead bar at residue

In the common residue disk let $Q$ be the bead with differential $X E_{10}$
and let $S$ be the bare straight strand, at matrix index $2$. Let $e=E_{00}$,
$l=E_{10}$, $i=E_{02}$, $j=E_{12}$, $p=E_{20}$, and $s=E_{22}=1_S$.
The shifts of $S$ agree with the even summand of $Q$. In the bar convention
of X 4420–4425 the bead word
$$
z=e[]-l[Xe]
$$
is a cycle of bidegree $(0,0)$. The internal differential of $e$ and the
length-zero face of $l[Xe]$ are both $Xl$. The entries $l,Xe$ are separately
closed. In the common disk the precise residue marking is
$$
z-s[]=d_{\rm tot}\bigl(i[p]+j[Xs\mid p]-j[p\mid Xe]\bigr).
$$
Indeed $d_{\rm tot}(i[p])=e[]-s[]-Xj[p]$. The two length-two words have
closed entries and yield $Xj[p]-j[Xp]$ and $l[Xe]-j[Xp]$. In particular
the detector at $X=0$ gives one on the length-zero coefficient of $z$.
The identity of the specialized bead itself has supertrace zero.
The matrix and tensor equalities, including all differential terms of
these words in lengths zero, one and two, are checked in
[AnnularResidueIdentity.lean](../../ExoticS4/Spikes/AnnularResidueIdentity.lean).

For the agreed C9 handoff, write $A_2=k[\eta]/(\eta^2)$ with
$|\eta|=(0,-2)$ in $(\delta,q)$. This is the colour algebra, separate from
the ungraded group test ring of [#630](https://github.com/kim-em/exotic-s4/pull/630).
The annular target is the Hom from $A_2\otimes_k V$ to the geometrically
placed moving wire $V_2$. After forgetting scalars, the target object is
the realization of `W.wire 1`, where `W = A.reconstruction` for the
repaired annular theory `A`. Under extension and restriction of scalars,
the reduction on $H_\delta^0$ in quantum degree zero must agree with
postcomposition by `W.reduction 0 ≫ W.residueIso.hom`. The geometric
derived comparison must carry the common-disk class of $z$ to the
closed-wire identity at the residue. X 4430–4435 then applies to that
specific moving wire. This calculation supplies the marked class on the
disk side. The geometric Hom, the comparison on its bar, and the
compatible derived scalar reduction remain open.

## Equivariant realization

Given the exact monoidal enhanced realization $L$ of X 4316–4329, its Ind-extension has the right adjoint given by restricted mapping presheaves as in [S7b](S7b.md). On every compact test $T$, $D(T)=\operatorname{RHom}_{\mathrm{Ann}}(LT,\varnothing)$. Naturality in $T$ gives the equivariant object and its unit. Moving the dual of a finite $X$ across $\operatorname{RHom}(LT,LX)$ identifies it with $D(T\otimes X^\vee)$, proving $RL(X)\simeq D\otimes X$. Restriction preserves colimits of exact presheaves pointwise, which extends the formula to Ind-objects. The cofiber and fixed-vector conclusions then use the heart comparison, the empty identity and rational cohomology as in S7b. This verifies the general categorical argument of X 3890–3896 and 4316–4343 conditional on the enhanced geometric input. The Lean realization, equivariant right adjoint and natural geometric cut remain open. There is no counterexample here to the stated one-port calculation or realization theorem.
