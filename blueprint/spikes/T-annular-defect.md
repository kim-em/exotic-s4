VERDICT: REPAIR. On two parallel cores with the positive core changed from colour zero to $\eta$, the mixed cut on the full family of bead matchings gives $-[1_A[x_A]]$ on the straight identity. It survives both saddle faces. Using a bead on just one four-foot matching fails generation already at $\eta=0$. The first missing input for the geometric and equivariant comparison is a natural mixed-colour cut quasi-isomorphism compatible with reduction and placement.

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

For any alternating even set of bent feet the trace extends by taking, at each matching, the coefficient of the single dot on the arc of the selected foot. To check cyclicity it still suffices to check off-diagonal products of two arrows of weight one. By the formula $m-c$ for the least degree, the union of the two matchings in this case has $m-1$ circles, so exactly two arcs flip and every other arc is fixed. The same local merge followed by split gives the sum of the two changed arc dots on each side. The chosen foot lies among the changed arcs at both ends or at neither, giving equal coefficients. In particular the proof detects a nonzero one-port first-jet class on any matching identity. With multiple first-order colour parameters, the disk curvature is the sum of the signed port dots by F (3.1), 1599–1613. Bead tensoring adds their curvatures with the usual signs, and the length-zero formula gives one summand for each port. The trace at a chosen foot reads the coefficient of the net colour difference on its matching arc. This checks first-order disk matrices and their trace. The enhanced comparison for arbitrary geometric placements and arbitrary Artin orders remains open.

## Equivariant realization

Given the exact monoidal enhanced realization $L$ of X 4316–4329, its Ind-extension has the right adjoint given by restricted mapping presheaves as in [S7b](S7b.md). On every compact test $T$, $D(T)=\operatorname{RHom}_{\mathrm{Ann}}(LT,\varnothing)$. Naturality in $T$ gives the equivariant object and its unit. Moving the dual of a finite $X$ across $\operatorname{RHom}(LT,LX)$ identifies it with $D(T\otimes X^\vee)$, proving $RL(X)\simeq D\otimes X$. Restriction preserves colimits of exact presheaves pointwise, which extends the formula to Ind-objects. The cofiber and fixed-vector conclusions then use the heart comparison, the empty identity and rational cohomology as in S7b. This verifies the general categorical argument of X 3890–3896 and 4316–4343 conditional on the enhanced geometric input. The Lean realization, equivariant right adjoint and natural geometric cut remain open. There is no counterexample here to the stated one-port calculation or realization theorem.
