VERDICT: PASS — on the same ordinary exterior open, the affine matching complex is discrete in the diagonal grading at every finite order and on arcs.

This extends the one-color computation in orders zero and one. Fix the active data over a field $k$ of characteristic different from two and require that the displayed exterior polynomial $D^2$ has nonzero value at the chosen pin and at its residue pin when a reduction is used. The proof applies to all orders $n\geq 0$, survives field extension, and allows every further compatible ordinary localization. It uses the affine match maps, with the same two cable readings and the same nine equations as order one. [Rank and first-jet computation](S3-19-matched-arc-koszul.md)

As a residue check, use the periodic active data $(c,C,h,H)=(23,23,16,31)$ over $\mathbf F_{41}$. With $(x,y,X,Y,z)=(3,7,4,23,12)$, set $(u,v)=(4,3)$, take both frames to be $1$, and put $(P_0,P_1,P_2,P_3)=(9,8,16,37)$. The three commutator readings $(L,M,W)$ are $(3,7,23)$, all nine rows vanish, and $Z_*=12$. The minor is $D=24$, with $D^2=2$ in this field. This is a specialization test for the displayed exterior test on the affine equations. [Periodic active coefficients](../../ExoticS4/Spikes/U04Periodic.lean)

### Change of variables at every order

Write $a_i^{[j]}$ for the order-$j$ coefficient of ambient coordinate $a_i$. Let $p_m$ consist of the nine variables at order $m$ picked by the minor $D$, and let $s_m$ consist of the four remaining variables at that order. Use the row order of the selected minor for every column $F^{[m]}$ of order-$m$ matching equations. For $m\ge 1$ the coefficient identity is
$$
F^{[m]}
   = J_{\rm piv}(a^{[0]})p_m+J_{\rm free}(a^{[0]})s_m
      +Q_m(a^{[0]},\ldots,a^{[m-1]}).
$$
Indeed, in expanding a monomial each term of total order $m$ using an order-$m$ factor must use order zero on all the other factors. Repeated occurrences of the same coordinate give the multiplicity in the formal partial derivative. This proof uses ordinary coefficients, so it needs no factorials or characteristic restrictions beyond the ordinary exterior test.

In the polynomial algebra over the localized order-zero ambient ring $R_0$, replace $p_m$ by $F^{[m]}$ successively for $m=1,\ldots,n$. Each inverse substitution is
$$
p_m=J_{\rm piv}^{-1}\bigl(F^{[m]}-J_{\rm free}s_m-Q_m\bigr),
\qquad
J_{\rm piv}^{-1}=\operatorname{adj}(J_{\rm piv})\,D(D^2)^{-1}.
$$
The lower-order coordinates in $Q_m$ are already known at that step. This gives compatible polynomial coordinate systems as $n$ increases. In Jacobian terms the chosen order-$n$ minor is lower triangular in the orders, with $n+1$ copies of the order-zero block on the diagonal. Its determinant is $D^{n+1}$ and its square is a power of the original exterior test.

For $I_n=(F^{[0]},\dots,F^{[n]})$, the change of coordinates identifies the coordinate algebra modulo $I_n$ with
$$
A_n=A_0[s_1,\ldots,s_n],\qquad A_0=R_0/(F^{[0]}).
$$
This identification respects the maps that include lower-order coefficients. In the same coordinates the Koszul algebra is the tensor over $R_0$ of the order-zero complex and the Koszul algebra on the polynomial variables $F^{[1]},\ldots,F^{[n]}$ over $R_0[s_1,\ldots,s_n]$. The latter is the variable-by-variable free resolution of $R_0[s_1,\ldots,s_n]$. The former resolves $A_0$ by the order-zero Jacobian argument. Thus the augmentation to $A_n$ is a quasi-isomorphism. With the two cable variables restored, the same calculation first resolves their differences from the incident polygon coefficients at each order. Any ordinary tests on the restored variables restrict to the same tests by that substitution.

### The diagonal and the filtered union

At finite order the common match ring is polynomial in the eleven match coefficients at each included order. The kernel of multiplication on its two copies has a free Koszul resolution of the diagonal module given by the coordinate differences. Over the coefficient field, the derived tensor of the two banks over the common match ring is the derived pullback of that diagonal along the pair of explicit bank maps. Tensoring its free resolution with the ambient product therefore gives the Koszul algebra of the coefficient equations above. The allowed ordinary localizations are flat and use order-zero coefficients, so their effect on this resolution is localization by their pullbacks. In particular $D^2$ belongs to the handle exterior readings before imposing any match. Its factors can also be inverted separately at the three handle bars, since $2$, $h$, and $H$ are units at the tested pin and residue pin. Lean already proves the pair-trace identity used to express those factors via exterior readings. [MatchingTrace.lean](../../ExoticS4/Paper/Characters/MatchingTrace.lean)

The ambient polynomial algebras, the equations and their exterior generators all include into the next order. Each element of the arc Koszul algebra uses finitely many coefficients, exterior generators and inverted tests. The Koszul algebra of the infinite diagonal is the filtered union of the finite lists of coordinate difference generators, and resolves the infinite diagonal by exactness of filtered colimits. Its pullback is the corresponding filtered union of the finite-order matching complexes. Exactness of filtered colimits carries their augmentations to a quasi-isomorphism with $\varinjlim_n A_n$. This ring is the explicit affine `ArcPresentation` quotient because the coefficient variables and relations exhaust the finite-order lists, and each inverse relation has the same ordinary test in every order. [ArcPresentation.lean](../../ExoticS4/Lib/ArcGroup/ArcPresentation.lean)

### Diagonal grading

Give every order-$j$ coefficient bidegree $(-2j,2j)$ and its Koszul generator bidegree $(-2j-1,2j)$. The differential sends the generator to its coefficient equation and has bidegree $(1,0)$. Since $\delta=h+q$, a monomial in $d$ exterior generators has $\delta=-d$. The variables substituted at order $m$ all have weight $m$, including every monomial of $Q_m$. The inverse ordinary determinant has weight zero. The augmentations therefore respect the bigrading, and the exactness calculation holds in each quantum weight. The affine derived matching ring has cohomology only at $\delta=0$, where the product and the marked trace coefficients are those of the ordinary graded quotient. Once the four actual first coefficients are inverted homogeneously, localization preserves the quasi-isomorphism. Equivalently the final scalar localization inverts their product, with bidegree $(-8,8)$. [MatchedArcs.lean](../../ExoticS4/Paper/Handles/MatchedArcs.lean) · [GComplex.lean](../../ExoticS4/Lib/Homological/GComplex.lean)

This supplies the affine algebra step of X 6147–6163 used by the scalar balances in X 6424–6432 and the bounds in X 6433–6445. The compatible geometric handle and polygon actions still have to be identified with these affine bank maps. The domain and differential claims in X 6094–6101 and 6164–6177 require the chosen geometric chart, as the two-lift example in the first spike shows. TRL for the uniform affine Koszul and graded calculation advances from 3 to 4. The explicit III.19 ring stays at TRL 5 and C10 `traceLocalization` stays at TRL 4. [PLAN](../../PLAN.md) · [PolygonTraceLocalization](../../ExoticS4/Paper/DetectionComparison.lean)
