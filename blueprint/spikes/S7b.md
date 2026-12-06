VERDICT: PASS — the unit of the annular realization sends the scalar 1 to the empty identity. In each quantum weight the degree-two fixed-vector obstruction for its right adjoint is isomorphic to the ordinary rational cohomology group $H^3(J,k)$ in that weight. It vanishes for the full arc group. The zero-foot matching calculation is checked in Lean. The geometric realization and its comparison with that model remain inputs in Lean.

# S7b. The unit of annular realization

Work at one color, in winding zero, over the algebraically closed field of X 3859–3871. Keep every even quantum shift, with cohomological degree $\delta=h+q$. Write $J=\mathrm{PGL}_2[[u]]$. Invariants below mean invariants of rational $J$-modules. Testing all shifts of the unit recovers all their internal weights (X 3875–3882). The constant scalar torus in $J^g$ acts trivially in this sector, so the same test applies before passing to its quotient (X 3885–3896, 4918–4922).

## Identify the object and its unit map

Let $\mathcal C=D^b(\mathrm{Rep}^{\mathrm{gr}}_{\mathrm{fd}} J)$ and let $\mathcal B$ be the winding-zero annular category. Use X's identification of the heart as a tensor category (X 4295–4314, 4915–4922). Take $L$ from X 4316–4329. It includes a heart object as its annular placement, takes a short exact sequence to its cofiber triangle, and extends to bounded complexes and their acyclic localization. In particular $L\mathbf1$ is the empty link.

There is a model for the right adjoint which specifies its action on maps. Regard an Ind-object as its exact presheaf of mapping spectra on compact objects. Extension of $L$ to Ind-categories is left Kan extension, whose right adjoint restricts presheaves along $L^{\mathrm{op}}$. Applied to the representable empty link, this gives the following formula on each finite derived representation $T$, with all shifts understood. [Calmès et al., *Hermitian K-theory for stable ∞-categories II*, Appendix A, p. 345](https://wrap.warwick.ac.uk/id/eprint/190837/7/WRAP-Hermitian-K-theory-for-stable-%E2%88%9E-categories-II-26.pdf#page=198)

$$
 D(T)=\operatorname{RHom}_{\mathcal B}(LT,\varnothing),\qquad
 D(f)(b)=b\circ Lf,\qquad
 \eta_{\mathbf1}(T)(g)=L(g)\quad(g:T\to\mathbf1).
$$

Here $D$ is an object of $\mathrm{Ind}(\mathcal C)$ by construction. Its equivariance comes from that category. The last formula is the map of presheaves from the represented unit to the restricted representable. Evaluating on $g=\mathrm{id}$ gives $\mathrm{id}_{\varnothing}$. This fixes the scalar in X 4924.

For a dualizable $X$, duality identifies $\operatorname{RHom}_{\mathcal B}(LT,LX)$ with $D(T\otimes X^\vee)$, naturally in $T$. Duality in $\mathrm{Ind}(\mathcal C)$ identifies this with $\operatorname{RHom}_{\mathrm{Ind}(\mathcal C)}(T,D\otimes X)$. Thus $RL(X)\simeq D\otimes X$ equivariantly on finite objects. Such objects are rigid since the heart is rigid and bounded complexes are built using finite cones. Restriction preserves colimits of exact presheaves pointwise, so the formula extends to Ind-objects (X 4330–4332). The [one-core computation](S7.md) distinguishes this construction from the constant choice $D=\mathbf1$ in characteristic zero. With adjoint coefficients the unbarred dot survives in $(\delta,q)=(2,2)$, where the source has no such class.

## Cut the empty identity and compute the comparison cone

At zero feet the empty matching $e$ is unique. Closing it against itself gives zero circles. The disk coefficient algebra is the empty tensor power of $k[\epsilon]/\epsilon^2$, hence $A_0=k e$ with $e^2=e$. The empty cylinder cuts to $e[]$. In the relative Hochschild complex of X 3982–3996, the idempotent algebra is already $A_0$. Consequently $C_0=k e[]$ in $(0,0)$, and $C_n=A_0\otimes_{k}(A_0/k e)^{\otimes n}=0$ for every $n>0$. The differential is zero. This computes the unit endomorphisms by the cut of X 4342–4343.

Write $C^*(J,k)$ for normalized rational group cochains with trivial coefficients. Evaluating the presheaf comparison on the unit and its internal shifts gives a map $C^*(J,k)\to k e[]$. Its degree-zero map is $a\mapsto a e[]$, by the identity computation. In positive cochain degrees it has zero target. This projection represents the derived map over $k$ since $C^0=k$, $d^0=0$, and maps of complexes of vector spaces up to homotopy are determined by their maps on cohomology. For $D_+=\mathrm{cofib}(\eta_{\mathbf1})$, its derived sections are the cone of this projection.

$$
 R\Gamma(J,D_+)\simeq
 \big[k\xrightarrow{\ 1\ } k e[]\big]\ \oplus\ C^{\ge1}(J,k)[1].
$$

The displayed pair has cohomological degrees $-1,0$ and is contracted by $ae[]\mapsto a$. The remaining summand has differential $-d_C$. In particular $H^2 R\Gamma(J,D_+)_q=H^3(J,k)_q$ even before using Lemma 7.9.

To read this as an ordinary fixed subspace requires connectivity **in the representation category**. For each finite heart test $T$ and internal shift, the comparison on $\operatorname{Ext}^i(T,\mathbf1)$ is an isomorphism for $i=0,1$ and injective at $i=2$. For the last assertion, a two-extension whose realized splice vanishes lifts across the first short exact sequence in degree one. That lift is itself a heart extension, so the Yoneda splice vanishes (X 4333–4336). The long exact sequence gives vanishing through degree one for the tested cone. Shifts placing these tests in degrees at most zero generate the nonpositive part under extensions and colimits as in X 4337–4342, giving $D_+\in\delta\ge2$.

The truncation triangle with bottom term $(H^2_\delta D_+)[-2]$ now identifies its fixed vectors with degree-two derived sections because the remaining term starts in degree three and derived invariants preserve that lower bound. Also $H^2_\delta D\simeq H^2_\delta D_+$ equivariantly by the unit triangle. Using bounded-below rational cochains as in X 4345–4353 gives

$$
 (H^2_\delta D)^J_q\ \simeq\ H^2R\Gamma(J,D_+)_q\ \simeq\ H^3(J,k)_q=0.
$$

The last equality uses X 4830–4832, 4898–4913. The full Lemma 7.9 also kills the entire shifted positive-cochain summand in cohomology, as claimed at X 4923–4926. Theorem 7.1 needs ordinary fixed vectors only in degree two. In degree zero the unit supplies a fixed scalar, and $H^1_\delta D=0$.

## A finite-jet attempt to produce a fixed vector

In characteristic zero let $U$ be the kernel of evaluation at $u=0$. Exact invariants for the constant $\mathrm{PGL}_2$ reduce $H^3(J,k)$ to $H^3(U,k)^{\mathrm{PGL}_2}$. Three normalized positive-jet slots have quantum weight at least six, immediately excluding weight two of the S7 dot. At the first jet, $U_1\cong(\mathfrak{sl}_2,+)$, the invariant volume in $\bigwedge^3\mathfrak{sl}_2^*$ does give a degree-three class at weight six. Its inflation is worth checking.

Use the unique based determinant-one lift of a based projective arc (X 4910–4912). For $a=I+uA_1+u^2A_2+\cdots$ and similarly $b,c$, set $F(a,b)=\operatorname{tr}(A_2 B_1)$. This is a regular, normalized, conjugation-invariant cochain. The first coefficient of $ab$ is $A_1+B_1$, the second is $A_2+B_2+A_1B_1$. Substitution gives

$$
 dF(a,b,c)=F(b,c)-F(ab,c)+F(a,bc)-F(a,b)
          =-\operatorname{tr}(A_1B_1C_1).
$$

The triple trace on traceless $2\times2$ matrices is alternating by $AB+BA=\operatorname{tr}(AB)I$ and cyclicity. It takes value $1$ on $(\mathrm{diag}(1,-1),E_{12},E_{21})$. Thus the nonzero alternating first-jet class becomes an explicit boundary at the second jet. This checks a potential false positive from replacing the full arc group by its first jet.

There is also a characteristic-zero check in every weight. At jet order $N$, the based kernel $U_N$ is an affine space by the truncated logarithm. Its algebraic de Rham complex resolves $k$ in characteristic zero. Left translation trivializes each term as $\mathcal O(U_N)\otimes\bigwedge^i\mathfrak u_N^*$, cofree for $U_N$. Its invariant subcomplex is the Lie algebra cochain complex. This comparison respects constant conjugation, jet projections and rotation. At rotation weight $w=q/2>0$, passing to any $N\ge w$ includes every coefficient contributing to the rational bar in that weight, and every mode and bracket contributing to the Lie cochains. The constant-group invariants therefore compute the weight-$w$ cochains of $u\mathfrak{sl}_2[u]$ relative to constant symmetry. On these invariant cochains the project Laplacian is $d\partial+\partial d=2w$. Thus every closed three-cochain $z$ of that weight is $d(\partial z/(2w))$. At weight zero only the constant group contributes, and negative weights have no trivial-coefficient cochains. In good odd characteristic the unit calculation uses X's geometric Lemma 7.9. The division by $2w$ above uses characteristic zero. [Relative current cohomology in Lean](../../ExoticS4/Lib/ArcGroup/RelativeVanishing.lean)

## Formalization boundary and readiness

[AnnularUnit.lean](../../ExoticS4/Spikes/AnnularUnit.lean) proves the off-origin vanishing for the project's matching chains and their normalized quotient, identifies the surviving scalar line and its identity generator, checks the ordinary Yoneda identity, and computes $dF$ on actual based matrix power series. These declarations use no admissions.

R07 reaches TRL 3 for the geometric unit test, alongside S7's one-core test. The empty-cut comparison with the geometric annulus, the enhanced realization of the reconstructed heart, and the rational cohomology comparison are still open in Lean. The general equivariant defect used downstream remains TRL 2. X 3890–3896 and 4923–4926 pass this test with the inputs above. The existing field for the defect allows an independent complex, so it cannot yet express the restricted representable or its unit map. [Annular construction status](../../ExoticS4/Lib/Annular/STATUS.md) · [Arc-group cohomology status](../../ExoticS4/Lib/ArcGroup/STATUS.md) · [Annular interface](../../ExoticS4/Paper/Annular.lean)
