# Does the first bar compute the coefficient-linear pairing?

VERDICT: REPAIR — F 3014–3017 holds for the derived coefficient-linear coend. Ordinary coefficient tensors on the supplied complexes can kill a nonzero class, even for a one-object category with free Hom. No flatness of the original caps is needed for the derived reading.

## The comparison and its domain

Fix a field $k$, a commutative coefficient algebra $A$ over $k$, a small unital $A$-linear dg category $C$, a right module $M$ and a left module $N$. Even graded coefficients use the same formulas with the tensor signs. For $R=k,A$ put
$$
 B^{\rm raw}_R(M,C,N)_n =
 \bigoplus_{a_0,\ldots,a_n}
 M(a_n)\otimes_R C(a_{n-1},a_n)\otimes_R\cdots
 \otimes_R C(a_0,a_1)\otimes_R N(a_0).
$$
At length zero the summand is $M(a_0)\otimes_R N(a_0)$. Realize with direct sums, composing or acting at the faces and inserting units at degeneracies. For $k$ use the underlying category with the **same Hom complexes**, by restriction of scalars. For $A$ the displayed raw tensors are ordinary. The quotient $b$ sends a pure word to the same word balanced at every interface. Bilinearity of composition and of both cap actions makes this a simplicial chain map. Strict exterior endomorphisms on the caps commute with $b$ by functoriality in each cap.

For an actual left representable $N=C(a,-)$ the augmentation in length zero is $m\otimes f\mapsto m f$ and its section is $m\mapsto m\otimes1_a$. The augmentation vanishes in positive lengths. The extra degeneracy moves the last cap arrow $f$ into the word and appends $1_a$. The last face recovers the word, and the earlier faces commute past the insertion. This contracts the augmented bar over either base. The quotient commutes with these formulas, so the map on the two augmentations is $1_{M(a)}$. For example, with $C(*,*)=A$ and $M=A/(e)$ below, $b_0(m\otimes_k f)=m\otimes_A f$ and both evaluations give $m\bar f$. This contraction applies before any colimit argument. The project already proves the single-base contraction over a commutative ring. [Yoneda.lean](../../ExoticS4/Lib/Homological/DGCat/Yoneda.lean)

The extension in F 3016 uses **homotopy** colimits in the unbounded derived category of dg $C$-modules (objectwise quasi-isomorphisms inverted). The left representables generate that category under shifts, cones and coproducts, or equivalently under stable colimits. Indeed maps out of their shifts compute the cohomology at each object. Finite cones and retracts give the perfect modules. For a strict unital $A$-linear category the underlying $k$-linear modules carry the canonical $A$ action through $a\mapsto a1_x$ at each object. Composition gives the required bilinearity, and module maps respect that action. This explains the common module category for the comparison. With independent exterior variables, one can test equivalence after forgetting the exterior action, provided the comparison itself is natural for those actions. [Keller, *On differential graded categories*, §3](https://arxiv.org/abs/math/0601185)

## A nonflat cap and the image of its cycle

Take $A=k[e]/(e^2)$ in degree zero and the one-object category $C(*,*)=A$ with multiplication. Both caps are $k$ via the residue map. Give the right cap an exterior action of $S_M=A_M[u]$, with $e_M\mapsto0$, $u\mapsto0$, and the left cap one of $S_N=A_N[v]$, with $e_N\mapsto0$, $v\mapsto1$. The two exterior copies of $A$ act through the respective cap scalar actions. The combined exterior ring is $S=S_M\otimes_k S_N$. These are two specified representations on different factors.

The normalized $k$-bar in homological degree $n$ is $k\otimes_k(ke)^{\otimes_k n}\otimes_k k$. Every face of a word of $e$'s vanishes by either the cap action or $e^2=0$. In particular $z=1[e]1$ generates $H_1=k$ (cohomological degree $-1$). In the raw $A$-bar all levels identify with $k\otimes_A k=k$ and all degeneracies are identities. Normalization therefore gives zero in positive lengths. Already before normalization $b(z)=1\otimes_A e\otimes_A1=0$. The comparison on this class is $k\to0$. In the unnormalized field complex the infinitesimal coordinate vanishes on the image of the length-two differential and takes value one on this cycle. Lean checks this detector, the degree-two comparison square and the zero image of the same word in the ordinary coefficient tensor. [GroundBarBalancing.lean](../../ExoticS4/Lib/Homological/DGCat/GroundBarBalancing.lean)

To see exactly where extension from the representable breaks, resolve the left cap by $P_i=A p_i$ for $i\ge0$, $d p_i=e p_{i-1}$ for $i>0$, and augment $p_0\mapsto1$. The kernel and image of multiplication by $e$ are both $(e)$, and the augmentation kernel is $(e)$. Thus $P\to k$ is a quasi-isomorphism from a bounded-below homological complex of free modules. Its finite truncations from below (degrees $0$ through $j$) are built by attaching shifts of the representable, and their union is $P$. Give $P$ the actions $e_N\mapsto e$ and $v\mapsto1$. In the normalized $A$-bar with $P$ only length zero remains, now $k\otimes_A P$, with zero differential. Applying the raw $A$-bar to $P\to k$ kills its entire $H_1$. Thus that bar on the supplied complexes does not even descend to this derived module category.

For the **derived** comparison use the zigzag
$$
 B_k(k,A,k)\ \xleftarrow{\sim}\ B_k(k,A,P)
 \ \xrightarrow{b}\ B_A^{\rm raw}(k,A,P).
$$
The first map is a quasi-isomorphism by field flatness, filtering the direct-sum realization by finite length. All three bars here may be normalized. With first face the right cap action, and total differential $d_{\rm faces}+(-1)^n d_{\rm int}$ at length $n$, a lift of $z$ is
$$
 1[e]p_0+1[\,]p_1.
$$
The two differentials are $-1[\,]e p_0$ and $+1[\,]e p_0$. The right arrow sends the lift to $1\otimes_A p_1$, which generates $H_1(k\otimes_A P)$. The right arrow is an equivalence in every degree: for each free $P_i$ the representable comparison is a homotopy equivalence, and the increasing filtration by resolution degree exhausts this direct-sum totalization. Both maps respect the exterior actions. On the generator $u,e_M,e_N$ act by zero and $v$ by one, since $1\otimes_A e p_1=0$. This computes the exterior character on the transported class.

## The prime of the single balanced vertex

At F 3027–3033 choose the string consisting of the single object and **no arrow factors**. Its two factors are the caps. Set $S_*=A$. The two incident copies $A_l,A_r$ act on $k\otimes_k k$ through the cap augmentations. The derived diagonal term is
$$
 (k\otimes_k k)\otimes^{\mathbf L}_{A_l\otimes_k A_r} A
 \qquad\text{over}\qquad T=S\otimes_k A.
$$
Resolve the diagonal by the normalized bimodule bar, whose degree $n$ is $A\otimes_k(ke)^{\otimes_k n}\otimes_k A$. It is free over $A_l\otimes_k A_r$ and its augmented underlying complex contracts by the unit insertion. After applying the two caps this is precisely the normalized ground bar above. Thus the class $[e]$ occurs in **internal Tor at this one vertex**. The residual $A$ action on its homology can be read by multiplication on the outer $A$ of the resolution lifting diagonal multiplication. After tensoring with the cap it acts by augmentation.

The annihilator of $[e]$ in $T$ is the maximal ideal
$$
 q=(e_M,u,e_N,v-1,e_*).
$$
Indeed every element acts by its evaluation in $k$ at these readings. Localizing at $q$ preserves the generator, since every denominator there acts by a nonzero scalar. The exterior contraction is $p=(e_M,u,e_N,v-1)$ in $S$. The two incident contractions are $(e_M,u,e_*)$ in $S_M\otimes_k A$ and $(e_*,e_N,v-1)$ in $A\otimes_k S_N$. Each is the annihilator of $1$ in its cap and hence belongs to that factor's support. The equality $q\cap S=p$ is stronger than the inclusion needed here. The equality of scalar readings follows from the specified actions and the diagonal calculation.

## Base change and the input to the second bar

For general $M,N$, a sufficient model for F 3014–3017 is a coherently $A$-linear dg presentation, replaced if necessary by an $A$-cofibrant dg category with homotopically flat Hom complexes and transported modules. Here homotopically flat means that tensoring preserves quasi-isomorphisms. In that presentation take a semi-free left module resolution, whose values are homotopically flat over $A$, and form the $A$-bar with it. This computes the coend with derived internal $A$-tensors. For fixed right cap the raw comparison is an equivalence on every representable as above, hence on its shifts, split graded cell attachments and their filtered unions. This proves the comparison on the semi-free resolution. Restriction to $k$ preserves the Hom quasi-isomorphisms, and the field bar preserves objectwise module quasi-isomorphisms. Equivalently the two derived pairings agree after forgetting to $D(k)$, naturally in the caps. Strict exterior actions can be kept using functorial bar resolutions, or one must supply their coherent lifts. No identification of independent exterior symbol actions follows from scalar restriction. If only actions on cohomology have been specified, this argument alone supplies no $A$-enriched presentation.

The length filtration used at F 3017 is on the **field bar**. Its layers need not be equivalent to the individual coefficient-bar layers. The second bar needs the identification of the intended pairing with that realization, compatible with the retained exterior actions on cohomology, and the identification of its second length page with the graded derived coend on $H^*C,H^*M,H^*N$. The exterior operators must have filtered lifts inducing the stated ordinary actions on the leading layers; higher components must lower length. For the linear clause, scalar actions on the arrows come from the given enrichment. These inputs let the second bar start with the correct graded coend and the same exterior support prime. The field face comparison is already available. General relative augmentation and identification of its individual derived diagonal terms are tracked separately. [CohomologyBarFaces.lean](../../ExoticS4/Lib/Homological/DGCat/CohomologyBarFaces.lean) · [U06](U06.md) · [U17](U17.md) · [#806](https://github.com/kim-em/exotic-s4/pull/806)

The S3-03 comparison goes from inherited F.21 TRL 4 to TRL 5 for this nonflat model and its prime. General F.21 stays at TRL 4 and the enclosing II.6 handoff stays at TRL 3–4. The geometric enrichment and exterior lifts for the actual caps remain inputs. The counterexample concerns the unqualified ordinary-tensor reading at F 3014–3017; the derived reading supports the paper's conclusion in this test.
