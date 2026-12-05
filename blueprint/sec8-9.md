# Section 8–9 audit and formalization (sec8)

Source: `Exotic-four-spheres-detected-by-Khovanov-homology.txt` in
`~/spc4-work`; line numbers below refer to that file, including page breaks.
Scope: one color, characteristic zero for the detection theorem; several-color and
odd-characteristic clauses are distinguished where they require more work.

**Status.** This is a detailed conditional reconstruction, not an independent proof of
all the geometric inputs. No counterexample to a numbered statement was established.
The numerical bounds and propagation through tested exhaustive filtrations are proved
in `ExoticS4/Paper/Handles/Relative.lean`; `TraceCharts.lean` proves the polynomial
elimination, reducibility factorization, discriminant and norm identities.
`Pages.lean` exposes additional relative
proof obligations that the old strictness-only fields did not express. `Sewing.lean`
ties the target and unit-cofiber filtrations to specified modules. `PolygonData.cor_8_4`,
`.cor_8_4_positive`, `.prop_9_3` are the resulting theorems. Upstream
`CellResolution.hasRelativeBound` in `Paper/Page.lean` now provides the cell-based
Section 9 sewing application; the generic `CounitResolution.bound` complements it. They do not
construct the coefficients or their filtrations. Existing cone/filtration lemmas still
use `sorry`; no new `sorry`, `axiom`, or `native_decide` was introduced here.

The word **obligation** below means that the displayed argument needs a construction
or theorem absent from the current Lean interfaces. It does not mean that the paper's
statement has been disproved. In particular, an implication proved from interface fields
is not a construction of an instance of the interface.

## 1. Quantifiers and sign conventions

A relative bound `d` on a left `A`-module `V` means
`H^j_delta(T tensor^L_A V) = 0` for **every** connective right `A`-module `T` and
all `j < d` (X 5408–5413). There is a separate right-module assertion. All Lean
statements here keep this quantifier. Strictness requires bound one on BOTH cofibers.
For a dg category, this is required at each source object.

For discrete `A`, it is sufficient to prove the estimate for all discrete test modules
provided derived tensor preserves colimits. To justify this reduction, truncate a
connective test above degree `r`. Its finite Postnikov filtration has layers
`H^j(T)[-j]`, `0 <= j <= r`. A bound `d` for discrete tests becomes `d+j` on these
layers. Finite extensions therefore have bound `d`. The filtered colimit of the
truncations recovers `T` and retains the bound. This needs the usual t-structure and
exactness of filtered colimits; it does not follow from underlying nonnegativity.
The current `GComplex` library has no module Postnikov construction, so our interface
hypotheses already quantify over arbitrary connective tests.

The paper's `[s]` LOWERS delta by `s`; internal signs still use `h` (4960).
Statements using delta as a dg degree must retain even quantum degrees or transport
the sign convention. The cable comparison expressly uses even jet quantum degrees
(5953–5956). This is not a license to replace all `h`-signs by delta signs.

## 2. Proposition 8.1, realization (4971–5025)

1. In one color over an algebraically closed field, take the realization and augmentation
   from Theorem 7.1. The restriction of the augmentation to its heart is the underlying
   graded vector space with constant-group action. This requires the actual realization,
   not just a group homomorphism on points.
2. For descent (4982–4994), use absolute splitting of simples of the split constant group
   and triviality of the positive-jet kernel on simple graded representations. A finite
   separable extension preserves the heart. The separability idempotent makes every
   extension-field object a retract of extension after restriction. Coends of matrix
   coefficients then commute with the extension; finite-dimensional representations
   and their matrix coefficients descend to a finite field of definition. Faithfully flat
   descent detects an isomorphism of the reconstructed affine groups. For arbitrary
   further field extensions one also needs base change for rational cochains.
   **Obligation:** neither representation-category descent nor that group-scheme map
   is typed in `AnnularTheory`; bijectivity of `nu` on points cannot replace it.
3. For the separated lattice (4995–5000), the juxtaposition comparison is an equivalence
   modulo `r`. Its cone thus has invertible `r` on cohomology. If a homogeneous class
   were nonzero, repeated inverse multiplication by `r` would give nonzero classes of
   arbitrarily large `h`, since `h(r)=-2`. This contradicts the asserted upper bound on
   that Hom cone. This argument needs an upper bound for that pair of generators.
   Extend from generators by exactness and perfect closure. **Obligation:** this
   comparison and the requisite uniform-in-the-pair bound are not supplied here.
4. Künneth identifies Homs on exterior products. Product-group simples are exterior
   products, up to the common grading shift; finite length, extensions, shifts and
   summands then generate the source. This yields the underlying linear realization.
5. To retain placements (5006–5025), test on finite heart inputs. Negative delta Homs
   vanish, so the mapping spaces between those outputs are discrete; constant-frame
   evaluation is faithful on their degree-zero maps. A placement loop is the specified
   permutation, and a pure motion evaluates to the identity. Faithfulness identifies
   the composites. Reflection is tested with evaluation/coevaluation, which identifies
   both radial mates by the triangle identities. Extend this coherent comparison from
   exact hearts to their bounded derived stable hulls, one variable at a time, and
   then extend scalars. **Obligation:** the universal property with diagram targets,
   the constant-frame loop assertion and both radial adjunctions require coherent
   categorical data. `AnnularTheory` has none of these operations.

Consequently Proposition 8.1 cannot currently be obtained from `AnnularTheory` as a
Lean theorem. Adding an arbitrary dg functor with these conclusions as fields would
record an assumption, not prove this proposition.

## 3. Lemma 8.2, coefficient and first obstruction (5026–5073)

Pass to Ind-categories and define `D=L^R(1)` and `D_+=cofib(1 -> D)`. For dualizable
`T`, adjunction and the projection formula identify `L^R L(T)` with `D tensor T`;
applying `hom(X,-)` gives the claimed Hom-comparison cofiber (5026–5033).
This formula is essential: an arbitrary complex called `D` is insufficient.

The exterior product formula for `L` identifies its right adjoint, when tested on
compact exterior tensors, with the tensor of the one-color right adjoints. Compact
preservation makes the Ind-right adjoints continuous. Such tests generate and detect
the comparison, giving `D=(tensor_i D_i) tensor B` (5044–5047).

In one color Theorem 7.1 gives `D_+` in degrees at least two. The unit triangle
identifies `H^2(D)` with `H^2(D_+)`, since the unit is concentrated in degree zero;
this identification must be equivariant. Thus its no-invariants assertion applies to
`M=H^2(D_+)`. **Current limitation:** `AnnularTheory.thm_7_1_cofib` gives the lower
bound, but `thm_7_1_invariants` acts on `H^2(D)`. The action on the cofiber and the
equivariant identification have not been constructed. These must not be silently
identified in Lean.

For `H^1(P,M)=0` (5048–5053), use the first-quadrant spectral sequence
`E_2^{a,b}=H^a(P,H^b(D_+))`. At `(1,2)`, an incoming differential has negative first
index; an outgoing differential has second index `3-r < 2` for `r>=2`. Both vanish.
This term is therefore `E_infinity^{1,2}`. In total degree three, all pieces of
filtration index at least two have row below two and vanish. Hence `F^2 H^3=0`,
so `E_infinity^{1,2}=F^1 H^3` injects into total `H^3(P,D_+)`.
The unit triangle gives
`H^3(P,D) -> H^3(P,D_+) -> H^4(P,k)`.
The outer groups vanish by vacuum adjunction and Lemma 7.9, respectively; hence the
middle group and the spectral-sequence term vanish. The paper's injection at
5050–5051 is thus justified by the filtration as well as the differential count.
**Obligation:** derived
invariants with nontrivial coefficients, this spectral sequence, and vacuum adjunction
are not in the current interface; the trivial-coefficient Lemma 7.9 does not supply them.

For weight positivity (5054–5069), test against a constant-group simple `W` of weight
zero. The normalized positive-jet cochains have nonnegative weights, and the
weight-zero comparison is the constant-group comparison. Thus `RHom(W,D_+)` has no
nonpositive weights. If `j>=2` is the first degree of `D_+` with such a weight, choose
a finite subrepresentation containing it and take its lowest weight. Positive jets
act trivially there, so it contains a constant-group simple. Its `E_2^{0,j}` class
has no incoming differential. Outgoing targets have lower row and hence positive
weights, including after rational cochains. The class survives in a forbidden weight,
a contradiction. **Obligation:** local finiteness, the weight convention for coaction,
and the weight-zero Hom calculation are not consequences of the stated Hom bounds.

Finally filter the cofiber of the tensor of the unit maps by nonempty subsets of
factors. A subset of size `s` contributes a tensor of `s` cofibers, hence starts in
degree `2s` over the field. Only singleton subsets contribute in degree two, giving
`direct_sum_i M_i`; other group factors act trivially. Tensoring with flat `B` of
delta degree zero preserves all these claims. This explains the asserted first-term
and scalar-extension formulas (5070–5073).

## 4. Translation (5074–5154)

These clauses are not needed for the first injection but do appear in Theorem 8.5.
The identity lifts to the translated dual-number deformation exactly when the
connecting class vanishes. A lift is invertible by derived Nakayama for the nilpotent
ideal `(eta)`. For the adjoint label `V_2`, `uY` acts by `eta ad(Y)` on the translated
fiber and by zero on a constant deformation, proving the class nonzero. For any
nontrivial simple in characteristic zero, its faithful differential embeds the adjoint
representation in `W tensor W^dual`; reductivity supplies a summand, and naturality
transfers the obstruction (5082–5096).

Tannaka with the chosen graded fiber comparison gives the first-order group map.
Equivariance and grading force `alpha_*(u^l Y)=u^l Y+c_l eta u^{l-1}Y`. Brackets give
`c_{i+j}=c_i+c_j`; hence `c_l=l c_1`. The adjoint calculation fixes `c_1=1`.
A crossed homomorphism with zero differential on a connected smooth characteristic-zero
jet group is zero, since translation transports its differential to every point.
Thus substitution is the unique map (5128–5144). Adjunction transfers it to `D_+`,
and comparing the coefficient of eta in the intertwining identity gives
`[Y_l,partial_coeff]=lY_{l-1}`. **Obligations:** formal families, Tannaka over dual
numbers, uniqueness at finite jet order, and its coherent extension are not typed.

## 5. Proposition 8.3, two filtrations (5155–5249)

First filter an arrow of Hom complexes by its source at level zero and target at
levels >=1. Multiply levels into their sum: use source multiplication only if all
indices are zero, otherwise use target multiplication after the arrow. These maps
respect substitutions, so the arrow construction carries all placement coherences.
The disk associated graded has only indices zero and one; its index-one bimodule
is `hom(X,D_+ tensor Y)`, and the product of two marks on ONE disk is zero.

Next truncate along each marked route by coefficient degree. For finite heart inputs,
tensoring by such an input is t-exact. A source in degrees <=n has contractibly unique
lifts across a target whose cofiber is in degrees >=n+1. To apply this pointwise fact to
natural transformations requires the end over the exact heart and the corresponding
orthogonality on its resolution; this is an extra coherence argument, not pointwise
existence alone (5201–5216). Extend from hearts to bounded derived inputs. Reflection
bends the classical inputs and leaves the coefficient in place. Translation is exact
pullback and commutes with the truncations.

Successive coefficient quotients are precisely the square-zero algebra
`1 direct_sum (direct_sum_{j>=2} H^j(D_+)[-j])` with indices `(1,j)`. The projection
formula and symmetry identify their placements. Excision and monoidal passage to
associated graded and exhaustive colimits give the two filtrations on sewn surfaces.
At an evaluated boundary, the comparison to a constant filtration kills positive
indices. Across a circular cut one must realize the angular-interval bar together
with its radial monoidal structure and duals (5235–5247). Exhaustion follows from
`colim_n tau_<=n D_+ = D_+` on the generating inputs.

**Obligation:** none of these filtered disk operations, exact-heart ends, excision
comparisons or compatible circle dualities is constructed by `Lib/Homological`.
`handle_filtration` remains the precise tested consequence assumed by `PolygonData`.

## 6. Graph calculation and Corollary 8.4 (5250–5405)

The cap presheaf is `hom(y,1)` in the tensor category integrated over its space.
At a cut, rigidity inserts a coevaluation; contracting its nested evaluation verifies
both the relative coend formula and balance for exterior collar actions (5257–5273).
For a commutative algebra object `N`, an exact symmetric functor out of the perfect
free-`N` hull is its restriction together with `F(N)->1`. Extension of scalars builds
one direction; applying the functor to multiplication builds the reverse. Check the
identities on free compacts, then take the perfect hull (5275–5287).

For finite jet group `H`, an oriented edge contributes `O(H)` with the two-sided
endpoint action. The diagonal quotient is affine, so projection formula and monadicity
identify it with the relevant coinduction algebra. Tensor these algebras over all
edges and identify the vertex categories. On free vertex representations `X,Y` both
candidate Homs are
`RΓ(H^Vertices, X^dual tensor Y tensor O(H^Edges))`.
This proves the fully faithful stack comparison on the perfect hull; no assertion
that the entire stack category is generated by these objects is needed (5289–5329).
For coefficients replace `O` by the commutative-algebra colimit of `Q_z` over the
graph. Its universal property is the compatible family of coefficient augmentations.
Take finite-dimensional subrepresentations and finite jet stages before the union.

An evaluated handle has fixed frames at its feet. Its new parameter is the isomorphism
torsor between these fibers, rather than a quotient by their simultaneous frame
changes. The relative edge is `1 tensor^L_Q 1`. Restricting the universal system gives
the collar actions. Trace insertion is evaluation/coevaluation around the loop;
immersed crossings merely permute tensor factors by symmetry (5351–5364).

At fixed `(p,n)`, every normalized slot has a mark, each mark has degree >=2,
and each mark occupies at most one slot. Thus `n>=2p`, `b'<=p`, and the chain
terms are in degree `n-b'>=n-p` (5366–5374). These inequalities are proved in
`graph_degree`, `positive_degree`, `nonexceptional_degree`. On the affine classical
chart finite-stage terms are vector bundles, hence projective modules; the bounded
bar in these indices is K-flat and stays in degrees >=n-p after tensoring any discrete
test. Use Section 1 to extend to all connective tests. Enlarge stages and coefficient
subrepresentations: the bar-length bound gives only finitely many terms in each fixed
coefficient index; bounded-below cochains give finite diagonals in total degree.
The bar base-change comparison and exact filtered colimits transfer the bound to
the colimit ring. **Obligation:** vector-bundle descent, finite-stage flatness, and
these base-change comparisons are assertions at 5375–5387, not supplied by a
cohomology bound on `D_+` alone.

For bars 03 and 12 this chart is an arc holonomy torsor; for 45 it is a free rank-two
quotient on the irreducible chart. Tensoring the three coefficients adds marks,
degrees and bar lengths. The same projective estimate therefore gives Corollary 8.4
over `S_H`, including all boundary jets and ordinary localizations (5394–5405).
For the positive cofiber, reindex feasible pairs as `(p+1,2(p+1)+n)`. Every tested
layer has bound >=1; each inner filtration, then the outer filtration, has this bound.
This proves `positive_left_bound` and, with separate reflected data,
`positive_right_bound`. `PolygonData.cor_8_4` uses this proof and the existing
right-side hypothesis. It does not claim to construct the chart or boundary action.

## 7. Theorem 8.5, all relative clauses (5406–5721)

The classical collar `C`, the full band `E`, and the degree-zero jet ring `J` are
three different objects. The paper asserts strictness of `J->C`, `C->E` and their
composite, identifies `H^0(E)=J`, and supplies a canonical **E₂** jet map. Pants
also have `S*`, `S#`, and `R_U`; `S#->R_U` is strict for proper selected boundary,
and for full boundary only after a specified first-jet inversion. The punctured-torus
bound is over the JOINT JET RING, not merely over its page algebra. These distinctions
are exposed by `Pages.lean`; the old fields `thm_8_5_1` and `thm_8_5_3` alone are
not statements of every clause of the theorem.

**Classical charts (5492–5524).** Order eigenlines using
`alpha+alpha^-1=t_0-2`. The discriminant `t_0(t_0-4)` is a unit, so ordering is finite
étale and lifts uniquely through jets. The remaining automorphisms are the jet torus;
constant-torus invariants are exact. Positive-torus cochains with trivial coefficients
are extended from the ground field, have degree zero the base ring, and reduced
cochains in degrees >=1. This gives strictness of `J->C` after arbitrary tests and
faithfully flat descent. In characteristic zero logarithm identifies the positive torus
with its additive coefficients. Its cochains have the exterior degree-one generators;
eigenline interchange negates both the generators and `alpha-alpha^-1`, giving their
descents. Passing to all jet orders requires filtered-colimit compatibility.

For a two-generator page write `x=a^2,y=b^2,z=abc`. Pants adjoin `z` with
`z^2=xyw`. For a punctured torus the Fricke relation gives
`d=x+y+c^2-z-2`, whence `d^2=w` and
`z^2-xyz+xy(x+y-2-d)=0` by multiplying the former expression by `xy`.
The discriminant of the second quadratic is
`xy((x-4)(y-4)+4(d-2))`; the norm of its last factor is
`((x-4)(y-4)-8)^2-16w`. These algebraic expansions are proved by `punctured_torus_quadratic`,
`punctured_torus_discriminant`, and `punctured_torus_norm` in `TraceCharts.lean`.
The pants reducibility factorization is `pants_reducibility`. With the indicated
norms, traces and irreducibility denominators inverted, both equations are monic
with invertible derivative. The monic presentations give positive constant finite
rank; after inverting the indicated norms the extensions are finite étale and
faithfully flat. Formal étaleness gives the jet charts. Identifying this presentation
with the free quotient still needs the diagonalization/framing calculation.

**First bounds (5525–5546).** Positive graph pieces have bound >=1. On an annulus,
decompose by constant-torus weights; nonzero weights have no invariants. The zero
weight has finite unipotent positive-torus filtrations with trivial subquotients.
These reduce to classical cochains and the same shifted graph pieces, proving
`C->E` strict. `PositiveComparison.strict` proves this implication once the tested
filtrations on BOTH sides are supplied. Flatness of the punctured-torus chart moves
the page bounds to its joint jet ring. Opposite ordinary denominators have equal
actions on double associated graded, so their difference is locally nilpotent on
cohomology. Apply the commuting-action localization lemma; do not infer equality
of coherent actions just from equality on cohomology.

**Jets and labels (5547–5572).** Testing strictness of `J->E` against the regular
module and using Yoneda identifies its tested cofiber with the ordinary Hom cone.
That cone has no cohomology below one. The long exact sequence therefore gives
connectivity and identifies the induced map `J -> H^0(E)` as an isomorphism (at
the image of the unique source object). Thus the degree-zero identification follows
from strictness and the cone formalism; it is not an independent geometric hypothesis.
The canonical algebraic/coherent identification still needs to be typed. This
connectivity and degree-zero identification provide the truncation map `J->E`. Its E₂ coherence needs the operadic truncation
argument on even-quantum, flat discrete inputs; an ordinary dg functor is not this
argument. Over `k[v]/v^s`, realize the moving pair `V(v) tensor V(v)^dual`, then
contract to obtain `tr(g(v))tr(g(v)^-1)=t(g(v))`. Increasing `s` recovers every jet
without factorial division. Constant-torus weights of balanced core powers contain
every required label. Finite-free eigenline extension followed by restriction contains
the original label as a summand via normalized trace; full faithfulness realizes the
splitting. Substitution `u->u+eta` gives `partial t_l=(l+1)t_{l+1}`; this and the
ordinary trace fix the jet map under axis changes in characteristic zero.

**Reduction to degree one (5573–5586).** Strict extensions compose and transport
relative bounds by the normalized bar: each cofiber raises the bound by one and
its slot shift subtracts one. Central base change uses the bimodule identification
at 5415–5425, on both sides. For two tested connective objects whose `H^0` is the
test module, the cone has bound one exactly when the induced map on `H^1` is
injective: the long exact sequence identifies its `H^0` with that kernel. It has no
negative cohomology. This is why underlying nonnegativity alone is insufficient.
The existing strict-transport and strict-composition lemmas themselves still have
`sorry` in `Lib/Homological`; they are not independently proved by this PR.

**Cuff inclusion (5587–5614).** Except at `(1,2)`, every positive piece has bound >=2;
a cone of two such pieces has bound >=1. At `(1,2)` the edge term is `M` in degree
one and the vertex term in degree two. Edge faces are identity and transported
coefficient, exactly the local-system chain differential. Nonzero cuff-torus weights
are contractible because the norm of `alpha^a-1`, namely `2-alpha^a-alpha^-a`,
is invertible. A finite positive-jet representation is unipotent, so this inverse
persists after its filtration. The remaining boundary complex has the claimed
invariants as its cycles.

In the exact sequence of `(U,boundary U)`, a relation among cuff cycles is the image
of `H_2(U,boundary U;N)`. Oriented duality identifies it with `N^{pi_1 U}`. The map
to each cuff is, up to invertible transport and sign, inclusion into the cuff
invariants. If a relation is supported on a proper subset, its component at an
omitted cuff is zero; that inclusion is injective, so the relative fundamental class
is zero. This proves the proper-subset injectivity for every test module, provided
the chain identifications and duality are natural with that test.

**Full-boundary density (5615–5644).** On every geometric fiber irreducibility
excludes a common invariant line; transcendental ordinary traces exclude finite image;
nonzero traces exclude the nonidentity component of a torus normalizer. The proper
subgroup classification then gives density at order zero. In characteristic zero
the first-jet kernel of the closure is a constant-group submodule of the adjoint,
hence zero or full. Zero would make the closure a Levi subgroup conjugate to
constants, forcing every first trace coefficient to vanish, contrary to the chosen
unit. Commutators lift fullness to each higher jet order because `sl_2` is perfect.
For odd characteristic the separate argument is at 5625–5637 and needs its own
reduced-closure and Frobenius verification; it is not used for the characteristic-zero
target here.

For a finite subrepresentation of `M`, density and `M^P=0` make the simultaneous
difference map injective on every geometric fiber. Finite locally free source and
target make a full-size minor a unit on a neighborhood of every point, producing a
local left inverse. A split injection survives tensoring ANY module, including a
nonflat one. Taking the filtered union gives the tested invariant vanishing. Merely
knowing injectivity before base change, or just at a generic point, would not justify
this step. **Obligations:** subgroup classification, Levi conjugacy, the jet-closure
induction, and locally split injections on this chart are all absent from Lean.
`BoundaryComparison.full_boundary` records the localized obligation separately and
never asserts the unlocalized full-boundary conclusion.

**Independent axes (5645–5691).** On `V_L=H^1(L tensor_J E)`, the geometric shear
fixes the classical and exceptional pieces; the two-step filtration gives
`(T_x-1)^2=0`. The gauge classes embed by strictness. Simultaneous reversal acts by
inverse transpose on the wire, hence an inner automorphism projectively; reversal
of base monodromy and restored eigenline order negate the additive gauge characters.
Thus the gauges lie in the minus eigenspace of the central `-I`.

Here is the compressed linear algebra. Write the two generators on that eigenspace
as `1+U,1+V`, with `U^2=V^2=0`. Expanding the braid relation gives
`W=U+UVU=V+VUV`. Then `UW=VW=0` (use the first and second expressions separately),
so the group fixes the image of `W`. But `-I` negates it, and 2 is invertible;
therefore `W=0`. Set `P=-UV,Q=-VU`. The equations `UVU=-U,VUV=-V` give
`P^2=P,Q^2=Q,PQ=QP=0`. The image of `1-P-Q` is killed by both `U,V`, hence fixed
and negated as before; thus `P+Q=1`. On `im Q -> im P`, `U` and `-V` are inverse,
so this representation is a standard rank-two representation tensored with `im P`.
A shear's fixed submodule is its axis tensored with that multiplicity. Two axes
whose determinant is a unit have disjoint fixed submodules. Squared shears have
the same fixed submodules because 2 is a unit. This proves the asserted gauge
independence assuming the geometric action and sign calculation.

**Extension on all selected cuffs (5692–5716).** Set `T=J_I,A=C_I,A'=C*_I,F=E_I`.
Exactness identifies the tested target unit cofiber with `L tensor_A(F/A)`.
The distinct leg involutions separate their gauge classes. The axis argument embeds
the transverse classes in `H^1(L tensor_T(F/A))`. In the further normalized bar over
`A`, a positive-length quotient has `b` copies of `A/T`, one `F/A`, and shift `[b]`;
its bound is `b+1-b=1`. Consequently its `H^0` is zero, and the long exact sequence
makes `H^1` of length zero inject into each skeleton and its separated colimit.
This proves the claimed transverse comparison cofiber bound on right tests. Repeat
with the opposite bar and reflected collars for left tests. This last repetition is
necessary for strictness; it cannot be replaced by a one-sided assertion.
Translation extends through localizations since a unit modulo a square-zero ideal
is a unit (5717–5721).

## 8. Section 9: counit, cells and sewing (5734–5839)

Placement `f` preserves compacts, so its right adjoint `r` preserves coproducts.
Move a compact collar action across the adjunction with its dual, then extend by
colimits, to make `r` linear. Generation by placed blocks makes `r` conservative.
After applying `r`, the augmented counit simplicial object is split by insertion
of the unit; continuity and conservativity therefore identify its realization with
the identity. Its normalized layer is `f d^n r[n]`: the latching object is the
punctured `n`-cube of unit maps, and taking its cofiber slot by slot gives `d^n`
(5744–5759). **Obligation:** the adjunction, generating blocks, cube cofiber and
realization comparison are not present in `AnnularTheory`.

For Lemma 9.1, linearity gives `vBu(z)=z tensor W`, or its `Phi` twist, by evaluating
at the unit of the regular module. Test `W` against a compact simple tuple and move
`v` to its left adjoint. The resulting pure-label Hom is the comparison cofiber for
`d` (bound one), the target comparison for `rf` (bound zero), or a transported
pure-label Hom for `rTf` (bound zero). These need the block comparison and retractions
of the FULL Proposition 7.3, not just its endomorphism rank formula.

Use the enriched Yoneda bar on unshifted simple tuples. The reduced degree-zero
category consists only of scalar identities; normalizing removes them. Every reduced
Hom therefore has bound one. Its `m` factors compensate for the shift `[m]`, leaving
the bound of the test coefficient. Over the field split EACH coefficient complex
into its graded cohomology to express cells as shifted simple tuples; this is not a
functorial global splitting of the resolution. Keep the simple tuple as a tensor
functor to retain the collar action. Perfect closure and finite skeleta followed by
filtered colimit give the claimed cell closure. Composition adds bounds because
tensor products of pure labels have finite simple filtrations without shifts.
`AnnularTheory.prop_7_3` supplies only pure Hom nonnegativity, finite degree-zero rank,
and orthogonality. It does NOT supply these blocks, retractions, or tensor filtrations.
Thus Lemma 9.1 in full cannot be derived from that field alone (5762–5795).

For Proposition 9.2 first insert an endofunctor `M`. Co-Yoneda gives
`H_M(y,x)=hom_P(x,iM j^R y)`, which is continuous in `M` by compactness of `x`.
Adjunction moves collar actions across this Hom and reverses product order on
mates, yielding a coherently balanced presheaf. For `iM j^R=gk^R` with `g(1)=x_0`,
`k(1)=y_0` compact, co-Yoneda over the regular collar category identifies that
presheaf with the REPRESENTABLE at `(y_0,x_0)` in the balanced category, not merely
with its evaluation at one test pair (5817–5827).

In `if d^n rj^R` insert block retractions. The endpoints are `ifu` and
`vrj^R=(jf v^L)^R`, whose unit images are pure. Resolve all `n` internal entries
by Lemma 9.1; their shifts sum to at least `n`. Absorb their tuple factors in the
left endpoint. Subtracting the skeletal shift `n` leaves nonnegative representable
cells. The construction BEFORE evaluation keeps all endomorphism actions
(5830–5839). `Handles.CounitResolution` records its tested consequence for a specified sewing
module, and `.bound` proves relative nonnegativity from that consequence. Upstream
`Paper/Page.lean` now has the more detailed `CellResolution` with named test labels,
nonnegative shifts, injections on tested cell cohomology, and a tested double
filtration. Its applications `resK` and `resCone` retain this structure for the page
estimate; this change supersedes the old unrelated `PolygonData.sewingLayer` field.
The geometric enriched coend and its representable-cell construction remain obligations.

## 9. Cable space, Proposition 9.3 (5840–6010)

Cutting the mapping torus and applying F's self-gluing formula gives
`R_cab=Tr_D(T)`. The ordinary trace bar uses planar generators and retracts;
Proposition 7.2 gives `h<=0` for every Hom including the transported final Hom,
and `[n]` lowers `h` by `n`. Extensions and realization retain this upper bound.
**Obligation:** the trace and the self-gluing formula with these generators are not
constructed. The `h` bound is distinct from a delta bound and not inferred from it.

For the exchanged cuff pair, contract the coend variable in
`hom(u,phi_0 v) tensor hom(v,phi_1 u)` to get the return trace
`hom(u,phi_0 phi_1 u)`. The specified framing rotations identify its return and the
fixed cuff trace with annular traces, giving `Tr_L(Phi)=E tensor E`, with geometric
boundary placement multiplication (5868–5880). Framing compatibility is part of this
identification, not a consequence of ungraded cyclicity.

Cyclicity moves a cut using the SAME double coend
`hom(x,Hy) tensor hom(y,Gx)`. Its two contractions are co-Yoneda. For a scalar
pair `u:b->c,v:c->Phi b`, tensor the arrows using linearity comparisons. One
contraction uses `vu`, the other `Phi(u)v`; naturality and Fubini identify every
string of scalar actions and its units. This proves a module comparison, rather than
just an isomorphism of scalar complexes. Transport may act by a graded automorphism
of the jet ring; restriction along an automorphism permutes all connective tests and
therefore preserves relative bounds (5885–5916).

Applying the twisted trace to the counit resolution and cyclically moving the cut
produces `Tr_U(d^n rTf)[n]`. Insert block retractions also at the trace variable;
cyclically move that retraction to reduce to `Tr_L(Phi(-) tensor W)`. Lemma 9.1
contributes at least `n` before the shift. The interchange of suspension-interval and
collar-depth placements identifies these with Homs to parallel labels on the two
torus bands, including their exterior scalar actions (5917–5938).

On a band, use Proposition 8.1 to regard these scalar-degree-zero labels as classical
inputs. Their constant-torus weights and positive unipotent filtrations reduce the
one-loop graph calculation to Theorem 8.5(1). Thus these Homs have bound zero over
each leg jet ring; successive tests over the two rings and flat joint ordinary
localization give bound zero over `J_legs`. This successive-test assertion uses the
central commuting actions, not a general tensor product of connective complexes.
Exhaustive tested filtrations transfer it to `R_cab` (5961–5974).

The placement/composition comparison (5939–5960) deliberately assumes connectivity
of the algebra `B_0` before using truncation. Yoneda makes the exterior action an
associative map `J->B_0^op`; graded interchange identifies its cohomological action
with precomposition. Flat discrete jet inputs and connectivity make the relevant
mapping spaces discrete, so equality on degree zero identifies coherent actions.
This is first applied to the bands, then to the cable only AFTER its exterior
placement estimate proves connectivity. There is no circular appeal to cable
connectivity if this order is followed. Neither a pointwise action on cohomology nor
an arbitrary closed element called the unit supplies this coherent comparison.

For the unit cofiber, place the source in length zero. Only diagonal blocks contribute
to `Tr_U(rTf)`. The all-even block is the regular collar module and its map is
`Phi -> r_0 f_0 Phi`; Lemma 9.1 makes this trace cofiber bound one. Identify the
actual geometric vacuum via the two contractions and the adjunction triangle
identity (5979–5992). At length zero the scalar unit factors
`J_legs -> E_legs -> Tr_L(r_0 Tf_0) -> Tr_U(rTf)`.
The first cofiber has bound one by adjoining annular factors successively, the middle
one has bound one, but the other diagonal blocks in the last have only bound zero.
Finite extensions therefore give bound ZERO for the length-zero unit cofiber,
without a justification for bound one (5993–6002).

At positive lengths its layers agree with the shifted target layers already estimated.
Tensor the filtered cone with an arbitrary connective test: length zero and every
layer have bound zero, hence the skeleta and colimit do. Testing the target against
the regular module proves its connectivity; now the coherent action comparison
applies to the cable and preserves its geometric unit (6003–6010).
`CableResolution.bounds` proves the filtration implication on the specified target
and specified unit cone; constructing its fields still requires ALL these comparisons.
`PolygonData.prop_9_3` now invokes that theorem instead of assuming its conclusion.

## 10. Remaining obligations and statements that need care

* **4971–5025, 5026–5033:** no coherent realization or projection formula in the
  current interface. In particular the annular defect is not tied to the Hom comparison.
* **5048–5069:** nontrivial rational cohomology, a hypercohomology spectral sequence,
  and weight positivity remain unconstructed. The injection at 5050–5051 does
  check out after accounting for the zero higher-filtration pieces in total degree three.
* **5155–5249, 5375–5387:** action-preserving double filtrations, flat finite-stage
  graph terms and compatible passage to the colimit ring remain assumptions.
* **5458–5475:** the E₂ jet map, intermediate `C`, étale charts, and punctured-torus
  bounds are additional clauses, not consequences of an unspecified strict `J->E`
  map. The induced degree-zero identification DOES follow from strictness by regular
  testing and the cone sequence, but its coherent algebraic realization is not typed.
* **5587–5644, 5645–5716:** local-system chain identification, duality, fiberwise jet
  density, locally split invariant vanishing, geometric shear action, and its reversal
  sign remain obligations. Full-boundary strictness without first-jet inversion was
  neither proved nor asserted here.
* **5734–5795:** block retractions and their comparison cofibers are missing from
  the present Proposition 7.3 interface. Its degree-zero rank formula cannot alone
  establish Lemma 9.1.
* **5840–6010:** trace/cyclic comparisons with framings, both boundary actions and the
  geometric unit remain unconstructed. Unit-cofiber bound zero must not be upgraded
  to one. Existing skeleton fields did not include the separate `h<=0` claim.

No inference here substitutes nonnegative underlying cohomology for a relative bound.
Completing the geometric inputs, rather than adding more names for their conclusions,
is the remaining obstacle to an unconditional formal proof of these sections.
