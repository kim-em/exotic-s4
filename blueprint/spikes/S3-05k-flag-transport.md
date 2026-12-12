# S3-05k. The flag, the rotation weights and the empty cut

C9 still has one existence step. On a common signed annular placement the
zero-foot calibration follows from excision. The remaining vacuum input is the
vanishing of Hom from the realized degree-two rotation-character lifts to the
annular unit (`CharacterLiftsVanish 2`, X 4923–4929). No choice of scalar or
basis for the annular identity enters the constructor. `CharacterLiftsVanish 2`
can be supplied directly, from bigraded shift isomorphisms, or from radial
foam comparison maps.
[Assembly](../../ExoticS4/Paper/AnnularComparisonAssembly.lean) ·
[C9](../../ExoticS4/Paper/AnnularClosure.lean)

## Flag transport and once-winding closure

X 4685–4695 uses the reflected band on the side opposite the input. The reduced
disk adjunction of #814 computes its unit as the undotted cup with the closing
shift and its delooping as the first inclusion. The incoming-to-outgoing
change of foot is also determined. Transporting the mixed counit through an
enhanced square of left realizations gives the actual closed subdivision
cylinder of #1074 on parallel coefficients.
[Marked birth](../../ExoticS4/Lib/Annular/RadialBirthTest.lean) ·
[Transported foot slide](../../ExoticS4/Lib/Annular/FlagFootTransport.lean)

At X 4696–4702, write the two closed terms of the crossing triangle as shifts
of the wire with unknown support pairs in the **parallel fiber**. At each of
the two middle bidegrees, exactness forces at least one outer term to have
that degree. Since the middle degrees are distinct, this determines the
unordered pair. In the paper's $(\delta,q)$ coordinates it is
$\{(0,0),(2,2)\}$. The quotient is nonzero before taking its mate. The mate
is therefore nonzero, and $\operatorname{Hom}(V,V\langle2,2\rangle)=0$
rules out the shifted target. Its scalar endomorphism is a unit. This orders
the pair as $jH=V\langle2,2\rangle$ and $jL=V$ for **both** sides.
[Closed crossing triangle and quotient mate](../../ExoticS4/Lib/Annular/WindingQuotient.lean)

The unknown-shift hypothesis has geometric content. A bare closed curve in
the open solid torus given by $(\alpha(s),z(s))$, with $\alpha$ a circle
homeomorphism in either orientation, admits an ambient isotopy which
takes it pointwise to $(\alpha(s),0)$. The isotopy fixes each meridional plane
outside radius $3|z(s)|$. For a ribbon in the interior product neighborhood, a
second isotopy translates each entire transverse plane. Once the meridional
boundary faces match, it transports every pushoff at its given offset and preserves
the product framing pointwise. Sector containment of the closing arc alone does
not give this presentation. In a ball inside the sector one may insert a
local trefoil into the closing subarc, preserving its ends, its longitudinal
winding, and monotonicity outside the collar. After the standard embedding
of the solid torus in the three-sphere this closes the core to a trefoil.
The remaining check is a **relative untangling of the specified reflected
band** with its two feet and normal framing. For the negative traversal the
blue dual carries the determinant red correction in signed degree one
($V^\vee\otimes\det V\cong V$). The mark must realize this correction and
its shift on the actual web. X 4584–4596 interchanges the underlying positive
and negative traversals between the placements. There is no counterexample
here to either specified smoothing.
[Bare winding isotopy](../../ExoticS4/Lib/Annular/WindingGraph.lean)

For X 4703–4708 take the left realization square
$p^*;\mathrm{radial}\simeq\mathrm{parallel};i$. Its four adjunctions give
$Rp_*\,\mathrm{radial}^{R}\simeq\mathrm{parallel}^{R}j$, naturally in
the radial target. The arrow formula tests an actual comparison by applying
the two counits. With the identity as the placed arrow it yields the unit,
and with the quotient it yields the quotient mate. The two counit comparisons
for one triangle give both direct images of its cone. On a trivializing affine
rank-two atlas, the scalar and quotient lines have sections $R$ and $V$ and
no higher cohomology. The quotient comparison takes $v$ to the homogeneous
linear section $\iota(v)/1$. This fixes the map, including the quotient
convention. To deduce (7.3) equivariantly one must still supply the realized
left square for these two placements, the source projection-formula
identifications, and the counit equalities for the **same** untwisted and
line-twisted comparison. In particular the placed universal quotient must
be the crossing quotient. A triangle after forgetting equivariance cannot
supply this equality.
[Flag atlas](../../ExoticS4/Lib/Annular/FlagQuotientAtlas.lean) ·
[Arrow transport](../../ExoticS4/Lib/Annular/WindingQuotient.lean) ·
[Cone tests](../../ExoticS4/Lib/Annular/RadialPushforwardTests.lean)

## Rotation descent and radial Hom comparisons

At X 4345–4353 and 4923–4926 the required finiteness is **per section**.
Given a restricted section represented on a cycle object inflated from a
rational rotation comodule, take the finitely supported Laurent coaction of
its value at one. Each projection defines a graded map from the actual
character line. The restriction of that line is identified with the arc
unit by the identity on the underlying field. Naturality of restriction
on single complexes carries the sum to the original derived section.
Neither a finite set of weights uniform in all sections nor an upper bound
on the complex is required.
[Rational cycle and finite lifting theorem](../../ExoticS4/Lib/Annular/RotationCycles.lean)

The unproved comparison is that every restricted *derived* section on the
given defect has such a cycle representative. One route is a bounded-below
graded injective resolution that is still acyclic for arc sections on
restriction. The arc-fixed cycles then carry the quotient torus coaction,
and inclusion of these cycles gives the required graded arrow into the
defect. For the cofree calculation use coordinates $tn$ (torus followed
by arc) so that right arc translation is on the second factor. This needs
compatibility with the actual Hopf presentation and the derived restriction.
Finite-dimensionality of individual subrepresentations does not by itself
establish the resolution comparison.

For a compact lift $k_q[-2]$, the first injection maps the $(0,0)$ Hom from
its **realized representer** to the empty core into the placed disk Hom
in $(h,q_{\rm foam})=(2-2q,2q)$. The closed foam Hom complex, after the reduced
disk mate, must embed in the same bidegree of `End(1)`.
These are independent comparisons. The disk bend and the contracted time
collar give the middle equivalence. Neither gives an identification with
the independently defined realization functor. For projected complexes the
corresponding disk mate retains both summand projectors.
[Radial Hom comparisons and projected mate](../../ExoticS4/Lib/Annular/RadialVacuumCharts.lean)

## The marked scalar and the weight-one coefficient

X 4342–4343 and 4923–4924 require the full empty trace. The C3 vacuum
comparison is quasi-fully faithful on **all Homs of the chosen small
zero-endpoint disk**. The target is the reduced empty foam, spanned by its
identity in bidegree $(0,0)$. Thus off-quantum-zero cohomology vanishes in
each Hom. Quotienting by identities, suspending bar letters, tensoring over
the field and summing over cyclic words preserve this support. Successively
eliminating the top occupied length of a cycle proves the same statement
on the full trace. Excision transfers it to the empty core. The annular
bounds $h\leq0$ and $h+q\geq0$ then force $(h,q)=(0,0)$, where the rank is
one. The identity acts as identity on that nonzero space. This proves the
canonical scalar quasi-isomorphism, normalized at one. On the cut, projecting the supplied
collar cycle to $(0,0)$ gives a scalar map in its original cohomology
class and closes to the literal core identity. Applying this proof
to a different perfect presentation would require its own support or
Morita comparison. For example, the endomorphisms of a direct sum of two
empty matchings have rank four. Such a full perfect hull cannot map
quasi-fully-faithfully to the single empty-foam object of rank one.
[Quantum support](../../ExoticS4/Lib/Strict/TraceQuantumSupport.lean) ·
[Signed vacuum](../../ExoticS4/Paper/EmptyCutSupport.lean) ·
[Marked scalar](../../ExoticS4/Paper/AnnularComparisonAssembly.lean)

On the signed disk, the chain action from #1072 on a cycle representing the
ordered labels of a rounded movie recovers the specified open disk class
under the inverse marked bend. To apply the all-arity cocenter computation
one must still present the two restorative saddle composites by these same
rounded balls, with their signs, and cover the diagonal degree-two classes
in that disk. On the rational side, a nonzero two-strand dot in
$\operatorname{Hom}(V\otimes V^\vee,M)$ restricts to a monomorphism
$\mathrm{Ad}\to M$ when the empty test vanishes and the adjoint is simple.
The splitting recovers the original dot exactly. What remains is the
geometric identification of **that** dot in the weight-one piece
$M=H^2_\delta(D_+)_1$, the based-arc descent, the calibration of the
boundary at its upper root, and the balanced power comparisons for
exhaustion. X 4399–4405 identifies first-jet functions. X 4721–4745
detects a boundary from a line. Neither alone constructs these coefficient
comparisons.
[Signed exterior and adjoint component](../../ExoticS4/Paper/MarkedDiskWeightOne.lean) ·
[Signed saddle test](../../ExoticS4/Paper/SignedCocenterSaddles.lean) ·
[Power tests](../../ExoticS4/Paper/AnnularCocenterComparison.lean)
