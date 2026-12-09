# The reflected meridian, rational rotation cycles and marked C9 comparisons

## 1. Which band is closed (PI-n05l, X 4685–4698)

At X 4471–4481 the input is a single product-framed radial strand. In Figure 6
the other component is a parallel longitude. At X 4685–4692 one routes the
two feet of the straight strand to one face and composes with the **reflection
of this same arrow**. Use the meridional plane through the two feet. Bend the
ends in disjoint rectangles in that plane, leaving the angular pushoff constant.
The routed strand is the bottom and two ends of a rectangle with rounded
corners. Reflection supplies its other half. Their union bounds the doubled
meridional disk. The disk is disjoint from the input longitude because both
halves of the bend are placed on the side opposite that input. Interchanging
top and bottom reverses the depth order everywhere.

This chooses the routing allowed in X before taking the adjoint. It gives a
boundary-parallel cap **relative to the feet**: the half disk between the cap
and its face chord is an explicit bigon with interior disjoint from the tangle.
Product rounding, or straightening that bigon to the reference cap, uses the
same foot collars in both diagrams. In particular the first normal is the
constant angular direction on both halves. For a displaced angular embedding
write its meridional disk as the graph of a smooth function $a(x,z)$ which
is zero on the foot collars and outside the interior domain. The smooth isotopy
$s\mapsto s-t a(x,z)$ (angular addition modulo one) straightens the disk.
It fixes the foot collars pointwise and takes ribbon offset $u$ to precisely
the same offset $u$ at every time. Its inverse adds $t a(x,z)$.
The reference rectangle has $a=0$. These assertions use the displayed disk.
An arbitrary sector arc need not carry such a disk.
[Lean isotopy and Fox 3-coloring calculation](../../ExoticS4/Lib/Annular/ReflectedMeridian.lean)

### Both smoothings, including the grading and red correction

In rescaled angular, radial and height coordinates $(s,x,z)$, draw the oval
as $s=0, x^2+z^2=1$, with the parallel wire $(s,0,c)$, $|c|>1$.
The oval can retain short vertical intervals at its two radial extremes for
strictly product collars. Rounding there changes neither crossing. Use the
view $(s+\epsilon z,x)$ with small positive $\epsilon$. The meridional
disk projects injectively. The only intersections with the wire have $x=0$,
$z=\pm1$, and wire coordinate $s=\epsilon(\pm1-c)$. The radial
tangent of the oval has opposite signs there. The wire passes over both
sites or under both sites. Thus the local diagram is the split-hoop
Reidemeister-II pair with the **original placement crossing** on the
unreflected half. This argument changes the view of the physical feet.
Their spatial positions and framings stay fixed.

The angular pushoff frames the boundary of the meridional disk with zero
twist. In this view it is homotopic as a normal field to the viewing direction:
the latter has a nonzero angular component, and one can choose its sign and
interpolate while keeping that component nonzero. Along the straight wire
the frame change is constant. Equivalently one may draw the entire pair
with its blackboard framing and restore the product frames at the two ends
of the crossing box by inverse constant rotations. The exterior strand has
zero framing change. Both original crossings involve different components
and have opposite signs, hence their weighted writhe contributions cancel.

Now use the **mixed disk** at the chosen crossing. Both smoothings attach
the strand to the hoop. The two possible pairings run round the hoop in
opposite directions, so the remaining crossing is a curl. The small lobe
on either side bounds the corresponding half of the projected oval, with
empty interior in the diagram. The curl reduction is relative to the
exterior of the box after sewing the feet. The sign bookkeeping is exactly
F 3757–3769: using braid directions at the chosen site, the earlier term
has a positive curl and the later term a negative curl, on either side.
The centered smoothing and curl shifts in $(h,q)$ (verified in doubled integer
coordinates in `ReflectedMeridian.doubledClosedShift_values`) are

| term | resolution | remaining curl | sum | with closing shift |
| --- | --- | --- | --- | --- |
| earlier, quotient $L$ | $(-1/2,1/2)$ | $(1/2,-3/2)$ | $(0,-1)$ | $(0,0)$ |
| later, subobject $H$ | $(1/2,-1/2)$ | $(-1/2,3/2)$ | $(0,1)$ | $(0,2)$ |

F 2237–2244 permits **relative** writhe differences with the same exterior.
No self-linking of an absolute degree-one cycle is required. The whole
calculation is in a ball containing the doubled bend and a short segment
of longitude. The signed boundary of this ball has the two blue ends of
the original oriented wire. The non-Seifert resolution has its two vertices
and red edge in the crossing disk. Use the one-strand mixed matching move
there and along the lobe (F 2245–2259, 2377–2382), leaving the blue exterior
untouched. Alternatively, orient the bare radial arc outwards first, as in
X 4512–4516. Its blue class is $n$. The red class is uniquely
$(1-n)/2$ (`ReflectedMeridian.red_longitude`). On the inverse traversal this
is one positive red longitude. The compensating parallel on reversing the blue
wire absorbs that longitude. In a subdivision into disk intervals the paired
trivalent adapters cancel at each common end; the surviving correction is the
local writhe already in the table. The global null-mod-two hypothesis of
F 2371–2375 would fail on the degree-one wire. It is the **local** mixed moves
that apply here.

Consequently the paper's specified product routing gives $jL=V$ and
$jH=V\langle2,2\rangle$ at the object level, with $(\delta,q)=(h+q,q)$.
Inserting a trefoil in a ball on the cap would preserve the sector and the
outside angular test. One exact example replaces a short trivial arc by the
long knot obtained by cutting the closure of the two-braid $\sigma_1^3$.
Close with the same trivial exterior. The resulting trefoil admits 9 Fox
3-colorings (`ReflectedMeridian.trefoil_3coloring_card`, determinant 3),
whereas the unmodified 0-crossing unknot admits only 3 constant colorings
(determinant 1), and local Reidemeister moves I, II, III preserve the
3-coloring count (`fox3_reidemeister1`–`3`). This modification is impossible
for the reflected product cap relative to its feet. It formally certifies the
gap in the sentence at X 4696–4698, and supplies no obstruction to either
actual smoothing. An isomorphism of objects does not specify the scalar of a
movie or its naturality in a parallel input.

## 2. Common placement and flag square (X 4650–4676, 4703–4708)

Reflection identifies the two objects of the crossing triangle after
closure. For the arrow on the twisted pushforward one still needs the
left realization square on finite tests, with its value on the *chosen
universal quotient*. A scalar change of the identification of the quotient
line preserves both object calculations and changes this arrow. On the
projective atlas, a quotient $l:V_A\to Q$ evaluates the section of $v$ as
$l(v)$. For $g\in GL_2(A)$ the transported quotient is $l g^{-1}$, which
evaluates $gv$ as $l(v)$. This proves pointwise equivariance of the quotient
evaluation over each test algebra, also when the target line changes frame.
The atlas identification on global sections is independent of the wire basis.
[Quotient section and its evaluation](../../ExoticS4/Lib/Annular/FlagQuotientAtlas.lean)
The identification with the crossing quotient movie is still required.
The signed disk hypothesis in C9 supplies one marked gluing theory. Its
restriction supplies neither an annular reconstruction functor nor this
comparison of natural transformations.

## 3. Unconditional rational rotation cycles and degree-two character vanishing (X 4342–4353, 4923–4929)

Write $G=N\rtimes T$, with $N=\mathrm{PGL}_2[[u]]$ the arc group and
$T=\mathbb{G}_m$ loop rotation. In right-translation coordinates use
$(t,n)\mapsto \mathrm{inr}(t)\,\mathrm{inl}(n)$, with inverse
$g\mapsto(g_T, g_T^{-1}\cdot g_N)$. By Yoneda on `CommAlgCat k`, for every
presentation `B : GradedArcCoordinates k` this induces a $k$-algebra
isomorphism `B.rightCoordEquiv : B.coordinate ≃ₐ[k] k[T] ⊗ k[N]`
intertwining the restricted comultiplication $(\mathrm{id}\otimes \mathrm{restrict})\circ\Delta_B$
with $\mathrm{id}_{k[T]}\otimes\Delta_N$.

This proves both descent ingredients **unconditionally in Lean**:
1. `B.forgetGradingCofreeIso` identifies the restriction of the cofree
   $B$-comodule on $U$ with the cofree $N$-comodule on $U\otimes k[T]$, so
   `B.forgetGrading_preserves_injective` shows restriction preserves all
   injectives.
2. On any $N$-fixed vector $x$ in a rational $B$-comodule $V$,
   `B.coact_eq_rotationPullback_of_fixed` shows $\rho_B(x)$ factors through
   $B.\mathrm{rotationPullback}\circ B.\mathrm{torusRestrict}$, and flatness of
   $k[T]$ lifts it to a rational $T$-comodule structure on $V^N$ whose
   inflation embeds $B$-equivariantly into $V$ (`B.fixedFactors`).

Passing to a bounded-below graded injective resolution of `D.defect`, whose
restriction is K-injective, therefore proves `DefectRealization.hasRotationCycles`
**unconditionally in every degree $n\in\mathbb{Z}$**. Consequently, `HasRotationCycles 2`
is completely discharged from `AnnularComparisonPlacement.exists_comparison` and
from the `sorry` in `exists_annularComparison`.
[Semidirect coordinates](../../ExoticS4/Lib/Annular/GradedArcSemidirect.lean) ·
[Unconditional rotation cycles](../../ExoticS4/Lib/Annular/RotationResolution.lean)

For the vanishing of `Hom(D.L.obj (vacuumLift 2 q), 1)`, a shorter sufficient
input is a homogeneous morphism from the empty core to the realized character
representer in bidegree $(2-2q,2q)$ and a right inverse in total cohomology
(`splitCharacterEmbedding`, `exists_comparison_of_splits`). Constructing these
morphisms requires compatibility of realization with the grading and
translation. The alternative using the radial foam adjunction still needs both
outer Hom injections from the same placement. One tempting choice fails already
at $q=1$: on the full one-arc endomorphism complex the dot spans bidegree
$(h,q)=(0,2)$ by the signed disk rank formula, while this bidegree has zero
target in `End(1)` by the zero-foot comparison. There is no injection of the
former into the latter (`no_oneArc_end_embedding`). A projected summand or a
direct comparison on the realized character avoids this obstruction.
[One-arc obstruction and reduced C9 constructor](../../ExoticS4/Paper/AnnularComparisonAssembly.lean) ·
[Split character injection](../../ExoticS4/Lib/Annular/RadialVacuumCharts.lean)

## 4. Signed saddles and the marked dot coefficient (X 4454–4467, 4721–4745)

A dg matching functor into the signed disk which lands on its specified webs
sends the two restorative saddles to closed degree-one disk arrows. Its
composition law gives the two products in their actual orders. A
quasi-isomorphism on each diagonal Hom covers the degree-two classes. This
proves the all-arity bound (`bound_of_matching_functor`) without requiring
off-diagonal quasi-isomorphisms or an identification of cyclic bar complexes.
To use the physical signed marking, its rounded saddle movies still have to
realize that functor on these generators.
[Placed saddle bound](../../ExoticS4/Paper/SignedCocenterSaddles.lean)

On a finite test in degree two, taking the adjoint of a specified annular
arrow, projecting to the unit cofiber, and taking bottom cohomology defines
`DefectRealization.markedCoefficient`. Exactness identifies its kernel with
the image of maps to the classical unit (`markedCoefficient_zero_iff`). The
resulting rational arrow restricts to the actual rotation-weight-one kernels
(`map_weightOne`, `markedWeightOne`). For a split two-strand test with simple
adjoint and vanishing empty summand, a marked horizontal disk cut
(`SeamVolume.DiskCut`) whose ordinary labelled value is detected by a linear
functional killing classical units produces the monic adjoint inclusion for the
actual signed cylinder (`mono_of_disk_reading`). Combining this with diagonal
matching functors on the balanced powers gives the full adjoint isomorphism
without requiring a Hochschild-level quasi-isomorphism
(`adjoint_iso_of_matching_functors`). The outstanding geometric inputs are the
exterior placement and evaluation of the rounded dot and the realization of the
matching functors on generators.
[Marked edge map and exhaustion](../../ExoticS4/Paper/MarkedDotCoefficient.lean)
