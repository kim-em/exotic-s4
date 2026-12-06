VERDICT: REPAIRED for the marked sphere disk birth; partial for independently rounded three-cap fillings. See [the marked calculation](#moving-the-disk-birth-from-one-bank-to-the-other).

# GM.6b: the common surface before pairwise pasting

This check concerns F lines 601–605 and 700–713, especially the last two sentences at 711–713. R14 establishes a useful one-ball crossing, with a boundary cup, but explicitly leaves corner pasting open. No choice of marking or algebraic associator is used below.

Take coordinates `(u,v)` in R² × R², with the common surface `v=0`. The three caps occupy three closed sectors in the normal `v` plane, with disjoint interiors and adjacent radial faces. A normally framed filling transverse to the common surface has defining map `f` such that `D(f,v)` is invertible at the intersection. The inverse function theorem applied to `C=(f,v)` therefore gives a *single* smooth coordinate chart for all three caps. In that chart the sheet is `u=0`, its complete ordered normal germ is the first coordinate, and every sector, face, and refinement is still specified by the second coordinate. This retains the differential, not just the sheet's support.

A worked family is `f_s(u,v)=u-g(s,v)`, for any smooth `g`. Its inverse coordinates are `(a,v) ↦ (a+g(s,v),v)`. Choose, for example, `g(s,v)=(s*v₀*v₁, s*v₀²)` near the origin, with a smooth cutoff outside a larger chart. The intersection point stays at `(0,0)`; the sheet can curve in every sector. Both bracketings paste the restrictions of **this same** defining map on the union of the three sectors. They give exactly the same carrier and germ, also on the common face and on further sector subdivisions. Flattening the sheet commutes with restriction to every normal-sector set. These identities do not introduce any boundary cup or interchange sign; the categorical balance of F 669–690 remains a separate calculation. In particular, replacing a geometrically constructed collar by an assumed associative multiplication would not prove this check.

For a parameter-dependent cut, let `K` be a compact reference carrier, `h(s,x)` its height and `A(s,x)` the joint framing/height differential in fixed tangent coordinates. At a regular cut `a`, every `x` satisfies either `h(s,x) ≠ a` or `A(s,x)` is surjective. This is open in `(s,a,x)` by continuity and openness of surjectivity in finite dimensions. The tube lemma makes it uniform on `K`; hence a cut regular at one parameter stays regular on a parameter neighborhood, and even on a small interval of cut levels. Ball avoidance has the same proof on each compact closed input ball. Finitely many cuts/balls can be imposed together. If the chosen cut functions agree with a fixed function on a protected collar, keeping the **same functions** in these neighborhoods retains that equality exactly. Compact parameter sets then admit finitely many such neighborhoods, *provided an admissible relative cut exists at every parameter*.

This proviso is essential. Sard for constant levels does not construct cut graphs fixed on a boundary collar, simultaneous normal charts for an entire hierarchy, or collars on the resulting cut fillings. R14 supplies such a graph explicitly on its test filling; GM.5b clears balls at one parameter. Neither gives the missing general construction. Similarly, a common-surface transverse chart does not itself show that arbitrary corner-rounding choices are related by a framing-preserving isotopy relative to all protected collars. These are the first remaining global obligations. No contradiction in F was found; F 700 and 711 compress these geometric constructions into prose.

The Lean implementation must distinguish the proved local chart and compact-stability leaves from these remaining obligations. Global GM.6b must stay partial until the actual collared fillings, substitution and bend comparisons are assembled.

## Kernel-checked leaves and remaining construction

[CommonSurface](../../ExoticS4/Lib/Movie/CommonSurface.lean) constructs the rank-four
chart, its parameter version, exact inverse framing/sector equations and finite
compact intersection. Its three-sector equality concerns the restrictions of one
actual local sheet with the same defining map; it does not assume or prove
associativity of arbitrary rounded fillings.
[CommonSurfaceModel](../../ExoticS4/Lib/Movie/CommonSurfaceModel.lean) constructs the
explicit jointly smooth curved-sheet shear and inverse above, preserving every
normal sector and every zero-displacement fibre.
[ParametricCuts](../../ExoticS4/Lib/Movie/ParametricCuts.lean) proves the tube-lemma,
regularity and ball-avoidance openness and conditional finite-cover results.
[SmoothCutFamilies](../../ExoticS4/Lib/Movie/SmoothCutFamilies.lean) supplies the actual
spatial differential and a smooth bump-supported family fixed on the protected
collar. [SubstitutionCuts](../../ExoticS4/Lib/Movie/SubstitutionCuts.lean) applies to
actual `Filling.IsSubst`: it preserves the carrier and full germ at any disjoint cut
and proves clearance of every resulting input ball for unit-ball substitution.

All these leaves are proved without `sorry`. The remaining construction requires
admissible relative cut graphs for arbitrary moving fillings; compatible product
collars on the resulting pieces; orientation-compatible template charts; and a
framing-preserving comparison of actual reflected, bent and rounded pastes relative
to the exterior and label collars. Those results are not supplied as fields of a new
certificate. No inhabitant of a global pasting contract is asserted. This is a
partial advance on GM.6b, with no identified error in F 601–605 or 700–713.

A further checked leaf, [RelativeCutExistence](../../ExoticS4/Lib/Movie/RelativeCutExistence.lean),
uses Tau Ceti's prepared relative transversality theorem rather than parallel-level
Sard. For a nonnegative smooth ambient cutoff, it gives dense scalar parameters
making the perturbed height's zero level regular on the continued sheet. The old cut
must already be regular where the cutoff is zero. Intersecting these good parameters
with the compact-avoidance open neighborhood of zero gives an arbitrarily small
perturbation missing an entire prescribed compact ambient region, not just its
intersection with the sheet. The height is exactly unchanged on the cutoff-zero
collar. This verifies scalar relative-cut function selection under the stated
admissibility hypotheses. It still does not construct an ambient graph chart for
every cut, hierarchy-compatible collar data, or a family clearing balls that
initially cross the fixed cut.

[SubstitutionTransport](../../ExoticS4/Lib/Movie/SubstitutionTransport.lean) now closes
the simultaneous-transport step: for every existing actual unit-ball substitution,
one constructed ambient diffeotopy transports **both** ambient fillings so that all
original and resulting input balls miss the regular ambient cut. The inserted ball
filling and dependent labels are unchanged, the actual substitution relation is
preserved, both fillings are isotopic to their originals, and their full framed
germs at the cut agree. The construction reuses finite supported ball-clearing
motions, not a new motion-existence hypothesis. It does not assert sheet
transversality after that motion or construct collars/roundings.

## Three-cap check with overlapping collar extensions

Use one ambient four-manifold after identifying the collars. Extend each cap's
sheet through an open collar of its faces, including a neighborhood of the common
surface. On the three-way overlap the three continuations must have the same
zero set outside the input balls and the same ordered defining function. In the
coordinates above they are all given by `u=0` and the defining function is `u`.
On an open two-way overlap the same calculation uses the common face collar.

To paste two extensions, take the union of the carriers in their domains and read
the first defining function on its domain and the second on the rest. On the
overlap either reading gives the same function on a neighborhood, so this
piecewise formula is smooth near the union and keeps the rank-two differential.
At a point of the common surface both intermediate pastes are defined on an open
neighborhood of the point, and either final bracketing reads that same function.
A closed input ball belongs to one cap and is wholly inside its extension
domain. The original ball chart, link and dependent label are carried along as
one entry. The two nested sums of entries are related by sum reassociation.

VERDICT: PASS for actual three-cap assembly in a common ambient manifold from
compatible open collar extensions, including labeled balls. Construction of those
extensions from arbitrary cut fillings and comparison of different roundings at
F 709–713 still require separate proofs. Agreement of the defining functions on
the actual open overlaps is essential to this piecewise construction.

[CollaredPasting](../../ExoticS4/Lib/Movie/CollaredPasting.lean) constructs both
bracketings as actual `Filling`s. It derives global framedness and the radial input
collars from the open continuation data, and obtains the stationary isotopy by
matching the dependent links and labels across arbitrary enumerations of the
original balls.

## Actual transverse fibers and compact cut bands

[ActualCutBands](../../ExoticS4/Lib/Movie/ActualCutBands.lean) applies Sard on the
continued sheet and identifies its rank condition with the joint differential of
the original framing and the normal map. The ambient compactness and finite
closed ball charts of an actual closed filling supply compactness. One ambient
motion clears every labeled ball at a regular reference fiber. Nearby parallel
fibers can then be chosen transverse to the sheet, with an entire closed
neighborhood of regular values disjoint from all balls. In codimension two the
resulting common-surface intersection is finite. In codimension one the saturated
band gives ambient and intrinsic regular product flows.

The cutoff-relative cut theorem uses the recentered reference level to obtain
regularity on the protected region and initial clearance. This changes the
reference level before keeping the chosen protected collar fixed. The result
does not move a prescribed singular protected cut or compare the two flows
by a single ambient collar preserving the framing function.

## A global framed cut collar and its reflection

[CutCollarField](../../ExoticS4/Lib/Movie/CutCollarField.lean) constructs a smooth
ambient vector field whose height derivative is minus one near the entire cut.
Near the transverse cut sheet the derivative of the original framing function
along that same field vanishes. The joint regular chart supplies the latter
field locally. Convex patching combines it with scalar height fields off the sheet.

[FramedCutCollar](../../ExoticS4/Lib/Movie/FramedCutCollar.lean) flows to the cut
and uses the compatible retraction to construct smooth coordinates on one open
neighborhood of the whole compact cut. Their target contains a product of the
cut and one interval of uniform positive width. The coordinates preserve
the actual height and read the complete framing at the collar base near the
cut sheet. Negating the product height gives a smooth ambient reflection that
fixes the cut and preserves the complete framing and the carrier near the cut
sheet away from input holes. F 580 and 692–713 also use marked reflection, bends
and rounding. Those comparisons require additional constructions.

## Graph bends and rounded graph profiles

[LocalGraphPasting](../../ExoticS4/Lib/Movie/LocalGraphPasting.lean) constructs
a framed chart from the full-rank map that reads the defining function and
two normal coordinates. The chart can lie entirely in a specified open
region disjoint from the labeled balls. Within common product coordinates,
two independently given smooth defining equations through a point are read
as graphs on the same open neighborhood when both are transverse to the
chosen vertical direction. The inverse function theorem retains the base,
which includes the framing coordinates. The joint transversality hypotheses
also supply a vertical direction tangent to the framing kernel with both
cut derivatives nonzero at the shared point.

For a compact region of disagreement in the base, the same bump function
extends both local profiles to the model space. The vertical comparison
restricts to the open chart and extends to the actual filling, fixing its
exterior and all closed input charts. It preserves the sides over the compact
region, the full surface data and the dependent labels. A local chart
suffices, so the framed defining coordinates need only read the actual
framing in its range. For such a comparison the variable-frame ball atlas
of T4b gives a finite path between every pair of supplied endpoint
readings and equality of evaluations invariant under the global templates.
This uses the existing atlas contract. Comparing different cut choices
over overlaps and reducing arbitrary independently rounded gluings to a
finite sequence of common graph comparisons remain open.

[GraphRounding](../../ExoticS4/Lib/Movie/GraphRounding.lean) constructs an ambient
isotopy between any two smooth graph profiles which agree outside a compact
base and have their compact track inside a chosen open region. It fixes the
base variables and the exterior of that region. Each vertical fiber retains
its order, so both sides of the cut follow the interpolated profile. Introducing
an intermediate graph gives the same two final side tests. An explicit smooth
rounding of the two-ray corner agrees with the rays off the rounding interval
and admits compactly supported comparison between any two positive widths.

[GraphPasting](../../ExoticS4/Lib/Movie/GraphPasting.lean) extends the motion
along an open framed chart of an actual filling. This transports both sides
while preserving the original carrier and defining map, the cleared input
balls and their dependent labels. Motions with disjoint supports commute in
the actual filling type. Arbitrary corner roundings and ordinary band bends
still need an adapter to these local graph models and to marked evaluation.


## Prescribed levels in a compact parameter family

[PrescribedCutFamilies](../../ExoticS4/Lib/Movie/PrescribedCutFamilies.lean)
keeps the original regular ambient level `a` and uses height functions
`height + u * cutoff`. These functions agree with the original height on
the protected cutoff-zero set. For each parameter the relative
transversality theorem chooses an arbitrarily small `u` after checking
regularity on that set. Ambient regularity and avoidance of the already
cleared closed balls both persist for sufficiently small `u`.
Spatial regularity of a height family is equivalent to surjectivity of the
derivative of the joint map retaining the parameter. Applying compactness to
the reference carrier and the input region then makes each choice valid over
an open parameter neighborhood. Compactness of the parameter set gives a
finite cover using those same height functions.

[ProtectedCutClearing](../../ExoticS4/Lib/Movie/ProtectedCutClearing.lean)
first moves the input balls of an actual filling away from the prescribed
level. All source discs lie in a specified open set whose closure misses the
protected collar, so the motion preserves the original framing and carrier
near the collar. Relative transversality on the continued moved sheet keeps
the original level there. This gives local pointwise choices with the moving
balls, and the finite cover theorem applies to already cleared families.
[HeightProductGerm](../../ExoticS4/Lib/Movie/HeightProductGerm.lean) supplies
the regularity at the retained contacts. In the open product chart the
height is the vertical coordinate, and both the carrier and the entire
ordered defining map are pulled back from the spatial slice. In particular,
the equation includes off-sheet points, as required by T8. Along the vertical
line through a contact the framing is constant and the derivative of height
is one. The actual framing submersion then gives joint surjectivity. In a
smooth embedded family the same curve lifts to the source and yields
spatial regularity at each protected point. The ambient framed cut collar
gives this full germ at cut-sheet points away from the closed holes. Both
prescribed-level selectors have versions taking these product germs.

Comparing the marked representatives from different local clearings and
cut functions on overlaps remains open. When the same protected collar
appears in several readings, the spatial identification and the full
profiles must be retained together, as in T4b. Regularity of each reading
alone does not identify its boundary link or framing with another reading.

## A common regular band for an actual substitution

[SubstitutionBands](../../ExoticS4/Lib/Movie/SubstitutionBands.lean) uses ambient
Sard to choose a regular reference fiber as close as desired to a given normal
value. One ambient motion transports the original and substituted fillings,
preserving the substitution and the inserted filling. Sard on the continued
original sheet and openness of regularity then give a closed normal band of
positive width clear of the original balls. Substitution locality clears every
resulting ball and identifies the carrier and full framing germ on the band.
Equality of framing differentials transfers transversality to the resulting
sheet. This works for hypersurfaces and common surfaces and permits moving the
reference level before choosing the band.


## Compatible extensions of a hierarchy of actual cuts

[CornerPasting](../../ExoticS4/Lib/Movie/CornerPasting.lean) starts with a finite
closed cap cover cut from a single actual filling in a common ambient manifold.
Each closed input ball belongs to one cap and misses the other closed caps.
For each pair of caps, separate one cap from the part of the other outside the
chosen seam neighborhood. Intersect the resulting finitely many open
neighborhoods, excluding the other caps' closed input balls. Every extension
reads the original carrier and defining function throughout its domain. After
pasting two extensions this remains true on their union, so the construction
works through any binary hierarchy. For three caps it constructs the input
extensions for the reassociation theorem and gives both actual fillings with
their dependent tags and original ball charts. The bracketings may enumerate
the balls differently.

[CornerCollar](../../ExoticS4/Lib/Movie/CornerCollar.lean) builds a single
uniform product collar at a compact common level of a jointly regular normal
map. Near the cut sheet the joint framing and normal map has full rank.
Local lifts of normal translations preserve the framing there. Convex
patching and short ambient flows then give a smooth retraction that keeps the
complete defining function constant near the cut sheet. Its coordinates read
the actual normal map. The chart can be confined to a specified open set,
including the complement of the closed input balls. All coordinate subfaces
use this chart, and their projections compose by union of face indices. This
argument concerns the subfaces of a common normal map and the cap extensions
of a single actual cut. Comparing identifications made by independently
choosing normal charts and roundings remains a separate problem.

### Paper audit

F 700–701 uses shrinking to clear a cutting level. Centered shrinking alone
leaves a ball meeting the level whenever its center lies on the level
(every smaller concentric closed ball still contains the center).
The ball-clearing construction used here also moves the center off the cut.
F 601–605 and 709–713 leave the reduction of arbitrary bends and roundings to
compatible local models implicit. The common collars account for the
unrounded cut of a single filling. The graph construction covers profiles
in one chart, while comparison of independently rounded marked
presentations still requires a reduction to these charts.

## Admitted reading balls on the regular ball-free sheet

At a sheet point in an open set clear of the input holes, complete the two
ordered framing functions to smooth ambient coordinates by choosing a
complement to their differential. The inverse function theorem gives a
chart. Correct its orientation in the tangent plane and shrink by a
positive scalar. Throughout the resulting ball of radius two the defining
map is exactly `r • (z₁,z₃)`, and the sheet is its zero set. The movie
height is `z₂`. Thus the same chart aligns the full framing and gives a
regular graphical endpoint on the closed unit ball. Such unit-ball
interiors cover every compact part of the ball-free sheet by finitely
many members. [Lean proof](../../ExoticS4/Lib/Movie/AdaptedReadingBall.lean)

Every protected contact in one such ball lies in a product patch with
the same straight spatial profile. Its projected tangent is the first
still axis. The projection is injective on physical contacts, including
contacts in different patches. The graphical endpoint theorem and
padded recut theorem then admit both ends of a relative motion supported
in the chart whenever it fixes an open neighbourhood of the closed
collar and the exterior labels are compatible. On overlaps the two
scaled ordered normal functions agree pointwise, even off the sheet.

For F 587–601 a preassigned motion can meet the input holes or have
support larger than a single adapted chart. A finite spatial cover of its
initial sheet does not give a sequence of motions each supported in a
chart adapted to its own initial endpoint. A change of local coordinates
also changes the reading sphere and the labelled cut presentation.
Transporting these readings through the actual shell, with the prescribed
recuts, remains a separate T4b/T4c obligation.

## From a global product bend to finitely many chart comparisons

F 601–605 first uses the ordinary marking on local arrows, then identifies
their placement through slabs with the global bend. F 709–713 also uses
this identification at both stages of a three-cap gluing. Here is the
geometric reduction when the bend or rounding is given by cooriented
graphs in a common product. The product must include an open neighborhood
of the compact track in the ambient manifold. Its spatial variables
include the ordered normal coordinates of the filling, or keep the full
defining map and the carrier pulled back from a spatial slice. Use the
same spatial identification on the protected collar on every bank.

Read the two cut hypersurfaces as the graphs of smooth profiles `f` and
`g`. The two closed banks are given by `f(x) ≤ t` and `t ≤ f(x)`,
respectively, and likewise for `g`. In a product normal disk, an ordinary
cooriented smoothing of two rays that is transverse to a common vertical
direction has this form. This condition means that projection along the
vertical fibers gives one point per fiber over the rounded segment.
Shorten to the ball-free part of the collar and choose the supports
inside the region where the exterior is allowed to move. If (K) is the
compact projection of the disagreement, cover it by open base patches
whose vertical tubes contain the corresponding part of the interpolation.
Use a finite nonnegative smooth partition on (K) subordinate to those
patches.

For any initial subset (J) of the patch order use the intermediate
profile
```text
f_J = f + (sum_{j in J} ρ_j) (g - f).
```
For the step adding patch (i), the changing points have base in
(K ∩ \operatorname{tsupp}(ρ_i)). At intermediate time (u) the coefficient
of (g-f) is (\sum_{j\in J}ρ_j+uρ_i), in ([0,1]). This keeps the whole
step inside the given track over that patch, even when several patches
overlap and the two profiles cross. Run the local supported comparison
there. It keeps the base fixed and is increasing in each vertical fiber,
so it sends both closed banks and their common boundary to the new ones.
Off the patch the profiles agree and the motion is stationary. Consequently
every intermediate cut is a single actual cut with the same sheet, ordered
defining equation, and input chart germs. The last profile is exactly
(g). Composition keeps the two side tests and gives the claimed finite
reduction. The prescribed order handles overlapping patches.

For three caps cut out of one filling, first use the common normal chart
of [CornerCollar](../../ExoticS4/Lib/Movie/CornerCollar.lean) and the compatible
open extensions from [CornerPasting](../../ExoticS4/Lib/Movie/CornerPasting.lean).
Choose a reference rounding in that product. To compare each independently
chosen graphical rounding with the reference, retain the same active
vertical fibers and padded collars on the seam. Apply the finite reduction
above to the first rounded interface and then to the second interface,
with the previously retained region outside the next support. Each move
transports the two adjacent cap restrictions at once. Thus after moving each
bracketing to this shared rounded presentation the equality of the common
extension applies, with the same dependent input labels. A comparison on
the level of markings uses the supplied readings of these actual motions.
The comparison of the bank restrictions uses the actual two-bank transport
alongside the atlas comparison of the total filling.

[GraphProfileSubdivision](../../ExoticS4/Lib/Movie/GraphProfileSubdivision.lean)
checks the subdivision on a general smooth finite-dimensional base.
[GlobalGraphPasting](../../ExoticS4/Lib/Movie/GlobalGraphPasting.lean)
uses the local framed comparisons on restricted patches of a common
product over an arbitrary smooth base. It assembles the resulting motions
and identifies the actual images of both banks.

## A common lower cut fixed at the boundary

For F 698–700, suppose two graph cuts in the joining collar agree on
an open set containing the prescribed closed boundary. Their common
cut must already be transverse there. The smooth separation lemma gives
a cutoff $χ$ equal to zero near the protected set and one outside the
open collar. Write $s$ for the strict smooth lower approximation and
choose a small positive parameter $a$. The new height is
$$
q=f-χ^2(f-s+a).
$$
Where $χ<1$ the original graphs agree. Everywhere the gap from their
minimum is $χ^2(\min(f,g)-s+a)$. It is positive on the moving part and
uniformly as small as desired, including on compact labelled balls
missed by both original cuts. At $χ=0$ the differential of the correction
vanishes. The original transversality therefore supplies regularity at
every pin, and relative Sard gives a regular common cut for one positive
$a$. Both heights are fixed on a neighbourhood of the prescribed set.

The affine parameterization of either normalized strip covers exactly the
closed physical strip, even over a zero-width fiber. In a local base chart
the nonnegative width has zero derivative at any interior zero. There
the horizontal derivative reads the framing of the common end graph,
which is surjective by endpoint transversality. At positive width the
placement derivative is surjective onto the ambient collar. This gives
regularity of the pulled-back defining function across the transition
between the two regimes. On a pinned side the pulled-back carrier and
ordered defining function are constant through strip time. In a ball-free
placement the collapse, its tube and the whole integral Thom path are
also stationary. These facts supply the geometric fixed-boundary
refinement. Applying it to arbitrary marked caps still uses their cylinder
action and its compatibility with exterior labels.
[Lean proof](../../ExoticS4/Lib/Movie/FixedBoundaryCut.lean)

## Transport between independent collars

Suppose two bicollars agree pointwise on the same compact cut and read the
same actual height. Their transition on a uniformly smaller tube has the
form `(b,t) ↦ (a_t(b),t)` with `a_0 = id`. Choose a smooth real cutoff
`η(t)` equal to (t) near zero, bounded in the common tube and zero
outside its interior. At time (u) use `(b,t) ↦ (a_{u η(t)}(b),t)`, whose
inverse uses `a_{u η(t)}⁻¹`. This keeps the common cut fixed and matches
the independent collars as open germs at the final time. A chart transition
that already fixes a protected spatial point at every height fixes it
throughout the contraction. If both collars read the same spatial
profile of the original sheet and full defining map, the transition and
its contraction preserve that profile. Since the support fits in a
compact strip, the motion extends by the identity to the actual ambient
manifold. It transports the full defining function and carrier in the
new coordinates and preserves the height, hence the two banks.

[CollarTransition](../../ExoticS4/Lib/Movie/CollarTransition.lean)
checks the contraction and the ambient extension on the whole compact cut.
[MarkedPasting](../../ExoticS4/Lib/Movie/MarkedPasting.lean) compares its
actual endpoint readings in T4b's global syntax. The readings can use
different contexts and a common global syntax suffices even for different
atlases. The equality of marked values follows from invariance under the
global templates. T4b still needs a geometrically constructed atlas with
the common endpoint admission, recuts, change of reading and local movie
targets required by its interface.

The graphical proof uses cooriented roundings in a shared vertical product.
An embedded rounded hypersurface requires an additional geometric argument
to obtain a common graphical direction. The reduction of such general
presentations to common supported products, the simultaneous relative
construction at all independent seams, and the marked cylinder or
boundary-band mate for comparisons between *different* cut heights still
require work. F 601–605 and 709–713 leave these geometric identifications
implicit. This is a missing construction at the proposed level of
generality. The product-collared construction agrees with F on its domain.

### Crossing graphs and the external mate

An overlap in the *parameter* of F 698–700 need not order two chosen graph
cuts in space. In one ambient joining collar write them as $t=f(y)$ and
$t=g(y)$. No restriction on intersections of these graphs is needed. Let
$K$ be the union of the compact input-ball portions under consideration.
The graph of $m=\min(f,g)$ avoids $K$: at every point its value is one of
the two original values. This argument works even if the two cuts assign
an entire labelled ball to opposite banks. Use
$$
 m_e=(f+g-\sqrt{(f-g)^2+e^2})/2.
$$
For $e>0$, $m_e$ is smooth and strictly below both cuts. Compactness of
$K$ and continuity at $e=0$ keep its graph, and all small vertical
translates, disjoint from $K$. Choose a small negative translate $c$
regular for the height $t-m_e$ on the continued sheet. The common
auxiliary cut $t=m_e+c$ is transverse to the sheet even if it has many
critical values between this cut and the other two. One can keep the new
cut within any uniform downward padding of the original profiles. Both
strips have strictly positive width everywhere, including at contacts of
the two original cuts. Their normalizations use the ambient joining
collar; a product on the sheet is unnecessary. A ball wholly inside one
strip belongs to its ordinary cylinder as a labelled input. Endpoint
clearance alone would not justify deleting that label.

Over an exterior boundary the auxiliary cut can have a different height,
including where the original cuts agree. In a product collar on which
the exterior link and framing are stationary throughout the padded
interval, the added strip on that side is the identity band with its
specified product identification. For a moving link the side strip has a
band $b:p\to p'$. Its appended cylinder is
$h:F_b(w)\to z$. Let $x:u\to w$ and $m:z\to v$ be the neighboring
lower and upper marks in representable product caps. On the upper-cut
side the contracted value is $m h F_b(x)$. Applying the right mate
under $F_b\dashv G_b$ gives $G_b(m)h^\sharp x$. On the lower-cut side
the three factors are the reflected upper mark, the bent strip, and the
lower mark. This calculation allows a nonidentity $h$ and different
index categories. The unit, the counit and their naturality are required
for the **specified** band, with $G_b=(-)\bar b\{s_{p'}-s_p\}$
in F's right-action conventions. Thus the upper total shift $-s_{p'}$
becomes $-s_p$ on the reflected kernel. On two strips through the same
auxiliary cut, use one common auxiliary reading and compose the first
comparison with the inverse of the second. Only the comparisons of
evaluation spaces are inverted. The two physical cylinder arrows need
not be invertible.

This construction uses a common ambient collar and room below the
compact cut graphs. The auxiliary cut need not fix a prescribed boundary
height. A problem that fixes it must use the stationary collar
identification or an actual relative construction. Markings on arbitrary
caps must still send the restriction with its side band and its lift to
the appended arrow and its prescribed shifted mate, compatibly with
exterior placement, substitution and cap composition. A bare pair of
functions on bank restrictions does not supply that identification.

[Common lower cut](../../ExoticS4/Lib/Movie/CommonLowerCut.lean) · [Product-kernel mate](../../ExoticS4/Lib/Movie/MarkedBoundaryMate.lean)

## Obstruction at the first independently rounded face

**Verdict.** Arbitrary independent roundings cannot all be placed in a
common product that transports both banks of the *fixed* filling, even
with a compatible three-cap sector atlas and with no input balls. The
obstruction occurs at one rounded interface, before any three-way
compatibility condition. The two cuts can already be graphs in the same
*ambient* normal product. The extra condition in the graphical proof is
that the product transports the sheet and its framing.

Start with three sectors in the normal disk to a closed common surface
such as a two-torus. Use a rounding with a straight open segment on one
interface, away from the common surface, the other interfaces and the
protected exterior. In local affine coordinates ((x,y,z,w)), let ((x,y))
be the base and ((z,w)) the normal plane. Use the segment (z=-2).
Replace the rounding there by the graph $z=-2+2\rho(w)$, where $\rho$
is a smooth cutoff equal to one for $|w|\le 2$ and zero near the ends of
the straight segment. Perform this change on the same normal fibers over
the closed surface. The support in the normal disk can lie in an arbitrarily
small rectangle disjoint from the three-cap core and the other interface:
the displayed coordinates are in units of the radius of the test sphere.
Both curves are embedded, have the same coorientation, and agree on the
end collars. They are ordinary smoothings of the same corner, with
identical exterior identifications. Keeping the other roundings fixed
extends the example to the three caps.

In the coordinate box take the only sheet of the filling to be the
two-sphere
$$
   w=0,\qquad x^2+y^2+z^2=1.
$$
The box contains the whole sphere, and no sheet meets the ends or the
common surface. The ordered defining map is
((w,x^2+y^2+z^2-1)); its differential has rank two along the sphere.
The first rounded cut misses the sheet. The second cuts out the equator
(w=z=0, x^2+y^2=1). At the equator its height differential (dz) is
independent of the two framing differentials (dw) and
$2x\,dx+2y\,dy$. Both rounded ends are therefore transverse, including
the vacuous first end. They admit framed collars at their own contacts.
Along the interpolation $z=-2+2s\rho(w)$, the first failure of
transversality is at (s=1/2), at the south pole; immediately afterwards
a circle is present.

If a diffeomorphism sends each old closed bank to the corresponding new
closed bank, it sends their intersection to the new cut. If it also
sends this filling to itself, it sends the empty old cut tangle to the
new equator, which is impossible. This also rules out a common
filling-preserving product with graphical cuts over the same base. The
argument uses only the carrier, so retaining the full framing cannot
repair it. Different cut tangles are allowed in the ordinary setting:
in this example the part of the sheet between the cuts is the lower
hemisphere, which gives a disk birth in the intervening cylinder.

F 601–605 and 709–713 do not supply a reduction of arbitrary independent
roundings to a filling-preserving product. The example rules out that
strengthening of the geometric proof. It does not contradict the stated
reassociation at a fixed decomposition with matching collars
(F 664–686, 709–713), nor a comparison that changes the cut tangle by
the cylinder used in F 692–698. For the latter approach, the overlap
cylinder must be allowed to have Morse events. At a moving external
boundary it must also record the band and its reflected mate
(F 702–706).

## Moving the disk birth from one bank to the other

VERDICT: REPAIRED for the first-face sphere of PR 588, by the marked
cylinder relation in F 692–698. Its undotted evaluation difference is
zero. The once-dotted test has the same difference and a nonzero common
contraction. Unrestricted independent three-cap rounding remains open.

1. **Zigzag test.** Intersect both closed banks with the fixed sheet. A
   supported comparison carrying the two banks induces a bijection of the
   resulting cut tangles, as does its inverse. Compose along any finite
   zigzag. Starting with the empty tangle, every vertex still has the
   empty tangle. The equator at the last vertex excludes this repair.
2. **Disk-birth test.** Keep the coorientation of increasing $z$ and
   take $0\leq\rho\leq1$. On the entire sphere $w=0$ the normalized
   cut height is $-2+2s$. It passes the south pole at $s=1/2$. The
   lower hemisphere is an ordinary disk from the empty link $a$ to the
   equator $b$. Write its marked foam as $u:a\to b$ and the upper
   hemisphere as $v:b\to c$, absorbing the quantum shifts into $a,c$.
   There are no external ends, input balls, or Koszul permutations of
   labels. On the sheet the sphere misses the taper of $\rho$. One may
   take a box containing the whole sphere inside the straight patch,
   and continue the two levels as parallel levels on this box. The
   spectator complement is empty of sheet. Thus the possible collapse
   of the strip where the two original profiles coincide contributes
   no local foam. No diffeomorphism assertion about that collapsed strip
   is needed for this calculation.

   The low cut gives $[v\circ u\mid 1_a]_a$. The equatorial cut gives
   $[v\mid u]_b$. Their difference (equatorial minus low) is exactly
   $d(v[u]1_a)$ with the suspension sign of the two-sided bar.
   This holds before either product cap is contracted, so it continues
   to hold after a compatible exterior placement. The disk is a map
   between different objects. A movie move between presentations fixes
   its ends and cannot identify the disk with an identity. The comparison
   is dinaturality for that map. At the level of F 607–609 the needed input
   is precisely the ordinary cap action on the intervening cylinder and
   its reflected reading. No MM7 or MM13 cancellation is used.

   For the empty web (or with a spectator web $X$), $u$ is the ordinary
   cup and $v$ the ordinary cap. Their composite vanishes by the
   undotted sphere relation. If one places a dot in the upper open
   hemisphere, use the same cup and the dotted cap in both readings.
   Their composite is the identity of the shifted spectator. The dot
   test distinguishes equality from simply killing both configurations.
   The two undotted disks have degree $(0,-1)$ each, the dot adds
   $(0,2)$, and the endpoint shift here is zero. For a different normal
   convention the signed dotted contraction is
   $(-1)^{p_u+p_v+d}\operatorname{proj}_X$, where $d$ is one for the
   dual dot. Both cuts use the *same* transported phases.
   [Signed sphere formula](../../ExoticS4/Lib/Gl2/Tangle/SweepAround/OrientationDictionary.lean)
   · [Local signed Morse check](../../ExoticS4/Lib/Gl2/Tangle/Movie/R10LeftEvents.lean)
   · [Bar calculation on the actual foams](../../ExoticS4/Spikes/RoundingBirth.lean)

3. **Restriction test.** F 197–202 and Theorem 1.1 (237–241) specify
   product collars, and 276–286 and 711–713 fix the decomposition. For
   a construction that chooses its own roundings after making the
   filling jointly transverse, choose the compact common-corner collar,
   take nested normal disks inside it, and round the common restrictions
   there. The collar reads the complete framing near the sheet. A closed
   component disjoint from the core can be excluded by shrinking. The
   common-extension reassociation and supported graph comparisons apply
   with their stated seam and support hypotheses. The theorem also
   asserts naturality for ordinary boundary cylinders and the
   length-zero formula on an actual transverse filling. Its proof compares
   different transverse positions (692–706, 709–710). The product collar
   of the *ambient* cut alone gives no bound tying an independently
   prescribed rounding to this filling-adapted radius. Restricting the
   construction to the chosen small roundings does not prove this
   comparison for other positions.

**Arbitrary exterior coefficients.** Let a dg functor send the shifted
local webs and their foams to the actual seam category. At the equator
the upper mark is the cap action on an exterior class $m$, and the lower
mark is the cup action on an exterior class $x$. Balance moves the cup
to the upper side. The module action law and functoriality identify the
two upper actions with the action of the placed composite sphere. The
undotted composite gives zero for all $m,x$. With an ordinary dot and
the standard Morse phases, the result is the original lower-index
pairing of $m$ and $x$. In the shaded sign convention of
`Web.phase_sphere`, the result gains a minus sign for each negative Morse
phase and for a dual dot. Both cuts acquire the same sign. The computation
applies to nonrepresentable caps and does not require the exterior pairing
to be nonzero.
[Placed sphere calculation](../../ExoticS4/Spikes/PlacedRoundingBirth.lean)

**Remaining obligation.** The product foams give an explicit local
calculation. Its transport above takes a dg placement as input. To use it on two actual
roundings one must identify the two bank marks with the two module
actions on a *single* marked strip, including the reflected side band if
there are external ends. The fields of `MarkedCutCaps` give functions on
banks and lift matches. They impose no such action law by themselves.
For several seams these identifications must also respect the seam
already contracted. F 601–605 and 709–713 compress these steps. The
example supplies no unequal evaluations for the stated theorem.
