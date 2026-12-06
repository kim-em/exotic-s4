# GM.6a and GM.5b: constructed local factors, cut clearing, remaining fragmentation

Scope: F l.587–601 and 700–701. `exists_isotopic_balls_off_cut` is now proved
with its original statement. `isotopic_local_generation` is now proved with its
original statement; the sections below record the successive construction stages.
The new constructions add no `sorry`, axiom or admitted definition.

`Movie/Motion.lean` keeps `RealizesMotion` and `BallSupportedChange` unchanged and
constructs `Movie.move F Φ` using the existing orientation-preserving
`Filling.map`. TauCeti proves that every time slice of a diffeotopy preserves the
ambient orientation. Compactness of the closed ambient manifold makes the boundary
condition at infinity vacuous. Links and dependent labels are exactly those of `F`;
charts compose with `Φ.final`, and the full defining function pulls back along its
inverse. Composition agrees with successive transports. A realization of `G` by `Φ`
leaves only a stationary reindex/chart-germ/framed-germ discrepancy between
`move F Φ` and `G`; that discrepancy is a ball-supported comparison in any supplied
oriented ball. This handles a terminal change that an ambient endpoint factorization
alone would otherwise miss.

`Movie/Fragmentation.lean` takes a finite ordered list of actual diffeotopies, each
supported throughout time in its specified oriented ball. It recursively constructs
every intermediate filling, proves that its endpoint is the image by the product of
the factors, and lifts an exact endpoint factorization of the original motion to
`Relation.EqvGen BallSupportedChange F G`, including the stationary terminal change.
The list is an explicit input, never selected from an admitted existence theorem.

The unproved GM.6a step is producing that finite list for an arbitrary smooth
ambient diffeotopy. A source search at the pinned TauCeti revision
`1b626015c500a5dcdeedabfe87e3fcd52cf28248` found isotopy extension, relative support
control, shrinking, finite disc configurations and composition, but no smooth
fragmentation implementation. Isotopy extension on one compact subset alone does
not construct finitely many local factors covering an arbitrary motion. A proof
still needs spatial localization and control of the residual motion after each
factor. Finite time subdivision is proved in the continuation below. The adapter requires one supplied oriented ball
for the stationary terminal discrepancy; a general local-chart existence lemma will
also discharge that routine input when the ambient fragmentation theorem is built.

`Movie/DiscPlacement.lean` applies TauCeti's
`SmoothEmbedding.exists_diffeotopy_eqOn_of_pairwise_disjoint` in a preconnected open
set `U`, then transports the entire filling. Source and target families are oriented
global smooth embeddings of `E4`, each family with disjoint ranges. Each original
closed input ball is only required to lie in the image of a common compact source
set `A`; equality of its chart with the supplied embedding is unnecessary. If the
target ranges avoid a supplied forbidden set `Z`, every transported input ball avoids
`Z`. The realizing motion has compact support inside `U`, protecting its complement
throughout. This result is proved for arbitrary `Z`, with no transversality premise.

`Movie/BallCharts.lean` constructs the previously missing configurations. For each
input chart, an open neighbourhood of its closed unit ball contains a slightly
larger round ball. Composing with Mathlib's smooth global parametrization of that
open ball gives a genuine `SmoothEmbedding E4 X`; the arbitrary chart values outside
the collar never enter the construction. The inverse parametrization sends the
closed unit ball to a compact source set. An orthogonal source reparametrization
corrects orientation when necessary. Finitely many disjoint compact input balls
have pairwise disjoint open neighbourhoods, so the source embeddings have disjoint
ranges. The finite union of their compact source sets is a common compact `A`.

A regular ambient zero level has dense complement: if height vanished on a nonempty
open set, its derivative would vanish there, contradicting regularity. Every source
disc therefore contains a point off the cut. Oriented coordinate balls and radial
contraction supply a small global target embedding in the source disc off the cut.
The more general `exists_disc_placements_avoiding` only requires a closed forbidden
set with dense complement.

`Movie/LocalFactors.lean` constructs each ambient motion by TauCeti's relative disc
theorem inside its own source range. Its compact support lies in that range. Pulling
back the support to `E4` and enclosing it in a large parameter ball produces an
actual oriented `IsBallChart`, so the result is a `SupportedMotion` with a proved
support certificate. A finite-set induction assembles these independent local
factors into an ordered list and proves its endpoint matches every target disc on
`A`. Thus `exists_supported_factors_balls_avoiding` has no supplied-factor or
supplied-configuration hypothesis. Transporting the whole filling gives both
`F.Isotopic G` and `Relation.EqvGen BallSupportedChange F G`, retaining links, labels,
collars and framed germs. The original regular-cut target follows from this stronger
construction.

This is fragmentation for the constructed ball-clearing motion. It is not a
factorization of an arbitrary supplied diffeotopy, and the arbitrary endpoint and
terminal germ/reindex discrepancy of GM.6a are not discharged by it. The remaining
step is spatial localization of arbitrary motions, including residual control after
each local extension. The continuation below supplies finite C¹ time subdivision.

Paper audit: no counterexample or contradiction was found. F l.587–601 compresses
the local reduction and relative movie argument; the stronger ambient-fragmentation
statement in `Geometric.lean` remains a formalization obligation, not an explicit
statement proved there. F l.700–701 invokes shrinking and collar extension to clear
a level; the fixed regular-cut ball-clearing claim is now proved in Lean. The
parameter-relative cut, event and collar-pasting assertions remain separate. These
remaining unverified steps are not demonstrated defects in the paper. No claim about
Carter–Saito completeness, a cut transverse for all isotopy times, arbitrary chart
isotopy, or movie-functor realization is made.

## GM.6a continuation: time subdivision

`Movie/TimeSubdivision.lean` constructs the actual subinterval diffeotopy
`φ_{(1-t)a+tb} ∘ φ_a⁻¹` using TauCeti reparametrization. Its endpoint is exactly
`φ_b ∘ φ_a⁻¹`. The finite ordered product telescopes to the original final
map, and each increment fixes every point fixed at all times by the original
motion. An open neighbourhood of the time diagonal contains a finite monotone
subdivision, with exact initial/final times. Compactness makes open conditions
uniform over compact spatial sets. A direct application gives uniform `C⁰`
control throughout every subinterval of an arbitrary supplied ambient motion.

`Movie/TimeCharts.lean` proves the `C¹` strengthening needed for GM.6a step 1.
For any finite collection of smooth coordinate charts, compact coordinate subsets
of their sources, and positive tolerances, one finite subdivision gives strict
bounds on both displacement and the operator norm of the spatial derivative minus
the identity. The moved point stays in the chart target. The bounds hold for every
time in each subinterval, including its endpoints. The spatial derivative depends
continuously on both time parameters by `ContMDiffAt.fderiv_right`; at equal times
the coordinate quotient agrees with the identity on an open neighbourhood. Time
boundary points cause no loss of regularity.

The charts and compact coordinate subsets are inputs to this theorem, rather than
an asserted partition of unity or spatial factorization. No `C¹` smallness hypothesis
is assumed: the theorem derives the estimates from the actual smooth diffeotopy.
No statement in `Geometric.lean` is changed. Spatial fragmentation must still
construct a finite covering family, localized displacement interpolations with
jointly smooth inverses, and residual support control. Protected exterior points
are retained by the time increments; local factors preserving the protected data
are not yet constructed for an arbitrary isotopy.

## GM.6a continuation: actual local cutoff factors

`Movie/SmallDisplacement.lean` constructs the diffeotopy
`x ↦ x + smoothTransition(t) • u(x)` for a smooth `u` whose global Lipschitz
constant is below one. Its inverse is jointly smooth by the parametric inverse
function theorem; no inverse smoothness or ambient motion is assumed. Compact
support allows extension through any oriented global disc. The actual support
lies in the disc image of `tsupport u`, and a collared oriented ball enclosing
that compact set supplies an actual `SupportedMotion`. The entire ball chart
stays inside the original disc, so the disc can be chosen as small as desired.

`Movie/CutoffFactors.lean` derives a positive threshold from the value and first
derivative bounds of any fixed smooth compact cutoff `χ`. A coordinate map `g`
within that threshold of the identity in value and first derivative near
`tsupport χ` gives the globally smooth compact displacement `χ • (g - id)`
with Lipschitz constant at most `1/2`. The ambient motion has the exact
interpolation formula throughout the source disc and agrees with `g` at its
endpoint where `χ = 1`. Every zero of `g - id` remains fixed at every time.
The cutoff is an input, but neither the smallness threshold nor the resulting
ambient motion is assumed. No new sorry or axiom is introduced.

The residual order is explicit: removing a correction `a` gives
`a.final⁻¹ ∘ Φ.final`. It fixes every point where `a.final = Φ.final` and
recovers the original endpoint when followed by `a.final`. Fixed protected
points survive the correction and its residual throughout time. These are
local residual facts; they do not assert that later residuals meet the next
cutoff's `C¹` threshold.

Remaining obstruction: build a finite covering by nested compact coordinate
cores and cutoff supports, then propagate quantitative coordinate estimates
through *all* previous corrections and chart changes. This must supply one
initial threshold valid for the complete finite induction, construct the list
of local factors, and prove the residual is globally the identity. Applying
the local cutoff theorem repeatedly without this estimate would leave an
unproved hypothesis at every stage. `exists_time_subdivision_charts` supplies
smallness for the original increments, not automatically for their residuals.
The actual-filling and framed-germ lifting adapters of #214 are ready once
that list exists. `isotopic_local_generation` remains unchanged and admitted.
No new defect was found in F l.587–601 or 700–713.


## GM.6a continuation: finite-cover residual induction

The obstruction described above is now discharged by a smooth-family argument.
`ResidualFamilies.lean` treats two real parameters. A jointly smooth family which
is the identity on a compact parameter set has uniformly small value and spatial
derivative in each compact chart core on an open neighbourhood of that set. A
smooth parameter cutoff supported in this neighbourhood gives a globally defined,
jointly smooth family of 1/2-Lipschitz spatial cutoff displacements. Near the
stationary set it agrees exactly with the intended correction. This derives the
smallness for the current residual, rather than recycling the original increment's
estimate or supplying an unproved bound for later residuals.

`ResidualStep.lean` extends those corrections to actual `SupportedMotion` values
with one common compact support. The endpoint family is jointly smooth, and
TauCeti's inverse-family theorem makes its inverse jointly smooth. Consequently
`a(p).final⁻¹ ∘ R(p)` is a smooth next residual. Every point fixed by `R(p)` is fixed
by the correction throughout time, so all old fixed cores and protected points
survive. The exact recovery equation is proved in the noncommutative order used by
the list construction.

`FiniteFragmentation.lean` proves the complete finite-list induction, retaining
smoothness, stationarity, exact recovery, all previously fixed cores, and the
protection of every initially fixed point. Only finitely many open parameter
neighbourhoods are intersected. When the plateau cores cover the manifold, the
terminal residual is exactly the identity everywhere, and the constructed factor
list has exactly the specified residual endpoint. No smallness bound for later
residuals, disjointness of the cover, or supplied local factors are hypotheses.

`FragmentationCover.lean` constructs oriented global discs centred at arbitrary
points inside any prescribed open neighbourhoods. Compactness selects finitely
many open unit-ball cores. One standard compact smooth bump, equal to one on the
closed unit ball, supplies the spatial cutoffs. Thus the cover data required by the
induction are constructed and the resulting factor charts can be confined to
arbitrarily small specified neighbourhoods.

Remaining integration: apply this spatial theorem to a globally smooth real-time
quotient family of the original isotopy, use the existing time-subdivision theorem
on its resulting open diagonal neighbourhood, concatenate the factor lists and
invoke the actual-filling adapter. This PR leaves `isotopic_local_generation` and
its statement unchanged. The spatial residual induction itself has no sorry,
axiom, or supplied residual estimate. No new paper defect was found in
F l.587–601 or 700–713; the remaining movie-pasting obligations are separate.


## GM.6a completion: arbitrary isotopies and actual filling local generation

`AmbientFragmentation.lean` proves `exists_supported_factorization` for every
supplied ambient diffeotopy. TauCeti's smooth collared retiming keeps the endpoint
unchanged and gives a globally smooth two-real-parameter quotient family. The
stationary compact set is the time diagonal over `[0,1]`. The proved spatial theorem
gives one open parameter neighbourhood valid for the whole finite residual
induction; `exists_time_subdivision` constructs a finite subdivision inside it.
Concatenating the spatial lists respects the noncommutative endpoint order, and
the telescoping theorem recovers the exact original endpoint. All points fixed
throughout the original isotopy are fixed throughout every factor, including any
protected exterior.

The original statement of `Geometric.isotopic_local_generation` is now proved.
`SupportedMotion.eqvGen_of_factorization` transports actual intermediate fillings,
including links and dependent labels, collars, and the full framed surface germ.
An oriented ball for the stationary terminal reindexing/germ comparison is also
constructed. No smallness, cover, factor list, fragmentation certificate, or new
geometric assumption is a hypothesis of the target theorem. The complete ambient
and filling fragmentation proof is sorry-free; only Lean's usual logical axioms
are used. GM.6a is complete. This does not establish GM.6b, the remaining geometric
movie realization/completeness, or full K.12.

Paper audit: no new contradiction or counterexample was found in F l.587–601 or
700–713. Fragmentation justifies the ambient local-reduction component. The
parameter-relative cut and three-cap/common-face pasting passages still need their
separate proofs; they are unverified, rather than counterexamples found here.
