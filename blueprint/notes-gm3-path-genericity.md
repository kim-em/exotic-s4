# GM.3: one-parameter genericity audit

Scope: F text lines 587–601 and the relative `BallMovieTargets` in
`ExoticS4/Lib/Movie/BallContracts.lean` (#149). GM.3 remains open. This note does
not freeze a competing event vocabulary or claim a Carter–Saito list.

## Outer reading charts and overlaps (F lines 589–601)

Two arbitrary reading balls in \(S^4\) need not lie in any one larger reading
ball. Two opposite chart balls can already cover the sphere, as checked in
[#737](https://github.com/kim-em/exotic-s4/pull/737). F lines 589–598 use a
larger chart around the particular label or event and include transport of
the sphere link there. Lines 599–601 then compare movies in a ball, transport
the exterior and exchange disjoint events. The formal overlap proof can use
a chain of nested restrictions. Each nested edge still needs its decorated
strips and calibration to both endpoint contexts
([#769](https://github.com/kim-em/exotic-s4/pull/769)).

When the initial gluing sphere clears the closed input balls,
[ReadingSphereCollar.lean](../ExoticS4/Lib/Movie/ReadingSphereCollar.lean)
finds an outer annulus that clears them too. It chooses a concentric sphere
transverse to the continued framed sheet and constructs an open exterior
whose closure misses both the support ball and the closed inputs. The
smooth retraction onto the new sphere retains the full ordered equation and
carrier near the cut link. To build the protected patches of
`BallReadingContext` from this retraction, the larger chart still needs
height coordinates aligned with its fibers and a jointly ordinary
projection of the cut link. The fixed-slice supported displacement for the
interior is the relative ordinary part of GM.3 flag existence consumed by
[#755](https://github.com/kim-em/exotic-s4/pull/755).

## Checked scalar result

`Movie/ScalarCerf.lean` applies the pinned TauCeti Cerf theorem in a single
finite-dimensional Euclidean chart. On a compact region `K ⊆ ℝ × E`, a jointly
`C⁴` family already birth–death admissible outside `(a,b)` admits perturbations
`f(t,x) - χ(t) cubicPerturbation(p)(x)`. For `a' < a` and `b < b'`, the cutoff
is smooth, lies in `[0,1]`, equals one on `[a,b]`, and vanishes outside `(a',b')`.
The coefficient norm can be arbitrarily small. The result is unchanged outside
that larger parameter interval, has only birth–death degeneracies on `K`, and
has finitely many degenerate critical parameters there. Every critical point
in `K` outside those parameters is nondegenerate.

At each degenerate critical point the file extracts a nonzero vector spanning
the Hessian kernel, and proves the product of its cubic derivative and parameter
unfolding derivative is nonzero. This supplies the input to
`TauCeti.exists_birthDeathPotential_chart` when the stronger differentiability
hypothesis of that theorem is available. No normal-form chart is constructed
by the new file.

This is a genuine scalar genericity result, with no new admitted theorem. It
uses `Cerf/Relative`, `Cerf/Persistence`, `Cerf/Isolated`, and `Cerf` at the pinned
TauCeti revision `1b626015c500a5dcdeedabfe87e3fcd52cf28248`.

## Checked finite-branch value-crossing result

`Movie/ValueCrossings.lean` now proves a separate scalar leaf, without using
`ScalarCerf.lean` as a hypothesis. Given finitely many **supplied globally
differentiable** paths `vᵢ : ℝ → ℝ`, almost every vector of constant offsets
`aᵢ` makes `vᵢ(t) + aᵢ` have only transverse pairwise coincidences, with at most
one unordered pair coincident at any time. Such offsets exist with arbitrarily
small supremum norm. On every compact parameter set, the crossing times are
finite. This excludes triple equalities and simultaneous equalities of two
disjoint pairs, including equalities at different height values.

The proof pulls back equal-dimensional Sard's null set of critical values along
each surjective offset difference `a ↦ aⱼ - aᵢ`. For two distinct unordered pairs,
the combined difference map onto `ℝ²` is surjective, also when the pairs share
one branch. Its inverse image of the differentiable curve of the two original
value differences is null by lower-dimensional Sard and Haar disintegration.
The finite union of these exceptional offset sets is null. An invertible scalar
differential isolates each pairwise coincidence; closedness and compactness then
give finiteness. The proof uses only differentiability, not an unproved analytic
or finiteness assumption about the value paths.

`TauCeti.IsNondegenerateCriticalPoint.exists_contDiffAt_criticalPoint_continuation`
provides local `C²` critical branches and value paths from a jointly `C³` family.
It does **not** give the finite global branch system assumed by this new leaf,
especially across birth-death parameters. The constant offsets do not fix
parameter ends and have not been realized by perturbing the actual scalar
function, much less by allowed motions of an embedded framed surface. Independent
value offsets need local spatial bump functions whose supports follow distinct
critical branches; compatibility and relative support remain to prove. No
geometric disjointness follows from distinct scalar branch labels.

This introduces no competing event vocabulary: `ValuePair` only indexes an
unordered pair of scalar branches, and `SimpleValueCrossings` is a scalar
regularity predicate. Neither is a geometric template or a movie comparison. The five principal
theorems have been checked with `#print axioms`: their only axioms are
`propext`, `Classical.choice` and `Quot.sound`; no `sorryAx` occurs.

## Checked parameter-relative value-crossing result (#229)

`Movie/RelativeValueCrossings.lean` removes the parameter-support obstruction for
**supplied finite differentiable value paths**. Its main theorem,
`exists_relativeValuePaths`, accepts any closed protected parameter set `C` on
which the original values are pairwise distinct. Given a compact parameter set
`K`, a countable set `T` of forbidden parameters, and `ε > 0`, it constructs
new differentiable paths that agree exactly with the old ones on `C`, differ
uniformly by less than `ε`, have only transverse nonsimultaneous crossings,
and have finitely many crossings in `K`, disjoint from `T`. Taking `C` to
contain the exterior of an active bounded interval fixes open parameter collars
at the ends and makes the difference compactly supported. Agreement on an
arbitrary closed `C` alone does not assert agreement on a neighborhood of `C`.

The stronger underlying almost-everywhere theorem uses the family
`wᵢ(t) = vᵢ(t) + χ(t) aᵢ` for any supplied differentiable cutoff `χ`, provided
the old values are distinct wherever `χ = 0`. On the nonzero set, coincidences
are the regular-value equations `(vᵢ - vⱼ)/χ = aⱼ - aᵢ`. Restricted-source
Sard proves transversality there without requiring division to extend smoothly
through the cutoff boundary. The derivative of the actual difference at a
crossing is `χ` times the quotient derivative. Lower-dimensional Sard excludes
two simultaneous pair equations, and nullity of countable sets excludes all
specified parameter values. The zero set is fixed and has no coincidences by
the explicit hypothesis. Compactness then gives finiteness using #205.

This is stronger than constant value offsets, but is still not a perturbation
of a scalar function or embedded surface. In particular:

* The finite global branch system remains supplied; it has not been constructed
  through birth-death times.
* Pairwise distinct values on the protected set are required, not proved from
  collar smoothness or Morse nondegeneracy.
* Avoiding a supplied finite list of birth-death times is valid only when the
  relevant differentiable value branches have separately been supplied there.
  This does not produce birth-death parameters for a modified scalar family or
  prove that they stay fixed under a spatial realization of the offsets.
* Smallness is of the coefficient vector and uniform scalar value error; no
  derivative norm, spatial support, framing transport, or ambient-motion
  certificate is asserted.
* The theorem gives no sheet-rank/multiple-point stratification, local geometric
  Carter-Saito template, distant-support exchange, or inhabitant of any field of
  `BallMovieTargets`.

All seven public theorems in the new module were checked with `#print axioms`;
they use only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.

The existing TauCeti Cerf, collar and isotopy-extension APIs therefore still do
not supply the full one-parameter projection classification required by GM.3.
The next construction must work on configurations of distinct surface points,
control approach to their diagonals and protected boundary strata, and prove
local models for the projection together with the height on its singular loci.
Scalar Sard can separate supplied value equations after these constructions;
it cannot identify those geometric loci or establish the move list.

## Exact limits of the Cerf shortcut

The following distinctions prevent applying the scalar result as GM.3.

| Required input | What remains |
|---|---|
| Spatial support and protected collars | The Cerf cutoff is in the **isotopy parameter**. A cubic perturbation is generally nonzero throughout the spatial chart. A spatially supported version, compatible on overlapping charts and stationary on the protected collars, is still needed. |
| Embedded framed family | The result changes scalar functions, not a path of embedded framed surfaces with labelled holes. Realize perturbations by the allowed relative ambient motions and transport the full germs and labels. |
| Projection strata | Simultaneous control of sheet rank, double and triple loci, branch points, exceptional quadruple points and their incidences is not in the scalar predicate. A relative multijet transversality and normal-form proof is needed. |
| Distinct event values | Finite degenerate critical times do not imply finite coincidences of critical values. The constant family `(x² - 1)²` has nondegenerate critical points but its two minima have the same value for every parameter. Perturbing the differential alone does not state the required separation. `ValueCrossings.lean` handles supplied finite differentiable value paths by constant offsets, and `RelativeValueCrossings.lean` fixes protected parameter sets by cutoffs; construction and relative embedded realization of the branch system remain. |
| One exceptional local model at a time | Different degeneracies may share a parameter. `ValueCrossings.lean` separates pairwise coincidences of supplied branches, and `RelativeValueCrossings.lean` avoids supplied countable exceptional times. Neither constructs the branch system through birth-death times, controls birth-death parameters after spatial realization, or supplies distant-support exchanges. |
| Finite global comparison | `K` is one compact coordinate region. Patch the protected charts, control approach to configuration-space diagonals, and obtain finitely many relative local comparisons, with adapted intermediate movies. |
| Soundness | Construct each oriented/framed local template as an actual motion in the specified ball, fixing its exterior and open collars. A scalar birth–death chart does not provide this. |

For the projection step, the existing Sard parametric-transversality theorem
can be applied after constructing the appropriate finite-dimensional perturbation
families and their jet-evaluation submersions. Those constructions are not
provided by `Sard/TwoParameter`. Smooth collars and protected-set isotopy extension
are useful after compatible local embedding motions have been constructed;
they do not classify the singularities or manufacture those motions.

A useful reference is Carter–Rieger–Saito, [*A Combinatorial Description of Knotted
Surfaces and Their Isotopies*](https://www2.mathematik.uni-halle.de/rieger/advances.pdf),
Definition 3.3.1, Theorem 3.3.3 and §4. The generic-height condition includes the
multiple-point strata and separation of their critical levels. Their movie theorem
also includes distant level exchanges. This identifies the missing obligation;
it is not an imported Lean theorem or a proof of the relative framed variants.

## Paper audit and next entry point

No counterexample to F's assertions was found. F:587–598 compresses the relative
genericity, labelled-ball and framing constructions. F:599–601 invokes the
one-parameter ball comparisons and distant exchanges, relying on an existing
geometric marking. These lines do not supply a codimension-one classification
proof, a list of supported relative templates, or a derivation from scalar Cerf
theory. The shortfall is in the present formalization, not an established error
in the paper.

The next hard target is a relative generic-family theorem for the actual surface
projection, including its multiple-point strata and height-value coincidences.
Only after those normal forms are available can they be matched to the gm1/K.4
vocabulary, proved sound with the required support, and assembled into
`BallMovieTargets.complete`. `BallMovieTargets.sound`, `.coherent`, `.realizes`
and `.presents` also remain uninhabited by these scalar leaves.
