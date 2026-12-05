# GM.3: one-parameter genericity audit

Scope: F text lines 587–601 and the relative `BallMovieTargets` in
`ExoticS4/Lib/Movie/BallContracts.lean` (#149). GM.3 remains open. This note does
not freeze a competing event vocabulary or claim a Carter–Saito list.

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

## Exact limits of the Cerf shortcut

The following distinctions prevent applying the scalar result as GM.3.

| Required input | What remains |
|---|---|
| Spatial support and protected collars | The Cerf cutoff is in the **isotopy parameter**. A cubic perturbation is generally nonzero throughout the spatial chart. A spatially supported version, compatible on overlapping charts and stationary on the protected collars, is still needed. |
| Embedded framed family | The result changes scalar functions, not a path of embedded framed surfaces with labelled holes. Realize perturbations by the allowed relative ambient motions and transport the full germs and labels. |
| Projection strata | Simultaneous control of sheet rank, double and triple loci, branch points, exceptional quadruple points and their incidences is not in the scalar predicate. A relative multijet transversality and normal-form proof is needed. |
| Distinct event values | Finite degenerate critical times do not imply finite coincidences of critical values. The constant family `(x² - 1)²` has nondegenerate critical points but its two minima have the same value for every parameter. Perturbing the differential alone does not state the required separation. `ValueCrossings.lean` now handles supplied finite differentiable value paths by independent constant offsets; construction and relative embedded realization of that branch system remain. |
| One exceptional local model at a time | Different degeneracies may share a parameter. `ValueCrossings.lean` separates pairwise coincidences of supplied branches, but does not separate birth-death parameters from other events or supply distant-support exchanges. |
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
