# C7 planar-graph exterior: the first missing standard prerequisite

Worker: p33-c7-planar-exterior-ribbons. Base: draft
[#2072, feat: construct C7 smooth model pants surfaces](https://github.com/kim-em/exotic-s4/pull/2072),
commit `41b01d1c6f322dba3e0b42bbdf59e6ca645505c3`.
The continuation stays draft, stacked on #2072, with auto-merge disabled.
No new Lean theorem is proved and no admission is introduced.

## Stop required by the task

The task requires constructing the exterior before its boundary identification,
then the oriented meridian words, then the two actual framed surgery ribbons.
It also requires stopping if another standard fact is needed. The PL
regular-neighborhood construction encounters the following standard prerequisite.
It is recorded here rather than assumed in a new structure or admitted in Lean.

Let `K` be a finite triangulation of a closed PL three-manifold `M`, and
let `L` be a nonempty subcomplex of dimension at most one. Realize both in `M`.
Take two barycentric subdivisions, and let `N` be the closed simplicial
neighborhood of `|L|` in the second subdivision: the union of all closed
simplices that meet `|L|`. Then `N` is a compact PL three-manifold with
boundary, `|L| ⊆ int_M N`, and `∂N = Fr_M N`.

The reference for the manifold-with-boundary assertion is C. P. Rourke and
B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Chapter 3,
Proposition 3.10, printed p. 34
([PDF p. 42](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/rsplx.pdf#page=42)).
The derived-neighborhood definition is on printed pp. 32–33; subdivision makes
the subcomplex full. This is a PL statement. It supplies no smooth structure
or prescribed boundary parametrization.

This is the first missing standard prerequisite on this construction route,
not a claim that it is the only possible route or that all the remaining
geometry is standard. The precondition is also outstanding: the finite C7
incidence must first be realized as a sphere triangulation with its embedded
dual graph. The existing stellar subdivision and vertex-link certificates are
combinatorial; this work has not constructed that geometric realization.

## Available results checked

The pinned dependency contains
`AbstractSimplicialComplex.openSimplicialNeighborhoodDeformation` in
`TauCeti/AlgebraicTopology/SimplicialComplex/Subdivision/Neighborhood.lean`.
It gives an open neighborhood and an actual strong deformation retraction onto
the supplied subcomplex. It does not give a compact manifold with boundary
whose boundary is the frontier of the closed derived neighborhood.

`IsCompact.exists_isRegularValue_isCompact_setOfPred_le` in
`TauCeti/Geometry/Manifold/RegularValue/Scalar/RegularDomain.lean` gives a compact
smooth sublevel containing a compact set. It does not identify that sublevel
with a regular neighborhood of the graph. In particular its conclusion supplies
no graph deformation retraction, prescribed genus, or labelled meridian pants.
Neither result is used as a replacement for Proposition 3.10.

`Pants.ModelSurface n`, its connectedness, singular Euler characteristic,
annular coordinates and complementary pants remain the constructions of #2072.
`Pants.transportedDecomposition` consumes a supplied surface diffeomorphism.
It supplies neither an embedding in the three-sphere nor an identification
with a graph-exterior boundary. The present continuation adds no new field or
hypothesis to those interfaces, to `Detection`, or to the C7 conclusion.

## Remaining paper-specific construction

At X 1489–1496, after realizing the triangulation and constructing a smooth
regular neighborhood of its dual graph, one must construct the exterior,
identify its smooth boundary with these very model pants and annuli, and
construct the two-vertex graph retraction with one crossing per face of the
dual graph. The face-0 reference crossing must then give the based free basis.
For every cuff, the oriented loop must be compared with the prescribed
`Pants.cuffWord`, including its endpoint order. The paper's allowance of
inversion does not itself prove the sign for #2072's chosen parametrization.
None of these conclusions is included in the standard prerequisite above.

Decision 11 remains exactly the open handlebody automorphism realization
question. Once the model exterior, its basis `β_V` and its oriented cuff words
are proved, #2072's interface still asks for a smooth identification `F` with
the stabilized positive handlebody and a basepoint path `η` satisfying
`Cη ∘ F_* ∘ β_V = β_T ∘ A`. The model construction and the regular-neighborhood
prerequisite are separate from this realization statement. Decision 11 is
neither proved nor admitted here.

At X 976–978 and 1445–1455, both actual surgery ribbons and their initial
placement still have to be constructed. The required comparison is, for both
ribbons and the full closed transverse interval,

```text
S₀.surface.incl (R.annulus a (u,t)) = ρ_a (u,t),   -1 ≤ t ≤ 1,
```

where `ρ_a` is the actual braid-axis or small-meridian ribbon and `t` is its
prescribed framing parameter. Equality of core conjugacy classes is
insufficient for this equation. The existing relative stabilization theorem
preserves such an equation only after initial placement is supplied. No
arbitrary model annuli are identified with these actual surgery ribbons.

## Paper check

No false assertion in X is established. PI-040 remains an implicit geometric
step at X 976–978, 1445–1455, 1489–1496 and 1512–1522. This note identifies a
standard prerequisite for its PL construction, rather than a new paper error.
PI-042's eigenvalue-ratio independence remains discharged; no specialization
or independence assumption is introduced. Knot bars are the entire scope of
this continuation; no product-bar work is done.

The two authorized external admissions in the prerequisite stack and the
existing joint-construction admission in `Detection.lean` are unchanged.
`Main.lean`, `PLAN.md`, all Lean sources and all dependency files are unchanged.
