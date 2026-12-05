# Step B: unipotent Hochschild–Chevalley–Eilenberg comparison

Owner: arcB. Scope: this directory only, apart from the PLAN.md claim.
The rest of Lib/ArcGroup belongs to the arc-group worker; its STATUS.md was read.

## Target and references

Prove the characteristic-zero comparison between rational (coalgebra Hochschild)
cohomology of a unipotent jet kernel and Lie algebra Chevalley–Eilenberg cohomology,
naturally for truncation, constant-group conjugation and loop rotation. This is
step B in ../STATUS.md, an alternative route to X Lemma 7.9 (lines 4830–4913).
The fixed-weight passage to arcs concerns X lines 4892–4901.

## Plan (incremental)

1. Locate the actual TauCeti complexes, exponential/BCH constructions, and jet kernels;
   record exact interfaces and any missing prerequisites.
2. Construct the differentiation comparison on cochains, starting in degrees zero
   and one (primitive functions versus Lie characters), with no assumed comparison.
3. Prove the finite-dimensional unipotent comparison using a polynomial de Rham
   resolution or induction by central additive subgroups; identify precisely which
   infrastructure must be added rather than hiding it in a hypothesis.
4. Prove functoriality, equivariance, and fixed-weight stabilization over finite jets;
   pass to the restricted direct sum, never the full completed dual.

## Proved in `LowDegree.lean`

All statements below hold for arbitrary commutative bialgebras over a commutative
ring, with no unipotence or characteristic-zero assumption:

- `hochschild_d_zero`: the trivial-coefficient Hochschild differential in degree zero is zero.
- `hochschild_d_one` and `hochschild_one_cocycle_iff`: the degree-one differential
  is the defect of primitivity, with TauCeti's actual sign convention.
- `hochschildOneCocyclesEquivPrimitive`: its kernel is linearly equivalent to
  `Coalgebra.skewPrimitive k 1 1`.
- `rationalFirstCohomologyIsoPrimitive`: the actual categorical first cohomology
  of TauCeti's Hochschild complex is isomorphic to the module of primitive functions.
- `primitive_bracket_apply`: differentiating a primitive function annihilates tangent brackets.
- `primitiveDifferentiation`, `hochschildOneDifferentiation`, and
  `firstCohomologyDifferentiation`: linear differentiation maps, including a map
  from actual first rational cohomology to TauCeti's low-degree Lie cohomology quotient.
- `primitiveMap` and `differentiate_naturality`: pullback preserves primitives and
  differentiation is natural for every coordinate bialgebra morphism, pointwise
  after identifying the trivial coefficient modules with the base ring.

No axioms, `native_decide`, or sorrys were added. **Bijectivity is not proved even
in degree one.** The last map targets `LowDegree.firstCohomology`; transport to the
all-degree Chevalley–Eilenberg cohomology and naturality of the induced cohomology
map are not yet proved. Pointwise naturality alone does not construct the jet-kernel
rotation or conjugation actions.

## API audit (TauCeti revision `1b626015c500a5dcdeedabfe87e3fcd52cf28248`)

Paths here are relative to `TauCeti/` in the dependency:

| Needed object | Existing file / interface | Remaining gap |
|---|---|---|
| Rational complex | `Algebra/Coalgebra/Comodule/Cohomology/Basic.lean`: `TauCeti.Comodule.Cohomology.cochainComplex`, `d`, `cohomology` | All-degree differentiation and comparison |
| Lie complex | `Algebra/Lie/Cohomology/ChevalleyEilenberg.lean`: `TauCeti.LieModule.Cohomology.d`, `cochainComplex`, `cohomology`; `LowDegree.lean`: `oneCocycle`, `firstCohomology` | Comparison with rational complex |
| Intrinsic Lie algebra | `Algebra/AlgebraicGroup/Tangent/Lie/Basic.lean`: counit-valued `Derivation`, convolution commutator; `Lie/Map.lean`: `derivationCompLieHom` | Identification with truncated positive currents |
| Exponential curves | `Algebra/AlgebraicGroup/Unipotent/Exponential.lean`: automatic local nilpotence for finite-type unipotent groups over algebraically closed fields; `Tangent/Exponential/Basic.lean`: `expPoint` | Scheme-level polynomial exponential/logarithm equivalence |
| BCH group | `Algebra/Lie/BCHGroup.lean`: `TauCeti.BCHGroup`, `exp`, `log`, `map`; scalar restriction over rational algebras is available | This is an abstract group on a nilpotent Lie algebra, not a coordinate Hopf algebra or rational-cochain comparison |
| Jets and arcs | `Algebra/AlgebraicGroup/LoopGroup/Jet.lean`: `jetHopfAlgebra`, `jetTruncation`, `positiveLoopHopfAlgebra`, `ker_jetProjection`, `ker_positiveLoopEvalZero` | The kernel lemmas describe point subgroups; a coordinate Hopf algebra for the finite congruence kernel, its unipotence, and its tangent identification must still be constructed |
| Cofree acyclicity | `Algebra/Coalgebra/Comodule/Hochschild/Cofree.lean`: `exactAt_hochschildComplex_cofree`, `hochschildComplexCofreeHomotopyEquiv` | Connect its `hochschildComplex` spelling to `Cohomology.cochainComplex`, then use it for invariant forms |
| Polynomial differential forms | `RingTheory/MvPolynomial/PoincareLemma.lean`: closed polynomial one-forms have potentials; `RingTheory/Kaehler/DeRham/Polynomial.lean`: coordinate formulas | Full de Rham acyclicity in all degrees and identification with invariant group forms |
| Infinite passage | The positive-loop Hopf algebra is constructed as a directed colimit | Rational cochain colimits, fixed-weight finite-jet stabilization, and compatibility of the comparison remain open |

## Handoff: the actual obstruction

The full Step B is **open**, not an instance of an existing comparison theorem.
A promising proof is the invariant polynomial de Rham resolution on a unipotent
group: prove algebraic de Rham acyclicity using polynomial exponential coordinates,
identify invariant forms with the Chevalley–Eilenberg complex, and justify computing
derived invariants by that resolution. Alternatively, prove a central-additive-group
induction with compatible Hochschild–Serre spectral sequences on both sides.
Neither resolution nor paired spectral-sequence comparison has been constructed here.
The low-degree map above fixes conventions for an eventual all-degree map.

After that finite-dimensional theorem, prove compatibility with jet truncations
and group/rotation actions, then stabilize each weight before passing to the
restricted direct sum. Replacing this by full-dual Lie cohomology would lose the
rationality condition; finite-jet positive cohomology must not be declared zero.

This increment stops at the checked degree-one bridge. It does not prove Lemma 7.9,
the finite-unipotent comparison, or the colimit/weight comparison. These gaps are
recorded as open work, rather than as theorem assumptions or sorry declarations.

## Paper audit

No contradiction with X was established. X lines 4830–4832 assert the arc-group
vanishing; the finite-jet comparison is an alternative characteristic-zero proof
route, not a claim of those lines. X lines 4892–4901 explicitly work weight by
weight; the infinite-dimensional comparison must retain that restriction.
The paper's positive-characteristic assertion is outside this route.

## Validation for this increment

`nice -n 10 lake build` passed (21,275 jobs; existing project scaffolding warnings
remain outside this directory). The new module has no warnings. `#print axioms`
on `rationalFirstCohomologyIsoPrimitive`, `firstCohomologyDifferentiation`, and
`differentiate_naturality` reports only `propext`, `Classical.choice`, and `Quot.sound`,
with no `sorryAx`. Both required dependency cache fetches succeeded.

The PLAN.md conflict with the concurrently merged Step C proof was resolved by
preserving the owner's completed-Step-C entry and recording this partial Step B.
No files owned by the main ArcGroup worker were edited.

The full build also passed after rebasing onto the main branch containing Step C
(21,357 jobs). The proof-dependency audit is unchanged.
