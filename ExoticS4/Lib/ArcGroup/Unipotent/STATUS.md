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

## Current state

Claim and plan only. No comparison is yet proved, and no new axioms or sorrys added.
Full higher-degree comparison is a substantial missing theorem, not an existing API
that can simply be instantiated. Finite jet cohomology need not vanish; this task
must not replace comparison by a false vanishing assertion.
