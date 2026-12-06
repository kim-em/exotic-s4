# Step B: unipotent Hochschild–Chevalley–Eilenberg comparison

Latest increment (#244): algebraic de Rham interior contraction and Cartan homotopy,
arbitrary-variable characteristic-zero polynomial Poincaré contracting homotopy,
equivariant Hopf de Rham coaction with cofree positive-degree Hochschild acyclicity,
and the all-degree right-invariant Maurer–Cartan cochain map into Chevalley–Eilenberg
cochains are constructed. Double-complex assembly, basis bijectivity, general unipotent
polynomial coordinates, and higher jet tangent identifications remain open. Earlier sections
below record the state at their respective PRs.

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


## Continuation: fixed weights and current jets (PR #147)

The following are now proved, without new axioms or sorry declarations:

- `Weights.lean` constructs `weightProject w s` on the **full dual** using the
  existing polynomial scaling construction. Its mode formula selects precisely
  `s + ∑ mᵢ = w`. The projectors are idempotent, commute with the actual CE
  differential in all degrees, and preserve relative cochains.
- `exists_weightRelativeCochain_d_eq` projects the primitive supplied by Step C
  back into the cocycle's weight. `weightRelativeCohomologyVanishes` proves
  vanishing of the categorical cohomology of every fixed-weight relative complex
  in positive degrees (characteristic zero).
- `CurrentJets.lean` constructs the Lie ideal spanned by modes of degree at least
  `N` and its actual Lie quotient `CurrentJet k N = sl₂[u]/u^N sl₂[u]`.
  `exists_currentJetCochain` and `jetWeightEquiv` prove unique descent and
  bijectivity on weight-`w` cochains in **every degree** for `N > w`.
  `jetCochainPullback_d` identifies the differentials with the genuine CE
  differentials; `currentJetTruncation_cochain` proves compatibility with
  truncation. These statements hold over any field.
- `exists_jetWeightRelativeCochain_d_eq` proves relative exactness at the same
  jet level in characteristic zero for weights `w < N`. Here
  `jetWeightRelativeCochains` tests horizontality and invariance after surjective
  pullback to polynomial currents. Identification with the independently defined
  relative complex of the image of the constant subalgebra is not yet packaged.
  There is no assertion that all finite-jet cohomology vanishes.
- `Restricted.lean` constructs the external direct sum over weights of the
  relative cochain spaces, its square-zero differential, and its actual
  cochain complex. `restrictedRelativeCohomologyVanishes` proves vanishing of
  its positive categorical cohomology. Thus Step C supplies finite sums of
  primitives for finite sums of weights, without replacing a restricted sum
  by a full completed dual.

The new `jetWeightEquiv` is a **Lie-cochain** bijection, not bijectivity of the
rational/Lie differentiation map. The coordinate Hopf algebras of unipotent jet
kernels, their unipotence, their intrinsic tangent identification with positive
current quotients, degree-one differentiation bijectivity, and the higher-degree
rational/CE comparison are **still open**. The group-side rotation grading,
fixed-weight Hochschild stabilization, group conjugation equivariance, and the
passage from group invariants to Lie invariants also remain to be constructed.
No such statements are supplied as hypotheses of a claimed comparison theorem.

The finite-unipotent comparison remains the obstruction identified in the
previous handoff: local nilpotence and exponential curves do not by themselves
supply an algebraic exponential/logarithm equivalence, the invariant de Rham
resolution, or all-degree acyclicity of that resolution. The alternative induction
would require paired Hochschild–Serre comparisons not constructed here. arcA's
Step A work is separate in PR #124 and was checked rather than duplicated.

No contradiction with paper X was established. The fixed-weight restriction in
X lines 4892–4901 checks out and is essential to the formal statements above.
The route remains characteristic zero and does not address the paper's
positive-characteristic assertion at lines 4830–4832.

Validation for PR #147: both required cache-fetch commands succeeded; no Mathlib
or TauCeti source was built. `nice -n 10 lake build` passed after rebasing onto
`41f8140cf` (21,801 jobs). The new modules have no warnings. `#print axioms` for
`d_weightProject`, `weightRelativeCohomologyVanishes`, `jetWeightEquiv`,
`jetCochainPullback_d`, `currentJetTruncation_cochain`,
`exists_jetWeightRelativeCochain_d_eq`, and
`restrictedRelativeCohomologyVanishes` reports only `propext`, `Classical.choice`,
and `Quot.sound`, without `sorryAx`.


## Continuation: degree-one bijectivity foundations (PR #158)

`FirstComparison.lean` constructs the additive character of a primitive function
on coordinate Hopf algebras and proves that equality of differentiated primitives
gives equality of the characters' Lie differentials. In characteristic zero,
`primitiveDifferentiation_injective_of_connected` then proves injectivity for
every geometrically connected finite-type affine group, using TauCeti's
homomorphism rigidity theorem. No unipotent comparison is assumed.

`VectorFirst.lean` proves the additive base case:

- `vectorPrimitiveEquiv` identifies primitive functions of `SymmetricAlgebra k M`
  with `M` in characteristic zero, without a dimension restriction.
- For finite-dimensional `M`, `vectorDifferentiationEquiv` is the perfect
  evaluation pairing with the tangent space. `vectorDifferentiationEquiv_eq`
  identifies it with the existing `primitiveDifferentiation`, and
  `vectorPrimitiveDifferentiation_bijective` proves that map bijective.
- `vectorFirstCohomologyEquiv` identifies the actual categorical first rational
  cohomology with TauCeti's low-degree first Lie cohomology quotient.
  `vectorFirstCohomologyEquiv_eq` identifies it with the existing map from #95;
  `vectorFirstCohomologyDifferentiation_bijective` proves that map bijective.

This is the vector-group degree-one base case, **not** the comparison for arbitrary
noncommutative unipotent groups. General degree-one surjectivity and all
higher-degree comparisons remain open. The categorical CE target bridge is
now supplied by `FirstCE.lean`, as described below. No new theorem assumptions
stand in for those gaps.
The jet-kernel coordinate algebras, tangent identification, group-side grading,
Hochschild stabilization and equivariance remain open as listed above. The Lie
stabilization of #147 is not a substitute for these group-side statements.

arcA's #124 was checked again after it merged as “feat: prove cofree and injective
acyclicity for rational cochains”; its step A work was not duplicated. The
remaining invariant de Rham resolution and its all-degree acyclicity, or a paired
Hochschild–Serre comparison, still block a proof of full step B. These new
results contain no axioms, `native_decide`, or sorry declarations.

No contradiction with paper X was found. The alternative route remains limited
to characteristic zero; X lines 4892–4901 still require the weight-by-weight
passage, and X lines 4830–4832 include a stronger characteristic range.


Validation for #158: both dependency cache commands succeeded. Newly used
TauCeti dependencies were restored with `lake --no-build build`, with no
Mathlib or TauCeti source compilation. `nice -n 10 lake build` passed after
rebasing onto the main branch containing arcA #124 (21,943 jobs); both new
modules have no warnings. The proof-dependency audit of connected injectivity,
vector differentiation bijectivity, and the identities and bijectivity of the
first-cohomology map reports only `propext`, `Classical.choice`, and `Quot.sound`,
without `sorryAx`. Existing project scaffolding warnings remain elsewhere.


The final #158 update also adds `FirstCE.lean`. For any commutative coefficient
ring and trivial Lie module, `lieFirstCohomologyEquivLowDegree` identifies the
actual categorical first cohomology of TauCeti's all-degree CE complex with its
low-degree cocycle quotient. `firstCohomologyCEDifferentiation` therefore targets
the actual all-degree complex. Connected finite-type affine groups in
characteristic zero have injective differentiation on actual first rational
cohomology, both into the low-degree quotient and into actual categorical CE
cohomology. `vectorFirstCohomologyCE_bijective` and
`vectorFirstCohomologyCEEquiv` prove the vector-group first comparison with this
actual target. Thus the degree-one target bridge is closed; general unipotent
surjectivity and the comparison in higher degrees remain open.

The initial #158 CI run passed, but GitHub found a PLAN.md conflict after arcA's
#168 merged. The update merges main, preserves both workers' ledger entries,
and includes the independently checked categorical bridge. arcA's #173 claims
the next resolution comparison and was checked rather than duplicated.
The new CE and connected-cohomology results also pass the proof-dependency
audit with only `propext`, `Classical.choice`, and `Quot.sound`, no `sorryAx`.


Final #158 validation after adding the categorical CE bridge and merging main
containing #168: `nice -n 10 lake build` passed (21,971 jobs). All three new
modules have no warnings. No new dependency source compilation was needed.


## Continuation: scheme-theoretic jet kernels (PR #202)

`JetKernels.lean` now constructs `jetKernelHopfAlgebra k H N` for any commutative
Hopf algebra over any commutative base ring. Level `N` is the kernel of
`J_(N+1) G → J_1 G`, with `J_1 G` identified on points with `G`. Thus it retains
positive modes through `u^N`; it is not the whole jet group.

- `jetKernelIdeal` is the extension of the first-jet augmentation ideal, and the
  coordinate ring is its actual Hopf quotient. It is of finite type when `H` is.
- `jetKernelPointsEquiv` identifies its points with the reduction kernel over
  every test algebra, including nonreduced algebras. `jetToFirst_points` and
  `firstJetPointsEquiv_reduction` identify reduction with coefficient reduction
  and evaluation at zero.
- `jetKernelTruncation`, `jetKernelTruncation_inclusion`, and
  `jetKernelTruncation_points` restrict genuine jet truncations to the coordinate
  kernels. `jetKernelPointsInclusion_naturality` checks coefficient naturality.
- `jetKernelLieEquiv` identifies the intrinsic tangent Lie algebra with the
  kernel of the first-jet differential. This does **not** yet identify that
  differential kernel with truncated positive currents.

`ArcKernelJets.lean` connects this construction to arcs:

- `jetProjection_surjective` proves positive-jet lifting for formally smooth
  `H`, using completeness of power series for the positive power of `(u)` and
  the formally smooth lifting theorem. This holds over every test algebra.
- `firstJetProjection_ker` identifies the source with the usual evaluation-zero
  kernel `K₁`. `arcKernelJetProjection_surjective` restricts the lifting to `K₁`.
- `arcKernelJetProjection_ker` identifies its kernel with `K_(N+1)` inside `K₁`.
  `arcKernelQuotientEquiv` therefore identifies the actual point quotient
  `K₁/K_(N+1)` with the points of the coordinate Hopf kernel. Smoothness is
  essential for the lifting assertion; it is not assumed for the coordinate
  kernel or its point-kernel representation.

Remaining Step B obligations: prove these kernels unipotent for the rank-two
jet groups; identify their intrinsic tangent Lie algebras with the positive
current quotients; prove general unipotent H¹ surjectivity and the all-degree
rational/CE comparison; construct conjugation/rotation equivariance; prove the
group-side Hochschild grading, weightwise stabilization and colimit passage.
The invariant de Rham resolution and its all-degree acyclicity (or compatible
Hochschild–Serre comparisons) remain the obstruction to the comparison itself.
None of these missing results is supplied as a theorem hypothesis or a sorry.
The existing vector-group H¹ bijectivity and Lie-side stabilization still do not
close this gap. Lemma 7.9 remains unproved.

arcA's open #173 (“construct comodule resolution comparison”) was checked and
left untouched. No new axioms, `native_decide`, or sorry declarations are added.
No contradiction with X was found: lines 4892–4901 require the fixed-weight
passage, and lines 4830–4832 include characteristics beyond the characteristic-zero
comparison route. The present kernel constructions themselves work over arbitrary
commutative base rings, subject only to formal smoothness for quotient surjectivity.

Validation for #202: both required cache-fetch commands succeeded. After rebasing
onto `e85cf68f9`, the dependency-only `--no-build` check passed (21,806 jobs),
without Mathlib or TauCeti source compilation. `nice -n 10 lake build` passed
(22,553 jobs), including both new modules without warnings. `nice -n 10 lake lint`
passed with generated imports covering every module. The proof-dependency audit
of the coordinate algebra, truncation identities and naturality, point-kernel
and tangent-kernel equivalences, coefficient-reduction identity, smooth jet and
arc-kernel lifting, the higher-kernel identity and `arcKernelQuotientEquiv`
reports only `propext`, `Classical.choice`, and `Quot.sound`, without `sorryAx`.


PR #189 merged only the tiny claim commit: a lease-protected push of the tested
implementation was rejected, and the shell then incorrectly continued to ready
and auto-merge the claim. The implementation commits were preserved and moved
to replacement PR #202 from current main. The earlier PR body was corrected;
no comparison result was merged by that claim-only PR.


## Continuation: the first congruence layer and its actual H¹ comparison (PR #212)

`FirstJet.lean` proves that the **whole** scheme-theoretic first congruence
kernel `ker(J₂G → G)` has coordinate Hopf algebra
`SymmetricAlgebra k (Bialgebra.CotangentSpace k H)`. This is a genuine
bialgebra equivalence, recovered from a natural group-functor isomorphism by
fully faithful Yoneda. It holds for arbitrary commutative base rings, without
smoothness, and on all test algebras, including nonreduced ones. Without a
finite projective cotangent hypothesis this is the displayed symmetric-algebra
statement; it does not assert a locally free tangent bundle.

- `secondJetCoefficientEquiv` identifies `R[u]/u²` with dual numbers, and
  `secondJetPointsEquiv_reduction` checks the constant-term reduction square.
- `firstJetKernelTangentEquiv`, `firstJetKernelDerivationEquiv` and
  `firstJetKernelCotangentEquiv` identify the actual kernel points with the
  additive tangent group, counit-valued derivations and cotangent functionals.
- `firstJetKernelCotangentEquiv_apply` computes this identification by extracting
  the coefficient of `u`; `firstJetKernelCotangentEquiv_naturality` proves
  coefficient naturality. `firstJetKernelVectorEquiv` is the resulting actual
  coordinate Hopf-algebra equivalence.

`FirstJetComparison.lean` then transports the **existing differentiation map**,
not just the isomorphism types of its source and target:

- `coordinatePrimitiveEquiv` and `coordinateTangentEquiv` transport primitives
  and intrinsic tangent Lie algebras along any coordinate bialgebra equivalence.
- `vectorModelDifferentiationEquiv_eq` identifies the transported perfect pairing
  with `primitiveDifferentiation`. `vectorModelFirstCohomologyCE_bijective`
  proves bijectivity into actual categorical CE H¹ for any finite vector-group
  coordinate presentation in characteristic zero.
- `firstJetKernelTangentLinearEquiv` identifies intrinsic tangents of the first
  kernel with the original tangent **module**, and
  `firstJetKernelTangentIsAbelian` proves the source bracket is zero. This is
  the first positive current layer `u Lie(G)/u² Lie(G)`; it is not a Lie
  equivalence with the possibly nonabelian original `Lie(G)`.
- `firstJetKernelPrimitiveDifferentiation_bijective`,
  `firstJetKernelFirstCohomologyDifferentiation_bijective`, and
  `firstJetKernelFirstCohomologyCE_bijective` prove the first-layer comparison for
  every finite-type `H` over a field of characteristic zero, with no extra
  connectedness or smoothness assumption. The last result targets the actual
  all-degree CE complex. `firstJetKernelFirstCohomologyCEEquiv` packages it.

Scope decision: the initial claim covered general jet tangent/current
identification and structure. The available Weil-restriction API does not
supply a general jet tangent theorem; this increment closes its first
congruence layer and proves H¹ bijectivity there. It does **not** identify the
intrinsic tangents of higher jet kernels with all positive current quotients,
prove their unipotence, or prove H¹ surjectivity for noncommutative unipotent
groups. In particular the first-layer result is not an induction through the
jet tower. It also does not prove the higher-degree comparison even for vector
groups, group-side rotation grading/stabilization, conjugation equivariance or
the rational-cochain colimit passage. The all-degree invariant de Rham
resolution and its acyclicity, or a compatible pair of Hochschild–Serre
comparisons, remain unconstructed. No missing comparison is replaced by a
hypothesis, axiom, or sorry. Lemma 7.9 remains open.

arcA's #173 merged during this continuation. Its new #223 claims concrete K₁
coactions and the fixed/Hochschild comparison; both PR bodies were checked,
and their work was not duplicated. No GitHub comments were posted.
No contradiction with X was found: lines 4892–4901 require the fixed-weight
passage, and lines 4830–4832 include characteristics beyond this
characteristic-zero cohomological comparison. The first-layer coordinate and
tangent constructions themselves are valid over general commutative rings.

Validation: both dependency cache fetches succeeded, and the targeted build of
`FirstJetComparison` passed without warnings. All new comparison statements,
coordinate and tangent equivalences and naturality pass the axiom audit with
only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx`. No Mathlib or
TauCeti source was compiled. Final `nice -n 10 lake build` passed after rebasing onto `68cb9c950`
(23,173 jobs), and `nice -n 10 lake lint` passed with generated imports covering
every module. The two missing local-instance docstrings found by the first lint
run were added before the final successful build and lint.


## Continuation: equivariant de Rham complex and Maurer–Cartan cochain map (PR #244)

Four new modules under `ExoticS4/Lib/ArcGroup/Unipotent/` build the two core
pieces of the choice-free all-degree rational/CE comparison, without new axioms,
`native_decide`, or `sorry`:

- `DeRhamContraction.lean` constructs interior multiplication `deRhamContraction`
  on `ExteriorAlgebra S Ω[S⁄k]` for any commutative `k`-algebra `S` and derivation
  `δ : Derivation k S S`, proving integer form degree `-1`, odd Leibniz rule,
  anticommutativity, `deRhamContraction_self`, Cartan's formula `deRham_cartan`,
  commutator identity `deRhamLieDeriv_deRhamContraction`, and covariant naturality
  `map_deRhamContraction`.
- `PolynomialDeRham.lean` constructs the explicit `k`-linear Poincaré contracting
  homotopy `radialHomotopy` on `ExteriorAlgebra (MvPolynomial σ k) Ω[MvPolynomial σ k⁄k]`
  for arbitrary (possibly infinite) variable sets `σ` in characteristic zero via
  the internal total-degree decomposition `radialPiece_isInternal`, proving
  `extDeriv_radialHomotopy_add_radialHomotopy_extDeriv`,
  `extDeriv_radialHomotopy_add_radialHomotopy_extDeriv_of_pos`, and
  `polynomial_ker_le_constants_sup_range`.
- `HopfDeRham.lean` lifts comultiplication `Δ : A → A ⊗[k] A` to a right `A`-coaction
  `deRhamCoactAlgHom` on `ExteriorAlgebra A Ω[A⁄k]` commuting with `extDeriv` and
  natural in bialgebra morphisms `f : A →ₐc[k] B`. Each homogeneous form piece
  `grading k A n` is a right `A`-comodule and a relative `(A, A)`-Hopf module;
  for any flat commutative Hopf algebra `A` over `k`, Hopf–Galois descent
  (`deRhamCofreeComoduleHom`, `deRhamCofreeComoduleInv`) identifies `grading k A n`
  with the cofree comodule `invariantForms k A n ⊗[k] A`, yielding positive-degree
  Hochschild acyclicity `exactAt_deRhamGrading` in every form degree.
- `InvariantFormsCE.lean` constructs the Lie algebra homomorphism
  `rightInvariantDerivation : TangentLie k A →ₗ⁅k⁆ Derivation k A A`
  (`a ↦ -∑ d(a₍₁₎) a₍₂₎`) over any commutative bialgebra `A` without antipode,
  proves equivariance of contraction and Lie derivative on `Ω`, constructs the
  all-degree Maurer–Cartan cochain map `invariantFormToCE` /
  `invariantFormsToCECochainMap` into `TauCeti.LieModule.Cohomology.cochainComplex`,
  proves naturality `invariantFormToCE_map` along any `f : A →ₐc[k] B`, and proves
  degree-one sign agreement `oneCochainEquiv_invariantFormToCE_primitive` sending
  `-dp` to `primitiveDifferentiation k A p`.

Remaining for Step B:
1. Basis bijectivity of `invariantFormToCE` for finite polynomial models and
   assembly of the Hochschild–de Rham double complex `C^p_Hoch(A, Ω^q_{A/k})`
   quasi-isomorphisms, plus polynomial exponential coordinates for general
   finite-type unipotent groups in characteristic zero.
2. Explicit polynomial coordinates, unipotence, and `u sl₂[u]/u^{N+1}` tangent
   Lie algebra identification for `SL₂` and `PGL₂` (`2 ≠ 0`) congruence jet kernels.
3. Group-side conjugation and loop-rotation weight projectors, fixed-weight
   Hochschild stabilization, and combination with Step C and Step A.

## Continuation: comparison for finite polynomial Hopf algebras (PR #334)

`PolynomialFormsBasis.lean` proves that the Maurer–Cartan map
`invariantFormToCE` is bijective in every degree when the coordinate algebra
admits a finite-variable polynomial presentation. The proof pairs wedges of
coordinate differentials with increasing tuples of the dual tangent basis.

`DeRhamResolution.lean` proves that the equivariant de Rham complex is an
injective resolution of the trivial rational comodule. Cofree descent supplies
termwise injectivity, and the polynomial Poincaré homotopy supplies exactness.
The existing standard resolution comparison gives a chain homotopy equivalence
between the actual Hochschild and tangent Chevalley–Eilenberg complexes and an
isomorphism on cohomology in every degree. This route replaces the unfinished
first-quadrant double-complex draft.

`polynomialHopfFirstCohomologyCE_bijective` proves bijectivity of the existing
degree-one differentiation map. A primitive with zero tangent derivative has
zero invariant differential by Maurer–Cartan injectivity. It is therefore
constant, and its counit forces it to vanish. Equality of finite dimensions
from the all-degree comparison then gives surjectivity.

The polynomial presentation is an explicit hypothesis. Establishing it for
the rank-two finite congruence kernels and identifying their Lie algebras with
positive truncated currents remain open. The chain homotopy equivalence uses
injective resolution comparison, and its induced naturality under truncation,
rotation and constant conjugation still needs a proof. Its identification
with differentiation in degree one also remains open, although actual
differentiation is now proved bijective. ArcA's #345 completed Step A and
#359 claims group-side weight stabilization.

X lines 4830–4832 include positive characteristic. The comparison here uses
the characteristic-zero polynomial Poincaré lemma. X lines 4898–4909 in the
local text still require a weightwise passage from jets to arcs. No
contradiction with the paper was found.

PR #334 also establishes `sl2JetKernelPolynomialEquiv` for the entire
scheme-theoretic finite `SL₂` congruence kernel. Over any test algebra, the
positive coefficients of the upper-left, upper-right and lower-left entries
give free coordinates. The upper-left entry reduces to one and is a unit, so
the determinant equation determines the lower-right entry. Naturality in the
test algebra gives the coordinate algebra equivalence with
`MvPolynomial (Fin 3 × Fin N) k`. The actual coordinate truncation preserves
the corresponding polynomial generators.

In characteristic zero, `sl2JetCochainHomotopyEquiv`,
`sl2JetCohomologyCEIso`, and `sl2JetFirstCohomologyCE_bijective` instantiate
the comparison and differentiation on these finite kernels. The comparison
currently targets their intrinsic tangent Lie algebras. Identifying those
Lie algebras with truncated positive currents, transferring the result to
`PGL₂`, and proving equivariance of the all-degree comparison remain open.

## Continuation: étale transfer to the finite PGL₂ kernels (PR #384)

`EtaleJetKernels.lean` proves that a formally étale homomorphism of affine
groups induces a natural isomorphism of finite congruence-kernel group
functors. The kernel of constant coefficient reduction on the truncated
series ring is nilpotent. Infinitesimal lifting then gives a unique lift of
each kernel point reducing to the identity. The point isomorphism commutes
with the actual jet truncation maps and is represented by a Hopf algebra
equivalence. The module also shows that the matrix of every finite SL₂
congruence point differs from the identity by a nilpotent matrix.

`PGL2JetComparison.lean` uses the finite central isogeny and Cartier's
theorem to prove étaleness in characteristic zero. The Hopf equivalence
`pgl2JetKernelEquivSL2` transfers the finite polynomial coordinate
presentation. It gives actual first-cohomology differentiation bijectivity
and the all-degree rational/CE cohomology isomorphism at each finite
PGL₂ jet level. The formal étale lifting matches the step at X lines
4910–4913. The proof here is in characteristic zero.

The finite CE targets remain the intrinsic tangent Lie algebras of the
congruence kernels. The bracket-preserving identifications with positive
truncated currents and conjugation/rotation equivariance of the all-degree
comparison are still needed to apply Step C on each fixed weight. The
pointwise nilpotence statement does not by itself establish the comodule
unipotence property. ArcA's weightwise passage is tracked in #359. There
are no new sorry declarations or ad hoc axioms in either finite comparison.

## Continuation: tangent Lie algebras of finite congruence kernels (PR #397)

`WeilTangent.lean` proves that the universal evaluation underlying Weil
restriction is a bialgebra morphism. Its differential preserves the
convolution bracket. Base change of the dual numbers identifies
identity-reducing points on both sides, and extracting their infinitesimal
components proves that this differential is bijective.

`jetTangentLieEquiv` specializes this result to the full jet group over
`k[u]/u^(N+1)`. First-jet reduction is evaluation at zero on the
coefficient-valued tangent algebra. The resulting
`jetKernelTangentPositiveEquiv` identifies the intrinsic congruence-kernel
tangent with derivations whose values vanish at zero. These comparisons
work over any commutative base.

`RankTwoJetTangent.lean` identifies this algebra for `SL₂` with
trace-zero matrices over `k[u]/u^(N+1)` whose entries vanish at zero.
It transports the identification to `PGL₂` in characteristic zero
using the coordinate bialgebra equivalence of #384.

`CurrentJetTangent.lean` compares `CurrentJet k (N+1)` with truncated
trace-zero matrices by coefficient reduction. On a degree-`m` standard
basis current it gives the corresponding matrix multiplied by `u^m`.
Reduction to constant matrices agrees with the actual current-jet
truncation to `CurrentJet k 1`. Both intrinsic kernel Lie algebras
identify with the positive current quotient, so the absolute rational/CE
cohomology comparison now has that quotient as target in every degree.

PR #359 proves group and Lie stabilization in each rotation weight and
gives the assembly theorem. Equivariance of the finite rational/CE
comparison for loop rotation and constant conjugation, and its descent
to the relative complex, remain to supply the quasi-isomorphism in #359.

## Continuation: naturality of the absolute comparison (PR #425)

`ComparisonNaturality.lean` constructs compatible pullbacks of the
augmented cofree and de Rham resolutions after corestriction. Along a
bialgebra equivalence, corestriction is an equivalence of comodule
categories and transports the resolution of the trivial comodule.
Uniqueness up to homotopy compares the two composites. Taking fixed
vectors preserves that homotopy, and the maps on fixed cofree terms
and invariant forms give the actual Hochschild and intrinsic tangent CE
pullbacks. The existing polynomial Hopf cohomology comparison is
therefore natural under bialgebra equivalences in every degree.

To obtain the relative fixed-weight comparison of #359, the rotation and
constant-conjugation actions on both sides must be identified through
these pullbacks and the current-mode equivalence in #397. The invariant
positive-current complex must then be related to the relative CE weight
complex to supply `FiniteJetWeightComparison`.
