# Arc groups and X Lemma 7.9: status and plan

Paper X = "Exotic four-spheres detected by Khovanov homology". Lemma 7.9 (X l.4830-4832):
the rational cohomology of `SL₂[[u]]` and (char ≠ 2) `PGL₂[[u]]` with trivial coefficients is `k`
in degree 0 and vanishes in positive degrees.

## Done

| What | Where |
|---|---|
| Arc Hopf algebras `SL2Arc k`, `PGL2Arc k` (Tau Ceti positive loop Hopf algebras) | `Basic.lean` |
| `rationalCohomology`, `PositiveCohomologyVanishes`, statement `CohomologyOfRankTwoArcs k` | `Basic.lean` |
| `H⁰ = k` for every bialgebra (`rationalCohomologyZeroIso`) | `Basic.lean` |
| Constant groups `SL₂`, `PGL₂` have no higher cohomology in char 0 | `Basic.lean` |
| Group functor `J^g`, `constDetSubgroup`, `scalarTorus` | `Jg.lean` |
| Theorem `AnnularTheory.lemma_7_9` supplies the characteristic-zero PGL₂ clause | `Paper/Annular.lean` |
| Step A: Shapiro's lemma for comodule cohomology and chain homotopy equivalence / quasi-isomorphism from `cochainComplex k O(L⁺G) k` to constant-group-invariant Hochschild cochains `(O(K₁)^{⊗•})^G` (`arcStepAHomotopyEquiv`, `arcStepACohomologyIso`, plus `SL₂` and `PGL₂` in char 0) | `Reduction/` (see its `STATUS.md`) |
| Step W: finite jet pullbacks, fixed-weight stabilization, and the passage to the arc complex | `Reduction/JetWeights.lean`, `Reduction/JetWeightComparison.lean` |
| Step B: all-degree finite comparisons on invariant weights for both rank-two groups | `Reduction/RankTwoRelativeComparison.lean`, `Reduction/RankTwoArcCohomology.lean` |
| Step C: `relativeCurrentCohomologyVanishes : RelativeCurrentCohomologyVanishes k` for `k` a field of characteristic zero | `CurrentCohomology.lean` (statement), `RelativeVanishing.lean` (proof) |
| Codifferential `∂` of a cobracket; the cobracket of `𝔰𝔩₂[u]` | `Codifferential.lean`, `Cobracket.lean` |

The characteristic-zero case of Lemma 7.9 is proved by `cohomologyOfRankTwoArcs` in
`Reduction/RankTwoArcCohomology.lean` over any characteristic-zero field.

## Route (characteristic zero)

The paper's proof (X l.4833-4909) uses coherent cohomology of lattice varieties and ind-schemes.
We use an algebraic route instead. Write `G` for `SL₂` or `PGL₂`, `𝔤 = 𝔰𝔩₂`, `L⁺G = G[[u]]`,
`K₁ = ker(L⁺G → G)` and `𝔫 = u 𝔤[u]`.

**Step W (weights).** Rotation by `u ↦ 2u` distinguishes the nonnegative weights in
characteristic zero. The coefficient of degree `j` of the universal kernel arc has eigenvalue
`2 ^ j`. These coefficients generate the coordinate algebra. A coefficient of degree at most
`N` pulls back from the finite kernel `K₁/K_{N+1}`, and the finite pullbacks are injective for
formally smooth groups. Pure tensors add weights. Thus every weight-`w` kernel cochain pulls
back from every cutoff `N ≥ w`, and every cochain pulls back from some finite cutoff. The fixed
cochains retain this decomposition by the Reynolds retraction, which commutes with rotation.
This formalizes the coefficient cutoff and direct sum in X lines 4898–4909 of the local text.
The vanishing argument uses acyclicity in the stabilized weight pieces.

**Step A (reduction to `K₁`).** `L⁺G = K₁ ⋊ G` (`ker_positiveLoopEvalZero`,
`constantPositiveLoop`) and `G` is linearly reductive, so `H^n(L⁺G, k) = H^n(K₁, k)^G`.
Needed: a Hochschild-Serre statement for a semidirect product with linearly reductive quotient.
Tau Ceti has semidirect products of Hopf algebras (`CommHopfAlgCat/SemidirectProduct.lean`) and
the averaging homotopy (`Comodule/Cohomology/Averaging.lean`) but not this statement. Proof
sketch: the Hochschild complex of `O(K₁) ⊗ O(G)` is a double complex; average over `G` using the
normalized integral.

**Step B (unipotent groups).** For the unipotent jet kernels, in characteristic zero,
`H^*(K₁/K_{N+1}, k) = H^*_{CE}(𝔫 / u^{N+1}, k)`, compatibly with `G` and with weights.
Needed: Hochschild cohomology of a unipotent group equals Chevalley-Eilenberg cohomology of its
Lie algebra (Hochschild 1961; Jantzen I.9 in char 0). Tau Ceti has the Chevalley-Eilenberg
complex (`Algebra/Lie/Cohomology`), unipotent groups and an exponential
(`AlgebraicGroup/Unipotent`), but not the comparison. This is the largest missing piece of
infrastructure. Steps A and B together are the statement
`H^*(L⁺G, k) = H^*(𝔤[u], 𝔤; k)` (restricted dual, weight by weight).

**Step C (the Lie algebra computation).** `H^{>0}(𝔤[u], 𝔤; k) = 0`. Stated in Lean as
`RelativeCurrentCohomologyVanishes k` with Tau Ceti's relative Lie algebra cohomology.

## Step C is tractable without Garland-Lepowsky

Identify `𝔫^*` (restricted dual) with `𝔫⁻ = u⁻¹ 𝔤[u⁻¹]` by the residue pairing with the trace
form. On `⋀ 𝔫⁻` let `d` be the Chevalley-Eilenberg differential of `𝔫` and `∂` the Koszul
(homology) boundary of the Lie algebra `𝔫⁻`. Then, on the weight `w` part,

    d ∂ + ∂ d = 2 w - ½ Ω,        Ω = e f + f e + ½ h²  (Casimir of the constant 𝔰𝔩₂).

On `𝔤`-invariants `Ω = 0`, so `∂ / (2 w)` is a contracting homotopy of the weight `w` part of the
relative complex for every `w > 0`. (The same identity gives the Garland-Lepowsky answer for
`H^*(𝔫)`: the isotypic component `V_m` survives only in weight `w = m (m + 2) / 4`.)

Evidence: `laplacian_check.py` verifies the identity, `d² = 0` and `∂² = 0` in exact arithmetic
for all weights `w ≤ 5` (run `python3 -I laplacian_check.py 5`).

Why a proof is short in principle: `d` is an odd derivation and `∂` a second-order operator, so
`d ∂ + ∂ d` has order at most 2 and kills `1`; so do `E` (weight) and `Ω`. The identity therefore
only has to be checked on `⋀¹` and `⋀²`, a computation with the structure constants of `𝔰𝔩₂`.

### Formalisation of step C: state and plan

Everything is done on alternating forms on `L = 𝔰𝔩₂[u]` (`PolyCurrents k`), the full dual, in the
style of Tau Ceti's Chevalley-Eilenberg complex: operators are characterised by their commutation
with interior products `ι_x` (`AlternatingMap.curryLeft`), and identities are proved by induction
on the degree with `AlternatingMap.curryLeft_injective`.

Done:

| What | Where |
|---|---|
| `contract₂ t ω`, contraction with `t : L ⊗ L`; `ι_x` commutes with it | `Codifferential.lean` |
| `codiff δ n`, the codifferential of a cobracket `δ : L → L ⊗ L`, with `ι_x ∂ ω = ι_{δ x} ω - ∂ ι_x ω` (`curryLeft_codiff_succ`) | `Codifferential.lean` |
| `cobracket k`: `δ(z uᵐ) = ½ ∑_{i=1}^{m-1} ∑_a (x_a uⁱ) ⊗ ([z, x^a] u^{m-i})`; `currentCodiff` | `Cobracket.lean` |

| `lie_contract₂`, `lie_codiff`: `[L_x, ∂] = codiff (cocycleDefect δ x)` | `Laplacian.lean` |
| `laplacian δ n = d∂ + ∂d`; its commutators with `ι_x` (`curryLeft_laplacian_succ`, `curryLeft_laplacianDefect_succ`) | `Laplacian.lean` |
| `laplacian_eq_of`: reduction of `d∂ + ∂d = T` to degree one and a tensor identity | `Laplacian.lean` |

`laplacian_eq_of` is the abstract form of the "order at most two" argument, valid on full duals.
Given operators `T` with `ι_x T = T ι_x + U_x` and `ι_y U_x = ι_{u(x,y)} - U_x ι_y`, the identity
`d∂ + ∂d = T` on a family `C` of forms stable under interior products follows from

* (a) `d∂ + ∂d = T` on 1-forms in `C`;
* (b) the tensors `s(x, y) = x · δ y - δ [x, y] - y · δ x - u(x, y)` contract to zero against
  forms in `C`.

For `𝔰𝔩₂[u]`, `C` = forms vanishing on constants, `T = 2 L_E - ½ Ω`:
`u(x, y) = -½ ∑_a ([x^a, x] ⊗ [x_a, y] + [x_a, x] ⊗ [x^a, y])`, (a) says
`bracket(δ(z uᵐ)) = -2 (m - 1) z uᵐ`, and (b) says the antisymmetrisation of `s(x, y)` lies in
`const ∧ L`. Both are verified in exact arithmetic for modes up to 5 by `cocycle_check.py`.

The steps:

1. **Operators.** DONE in `LaplacianOperators.lean`, for any Lie algebra, `E : L → L`, elements
   `e f h` and scalar `c`: `laplacianRHS = 2 L_E - c Ω`, `rhsDefect`, `rhsTensor`, with
   `laplacianRHS_zero`, `curryLeft_laplacianRHS`, `curryLeft_rhsDefect` (the hypotheses `hT0`,
   `hT`, `hU` of `laplacian_eq_of`).
2. **Identity (a)**. DONE: `bracket_cobracket_monomial` and `laplacian_one_eq`
   (`CurrentLaplacian.lean`), using `casAd_sl2` and the invariant Casimir tensor
   (`Sl2Casimir.lean`).
3. **Identity (b)**. DONE in `CobracketCocycle.lean`: `sTensor_modes` (for modes `z uᵐ`,
   `z' uⁿ` with `m, n ≥ 1` the tensor `s` is symmetric), `cocycleDefect_const` (`δ` is
   equivariant for constants), `contract₂_sTensor`, and the full identity
   `currentLaplacian_eq : laplacian (cobracket k) n ω = currentRHS k n ω` for
   `ω ∈ vanishOnConst k n`.
4. **Inverting `L_E`.** DONE in `WeightInverse.lean`: `weightInv s n ω`, with values
   `ω(…) / (s + m₁ + ⋯ + mₙ)` on modes (`weightInv_modes`), built by base change of `ω` to
   `k[T]` (`baseChangeAlt`, from Mathlib's base change of exterior powers), the scaling map
   `z uᵐ ↦ Tᵐ ⊗ z uᵐ` and the functional `Tᵐ ↦ (s + m)⁻¹`. It commutes with `d`
   (`d_weightInv`), shifts `s` under interior products and Lie derivatives along modes
   (`curryLeft_weightInv`, `lie_weightInv`), and `euler_weightInv : L_E (weightInv 0 ω) = ω`
   on forms of positive degree vanishing on constants.
5. **Conclusion.** DONE in `RelativeVanishing.lean`: `codiff_mem_relativeCochains` (`∂`
   preserves relative cochains), `weightInv_mem_relativeCochains`,
   `exists_relativeCochain_d_eq` (a relative cocycle `ω` of degree `n + 1` is
   `d (½ ∂ (weightInv 0 ω))`), and `relativeCurrentCohomologyVanishes`.

Steps A and C are complete (`Reduction/KernelCochains.lean` proves `arcStepAHomotopyEquiv`,
`arcStepA_quasiIso`, and `arcStepACohomologyIso`, plus Shapiro's lemma on actual comodule
cohomology in `Reduction/Shapiro.lean`; see `Reduction/STATUS.md`).
Step W is proved in `Reduction/`. Step B compares `fixedJetWeightComplex k H w w`
with `jetWeightRelativeComplex k (w + 1) w`. The source consists of finite
cochains whose arc pullback is invariant and has weight `w`. The tangent
identification is `Unipotent/CurrentJetTangent.lean`, and
`Reduction/ConstantLieInvariants.lean` checks that mapped invariant cochains
are annihilated by the constant Lie algebra in every degree. The restricted
comparison is a quasi-isomorphism by the finite retraction and Step C in
positive degrees, and by the comparison of scalar cochains in degree zero.

## What steps A and B must deliver, given step C as proved

Step C is proved for the relative Chevalley-Eilenberg complex on the full dual of `𝔰𝔩₂[u]`. The
comparison with the Hochschild complex of the arc Hopf algebra goes weight by weight, and the
operators of the proof respect weights (`weightInv` by `weightInv_modes`; `d` and `∂` because the
bracket and the cobracket are homogeneous). The weight `w` part of the relative cochains is
finite-dimensional, the dual of `(⋀ⁿ(u 𝔤[u]))_w`, and is the part that occurs in step B.

A formulation of step A that does not need a `G`-comodule structure on the cohomology of `K₁`:

* `O(L⁺G) ≅ O(K₁) ⊗ O(G)` as a Hopf algebra (semidirect product), and `O(K₁)` is a
  `O(G)`-comodule algebra by conjugation, so the Hochschild cochains `O(K₁)^{⊗ n}` of `K₁` form a
  complex of `O(G)`-comodules.
* Claim: the Hochschild complex of `O(L⁺G)` with trivial coefficients is quasi-isomorphic to the
  complex of `O(G)`-coinvariants `(O(K₁)^{⊗ •})^G`, when `O(G)` has a normalized invariant
  integral. In group terms: homogeneous cochains on `(L⁺G / G)^{n+1} = K₁^{n+1}` invariant under
  `L⁺G`.
* Proof route: `O(K₁)^{⊗ (n+1)} = O((L⁺G/G)^{n+1})` is a resolution of `k` by comodules induced
  from `G`, which are acyclic for `L⁺G` because `G` is linearly reductive (Shapiro's lemma plus
  `Coalgebra.IsLinearlyReductive.isZero_cohomology_succ`). Needed and not in Tau Ceti: Shapiro's
  lemma for Hochschild cohomology of comodules, and the comparison of two acyclic resolutions.
  Present in Tau Ceti: the averaging homotopy `Comodule.Cohomology.homotopyEquivFixed`, the long
  exact sequence, cofree comodules and their fixed points, corestriction of comodules along a
  coalgebra map.

Step B then identifies the weight `w` part of `(O(K₁)^{⊗ •})^G` with the weight `w` relative
Chevalley-Eilenberg cochains up to quasi-isomorphism (`O(K₁)` is the graded dual of the enveloping
algebra of `u 𝔤[u]` in characteristic zero; the Hochschild complex of `O(K₁)` is the graded dual of
the bar complex, and the Koszul resolution compares it with `⋀(u 𝔤[u])`).

## Characteristic p

X uses Lemma 7.9 in good odd characteristic as well. The route above is characteristic zero
only (steps A and B both fail in characteristic `p`). Not addressed.

## Downstream use

Degree 2 (X l.4915, via (7.5)) and degree 4 (X l.5053, Lemma 8.2), for `PGL₂[[u]]`.
