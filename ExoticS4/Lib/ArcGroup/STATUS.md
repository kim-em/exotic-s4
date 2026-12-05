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
| Skeleton field `AnnularTheory.lemma_7_9` uses the genuine cohomology | `Paper/Annular.lean` |
| Statement `RelativeCurrentCohomologyVanishes k` (step C below) | `CurrentCohomology.lean` |

Lemma 7.9 itself is **not proved**.

## Route (characteristic zero)

The paper's proof (X l.4833-4909) uses coherent cohomology of lattice varieties and ind-schemes.
We use an algebraic route instead. Write `G` for `SL₂` or `PGL₂`, `𝔤 = 𝔰𝔩₂`, `L⁺G = G[[u]]`,
`K₁ = ker(L⁺G → G)` and `𝔫 = u 𝔤[u]`.

**Step W (weights).** Loop rotation `u ↦ t u` makes `O(L⁺G)` and its Hochschild complex
`ℕ`-graded; the weight `w` part only involves the jet group `J_N G` for `N > w`. Weight 0 is the
Hochschild complex of `G`, already known to be acyclic in positive degrees. So it is enough to
show that each weight `w > 0` part is acyclic. This is the paper's fixed-weight stabilisation
(X l.4892-4901), and is why finite jet groups (whose cohomology is nonzero) do not obstruct.
Needed: the `𝔾ₘ`-action on the arc Hopf algebra (Tau Ceti has coordinate changes acting on arcs,
`LoopGroup/CoordinateAction`), and that the Hochschild complex of a colimit Hopf algebra is the
colimit of Hochschild complexes.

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

Formalisation plan for step C:

1. Work with the truncations `𝔫_N = 𝔫 / u^{N+1}` (finite-dimensional), or directly with
   alternating maps on `u 𝔤[u]`; cochains of weight `≤ N` agree.
2. Define `∂` on alternating forms. Either through `ExteriorAlgebra` and
   `CliffordAlgebra.contractLeft`, or as an explicit sum over the modes `x_a u^j`.
3. Prove the Laplacian identity (order-two argument, or a direct mode computation).
4. Deduce exactness of the relative complex. With full-dual cochains the complex is the product
   over `w` of the weight parts, so weightwise homotopies assemble.

## Characteristic p

X uses Lemma 7.9 in good odd characteristic as well. The route above is characteristic zero
only (steps A and B both fail in characteristic `p`). Not addressed.

## Downstream use

Degree 2 (X l.4915, via (7.5)) and degree 4 (X l.5053, Lemma 8.2), for `PGL₂[[u]]`.
