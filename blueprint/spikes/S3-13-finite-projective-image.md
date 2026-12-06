ORIGINAL VERDICT: REPAIR. The individual group criterion and the bar 12 link-zone word test pass. Realizing its hypotheses at the marking test points of unbounded field size remains open.

The [S3-13 follow-up](S3-13-large-field-words.md) gives a mathematical word test in all sufficiently large test degrees using the existing split meridians and fixed-point counting.

## Quantifiers and the bar 12 test

X l.1537–1551 takes any prescribed finite number of test points, allows additional nonempty open restrictions, and needs the individual image in every zone of each selected point over sufficiently large finite fields. The Lean criterion works for any field with a basis over its prime field of positive characteristic and any group representation into SL₂. It assumes actual words yielding both opposite transvections for every basis parameter in a common basis of the two-dimensional representation. The words may depend on the point and the parameter. Their lifts may have either sign. The subgroup of parameters in each root direction is additive and therefore a prime-field subspace. This recovers the two full root subgroups. Elementary generation gives the projective surjection and the center calculation gives the word for each determinant-one matrix up to sign. [Uniform criterion](../../ExoticS4/Paper/Characters/FiniteProjectiveImage.lean)

The one tested point is the bar 12 link zone of X l.1497–1503, on the signed residue branch of X l.1009–1027, 1353–1376. In the marked link presentation the images of `u`, `v` and the crossing-circle meridian `m = μ_J` are respectively (2,0;0,21), (22,1;21,1) and (30,10;15,31) over F₄₁, in row order. The bar 12 exponent uses `20173 ≡ 13 (mod 42)`, so the signed filling power at this point is the one at the periodic twist-13 reference point. The mod-41 basis is {1}. The geometric identification of this presentation with the embedded vertex group is part of the C7 handoff. [Marked representation](../../ExoticS4/Spikes/LinkGram.lean) · [Periodic specialization](../../ExoticS4/Spikes/U04Periodic.lean)

| Word in the link group | Its matrix over F₄₁ |
|---|---|
| v⁻¹ u v m⁻¹ u m² v⁻¹ | (1,1;0,1) |
| v u (v⁻¹)³ m⁻¹ | (1,0;1,1) |

Lean evaluates both words on the presentation and applies the uniform theorem. To treat this specialization as a full point of the model at X l.1525–1529 would first require the active companion matrix for `r` over the same field. At X l.991–1006 its eigenvalue squared has order 20173. The eigenvalues of a matrix in SL₂(F₄₁) lie in the field of order 41², whose multiplicative group has order 1680. Thus this particular field cannot carry the full active companion. Over a larger field the unchanged link matrices and all their words still have entries in F₄₁, so their images lie inside the proper copy of PSL₂(F₄₁). For example the projective class of an upper transvection with parameter outside F₄₁ has neither lift defined over F₄₁. A different link point is needed there. [Word certificate](../../ExoticS4/Spikes/Bar12ProjectiveImage.lean)

## How a larger-field point could supply the words

Let F = F_{ℓ^d}. Suppose that in one common matrix basis the zone has words with projective images represented by D = diag(a,a⁻¹), U(u₀) and L(v₀), with u₀v₀ ≠ 0. If a² generates F over Fℓ, then conjugating the upper word by D^i and the lower word by D⁻ⁱ for 0 ≤ i < d gives parameters a^{2i}u₀ and a^{2i}v₀. Each list is a prime-field basis because the powers of an element of degree d form a basis and the respective scalar is nonzero. The root recovery lemma applies independently to the two lists, after which the projective criterion can use any common basis. A split word whose squared trace generates F satisfies the needed field condition since its squared trace is a² + a⁻² + 2.

These hypotheses are possible algebraically in arbitrarily large odd fields. A primitive a has a² of order (|F|−1)/2, greater than √|F|−1, the upper bound on the order of an element in a proper subfield. Taking u₀ = v₀ = 1 gives the required matrices. For the actual zone, the split generating word and the two root words must occur at the same point in the requested open. In particular the root words have trace square 4 and must be noncentral. The open and order conditions of X l.1529–1536 do not exhibit these words. This calculation supplies a sufficient additional word test. To use this in place of Dickson, each specified nonempty marking open would need to contain points of arbitrarily large degree with these word evaluations. This existence remains open for the residue pin.

## Readiness

The uniform root-word criterion advances from TRL 2 to 5 as a Lean implication. The bar 12 link-zone test advances from TRL 2 to 5 for this representation alone. The unbounded-field replacement for the Dickson step stays at TRL 2, the formal I.24 test-point handoff stays at TRL 2, and the joint C7 geometric handoff stays at TRL 4. The fixed-field computation does not contradict X l.1537–1551, which uses sufficiently large fields of the full model. [PLAN](../../PLAN.md)
