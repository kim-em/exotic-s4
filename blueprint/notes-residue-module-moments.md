# Lemma F:4.3 with coefficients in a module

Lemma F:4.3 (F l.2418-2442) asserts that for `f = F/D^a` with coefficients in an
`R`-module `M`, the `n = a·deg D` moments `Res_D((u - z_{i0})^j f du)`, `0 ≤ j < n`,
determine the class of `f` modulo `M^_D` (F l.2424-2426). The proof (F l.2436-2442)
reduces this to the scalar case: the pairing `(A, B) ↦ [u^{n-1}] rem(AB, D^a)` on
`R[u]/(D^a)` is perfect, the polynomials `(u - z_{i0})^j` form a second basis by a
unitriangular change, and tensoring the inverse of the pairing with `M` recovers the
class from its moments, for arbitrary `M` and including at a multiple root.

[ResidueModuleMoments.lean](../ExoticS4/Lib/Algebra/ResidueModuleMoments.lean) proves this
over any commutative ring `R`, for any monic `D`, any `a : ℕ`, any `z : R` and any
`R`-module `M`. The class of a numerator modulo `D^a` is an element of
`M[u]/D^a M[u] = R[u]/(D^a) ⊗_R M`.

- `shiftedPowBasis`: the classes of `(u - z)^j`, `0 ≤ j < n`, form a basis of
  `R[u]/(D^a)` (F l.2439-2440). They span because `u^k` is an integral combination of
  `(u - z)^i`, `i ≤ k`; a spanning family of `n` vectors in a free module of rank `n` over a
  commutative ring is a basis (surjective linear maps `R^n → R^n` are bijective).
- `residueMoments_bijective_scalar`: the scalar moment map
  `A ↦ ([u^{n-1}] rem((u - z)^j A, D^a))_{j < n}` from `R[u]/(D^a)` to `R^n` is bijective.
  It is the perfect residue pairing `residuePairing_isPerfPair` followed by the coordinates
  in the dual basis of `shiftedPowBasis`.
- `totalResidueCoeff`: the total residue with coefficients in `M`, the last-coefficient
  functional on `R[u]/(D^a)` tensored with `M`.
- `residueMoments`: the moment map `R[u]/(D^a) ⊗_R M → M^n`,
  `A ↦ (Res_D((u - z)^j A))_{j < n}`; `residueMoments_mk_tmul` evaluates it on `[F] ⊗ m` as
  `totalResidue D a ((u - z)^j F) • m`.
- `residueMoments_bijective`: the moment map is bijective for every `R`-module `M`. It is the
  scalar moment isomorphism tensored with `M`, followed by `R^n ⊗_R M ≅ M^n`.

The injectivity part of the scalar statement was available before as
`dvd_of_totalResidue_sub_C_pow_eq_zero` in `Lib/Algebra/Toolkit.lean`; the new content is
surjectivity and the passage to arbitrary coefficient modules.

Still open for Lemma F:4.3: the `D`-adic expansion in the completion `M^_D` for an arbitrary
`M`, and the identification of `M^_D` modulo `D^a M^_D` with `R[u]/(D^a) ⊗_R M` (finite
since `D` is monic), which together turn the present statement into the paper's statement
about classes of `f ∈ L_D(M)`. No existing declaration consumes the module statement yet.
