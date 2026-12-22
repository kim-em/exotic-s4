# Tor of the restricted meridian algebra against the counit

In the proof of Theorem F:6.1 the Tor page of the gluing of the meridian caps is
`Tor^{E^{⊗r}}((E^{⊗r})_{[A]^*}, k)`, with `k` carrying the counit action (F l.≈4045-4049), and
the paper concludes that Tor vanishes in positive length and has dimension `∏ᵢ dᵢ = |det A|` in
length zero (F l.≈4053-4055). `MeridianTor.lean` proves the module-theoretic input (freeness of
the restricted algebra and the length-zero quotient). This file states the conclusion with
Mathlib's Tor functor.

For a commutative ring `S`, `Tor_n^S(X, Y)` is Mathlib's `Tor' (ModuleCat S) n`, the left-derived
functors of `- ⊗_S Y` evaluated at `X`; the counit module is `k` regarded as an `S`-module along
an augmentation `ε : S →ₐ[k] k`. Proved, for commutative algebras over a commutative ring `k` in
one universe:

- `Tor_{n+1}^S(X, Y) = 0` for `X` free over `S`, and `Tor_0^S(X, Y) ≃ X ⊗_S Y`;
- for an `S`-algebra `C`, `Tor_0^S(C, k_ε)` has the `k`-dimension of `C ⧸ ⟨ker ε⟩`;
- for `φ : A →ₐ[k] A'` with `A'_φ` free and an isomorphism `σ : B ≃ₐ[k] B'` with
  `ε_{B'} ∘ σ = ε_B`: `Tor_{n+1}^{A ⊗ B}((A' ⊗ B')_{φ ⊗ σ}, -) = 0`, and
  `Tor_0^{A ⊗ B}((A' ⊗ B')_{φ ⊗ σ}, k_{ε_A ⊗ ε_B})` has the `k`-dimension of `A' ⧸ ⟨φ(ker ε_A)⟩`;
- on the Laurent factor `k[ℤ^r]` with `φ = [M]^*` and `det M ≠ 0`: Tor vanishes in positive
  length and `Tor_0` has dimension `|det M|` (for nontrivial `k`), equal to `∏ᵢ dᵢ` when
  `M = P · diag(d₁, …, d_r) · Q` with `P, Q ∈ GL_r(ℤ)`.

Open, as in `MeridianTor.lean`: only pullbacks of the form `φ ⊗ σ` are covered; the action of the
Smith changes on the Hopf factor, the identification `E = k[t^{±1}] ⊗ H`, the choice of `σ`, the
regrouping of the factors and the bigrading are not formalized. Mathlib's comparison `Tor ≅ Tor'`
(deriving in the other variable) is not available and is not used.

[Tor statements](../ExoticS4/Paper/LoopSurgery/MeridianTorFunctor.lean)
