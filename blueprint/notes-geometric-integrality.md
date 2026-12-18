# Geometrically integral algebras (Proposition 14.2)

In the proof of Proposition 14.2, paper X, lines 8319–8324, the scalar match ring is a tensor
product of arc algebras: "the product of their smooth geometrically integral ordinary charts is
geometrically integral. In particular A is a domain. [...] Passing to the union and taking the
indicated ordinary localizations preserve the assertion." This note records the commutative
algebra behind these sentences.
[Geometric integrality](../ExoticS4/Lib/Algebra/GeometricIntegrality.lean)

`Algebra.IsGeometricallyIntegral k A` says that `A ⊗[k] L` is a domain for every field `L` over
the field `k`. Mathlib has the notion only for morphisms of schemes and the reduced analogue
`Algebra.IsGeometricallyReduced` for algebras. The main statement,
`IsGeometricallyIntegral.isDomain_tensorProduct`, is that `A ⊗[k] B` is a domain for every
`k`-algebra `B` that is a domain. It reduces to Tau Ceti's
`isDomain_tensorProduct_of_isDomain_tensorProduct_isAlgClosed`: `B` embeds in its fraction
field, tensoring with `A` over the field `k` preserves injectivity, and the field case follows
from one algebraic closure. Consequently geometric integrality can be tested on one algebraic
closure (`isGeometricallyIntegral_iff_isDomain_algebraicClosure`), and a geometrically
integral algebra is a domain (`IsGeometricallyIntegral.isDomain`).

The closure properties used in the proof are:

- `IsGeometricallyIntegral.tensorProduct`: `A ⊗[k] B` is geometrically integral when `A` and
  `B` are, by `(A ⊗ B) ⊗ L ≅ A ⊗ (B ⊗ L)`;
- `IsGeometricallyIntegral.of_injective`: subalgebras of geometrically integral algebras are
  geometrically integral;
- `IsGeometricallyIntegral.of_isLocalization`: a localization at a submonoid of nonzero
  divisors is geometrically integral, since `S⁻¹A ⊗ L` is a localization of `A ⊗ L`;
- `IsGeometricallyIntegral.of_iSup_eq_top`: the union of a nonempty directed family of
  geometrically integral subalgebras is geometrically integral.

Open: the smoothness of the ordinary charts and the jet-scheme statement of X lines 8322–8323
(finite-order jets of a smooth chart are locally iterated affine bundles, with injective
transition pullbacks) are not treated. No declaration consumes these results yet; the
assembly of Proposition 14.2 (IV.13) is open.
