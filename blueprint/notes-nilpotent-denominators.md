# Denominators congruent modulo a nil ideal

Paper X, end of Section 14 (comparison on the overlap), lines 8414–8415 and 8422–8423. Within a
group of merging colors the differences of weights are nilpotent modulo `(τ)^a`, and the two lists
of denominators are compared modulo `(τ)^a`: "The denominators agree modulo `(τ)`, so inverting
either set makes the other invertible too."

[`NilpotentDenominators`](../ExoticS4/Lib/Algebra/NilpotentDenominators.lean) proves the
algebraic statement behind the first half of this sentence. Let `R` be a commutative ring, `I` an
ideal contained in the nilradical, and `S`, `S'` submonoids such that every element of either is
congruent modulo `I` to an element of the other. Since a unit plus a nilpotent element is a unit,
the elements of `S'` become units in any localization at `S`, and conversely
(`isUnit_algebraMap_of_forall_exists_sub_mem`). Hence `S` and `S'` have the same saturation
(`saturation_eq_of_forall_exists_sub_mem`), an `R`-algebra is a localization at `S` if and only if
it is one at `S'` (`isLocalization_iff_of_forall_exists_sub_mem`), and there is an `R`-algebra
isomorphism `Localization S ≃ₐ[R] Localization S'` (`localizationAlgEquiv`). The underlying
elementwise step is `isUnit_algebraMap_of_sub_mem_nilradical`.

Mathlib has the saturation criterion `IsLocalization.isLocalization_iff_of_saturation_eq` and the
fact that a unit plus a commuting nilpotent is a unit; the congruence criterion is not in Mathlib.

The second half of the passage, "a comparison that is an equivalence on reduction remains one at
order `a`" (X l.8423–8425), is in
[`CollisionReduction`](../ExoticS4/Lib/Gluing/SweepAlgebra/CollisionReduction.lean)
(`collision_pow_isIso` and its relatives).

No existing declaration takes this statement as a hypothesis. Its consumer is the comparison on the
overlap in the IV.13 node (Lemma 14.1, Proposition 14.2, X l.8194–8452): the localization of the
vacuum terms at the denominators of the individual colors agrees with the localization at the
denominators of their common union at each finite order `a`, which is not yet formalized.
