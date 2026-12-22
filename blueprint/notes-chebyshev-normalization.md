# The norm of α^a − 1 in the variable t₀

In the proof of X Theorem 8.5 (handle pages, l.5454–5721) the eigenlines on each leg are
ordered by adjoining α with α + α⁻¹ = t₀ − 2 (X l.5488). On a nonzero torus weight the
boundary holonomy minus one is invertible because, for a ≠ 0, the norm of α^a − 1 is
2 − α^a − α^{−a}, a polynomial of degree |a| in t₀ with leading coefficient −1, which is a unit
by the single-leg localization (X l.5600–5603).

`ExoticS4/Lib/Algebra/ChebyshevPowerSums.lean` already proved, over a field, the identity
(z^a − 1)(z^{−a} − 1) = 2 − C_a(z + z⁻¹) with Mathlib's Chebyshev polynomial C_a, and that
2 − C_a has degree a for natural a ≥ 1 (ledger item C.2 of `blueprint/notes-C-sec8-10.md`).
The identification with the paper's variable t₀ and the case of negative a were missing.

This is now proved in the same file. The polynomial `normPoly R a = 2 − C_a(X − 2)` satisfies,
for z ≠ 0 with z + z⁻¹ = t₀ − 2 and every a ∈ ℤ:

- `eval_normPoly`: its value at t₀ is (z^a − 1)(z⁻¹^a − 1);
- `eval_normPoly_eq_two_sub`: its value at t₀ is 2 − z^a − z⁻¹^a, the form of X l.5601;

and, for every nonzero a ∈ ℤ (negative a included, through C_{−a} = C_a):

- `natDegree_normPoly`: it has degree |a|;
- `leadingCoeff_normPoly`: its leading coefficient is −1.

The statement checks out against the paper. Open: the unit statement itself (that the norm
is invertible after the single-leg localization and in the residue field) belongs to the
formalization of the proof of Theorem 8.5 and is not stated here. The library uses the same norm, in
the variable α + α⁻¹, in `zpow_eq_one_iff_eval_chebyshev_C_sub_two_eq_zero` and
`ChebyshevResiduePackage.deg_two_sub_C` in
`ExoticS4/Lib/Algebra/SquareRootSectorSeparabilityAssembly.lean`.
