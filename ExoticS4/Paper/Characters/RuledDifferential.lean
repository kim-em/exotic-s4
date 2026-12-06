module

public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# The pole test on a ruled surface

After the transverse slice in X 1260–1265, a regular two-form on the product of a smooth curve
with the projective line has generic coefficient `g` in a basis `ds ∧ dτ`. Changing coordinate
to `1/τ` multiplies the coefficient by `-τ²`. The place conditions below express regularity
on the affine chart and at infinity.
-/

public section

open Polynomial TauCeti

namespace ExoticS4.Characters

/-- The generic coefficient of a regular two-form on a product with `ℙ¹` vanishes
(X 1260–1265). The coefficient field may be any field. -/
theorem ruledDifferentialCoeff_eq_zero {M : Type*} [Field M] {g : RatFunc M}
    (hfin : ∀ (q : M[X]) (hq : Irreducible q), 0 ≤ (Place.adicOfIrreducible hq).ord g)
    (hinf : 0 ≤ (Place.infty M).ord (RatFunc.X ^ 2 * g)) : g = 0 := by
  by_contra hg
  obtain ⟨p, rfl⟩ := Place.forall_ord_adicOfIrreducible_nonneg_iff.mp hfin
  rw [(Place.infty M).ord_mul (pow_ne_zero 2 RatFunc.X_ne_zero) hg, Place.ord_pow,
    Place.ord_infty, RatFunc.intDegree_X, Place.ord_infty, RatFunc.intDegree_polynomial] at hinf
  omega

end ExoticS4.Characters
