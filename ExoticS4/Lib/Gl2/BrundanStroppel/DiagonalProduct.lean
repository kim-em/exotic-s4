module

public import ExoticS4.Lib.Annular.Normalization
public import ExoticS4.Lib.Strict.DotAlgebra

/-!
# The Frobenius product when the outside matching stays fixed

A diagonal closed diagram has one small circle for every arc. Composition joins these circles
in pairs. In the actual reduced matching Homs, the product joins disjoint dot sets and vanishes
when a dot repeats. This is the diagonal part of the calculation in X 3987–3996.
-/

public section

namespace ExoticS4.Gl2.Arc₀

open CategoryTheory Equiv

variable {O : Type} [Fintype O] {R k : Type} [CommRing R] [Invertible (2 : R)]
  [CommRing k] [Algebra k R] {P : Pigments R} (hT : Transcendental k P.teeVal)
  (a : Arc P k O)

open Classical in
/-- The diagonal closed-diagram product is the circle-by-circle multiplication in
`k[X]/X²`, with the same marked circle coordinates on both factors (X 3992–3996). -/
theorem dotted₀_end_comp (S U : Finset (Quotient (Perm.SameCycle.setoid (a.perm⁻¹ * a.perm)))) :
    dotted₀ hT a a S ≫ dotted₀ hT a a U =
      if Disjoint S U then dotted₀ hT a a (S ∪ U) else 0 := by
  induction U using Finset.induction_on with
  | empty => simp [Annular.dotted_empty_id hT a]
  | insert c U hc ih =>
    have hdot : dotted₀ hT a a (insert c U) = dotted₀ hT a a U ≫ dot₀ a c.out := by
      rw [dotted₀_comp_dot₀, Quotient.out_eq, ite_eq_right hc]
    rw [hdot, ← Category.assoc, ih]
    by_cases hd : Disjoint S U
    · rw [ite_eq_left hd, dotted₀_comp_dot₀, Quotient.out_eq]
      by_cases hcs : c ∈ S <;>
        simp [hcs, hc, hd, Finset.disjoint_insert_right, Finset.union_insert]
    · simp [Finset.disjoint_insert_right, hd]

end ExoticS4.Gl2.Arc₀
