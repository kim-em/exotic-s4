/-
The quantum grading of the fibre `T = 0` of the arc category and its graded ranks: the Hom
formula of paper F, Lemma 2.2 (F l.1206-1211, 1229-1232).
-/
module

public import ExoticS4.Lib.Gl2.Fibre

/-!
# Graded ranks at `T = 0`

The class of the dotted generator `b_S` in `Hom₀(a, b)` has quantum degree `m - c + 2 |S|`, where
`m = |O|` and `c = c(a, b)` is the number of circles of `a ∪ b̄`, the cycles of `b⁻¹ a`: "An
undotted cup has degree `-c`, and each dot adds 2. Bending a morphism from `z_a` to `z_b` gives
this state space for `c = c(a, b)`, shifted by `m`" (F l.1229-1231).

`Arc₀.homDeg hT a b q` is the span of the generators of degree `q`, and `Arc₀.finrank_homDeg`
computes its rank: the coefficient of `q^{m - c} (1 + q²)^c`, which is the function `arcRank m c q`
of `ExoticS4/Lib/Interfaces/Gl2Disk.lean`.

The grading is defined here through the basis. That composition is additive in this degree, and
that the pieces form an internal direct sum, are not proved in this file.
-/

@[expose] public section

namespace ExoticS4.Gl2

open Equiv CategoryTheory

variable {O : Type*} [Fintype O] {R : Type*} [CommRing R] [Invertible (2 : R)]
  {k : Type*} [CommRing k] [Algebra k R]

namespace Arc₀

variable {P : Pigments R} (hT : Transcendental k P.teeVal) (a b : Arc P k O)

open Classical in
/-- The number `c(a, b)` of circles of `a ∪ b̄`: the number of cycles of `b⁻¹ a`. -/
noncomputable def circles : ℕ :=
  Fintype.card (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm)))

/-- The quantum degree `m - c + 2 |S|` of the dotted generator `b_S` (F l.1229-1231). -/
noncomputable def degree (S : Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm)))) : ℤ :=
  (Fintype.card O : ℤ) - circles a b + 2 * S.card

/-- The part of `Hom₀(a, b)` of quantum degree `q`: the span of the classes of the dotted
generators of degree `q`. -/
noncomputable def homDeg (q : ℤ) : Submodule k ((reduce P k O).obj a ⟶ (reduce P k O).obj b) :=
  Submodule.span k (Set.range fun S : {S // degree a b S = q} => dotted₀ hT a b S.val)

open Classical in
/-- **Lemma F:2.2, graded rank at `T = 0`.** `Hom₀(z_a, z_b) = q^{m - c} (k[X]/X²)^{⊗ c}`: the
part of quantum degree `q` is free of rank `∑_{j, q = m - c + 2j} (c choose j)`. -/
theorem finrank_homDeg [Nontrivial k] (q : ℤ) :
    Module.finrank k (homDeg hT a b q) =
      ∑ j ∈ (Finset.range (circles a b + 1)).filter
        (fun j : ℕ => q = (Fintype.card O : ℤ) - circles a b + 2 * j), (circles a b).choose j := by
  have hli : LinearIndependent k
      (fun S : {S // degree a b S = q} => dotted₀ hT a b S.val) :=
    (linearIndependent_dotted₀ hT a b).comp _ Subtype.val_injective
  rw [homDeg, finrank_span_eq_card hli, Fintype.card_subtype]
  exact card_filter_degree _ (Fintype.card O) q

instance (q : ℤ) : Module.Finite k (homDeg hT a b q) :=
  Module.Finite.span_of_finite k (Set.finite_range _)

end Arc₀

end ExoticS4.Gl2
