module

public import ExoticS4.Lib.Gluing.SweepAlgebra.Trace
public import TauCeti.RingTheory.TraceFunctional.Realization
import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.IntegralNewton

/-!
# The group algebra of a rank-two trace

The rank-two relation in F l.2609–2619 extends by multilinearity to the full group
algebra. Its diagonal specialization gives the third Newton relation used in the
character realization step of F l.3109–3112.
-/

@[expose] public section

namespace ExoticS4.SweepAlgebra.RankTwoTrace

open scoped MonoidAlgebra

variable {Γ k : Type*} [Group Γ] [Field k]

/-- Linear extension of a group trace to the group algebra. -/
noncomputable def linearTrace (T : RankTwoTrace Γ k) : k[Γ] →ₗ[k] k :=
  Finsupp.linearCombination k T.trace ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

@[simp] theorem linearTrace_of (T : RankTwoTrace Γ k) (g : Γ) :
    T.linearTrace (MonoidAlgebra.of k Γ g) = T.trace g := by
  simp [linearTrace]

/-- Cyclicity survives passage from group elements to arbitrary linear combinations. -/
theorem linearTrace_cyclic (T : RankTwoTrace Γ k) (x y : k[Γ]) :
    T.linearTrace (x * y) = T.linearTrace (y * x) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    induction y using MonoidAlgebra.induction_on with
    | of h => simpa only [← map_mul, linearTrace_of] using T.cyclic g h
    | add x y hx hy => simp only [add_mul, mul_add, map_add, hx, hy]
    | smul a x hx => simp only [smul_mul_assoc, mul_smul_comm, map_smul, hx]
  | add x y hx hy => simp only [add_mul, mul_add, map_add, hx, hy]
  | smul a x hx => simp only [smul_mul_assoc, mul_smul_comm, map_smul, hx]

/-- The polarized identity holds on the group algebra over any coefficient field. -/
theorem linearTrace_polarized (T : RankTwoTrace Γ k) (x y z : k[Γ]) :
    T.linearTrace x * T.linearTrace y * T.linearTrace z -
      T.linearTrace x * T.linearTrace (y * z) - T.linearTrace y * T.linearTrace (z * x) -
      T.linearTrace z * T.linearTrace (x * y) +
      T.linearTrace (x * y * z) + T.linearTrace (x * z * y) = 0 := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    induction y using MonoidAlgebra.induction_on with
    | of h =>
      induction z using MonoidAlgebra.induction_on with
      | of i => simpa only [← map_mul, linearTrace_of] using T.polarized g h i
      | add x y hx hy =>
        simp only [add_mul, mul_add, map_add]
        linear_combination hx + hy
      | smul a x hx =>
        simp only [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
        linear_combination a * hx
    | add x y hx hy =>
      simp only [add_mul, mul_add, map_add]
      linear_combination hx + hy
    | smul a x hx =>
      simp only [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
      linear_combination a * hx
  | add x y hx hy =>
    simp only [add_mul, mul_add, map_add]
    linear_combination hx + hy
  | smul a x hx =>
    simp only [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
    linear_combination a * hx

/-- The trace quotient is the group algebra modulo elements pairing to zero with every word. -/
abbrev TraceQuotient (T : RankTwoTrace Γ k) :=
  k[Γ] ⧸ T.linearTrace.traceRadical T.linearTrace_cyclic

/-- Over an algebraically closed characteristic-zero field, a finite-dimensional trace quotient
gives an actual rank-two representation whose trace agrees on every group element. -/
theorem exists_rep_of_finite_traceQuotient [IsAlgClosed k] [CharZero k] (T : RankTwoTrace Γ k)
    [Module.Finite k T.TraceQuotient] :
    ∃ ρ : Γ →* (Matrix (Fin 2) (Fin 2) k)ˣ, ∀ g, (ρ g).val.trace = T.trace g := by
  have hone : T.linearTrace 1 = Fintype.card (Fin 2) := by
    simpa only [map_one, Fintype.card_fin, Nat.cast_ofNat, T.one] using T.linearTrace_of 1
  obtain ⟨φ, hφ⟩ := T.linearTrace.exists_algHom_trace_eq_of_quotient_newton
    (n := Fin 2) T.linearTrace_cyclic hone (by
      intro x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ x
      simp only [← map_pow, Ideal.Quotient.mkₐ_eq_mk, LinearMap.quotientTrace_mk, Fintype.card_fin]
      norm_num [TauCeti.integralNewtonPolynomial_succ, TauCeti.integralNewtonPolynomial_zero,
        pow_succ]
      linear_combination T.linearTrace_polarized x x x)
  let ρ := MonoidHom.toHomUnits (φ.toMonoidHom.comp (MonoidAlgebra.of k Γ))
  exact ⟨ρ, fun g => (hφ (MonoidAlgebra.of k Γ g)).trans (T.linearTrace_of g)⟩

end ExoticS4.SweepAlgebra.RankTwoTrace
