module

public import ExoticS4.Lib.Algebra.Toolkit
public import ExoticS4.Lib.Gluing.SweepAlgebra.Localization

/-!
# Polynomial end comparisons

F:4.4 (F l.2475-2479) and F:5.3 (l.3165-3172): polynomial differences of
commuting insertions act locally nilpotently once each generator difference does.
The commutative ring `R` is a common coefficient algebra acting on `M`.
Identifying the two geometric end actions with such an algebra remains an input.
-/

@[expose] public section

namespace ExoticS4.SweepAlgebra

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- Scalars acting locally nilpotently form an ideal in a commutative coefficient
algebra. Nilpotence is on each vector, not necessarily on the whole module. -/
def nilScalarIdeal : Ideal R where
  carrier := {a | ∀ x : M, ∃ n : ℕ, ((algebraMap R (Module.End R M) a) ^ n) x = 0}
  zero_mem' := by intro x; exact ⟨1, by simp⟩
  add_mem' := by
    intro a b ha hb
    simpa only [Set.mem_ofPred_eq, map_add] using ExoticS4.locallyNilpotent_add
      (algebraMap R (Module.End R M) a) (algebraMap R (Module.End R M) b)
      ((Commute.all a b).map (algebraMap R (Module.End R M))) ha hb
  smul_mem' := by
    intro a b hb
    simpa only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] using locallyNilpotent_mul
      (algebraMap R (Module.End R M) a) (algebraMap R (Module.End R M) b)
      ((Commute.all a b).map (algebraMap R (Module.End R M))) hb

/-- F l.3169-3172: a polynomial difference is locally nilpotent if the differences
of its commuting variables are. All coefficients act identically at the two ends. -/
theorem polynomial_difference_locallyNilpotent {ι : Type*} (L U : ι → R)
    (hLU : ∀ i, L i - U i ∈ nilScalarIdeal R M) (p : MvPolynomial ι R) :
    MvPolynomial.eval L p - MvPolynomial.eval U p ∈ nilScalarIdeal R M := by
  have h : (Ideal.Quotient.mk (nilScalarIdeal R M)).comp (MvPolynomial.eval L) =
      (Ideal.Quotient.mk (nilScalarIdeal R M)).comp (MvPolynomial.eval U) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simpa only [RingHom.comp_apply, MvPolynomial.eval_X] using
        (Ideal.Quotient.eq.mpr (hLU i))
  exact Ideal.Quotient.eq.mp (RingHom.congr_fun h p)

end ExoticS4.SweepAlgebra
