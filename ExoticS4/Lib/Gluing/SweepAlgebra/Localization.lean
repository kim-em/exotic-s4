module

public import Mathlib

/-!
# The elementwise geometric series in F:5.3

The algebraic step of Lemma F:5.3, F l.3161-3176. Local nilpotence is
elementwise: no uniform exponent is assumed. This does not construct telescopes,
Verdier quotients or Kan extensions.
-/

@[expose] public section

namespace ExoticS4.SweepAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- If `N` kills each vector after finitely many iterates, `1-N` is surjective;
its inverse on a vector is a finite geometric sum. -/
theorem surjective_one_sub (N : Module.End R M)
    (hN : ∀ x, ∃ n : ℕ, (N ^ n) x = 0) : Function.Surjective (1 - N : Module.End R M) := by
  intro x
  obtain ⟨n, hn⟩ := hN x
  refine ⟨(∑ i ∈ Finset.range n, N ^ i) x, ?_⟩
  simpa only [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, hn, sub_zero]
    using congrArg (fun f : Module.End R M => f x) (mul_neg_geom_sum N n)

/-- Local nilpotence also rules out a fixed nonzero vector of `N`. -/
theorem eq_zero_of_fixed (N : Module.End R M)
    (hN : ∀ x, ∃ n : ℕ, (N ^ n) x = 0) (x : M) (hx : N x = x) : x = 0 := by
  obtain ⟨n, hn⟩ := hN x
  simpa only [pow_apply_eq_iterate, Function.iterate_fixed hx n] using hn

/-- F l.3173-3176: the elementwise geometric series is an actual inverse. -/
theorem isUnit_one_sub (N : Module.End R M)
    (hN : ∀ x, ∃ n : ℕ, (N ^ n) x = 0) : IsUnit (1 - N) := by
  refine (Module.End.isUnit_iff _).mpr ⟨?_, surjective_one_sub N hN⟩
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  exact eq_zero_of_fixed N hN x (sub_eq_zero.mp hx).symm

/-- Multiplying by a commuting endomorphism preserves local nilpotence. -/
theorem locallyNilpotent_mul (A N : Module.End R M) (h : Commute A N)
    (hN : ∀ x, ∃ n : ℕ, (N ^ n) x = 0) :
    ∀ x, ∃ n : ℕ, ((A * N) ^ n) x = 0 := by
  intro x; obtain ⟨n, hn⟩ := hN x
  exact ⟨n, by simp only [h.mul_pow, mul_apply_eq_comp, hn, map_zero]⟩

/-- F:5.3: if the target action is invertible and the commuting difference from
the source action is locally nilpotent, the source action is invertible too.
Here `N = L - R` in the notation of F l.3164-3176. -/
theorem isUnit_unit_sub (L : (Module.End R M)ˣ) (N : Module.End R M)
    (h : Commute (L : Module.End R M) N)
    (hN : ∀ x, ∃ n : ℕ, (N ^ n) x = 0) : IsUnit ((L : Module.End R M) - N) := by
  have hnorm := isUnit_one_sub ((↑L⁻¹ : Module.End R M) * N)
    (locallyNilpotent_mul _ N h.units_inv_left hN)
  simpa [mul_sub, ← mul_assoc] using L.isUnit.mul hnorm

end ExoticS4.SweepAlgebra
