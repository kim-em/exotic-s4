module

public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.RingTheory.Spectrum.Prime.Module

/-!
# Support after inverting a submonoid of exterior scalars

A prime in the fraction ring tests the original module at its contraction.
The argument clears denominators on individual elements, including when the
module is infinitely generated (F l.3039–3048, 3164–3176).
-/

public section

namespace ExoticS4

/-- Ordinary module support at a fraction prime is exactly support at the
contracted prime before localization. Any module realizing the localization
can be used as the target. -/
theorem mem_support_localized_iff {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (D : Submonoid R) [IsLocalization D S] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    (f : M →ₗ[R] N) [IsLocalizedModule D f] (q : PrimeSpectrum S) :
    q ∈ Module.support S N ↔ q.comap (algebraMap R S) ∈ Module.support R M := by
  have unit_out (d : D) : algebraMap R S d ∉ q.asIdeal :=
    Ideal.notMem_of_isUnit q.asIdeal (IsLocalization.map_units S d)
  rw [Module.mem_support_iff', Module.mem_support_iff']
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨⟨x, d⟩, hd⟩ := IsLocalizedModule.surj D f y
    refine ⟨x, fun r hr hz => ?_⟩
    apply hy (algebraMap R S (r * d))
    · rw [map_mul]
      exact q.isPrime.mul_notMem hr (unit_out d)
    · rw [algebraMap_smul, mul_smul]
      change r • (d • y) = 0
      rw [hd, ← f.map_smul, hz, map_zero]
  · rintro ⟨x, hx⟩
    refine ⟨f x, fun a ha hz => ?_⟩
    obtain ⟨⟨r, d⟩, hd⟩ := IsLocalization.surj D a
    have hr : r ∉ (q.comap (algebraMap R S)).asIdeal := by
      change algebraMap R S r ∉ q.asIdeal
      rw [← hd]
      exact q.isPrime.mul_notMem ha (unit_out d)
    have hz' : f (r • x) = 0 := by
      rw [map_smul, ← algebraMap_smul S, ← hd, mul_comm, mul_smul, hz, smul_zero]
    obtain ⟨d', he⟩ := (IsLocalizedModule.eq_zero_iff D f).mp hz'
    exact hx (d' * r) ((q.comap (algebraMap R S)).isPrime.mul_notMem (unit_out d') hr)
      ((mul_smul (d' : R) r x).trans he)

attribute [local instance] LocalizedModule.moduleOfIsLocalization in
/-- The prime test on the canonical module of fractions. -/
theorem mem_support_localizedModule_iff {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (D : Submonoid R) [IsLocalization D S] (M : Type*) [AddCommGroup M] [Module R M]
    (q : PrimeSpectrum S) :
    q ∈ Module.support S (LocalizedModule D M) ↔ q.comap (algebraMap R S) ∈ Module.support R M :=
  mem_support_localized_iff D (LocalizedModule.mkLinearMap D M) q

end ExoticS4
