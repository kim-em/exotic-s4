module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.Spectrum.Prime.Module

/-!
# Support under restriction of scalars

F l.3027–3034 passes from an exterior support prime to a prime on a specified
string ring.
-/

public section

namespace ExoticS4

/-- A module over the string ring survives at an exterior prime exactly when it
has a supporting string prime whose contraction is contained in that exterior
prime (F l.3027–3034). -/
theorem mem_support_iff_exists_support_comap_le
    {R T M : Type*} [CommRing R] [CommRing T] [Algebra R T]
    [AddCommGroup M] [Module R M] [Module T M] [IsScalarTower R T M]
    (p : PrimeSpectrum R) :
    p ∈ Module.support R M ↔
      ∃ q ∈ Module.support T M, (q.comap (algebraMap R T)).asIdeal ≤ p.asIdeal := by
  constructor
  · intro hp
    obtain ⟨m, hm⟩ := Module.mem_support_iff_exists_annihilator.mp hp
    have hmT : (Submodule.span T {m}).annihilator.comap (algebraMap R T) ≤ p.asIdeal :=
      fun r hr => hm ((Submodule.mem_annihilator_span_singleton m r).mpr
        (by simpa only [algebraMap_smul T] using
          (Submodule.mem_annihilator_span_singleton m (algebraMap R T r)).mp hr))
    obtain ⟨q, hmq, hq, hqp⟩ :=
      Ideal.exists_ideal_comap_le_prime p.asIdeal _ hmT
    exact ⟨⟨q, hq⟩, Module.mem_support_iff_exists_annihilator.mpr ⟨m, hmq⟩, hqp⟩
  · rintro ⟨q, hq, hqp⟩
    exact Module.mem_support_mono hqp
      (Module.support_subset_preimage_comap (R := R) (A := T) (M := M) hq)

open scoped DirectSum

/-- The ordinary support of a direct sum is the union of its summands' supports.
The denominators needed on a given element can be multiplied because that element
has finite support (F l.3039–3041). -/
theorem mem_support_directSum_iff {R I : Type*} [CommRing R] (M : I → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (p : PrimeSpectrum R) :
    p ∈ Module.support R (⨁ i, M i) ↔ ∃ i, p ∈ Module.support R (M i) := by
  classical
  constructor
  · contrapose!
    intro h
    rw [Module.notMem_support_iff']
    intro x
    refine DirectSum.induction_on x ?_ ?_ ?_
    · exact ⟨1, (Ideal.ne_top_iff_one p.asIdeal).mp p.isPrime.ne_top, smul_zero 1⟩
    · exact fun i y => ((Module.notMem_support_iff'.mp (h i)) y).imp fun s ⟨hs, hsy⟩ =>
        ⟨hs, by simp only [← DirectSum.of_smul, hsy, map_zero]⟩
    · exact fun x y hx hy => hx.elim fun s ⟨hs, hsx⟩ => hy.elim fun t ⟨ht, hty⟩ =>
        ⟨s * t, fun hst => (p.isPrime.mem_or_mem hst).elim hs ht,
          calc
            (s * t) • (x + y) = t • (s • x) + s • (t • y) := by
              simp only [smul_add, mul_smul, smul_comm t s x]
            _ = 0 := by simp only [hsx, hty, smul_zero, add_zero]⟩
  · rintro ⟨i, hi⟩
    exact Module.support_subset_of_injective (DirectSum.lof R I M i)
      (DirectSum.of_injective i) hi

/-- For a direct sum of string cohomologies, each with its own vertex ring, an exterior
support prime specializes the contraction of one supporting string prime (F l.3001–3007,
3027–3034). The hypothesis here concerns the terms themselves. The relative bar and the
comparison with the sewing must supply those terms. -/
theorem mem_support_directSum_iff_exists_support_comap_le
    {R I : Type*} [CommRing R] (T M : I → Type*)
    [∀ i, CommRing (T i)] [∀ i, Algebra R (T i)]
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Module (T i) (M i)]
    [∀ i, IsScalarTower R (T i) (M i)] (p : PrimeSpectrum R) :
    p ∈ Module.support R (⨁ i, M i) ↔
      ∃ i, ∃ q ∈ Module.support (T i) (M i),
        (q.comap (algebraMap R (T i))).asIdeal ≤ p.asIdeal :=
  (mem_support_directSum_iff M p).trans (exists_congr fun i =>
    mem_support_iff_exists_support_comap_le (T := T i) (M := M i) p)

end ExoticS4
