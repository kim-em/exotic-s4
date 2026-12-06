module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Support

/-!
# Support in one width step

The algebra at the two primes in X 2237–2242 and F 3001–3009.
The bar supplies the prime and its restrictions to the factors.
-/

public section

namespace ExoticS4.Spikes

/-- For a bar string in F 3001–3009, each edge comparison gives a difference in the
string prime. Their sum gives the exterior relation at its specialization (X 2238–2240). -/
theorem mem_of_bar_differences {S T : Type*} [CommRing S] [CommRing T]
    (ι : S →+* T) (p : PrimeSpectrum S) (q : PrimeSpectrum T)
    (hqp : q.asIdeal.comap ι ≤ p.asIdeal) (v : ℕ → T) (n : ℕ) (r : S)
    (hend : ι r = v n - v 0) (hedge : ∀ i < n, v (i + 1) - v i ∈ q.asIdeal) :
    r ∈ p.asIdeal :=
  hqp (Ideal.mem_comap.mpr (by
    simpa only [Finset.sum_range_sub, ← hend] using
      q.asIdeal.sum_mem (fun i hi ↦ hedge i (Finset.mem_range.mp hi))))

/-- Negative control for X 2237 and ordinary support (F 2999–3000).
The polynomial prime (X) supports the rational function field, in which X is a unit. -/
theorem ratFunc_supported_at_X (k : Type*) [Field k] :
    ∃ p : PrimeSpectrum (Polynomial k),
      p.asIdeal = Ideal.span {Polynomial.X} ∧
      p ∈ Module.support (Polynomial k) (RatFunc k) ∧
      IsUnit (algebraMap (Polynomial k) (RatFunc k) Polynomial.X) :=
  ⟨⟨_, (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩, rfl,
   by simp [Module.support_of_isTorsionFree],
   IsUnit.mk0 _ (RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero)⟩

end ExoticS4.Spikes
