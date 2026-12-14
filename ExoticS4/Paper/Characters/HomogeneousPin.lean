module

public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import Mathlib.RingTheory.GradedAlgebra.Radical

/-!
# Specialization at the pin from a homogeneous prime

For the one-centre test of Theorem 5.A (X 2143–2157), the tested coefficients
form a graded ring. Its pin kills homogeneous elements of nonzero degree.
Only degree-zero tests with nonzero value at the pin have to become units.
-/

@[expose] public section

namespace ExoticS4.Characters

open DirectSum

variable {D A K : Type*} [CommRing D] [CommRing A] [Field K]
    {𝒟 : ℤ → AddSubgroup D} {𝒜 : ℤ → AddSubgroup A} [GradedRing 𝒟] [GradedRing 𝒜]

/-- In the individual test (X 2143–2154), the contraction of the homogeneous
core of the support prime lies in the kernel of evaluation at the pin. -/
theorem homogeneousCore_comap_le_pinKernel
    (tested : 𝒟 →+*ᵍ 𝒜) (pin : D →+* K)
    (hpin : ∀ {n : ℤ}, n ≠ 0 → ∀ {a}, a ∈ 𝒟 n → pin a = 0)
    (hunit : ∀ {a}, a ∈ 𝒟 0 → pin a ≠ 0 → IsUnit (tested a))
    (q : Ideal A) [q.IsPrime] :
    ((q.homogeneousCore 𝒜).toIdeal.comap tested.toRingHom) ≤ RingHom.ker pin := by
  classical
  intro a ha
  have parts (n : ℤ) : tested (decompose 𝒟 a n) ∈ q := by
    rw [tested.map_directSumDecompose]
    exact q.toIdeal_homogeneousCore_le 𝒜
      (((q.homogeneousCore 𝒜).isHomogeneous.mem_iff 𝒜).mp ha n)
  have vanishes (n : ℤ) : pin (decompose 𝒟 a n) = 0 := by
    by_cases hn : n = 0
    · subst n
      by_contra h
      exact q.notMem_of_isUnit (hunit (decompose 𝒟 a 0).property h) (parts 0)
    · exact hpin hn (decompose 𝒟 a n).property
  rw [RingHom.mem_ker, ← sum_support_decompose 𝒟 a, map_sum]
  exact Finset.sum_eq_zero fun n _ => vanishes n

end ExoticS4.Characters
