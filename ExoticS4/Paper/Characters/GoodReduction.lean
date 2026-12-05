module

public import ExoticS4.Paper.Characters.GoodPrime
public import ExoticS4.Paper.Characters.CyclotomicReduction
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.RingTheory.Norm.Basic
import TauCeti.RingTheory.Norm.NonZeroDivisors

/-!
# A common residue characteristic for the auxiliary tests

In Proposition 3.3 finitely many denominators, discriminants and nonvanishing
tests are evaluated at algebraic auxiliary points before the prime is chosen.
In an integral model finite and free over the integers, the norm of the product
of these values bounds all exceptional residue characteristics.
-/

@[expose] public section

namespace ExoticS4.Characters

open Ideal
open scoped NumberField

/-- Every residue characteristic larger than the norm bound preserves all the
specified nonzero values, at every prime above it. This applies in particular
with `A` the ring of integers of the auxiliary number field. -/
theorem exists_good_reduction_bound {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Module.Free ℤ A] [Module.Finite ℤ A] (T : Finset A) (hT : ∀ a ∈ T, a ≠ 0) :
    ∃ B : ℕ, ∀ ℓ : ℕ, ℓ.Prime → B < ℓ →
      (∃ Q : Ideal A, Q.IsMaximal ∧ Q.LiesOver (span {(ℓ : ℤ)})) ∧
      ∀ Q : Ideal A, Q.LiesOver (span {(ℓ : ℤ)}) → ∀ a ∈ T, Ideal.Quotient.mk Q a ≠ 0 := by
  classical
  let x := ∏ a ∈ T, a
  let N := Algebra.norm ℤ x
  have hx : x ≠ 0 := Finset.prod_ne_zero_iff.mpr hT
  have hN : N ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  refine ⟨N.natAbs, fun ℓ hℓ hlarge ↦ ?_⟩
  have hp : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  let : (span {(ℓ : ℤ)}).IsMaximal :=
    ((span_singleton_prime hp.ne_zero).mpr hp).isMaximal (by simpa using hp.ne_zero)
  refine ⟨exists_maximal_ideal_liesOver_of_isIntegral (S := A) _, ?_⟩
  intro Q hQ a ha hzero
  have hm : a ∈ Q := Ideal.Quotient.eq_zero_iff_mem.mp hzero
  have hax : a ∣ x := Finset.dvd_prod_of_mem id ha
  obtain ⟨c, hc⟩ := hax.trans (Algebra.dvd_algebraMap_norm (R := ℤ) x)
  have hnQ : algebraMap ℤ A N ∈ Q := hc ▸ Q.mul_mem_right c hm
  have hn : N ∈ span {(ℓ : ℤ)} := hQ.over ▸ (show N ∈ Q.under ℤ from hnQ)
  have hd : ℓ ∣ N.natAbs := Int.natCast_dvd.mp (mem_span_singleton.mp hn)
  exact (Nat.not_le_of_lt hlarge) (Nat.le_of_dvd (Int.natAbs_pos.mpr hN) hd)

/-- The residue prime can meet an arbitrary lower bound at the same time as
all the tests. -/
theorem exists_common_good_prime {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Module.Free ℤ A] [Module.Finite ℤ A] (T : Finset A) (hT : ∀ a ∈ T, a ≠ 0) (b : ℕ) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ b < ℓ ∧ ∃ Q : Ideal A, Q.IsMaximal ∧ Q.LiesOver (span {(ℓ : ℤ)}) ∧
      ∀ a ∈ T, Ideal.Quotient.mk Q a ≠ 0 := by
  obtain ⟨B, hB⟩ := exists_good_reduction_bound T hT
  obtain ⟨ℓ, hlt, hℓ⟩ := Nat.exists_infinite_primes (max B b + 1)
  obtain ⟨⟨Q, hmax, hover⟩, hgood⟩ := hB ℓ hℓ (by omega)
  exact ⟨ℓ, hℓ, by omega, Q, hmax, hover, hgood Q hover⟩

/-- The two requirements at the auxiliary points use the same place: the
finite algebraic tests remain nonzero and all the selected eigenvalues retain
their orders in the residue field. -/
theorem exists_good_place_preserving_orders {A ι : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Module.Free ℤ A] [Module.Finite ℤ A] [Finite ι] (T : Finset A) (hT : ∀ a ∈ T, a ≠ 0)
    (z : ι → A) (n : ι → ℕ) (hn : ∀ i, 0 < n i) (hz : ∀ i, IsPrimitiveRoot (z i) (n i))
    (b : ℕ) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ b < ℓ ∧ ∃ Q : Ideal A, Q.IsMaximal ∧ Q.LiesOver (span {(ℓ : ℤ)}) ∧
      (∀ a ∈ T, Ideal.Quotient.mk Q a ≠ 0) ∧
      ∀ i, IsPrimitiveRoot (Ideal.Quotient.mk Q (z i)) (n i) := by
  classical
  let := Fintype.ofFinite ι
  let U := T ∪ Finset.univ.image (fun i ↦ (n i : A))
  have hU : ∀ a ∈ U, a ≠ 0 := by
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · exact hT a h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
      exact Nat.cast_ne_zero.mpr (hn i).ne'
  obtain ⟨ℓ, hℓ, hb, Q, hmax, hover, hgood⟩ := exists_common_good_prime U hU b
  refine ⟨ℓ, hℓ, hb, Q, hmax, hover, fun a ha ↦ hgood a (Finset.mem_union_left _ ha), fun i ↦ ?_⟩
  let _ := Ideal.Quotient.field Q
  have hni := hgood (n i) (Finset.mem_union_right T
    (Finset.mem_image_of_mem (fun j ↦ (n j : A)) (Finset.mem_univ i)))
  let : NeZero ((n i : ℕ) : A ⧸ Q) := ⟨by simpa only [map_natCast] using hni⟩
  exact isPrimitiveRoot_specialize (Ideal.Quotient.mk Q) (hz i)

/-- At one common finite place, any prescribed finite family of nonzero
auxiliary number-field values admits fractions with both numerator and
denominator nonzero in the residue field. Thus the values and their inverses
can all be used at the same place. -/
theorem exists_good_place_numberField {K ι : Type*} [Field K] [NumberField K] [Finite ι]
    (x : ι → K) (hx : ∀ i, x i ≠ 0) (b : ℕ) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ b < ℓ ∧ ∃ Q : Ideal (𝓞 K),
      Q.IsMaximal ∧ Q.LiesOver (span {(ℓ : ℤ)}) ∧ ∀ i, ∃ u v : 𝓞 K,
        (u : K) / (v : K) = x i ∧ Ideal.Quotient.mk Q u ≠ 0 ∧ Ideal.Quotient.mk Q v ≠ 0 := by
  classical
  let := Fintype.ofFinite ι
  choose u v hv huv using fun i ↦ IsFractionRing.div_surjective (𝓞 K) (x i)
  let T := Finset.univ.image u ∪ Finset.univ.image v
  have hT : ∀ a ∈ T, a ≠ 0 := by
    intro a ha
    rcases Finset.mem_union.mp ha with h | h <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
    · intro h
      exact hx i (by simpa only [h, map_zero, zero_div] using (huv i).symm)
    · exact nonZeroDivisors.ne_zero (hv i)
  obtain ⟨ℓ, hℓ, hbound, Q, hQ, hplace, hgood⟩ := exists_common_good_prime T hT b
  refine ⟨ℓ, hℓ, hbound, Q, hQ, hplace, fun i ↦ ⟨u i, v i, huv i, ?_, ?_⟩⟩
  · exact hgood _ (Finset.mem_union_left _ (Finset.mem_image_of_mem u (Finset.mem_univ i)))
  · exact hgood _ (Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_univ i)))

/-- In the order of choices of Proposition 3.3, first fix a common place at
which all integral tests survive. Then choose the two interlaced sequences of
distinct primes with their prescribed periodicity and growing `ℓ`-parts. -/
theorem exists_good_prime_pairs {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Module.Free ℤ A] [Module.Finite ℤ A] (T : Finset A) (hT : ∀ a ∈ T, a ≠ 0)
    {a₁ a₂ r₁ r₂ : ℕ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hr₁ : r₁.Coprime a₁) (hr₂ : r₂.Coprime a₂) (b : ℕ) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ max 2 b < ℓ ∧ ¬ ℓ ∣ a₁ ∧ ¬ ℓ ∣ a₂ ∧
      ∃ Q : Ideal A, Q.IsMaximal ∧ Q.LiesOver (span {(ℓ : ℤ)}) ∧
      (∀ a ∈ T, Ideal.Quotient.mk Q a ≠ 0) ∧ ∃ p q : ℕ → ℕ, ℓ < p 0 ∧
        ∀ i, p i < q i ∧ q i < p (i + 1) ∧
          (p i).Prime ∧ p i ≡ r₁ [MOD a₁] ∧ ℓ ^ i ∣ p i - 1 ∧
          (q i).Prime ∧ q i ≡ r₂ [MOD a₂] ∧ ℓ ^ i ∣ q i - 1 := by
  obtain ⟨ℓ, hℓ, hbound, Q, hQ, hplace, hgood⟩ :=
    exists_common_good_prime T hT (max (max 2 b) (max a₁ a₂))
  have h₁ : ¬ ℓ ∣ a₁ := fun h ↦ (by omega : a₁ < ℓ).not_ge (Nat.le_of_dvd (by omega) h)
  have h₂ : ¬ ℓ ∣ a₂ := fun h ↦ (by omega : a₂ < ℓ).not_ge (Nat.le_of_dvd (by omega) h)
  choose p hp using fun i m ↦ exists_prime_congruent ha₁ hℓ h₁ hr₁ i m
  choose q hq using fun i m ↦ exists_prime_congruent ha₂ hℓ h₂ hr₂ i (p i m)
  let bound : ℕ → ℕ := Nat.rec ℓ q
  refine ⟨ℓ, hℓ, by omega, h₁, h₂, Q, hQ, hplace, hgood, fun i ↦ p i (bound i),
    fun i ↦ q i (bound i), (hp 0 ℓ).1, fun i ↦ ?_⟩
  exact ⟨(hq i _).1, (hp (i + 1) (q i (bound i))).1, (hp i _).2.1, (hp i _).2.2.1,
    (hp i _).2.2.2, (hq i _).2⟩

end ExoticS4.Characters
