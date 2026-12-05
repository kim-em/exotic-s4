module

public import ExoticS4.Paper.Characters.CyclotomicTrace
public import Mathlib.FieldTheory.LinearDisjoint

/-!
# Coprime cyclotomic conductors in Proposition 3.3

At the orbit-size step of Proposition 3.3 (X, lines 1407–1411), the other conductors
are prime to the active prime `p`. The two cyclotomic fields are linearly disjoint
over `ℚ`, so the active trace keeps its full degree over the other cyclotomic field.
-/

@[expose] public section

namespace ExoticS4.Characters

open IntermediateField Module Polynomial

variable {K : Type*} [Field K] [CharZero K]

private theorem finrank_adjoin_primitiveRoot {m : ℕ} (hm : 0 < m) {α : K}
    (hα : IsPrimitiveRoot α m) : finrank ℚ ℚ⟮α⟯ = m.totient := by
  have hi : IsIntegral ℚ α := (hα.isIntegral hm).tower_top
  rw [adjoin.finrank hi, ← cyclotomic_eq_minpoly_rat hα hm, natDegree_cyclotomic]

/-- Cyclotomic fields at coprime conductors in a common characteristic-zero field
are linearly disjoint. The product of the two generating roots already has degree
`φ(mn) = φ(m)φ(n)` in the compositum. -/
theorem linearDisjoint_adjoin_primitiveRoots {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmn : m.Coprime n) {α β : K} (hα : IsPrimitiveRoot α m) (hβ : IsPrimitiveRoot β n) :
    ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯ := by
  let A := ℚ⟮α⟯
  let B := ℚ⟮β⟯
  have hiα : IsIntegral ℚ α := (hα.isIntegral hm).tower_top
  have hiβ : IsIntegral ℚ β := (hβ.isIntegral hn).tower_top
  let : FiniteDimensional ℚ A := adjoin.finiteDimensional hiα
  let : FiniteDimensional ℚ B := adjoin.finiteDimensional hiβ
  have hαβ : IsPrimitiveRoot (α * β) (m * n) := by
    rw [IsPrimitiveRoot.iff_orderOf, hα.eq_orderOf, hβ.eq_orderOf]
    exact (Commute.all α β).orderOf_mul_eq_mul_orderOf_of_coprime
      (by simpa only [← hα.eq_orderOf, ← hβ.eq_orderOf] using hmn)
  have hle : ℚ⟮α * β⟯ ≤ A ⊔ B := by
    apply adjoin_simple_le_iff.mpr
    exact (A ⊔ B).mul_mem ((le_sup_left : A ≤ A ⊔ B) (mem_adjoin_simple_self ℚ α))
      ((le_sup_right : B ≤ A ⊔ B) (mem_adjoin_simple_self ℚ β))
  change A.LinearDisjoint B
  apply IntermediateField.LinearDisjoint.of_finrank_sup
  refine le_antisymm (finrank_sup_le A B) ?_
  calc
    finrank ℚ A * finrank ℚ B = m.totient * n.totient := by
      rw [finrank_adjoin_primitiveRoot hm hα, finrank_adjoin_primitiveRoot hn hβ]
    _ = finrank ℚ ℚ⟮α * β⟯ := by
      rw [finrank_adjoin_primitiveRoot (Nat.mul_pos hm hn) hαβ, Nat.totient_mul hmn]
    _ ≤ finrank ℚ ↥(A ⊔ B) := finrank_le_of_le_right hle

/-- The prime-conductor trace has the same degree after adjoining a primitive root
whose conductor is prime to `p`. In particular the other conductor may be a product
of primes different from `p`. -/
theorem natDegree_cyclotomicTrace_over_coprime {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hn : 0 < n) (hpn : p.Coprime n) {ζ β : K}
    (hζ : IsPrimitiveRoot ζ p) (hβ : IsPrimitiveRoot β n) :
    (minpoly ℚ⟮β⟯ (ζ + ζ⁻¹)).natDegree = (p - 1) / 2 := by
  have hz : IsIntegral ℚ ζ := (hζ.isIntegral hp.pos).tower_top
  have hi : IsIntegral ℚ ζ⁻¹ := (hζ.inv.isIntegral hp.pos).tower_top
  have ht := hz.add hi
  have hle : ℚ⟮ζ + ζ⁻¹⟯ ≤ ℚ⟮ζ⟯ := adjoin_simple_le_iff.mpr
    (ℚ⟮ζ⟯.add_mem (mem_adjoin_simple_self ℚ ζ) (ℚ⟮ζ⟯.inv_mem (mem_adjoin_simple_self ℚ ζ)))
  have hd := (linearDisjoint_adjoin_primitiveRoots hp.pos hn hpn hζ hβ).of_le_left hle
  have hr := hd.adjoin_rank_eq_rank_left_of_isAlgebraic (.inl (isAlgebraic_adjoin_simple ht))
  have hf := congrArg Cardinal.toNat hr
  change finrank ℚ⟮β⟯ (adjoin ℚ⟮β⟯ (ℚ⟮ζ + ζ⁻¹⟯ : Set K)) = finrank ℚ ℚ⟮ζ + ζ⁻¹⟯ at hf
  rw [adjoin_adjoin_right, adjoin.finrank ht.tower_top, adjoin.finrank ht] at hf
  exact hf.trans (natDegree_cyclotomicTrace_prime hp hp2 hζ)

/-- In the tower starting with the other cyclotomic conductors, adjoining a finite
extension of degree prime to `ℓ` retains the `ℓ`-part of the active degree. -/
theorem pow_dvd_natDegree_cyclotomicTrace_over_coprime {p n ℓ i : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hn : 0 < n) (hpn : p.Coprime n) (hℓ : ℓ.Prime)
    (hodd : ℓ ≠ 2) (hdiv : ℓ ^ i ∣ p - 1) {ζ β : K}
    (hζ : IsPrimitiveRoot ζ p) (hβ : IsPrimitiveRoot β n)
    (L : Type*) [Field L] [Algebra ℚ⟮β⟯ L] [Algebra L K] [IsScalarTower ℚ⟮β⟯ L K]
    [FiniteDimensional ℚ⟮β⟯ L] (hL : ¬ ℓ ∣ finrank ℚ⟮β⟯ L) :
    ℓ ^ i ∣ (minpoly L (ζ + ζ⁻¹)).natDegree := by
  have hz : IsIntegral ℚ ζ := (hζ.isIntegral hp.pos).tower_top
  have hi : IsIntegral ℚ ζ⁻¹ := (hζ.inv.isIntegral hp.pos).tower_top
  apply pow_dvd_natDegree_minpoly (F := ℚ⟮β⟯) (hz.add hi).tower_top hℓ hL
  rw [natDegree_cyclotomicTrace_over_coprime hp hp2 hn hpn hζ hβ]
  apply ((hℓ.odd_of_ne_two hodd).coprime_two_right.pow_left i).dvd_of_dvd_mul_right
  rwa [Nat.div_mul_cancel (hp.even_sub_one hp2.ne').two_dvd]

end ExoticS4.Characters
