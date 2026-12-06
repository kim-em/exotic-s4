module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# A scale realizing the least slope of a finite family

For the finite set of tested low coefficients in X l.2176–2196, choose a
root of each coefficient with exponent equal to its distance below the pole
order. A root with maximal multiplicative valuation is a common scale. This
uses roots of coefficients in the valued field, keeping the parameter unchanged.
-/

@[expose] public section

namespace ExoticS4.PoleRescaling

/-- In the valuation ring of an algebraically closed field let finitely many
coefficients vanish in the residue field, with at least one nonzero coefficient.
There is a nonzero scale of zero residue whose prescribed powers divide them
all and whose power equals one of the coefficients. -/
theorem exists_valuation_scale {K ι : Type*} [Field K] [IsAlgClosed K] [Finite ι]
    (O : ValuationSubring K) (a : ι → O) (m : ι → ℕ) (hm : ∀ i, 0 < m i)
    (hres : ∀ i, IsLocalRing.residue O (a i) = 0) (hne : ∃ i, a i ≠ 0) :
    ∃ b : O, b ≠ 0 ∧ IsLocalRing.residue O b = 0 ∧ (∀ i, b ^ m i ∣ a i) ∧
      ∃ i, a i = b ^ m i := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨i₀, hi₀⟩ := hne
  choose r hr using fun i => IsAlgClosed.exists_pow_nat_eq (a i : K) (hm i)
  have lt_one (i) : O.valuation (r i) < 1 := by
    apply (pow_lt_one_iff_of_nonneg zero_le (hm i).ne').mp
    rw [← map_pow, hr]
    exact (O.valuation_lt_one_iff _).mp ((IsLocalRing.residue_eq_zero_iff _).mp (hres i))
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun i => O.valuation (r i))
    ⟨i₀, Finset.mem_univ _⟩
  let b : O := ⟨r j, O.mem_of_valuation_le_one _ (lt_one j).le⟩
  have hb : b ≠ 0 := by
    intro h
    have hrj : r j = 0 := congrArg Subtype.val h
    have hri : r i₀ = 0 := (map_eq_zero O.valuation).mp (le_antisymm
      (by simpa only [hrj, map_zero] using hj i₀ (Finset.mem_univ _)) zero_le)
    apply hi₀
    apply Subtype.ext
    change (a i₀ : K) = 0
    simpa only [hri, zero_pow (hm i₀).ne'] using (hr i₀).symm
  refine ⟨b, hb, (IsLocalRing.residue_eq_zero_iff _).mpr ((O.valuation_lt_one_iff _).mpr
    (lt_one j)), ?_, ⟨j, Subtype.ext (hr j).symm⟩⟩
  intro i
  obtain ⟨u, hu⟩ := (O.valuation_le_iff _ _).mp (hj i (Finset.mem_univ _))
  refine ⟨u ^ m i, Subtype.ext ?_⟩
  change (a i : K) = r j ^ m i * (u : K) ^ m i
  rw [← hr, ← hu, mul_pow, mul_comm]

end ExoticS4.PoleRescaling
