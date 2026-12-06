module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.RingTheory.Valuation.AbsolutelyIntegrallyClosed
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic

/-!
# Lifting the two quadratic coordinates of the double-twist curve

In the lifting step of Proposition 3.3, work in the valuation ring in an algebraic
closure of the Gauss field. The residue point selects the two branches of (3.4).
We keep the equations over the valuation ring, clearing the denominators that are
units at the chosen point.
-/

@[expose] public section

namespace ExoticS4.Characters.DoubleTwist

open Polynomial IsLocalRing

/-- In the valuation ring of an algebraically closed field, the chosen residue
coordinates of (3.4) lift simultaneously. The coefficient `l` is the value of
`L_n(s)`. The equations for `t` and `c` use the units `y` and `t²(t-2)`. -/
theorem exists_lift_quadratic_branch {K : Type*} [Field K] [IsAlgClosed K]
    (V : ValuationSubring K) (s l : V) (y₀ t₀ c₀ : ResidueField V)
    (hy₀ : y₀ ^ 2 - (1 + 2 * residue V l) * y₀ + residue V l = 0)
    (ht₀ : y₀ * t₀ = 1) (ht₂ : t₀ ≠ 2)
    (hc₀ : (t₀ + 2 - c₀ ^ 2) * (t₀ ^ 2 * (t₀ - 2)) = residue V s - 2) :
    ∃ y t c : V, residue V y = y₀ ∧ residue V t = t₀ ∧ residue V c = c₀ ∧
      y ^ 2 - (1 + 2 * l) * y + l = 0 ∧ y * t = 1 ∧
      IsUnit (t ^ 2 * (t - 2)) ∧ (t + 2 - c ^ 2) * (t ^ 2 * (t - 2)) = s - 2 := by
  let f : V[X] := C 1 * X ^ 2 + C (-(1 + 2 * l)) * X + C l
  have hf : f.Monic := leadingCoeff_quadratic (b := -(1 + 2 * l)) (c := l) one_ne_zero
  have hroot : f.eval₂ (residue V) y₀ = 0 := by
    simp only [map_one, one_mul, neg_add_rev, map_add, map_neg, map_mul, map_ofNat,
      eval₂_add, eval₂_X_pow, eval₂_mul, eval₂_neg, eval₂_ofNat, eval₂_C, eval₂_one, eval₂_X, f]
    linear_combination hy₀
  obtain ⟨y, hy, hyr⟩ :=
    TauCeti.IsAbsolutelyIntegrallyClosed.exists_isRoot_of_eval₂_eq_zero (residue V) hf hroot
  have hyu : IsUnit y := (residue_ne_zero_iff_isUnit y).mp (by
    rw [hyr]
    exact left_ne_zero_of_mul_eq_one ht₀)
  let t : V := ↑hyu.unit⁻¹
  have hyt : y * t = 1 := by simp [t]
  have htr : residue V t = t₀ := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one ht₀)
    simpa [← hyr, ← map_mul, hyt] using ht₀.symm
  let d := t ^ 2 * (t - 2)
  have hd : IsUnit d := (residue_ne_zero_iff_isUnit d).mp (by
    simp only [d, map_mul, map_pow, map_sub, map_ofNat, htr]
    exact mul_ne_zero (pow_ne_zero 2 (right_ne_zero_of_mul_eq_one ht₀)) (sub_ne_zero.mpr ht₂))
  let b := t + 2 - (s - 2) * (↑hd.unit⁻¹ : V)
  have hb : (t + 2 - b) * d = s - 2 := by
    have hid : (↑hd.unit⁻¹ : V) * d = 1 := by simpa only [hd.unit_spec] using hd.unit.inv_mul
    simp only [b, sub_sub_cancel, mul_assoc, hid, mul_one]
  have hdr : residue V d ≠ 0 := (residue_ne_zero_iff_isUnit d).mpr hd
  have hb₀ : c₀ ^ 2 = residue V b := by
    have h := congrArg (residue V) hb
    simp only [map_mul, map_sub, map_add, map_ofNat, htr] at h
    have hd₀ : residue V d = t₀ ^ 2 * (t₀ - 2) := by
      simp only [d, map_mul, map_pow, map_sub, map_ofNat, htr]
    rw [← hd₀] at hc₀
    exact sub_right_inj.mp (mul_right_cancel₀ hdr (hc₀.trans h.symm))
  obtain ⟨c, hc, hcr⟩ :=
    TauCeti.IsAbsolutelyIntegrallyClosed.exists_isRoot_of_eval₂_eq_zero (residue V)
      (monic_X_pow_sub_C b (n := 2) (by decide)) (x := c₀) (by simpa using sub_eq_zero.mpr hb₀)
  have hcb : c ^ 2 = b := sub_eq_zero.mp (by simpa [IsRoot] using hc)
  refine ⟨y, t, c, hyr, htr, hcr, ?_, hyt, hd, ?_⟩
  · simpa only [IsRoot, f, eval_add, eval_mul, eval_C, eval_pow, eval_X, one_mul,
      neg_mul, ← sub_eq_add_neg] using hy
  · rw [hcb]
    exact hb

open IntermediateField Module

private theorem quadratic_adjoin_degree {F K : Type*} [Field F] [Field K] [Algebra F K]
    (a b : F) (z : K) (hz : z ^ 2 + algebraMap F K a * z + algebraMap F K b = 0) :
    IsIntegral F z ∧ finrank F F⟮z⟯ ∣ 2 := by
  let p : F[X] := C 1 * X ^ 2 + C a * X + C b
  have hp : p.Monic := leadingCoeff_quadratic (b := a) (c := b) one_ne_zero
  have hroot : aeval z p = 0 := by simpa [p] using hz
  have hi : IsIntegral F z := ⟨p, hp, hroot⟩
  have hle := natDegree_le_of_dvd (minpoly.dvd F z hroot) hp.ne_zero
  have hdeg : p.natDegree = 2 := natDegree_quadratic (b := a) (c := b) one_ne_zero
  rw [hdeg] at hle
  have hpos := minpoly.natDegree_pos hi
  refine ⟨hi, ?_⟩
  rw [adjoin.finrank hi]
  rcases (by omega : (minpoly F z).natDegree = 1 ∨ (minpoly F z).natDegree = 2) with h | h <;>
    simp [h]

/-- The coordinates of a lifted branch lie in a field of degree dividing four
over the field containing `s` and `L_n(s)`. Only the two chosen roots are adjoined. -/
theorem exists_field_quadratic_branch {F K : Type*} [Field F] [Field K] [Algebra F K]
    (s l : F) (y t c : K) (hy : y ^ 2 - (1 + 2 * algebraMap F K l) * y + algebraMap F K l = 0)
    (ht : y * t = 1) (ht₂ : t ≠ 2)
    (hc : (t + 2 - c ^ 2) * (t ^ 2 * (t - 2)) = algebraMap F K s - 2) :
    ∃ E : IntermediateField F K, y ∈ E ∧ t ∈ E ∧ c ∈ E ∧ finrank F E ∣ 4 := by
  let A := F⟮y⟯
  obtain ⟨hiy, hdy⟩ := quadratic_adjoin_degree (-(1 + 2 * l)) l y (by
    simp only [map_neg, map_add, map_one, map_mul, map_ofNat, neg_mul, ← sub_eq_add_neg]
    exact hy)
  let : FiniteDimensional F A := adjoin.finiteDimensional hiy
  have hym : y ∈ A := mem_adjoin_simple_self F y
  have htm : t ∈ A := by simpa only [inv_eq_of_mul_eq_one_right ht] using A.inv_mem hym
  let t' : A := ⟨t, htm⟩
  let b : A := t' + 2 - (algebraMap F A s - 2) / (t' ^ 2 * (t' - 2))
  have hd : t ^ 2 * (t - 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (right_ne_zero_of_mul_eq_one ht)) (sub_ne_zero.mpr ht₂)
  have hcb : c ^ 2 = algebraMap A K b := by
    change c ^ 2 = t + 2 - (algebraMap F K s - 2) / (t ^ 2 * (t - 2))
    rw [← hc, mul_div_cancel_right₀ _ hd, sub_sub_cancel]
  obtain ⟨hic, hdc⟩ := quadratic_adjoin_degree (0 : A) (-b) c (by simp [hcb])
  let B := A⟮c⟯
  let : FiniteDimensional A B := adjoin.finiteDimensional hic
  refine ⟨B.restrictScalars F, B.algebraMap_mem ⟨y, hym⟩, B.algebraMap_mem t',
    mem_adjoin_simple_self A c, ?_⟩
  change finrank F B ∣ 2 * 2
  rw [← finrank_mul_finrank F A B]
  exact Nat.mul_dvd_mul hdy hdc

end ExoticS4.Characters.DoubleTwist
