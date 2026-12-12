/-
Locally nilpotent endomorphisms: geometric-series invertibility of `1 - N`.

Paper F, Lemma 5.3 (F l.3113–3179) passes from "the difference of the source and target
actions on a Hom complex is locally nilpotent" to "an invertible map differing from another
by a locally nilpotent one is invertible", via the finite geometric series
`(1 - N)(1 + N + … + N^{k-1}) = 1 - N^k`. Mathlib has `IsNilpotent` only for elements of a
semiring; this file proves the pointwise version for `Module.End R M`.

This discharges item 6(b) of `blueprint/notes-F-companion.md` (§F): "L invertible,
L − R locally nilpotent and commuting implies R = L(Id − L⁻¹(L − R)) is invertible
(geometric series)".
-/
module

public import Mathlib

/-!
# Locally nilpotent endomorphisms

`N : Module.End R M` is **locally nilpotent** when every element of `M` is killed by some
power of `N`. No uniform exponent is required.

## Main declarations

* `isLocallyNilpotent` : the predicate.
* `one_sub_isUnit_of_locallyNilpotent` : if `N : Module.End R M` is locally nilpotent, then
  `1 - N` is a unit; the inverse is the finite geometric series `∑_{i < k} N ^ i`.
* `isUnit_sub_of_commute_of_locallyNilpotent` : if `u` is a unit, `N` is locally nilpotent
  and `Commute u N`, then `u - N` is a unit. This is the form of Lemma F:5.3 used for the
  comparison of source and target actions.
-/

@[expose] public section

namespace ExoticS4

section LocallyNilpotent

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- `N : Module.End R M` is locally nilpotent when every element of `M` is killed by some
power of `N`. -/
def IsLocallyNilpotent (N : Module.End R M) : Prop :=
  ∀ x : M, ∃ k : ℕ, (N ^ k) x = 0

/-- If `N` is locally nilpotent, `1 - N` is a unit of `Module.End R M`. -/
theorem one_sub_isUnit_of_locallyNilpotent {N : Module.End R M} (hN : IsLocallyNilpotent N) :
    IsUnit (1 - N : Module.End R M) := by
  have hinjective : Function.Injective (1 - N : Module.End R M) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx0 : x - N x = 0 := by
      have : ((1 - N : Module.End R M) x) = 0 := hx
      simpa [LinearMap.sub_apply, LinearMap.id_apply] using this
    have hNx : N x = x := (eq_of_sub_eq_zero hx0).symm
    obtain ⟨k, hk⟩ := hN x
    have hfix : ∀ k : ℕ, (N ^ k) x = x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ, mul_apply_eq_comp, hNx, ih]
    rw [hfix k] at hk
    exact hk
  have hsurjective : Function.Surjective (1 - N : Module.End R M) := by
    intro y
    obtain ⟨k, hk⟩ := hN y
    refine ⟨(∑ i ∈ Finset.range k, N ^ i) y, ?_⟩
    have hkey : (1 - N : Module.End R M) * (∑ i ∈ Finset.range k, N ^ i) = 1 - N ^ k := by
      have h := mul_geom_sum N k
      have h' : (1 - N : Module.End R M) = -(N - 1) := by
        ext; simp
      rw [h', neg_mul, h]
      ext z
      simp
    have : (1 - N) ((∑ i ∈ Finset.range k, N ^ i) y) =
        ((1 - N) * (∑ i ∈ Finset.range k, N ^ i)) y := rfl
    rw [this, hkey]
    change ((1 : Module.End R M) - N ^ k) y = y
    rw [LinearMap.sub_apply, one_apply_eq_self, hk, sub_zero]
  rw [Module.End.isUnit_iff]
  exact ⟨hinjective, hsurjective⟩

/-- If `u` is a unit of `Module.End R M`, `N` is locally nilpotent, and `u` commutes with
`N`, then `u - N` is a unit. This is the algebraic step of F Lemma 5.3 (F l.3161–3176):
the difference of the two actions is locally nilpotent, so inverting one side inverts the
other. -/
theorem isUnit_sub_of_commute_of_locallyNilpotent {u N : Module.End R M} (hu : IsUnit u)
    (hcomm : Commute u N) (hN : IsLocallyNilpotent N) : IsUnit (u - N) := by
  -- u - N = u * (1 - u⁻¹ * N); the second factor is a unit by the previous lemma.
  obtain ⟨unit, hu'⟩ := hu
  have hcomm' : Commute (↑unit⁻¹ : Module.End R M) N := by
    rw [← hu'] at hcomm
    exact Commute.units_inv_left hcomm
  have hkey : u - N = u * (1 - ↑unit⁻¹ * N) := by
    rw [← hu']
    have h1 : (↑unit : Module.End R M) * ((↑unit⁻¹) * N) = N := by
      rw [← mul_assoc, Units.mul_inv, one_mul]
    rw [mul_sub, mul_one, h1]
  rw [hkey]
  have hunit : IsUnit (1 - ↑unit⁻¹ * N) := by
    apply one_sub_isUnit_of_locallyNilpotent
    intro x
    obtain ⟨k, hk⟩ := hN x
    refine ⟨k, ?_⟩
    have hpow : (↑unit⁻¹ * N) ^ k = (↑unit⁻¹) ^ k * N ^ k := hcomm'.mul_pow k
    rw [hpow, mul_apply_eq_comp, hk, map_zero]
  rw [← hu']; exact unit.isUnit.mul hunit

end LocallyNilpotent

end ExoticS4
