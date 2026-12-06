module

public import ExoticS4.Paper.Characters.FiniteProjectiveImage
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic

/-!
# The tame fixed-point count

For X l.1546–1551, if every nonidentity element has two fixed points, an orbit
with large stabilizer forces an invariant point or pair.
-/

@[expose] public section

namespace ExoticS4.Characters.ProjectiveLine

open Finset

/-- An orbit of stabilizer order at least seven in the two-fixed-point count
forces an orbit of size at most two (X l.1546–1551). The set `S` indexes
the orbits whose stabilizers are nontrivial. -/
theorem exists_small_orbit_of_tame_count {ι : Type*}
    (S : Finset ι) (w : ι → ℕ) (h : ℕ)
    (hpos : ∀ i ∈ S, 0 < w i) (hdiv : ∀ i ∈ S, w i ∣ h)
    (hlt : ∀ i ∈ S, w i < h) (hcount : ∑ i ∈ S, (h - w i) = 2 * (h - 1))
    {large : ι} (hlarge : large ∈ S) (horder : 7 * w large ≤ h) :
    ∃ i ∈ S, w i ≤ 2 := by
  classical
  by_contra! hsmall
  have h7 : 7 ≤ h := by have := hpos large hlarge; omega
  let others := S.erase large
  have hsum : (∑ i ∈ others, (h - w i)) + (h - w large) = 2 * (h - 1) :=
    (sum_erase_add _ _ hlarge).trans hcount
  have hcard : others.card + 1 = S.card := card_erase_add_one hlarge
  have hle₁ : ∀ i ∈ S, 2 * w i ≤ h := by
    intro i hi
    obtain ⟨k, hk⟩ := hdiv i hi
    have hk₂ : 2 ≤ k := by
      have hi₀ := hpos i hi
      have hih := hlt i hi
      by_contra! hh
      interval_cases k <;> simp_all
    rw [hk, mul_comm 2]
    exact Nat.mul_le_mul_left _ hk₂
  have hh₁ : S.card * (h - 3) ≥ 2 * (h - 1) := calc
    S.card * (h - 3) = ∑ _i ∈ S, (h - 3) := (sum_const_nat (fun _ _ ↦ rfl)).symm
    _ ≥ ∑ i ∈ S, (h - w i) := sum_le_sum fun i hi ↦ Nat.sub_le_sub_left (hsmall i hi) _
    _ = _ := hcount
  have hthree : 3 ≤ S.card := by
    by_contra! hs
    have hh₂ := (Nat.mul_le_mul_right (h - 3) (show S.card ≤ 2 by omega)).trans' hh₁
    omega
  have htwo : others.card ≤ 2 := by
    by_contra! hs
    have hsums : others.card * h ≤ 2 * ∑ i ∈ others, (h - w i) := calc
      _ = ∑ _i ∈ others, h := (sum_const_nat (fun _ _ ↦ rfl)).symm
      _ ≤ ∑ i ∈ others, 2 * (h - w i) := by
        apply sum_le_sum
        intro i hi
        have hi' := hle₁ i (mem_of_mem_erase hi)
        omega
      _ = _ := (mul_sum ..).symm
    have hh := (Nat.mul_le_mul_right h (show 3 ≤ others.card by omega)).trans hsums
    omega
  obtain ⟨i, j, hij, heq⟩ := card_eq_two.mp (show others.card = 2 by omega)
  have hi : i ∈ S := mem_of_mem_erase (heq ▸ mem_insert_self _ _)
  have hj : j ∈ S := mem_of_mem_erase (heq ▸ mem_insert_of_mem (mem_singleton_self j))
  have hsumSize : w i + w j + w large = h + 2 := by
    rw [heq, sum_pair hij] at hsum
    have := hlt i hi
    have := hlt j hj
    have := hlt large hlarge
    omega
  have hhalf (k l : ι) (hk : k ∈ S) (hl : l ∈ S)
      (hs : w k + w l + w large = h + 2) : 2 * w k = h := by
    obtain ⟨n, hn⟩ := hdiv k hk
    have hnl : n ≤ 2 := by
      by_contra! hg
      have h₃ : 3 * w k ≤ h := by rw [hn, mul_comm 3]; exact Nat.mul_le_mul_left _ hg
      have h₂ := hle₁ l hl
      omega
    exact le_antisymm (hle₁ k hk) (hn ▸ by
      rw [mul_comm 2]
      exact Nat.mul_le_mul_left _ hnl)
  have hi₂ := hhalf i j hi hj hsumSize
  have hj₂ := hhalf j i hj hi (by omega)
  have hl := hsmall large hlarge
  omega


/-- A finite action in which each nonidentity element has two fixed points
has an orbit of at most two points whenever some stabilizer has order at least seven
(X l.1546–1551). -/
theorem exists_small_orbit_of_two_fixed_points {G X : Type*} [Group G] [MulAction G X]
    [Finite G] [Finite X]
    (hfixed : ∀ g : G, g ≠ 1 → Nat.card (MulAction.fixedBy X g) = 2)
    (x : X) (hx : 7 ≤ Nat.card (MulAction.stabilizer G x)) :
    ∃ y : X, Nat.card (MulAction.orbit G y) ≤ 2 := by
  classical
  let : Fintype G := Fintype.ofFinite _
  let O := MulAction.orbitRel.Quotient G X
  let : Fintype O := Fintype.ofFinite _
  let w (i : O) := Nat.card (MulAction.orbit G i.out)
  let h := Fintype.card G
  let S := univ.filter fun i : O ↦ w i < h
  have hstab (y : X) :
      Nat.card (MulAction.orbit G y) * Nat.card (MulAction.stabilizer G y) = h := by
    let : Fintype (MulAction.orbit G y) := Fintype.ofFinite _
    let : Fintype (MulAction.stabilizer G y) := Fintype.ofFinite _
    simpa only [Nat.card_eq_fintype_card] using
      MulAction.card_orbit_mul_card_stabilizer_eq_card_group G y
  have hcount := sum_card_fixedBy_ne_one_eq_sum_card_sub_orbit (G := G) (X := X)
  change _ = ∑ i : O, (h - w i) at hcount
  have hsum : (∑ g ∈ univ.erase (1 : G), Nat.card (MulAction.fixedBy X g)) =
      2 * (h - 1) := by
    rw [sum_const_nat (fun g hg ↦ hfixed g (mem_erase.mp hg).1),
      card_erase_of_mem (mem_univ _), card_univ, mul_comm]
  have hsum' : ∑ i ∈ S, (h - w i) = 2 * (h - 1) := by
    calc
      _ = ∑ i : O, (h - w i) := by
        refine sum_subset (filter_subset _ _) fun i _ hi ↦ ?_
        have hle : ¬ w i < h := fun hw ↦ hi (mem_filter.mpr ⟨mem_univ _, hw⟩)
        exact Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hle)
      _ = _ := hcount.symm.trans hsum
  have hwpos (i : O) : 0 < w i := by
    have : Nonempty (MulAction.orbit G i.out) := ⟨⟨_, MulAction.mem_orbit_self _⟩⟩
    exact Nat.card_pos
  let i : O := Quotient.mk'' x
  have hi := Quotient.out_eq' i
  have horbit : MulAction.orbit G i.out = MulAction.orbit G x :=
    MulAction.orbit_eq_iff.mpr (Quotient.exact' hi)
  have hlarge : 7 * w i ≤ h := by
    change 7 * Nat.card (MulAction.orbit G i.out) ≤ h
    rw [horbit, mul_comm 7, ← hstab x]
    exact Nat.mul_le_mul_left _ hx
  have hiS : i ∈ S := mem_filter.mpr ⟨mem_univ _, by have := hwpos i; omega⟩
  obtain ⟨j, _, hj⟩ := exists_small_orbit_of_tame_count S w h (fun _ _ ↦ hwpos _)
    (fun o _ ↦ ⟨_, (hstab o.out).symm⟩) (fun o ho ↦ (mem_filter.mp ho).2)
    hsum' hiS hlarge
  exact ⟨j.out, hj⟩

end ExoticS4.Characters.ProjectiveLine
