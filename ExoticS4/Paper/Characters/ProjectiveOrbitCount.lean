module

public import ExoticS4.Paper.Characters.ProjectiveSylowOrbits
public import ExoticS4.Paper.Characters.TameProjectiveAction
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic

/-!
# Fixed-point incidences with a wild orbit

For X l.1546–1551 the Sylow orbit accounts for all elements with one fixed
point. The other point stabilizers are at most two larger than the multiplier
group at the wild point.
-/

@[expose] public section

namespace ExoticS4.Characters.ProjectiveLine

open Finset

variable {G X : Type*} [Group G] [MulAction G X] [Finite G] [Finite X]

/-- Orbit–stabilizer with finite cardinalities, used in the fixed-point
incidences for X l.1546–1551. -/
theorem card_orbit_mul_card_stabilizer (x : X) :
    Nat.card (MulAction.orbit G x) * Nat.card (MulAction.stabilizer G x) = Nat.card G := by
  classical
  let : Fintype G := Fintype.ofFinite _
  let : Fintype (MulAction.orbit G x) := Fintype.ofFinite _
  let : Fintype (MulAction.stabilizer G x) := Fintype.ofFinite _
  simpa only [Nat.card_eq_fintype_card] using
    MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x

open scoped Classical in
/-- The stabilizer outside the wild orbit has order at most `c+2`, where
`c` is the multiplier group order at the wild point (X l.1546–1551). -/
theorem card_stabilizer_le_multiplier_add_two {p s c : ℕ} [Fact p.Prime]
    (hfixed : ∀ g : G, g ≠ 1 →
      Nat.card (MulAction.fixedBy X g) = if orderOf g = p then 1 else 2)
    (x y : X) (hy : y ∉ MulAction.orbit G x)
    (hs : 5 ≤ s) (hc : c < s)
    (hstabilizer : Nat.card (MulAction.stabilizer G x) = s * c)
    (horderP : Nat.card {g : G // orderOf g = p} = Nat.card (MulAction.orbit G x) * (s - 1)) :
    Nat.card (MulAction.stabilizer G y) ≤ c + 2 := by
  classical
  let : Fintype G := Fintype.ofFinite _
  let O := MulAction.orbitRel.Quotient G X
  let : Fintype O := Fintype.ofFinite _
  let h := Fintype.card G
  have heq : Nat.card G = h := Nat.card_eq_fintype_card
  let w (i : O) := Nat.card (MulAction.orbit G i.out)
  have hcount := sum_card_fixedBy_ne_one_eq_sum_card_sub_orbit (G := G) (X := X)
  change _ = ∑ i : O, (h - w i) at hcount
  let A := univ.erase (1 : G)
  have hpone : orderOf (1 : G) ≠ p := by
    simpa using (Fact.out : Nat.Prime p).ne_one.symm
  have hsub : A.filter (fun g ↦ orderOf g = p) = univ.filter (fun g ↦ orderOf g = p) := by
    ext g
    simp only [A, mem_filter, mem_erase, mem_univ, and_true, true_and, and_iff_right_iff_imp]
    exact fun hg h ↦ hpone (h ▸ hg)
  have hu : (A.filter (fun g ↦ orderOf g = p)).card = Nat.card {g : G // orderOf g = p} := by
    rw [hsub, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have htotal : (∑ i : O, (h - w i)) + Nat.card {g : G // orderOf g = p} =
      2 * (h - 1) := by
    rw [← hcount, ← hu, card_filter, ← sum_add_distrib]
    calc
      _ = ∑ _g ∈ A, 2 := by
        refine sum_congr rfl fun g hg ↦ ?_
        rw [hfixed g (mem_erase.mp hg).1]
        split <;> simp_all
      _ = _ := by simp [A, h, card_erase_of_mem, mul_comm]
  let i : O := Quotient.mk'' x
  let j : O := Quotient.mk'' y
  have ho (z : X) : MulAction.orbit G ((Quotient.mk'' z : O).out) = MulAction.orbit G z := by
    let a : O := Quotient.mk'' z
    have ha := Quotient.out_eq' a
    exact MulAction.orbit_eq_iff.mpr (Quotient.exact' ha)
  have hij : i ≠ j := fun hh ↦ hy (MulAction.mem_orbit_symm.mp (Quotient.exact' hh))
  have hpair : (h - w i) + (h - w j) ≤ ∑ k : O, (h - w k) := by
    rw [← sum_pair hij (f := fun k ↦ h - w k)]
    exact sum_le_sum_of_subset (subset_univ _)
  have hpos (z : X) : 0 < Nat.card (MulAction.orbit G z) := by
    have : Nonempty (MulAction.orbit G z) := ⟨⟨_, MulAction.mem_orbit_self _⟩⟩
    exact Nat.card_pos
  have hposStab (z : X) : 0 < Nat.card (MulAction.stabilizer G z) := Nat.card_pos
  have hle (z : X) : Nat.card (MulAction.orbit G z) ≤ h := by
    rw [← heq, ← card_orbit_mul_card_stabilizer (G := G) z]
    exact Nat.le_mul_of_pos_right _ (hposStab z)
  change (h - Nat.card (MulAction.orbit G i.out)) +
      (h - Nat.card (MulAction.orbit G j.out)) ≤ _ at hpair
  rw [ho x, ho y] at hpair
  rw [horderP] at htotal
  refine tame_stabilizer_le_multiplier_add_two hs hc (hposStab y) (hpos x) (hle x)
    (hle y) (by rw [← hstabilizer, card_orbit_mul_card_stabilizer (G := G), heq])
    ((card_orbit_mul_card_stabilizer (G := G) y).trans heq) ?_
  omega

end ExoticS4.Characters.ProjectiveLine
