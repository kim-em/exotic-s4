module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# The lower-bound step of Bombieri's curve count

On the unramified locus of a Galois cover, choose a geometric point above each
rational base point. In the resulting coordinates the Frobenius acts on each
fiber by left multiplication by an element of the deck group. This file counts
its fixed cosets in an intermediate cover, as needed at X l.1537–1545.

Reference: E. Bombieri, *Counting points on curves over finite fields*, §III.
-/

public section

namespace ExoticS4.Characters.Bombieri

open scoped Classical BigOperators

variable {G I : Type*} [Group G] [Fintype G] [Fintype I]

/-- Points with specified Frobenius substitution above the rational base locus
(X l.1537–1545, Bombieri §III). -/
@[expose] noncomputable def twistCount (σ : I → G) (γ : G) : ℕ :=
  ∑ i, (Finset.univ.filter fun u : G ↦ u⁻¹ * σ i * u = γ).card

/-- Rational points of the intermediate cover over the same locus (X l.1537–1545). -/
@[expose] noncomputable def fixedCosetCount (H : Subgroup G) (σ : I → G) : ℕ :=
  ∑ i, Nat.card {x : G ⧸ H // σ i • x = x}

omit [Fintype G] in
private theorem displacement_mem (H : Subgroup G) (s u : G) :
    u⁻¹ * s * u ∈ H ↔ s • (u : G ⧸ H) = (u : G ⧸ H) := by
  rw [mul_assoc, ← QuotientGroup.eq, eq_comm]
  rfl

private theorem card_displacements_mem (H : Subgroup G) (s : G) :
    (Finset.univ.filter fun u : G ↦ u⁻¹ * s * u ∈ H).card =
      Nat.card H * Nat.card {x : G ⧸ H // s • x = x} := by
  simpa [Nat.card_eq_fintype_card, Fintype.card_subtype, Set.preimage, displacement_mem] using
    Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet H {x | s • x = x})

/-- Averaging the twists belonging to the subgroup counts the fixed cosets,
with multiplicity the subgroup order (X l.1537–1545, Bombieri §III). -/
theorem sum_twistCount_subgroup (H : Subgroup G) (σ : I → G) :
    ∑ γ ∈ (H : Set G).toFinset, twistCount σ γ = Nat.card H * fixedCosetCount H σ := by
  simp only [twistCount, fixedCosetCount, Finset.mul_sum, Finset.sum_comm (s := (H : Set G).toFinset)]
  exact Finset.sum_congr rfl fun i _ ↦
    (Finset.sum_card_fiberwise_eq_card_filter Finset.univ (H : Set G).toFinset
      (fun u ↦ u⁻¹ * σ i * u)).trans (by simpa using card_displacements_mem H (σ i))

/-- Total mass of all twists on the unramified rational base locus
(X l.1537–1545, Bombieri §III). -/
theorem sum_twistCount (σ : I → G) :
    ∑ γ, twistCount σ γ = Fintype.card I * Fintype.card G := by
  simp only [twistCount, Finset.sum_comm (s := (Finset.univ : Finset G)) (t := (Finset.univ : Finset I))]
  simpa using
    (Finset.sum_congr (s₁ := (Finset.univ : Finset I)) rfl fun i _ ↦
      Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ (fun u ↦ u⁻¹ * σ i * u))

/-- Bombieri's lower-bound transfer for an intermediate (possibly non-Galois)
cover at X l.1537–1545. If at most `R` base points are discarded and each twist
outside `H` has at most `q + e` rational points, the loss is at most
`[G:H] R + ([G:H] - 1) e`. No bound on the identity twist is required. -/
theorem lower_fixedCosetCount (H : Subgroup G) (σ : I → G) (q R e : ℕ)
    (hbase : q ≤ Fintype.card I + R) (hupper : ∀ γ ∉ H, twistCount σ γ ≤ q + e) :
    q ≤ fixedCosetCount H σ + Nat.card (G ⧸ H) * R + (Nat.card (G ⧸ H) - 1) * e := by
  let S := (H : Set G).toFinset
  have hsum := Finset.sum_add_sum_compl S (twistCount σ)
  have hcom : ∑ γ ∈ Sᶜ, twistCount σ γ ≤ Sᶜ.card * (q + e) :=
    (Finset.sum_le_sum fun γ hγ ↦ hupper γ (by simpa [S] using hγ)).trans_eq (by simp)
  rw [sum_twistCount, show ∑ i ∈ S, twistCount σ i = _ from sum_twistCount_subgroup H σ] at hsum
  have hG : Fintype.card G = Nat.card (G ⧸ H) * Nat.card H :=
    Nat.card_eq_fintype_card.symm.trans H.card_eq_card_quotient_mul_card_subgroup
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := G ⧸ H)).ne'
  have hc : Sᶜ.card = d * Nat.card H := by
    simp [Finset.card_compl, S, ← Nat.card_eq_fintype_card, H.card_eq_card_quotient_mul_card_subgroup,
      hd, Nat.succ_mul]
  have hweighted := Nat.mul_le_mul_right (Fintype.card G) hbase
  simp only [hc, hG, hd, Nat.succ_eq_add_one, Nat.add_sub_cancel] at hsum hcom hweighted ⊢
  exact le_of_mul_le_mul_right (show q * Nat.card H ≤ _ * Nat.card H by linarith only [hsum, hcom, hweighted]) Nat.card_pos

end ExoticS4.Characters.Bombieri
