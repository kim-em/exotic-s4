/-
Artin braid groups, Garside half-twist, unreduced and reduced Burau representations,
center of `B_3`, and Magnus–Peluso faithfulness of the reduced Burau representation on `B_3`.
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Artin braid groups, Garside half-twist, and Burau representations

This file formalizes the algebraic theory of Artin's braid groups `B_n` (`ArtinBraid n`),
the Garside half-twist `Δ_n` and centrality of the full twist `Δ_n²`, the unreduced and
reduced Burau representations over `LaurentPolynomial ℤ`, the specialization `B_3 → SL₂(ℤ)`,
the Magnus–Peluso faithfulness theorem for the reduced Burau representation on `B_3`, and the
determination of the center of `B_3`.

## Main declarations

* `ArtinBraid n`: Artin's braid group on `n` strands, defined via `PresentedGroup` on
  `Fin (n - 1)` with far-commutation (`braid_comm_far`) and adjacent Artin braid relations
  (`braid_adj_rel`).
* `braidToPerm`, `braidToPerm_surjective`, `PureBraid`: the canonical surjection onto
  `Equiv.Perm (Fin n)` and the pure braid subgroup.
* `writhe`, `abelianizationArtinBraidEquiv`: the exponent-sum homomorphism and the isomorphism
  `Group.Abelianization (ArtinBraid n) ≃* Multiplicative ℤ` for `n ≥ 2`.
* `garsideHalfTwist`, `garside_conj_sigma`, `garsideFullTwist_mem_center`,
  `sweep_pow_eq_garsideFullTwist`: the Garside half-twist `Δ_n`, the generator-reversing
  conjugation law `Δ_n * σ_i = σ_{n - 2 - i} * Δ_n`, centrality of `Δ_n²`, and the Coxeter
  power identity `(σ_0 ⋯ σ_{n-2})^n = Δ_n²`.
* `burauRep`, `det_burauRep`, `burauRep_mulVec_const`, `burauRep_eval_one_eq_permMatrix`:
  the unreduced Burau representation `B_n → GL_n(ℤ[T, T⁻¹])`.
* `reducedBurauRep`, `det_reducedBurauRep`, `reducedBurauRep_garsideFullTwist`:
  the reduced Burau representation `B_n → GL_{n-1}(ℤ[T, T⁻¹])`.
* `braidThreeToSL2`, `braidThreeToSL2_surjective`, `ker_braidThreeToSL2`,
  `reducedBurauRep_B3_injective`, `center_artinBraid_three_eq_zpowers`:
  the surjection `B_3 ↠ SL₂(ℤ)` at `T = -1`, Magnus–Peluso injectivity of `reducedBurauRep 3`,
  and `Z(B_3) = ⟨Δ_3²⟩`.
* `braidThree_coxeter_cube`, `braidFour_coxeter_pow_four`, `braidFourToThree`:
  explicit 3-strand and 4-strand half-twist and pillowcase quotient identities.
-/

@[expose] public noncomputable section

namespace ExoticS4.ArtinBraidBurau

open scoped Matrix

/-! ### Section 1: Artin braid group `ArtinBraid n` and universal property -/

/-- The far-commutation relator `σ_i σ_j (σ_j σ_i)⁻¹` in `FreeGroup (Fin (n - 1))`. -/
def braidFarRel {n : ℕ} (i j : Fin (n - 1)) : FreeGroup (Fin (n - 1)) :=
  FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹

/-- The adjacent Artin braid relator `σ_i σ_j σ_i (σ_j σ_i σ_j)⁻¹` in `FreeGroup (Fin (n - 1))`. -/
def braidAdjRel {n : ℕ} (i j : Fin (n - 1)) : FreeGroup (Fin (n - 1)) :=
  FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
    (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹

/-- The defining set of Artin braid relations on `n - 1` generators. -/
def braidRels (n : ℕ) : Set (FreeGroup (Fin (n - 1))) :=
  {r | (∃ i j : Fin (n - 1), i.val + 2 ≤ j.val ∧ r = braidFarRel i j) ∨
       (∃ i j : Fin (n - 1), i.val + 1 = j.val ∧ r = braidAdjRel i j)}

/-- Artin's braid group `B_n` on `n` strands, presented on `n - 1` generators `σ_0, …, σ_{n-2}`. -/
abbrev ArtinBraid (n : ℕ) : Type := PresentedGroup (braidRels n)

/-- The `i`-th Artin braid generator `σ_i ∈ ArtinBraid n`. -/
def sigma {n : ℕ} (i : Fin (n - 1)) : ArtinBraid n :=
  PresentedGroup.of i

/-- Far-commutation relation `σ_i * σ_j = σ_j * σ_i` when `i + 2 ≤ j`. -/
theorem braid_comm_far_of_le {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val) :
    sigma i * sigma j = sigma j * sigma i := by
  refine PresentedGroup.mk_eq_mk_of_mul_inv_mem ?_
  exact Or.inl ⟨i, j, h, rfl⟩

/-- Far-commutation relation `σ_i * σ_j = σ_j * σ_i` whenever `|i - j| ≥ 2`. -/
theorem braid_comm_far {n : ℕ} {i j : Fin (n - 1)}
    (h : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) :
    sigma i * sigma j = sigma j * sigma i := by
  rcases h with hij | hji
  · exact braid_comm_far_of_le hij
  · exact (braid_comm_far_of_le hji).symm

/-- Adjacent Artin braid relation `σ_i * σ_j * σ_i = σ_j * σ_i * σ_j` when `j = i + 1`. -/
theorem braid_adj_rel {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    sigma i * sigma j * sigma i = sigma j * sigma i * sigma j := by
  refine PresentedGroup.mk_eq_mk_of_mul_inv_mem ?_
  exact Or.inr ⟨i, j, h, rfl⟩

/-- Universal lifting property of `ArtinBraid n`: any assignment `Fin (n - 1) → G` satisfying
far-commutation (`i + 2 ≤ j`) and adjacent Artin braid relations (`i + 1 = j`) extends uniquely
to a group homomorphism `ArtinBraid n →* G`. -/
def lift {n : ℕ} {G : Type*} [Group G] (f : Fin (n - 1) → G)
    (hfar : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → f i * f j = f j * f i)
    (hadj : ∀ i j : Fin (n - 1), i.val + 1 = j.val →
      f i * f j * f i = f j * f i * f j) :
    ArtinBraid n →* G :=
  PresentedGroup.toGroup (f := f) fun r hr => by
    rcases hr with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
    · simp only [braidFarRel, map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [hfar i j hij, mul_inv_cancel]
    · simp only [braidAdjRel, map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [hadj i j hij, mul_inv_cancel]

@[simp]
theorem lift_sigma {n : ℕ} {G : Type*} [Group G] (f : Fin (n - 1) → G)
    (hfar : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → f i * f j = f j * f i)
    (hadj : ∀ i j : Fin (n - 1), i.val + 1 = j.val →
      f i * f j * f i = f j * f i * f j)
    (i : Fin (n - 1)) :
    lift f hfar hadj (sigma i) = f i :=
  PresentedGroup.toGroup.of _

theorem hom_ext {n : ℕ} {G : Type*} [Group G] {φ ψ : ArtinBraid n →* G}
    (h : ∀ i : Fin (n - 1), φ (sigma i) = ψ (sigma i)) : φ = ψ :=
  PresentedGroup.ext h

theorem closure_range_sigma (n : ℕ) :
    Subgroup.closure (Set.range (sigma (n := n))) = ⊤ :=
  PresentedGroup.closure_range_of (braidRels n)

theorem generated_by_sigma {n : ℕ} (H : Subgroup (ArtinBraid n))
    (h : ∀ i : Fin (n - 1), sigma i ∈ H) (b : ArtinBraid n) : b ∈ H :=
  PresentedGroup.generated_by (braidRels n) H h b

/-- `ArtinBraid 0` is trivial. -/
theorem subsingleton_artinBraid_zero : Subsingleton (ArtinBraid 0) := by
  refine ⟨fun a b => ?_⟩
  have ha : a ∈ (⊥ : Subgroup (ArtinBraid 0)) :=
    generated_by_sigma ⊥ (fun i => Fin.elim0 i) a
  have hb : b ∈ (⊥ : Subgroup (ArtinBraid 0)) :=
    generated_by_sigma ⊥ (fun i => Fin.elim0 i) b
  rw [Subgroup.mem_bot] at ha hb
  rw [ha, hb]

/-- `ArtinBraid 1` is trivial. -/
theorem subsingleton_artinBraid_one : Subsingleton (ArtinBraid 1) := by
  refine ⟨fun a b => ?_⟩
  have ha : a ∈ (⊥ : Subgroup (ArtinBraid 1)) :=
    generated_by_sigma ⊥ (fun i => Fin.elim0 i) a
  have hb : b ∈ (⊥ : Subgroup (ArtinBraid 1)) :=
    generated_by_sigma ⊥ (fun i => Fin.elim0 i) b
  rw [Subgroup.mem_bot] at ha hb
  rw [ha, hb]

/-- `ArtinBraid 2` is isomorphic to `Multiplicative ℤ`, generated by `σ_0`. -/
def artinBraidTwoEquiv : ArtinBraid 2 ≃* Multiplicative ℤ :=
  MonoidHom.toMulEquiv
    (lift (fun _ => Multiplicative.ofAdd (1 : ℤ))
      (fun i j hij => absurd hij (by omega))
      (fun i j hij => absurd hij (by omega)))
    (zpowersHom (ArtinBraid 2) (sigma ⟨0, by omega⟩))
    (hom_ext fun i => by
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hi
      simp [zpowersHom])
    (MonoidHom.ext fun x => by
      induction x using Multiplicative.rec with
      | ofAdd k =>
        apply Multiplicative.toAdd.injective
        simp [zpowersHom, toAdd_zpow])

/-! #### Stabilization embeddings -/

/-- Canonical embedding `ArtinBraid k →* ArtinBraid (k + 1)` adding an idle strand on the right. -/
def embedSucc (k : ℕ) : ArtinBraid k →* ArtinBraid (k + 1) :=
  lift (fun i => sigma ⟨i.val, by omega⟩)
    (fun i j hij => braid_comm_far_of_le (by simpa using hij))
    (fun i j hij => braid_adj_rel (by simpa using hij))

@[simp]
theorem embedSucc_sigma (k : ℕ) (i : Fin (k - 1)) :
    embedSucc k (sigma i) = sigma ⟨i.val, by omega⟩ :=
  lift_sigma _ _ _ i

/-- Shifted embedding `ArtinBraid k →* ArtinBraid (k + 1)` adding an idle strand on the left. -/
def embedShift (k : ℕ) : ArtinBraid k →* ArtinBraid (k + 1) :=
  lift (fun i => sigma ⟨i.val + 1, by omega⟩)
    (fun i j hij => braid_comm_far_of_le (by simpa using hij))
    (fun i j hij => braid_adj_rel (by simpa using hij))

@[simp]
theorem embedShift_sigma (k : ℕ) (i : Fin (k - 1)) :
    embedShift k (sigma i) = sigma ⟨i.val + 1, by omega⟩ :=
  lift_sigma _ _ _ i

/-- Canonical embedding `ArtinBraid k →* ArtinBraid m` for `k ≤ m`. -/
def embedLe {k m : ℕ} (h : k ≤ m) : ArtinBraid k →* ArtinBraid m :=
  lift (fun i => sigma ⟨i.val, by omega⟩)
    (fun i j hij => braid_comm_far_of_le (by simpa using hij))
    (fun i j hij => braid_adj_rel (by simpa using hij))

@[simp]
theorem embedLe_sigma {k m : ℕ} (h : k ≤ m) (i : Fin (k - 1)) :
    embedLe h (sigma i) = sigma ⟨i.val, by omega⟩ :=
  lift_sigma _ _ _ i

theorem embedLe_refl (k : ℕ) : embedLe (le_refl k) = MonoidHom.id (ArtinBraid k) :=
  hom_ext fun i => by simp

theorem embedLe_comp_embedSucc {k m : ℕ} (h : k + 1 ≤ m) :
    (embedLe h).comp (embedSucc k) = embedLe (Nat.le_of_succ_le h) :=
  hom_ext fun i => by simp

theorem embedSucc_comp_embedShift (k : ℕ) :
    (embedSucc (k + 1)).comp (embedShift k) = (embedShift (k + 1)).comp (embedSucc k) :=
  hom_ext fun i => by simp

theorem embedSucc_embedSucc_comm_sigma_last (k : ℕ) (x : ArtinBraid k) :
    embedSucc (k + 1) (embedSucc k x) * sigma ⟨k, by omega⟩ =
      sigma ⟨k, by omega⟩ * embedSucc (k + 1) (embedSucc k x) := by
  let H : Subgroup (ArtinBraid k) :=
    { carrier := {x | embedSucc (k + 1) (embedSucc k x) * sigma ⟨k, by omega⟩ =
        sigma ⟨k, by omega⟩ * embedSucc (k + 1) (embedSucc k x)}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢
        calc embedSucc (k + 1) (embedSucc k a) * embedSucc (k + 1) (embedSucc k b) *
              sigma ⟨k, by omega⟩
            = embedSucc (k + 1) (embedSucc k a) *
                (embedSucc (k + 1) (embedSucc k b) * sigma ⟨k, by omega⟩) := mul_assoc _ _ _
          _ = embedSucc (k + 1) (embedSucc k a) *
                (sigma ⟨k, by omega⟩ * embedSucc (k + 1) (embedSucc k b)) := by rw [hb]
          _ = (embedSucc (k + 1) (embedSucc k a) * sigma ⟨k, by omega⟩) *
                embedSucc (k + 1) (embedSucc k b) := (mul_assoc _ _ _).symm
          _ = (sigma ⟨k, by omega⟩ * embedSucc (k + 1) (embedSucc k a)) *
                embedSucc (k + 1) (embedSucc k b) := by rw [ha]
          _ = sigma ⟨k, by omega⟩ *
                (embedSucc (k + 1) (embedSucc k a) * embedSucc (k + 1) (embedSucc k b)) :=
              mul_assoc _ _ _
      one_mem' := by simp
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq, map_inv] at ha ⊢
        have := congrArg (fun t => (embedSucc (k + 1) (embedSucc k a))⁻¹ * t *
          (embedSucc (k + 1) (embedSucc k a))⁻¹) ha.symm
        simpa [mul_assoc] using this }
  exact generated_by_sigma H (fun i => by
    change embedSucc (k + 1) (embedSucc k (sigma i)) * sigma ⟨k, by omega⟩ =
      sigma ⟨k, by omega⟩ * embedSucc (k + 1) (embedSucc k (sigma i))
    simp only [embedSucc_sigma]
    exact braid_comm_far_of_le (by dsimp; omega)) x

/-! ### Section 2: Permutation homomorphism, pure braids, writhe, and abelianization -/

/-- Adjacent transposition `(i, i + 1)` in `Equiv.Perm (Fin n)`. -/
def swapGen {n : ℕ} (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩

theorem swapGen_comm_far {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val) :
    swapGen i * swapGen j = swapGen j * swapGen i := by
  ext k
  simp only [Equiv.Perm.mul_apply, swapGen]
  set i0 : Fin n := ⟨i.val, by omega⟩
  set i1 : Fin n := ⟨i.val + 1, by omega⟩
  set j0 : Fin n := ⟨j.val, by omega⟩
  set j1 : Fin n := ⟨j.val + 1, by omega⟩
  have hne00 : i0 ≠ j0 := by intro heq; have := congrArg Fin.val heq; dsimp [i0, j0] at this; omega
  have hne01 : i0 ≠ j1 := by intro heq; have := congrArg Fin.val heq; dsimp [i0, j1] at this; omega
  have hne10 : i1 ≠ j0 := by intro heq; have := congrArg Fin.val heq; dsimp [i1, j0] at this; omega
  have hne11 : i1 ≠ j1 := by intro heq; have := congrArg Fin.val heq; dsimp [i1, j1] at this; omega
  by_cases hk0 : k = i0
  · subst hk0; simp [Equiv.swap_apply_of_ne_of_ne, hne00, hne01, hne10, hne11]
  · by_cases hk1 : k = i1
    · subst hk1; simp [Equiv.swap_apply_of_ne_of_ne, hne00, hne01, hne10, hne11]
    · by_cases hk2 : k = j0
      · subst hk2
        simp [Equiv.swap_apply_of_ne_of_ne, hne00.symm, hne01.symm, hne10.symm, hne11.symm]
      · by_cases hk3 : k = j1
        · subst hk3
          simp [Equiv.swap_apply_of_ne_of_ne, hne00.symm, hne01.symm, hne10.symm, hne11.symm]
        · simp [Equiv.swap_apply_of_ne_of_ne, hk0, hk1, hk2, hk3]

theorem swapGen_adj_rel {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    swapGen i * swapGen j * swapGen i = swapGen j * swapGen i * swapGen j := by
  ext k
  simp only [Equiv.Perm.mul_apply, swapGen]
  set i0 : Fin n := ⟨i.val, by omega⟩
  set i1 : Fin n := ⟨i.val + 1, by omega⟩
  set i2 : Fin n := ⟨j.val + 1, by omega⟩
  have hj0 : (⟨j.val, by omega⟩ : Fin n) = i1 := Fin.ext h.symm
  rw [hj0]
  have h01 : i0 ≠ i1 := by intro heq; have := congrArg Fin.val heq; dsimp [i0, i1] at this; omega
  have h02 : i0 ≠ i2 := by intro heq; have := congrArg Fin.val heq; dsimp [i0, i2] at this; omega
  have h12 : i1 ≠ i2 := by intro heq; have := congrArg Fin.val heq; dsimp [i1, i2] at this; omega
  by_cases hk0 : k = i0
  · subst hk0
    rw [Equiv.swap_apply_left, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm,
      Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left, Equiv.swap_apply_left]
  · by_cases hk1 : k = i1
    · subst hk1
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm,
        Equiv.swap_apply_right]
    · by_cases hk2 : k = i2
      · subst hk2
        rw [Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm, Equiv.swap_apply_right,
          Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h01 h02]
      · simp [Equiv.swap_apply_of_ne_of_ne, hk0, hk1, hk2]

/-- The canonical permutation homomorphism `ArtinBraid n →* Equiv.Perm (Fin n)`
sending `σ_i` to the adjacent transposition `(i, i + 1)`. -/
def braidToPerm (n : ℕ) : ArtinBraid n →* Equiv.Perm (Fin n) :=
  lift (swapGen (n := n)) (fun _ _ h => swapGen_comm_far h) (fun _ _ h => swapGen_adj_rel h)

@[simp]
theorem braidToPerm_sigma {n : ℕ} (i : Fin (n - 1)) :
    braidToPerm n (sigma i) = swapGen i :=
  lift_sigma _ _ _ i

private theorem swap_mem_range_braidToPerm_of_lt {n : ℕ} :
    ∀ d : ℕ, ∀ a b : Fin n, a.val < b.val → b.val - a.val = d →
      Equiv.swap a b ∈ (braidToPerm n).range
  | 0, a, b, hlt, hd => by omega
  | 1, a, b, hlt, hd => by
    refine ⟨sigma ⟨a.val, by have := b.isLt; omega⟩, ?_⟩
    rw [braidToPerm_sigma]
    unfold swapGen
    have hb : (⟨a.val + 1, by have := b.isLt; omega⟩ : Fin n) = b := Fin.ext (by dsimp; omega)
    rw [hb]
  | d + 2, a, b, hlt, hd => by
    let c : Fin n := ⟨a.val + 1, by omega⟩
    have hac : Equiv.swap a c ∈ (braidToPerm n).range := by
      refine ⟨sigma ⟨a.val, by omega⟩, ?_⟩
      rw [braidToPerm_sigma]
      rfl
    have hcb : Equiv.swap c b ∈ (braidToPerm n).range :=
      swap_mem_range_braidToPerm_of_lt (d + 1) c b (by dsimp [c]; omega) (by dsimp [c]; omega)
    have hac_ne : a ≠ c := by intro heq; have := congrArg Fin.val heq; dsimp [c] at this; omega
    have hab_ne : a ≠ b := by intro heq; have := congrArg Fin.val heq; omega
    have hcb_ne : c ≠ b := by intro heq; have := congrArg Fin.val heq; dsimp [c] at this; omega
    have hEq : Equiv.swap a b = Equiv.swap a c * Equiv.swap c b * Equiv.swap a c := by
      ext k
      simp only [Equiv.Perm.mul_apply]
      by_cases hka : k = a
      · subst hka
        simp [Equiv.swap_apply_of_ne_of_ne, hab_ne.symm, hcb_ne.symm]
      · by_cases hkb : k = b
        · subst hkb
          simp [Equiv.swap_apply_of_ne_of_ne, hab_ne.symm, hcb_ne.symm]
        · by_cases hkc : k = c
          · subst hkc
            simp [Equiv.swap_apply_of_ne_of_ne, hac_ne, hab_ne, hcb_ne, hac_ne.symm]
          · simp [Equiv.swap_apply_of_ne_of_ne, hka, hkb, hkc]
    rw [hEq]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hac hcb) hac

/-- `braidToPerm n : ArtinBraid n →* Equiv.Perm (Fin n)` is surjective for all `n`. -/
theorem braidToPerm_surjective (n : ℕ) : Function.Surjective (braidToPerm n) := by
  intro π
  suffices h : π ∈ (braidToPerm n).range from h
  refine Equiv.Perm.swap_induction_on π (one_mem _) fun f x y hxy hf => ?_
  have hswap : Equiv.swap x y ∈ (braidToPerm n).range := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hlt | hgt
    · exact swap_mem_range_braidToPerm_of_lt (y.val - x.val) x y hlt rfl
    · rw [Equiv.swap_comm]
      exact swap_mem_range_braidToPerm_of_lt (x.val - y.val) y x hgt rfl
  exact Subgroup.mul_mem _ hswap hf

/-- The pure braid group `P_n := ker (braidToPerm n)`. -/
def PureBraid (n : ℕ) : Subgroup (ArtinBraid n) :=
  (braidToPerm n).ker

/-- Every squared generator `σ_i²` is a pure braid. -/
theorem sigma_sq_mem_pureBraid {n : ℕ} (i : Fin (n - 1)) :
    sigma i ^ 2 ∈ PureBraid n := by
  rw [PureBraid, MonoidHom.mem_ker, map_pow, braidToPerm_sigma, sq]
  exact Equiv.swap_mul_self _ _

/-- The writhe (exponent-sum) homomorphism `ArtinBraid n →* Multiplicative ℤ`. -/
def writhe (n : ℕ) : ArtinBraid n →* Multiplicative ℤ :=
  lift (fun _ => Multiplicative.ofAdd (1 : ℤ))
    (fun _ _ _ => mul_comm _ _)
    (fun _ _ _ => by simp [mul_comm])

@[simp]
theorem writhe_sigma {n : ℕ} (i : Fin (n - 1)) :
    writhe n (sigma i) = Multiplicative.ofAdd (1 : ℤ) :=
  lift_sigma _ _ _ i

/-- The integer-valued writhe `b ↦ toAdd (writhe n b)`. -/
def writheInt {n : ℕ} (b : ArtinBraid n) : ℤ :=
  Multiplicative.toAdd (writhe n b)

@[simp]
theorem writheInt_one (n : ℕ) : writheInt (1 : ArtinBraid n) = 0 := by
  simp [writheInt]

@[simp]
theorem writheInt_sigma {n : ℕ} (i : Fin (n - 1)) : writheInt (sigma i) = 1 := by
  simp [writheInt]

@[simp]
theorem writheInt_mul {n : ℕ} (a b : ArtinBraid n) :
    writheInt (a * b) = writheInt a + writheInt b := by
  simp [writheInt]

@[simp]
theorem writheInt_inv {n : ℕ} (a : ArtinBraid n) :
    writheInt a⁻¹ = -writheInt a := by
  simp [writheInt]

@[simp]
theorem writheInt_pow {n : ℕ} (a : ArtinBraid n) (k : ℕ) :
    writheInt (a ^ k) = k * writheInt a := by
  simp [writheInt]

@[simp]
theorem writheInt_zpow {n : ℕ} (a : ArtinBraid n) (k : ℤ) :
    writheInt (a ^ k) = k * writheInt a := by
  simp [writheInt]

theorem writheInt_embedSucc {k : ℕ} (x : ArtinBraid k) :
    writheInt (embedSucc k x) = writheInt x := by
  have h : (writhe (k + 1)).comp (embedSucc k) = writhe k :=
    hom_ext fun i => by simp
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h x)

/-- In `Group.Abelianization (ArtinBraid n)`, all Artin generators `σ_i` have the same image. -/
theorem abelianization_sigma_eq {n : ℕ} (i j : Fin (n - 1)) :
    Group.Abelianization.of (sigma i) = Group.Abelianization.of (sigma j) := by
  have hadj : ∀ m : ℕ, (hm : m + 1 < n - 1) →
      Group.Abelianization.of (sigma (n := n) ⟨m, by omega⟩) =
      Group.Abelianization.of (sigma (n := n) ⟨m + 1, hm⟩) := fun m hm => by
    have hrel := congrArg Group.Abelianization.of
      (braid_adj_rel (n := n) (i := ⟨m, by omega⟩) (j := ⟨m + 1, hm⟩) rfl)
    simp only [map_mul] at hrel
    have h1 :
        Group.Abelianization.of (sigma (n := n) ⟨m, by omega⟩) *
          Group.Abelianization.of (sigma (n := n) ⟨m + 1, hm⟩) *
          Group.Abelianization.of (sigma (n := n) ⟨m, by omega⟩) =
        Group.Abelianization.of (sigma (n := n) ⟨m, by omega⟩) *
          Group.Abelianization.of (sigma (n := n) ⟨m + 1, hm⟩) *
          Group.Abelianization.of (sigma (n := n) ⟨m + 1, hm⟩) := by
      calc _ = Group.Abelianization.of (sigma (n := n) ⟨m + 1, hm⟩) *
              Group.Abelianization.of (sigma (n := n) ⟨m, by omega⟩) *
              Group.Abelianization.of (sigma (n := n) ⟨m + 1, hm⟩) := hrel
        _ = _ := by rw [mul_comm (Group.Abelianization.of (sigma (n := n) ⟨m + 1, hm⟩))]
    exact mul_left_cancel h1
  have hzero : ∀ k : ℕ, (hk : k < n - 1) →
      Group.Abelianization.of (sigma (n := n) ⟨k, hk⟩) =
      Group.Abelianization.of (sigma (n := n) ⟨0, by omega⟩) := fun k => by
    induction k with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [← hadj m hm, ih (by omega)]
  rw [hzero i.val i.isLt, hzero j.val j.isLt]

/-- For every `n ≥ 2`, the abelianization of `ArtinBraid n` is isomorphic to `Multiplicative ℤ`
via the writhe homomorphism. -/
def abelianizationArtinBraidEquiv {n : ℕ} (hn : 2 ≤ n) :
    Group.Abelianization (ArtinBraid n) ≃* Multiplicative ℤ :=
  MonoidHom.toMulEquiv
    (Group.Abelianization.lift (writhe n))
    (zpowersHom (Group.Abelianization (ArtinBraid n))
      (Group.Abelianization.of (sigma ⟨0, by omega⟩)))
    (MonoidHom.ext fun x => QuotientGroup.induction_on x fun b => by
      change (zpowersHom _ _).comp ((Group.Abelianization.lift (writhe n)).comp
        Group.Abelianization.of) b = Group.Abelianization.of b
      have h : (zpowersHom (Group.Abelianization (ArtinBraid n))
          (Group.Abelianization.of (sigma ⟨0, by omega⟩))).comp
          ((Group.Abelianization.lift (writhe n)).comp Group.Abelianization.of) =
          Group.Abelianization.of :=
        hom_ext fun i => by
          simp only [MonoidHom.comp_apply, Group.Abelianization.lift_apply_of, writhe_sigma]
          change (Group.Abelianization.of (sigma (n := n) ⟨0, by omega⟩)) ^ (1 : ℤ) = _
          rw [zpow_one]
          exact abelianization_sigma_eq ⟨0, by omega⟩ i
      exact DFunLike.congr_fun h b)
    (MonoidHom.ext fun x => by
      induction x using Multiplicative.rec with
      | ofAdd k =>
        apply Multiplicative.toAdd.injective
        simp [zpowersHom, toAdd_zpow])

/-! ### Section 3: Garside half-twist `Δ_n`, Coxeter power, and centrality of `Δ_n²` -/

/-- The positive sweep braid `β_k = σ_0 * σ_1 * ⋯ * σ_{k-1} ∈ ArtinBraid (k + 1)`. -/
def sweep : (k : ℕ) → ArtinBraid (k + 1)
  | 0 => 1
  | k + 1 => embedSucc (k + 1) (sweep k) * sigma ⟨k, by omega⟩

/-- The reversed sweep braid `γ_k = σ_{k-1} * ⋯ * σ_1 * σ_0 ∈ ArtinBraid (k + 1)`. -/
def revSweep : (k : ℕ) → ArtinBraid (k + 1)
  | 0 => 1
  | k + 1 => embedShift (k + 1) (revSweep k) * sigma ⟨0, by omega⟩

@[simp]
theorem sweep_zero : sweep 0 = 1 := rfl

@[simp]
theorem sweep_one : sweep 1 = sigma ⟨0, by omega⟩ := by
  simp [sweep]

@[simp]
theorem revSweep_zero : revSweep 0 = 1 := rfl

@[simp]
theorem revSweep_one : revSweep 1 = sigma ⟨0, by omega⟩ := by
  simp [revSweep]

/-- Alternative decomposition `β_{k+1} = σ_0 * embedShift (k + 1) β_k`. -/
theorem sweep_eq_sigma_zero_mul_embedShift :
    ∀ k : ℕ, sweep (k + 1) = sigma ⟨0, by omega⟩ * embedShift (k + 1) (sweep k)
  | 0 => by simp [sweep]
  | k + 1 => by
    conv_lhs => rw [sweep, sweep_eq_sigma_zero_mul_embedShift k, map_mul, embedSucc_sigma]
    have hcomp := DFunLike.congr_fun (embedSucc_comp_embedShift (k + 1)) (sweep k)
    simp only [MonoidHom.comp_apply] at hcomp
    rw [hcomp, mul_assoc, ← embedShift_sigma (k + 2) ⟨k, by omega⟩, ← map_mul]
    rfl

/-- Pushing a generator `σ_i` (`i < k - 1`) through the sweep shifts its index by `+1`:
`β_k * σ_i = σ_{i+1} * β_k`. -/
theorem sweep_mul_sigma_lt :
    ∀ (k : ℕ) (i : Fin (k - 1)),
      sweep k * sigma ⟨i.val, by omega⟩ = sigma ⟨i.val + 1, by omega⟩ * sweep k
  | 0, i => Fin.elim0 i
  | 1, i => Fin.elim0 i
  | k + 2, i => by
    by_cases hi : i.val + 1 < k + 1
    · rw [sweep, mul_assoc]
      have hcomm :
          sigma (n := k + 3) ⟨k + 1, by omega⟩ * sigma ⟨i.val, by omega⟩ =
          sigma ⟨i.val, by omega⟩ * sigma ⟨k + 1, by omega⟩ :=
        braid_comm_far (Or.inr (by dsimp; omega))
      rw [hcomm, ← mul_assoc, ← embedSucc_sigma (k + 2) ⟨i.val, by omega⟩, ← map_mul]
      rw [sweep_mul_sigma_lt (k + 1) ⟨i.val, by omega⟩, map_mul, embedSucc_sigma, mul_assoc]
    · have hik : i.val = k := by have := i.isLt; omega
      have hfi : (⟨i.val, by omega⟩ : Fin (k + 2)) = ⟨k, by omega⟩ := Fin.ext hik
      have hfi1 : (⟨i.val + 1, by omega⟩ : Fin (k + 2)) = ⟨k + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfi, hfi1]
      change (embedSucc (k + 2) (embedSucc (k + 1) (sweep k) * sigma ⟨k, by omega⟩) *
        sigma ⟨k + 1, by omega⟩) * sigma ⟨k, by omega⟩ =
        sigma ⟨k + 1, by omega⟩ *
        (embedSucc (k + 2) (embedSucc (k + 1) (sweep k) * sigma ⟨k, by omega⟩) *
        sigma ⟨k + 1, by omega⟩)
      rw [map_mul, embedSucc_sigma]
      have hadj := braid_adj_rel (n := k + 3) (i := ⟨k, by omega⟩) (j := ⟨k + 1, by omega⟩) rfl
      have hcomm := embedSucc_embedSucc_comm_sigma_last (k + 1) (sweep k)
      calc embedSucc (k + 2) (embedSucc (k + 1) (sweep k)) * sigma ⟨k, by omega⟩ *
            sigma ⟨k + 1, by omega⟩ * sigma ⟨k, by omega⟩
          = embedSucc (k + 2) (embedSucc (k + 1) (sweep k)) *
              (sigma ⟨k, by omega⟩ * sigma ⟨k + 1, by omega⟩ * sigma ⟨k, by omega⟩) := by
            group
        _ = embedSucc (k + 2) (embedSucc (k + 1) (sweep k)) *
              (sigma ⟨k + 1, by omega⟩ * sigma ⟨k, by omega⟩ * sigma ⟨k + 1, by omega⟩) := by
            rw [hadj]
        _ = (embedSucc (k + 2) (embedSucc (k + 1) (sweep k)) * sigma ⟨k + 1, by omega⟩) *
              sigma ⟨k, by omega⟩ * sigma ⟨k + 1, by omega⟩ := by group
        _ = (sigma ⟨k + 1, by omega⟩ * embedSucc (k + 2) (embedSucc (k + 1) (sweep k))) *
              sigma ⟨k, by omega⟩ * sigma ⟨k + 1, by omega⟩ := by rw [hcomm]
        _ = sigma ⟨k + 1, by omega⟩ *
              (embedSucc (k + 2) (embedSucc (k + 1) (sweep k)) * sigma ⟨k, by omega⟩ *
              sigma ⟨k + 1, by omega⟩) := by group

/-- Conjugating `embedSucc k x` by `β_k` produces `embedShift k x`. -/
theorem sweep_mul_embedSucc (k : ℕ) (x : ArtinBraid k) :
    sweep k * embedSucc k x = embedShift k x * sweep k := by
  let conjHom : ArtinBraid k →* ArtinBraid (k + 1) :=
    (MulAut.conj (sweep k)).toMonoidHom.comp (embedSucc k)
  have h : conjHom = embedShift k :=
    hom_ext fun i => by
      simp only [conjHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        embedSucc_sigma, embedShift_sigma]
      rw [sweep_mul_sigma_lt k i, mul_inv_cancel_right]
  have hx := DFunLike.congr_fun h x
  simp only [conjHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hx
  exact eq_mul_of_mul_inv_eq hx

/-- Key square identity `β_{k+1} * β_{k+1} = σ_0 * β_{k+1} * embedSucc (k + 1) β_k`. -/
theorem sweep_sq (k : ℕ) :
    sweep (k + 1) * sweep (k + 1) =
      sigma ⟨0, by omega⟩ * sweep (k + 1) * embedSucc (k + 1) (sweep k) := by
  calc sweep (k + 1) * sweep (k + 1)
      = (sigma ⟨0, by omega⟩ * embedShift (k + 1) (sweep k)) * sweep (k + 1) := by
        rw [← sweep_eq_sigma_zero_mul_embedShift k]
    _ = sigma ⟨0, by omega⟩ * (embedShift (k + 1) (sweep k) * sweep (k + 1)) := mul_assoc _ _ _
    _ = sigma ⟨0, by omega⟩ * (sweep (k + 1) * embedSucc (k + 1) (sweep k)) := by
        rw [← sweep_mul_embedSucc (k + 1) (sweep k)]
    _ = sigma ⟨0, by omega⟩ * sweep (k + 1) * embedSucc (k + 1) (sweep k) :=
        (mul_assoc _ _ _).symm

/-- The Garside half-twist `Δ_n ∈ ArtinBraid n`, defined inductively by
`Δ_0 = 1` and `Δ_{k+1} = β_k * embedSucc k Δ_k`. -/
def garsideHalfTwist : (n : ℕ) → ArtinBraid n
  | 0 => 1
  | k + 1 => sweep k * embedSucc k (garsideHalfTwist k)

/-- The Garside full twist `Δ_n² ∈ ArtinBraid n`. -/
def garsideFullTwist (n : ℕ) : ArtinBraid n :=
  garsideHalfTwist n ^ 2

@[simp]
theorem garsideHalfTwist_zero : garsideHalfTwist 0 = 1 := rfl

@[simp]
theorem garsideHalfTwist_one : garsideHalfTwist 1 = 1 := by
  simp [garsideHalfTwist]

@[simp]
theorem garsideHalfTwist_two : garsideHalfTwist 2 = sigma ⟨0, by omega⟩ := by
  simp [garsideHalfTwist]

theorem garsideHalfTwist_three :
    garsideHalfTwist 3 = sigma ⟨0, by omega⟩ * sigma ⟨1, by omega⟩ * sigma ⟨0, by omega⟩ := by
  simp [garsideHalfTwist, sweep]

/-- Garside's generator-reversing conjugation identity:
`Δ_n * σ_i = σ_{n - 2 - i} * Δ_n` for all `i : Fin (n - 1)`. -/
theorem garside_conj_sigma :
    ∀ (n : ℕ) (i : Fin (n - 1)),
      garsideHalfTwist n * sigma i = sigma ⟨n - 2 - i.val, by omega⟩ * garsideHalfTwist n
  | 0, i => Fin.elim0 i
  | 1, i => Fin.elim0 i
  | 2, i => by
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hi
    simp [garsideHalfTwist]
  | k + 3, i => by
    by_cases hi : i.val < k + 1
    · rw [garsideHalfTwist, mul_assoc, ← embedSucc_sigma (k + 2) ⟨i.val, by omega⟩, ← map_mul]
      rw [garside_conj_sigma (k + 2) ⟨i.val, by omega⟩, map_mul, embedSucc_sigma, ← mul_assoc]
      have hsw := sweep_mul_sigma_lt (k + 2) ⟨k - i.val, by omega⟩
      have hidx1 : (⟨k + 2 - 2 - i.val, by omega⟩ : Fin (k + 2)) =
          ⟨(⟨k - i.val, by omega⟩ : Fin (k + 1)).val, by omega⟩ := Fin.ext (by dsimp; omega)
      have hidx2 : (⟨(⟨k - i.val, by omega⟩ : Fin (k + 1)).val + 1, by omega⟩ : Fin (k + 2)) =
          ⟨k + 3 - 2 - i.val, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx1, hsw, hidx2, mul_assoc]
    · have hik : i.val = k + 1 := by have := i.isLt; omega
      have hfi : i = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext hik
      subst hfi
      have hfi0 : (⟨k + 3 - 2 - (k + 1), by omega⟩ : Fin (k + 2)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfi0]
      change sweep (k + 2) * embedSucc (k + 2) (sweep (k + 1) *
          embedSucc (k + 1) (garsideHalfTwist (k + 1))) * sigma ⟨k + 1, by omega⟩ =
        sigma ⟨0, by omega⟩ * (sweep (k + 2) * embedSucc (k + 2) (sweep (k + 1) *
          embedSucc (k + 1) (garsideHalfTwist (k + 1))))
      rw [map_mul]
      have hcomm := embedSucc_embedSucc_comm_sigma_last (k + 1) (garsideHalfTwist (k + 1))
      have hsw_last : embedSucc (k + 2) (sweep (k + 1)) * sigma ⟨k + 1, by omega⟩ =
          sweep (k + 2) := rfl
      calc sweep (k + 2) * (embedSucc (k + 2) (sweep (k + 1)) *
              embedSucc (k + 2) (embedSucc (k + 1) (garsideHalfTwist (k + 1)))) *
            sigma ⟨k + 1, by omega⟩
          = sweep (k + 2) * embedSucc (k + 2) (sweep (k + 1)) *
              (embedSucc (k + 2) (embedSucc (k + 1) (garsideHalfTwist (k + 1))) *
              sigma ⟨k + 1, by omega⟩) := by group
        _ = sweep (k + 2) * embedSucc (k + 2) (sweep (k + 1)) *
              (sigma ⟨k + 1, by omega⟩ *
              embedSucc (k + 2) (embedSucc (k + 1) (garsideHalfTwist (k + 1)))) := by
            rw [hcomm]
        _ = sweep (k + 2) * (embedSucc (k + 2) (sweep (k + 1)) * sigma ⟨k + 1, by omega⟩) *
              embedSucc (k + 2) (embedSucc (k + 1) (garsideHalfTwist (k + 1))) := by group
        _ = (sweep (k + 2) * sweep (k + 2)) *
              embedSucc (k + 2) (embedSucc (k + 1) (garsideHalfTwist (k + 1))) := by
            rw [hsw_last]
        _ = (sigma ⟨0, by omega⟩ * sweep (k + 2) * embedSucc (k + 2) (sweep (k + 1))) *
              embedSucc (k + 2) (embedSucc (k + 1) (garsideHalfTwist (k + 1))) := by
            rw [sweep_sq (k + 1)]
        _ = sigma ⟨0, by omega⟩ * (sweep (k + 2) * (embedSucc (k + 2) (sweep (k + 1)) *
              embedSucc (k + 2) (embedSucc (k + 1) (garsideHalfTwist (k + 1))))) := by group

/-- The full twist `Δ_n²` commutes with every generator `σ_i`. -/
theorem garsideFullTwist_comm_sigma {n : ℕ} (i : Fin (n - 1)) :
    garsideHalfTwist n ^ 2 * sigma i = sigma i * garsideHalfTwist n ^ 2 := by
  rw [sq, mul_assoc, garside_conj_sigma n i, ← mul_assoc,
    garside_conj_sigma n ⟨n - 2 - i.val, by omega⟩, mul_assoc]
  have hi : (⟨n - 2 - (n - 2 - i.val), by omega⟩ : Fin (n - 1)) = i :=
    Fin.ext (by dsimp; have := i.isLt; omega)
  rw [hi]

/-- The Garside full twist `Δ_n²` belongs to the center of `ArtinBraid n` for all `n`. -/
theorem garsideFullTwist_mem_center (n : ℕ) :
    garsideHalfTwist n ^ 2 ∈ Subgroup.center (ArtinBraid n) := by
  rw [Subgroup.mem_center_iff]
  intro b
  let H : Subgroup (ArtinBraid n) :=
    { carrier := {x | x * garsideHalfTwist n ^ 2 = garsideHalfTwist n ^ 2 * x}
      mul_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        calc x * y * garsideHalfTwist n ^ 2
            = x * (y * garsideHalfTwist n ^ 2) := mul_assoc _ _ _
          _ = x * (garsideHalfTwist n ^ 2 * y) := by rw [hy]
          _ = (x * garsideHalfTwist n ^ 2) * y := (mul_assoc _ _ _).symm
          _ = (garsideHalfTwist n ^ 2 * x) * y := by rw [hx]
          _ = garsideHalfTwist n ^ 2 * (x * y) := mul_assoc _ _ _
      one_mem' := by simp
      inv_mem' := fun {x} hx => by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        have := congrArg (fun t => x⁻¹ * t * x⁻¹) hx.symm
        simpa [mul_assoc] using this }
  exact generated_by_sigma H (fun i => (garsideFullTwist_comm_sigma i).symm) b

/-- The writhe of `β_k` is `k`. -/
theorem writheInt_sweep : ∀ k : ℕ, writheInt (sweep k) = k
  | 0 => by simp [sweep]
  | k + 1 => by
    rw [sweep, writheInt_mul, writheInt_embedSucc, writheInt_sweep k, writheInt_sigma]
    omega

/-- The writhe of the Garside half-twist `Δ_n` is `n * (n - 1) / 2`. -/
theorem writheInt_garsideHalfTwist :
    ∀ n : ℕ, writheInt (garsideHalfTwist n) = ((n * (n - 1) / 2 : ℕ) : ℤ)
  | 0 => by simp
  | k + 1 => by
    rw [garsideHalfTwist, writheInt_mul, writheInt_sweep, writheInt_embedSucc,
      writheInt_garsideHalfTwist k]
    have hnat : k + k * (k - 1) / 2 = (k + 1) * k / 2 := by
      cases k with
      | zero => simp
      | succ m =>
        have hmul : (m + 1 + 1) * (m + 1) = 2 * (m + 1) + (m + 1) * m := by ring
        rw [Nat.add_sub_cancel, hmul, Nat.mul_add_div (by omega : 0 < 2)]
    have : ((k : ℤ) + ((k * (k - 1) / 2 : ℕ) : ℤ)) = (((k + 1) * k / 2 : ℕ) : ℤ) := by
      exact_mod_cast hnat
    simpa using this

/-- The writhe of `Δ_n` in `Multiplicative ℤ`. -/
theorem writhe_garsideHalfTwist (n : ℕ) :
    writhe n (garsideHalfTwist n) = Multiplicative.ofAdd ((n * (n - 1) / 2 : ℕ) : ℤ) := by
  have := writheInt_garsideHalfTwist n
  unfold writheInt at this
  exact (Equiv.eq_symm_apply Multiplicative.toAdd).mp this

private theorem braidToPerm_embedSucc (k : ℕ) (x : ArtinBraid k) :
    ∀ j : Fin (k + 1),
      braidToPerm (k + 1) (embedSucc k x) j =
        if hj : j.val < k then ⟨(braidToPerm k x ⟨j.val, hj⟩).val, by omega⟩ else j := by
  let H : Subgroup (ArtinBraid k) :=
    { carrier := {x | ∀ j : Fin (k + 1),
        braidToPerm (k + 1) (embedSucc k x) j =
          if hj : j.val < k then ⟨(braidToPerm k x ⟨j.val, hj⟩).val, by omega⟩ else j}
      mul_mem' := fun {a b} ha hb j => by
        simp only [map_mul, Equiv.Perm.mul_apply, hb j]
        split_ifs with hj
        · have h1 := ha ⟨(braidToPerm k b ⟨j.val, hj⟩).val, by omega⟩
          simp only [(braidToPerm k b ⟨j.val, hj⟩).isLt, ↓reduceDIte] at h1
          exact h1
        · exact (ha j).trans (by simp [hj])
      one_mem' := fun j => by simp
      inv_mem' := fun {a} ha j => by
        have h1 : braidToPerm (k + 1) (embedSucc k a)
            (if hj : j.val < k then
              ⟨(braidToPerm k a⁻¹ ⟨j.val, hj⟩).val, by omega⟩ else j) = j := by
          split_ifs with hj
          · rw [ha]
            simp
          · rw [ha]
            simp [hj]
        have h2 := congrArg (braidToPerm (k + 1) (embedSucc k a⁻¹)) h1
        simpa [← map_mul] using h2.symm }
  exact generated_by_sigma H (fun i j => by
    apply Fin.ext
    simp only [embedSucc_sigma, braidToPerm_sigma, swapGen]
    have hi := i.isLt
    by_cases h1 : j.val = i.val
    · have hilt : i.val < k := by omega
      have hjeq : j = ⟨i.val, by omega⟩ := Fin.ext h1
      simp only [hjeq, Equiv.swap_apply_left, hilt, ↓reduceDIte]
    · by_cases h2 : j.val = i.val + 1
      · have hilt : i.val + 1 < k := by omega
        have hjeq : j = ⟨i.val + 1, by omega⟩ := Fin.ext h2
        simp only [hjeq, Equiv.swap_apply_right, hilt, ↓reduceDIte]
      · have hne0 : j ≠ ⟨i.val, by omega⟩ := fun h => h1 (congrArg Fin.val h)
        have hne1 : j ≠ ⟨i.val + 1, by omega⟩ := fun h => h2 (congrArg Fin.val h)
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        split_ifs with hjlt
        · have hne0' : (⟨j.val, hjlt⟩ : Fin k) ≠ ⟨i.val, by omega⟩ :=
            fun h => h1 (congrArg Fin.val h)
          have hne1' : (⟨j.val, hjlt⟩ : Fin k) ≠ ⟨i.val + 1, by omega⟩ :=
            fun h => h2 (congrArg Fin.val h)
          simp only [Equiv.swap_apply_of_ne_of_ne hne0' hne1']
        · rfl) x

private theorem braidToPerm_sweep_val :
    ∀ (k : ℕ) (j : Fin (k + 1)),
      (braidToPerm (k + 1) (sweep k) j).val = if j.val < k then j.val + 1 else 0
  | 0, j => by
    simp [sweep]
  | k + 1, j => by
    rw [sweep, map_mul, Equiv.Perm.mul_apply, braidToPerm_sigma, swapGen,
      braidToPerm_embedSucc (k + 1) (sweep k)]
    by_cases hjk : j.val = k
    · have hjeq : j = ⟨k, by omega⟩ := Fin.ext hjk
      rw [hjeq, Equiv.swap_apply_left]
      simp only [Nat.lt_irrefl, ↓reduceDIte]
      have : k < k + 1 := Nat.lt_succ_self k
      simp [this]
    · by_cases hjk1 : j.val = k + 1
      · have hjeq : j = ⟨k + 1, by omega⟩ := Fin.ext hjk1
        rw [hjeq, Equiv.swap_apply_right]
        have hlt : k < k + 1 := Nat.lt_succ_self k
        simp only [hlt, ↓reduceDIte]
        rw [braidToPerm_sweep_val k ⟨k, hlt⟩]
        simp
      · have hne0 : j ≠ ⟨k, by omega⟩ := fun h => hjk (congrArg Fin.val h)
        have hne1 : j ≠ ⟨k + 1, by omega⟩ := fun h => hjk1 (congrArg Fin.val h)
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        have hjlt : j.val < k := by have := j.isLt; omega
        have hjlt' : j.val < k + 1 := by omega
        simp only [hjlt', ↓reduceDIte]
        rw [braidToPerm_sweep_val k ⟨j.val, hjlt'⟩]
        simp [hjlt]

/-- The Garside half-twist `Δ_n` maps under `braidToPerm n` to the order-reversing permutation
`j ↦ n - 1 - j`. -/
theorem braidToPerm_garsideHalfTwist :
    ∀ (n : ℕ) (j : Fin n),
      braidToPerm n (garsideHalfTwist n) j = ⟨n - 1 - j.val, by omega⟩
  | 0, j => Fin.elim0 j
  | k + 1, j => by
    apply Fin.ext
    rw [garsideHalfTwist, map_mul, Equiv.Perm.mul_apply, braidToPerm_sweep_val,
      braidToPerm_embedSucc]
    by_cases hj : j.val < k
    · simp only [hj, ↓reduceDIte]
      have hih := congrArg Fin.val (braidToPerm_garsideHalfTwist k ⟨j.val, hj⟩)
      dsimp only at hih ⊢
      rw [hih]
      have hlt : k - 1 - j.val < k := by omega
      simp [hlt]
      omega
    · simp only [hj, ↓reduceDIte]
      have hj' : j.val = k := by have := j.isLt; omega
      simp [hj']

/-! #### Reversal automorphism and Coxeter power identity `(β_{n-1})^n = Δ_n²` -/

/-- The generator-reversing automorphism `σ_i ↦ σ_{n - 2 - i}` of `ArtinBraid n`. -/
def revAut (n : ℕ) : ArtinBraid n →* ArtinBraid n :=
  lift (fun i => sigma ⟨n - 2 - i.val, by omega⟩)
    (fun i j hij => braid_comm_far (Or.inr (by dsimp; omega)))
    (fun i j hij => (braid_adj_rel (by dsimp; omega)).symm)

@[simp]
theorem revAut_sigma (n : ℕ) (i : Fin (n - 1)) :
    revAut n (sigma i) = sigma ⟨n - 2 - i.val, by omega⟩ :=
  lift_sigma _ _ _ i

/-- Conjugating any braid `x` by `Δ_n` applies `revAut n`. -/
theorem garside_conj_elem (n : ℕ) (x : ArtinBraid n) :
    garsideHalfTwist n * x = revAut n x * garsideHalfTwist n := by
  let conjHom : ArtinBraid n →* ArtinBraid n :=
    (MulAut.conj (garsideHalfTwist n)).toMonoidHom
  have h : conjHom = revAut n :=
    hom_ext fun i => by
      simp only [conjHom, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, revAut_sigma]
      rw [garside_conj_sigma n i, mul_inv_cancel_right]
  have hx := DFunLike.congr_fun h x
  simp only [conjHom, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hx
  exact eq_mul_of_mul_inv_eq hx

theorem revAut_comp_embedSucc (k : ℕ) :
    (revAut (k + 2)).comp (embedSucc (k + 1)) = (embedShift (k + 1)).comp (revAut (k + 1)) :=
  hom_ext fun i => by
    simp only [MonoidHom.comp_apply, embedSucc_sigma, revAut_sigma, embedShift_sigma]
    congr 1
    exact Fin.ext (by dsimp; omega)

theorem revAut_sweep : ∀ k : ℕ, revAut (k + 1) (sweep k) = revSweep k
  | 0 => by simp [sweep, revSweep]
  | k + 1 => by
    rw [sweep, map_mul, revAut_sigma]
    have hcomp := DFunLike.congr_fun (revAut_comp_embedSucc k) (sweep k)
    simp only [MonoidHom.comp_apply] at hcomp
    rw [hcomp, revAut_sweep k, revSweep]
    congr 2
    exact Fin.ext (by dsimp; omega)

theorem garside_mul_sweep (k : ℕ) :
    garsideHalfTwist (k + 1) * sweep k = revSweep k * garsideHalfTwist (k + 1) := by
  rw [garside_conj_elem, revAut_sweep]

private theorem embedLe_comp_embedShift {m r : ℕ} (h : m + 2 ≤ r + 2) :
    (embedLe h).comp (embedShift (m + 1)) =
      (embedShift (r + 1)).comp (embedLe (by omega : m + 1 ≤ r + 1)) :=
  hom_ext fun i => by simp

private theorem sweep_pow_step (r : ℕ) :
    ∀ m : ℕ, (hm : m ≤ r + 1) →
      sweep (r + 1) ^ (m + 1) =
        embedLe (by omega : m + 1 ≤ r + 2) (revSweep m) * sweep (r + 1) *
          embedSucc (r + 1) (sweep r) ^ m
  | 0, _ => by simp [revSweep]
  | m + 1, hm => by
    have ih := sweep_pow_step r m (by omega)
    rw [pow_succ', ih]
    have hle : embedLe (by omega : m + 1 ≤ r + 2) (revSweep m) =
        embedSucc (r + 1) (embedLe (by omega : m + 1 ≤ r + 1) (revSweep m)) := by
      have h3 : (embedSucc (r + 1)).comp (embedLe (by omega : m + 1 ≤ r + 1)) =
          embedLe (by omega : m + 1 ≤ r + 2) :=
        hom_ext fun i => by simp
      exact (DFunLike.congr_fun h3 (revSweep m)).symm
    have hshift :
        embedShift (r + 1) (embedLe (by omega : m + 1 ≤ r + 1) (revSweep m)) *
          sigma ⟨0, by omega⟩ =
        embedLe (by omega : m + 2 ≤ r + 2) (revSweep (m + 1)) := by
      rw [revSweep, map_mul, embedLe_sigma]
      have hcomp := DFunLike.congr_fun (embedLe_comp_embedShift (by omega : m + 2 ≤ r + 2))
        (revSweep m)
      simp only [MonoidHom.comp_apply] at hcomp
      rw [hcomp]
    calc sweep (r + 1) * (embedLe (by omega : m + 1 ≤ r + 2) (revSweep m) * sweep (r + 1) *
            embedSucc (r + 1) (sweep r) ^ m)
        = (sweep (r + 1) * embedSucc (r + 1) (embedLe (by omega : m + 1 ≤ r + 1) (revSweep m))) *
            sweep (r + 1) * embedSucc (r + 1) (sweep r) ^ m := by
          rw [hle]; group
      _ = (embedShift (r + 1) (embedLe (by omega : m + 1 ≤ r + 1) (revSweep m)) *
            sweep (r + 1)) * sweep (r + 1) * embedSucc (r + 1) (sweep r) ^ m := by
          rw [sweep_mul_embedSucc]
      _ = embedShift (r + 1) (embedLe (by omega : m + 1 ≤ r + 1) (revSweep m)) *
            (sweep (r + 1) * sweep (r + 1)) * embedSucc (r + 1) (sweep r) ^ m := by group
      _ = embedShift (r + 1) (embedLe (by omega : m + 1 ≤ r + 1) (revSweep m)) *
            (sigma ⟨0, by omega⟩ * sweep (r + 1) * embedSucc (r + 1) (sweep r)) *
            embedSucc (r + 1) (sweep r) ^ m := by
          rw [sweep_sq r]
      _ = (embedShift (r + 1) (embedLe (by omega : m + 1 ≤ r + 1) (revSweep m)) *
            sigma ⟨0, by omega⟩) * sweep (r + 1) *
            (embedSucc (r + 1) (sweep r) * embedSucc (r + 1) (sweep r) ^ m) := by group
      _ = embedLe (by omega : m + 2 ≤ r + 2) (revSweep (m + 1)) * sweep (r + 1) *
            embedSucc (r + 1) (sweep r) ^ (m + 1) := by
          rw [hshift, pow_succ']

/-- The Coxeter power identity: `(σ_0 * σ_1 * ⋯ * σ_{k-1})^{k+1} = Δ_{k+1}²` for all `k`. -/
theorem sweep_pow_eq_garsideFullTwist :
    ∀ k : ℕ, sweep k ^ (k + 1) = garsideHalfTwist (k + 1) ^ 2
  | 0 => by simp [sweep, garsideHalfTwist]
  | r + 1 => by
    have hstep := sweep_pow_step r (r + 1) (le_refl (r + 1))
    rw [embedLe_refl, MonoidHom.id_apply] at hstep
    rw [hstep, ← map_pow, sweep_pow_eq_garsideFullTwist r, sq, map_mul]
    calc revSweep (r + 1) * sweep (r + 1) *
          (embedSucc (r + 1) (garsideHalfTwist (r + 1)) *
           embedSucc (r + 1) (garsideHalfTwist (r + 1)))
        = (revSweep (r + 1) * (sweep (r + 1) * embedSucc (r + 1) (garsideHalfTwist (r + 1)))) *
          embedSucc (r + 1) (garsideHalfTwist (r + 1)) := by group
      _ = (revSweep (r + 1) * garsideHalfTwist (r + 2)) *
          embedSucc (r + 1) (garsideHalfTwist (r + 1)) := rfl
      _ = (garsideHalfTwist (r + 2) * sweep (r + 1)) *
          embedSucc (r + 1) (garsideHalfTwist (r + 1)) := by
          rw [garside_mul_sweep (r + 1)]
      _ = garsideHalfTwist (r + 2) *
          (sweep (r + 1) * embedSucc (r + 1) (garsideHalfTwist (r + 1))) := mul_assoc _ _ _
      _ = garsideHalfTwist (r + 2) ^ 2 := by rw [sq]; rfl

/-! ### Section 4: Unreduced Burau representation -/

/-- The unit `T ∈ (LaurentPolynomial ℤ)ˣ`. -/
def tUnit : (LaurentPolynomial ℤ)ˣ :=
  ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
    by rw [← LaurentPolynomial.T_add]; simp,
    by rw [← LaurentPolynomial.T_add]; simp⟩

/-- The unit `-T ∈ (LaurentPolynomial ℤ)ˣ`. -/
def negTUnit : (LaurentPolynomial ℤ)ˣ :=
  ⟨-LaurentPolynomial.T 1, -LaurentPolynomial.T (-1),
    by rw [neg_mul_neg, ← LaurentPolynomial.T_add]; simp,
    by rw [neg_mul_neg, ← LaurentPolynomial.T_add]; simp⟩

@[simp]
theorem tUnit_val : (tUnit : LaurentPolynomial ℤ) = LaurentPolynomial.T 1 := rfl

@[simp]
theorem tUnit_inv_val : ((tUnit⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
    LaurentPolynomial.T (-1) := rfl

@[simp]
theorem negTUnit_val : (negTUnit : LaurentPolynomial ℤ) = -LaurentPolynomial.T 1 := rfl

theorem tUnit_pow_val (k : ℕ) : ((tUnit ^ k : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
    LaurentPolynomial.T (k : ℤ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Units.val_mul, ih, tUnit_val, ← LaurentPolynomial.T_add]
    push_cast
    rfl

theorem tUnit_zpow_val (k : ℤ) : ((tUnit ^ k : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
    LaurentPolynomial.T k := by
  cases k with
  | ofNat m => exact tUnit_pow_val m
  | negSucc m =>
    rw [zpow_negSucc]
    have hmul :
        LaurentPolynomial.T (-(m + 1 : ℤ)) *
          ((tUnit ^ (m + 1) : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = 1 := by
      rw [tUnit_pow_val, ← LaurentPolynomial.T_add]
      push_cast
      simp
    have hmul' := congrArg (· * (((tUnit ^ (m + 1))⁻¹ : (LaurentPolynomial ℤ)ˣ) :
      LaurentPolynomial ℤ)) hmul
    rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, one_mul] at hmul'
    rw [← hmul']
    rfl

theorem laurent_T_injective : Function.Injective (LaurentPolynomial.T (R := ℤ)) := by
  intro a b h
  have hc := congrArg (fun p => AddMonoidAlgebra.coeff p a) h
  simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single] at hc
  by_contra hne
  have hne' : b ≠ a := Ne.symm hne
  simp [hne'] at hc

private theorem fintype_sum_eq_add {α M : Type*} [Fintype α] [AddCommMonoid M]
    (f : α → M) {a b : α} (hab : a ≠ b) (h : ∀ x, x ≠ a → x ≠ b → f x = 0) :
    ∑ x : α, f x = f a + f b := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ {a, b}) (fun x _ hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact h x hx.1 hx.2), Finset.sum_pair hab]

/-- The `n × n` unreduced Burau matrix for `σ_i`, acting on coordinates `(i, i + 1)` by
`[[1 - T, T], [1, 0]]` and as the identity elsewhere. -/
def burauMatrix {n : ℕ} (i : Fin (n - 1)) :
    Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ) :=
  Matrix.of fun r c =>
    if r.val = i.val then
      if c.val = i.val then 1 - LaurentPolynomial.T 1
      else if c.val = i.val + 1 then LaurentPolynomial.T 1
      else 0
    else if r.val = i.val + 1 then
      if c.val = i.val then 1 else 0
    else
      if r = c then 1 else 0

/-- The inverse of `burauMatrix i`, acting on `(i, i + 1)` by `[[0, 1], [T⁻¹, 1 - T⁻¹]]`. -/
def burauMatrixInv {n : ℕ} (i : Fin (n - 1)) :
    Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ) :=
  Matrix.of fun r c =>
    if r.val = i.val then
      if c.val = i.val + 1 then 1 else 0
    else if r.val = i.val + 1 then
      if c.val = i.val then LaurentPolynomial.T (-1)
      else if c.val = i.val + 1 then 1 - LaurentPolynomial.T (-1)
      else 0
    else
      if r = c then 1 else 0

theorem burauMatrix_mul_apply {n : ℕ} (i : Fin (n - 1))
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) (r c : Fin n) :
    (burauMatrix i * M) r c =
      if r.val = i.val then
        (1 - LaurentPolynomial.T 1) * M ⟨i.val, by omega⟩ c +
          LaurentPolynomial.T 1 * M ⟨i.val + 1, by omega⟩ c
      else if r.val = i.val + 1 then
        M ⟨i.val, by omega⟩ c
      else
        M r c := by
  have hi := i.isLt
  rw [Matrix.mul_apply]
  by_cases hr0 : r.val = i.val
  · simp only [hr0, ↓reduceIte]
    have hne : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [fintype_sum_eq_add _ hne (fun k hk0 hk1 => by
      have hk0' : k.val ≠ i.val := fun h => hk0 (Fin.ext h)
      have hk1' : k.val ≠ i.val + 1 := fun h => hk1 (Fin.ext h)
      simp [burauMatrix, hr0, hk0', hk1'])]
    simp [burauMatrix, hr0]
  · by_cases hr1 : r.val = i.val + 1
    · simp only [hr1, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨i.val, by omega⟩ (fun k _ hk => by
        have hk' : k.val ≠ i.val := fun h => hk (Fin.ext h)
        simp [burauMatrix, hr1, hk']) (fun h => absurd (Finset.mem_univ _) h)]
      simp [burauMatrix, hr1]
    · simp only [hr0, hr1, ↓reduceIte]
      rw [Finset.sum_eq_single r (fun k _ hk => by
        simp [burauMatrix, hr0, hr1, hk.symm]) (fun h => absurd (Finset.mem_univ _) h)]
      simp [burauMatrix, hr0, hr1]

theorem burauMatrixInv_mul_apply {n : ℕ} (i : Fin (n - 1))
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) (r c : Fin n) :
    (burauMatrixInv i * M) r c =
      if r.val = i.val then
        M ⟨i.val + 1, by omega⟩ c
      else if r.val = i.val + 1 then
        LaurentPolynomial.T (-1) * M ⟨i.val, by omega⟩ c +
          (1 - LaurentPolynomial.T (-1)) * M ⟨i.val + 1, by omega⟩ c
      else
        M r c := by
  have hi := i.isLt
  rw [Matrix.mul_apply]
  by_cases hr0 : r.val = i.val
  · simp only [hr0, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩ (fun k _ hk => by
      have hk' : k.val ≠ i.val + 1 := fun h => hk (Fin.ext h)
      simp [burauMatrixInv, hr0, hk']) (fun h => absurd (Finset.mem_univ _) h)]
    simp [burauMatrixInv, hr0]
  · by_cases hr1 : r.val = i.val + 1
    · simp only [hr1, ↓reduceIte]
      have hne : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [fintype_sum_eq_add _ hne (fun k hk0 hk1 => by
        have hk0' : k.val ≠ i.val := fun h => hk0 (Fin.ext h)
        have hk1' : k.val ≠ i.val + 1 := fun h => hk1 (Fin.ext h)
        simp [burauMatrixInv, hr1, hk0', hk1'])]
      simp [burauMatrixInv, hr1]
    · simp only [hr0, hr1, ↓reduceIte]
      rw [Finset.sum_eq_single r (fun k _ hk => by
        simp [burauMatrixInv, hr0, hr1, hk.symm]) (fun h => absurd (Finset.mem_univ _) h)]
      simp [burauMatrixInv, hr0, hr1]

theorem burauMatrix_mul_inv {n : ℕ} (i : Fin (n - 1)) :
    burauMatrix i * burauMatrixInv i = 1 := by
  refine Matrix.ext fun r c => ?_
  rw [burauMatrix_mul_apply, Matrix.one_apply]
  have hT : LaurentPolynomial.T (1 : ℤ) * LaurentPolynomial.T (-1 : ℤ) =
      (1 : LaurentPolynomial ℤ) := by
    rw [← LaurentPolynomial.T_add]; simp
  have hne : i.val ≠ i.val + 1 := by omega
  have hne' : i.val + 1 ≠ i.val := by omega
  by_cases hr0 : r.val = i.val
  · simp only [hr0, ↓reduceIte, burauMatrixInv, Matrix.of_apply, hne']
    by_cases hc0 : c.val = i.val
    · have hrc : r = c := Fin.ext (by omega)
      simp only [hc0, hrc, hne, ↓reduceIte, mul_zero, zero_add, hT]
    · by_cases hc1 : c.val = i.val + 1
      · have hrc : r ≠ c := fun h => hc0 (by rw [← h, hr0])
        simp only [hc1, hrc, hne', ↓reduceIte]
        linear_combination -hT
      · have hrc : r ≠ c := fun h => hc0 (by rw [← h, hr0])
        simp [hc0, hc1, hrc]
  · by_cases hr1 : r.val = i.val + 1
    · simp only [hr1, ↓reduceIte, burauMatrixInv, Matrix.of_apply]
      by_cases hc1 : c.val = i.val + 1
      · have hrc : r = c := Fin.ext (by omega)
        simp [hc1, hrc]
      · have hrc : r ≠ c := fun h => hc1 (by rw [← h, hr1])
        simp [hc1, hrc]
    · simp [burauMatrixInv, hr0, hr1]

theorem burauMatrixInv_mul {n : ℕ} (i : Fin (n - 1)) :
    burauMatrixInv i * burauMatrix i = 1 := by
  refine Matrix.ext fun r c => ?_
  rw [burauMatrixInv_mul_apply, Matrix.one_apply]
  have hT : LaurentPolynomial.T (-1 : ℤ) * LaurentPolynomial.T (1 : ℤ) =
      (1 : LaurentPolynomial ℤ) := by
    rw [← LaurentPolynomial.T_add]; simp
  have hne' : i.val + 1 ≠ i.val := by omega
  by_cases hr0 : r.val = i.val
  · simp only [hr0, ↓reduceIte, burauMatrix, Matrix.of_apply, hne']
    by_cases hc0 : c.val = i.val
    · have hrc : r = c := Fin.ext (by omega)
      simp [hc0, hrc]
    · have hrc : r ≠ c := fun h => hc0 (by rw [← h, hr0])
      simp [hc0, hrc]
  · by_cases hr1 : r.val = i.val + 1
    · simp only [hr1, ↓reduceIte, burauMatrix, Matrix.of_apply, hne']
      by_cases hc0 : c.val = i.val
      · have hrc : r ≠ c := fun h => by have := congrArg Fin.val h; omega
        simp only [hc0, hrc, ↓reduceIte]
        linear_combination -hT
      · by_cases hc1 : c.val = i.val + 1
        · have hrc : r = c := Fin.ext (by omega)
          simp only [hc1, hrc, hne', ↓reduceIte, mul_zero, add_zero, hT]
        · have hrc : r ≠ c := fun h => hc1 (by rw [← h, hr1])
          simp [hc0, hc1, hrc]
    · simp [burauMatrix, hr0, hr1]

/-- The unreduced Burau generator in `GL (Fin n) (LaurentPolynomial ℤ)`. -/
def burauGL {n : ℕ} (i : Fin (n - 1)) :
    Matrix.GeneralLinearGroup (Fin n) (LaurentPolynomial ℤ) :=
  ⟨burauMatrix i, burauMatrixInv i, burauMatrix_mul_inv i, burauMatrixInv_mul i⟩

theorem burauMatrix_comm_far {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val) :
    burauMatrix i * burauMatrix j = burauMatrix j * burauMatrix i := by
  refine Matrix.ext fun r c => ?_
  rw [burauMatrix_mul_apply, burauMatrix_mul_apply]
  have hi0j : i.val ≠ j.val := by omega
  have hi0j1 : i.val ≠ j.val + 1 := by omega
  have hi1j : i.val + 1 ≠ j.val := by omega
  have hi1j1 : i.val + 1 ≠ j.val + 1 := by omega
  have hj0i : j.val ≠ i.val := by omega
  have hj0i1 : j.val ≠ i.val + 1 := by omega
  have hj1i : j.val + 1 ≠ i.val := by omega
  have hj1i1 : j.val + 1 ≠ i.val + 1 := by omega
  have hi_ne' : i.val + 1 ≠ i.val := by omega
  have hj_ne' : j.val + 1 ≠ j.val := by omega
  by_cases hri : r.val = i.val
  · simp only [hri, ↓reduceIte, burauMatrix, Matrix.of_apply, hi0j, hi0j1, hi1j, hi1j1]
    by_cases hc0 : c.val = i.val
    · have hEq0 : (⟨i.val, by omega⟩ : Fin n) = c := Fin.ext hc0.symm
      have hNe1 : (⟨i.val + 1, by omega⟩ : Fin n) ≠ c :=
        fun e => hi_ne' (by have := congrArg Fin.val e; dsimp at this; omega)
      simp [hc0, hEq0, hNe1]
    · by_cases hc1 : c.val = i.val + 1
      · have hNe0 : (⟨i.val, by omega⟩ : Fin n) ≠ c := fun e => hc0 (congrArg Fin.val e).symm
        have hEq1 : (⟨i.val + 1, by omega⟩ : Fin n) = c := Fin.ext hc1.symm
        simp [hc1, hNe0, hEq1]
      · have hNe0 : (⟨i.val, by omega⟩ : Fin n) ≠ c := fun e => hc0 (congrArg Fin.val e).symm
        have hNe1 : (⟨i.val + 1, by omega⟩ : Fin n) ≠ c := fun e => hc1 (congrArg Fin.val e).symm
        simp [hc0, hc1, hNe0, hNe1]
  · by_cases hri1 : r.val = i.val + 1
    · simp only [hri1, ↓reduceIte, burauMatrix, Matrix.of_apply, hi0j, hi0j1, hi1j, hi1j1, hi_ne']
      by_cases hc0 : c.val = i.val
      · have hEq0 : (⟨i.val, by omega⟩ : Fin n) = c := Fin.ext hc0.symm
        simp [hc0, hEq0]
      · have hNe0 : (⟨i.val, by omega⟩ : Fin n) ≠ c := fun e => hc0 (congrArg Fin.val e).symm
        simp [hc0, hNe0]
    · by_cases hrj : r.val = j.val
      · simp only [hrj, ↓reduceIte, burauMatrix, Matrix.of_apply, hj0i, hj0i1, hj1i, hj1i1]
        by_cases hc0 : c.val = j.val
        · have hEq0 : (⟨j.val, by omega⟩ : Fin n) = c := Fin.ext hc0.symm
          have hNe1 : (⟨j.val + 1, by omega⟩ : Fin n) ≠ c :=
            fun e => hj_ne' (by have := congrArg Fin.val e; dsimp at this; omega)
          simp [hc0, hEq0, hNe1]
        · by_cases hc1 : c.val = j.val + 1
          · have hNe0 : (⟨j.val, by omega⟩ : Fin n) ≠ c := fun e => hc0 (congrArg Fin.val e).symm
            have hEq1 : (⟨j.val + 1, by omega⟩ : Fin n) = c := Fin.ext hc1.symm
            simp [hc1, hNe0, hEq1]
          · have hNe0 : (⟨j.val, by omega⟩ : Fin n) ≠ c := fun e => hc0 (congrArg Fin.val e).symm
            have hNe1 : (⟨j.val + 1, by omega⟩ : Fin n) ≠ c :=
              fun e => hc1 (congrArg Fin.val e).symm
            simp [hc0, hc1, hNe0, hNe1]
      · by_cases hrj1 : r.val = j.val + 1
        · simp only [hrj1, ↓reduceIte, burauMatrix, Matrix.of_apply,
            hj0i, hj0i1, hj1i, hj1i1, hj_ne']
          by_cases hc0 : c.val = j.val
          · have hEq0 : (⟨j.val, by omega⟩ : Fin n) = c := Fin.ext hc0.symm
            simp [hc0, hEq0]
          · have hNe0 : (⟨j.val, by omega⟩ : Fin n) ≠ c := fun e => hc0 (congrArg Fin.val e).symm
            simp [hc0, hNe0]
        · simp [burauMatrix, hri, hri1, hrj, hrj1]

theorem burauMatrix_adj_rel {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    burauMatrix i * burauMatrix j * burauMatrix i =
      burauMatrix j * burauMatrix i * burauMatrix j := by
  refine Matrix.ext fun r c => ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [burauMatrix_mul_apply]
  have hi2 : i.val ≠ j.val := by omega
  have hi3 : i.val ≠ j.val + 1 := by omega
  have hj1 : j.val + 1 ≠ j.val := by omega
  have hj2 : j.val ≠ i.val := by omega
  have hj3 : j.val + 1 ≠ i.val := by omega
  have h1j : (⟨i.val + 1, by omega⟩ : Fin n) = ⟨j.val, by omega⟩ := Fin.ext h
  simp only [h1j]
  by_cases h0 : r.val = i.val
  · simp only [h0, hi2, hi3, hj1, hj2, hj3, h, ↓reduceIte, burauMatrix, Matrix.of_apply]
    by_cases hc0 : c.val = i.val
    · have heq0 : (⟨i.val, by omega⟩ : Fin n) = c := Fin.ext hc0.symm
      have hne3 : (⟨j.val + 1, by omega⟩ : Fin n) ≠ c :=
        fun e => hj3 (by have := congrArg Fin.val e; dsimp at this; omega)
      simp only [hc0, hi2, hi3, heq0, hne3, ↓reduceIte]; ring
    · by_cases hc2 : c.val = j.val
      · have hne0 : (⟨i.val, by omega⟩ : Fin n) ≠ c := fun e => hc0 (congrArg Fin.val e).symm
        have hne3 : (⟨j.val + 1, by omega⟩ : Fin n) ≠ c :=
          fun e => hj1 (by have := congrArg Fin.val e; dsimp at this; omega)
        simp only [hc2, hj2, hne0, hne3, ↓reduceIte]; ring
      · by_cases hc3 : c.val = j.val + 1
        · have hne0 : (⟨i.val, by omega⟩ : Fin n) ≠ c := fun e => hc0 (congrArg Fin.val e).symm
          have heq3 : (⟨j.val + 1, by omega⟩ : Fin n) = c := Fin.ext hc3.symm
          simp only [hc3, hj1, hj3, hne0, heq3, ↓reduceIte]; ring
        · have hne0 : (⟨i.val, by omega⟩ : Fin n) ≠ c := fun e => hc0 (congrArg Fin.val e).symm
          have hne3 : (⟨j.val + 1, by omega⟩ : Fin n) ≠ c := fun e => hc3 (congrArg Fin.val e).symm
          simp only [hc0, hc2, hc3, hne0, hne3, ↓reduceIte]; ring
  · by_cases h2 : r.val = j.val
    · have h1 : r.val = i.val + 1 := by omega
      simp only [h1, hi2, hi3, hj1, hj2, hj3, h, ↓reduceIte, burauMatrix, Matrix.of_apply]
      by_cases hc0 : c.val = i.val
      · have heq0 : (⟨i.val, by omega⟩ : Fin n) = c := Fin.ext hc0.symm
        simp only [hc0, hi2, heq0, ↓reduceIte]; ring
      · by_cases hc2 : c.val = j.val
        · have hne0 : (⟨i.val, by omega⟩ : Fin n) ≠ c := fun e => hc0 (congrArg Fin.val e).symm
          simp only [hc2, hj2, hne0, ↓reduceIte]; ring
        · by_cases hc3 : c.val = j.val + 1
          · have hne0 : (⟨i.val, by omega⟩ : Fin n) ≠ c := fun e => hc0 (congrArg Fin.val e).symm
            simp only [hc3, hj1, hj3, hne0, ↓reduceIte]; ring
          · have hne0 : (⟨i.val, by omega⟩ : Fin n) ≠ c := fun e => hc0 (congrArg Fin.val e).symm
            simp only [hc0, hc2, hne0, ↓reduceIte]; ring
    · by_cases h3 : r.val = j.val + 1
      · simp only [h3, hi2, hi3, hj1, hj2, hj3, h, ↓reduceIte, burauMatrix, Matrix.of_apply]
        by_cases hc0 : c.val = i.val
        · have heq0 : (⟨i.val, by omega⟩ : Fin n) = c := Fin.ext hc0.symm
          simp only [hc0, heq0, ↓reduceIte]
        · by_cases hc2 : c.val = j.val
          · have hne0 : (⟨i.val, by omega⟩ : Fin n) ≠ c := fun e => hc0 (congrArg Fin.val e).symm
            simp only [hc2, hj2, hne0, ↓reduceIte]
          · have hne0 : (⟨i.val, by omega⟩ : Fin n) ≠ c := fun e => hc0 (congrArg Fin.val e).symm
            simp only [hc0, hne0, ↓reduceIte]
      · have h1 : r.val ≠ i.val + 1 := by omega
        simp [h0, h1, h2, h3, burauMatrix]

/-- The unreduced Burau representation
`burauRep n : ArtinBraid n →* GL (Fin n) (LaurentPolynomial ℤ)`. -/
def burauRep (n : ℕ) : ArtinBraid n →* Matrix.GeneralLinearGroup (Fin n) (LaurentPolynomial ℤ) :=
  lift (burauGL (n := n))
    (fun _ _ h => Units.ext (burauMatrix_comm_far h))
    (fun _ _ h => Units.ext (burauMatrix_adj_rel h))

@[simp]
theorem burauRep_sigma {n : ℕ} (i : Fin (n - 1)) :
    (burauRep n (sigma i) : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) = burauMatrix i :=
  congrArg Units.val (lift_sigma _ _ _ i)

/-- The determinant of each unreduced Burau generator matrix is `-T`. -/
@[simp]
theorem det_burauMatrix {n : ℕ} (i : Fin (n - 1)) :
    (burauMatrix i).det = -LaurentPolynomial.T 1 := by
  have hi := i.isLt
  let a : Fin n := ⟨i.val, by omega⟩
  let b : Fin n := ⟨i.val + 1, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
  let π : Equiv.Perm (Fin n) := Equiv.swap a b
  let M : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ) := (burauMatrix i).submatrix π id
  have hlower : M.IsLowerTriangular := by
    intro r c hrc
    have hlt : r.val < c.val := hrc
    change burauMatrix i (π r) c = 0
    by_cases hra : r = a
    · subst hra
      have hπ : π a = b := Equiv.swap_apply_left a b
      rw [hπ]
      have hc : c.val ≠ i.val := by dsimp [a] at hlt; omega
      simp [burauMatrix, b, hc]
    · by_cases hrb : r = b
      · subst hrb
        have hπ : π b = a := Equiv.swap_apply_right a b
        rw [hπ]
        have hc0 : c.val ≠ i.val := by dsimp [b] at hlt; omega
        have hc1 : c.val ≠ i.val + 1 := by dsimp [b] at hlt; omega
        simp [burauMatrix, a, hc0, hc1]
      · have hπ : π r = r := Equiv.swap_apply_of_ne_of_ne hra hrb
        rw [hπ]
        have hr0 : r.val ≠ i.val := fun h => hra (Fin.ext h)
        have hr1 : r.val ≠ i.val + 1 := fun h => hrb (Fin.ext h)
        have hne : r ≠ c := fun h => Nat.lt_irrefl r.val (h ▸ hlt)
        simp [burauMatrix, hr0, hr1, hne]
  have hdetM : M.det = LaurentPolynomial.T 1 := by
    rw [Matrix.det_of_isLowerTriangular M hlower]
    rw [Finset.prod_eq_single b (fun r _ hrb => by
      change burauMatrix i (π r) r = 1
      by_cases hra : r = a
      · subst hra
        rw [Equiv.swap_apply_left]
        simp [burauMatrix, a, b]
      · rw [Equiv.swap_apply_of_ne_of_ne hra hrb]
        have hr0 : r.val ≠ i.val := fun h => hra (Fin.ext h)
        have hr1 : r.val ≠ i.val + 1 := fun h => hrb (Fin.ext h)
        simp [burauMatrix, hr0, hr1]) (fun h => absurd (Finset.mem_univ _) h)]
    change burauMatrix i (π b) b = LaurentPolynomial.T 1
    rw [Equiv.swap_apply_right]
    simp [burauMatrix, a, b]
  have hperm := Matrix.det_permute π (burauMatrix i)
  change M.det = Equiv.Perm.sign π * (burauMatrix i).det at hperm
  rw [hdetM, Equiv.Perm.sign_swap hab] at hperm
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hperm
  linear_combination hperm

theorem det_burauRep_sigma {n : ℕ} (i : Fin (n - 1)) :
    Matrix.det (burauRep n (sigma i) : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) =
      -LaurentPolynomial.T 1 := by
  rw [burauRep_sigma, det_burauMatrix]

/-- For every braid `b ∈ ArtinBraid n`, `det (burauRep n b) = (-T) ^ writheInt b`. -/
theorem det_burauRep {n : ℕ} (b : ArtinBraid n) :
    Matrix.GeneralLinearGroup.det (burauRep n b) = negTUnit ^ writheInt b := by
  let φ : ArtinBraid n →* (LaurentPolynomial ℤ)ˣ :=
    (Matrix.GeneralLinearGroup.det).comp (burauRep n)
  let ψ : ArtinBraid n →* (LaurentPolynomial ℤ)ˣ :=
    (zpowersHom (LaurentPolynomial ℤ)ˣ negTUnit).comp (writhe n)
  have h : φ = ψ := hom_ext fun i => by
    apply Units.ext
    change Matrix.det (burauRep n (sigma i) :
      Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) =
      ((negTUnit ^ (1 : ℤ) : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)
    rw [det_burauRep_sigma]
    simp
  exact DFunLike.congr_fun h b

/-- Every unreduced Burau matrix fixes the all-ones column vector `(1, …, 1)`. -/
theorem burauRep_mulVec_const {n : ℕ} (b : ArtinBraid n) :
    (burauRep n b : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) *ᵥ
      Function.const (Fin n) (1 : LaurentPolynomial ℤ) =
    Function.const (Fin n) (1 : LaurentPolynomial ℤ) := by
  let v : Fin n → LaurentPolynomial ℤ := Function.const (Fin n) 1
  let H : Subgroup (ArtinBraid n) :=
    { carrier := {x | (burauRep n x : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) *ᵥ v = v}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul, Units.val_mul] at ha hb ⊢
        rw [← Matrix.mulVec_mulVec, hb, ha]
      one_mem' := by simp
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        calc (burauRep n a⁻¹ : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) *ᵥ v
            = (burauRep n a⁻¹ : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) *ᵥ
              ((burauRep n a : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) *ᵥ v) := by rw [ha]
          _ = ((burauRep n (a⁻¹ * a) : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ))) *ᵥ v := by
              rw [Matrix.mulVec_mulVec, map_mul, Units.val_mul]
          _ = v := by simp }
  exact generated_by_sigma H (fun i => by
    change (burauRep n (sigma i) : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) *ᵥ v = v
    rw [burauRep_sigma]
    funext r
    have hi := i.isLt
    simp only [Matrix.mulVec, dotProduct, v, Function.const_apply, mul_one]
    by_cases hr0 : r.val = i.val
    · have hne : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [fintype_sum_eq_add _ hne (fun k hk0 hk1 => by
        have hk0' : k.val ≠ i.val := fun h => hk0 (Fin.ext h)
        have hk1' : k.val ≠ i.val + 1 := fun h => hk1 (Fin.ext h)
        simp [burauMatrix, hr0, hk0', hk1'])]
      simp [burauMatrix, hr0]
    · by_cases hr1 : r.val = i.val + 1
      · rw [Finset.sum_eq_single ⟨i.val, by omega⟩ (fun k _ hk => by
          have hk' : k.val ≠ i.val := fun h => hk (Fin.ext h)
          simp [burauMatrix, hr1, hk']) (fun h => absurd (Finset.mem_univ _) h)]
        simp [burauMatrix, hr1]
      · rw [Finset.sum_eq_single r (fun k _ hk => by
          simp [burauMatrix, hr0, hr1, hk.symm]) (fun h => absurd (Finset.mem_univ _) h)]
        simp [burauMatrix, hr0, hr1]) b

/-- Evaluation of `LaurentPolynomial ℤ` at `T = 1`. -/
def evalOne : LaurentPolynomial ℤ →+* ℤ :=
  LaurentPolynomial.eval₂ (RingHom.id ℤ) 1

/-- Evaluating `burauRep n b` at `T = 1` recovers the permutation matrix of `braidToPerm n b`. -/
theorem burauRep_eval_one_eq_permMatrix {n : ℕ} (b : ArtinBraid n) :
    (burauRep n b : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)).map evalOne =
      Matrix.permMatrixHom (braidToPerm n b) := by
  let H : Subgroup (ArtinBraid n) :=
    { carrier := {x | (burauRep n x : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)).map evalOne =
        Matrix.permMatrixHom (braidToPerm n x)}
      mul_mem' := fun {a c} ha hc => by
        simp only [Set.mem_ofPred_eq, map_mul, Units.val_mul] at ha hc ⊢
        rw [← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
          ha, hc]
      one_mem' := by
        simp only [Set.mem_ofPred_eq, map_one, Units.val_one]
        rw [← RingHom.mapMatrix_apply, map_one]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        have hmul :
            ((burauRep n a⁻¹ : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)).map evalOne) *
            Matrix.permMatrixHom (braidToPerm n a) = 1 := by
          rw [← ha, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
            ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, map_one]
        calc (burauRep n a⁻¹ : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)).map evalOne
            = ((burauRep n a⁻¹ : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)).map evalOne) *
              (Matrix.permMatrixHom (braidToPerm n a) *
              Matrix.permMatrixHom (braidToPerm n a⁻¹)) := by
              rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, mul_one]
          _ = (((burauRep n a⁻¹ : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)).map evalOne) *
              Matrix.permMatrixHom (braidToPerm n a)) *
              Matrix.permMatrixHom (braidToPerm n a⁻¹) := (Matrix.mul_assoc _ _ _).symm
          _ = Matrix.permMatrixHom (braidToPerm n a⁻¹) := by rw [hmul, Matrix.one_mul] }
  exact generated_by_sigma H (fun i => by
    refine Matrix.ext fun r c => ?_
    have hi := i.isLt
    change ((burauRep n (sigma i) : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)).map evalOne) r c =
      Matrix.permMatrixHom (braidToPerm n (sigma i)) r c
    rw [burauRep_sigma, braidToPerm_sigma, Matrix.map_apply, Matrix.permMatrixHom_apply,
      Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    have hinv : (swapGen i)⁻¹ = swapGen i := Equiv.swap_inv _ _
    rw [hinv]
    by_cases hr0 : r.val = i.val
    · have hrEq : r = ⟨i.val, by omega⟩ := Fin.ext hr0
      rw [hrEq, swapGen, Equiv.swap_apply_left]
      by_cases hc0 : c.val = i.val
      · have hc1 : c.val ≠ i.val + 1 := by omega
        have hne : (⟨i.val + 1, by omega⟩ : Fin n) ≠ c := fun h => hc1 (congrArg Fin.val h).symm
        simp [burauMatrix, evalOne, hc0, hne]
      · by_cases hc1 : c.val = i.val + 1
        · have heq : (⟨i.val + 1, by omega⟩ : Fin n) = c := Fin.ext hc1.symm
          simp [burauMatrix, evalOne, hc1, heq]
        · have hne : (⟨i.val + 1, by omega⟩ : Fin n) ≠ c := fun h => hc1 (congrArg Fin.val h).symm
          simp [burauMatrix, evalOne, hc0, hc1, hne]
    · by_cases hr1 : r.val = i.val + 1
      · have hrEq : r = ⟨i.val + 1, by omega⟩ := Fin.ext hr1
        rw [hrEq, swapGen, Equiv.swap_apply_right]
        by_cases hc0 : c.val = i.val
        · have heq : (⟨i.val, by omega⟩ : Fin n) = c := Fin.ext hc0.symm
          simp [burauMatrix, evalOne, hc0, heq]
        · have hne : (⟨i.val, by omega⟩ : Fin n) ≠ c := fun h => hc0 (congrArg Fin.val h).symm
          simp [burauMatrix, evalOne, hc0, hne]
      · have hne0 : r ≠ ⟨i.val, by omega⟩ := fun h => hr0 (congrArg Fin.val h)
        have hne1 : r ≠ ⟨i.val + 1, by omega⟩ := fun h => hr1 (congrArg Fin.val h)
        rw [swapGen, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        by_cases hrc : r = c
        · simp [burauMatrix, evalOne, hr0, hr1, hrc.symm]
        · simp [burauMatrix, evalOne, hr0, hr1, hrc]) b

/-! ### Section 5: Reduced Burau representation -/

/-- The `(n - 1) × (n - 1)` reduced Burau matrix for `σ_i`, differing from the identity only in
row `i` where `(i, i - 1) ↦ T`, `(i, i) ↦ -T`, `(i, i + 1) ↦ 1`. -/
def reducedBurauMatrix {n : ℕ} (i : Fin (n - 1)) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) (LaurentPolynomial ℤ) :=
  Matrix.of fun r c =>
    if r = i then
      (if c.val + 1 = i.val then LaurentPolynomial.T 1 else 0) +
      (if c = i then -LaurentPolynomial.T 1 else 0) +
      (if c.val = i.val + 1 then 1 else 0)
    else if r = c then 1 else 0

/-- The inverse of `reducedBurauMatrix i`, differing from the identity only in row `i` where
`(i, i - 1) ↦ 1`, `(i, i) ↦ -T⁻¹`, `(i, i + 1) ↦ T⁻¹`. -/
def reducedBurauMatrixInv {n : ℕ} (i : Fin (n - 1)) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) (LaurentPolynomial ℤ) :=
  Matrix.of fun r c =>
    if r = i then
      (if c.val + 1 = i.val then 1 else 0) +
      (if c = i then -LaurentPolynomial.T (-1) else 0) +
      (if c.val = i.val + 1 then LaurentPolynomial.T (-1) else 0)
    else if r = c then 1 else 0

private theorem sum_ite_val_add_one {m : ℕ} {M : Type*} [AddCommMonoid M]
    (i : Fin m) (f : Fin m → M) :
    (∑ k : Fin m, if k.val + 1 = i.val then f k else 0) =
      if hi : 0 < i.val then f ⟨i.val - 1, by omega⟩ else 0 := by
  by_cases hi : 0 < i.val
  · simp only [hi, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩ (fun k _ hk => by
      have hk' : k.val + 1 ≠ i.val := fun h => hk (Fin.ext (by dsimp; omega))
      simp [hk']) (fun h => absurd (Finset.mem_univ _) h)]
    have h1 : i.val - 1 + 1 = i.val := by omega
    simp [h1]
  · simp only [hi, ↓reduceDIte]
    exact Finset.sum_eq_zero fun k _ => by
      have hk : k.val + 1 ≠ i.val := by omega
      simp [hk]

private theorem sum_ite_val_eq_add_one {m : ℕ} {M : Type*} [AddCommMonoid M]
    (i : Fin m) (f : Fin m → M) :
    (∑ k : Fin m, if k.val = i.val + 1 then f k else 0) =
      if hi : i.val + 1 < m then f ⟨i.val + 1, hi⟩ else 0 := by
  by_cases hi : i.val + 1 < m
  · simp only [hi, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩ (fun k _ hk => by
      have hk' : k.val ≠ i.val + 1 := fun h => hk (Fin.ext h)
      simp [hk']) (fun h => absurd (Finset.mem_univ _) h)]
    simp
  · simp only [hi, ↓reduceDIte]
    exact Finset.sum_eq_zero fun k _ => by
      have hk : k.val ≠ i.val + 1 := by have := k.isLt; omega
      simp [hk]

theorem reducedBurauMatrix_mul_apply {n : ℕ} (i : Fin (n - 1))
    (M : Matrix (Fin (n - 1)) (Fin (n - 1)) (LaurentPolynomial ℤ)) (r c : Fin (n - 1)) :
    (reducedBurauMatrix i * M) r c =
      if r = i then
        (if hi : 0 < i.val then LaurentPolynomial.T 1 * M ⟨i.val - 1, by omega⟩ c else 0) +
        (-LaurentPolynomial.T 1 * M i c) +
        (if hi : i.val + 1 < n - 1 then M ⟨i.val + 1, hi⟩ c else 0)
      else
        M r c := by
  rw [Matrix.mul_apply]
  by_cases hr : r = i
  · subst hr
    simp only [↓reduceIte, reducedBurauMatrix, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
    have h1 : (∑ k : Fin (n - 1),
        (if k.val + 1 = r.val then LaurentPolynomial.T 1 else 0) * M k c) =
        if hi : 0 < r.val then LaurentPolynomial.T 1 * M ⟨r.val - 1, by omega⟩ c else 0 := by
      simp_rw [ite_mul, zero_mul]
      exact sum_ite_val_add_one r (fun k => LaurentPolynomial.T 1 * M k c)
    have h2 : (∑ k : Fin (n - 1),
        (if k = r then -LaurentPolynomial.T 1 else 0) * M k c) =
        -LaurentPolynomial.T 1 * M r c := by
      rw [Finset.sum_eq_single r (fun k _ hk => by simp [hk])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp
    have h3 : (∑ k : Fin (n - 1),
        (if k.val = r.val + 1 then (1 : LaurentPolynomial ℤ) else 0) * M k c) =
        if hi : r.val + 1 < n - 1 then M ⟨r.val + 1, hi⟩ c else 0 := by
      simp_rw [ite_mul, one_mul, zero_mul]
      exact sum_ite_val_eq_add_one r (fun k => M k c)
    rw [h1, h2, h3]
  · simp only [hr, ↓reduceIte]
    rw [Finset.sum_eq_single r (fun k _ hk => by
      simp [reducedBurauMatrix, hr, hk.symm]) (fun h => absurd (Finset.mem_univ _) h)]
    simp [reducedBurauMatrix, hr]

theorem reducedBurauMatrixInv_mul_apply {n : ℕ} (i : Fin (n - 1))
    (M : Matrix (Fin (n - 1)) (Fin (n - 1)) (LaurentPolynomial ℤ)) (r c : Fin (n - 1)) :
    (reducedBurauMatrixInv i * M) r c =
      if r = i then
        (if hi : 0 < i.val then M ⟨i.val - 1, by omega⟩ c else 0) +
        (-LaurentPolynomial.T (-1) * M i c) +
        (if hi : i.val + 1 < n - 1 then
          LaurentPolynomial.T (-1) * M ⟨i.val + 1, hi⟩ c else 0)
      else
        M r c := by
  rw [Matrix.mul_apply]
  by_cases hr : r = i
  · subst hr
    simp only [↓reduceIte, reducedBurauMatrixInv, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
    have h1 : (∑ k : Fin (n - 1),
        (if k.val + 1 = r.val then (1 : LaurentPolynomial ℤ) else 0) * M k c) =
        if hi : 0 < r.val then M ⟨r.val - 1, by omega⟩ c else 0 := by
      simp_rw [ite_mul, one_mul, zero_mul]
      exact sum_ite_val_add_one r (fun k => M k c)
    have h2 : (∑ k : Fin (n - 1),
        (if k = r then -LaurentPolynomial.T (-1) else 0) * M k c) =
        -LaurentPolynomial.T (-1) * M r c := by
      rw [Finset.sum_eq_single r (fun k _ hk => by simp [hk])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp
    have h3 : (∑ k : Fin (n - 1),
        (if k.val = r.val + 1 then LaurentPolynomial.T (-1) else 0) * M k c) =
        if hi : r.val + 1 < n - 1 then
          LaurentPolynomial.T (-1) * M ⟨r.val + 1, hi⟩ c else 0 := by
      simp_rw [ite_mul, zero_mul]
      exact sum_ite_val_eq_add_one r (fun k => LaurentPolynomial.T (-1) * M k c)
    rw [h1, h2, h3]
  · simp only [hr, ↓reduceIte]
    rw [Finset.sum_eq_single r (fun k _ hk => by
      simp [reducedBurauMatrixInv, hr, hk.symm]) (fun h => absurd (Finset.mem_univ _) h)]
    simp [reducedBurauMatrixInv, hr]

private theorem dite_pred_eq_ite {m : ℕ} {R : Type*} [Semiring R]
    (i c : Fin m) (a : R) :
    (if hi : 0 < i.val then
      a * (if (⟨i.val - 1, by omega⟩ : Fin m) = c then (1 : R) else 0) else 0) =
    if c.val + 1 = i.val then a else 0 := by
  by_cases hc : c.val + 1 = i.val
  · have hi : 0 < i.val := by omega
    have heq : (⟨i.val - 1, by omega⟩ : Fin m) = c := Fin.ext (by dsimp; omega)
    simp [hc, hi, heq]
  · by_cases hi : 0 < i.val
    · have hne : (⟨i.val - 1, by omega⟩ : Fin m) ≠ c :=
        fun e => hc (by have := congrArg Fin.val e; dsimp at this; omega)
      simp [hc, hi, hne]
    · simp [hc, hi]

private theorem dite_pred_eq_ite_one {m : ℕ} {R : Type*} [Semiring R]
    (i c : Fin m) :
    (if hi : 0 < i.val then
      (if (⟨i.val - 1, by omega⟩ : Fin m) = c then (1 : R) else 0) else 0) =
    if c.val + 1 = i.val then 1 else 0 := by
  simpa using dite_pred_eq_ite i c (1 : R)

private theorem dite_succ_eq_ite {m : ℕ} {R : Type*} [Semiring R]
    (i c : Fin m) (a : R) :
    (if hi : i.val + 1 < m then
      a * (if (⟨i.val + 1, hi⟩ : Fin m) = c then (1 : R) else 0) else 0) =
    if c.val = i.val + 1 then a else 0 := by
  by_cases hc : c.val = i.val + 1
  · have hi : i.val + 1 < m := by have := c.isLt; omega
    have heq : (⟨i.val + 1, hi⟩ : Fin m) = c := Fin.ext (by dsimp; omega)
    simp [hc, hi, heq]
  · by_cases hi : i.val + 1 < m
    · have hne : (⟨i.val + 1, hi⟩ : Fin m) ≠ c :=
        fun e => hc (by have := congrArg Fin.val e; dsimp at this; omega)
      simp [hc, hi, hne]
    · simp [hc, hi]

private theorem dite_succ_eq_ite_one {m : ℕ} {R : Type*} [Semiring R]
    (i c : Fin m) :
    (if hi : i.val + 1 < m then
      (if (⟨i.val + 1, hi⟩ : Fin m) = c then (1 : R) else 0) else 0) =
    if c.val = i.val + 1 then 1 else 0 := by
  simpa using dite_succ_eq_ite i c (1 : R)

private theorem dite_pred_eq_ite_of {m : ℕ} {R : Type*} [Semiring R]
    (i c : Fin m) (a : R) (f : ∀ (_ : 0 < i.val), R)
    (hf : ∀ hi : 0 < i.val, f hi = if (⟨i.val - 1, by omega⟩ : Fin m) = c then 1 else 0) :
    (if hi : 0 < i.val then a * f hi else 0) = if c.val + 1 = i.val then a else 0 := by
  by_cases hi : 0 < i.val
  · simp only [hi, ↓reduceDIte, hf hi]
    have h := dite_pred_eq_ite (R := R) i c a
    simp only [hi, ↓reduceDIte] at h
    exact h
  · have hc : ¬ (c.val + 1 = i.val) := by omega
    simp [hi, hc]

private theorem dite_pred_eq_ite_one_of {m : ℕ} {R : Type*} [Semiring R]
    (i c : Fin m) (f : ∀ (_ : 0 < i.val), R)
    (hf : ∀ hi : 0 < i.val, f hi = if (⟨i.val - 1, by omega⟩ : Fin m) = c then 1 else 0) :
    (if hi : 0 < i.val then f hi else 0) = if c.val + 1 = i.val then 1 else 0 := by
  simpa using dite_pred_eq_ite_of (R := R) i c 1 f hf

private theorem dite_succ_eq_ite_of {m : ℕ} {R : Type*} [Semiring R]
    (i c : Fin m) (a : R) (f : ∀ (_ : i.val + 1 < m), R)
    (hf : ∀ hi : i.val + 1 < m, f hi = if (⟨i.val + 1, hi⟩ : Fin m) = c then 1 else 0) :
    (if hi : i.val + 1 < m then a * f hi else 0) = if c.val = i.val + 1 then a else 0 := by
  by_cases hi : i.val + 1 < m
  · simp only [hi, ↓reduceDIte, hf hi]
    have h := dite_succ_eq_ite (R := R) i c a
    simp only [hi, ↓reduceDIte] at h
    exact h
  · have hc : ¬ (c.val = i.val + 1) := by have := c.isLt; omega
    simp [hi, hc]

private theorem dite_succ_eq_ite_one_of {m : ℕ} {R : Type*} [Semiring R]
    (i c : Fin m) (f : ∀ (_ : i.val + 1 < m), R)
    (hf : ∀ hi : i.val + 1 < m, f hi = if (⟨i.val + 1, hi⟩ : Fin m) = c then 1 else 0) :
    (if hi : i.val + 1 < m then f hi else 0) = if c.val = i.val + 1 then 1 else 0 := by
  simpa using dite_succ_eq_ite_of (R := R) i c 1 f hf

private theorem reducedBurauMatrix_apply_ne {n : ℕ} {i r c : Fin (n - 1)} (hr : r ≠ i) :
    reducedBurauMatrix i r c = if r = c then 1 else 0 := by
  simp [reducedBurauMatrix, hr]

private theorem reducedBurauMatrix_apply_self {n : ℕ} (i c : Fin (n - 1)) :
    reducedBurauMatrix i i c =
      (if c.val + 1 = i.val then LaurentPolynomial.T 1 else 0) +
      (if c = i then -LaurentPolynomial.T 1 else 0) +
      (if c.val = i.val + 1 then 1 else 0) := by
  simp [reducedBurauMatrix]

private theorem reducedBurauMatrixInv_apply_ne {n : ℕ} {i r c : Fin (n - 1)} (hr : r ≠ i) :
    reducedBurauMatrixInv i r c = if r = c then 1 else 0 := by
  simp [reducedBurauMatrixInv, hr]

private theorem reducedBurauMatrixInv_apply_self {n : ℕ} (i c : Fin (n - 1)) :
    reducedBurauMatrixInv i i c =
      (if c.val + 1 = i.val then 1 else 0) +
      (if c = i then -LaurentPolynomial.T (-1) else 0) +
      (if c.val = i.val + 1 then LaurentPolynomial.T (-1) else 0) := by
  simp [reducedBurauMatrixInv]

theorem reducedBurauMatrix_mul_inv {n : ℕ} (i : Fin (n - 1)) :
    reducedBurauMatrix i * reducedBurauMatrixInv i = 1 := by
  refine Matrix.ext fun r c => ?_
  rw [reducedBurauMatrix_mul_apply, Matrix.one_apply]
  have hT : LaurentPolynomial.T (1 : ℤ) * LaurentPolynomial.T (-1 : ℤ) =
      (1 : LaurentPolynomial ℤ) := by
    rw [← LaurentPolynomial.T_add]; simp
  by_cases hr : r = i
  · subst hr
    have hne_m : ∀ (hi : 0 < r.val), (⟨r.val - 1, by omega⟩ : Fin (n - 1)) ≠ r :=
      fun hi e => by have := congrArg Fin.val e; dsimp at this; omega
    have hne_p : ∀ (hi : r.val + 1 < n - 1), (⟨r.val + 1, hi⟩ : Fin (n - 1)) ≠ r :=
      fun hi e => by have := congrArg Fin.val e; dsimp at this; omega
    simp only [↓reduceIte, reducedBurauMatrixInv_apply_self]
    have h1 : (if hi : 0 < r.val then
        LaurentPolynomial.T 1 * reducedBurauMatrixInv r ⟨r.val - 1, by omega⟩ c else 0) =
        if c.val + 1 = r.val then LaurentPolynomial.T 1 else 0 :=
      dite_pred_eq_ite_of r c (LaurentPolynomial.T 1) _ fun hi =>
        reducedBurauMatrixInv_apply_ne (hne_m hi)
    have h2 : (if hi : r.val + 1 < n - 1 then
        reducedBurauMatrixInv r ⟨r.val + 1, hi⟩ c else 0) =
        if c.val = r.val + 1 then 1 else 0 :=
      dite_succ_eq_ite_one_of r c _ fun hi =>
        reducedBurauMatrixInv_apply_ne (hne_p hi)
    rw [h1, h2]
    by_cases hrc : r = c
    · subst hrc
      have ha : ¬ (r.val + 1 = r.val) := by omega
      have hb : ¬ (r.val = r.val + 1) := by omega
      simp only [ha, hb, ↓reduceIte]; linear_combination hT
    · have hcr : c ≠ r := Ne.symm hrc
      by_cases ha : c.val + 1 = r.val
      · have hb : c.val ≠ r.val + 1 := by omega
        simp only [hrc, hcr, ha, hb, ↓reduceIte]; ring
      · by_cases hb : c.val = r.val + 1
        · simp only [ha, ↓reduceIte]
          simp only [hrc, hcr, hb, ↓reduceIte]; linear_combination -hT
        · simp only [hrc, hcr, ha, hb, ↓reduceIte]; ring
  · simp [reducedBurauMatrixInv_apply_ne hr, hr]

theorem reducedBurauMatrixInv_mul {n : ℕ} (i : Fin (n - 1)) :
    reducedBurauMatrixInv i * reducedBurauMatrix i = 1 := by
  refine Matrix.ext fun r c => ?_
  rw [reducedBurauMatrixInv_mul_apply, Matrix.one_apply]
  have hT : LaurentPolynomial.T (-1 : ℤ) * LaurentPolynomial.T (1 : ℤ) =
      (1 : LaurentPolynomial ℤ) := by
    rw [← LaurentPolynomial.T_add]; simp
  by_cases hr : r = i
  · subst hr
    have hne_m : ∀ (hi : 0 < r.val), (⟨r.val - 1, by omega⟩ : Fin (n - 1)) ≠ r :=
      fun hi e => by have := congrArg Fin.val e; dsimp at this; omega
    have hne_p : ∀ (hi : r.val + 1 < n - 1), (⟨r.val + 1, hi⟩ : Fin (n - 1)) ≠ r :=
      fun hi e => by have := congrArg Fin.val e; dsimp at this; omega
    simp only [↓reduceIte, reducedBurauMatrix_apply_self]
    have h1 : (if hi : 0 < r.val then
        reducedBurauMatrix r ⟨r.val - 1, by omega⟩ c else 0) =
        if c.val + 1 = r.val then 1 else 0 :=
      dite_pred_eq_ite_one_of r c _ fun hi =>
        reducedBurauMatrix_apply_ne (hne_m hi)
    have h2 : (if hi : r.val + 1 < n - 1 then
        LaurentPolynomial.T (-1) * reducedBurauMatrix r ⟨r.val + 1, hi⟩ c else 0) =
        if c.val = r.val + 1 then LaurentPolynomial.T (-1) else 0 :=
      dite_succ_eq_ite_of r c (LaurentPolynomial.T (-1)) _ fun hi =>
        reducedBurauMatrix_apply_ne (hne_p hi)
    rw [h1, h2]
    by_cases hrc : r = c
    · subst hrc
      have ha : ¬ (r.val + 1 = r.val) := by omega
      have hb : ¬ (r.val = r.val + 1) := by omega
      simp only [ha, hb, ↓reduceIte]; linear_combination hT
    · have hcr : c ≠ r := Ne.symm hrc
      by_cases ha : c.val + 1 = r.val
      · have hb : c.val ≠ r.val + 1 := by omega
        simp only [hb, ↓reduceIte]
        simp only [hrc, hcr, ha, ↓reduceIte]; linear_combination -hT
      · by_cases hb : c.val = r.val + 1
        · simp only [ha, ↓reduceIte]
          simp only [hrc, hcr, hb, ↓reduceIte]; ring
        · simp only [hrc, hcr, ha, hb, ↓reduceIte]; ring
  · simp [reducedBurauMatrix_apply_ne hr, hr]

/-- The reduced Burau generator in `GL (Fin (n - 1)) (LaurentPolynomial ℤ)`. -/
def reducedBurauGL {n : ℕ} (i : Fin (n - 1)) :
    Matrix.GeneralLinearGroup (Fin (n - 1)) (LaurentPolynomial ℤ) :=
  ⟨reducedBurauMatrix i, reducedBurauMatrixInv i,
    reducedBurauMatrix_mul_inv i, reducedBurauMatrixInv_mul i⟩

theorem reducedBurauMatrix_comm_far {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val) :
    reducedBurauMatrix i * reducedBurauMatrix j =
      reducedBurauMatrix j * reducedBurauMatrix i := by
  refine Matrix.ext fun r c => ?_
  rw [reducedBurauMatrix_mul_apply, reducedBurauMatrix_mul_apply]
  have hij : i ≠ j := fun e => by have := congrArg Fin.val e; omega
  by_cases hri : r = i
  · rw [hri]
    simp only [↓reduceIte, hij, reducedBurauMatrix_apply_self, reducedBurauMatrix_apply_ne hij]
    have hne_m : ∀ (hi : 0 < i.val), (⟨i.val - 1, by omega⟩ : Fin (n - 1)) ≠ j :=
      fun hi e => by have := congrArg Fin.val e; dsimp at this; omega
    have hne_p : ∀ (hi : i.val + 1 < n - 1), (⟨i.val + 1, hi⟩ : Fin (n - 1)) ≠ j :=
      fun hi e => by have := congrArg Fin.val e; dsimp at this; omega
    have h1 : (if hi : 0 < i.val then
        LaurentPolynomial.T 1 * reducedBurauMatrix j ⟨i.val - 1, by omega⟩ c else 0) =
        if c.val + 1 = i.val then LaurentPolynomial.T 1 else 0 :=
      dite_pred_eq_ite_of i c (LaurentPolynomial.T 1) _ fun hi =>
        reducedBurauMatrix_apply_ne (hne_m hi)
    have h2 : (if hi : i.val + 1 < n - 1 then
        reducedBurauMatrix j ⟨i.val + 1, hi⟩ c else 0) =
        if c.val = i.val + 1 then 1 else 0 :=
      dite_succ_eq_ite_one_of i c _ fun hi =>
        reducedBurauMatrix_apply_ne (hne_p hi)
    rw [h1, h2]
    by_cases hci : c = i
    · simp [hci]
    · have hic : i ≠ c := Ne.symm hci
      simp [hci, hic]
  · by_cases hrj : r = j
    · rw [hrj]
      simp only [↓reduceIte, hij.symm, reducedBurauMatrix_apply_self,
        reducedBurauMatrix_apply_ne hij.symm]
      have hne_m : ∀ (hj : 0 < j.val), (⟨j.val - 1, by omega⟩ : Fin (n - 1)) ≠ i :=
        fun hj e => by have := congrArg Fin.val e; dsimp at this; omega
      have hne_p : ∀ (hj : j.val + 1 < n - 1), (⟨j.val + 1, hj⟩ : Fin (n - 1)) ≠ i :=
        fun hj e => by have := congrArg Fin.val e; dsimp at this; omega
      have h1 : (if hj : 0 < j.val then
          LaurentPolynomial.T 1 * reducedBurauMatrix i ⟨j.val - 1, by omega⟩ c else 0) =
          if c.val + 1 = j.val then LaurentPolynomial.T 1 else 0 :=
        dite_pred_eq_ite_of j c (LaurentPolynomial.T 1) _ fun hj =>
          reducedBurauMatrix_apply_ne (hne_m hj)
      have h2 : (if hj : j.val + 1 < n - 1 then
          reducedBurauMatrix i ⟨j.val + 1, hj⟩ c else 0) =
          if c.val = j.val + 1 then 1 else 0 :=
        dite_succ_eq_ite_one_of j c _ fun hj =>
          reducedBurauMatrix_apply_ne (hne_p hj)
      rw [h1, h2]
      by_cases hcj : c = j
      · simp [hcj]
      · have hjc : j ≠ c := Ne.symm hcj
        simp [hcj, hjc]
    · simp [hri, hrj, reducedBurauMatrix_apply_ne hri, reducedBurauMatrix_apply_ne hrj]

theorem reducedBurauMatrix_adj_rel {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    reducedBurauMatrix i * reducedBurauMatrix j * reducedBurauMatrix i =
      reducedBurauMatrix j * reducedBurauMatrix i * reducedBurauMatrix j := by
  refine Matrix.ext fun r c => ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  have hij : i ≠ j := fun e => by have := congrArg Fin.val e; omega
  have hi_lt : i.val + 1 < n - 1 := by have := j.isLt; omega
  have hj_pos : 0 < j.val := by omega
  have hi_next : (⟨i.val + 1, hi_lt⟩ : Fin (n - 1)) = j := Fin.ext h
  have hj_prev : (⟨j.val - 1, by omega⟩ : Fin (n - 1)) = i := Fin.ext (by dsimp; omega)
  have hne_im_i : ∀ (hi : 0 < i.val), (⟨i.val - 1, by omega⟩ : Fin (n - 1)) ≠ i :=
    fun hi e => by have := congrArg Fin.val e; dsimp at this; omega
  have hne_im_j : ∀ (hi : 0 < i.val), (⟨i.val - 1, by omega⟩ : Fin (n - 1)) ≠ j :=
    fun hi e => by have := congrArg Fin.val e; dsimp at this; omega
  have hne_jp_i : ∀ (hj : j.val + 1 < n - 1), (⟨j.val + 1, hj⟩ : Fin (n - 1)) ≠ i :=
    fun hj e => by have := congrArg Fin.val e; dsimp at this; omega
  have hne_jp_j : ∀ (hj : j.val + 1 < n - 1), (⟨j.val + 1, hj⟩ : Fin (n - 1)) ≠ j :=
    fun hj e => by have := congrArg Fin.val e; dsimp at this; omega
  -- Helper simplifications for rows `i - 1` and `j + 1` of `R_i` and `R_j`:
  have him_R_i : ∀ (hi : 0 < i.val),
      reducedBurauMatrix i ⟨i.val - 1, by omega⟩ c =
        if (⟨i.val - 1, by omega⟩ : Fin (n - 1)) = c then 1 else 0 :=
    fun hi => reducedBurauMatrix_apply_ne (hne_im_i hi)
  have him_R_j : ∀ (hi : 0 < i.val),
      reducedBurauMatrix j ⟨i.val - 1, by omega⟩ c =
        if (⟨i.val - 1, by omega⟩ : Fin (n - 1)) = c then 1 else 0 :=
    fun hi => reducedBurauMatrix_apply_ne (hne_im_j hi)
  have hjp_R_i : ∀ (hj : j.val + 1 < n - 1),
      reducedBurauMatrix i ⟨j.val + 1, hj⟩ c =
        if (⟨j.val + 1, hj⟩ : Fin (n - 1)) = c then 1 else 0 :=
    fun hj => reducedBurauMatrix_apply_ne (hne_jp_i hj)
  have hjp_R_j : ∀ (hj : j.val + 1 < n - 1),
      reducedBurauMatrix j ⟨j.val + 1, hj⟩ c =
        if (⟨j.val + 1, hj⟩ : Fin (n - 1)) = c then 1 else 0 :=
    fun hj => reducedBurauMatrix_apply_ne (hne_jp_j hj)
  have hci : (c.val + 1 = j.val) ↔ c = i :=
    ⟨fun e => Fin.ext (by omega), fun e => by rw [e, h]⟩
  have hcj : (c.val = i.val + 1) ↔ c = j :=
    ⟨fun e => Fin.ext (by omega), fun e => by rw [e, h]⟩
  have h_im_eq : (if hi : 0 < i.val then
      LaurentPolynomial.T 1 *
        (if (⟨i.val - 1, by omega⟩ : Fin (n - 1)) = c then (1 : LaurentPolynomial ℤ) else 0)
      else 0) = if c.val + 1 = i.val then LaurentPolynomial.T 1 else 0 :=
    dite_pred_eq_ite i c (LaurentPolynomial.T 1)
  have h_jp_eq : (if hj : j.val + 1 < n - 1 then
      (if (⟨j.val + 1, hj⟩ : Fin (n - 1)) = c then (1 : LaurentPolynomial ℤ) else 0) else 0) =
      if c.val = j.val + 1 then 1 else 0 :=
    dite_succ_eq_ite_one (R := LaurentPolynomial ℤ) j c
  -- Compute the 2×2 action on rows `i` and `j`:
  have hRi_c : reducedBurauMatrix i i c =
      (if c.val + 1 = i.val then LaurentPolynomial.T 1 else 0) +
      (if c = i then -LaurentPolynomial.T 1 else 0) +
      (if c = j then 1 else 0) := by
    simp only [reducedBurauMatrix_apply_self, hcj]
  have hRj_c : reducedBurauMatrix j j c =
      (if c = i then LaurentPolynomial.T 1 else 0) +
      (if c = j then -LaurentPolynomial.T 1 else 0) +
      (if c.val = j.val + 1 then 1 else 0) := by
    simp only [reducedBurauMatrix_apply_self, hci]
  have hRj_Ri_i : (reducedBurauMatrix j * reducedBurauMatrix i) i c = reducedBurauMatrix i i c := by
    rw [reducedBurauMatrix_mul_apply]; simp [hij]
  have hRj_Ri_j : (reducedBurauMatrix j * reducedBurauMatrix i) j c =
      LaurentPolynomial.T 1 * reducedBurauMatrix i i c +
      (-LaurentPolynomial.T 1) * (if j = c then 1 else 0) +
      (if c.val = j.val + 1 then 1 else 0) := by
    rw [reducedBurauMatrix_mul_apply]
    simp only [↓reduceIte, hj_pos, hj_prev, ↓reduceDIte, reducedBurauMatrix_apply_ne hij.symm]
    rw [dite_succ_eq_ite_one_of j c _ hjp_R_i]
  have hRi_Rj_j : (reducedBurauMatrix i * reducedBurauMatrix j) j c = reducedBurauMatrix j j c := by
    rw [reducedBurauMatrix_mul_apply]; simp [hij.symm]
  have hRi_Rj_i : (reducedBurauMatrix i * reducedBurauMatrix j) i c =
      (if c.val + 1 = i.val then LaurentPolynomial.T 1 else 0) +
      (-LaurentPolynomial.T 1) * (if i = c then 1 else 0) +
      reducedBurauMatrix j j c := by
    rw [reducedBurauMatrix_mul_apply]
    simp only [↓reduceIte, hi_lt, hi_next, ↓reduceDIte, reducedBurauMatrix_apply_ne hij]
    rw [dite_pred_eq_ite_of i c (LaurentPolynomial.T 1) _ him_R_j]
  by_cases hri : r = i
  · rw [hri]
    conv_lhs => rw [reducedBurauMatrix_mul_apply]
    conv_rhs => rw [reducedBurauMatrix_mul_apply]
    simp only [↓reduceIte, hij, hi_lt, hi_next, ↓reduceDIte, hRj_Ri_i, hRj_Ri_j, hRi_Rj_i]
    rw [dite_pred_eq_ite_of i c (LaurentPolynomial.T 1) _ fun hi => by
      rw [reducedBurauMatrix_mul_apply]
      simp only [hne_im_j hi, ↓reduceIte, him_R_i hi]]
    simp only [hRi_c, hRj_c]
    have hcj' : (j = c) ↔ (c = j) := eq_comm
    have hci' : (i = c) ↔ (c = i) := eq_comm
    simp only [hcj', hci']
    by_cases hci_c : c = i <;> by_cases hcj_c : c = j <;>
      simp only [hci_c, hcj_c, hij, hij.symm, ↓reduceIte] <;> ring
  · by_cases hrj : r = j
    · rw [hrj]
      conv_lhs => rw [reducedBurauMatrix_mul_apply]
      conv_rhs => rw [reducedBurauMatrix_mul_apply]
      simp only [↓reduceIte, hij.symm, hj_pos, hj_prev, ↓reduceDIte, hRj_Ri_j, hRi_Rj_i, hRi_Rj_j]
      rw [dite_succ_eq_ite_one_of j c _ fun hj => by
        rw [reducedBurauMatrix_mul_apply]
        simp only [hne_jp_i hj, ↓reduceIte, hjp_R_j hj]]
      simp only [hRi_c, hRj_c]
      have hcj' : (j = c) ↔ (c = j) := eq_comm
      have hci' : (i = c) ↔ (c = i) := eq_comm
      simp only [hcj', hci']
      by_cases hci_c : c = i <;> by_cases hcj_c : c = j <;>
        simp only [hci_c, hcj_c, hij, hij.symm, ↓reduceIte] <;> ring
    · conv_lhs => rw [reducedBurauMatrix_mul_apply]
      conv_rhs => rw [reducedBurauMatrix_mul_apply]
      simp only [hri, hrj, ↓reduceIte, reducedBurauMatrix_mul_apply,
        reducedBurauMatrix_apply_ne hri, reducedBurauMatrix_apply_ne hrj]

/-- The reduced Burau representation
`reducedBurauRep n : ArtinBraid n →* GL (Fin (n - 1)) (LaurentPolynomial ℤ)`. -/
def reducedBurauRep (n : ℕ) :
    ArtinBraid n →* Matrix.GeneralLinearGroup (Fin (n - 1)) (LaurentPolynomial ℤ) :=
  lift (reducedBurauGL (n := n))
    (fun _ _ h => Units.ext (reducedBurauMatrix_comm_far h))
    (fun _ _ h => Units.ext (reducedBurauMatrix_adj_rel h))

@[simp]
theorem reducedBurauRep_sigma {n : ℕ} (i : Fin (n - 1)) :
    (reducedBurauRep n (sigma i) :
      Matrix (Fin (n - 1)) (Fin (n - 1)) (LaurentPolynomial ℤ)) = reducedBurauMatrix i :=
  congrArg Units.val (lift_sigma _ _ _ i)

/-- Explicit `B_3` reduced Burau matrix for `σ_0`: `[[-T, 1], [0, 1]]`. -/
theorem reducedBurauRep_three_sigma_zero :
    (reducedBurauRep 3 (sigma ⟨0, by omega⟩) :
      Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) =
      !![-LaurentPolynomial.T 1, 1; 0, 1] := by
  refine Matrix.ext fun r c => ?_
  rw [reducedBurauRep_sigma]
  fin_cases r <;> fin_cases c <;> simp [reducedBurauMatrix]

/-- Explicit `B_3` reduced Burau matrix for `σ_1`: `[[1, 0], [T, -T]]`. -/
theorem reducedBurauRep_three_sigma_one :
    (reducedBurauRep 3 (sigma ⟨1, by omega⟩) :
      Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) =
      !![1, 0; LaurentPolynomial.T 1, -LaurentPolynomial.T 1] := by
  refine Matrix.ext fun r c => ?_
  rw [reducedBurauRep_sigma]
  fin_cases r <;> fin_cases c <;> simp [reducedBurauMatrix]

/-- The determinant of each reduced Burau generator matrix is `-T`. -/
@[simp]
theorem det_reducedBurauMatrix {n : ℕ} (i : Fin (n - 1)) :
    (reducedBurauMatrix i).det = -LaurentPolynomial.T 1 := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (n - 1))) (fun π _ hπ => by
    have hex : ∃ s : Fin (n - 1), s ≠ i ∧ π.symm s ≠ s := by
      by_contra hall
      push Not at hall
      apply hπ
      have hsymm : π.symm = 1 := Equiv.ext fun x => by
        by_cases hxi : x = i
        · subst hxi
          by_contra hne
          have hne' : π.symm x ≠ x := hne
          have := hall (π.symm x) hne'
          exact hne' (π.symm.injective this)
        · exact hall x hxi
      exact Equiv.ext fun x => by
        have h1 : π (π.symm x) = π x := congrArg π (DFunLike.congr_fun hsymm x)
        simpa using h1.symm
    rcases hex with ⟨s, hsi, hπs⟩
    let r : Fin (n - 1) := π.symm s
    have hπr_eq : π r = s := Equiv.apply_symm_apply π s
    have hzero : reducedBurauMatrix i (π r) r = 0 := by
      rw [hπr_eq]
      have hsr : s ≠ r := hπs.symm
      simp [reducedBurauMatrix, hsi, hsr]
    exact smul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ r) hzero))
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
  rw [Finset.prod_eq_single i (fun r _ hri => by simp [reducedBurauMatrix, hri])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp [reducedBurauMatrix]

theorem det_reducedBurauRep_sigma {n : ℕ} (i : Fin (n - 1)) :
    Matrix.det (reducedBurauRep n (sigma i) :
      Matrix (Fin (n - 1)) (Fin (n - 1)) (LaurentPolynomial ℤ)) = -LaurentPolynomial.T 1 := by
  rw [reducedBurauRep_sigma, det_reducedBurauMatrix]

/-- For every braid `b ∈ ArtinBraid n`, `det (reducedBurauRep n b) = (-T) ^ writheInt b`. -/
theorem det_reducedBurauRep {n : ℕ} (b : ArtinBraid n) :
    Matrix.GeneralLinearGroup.det (reducedBurauRep n b) = negTUnit ^ writheInt b := by
  let φ : ArtinBraid n →* (LaurentPolynomial ℤ)ˣ :=
    (Matrix.GeneralLinearGroup.det).comp (reducedBurauRep n)
  let ψ : ArtinBraid n →* (LaurentPolynomial ℤ)ˣ :=
    (zpowersHom (LaurentPolynomial ℤ)ˣ negTUnit).comp (writhe n)
  have h : φ = ψ := hom_ext fun i => by
    apply Units.ext
    change Matrix.det (reducedBurauRep n (sigma i) :
      Matrix (Fin (n - 1)) (Fin (n - 1)) (LaurentPolynomial ℤ)) =
      ((negTUnit ^ (1 : ℤ) : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)
    rw [det_reducedBurauRep_sigma]
    simp
  exact DFunLike.congr_fun h b

/-! #### Action of the Garside half-twist and full twist under `reducedBurauRep` -/

private theorem reducedBurauRep_embedLe_sweep {m : ℕ} :
    ∀ (k : ℕ) (hk : k + 1 ≤ m) (r c : Fin (m - 1)),
      (reducedBurauRep m (embedLe hk (sweep k)) :
        Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) r c =
        if r.val < k then
          (if 0 < r.val ∧ c.val + 1 = r.val then LaurentPolynomial.T 1 else 0) +
          (if c.val + 1 = k then -LaurentPolynomial.T 1 else 0) +
          (if c.val = k then 1 else 0)
        else
          if r = c then 1 else 0
  | 0, hk, r, c => by
    simp [sweep, Matrix.one_apply]
  | k + 1, hk, r, c => by
    rw [sweep, map_mul, embedLe_sigma]
    have hcomp : embedLe hk (embedSucc (k + 1) (sweep k)) =
        embedLe (by omega : k + 1 ≤ m) (sweep k) :=
      DFunLike.congr_fun (embedLe_comp_embedSucc hk) (sweep k)
    rw [hcomp, map_mul, Units.val_mul, reducedBurauRep_sigma, Matrix.mul_apply]
    -- In `∑ t, A r t * reducedBurauMatrix k t c`:
    -- Only `t = k` and `t = c` can have `reducedBurauMatrix k t c ≠ 0`!
    let kFin : Fin (m - 1) := ⟨k, by omega⟩
    have hterm : ∀ t : Fin (m - 1), t ≠ kFin → t ≠ c →
        (reducedBurauRep m (embedLe (by omega : k + 1 ≤ m) (sweep k)) :
          Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) r t *
          reducedBurauMatrix kFin t c = 0 := fun t htk htc => by
      simp [reducedBurauMatrix, htk, htc]
    have hsum :
        (∑ t : Fin (m - 1),
          (reducedBurauRep m (embedLe (by omega : k + 1 ≤ m) (sweep k)) :
            Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) r t *
            reducedBurauMatrix kFin t c) =
        (reducedBurauRep m (embedLe (by omega : k + 1 ≤ m) (sweep k)) :
          Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) r kFin *
          reducedBurauMatrix kFin kFin c +
        if c = kFin then 0 else
          (reducedBurauRep m (embedLe (by omega : k + 1 ≤ m) (sweep k)) :
            Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) r c := by
      by_cases hck : c = kFin
      · subst hck
        simp only [↓reduceIte, add_zero]
        exact Finset.sum_eq_single kFin (fun t _ ht => hterm t ht ht)
          (fun h => absurd (Finset.mem_univ _) h)
      · simp only [hck, ↓reduceIte]
        rw [fintype_sum_eq_add _ (Ne.symm hck) hterm]
        simp [reducedBurauMatrix, hck]
    rw [hsum, reducedBurauRep_embedLe_sweep k (by omega) r kFin,
      reducedBurauRep_embedLe_sweep k (by omega) r c]
    simp only [reducedBurauMatrix, Matrix.of_apply, ↓reduceIte]
    by_cases hrk : r.val < k
    · have hrk1 : r.val < k + 1 := by omega
      have hne1 : ¬ (0 < r.val ∧ k + 1 = r.val) := by omega
      have hne2 : ¬ (k + 1 = k) := by omega
      have hne3 : ¬ (k = k + 1) := by omega
      have heq3 : kFin.val = k := rfl
      simp only [heq3, hrk, hrk1, hne1, hne2, ↓reduceIte, zero_add, one_mul]
      by_cases hck : c = kFin
      · rw [hck]
        have h1 : ¬ (0 < r.val ∧ k + 1 = r.val) := by omega
        simp [heq3, h1]
      · have hcval : c.val ≠ k := fun h => hck (Fin.ext h)
        by_cases hc_prev : c.val + 1 = k
        · have hc_next : c.val ≠ k + 1 := by omega
          simp only [hck, hcval, hc_prev, hc_next, hne3, ↓reduceIte]
          ring
        · by_cases hc_next : c.val = k + 1
          · simp only [hck, hc_next, ↓reduceIte]
            have hc_prev' : ¬ (k + 1 + 1 = k) := by omega
            have hc_prev_k1' : ¬ (k + 1 + 1 = k + 1) := by omega
            have hnr' : ¬ (0 < r.val ∧ k + 1 + 1 = r.val) := by omega
            simp only [hc_prev', hc_prev_k1', hnr', hne2, ↓reduceIte]
            ring
          · have hc_prev_k1 : c.val + 1 ≠ k + 1 := by omega
            simp only [hck, hcval, hc_prev, hc_next, hc_prev_k1, ↓reduceIte]
            ring
    · by_cases hreq : r.val = k
      · have hrkFin : r = kFin := Fin.ext hreq
        simp only [hrkFin, ↓reduceIte]
        by_cases hck : c = kFin
        · rw [hck]
          simp [kFin]
        · have hne : kFin ≠ c := Ne.symm hck
          have hcval : c.val ≠ k := fun h => hck (Fin.ext h)
          have h1 : (0 < kFin.val ∧ c.val + 1 = kFin.val) ↔ c.val + 1 = kFin.val := by
            dsimp [kFin]; omega
          simp [kFin, hck, hne, hcval, h1]
      · have hrk1 : ¬ (r.val < k + 1) := by omega
        have hne : r ≠ kFin := fun e => hreq (congrArg Fin.val e)
        simp only [hrk, hrk1, hne, ↓reduceIte, zero_mul, zero_add]
        by_cases hck : c = kFin
        · rw [hck]
          simp [hne]
        · simp [hck]

/-- General formula for `reducedBurauRep m (embedLe h (garsideHalfTwist k))` for all `k ≤ m`. -/
theorem reducedBurauRep_embedLe_garsideHalfTwist {m : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ m) (r c : Fin (m - 1)),
      (reducedBurauRep m (embedLe hk (garsideHalfTwist k)) :
        Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) r c =
        if r.val + 1 < k then
          (if r.val + c.val + 2 = k then -LaurentPolynomial.T (r.val + 1 : ℤ) else 0) +
          (if c.val + 1 = k then 1 else 0)
        else
          if r = c then 1 else 0
  | 0, hk, r, c => by
    simp [garsideHalfTwist, Matrix.one_apply]
  | k + 1, hk, r, c => by
    rw [garsideHalfTwist, map_mul]
    have hcomp : embedLe hk (embedSucc k (garsideHalfTwist k)) =
        embedLe (by omega : k ≤ m) (garsideHalfTwist k) :=
      DFunLike.congr_fun (embedLe_comp_embedSucc hk) (garsideHalfTwist k)
    rw [hcomp, map_mul, Units.val_mul, Matrix.mul_apply]
    simp_rw [reducedBurauRep_embedLe_sweep k hk r]
    by_cases hrk : r.val < k
    · simp only [hrk, ↓reduceIte]
      have h1 : ∀ t : Fin (m - 1),
          ((if 0 < r.val ∧ t.val + 1 = r.val then LaurentPolynomial.T 1 else 0) +
           (if t.val + 1 = k then -LaurentPolynomial.T 1 else 0) +
           (if t.val = k then (1 : LaurentPolynomial ℤ) else 0)) *
            (reducedBurauRep m (embedLe (by omega : k ≤ m) (garsideHalfTwist k)) :
              Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) t c =
          (if 0 < r.val ∧ t.val + 1 = r.val then
            LaurentPolynomial.T 1 *
              (reducedBurauRep m (embedLe (by omega : k ≤ m) (garsideHalfTwist k)) :
                Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) t c else 0) +
          (if t.val + 1 = k then
            -LaurentPolynomial.T 1 *
              (reducedBurauRep m (embedLe (by omega : k ≤ m) (garsideHalfTwist k)) :
                Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) t c else 0) +
          (if t.val = k then
            (reducedBurauRep m (embedLe (by omega : k ≤ m) (garsideHalfTwist k)) :
              Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) t c else 0) := by
        intro t
        simp only [add_mul, ite_mul, zero_mul, one_mul]
      simp_rw [h1, Finset.sum_add_distrib]
      let M := (reducedBurauRep m (embedLe (by omega : k ≤ m) (garsideHalfTwist k)) :
        Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ))
      have hS1 : (∑ t : Fin (m - 1),
          if 0 < r.val ∧ t.val + 1 = r.val then LaurentPolynomial.T 1 * M t c else 0) =
          if hr0 : 0 < r.val then LaurentPolynomial.T 1 * M ⟨r.val - 1, by omega⟩ c else 0 := by
        by_cases hr0 : 0 < r.val
        · simp only [hr0, true_and, ↓reduceDIte]
          rw [Finset.sum_eq_single ⟨r.val - 1, by omega⟩ (fun t _ ht => by
            have ht' : t.val + 1 ≠ r.val := fun e => ht (Fin.ext (by dsimp; omega))
            simp [ht']) (fun h => absurd (Finset.mem_univ _) h)]
          have : r.val - 1 + 1 = r.val := by omega
          simp [this]
        · simp [hr0]
      have hS2 : (∑ t : Fin (m - 1),
          if t.val + 1 = k then -LaurentPolynomial.T 1 * M t c else 0) =
          -LaurentPolynomial.T 1 * M ⟨k - 1, by omega⟩ c := by
        rw [Finset.sum_eq_single ⟨k - 1, by omega⟩ (fun t _ ht => by
          have ht' : t.val + 1 ≠ k := fun e => ht (Fin.ext (by dsimp; omega))
          simp [ht']) (fun h => absurd (Finset.mem_univ _) h)]
        have : k - 1 + 1 = k := by omega
        simp [this]
      have hS3 : (∑ t : Fin (m - 1), if t.val = k then M t c else 0) =
          if hklt : k < m - 1 then M ⟨k, hklt⟩ c else 0 := by
        by_cases hklt : k < m - 1
        · simp only [hklt, ↓reduceDIte]
          rw [Finset.sum_eq_single ⟨k, hklt⟩ (fun t _ ht => by
            have ht' : t.val ≠ k := fun e => ht (Fin.ext e)
            simp [ht']) (fun h => absurd (Finset.mem_univ _) h)]
          simp
        · simp only [hklt, ↓reduceDIte]
          exact Finset.sum_eq_zero fun t _ => by
            have : t.val ≠ k := by have := t.isLt; omega
            simp [this]
      rw [hS1, hS2, hS3]
      have hMk1 : M ⟨k - 1, by omega⟩ c = if c.val + 1 = k then 1 else 0 := by
        dsimp [M]
        rw [reducedBurauRep_embedLe_garsideHalfTwist k (by omega)]
        have hnot : ¬ (k - 1 + 1 < k) := by omega
        simp only [hnot, ↓reduceIte]
        by_cases hc : c.val + 1 = k
        · have heq : (⟨k - 1, by omega⟩ : Fin (m - 1)) = c := Fin.ext (by dsimp; omega)
          simp [hc, heq]
        · have hne : (⟨k - 1, by omega⟩ : Fin (m - 1)) ≠ c :=
            fun e => hc (by have := congrArg Fin.val e; dsimp at this; omega)
          simp [hc, hne]
      have hMk : ∀ (hklt : k < m - 1), M ⟨k, hklt⟩ c = if c.val = k then 1 else 0 := by
        intro hklt
        dsimp [M]
        rw [reducedBurauRep_embedLe_garsideHalfTwist k (by omega)]
        have hnot : ¬ (k + 1 < k) := by omega
        simp only [hnot, ↓reduceIte]
        by_cases hc : c.val = k
        · have heq : (⟨k, hklt⟩ : Fin (m - 1)) = c := Fin.ext hc.symm
          simp [hc, heq]
        · have hne : (⟨k, hklt⟩ : Fin (m - 1)) ≠ c :=
            fun e => hc (by have := congrArg Fin.val e; dsimp at this; omega)
          simp [hc, hne]
      rw [hMk1]
      have hS3' : (if hklt : k < m - 1 then M ⟨k, hklt⟩ c else 0) =
          if c.val = k then 1 else 0 := by
        by_cases hklt : k < m - 1
        · simp only [hklt, ↓reduceDIte, hMk hklt]
        · simp only [hklt, ↓reduceDIte]
          have hc : c.val ≠ k := by have := c.isLt; omega
          simp [hc]
      rw [hS3']
      have hrk1 : r.val + 1 < k + 1 := by omega
      simp only [hrk1, ↓reduceIte]
      have hc1 : (c.val + 1 = k + 1) ↔ c.val = k := by omega
      simp only [hc1]
      by_cases hr0 : 0 < r.val
      · simp only [hr0, ↓reduceDIte]
        dsimp [M]
        rw [reducedBurauRep_embedLe_garsideHalfTwist k (by omega)]
        have hlt : r.val - 1 + 1 < k := by omega
        have heq_sum : (r.val - 1 + c.val + 2 = k) ↔ (r.val + c.val + 2 = k + 1) := by omega
        simp only [hlt, heq_sum, ↓reduceIte]
        have hTpow :
            (LaurentPolynomial.T (R := ℤ) (1 : ℤ)) *
              (-LaurentPolynomial.T (((r.val - 1 : ℕ) : ℤ) + 1)) =
            -LaurentPolynomial.T ((r.val : ℤ) + 1) := by
          rw [mul_neg, ← LaurentPolynomial.T_add]
          congr 2
          omega
        by_cases hsum : r.val + c.val + 2 = k + 1 <;> by_cases hck : c.val + 1 = k
        · simp only [hsum, hck, ↓reduceIte, mul_add, hTpow]; ring
        · simp only [hsum, hck, ↓reduceIte, mul_add, hTpow]; ring
        · simp only [hsum, hck, ↓reduceIte, mul_add]; ring
        · simp only [hsum, hck, ↓reduceIte, mul_add]; ring
      · have hrzero : r.val = 0 := by omega
        simp only [hr0, ↓reduceDIte]
        simp only [hrzero, Nat.cast_zero, zero_add]
        have heq_sum : (c.val + 2 = k + 1) ↔ (c.val + 1 = k) := by omega
        simp only [heq_sum]
        by_cases hck : c.val + 1 = k
        · simp only [hck, ↓reduceIte]; ring
        · simp only [hck, ↓reduceIte]; ring
    · simp only [hrk, ↓reduceIte]
      have hnot : ¬ (r.val + 1 < k + 1) := by omega
      simp only [hnot, ↓reduceIte]
      rw [Finset.sum_eq_single r (fun t _ ht => by simp [ht.symm])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, one_mul]
      rw [reducedBurauRep_embedLe_garsideHalfTwist k (by omega)]
      have hnot' : ¬ (r.val + 1 < k) := by omega
      simp [hnot']

/-- `reducedBurauRep n (garsideHalfTwist n)` is the anti-diagonal matrix with `(r, n - 2 - r)`
entry equal to `-T^{r+1}`. -/
theorem reducedBurauRep_garsideHalfTwist (n : ℕ) (r c : Fin (n - 1)) :
    (reducedBurauRep n (garsideHalfTwist n) :
      Matrix (Fin (n - 1)) (Fin (n - 1)) (LaurentPolynomial ℤ)) r c =
      if r.val + c.val + 2 = n then -LaurentPolynomial.T (r.val + 1 : ℤ) else 0 := by
  have h := reducedBurauRep_embedLe_garsideHalfTwist (m := n) n (le_refl n) r c
  rw [embedLe_refl, MonoidHom.id_apply] at h
  rw [h]
  have hr : r.val + 1 < n := by have := r.isLt; omega
  have hc : ¬ (c.val + 1 = n) := by have := c.isLt; omega
  simp [hr, hc]

/-- Under the reduced Burau representation, the Garside full twist `Δ_n²` acts as the scalar
matrix `T^n • I` for every `n : ℕ`. -/
theorem reducedBurauRep_garsideFullTwist (n : ℕ) :
    reducedBurauRep n (garsideHalfTwist n ^ 2) =
      Matrix.GeneralLinearGroup.scalar (Fin (n - 1)) (tUnit ^ n) := by
  apply Units.ext
  refine Matrix.ext fun r c => ?_
  rw [map_pow, sq, Units.val_mul, Matrix.mul_apply,
    Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, tUnit_pow_val]
  simp_rw [reducedBurauRep_garsideHalfTwist n]
  have hr := r.isLt
  have hc := c.isLt
  let m : Fin (n - 1) := ⟨n - 2 - r.val, by omega⟩
  rw [Finset.sum_eq_single m (fun t _ ht => by
    have hne : r.val + t.val + 2 ≠ n := fun e => ht (Fin.ext (by dsimp [m]; omega))
    simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]
  have h1 : r.val + m.val + 2 = n := by dsimp [m]; omega
  simp only [h1, ↓reduceIte]
  by_cases hrc : r = c
  · subst hrc
    have h2 : m.val + r.val + 2 = n := by dsimp [m]; omega
    simp only [h2, ↓reduceIte, neg_mul_neg, ← LaurentPolynomial.T_add, Matrix.diagonal_apply_eq]
    congr 1
    dsimp [m]
    omega
  · have h2 : m.val + c.val + 2 ≠ n := fun e => hrc (Fin.ext (by dsimp [m] at e; omega))
    simp [h2, Matrix.diagonal_apply_ne _ hrc]

/-- In `B_3`, `reducedBurauRep 3 (Δ_3²) = T³ • I`. -/
theorem reducedBurauRep_three_garsideFullTwist :
    reducedBurauRep 3 (garsideHalfTwist 3 ^ 2) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (tUnit ^ 3) :=
  reducedBurauRep_garsideFullTwist 3

/-! ### Section 6: `B_3 → SL₂(ℤ)`, integer-cone Ping-Pong, Magnus–Peluso, and center of `B_3` -/

/-- Evaluation of `LaurentPolynomial ℤ` at `T = -1`. -/
def evalNegOne : LaurentPolynomial ℤ →+* ℤ :=
  LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)

@[simp]
theorem evalNegOne_T_one : evalNegOne (LaurentPolynomial.T 1) = -1 := by
  simp [evalNegOne]

@[simp]
theorem evalNegOne_T_neg_one : evalNegOne (LaurentPolynomial.T (-1)) = -1 := by
  simp [evalNegOne]

/-- First generator `[[1, 1], [0, 1]] ∈ SL₂(ℤ)` (image of `σ_0 ∈ B_3` at `T = -1`). -/
def sl2GenA : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 1; 0, 1], by decide⟩

/-- Second generator `[[1, 0], [-1, 1]] ∈ SL₂(ℤ)` (image of `σ_1 ∈ B_3` at `T = -1`). -/
def sl2GenB : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 0; -1, 1], by decide⟩

/-- Modular inversion `S = [[0, 1], [-1, 0]] ∈ SL₂(ℤ)` (image of `Δ_3 ∈ B_3`). -/
def sl2S : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![0, 1; -1, 0], by decide⟩

/-- Order-6 element `U = [[0, 1], [-1, 1]] ∈ SL₂(ℤ)` (image of `σ_0 σ_1 ∈ B_3`). -/
def sl2U : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![0, 1; -1, 1], by decide⟩

/-- Central involution `-I = [[-1, 0], [0, -1]] ∈ SL₂(ℤ)` (image of `Δ_3² ∈ B_3`). -/
def sl2NegOne : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![-1, 0; 0, -1], by decide⟩

theorem sl2GenA_braid_rel :
    sl2GenA * sl2GenB * sl2GenA = sl2GenB * sl2GenA * sl2GenB := by
  ext r c
  fin_cases r <;> fin_cases c <;> decide

/-- The canonical surjection `B_3 →* SL₂(ℤ)` obtained by specializing `reducedBurauRep 3`
at `T = -1`. -/
def braidThreeToSL2 : ArtinBraid 3 →* Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  lift (fun i => if i.val = 0 then sl2GenA else sl2GenB)
    (fun i j hij => absurd hij (by have := j.isLt; omega))
    (fun i j hij => by
      have hi : i.val = 0 := by have := j.isLt; omega
      have hj : j.val = 1 := by omega
      simp only [hi, hj, ↓reduceIte, one_ne_zero]
      exact sl2GenA_braid_rel)

theorem braidThreeToSL2_sigma_zero :
    braidThreeToSL2 (sigma ⟨0, by omega⟩) = sl2GenA := by
  simp [braidThreeToSL2]

theorem braidThreeToSL2_sigma_one :
    braidThreeToSL2 (sigma ⟨1, by omega⟩) = sl2GenB := by
  simp [braidThreeToSL2]

theorem braidThreeToSL2_garsideHalfTwist :
    braidThreeToSL2 (garsideHalfTwist 3) = sl2S := by
  rw [garsideHalfTwist_three, map_mul, map_mul, braidThreeToSL2_sigma_zero,
    braidThreeToSL2_sigma_one]
  ext r c
  fin_cases r <;> fin_cases c <;> decide

theorem braidThreeToSL2_coxeter :
    braidThreeToSL2 (sigma ⟨0, by omega⟩ * sigma ⟨1, by omega⟩) = sl2U := by
  rw [map_mul, braidThreeToSL2_sigma_zero, braidThreeToSL2_sigma_one]
  ext r c
  fin_cases r <;> fin_cases c <;> decide

theorem braidThreeToSL2_garsideFullTwist :
    braidThreeToSL2 (garsideHalfTwist 3 ^ 2) = sl2NegOne := by
  rw [map_pow, braidThreeToSL2_garsideHalfTwist]
  ext r c
  fin_cases r <;> fin_cases c <;> decide

theorem braidThreeToSL2_garsideHalfTwist_pow_four :
    braidThreeToSL2 (garsideHalfTwist 3 ^ 4) = 1 := by
  rw [map_pow, braidThreeToSL2_garsideHalfTwist]
  ext r c
  fin_cases r <;> fin_cases c <;> decide

/-- Evaluating `reducedBurauRep 3` at `T = -1` coincides with `braidThreeToSL2`. -/
theorem reducedBurauRep_B3_eval_neg_one (b : ArtinBraid 3) :
    (reducedBurauRep 3 b : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)).map evalNegOne =
      (braidThreeToSL2 b : Matrix (Fin 2) (Fin 2) ℤ) := by
  let H : Subgroup (ArtinBraid 3) :=
    { carrier := {x | (reducedBurauRep 3 x :
        Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)).map evalNegOne =
        (braidThreeToSL2 x : Matrix (Fin 2) (Fin 2) ℤ)}
      mul_mem' := fun {a c} ha hc => by
        simp only [Set.mem_ofPred_eq, map_mul, Units.val_mul,
          Matrix.SpecialLinearGroup.coe_mul] at ha hc ⊢
        rw [← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply,
          RingHom.mapMatrix_apply, ha, hc]
      one_mem' := by
        simp only [Set.mem_ofPred_eq, map_one, Units.val_one, Matrix.SpecialLinearGroup.coe_one]
        rw [← RingHom.mapMatrix_apply, map_one]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        have hmul :
            ((reducedBurauRep 3 a⁻¹ :
              Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)).map evalNegOne) *
            (braidThreeToSL2 a : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
          rw [← ha, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
            ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, map_one]
        calc (reducedBurauRep 3 a⁻¹ :
              Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)).map evalNegOne
            = ((reducedBurauRep 3 a⁻¹ :
                Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)).map evalNegOne) *
              ((braidThreeToSL2 a : Matrix (Fin 2) (Fin 2) ℤ) *
              (braidThreeToSL2 a⁻¹ : Matrix (Fin 2) (Fin 2) ℤ)) := by
              rw [← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, mul_inv_cancel, map_one,
                Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
          _ = (((reducedBurauRep 3 a⁻¹ :
                Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)).map evalNegOne) *
              (braidThreeToSL2 a : Matrix (Fin 2) (Fin 2) ℤ)) *
              (braidThreeToSL2 a⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) := (Matrix.mul_assoc _ _ _).symm
          _ = (braidThreeToSL2 a⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) := by
              rw [hmul, Matrix.one_mul] }
  exact generated_by_sigma H (fun i => by
    refine Matrix.ext fun r c => ?_
    change evalNegOne ((reducedBurauRep 3 (sigma i) :
      Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) r c) =
      (braidThreeToSL2 (sigma i) : Matrix (Fin 2) (Fin 2) ℤ) r c
    fin_cases i
    · rw [reducedBurauRep_three_sigma_zero, braidThreeToSL2_sigma_zero]
      fin_cases r <;> fin_cases c <;> simp [sl2GenA]
    · rw [reducedBurauRep_three_sigma_one, braidThreeToSL2_sigma_one]
      fin_cases r <;> fin_cases c <;> simp [sl2GenB]) b

/-! #### Surjectivity of `braidThreeToSL2 : ArtinBraid 3 →* SL₂(ℤ)` -/

private theorem sl2GenA_pow_coe (k : ℕ) :
    ((sl2GenA ^ k : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, (k : ℤ); 0, 1] := by
  induction k with
  | zero =>
    refine Matrix.ext fun r c => ?_
    fin_cases r <;> fin_cases c <;> simp
  | succ m ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
    refine Matrix.ext fun r c => ?_
    fin_cases r <;> fin_cases c <;> simp [sl2GenA, Matrix.mul_apply, Fin.sum_univ_two]
    ring

private theorem sl2GenA_inv_coe :
    ((sl2GenA⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, -1; 0, 1] := by
  have h : sl2GenA * ⟨!![1, -1; 0, 1], by decide⟩ = 1 := by
    ext r c; fin_cases r <;> fin_cases c <;> decide
  have hinv : sl2GenA⁻¹ = ⟨!![1, -1; 0, 1], by decide⟩ := inv_eq_of_mul_eq_one_right h
  rw [hinv]

private theorem sl2GenA_zpow_coe (k : ℤ) :
    ((sl2GenA ^ k : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, k; 0, 1] := by
  cases k with
  | ofNat m => simpa using sl2GenA_pow_coe m
  | negSucc m =>
    rw [zpow_negSucc]
    let B : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
      ⟨!![1, -(m + 1 : ℤ); 0, 1], by simp [Matrix.det_fin_two]⟩
    have hmul : (sl2GenA ^ (m + 1)) * B = 1 := by
      apply Subtype.ext
      change ((sl2GenA ^ (m + 1) * B : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
        Matrix (Fin 2) (Fin 2) ℤ) =
        ((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
      rw [Matrix.SpecialLinearGroup.coe_mul, sl2GenA_pow_coe, Matrix.SpecialLinearGroup.coe_one]
      refine Matrix.ext fun r c => ?_
      fin_cases r <;> fin_cases c <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
    have hinv := inv_eq_of_mul_eq_one_right hmul
    rw [hinv]
    refine Matrix.ext fun r c => ?_
    fin_cases r <;> fin_cases c <;> simp [B, Int.negSucc_eq]

private theorem sl2_mem_range_of_natAbs :
    ∀ (n : ℕ) (M : Matrix.SpecialLinearGroup (Fin 2) ℤ),
      (M 1 0).natAbs = n → M ∈ braidThreeToSL2.range := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M hM
    have hA : sl2GenA ∈ braidThreeToSL2.range := ⟨sigma ⟨0, by omega⟩, braidThreeToSL2_sigma_zero⟩
    have hS : sl2S ∈ braidThreeToSL2.range :=
      ⟨garsideHalfTwist 3, braidThreeToSL2_garsideHalfTwist⟩
    have hNeg : sl2NegOne ∈ braidThreeToSL2.range :=
      ⟨garsideHalfTwist 3 ^ 2, braidThreeToSL2_garsideFullTwist⟩
    by_cases hn : n = 0
    · have hc0 : M 1 0 = 0 := Int.natAbs_eq_zero.mp (hM.trans hn)
      have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
        have := M.prop
        rw [Matrix.det_fin_two] at this
        exact this
      rw [hc0, mul_zero, sub_zero] at hdet
      have ha_cases : M 0 0 = 1 ∨ M 0 0 = -1 := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet |>.elim
        (fun h => Or.inl h.1) (fun h => Or.inr h.1)
      rcases ha_cases with ha1 | han1
      · have hd1 : M 1 1 = 1 := by nlinarith
        have hEq : M = sl2GenA ^ (M 0 1) := by
          apply Subtype.ext
          rw [sl2GenA_zpow_coe]
          refine Matrix.ext fun r c => ?_
          fin_cases r <;> fin_cases c <;> simp [ha1, hd1, hc0]
        rw [hEq]
        exact Subgroup.zpow_mem _ hA _
      · have hd1 : M 1 1 = -1 := by nlinarith
        have hEq : M = sl2NegOne * sl2GenA ^ (-(M 0 1)) := by
          apply Subtype.ext
          rw [Matrix.SpecialLinearGroup.coe_mul, sl2GenA_zpow_coe]
          refine Matrix.ext fun r c => ?_
          fin_cases r <;> fin_cases c <;>
            simp [sl2NegOne, Matrix.mul_apply, Fin.sum_univ_two, han1, hd1, hc0]
        rw [hEq]
        exact Subgroup.mul_mem _ hNeg (Subgroup.zpow_mem _ hA _)
    · have hc_ne : M 1 0 ≠ 0 := fun h => hn (by rw [← hM, h]; rfl)
      let q : ℤ := M 0 0 / M 1 0
      let r : ℤ := M 0 0 % M 1 0
      have hdiv : M 1 0 * q + r = M 0 0 := Int.mul_ediv_add_emod (M 0 0) (M 1 0)
      have hr_nonneg : 0 ≤ r := Int.emod_nonneg (M 0 0) hc_ne
      have hr_lt : r < ((M 1 0).natAbs : ℤ) := Int.emod_lt (M 0 0) hc_ne
      let M' : Matrix.SpecialLinearGroup (Fin 2) ℤ := sl2S * (sl2GenA ^ (-q) * M)
      have hM'10 : M' 1 0 = -r := by
        change ((sl2S * (sl2GenA ^ (-q) * M) : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
          Matrix (Fin 2) (Fin 2) ℤ) 1 0 = -r
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
          sl2GenA_zpow_coe]
        simp only [sl2S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linarith
      have hlt : (M' 1 0).natAbs < n := by
        rw [← hM, hM'10, Int.natAbs_neg]
        have hr_abs : (r.natAbs : ℤ) = r := Int.natAbs_of_nonneg hr_nonneg
        omega
      have hM'_mem : M' ∈ braidThreeToSL2.range := ih (M' 1 0).natAbs hlt M' rfl
      have hM_eq : M = sl2GenA ^ q * (sl2S⁻¹ * M') := by
        dsimp [M']
        group
      rw [hM_eq]
      exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hA q)
        (Subgroup.mul_mem _ (Subgroup.inv_mem _ hS) hM'_mem)

/-- `braidThreeToSL2 : ArtinBraid 3 →* SL₂(ℤ)` is surjective. -/
theorem braidThreeToSL2_surjective : Function.Surjective braidThreeToSL2 := fun M =>
  sl2_mem_range_of_natAbs (M 1 0).natAbs M rfl

/-! #### Normal form in `ArtinBraid 3` and integer-cone Ping-Pong -/

private def s3 : ArtinBraid 3 := garsideHalfTwist 3
private def u3 : ArtinBraid 3 := sigma ⟨0, by omega⟩ * sigma ⟨1, by omega⟩
private def z3 : ArtinBraid 3 := garsideHalfTwist 3 ^ 2

private theorem z3_comm (x : ArtinBraid 3) : z3 * x = x * z3 :=
  (Subgroup.mem_center_iff.mp (garsideFullTwist_mem_center 3) x).symm

private theorem z3_zpow_comm (k : ℤ) (x : ArtinBraid 3) : z3 ^ k * x = x * z3 ^ k :=
  (Subgroup.mem_center_iff.mp (Subgroup.zpow_mem _ (garsideFullTwist_mem_center 3) k) x).symm

private theorem s3_mul_s3 : s3 * s3 = z3 := (sq s3).symm

private theorem u3_cube : u3 ^ 3 = z3 := by
  have h := sweep_pow_eq_garsideFullTwist 2
  have hsw : sweep 2 = u3 := by simp [sweep, u3]
  rw [hsw] at h
  exact h

private theorem u3_mul_u3 : u3 * u3 = z3 * u3⁻¹ := by
  have h := u3_cube
  rw [pow_succ] at h
  calc u3 * u3 = u3 ^ 2 := (sq u3).symm
    _ = u3 ^ 2 * u3 * u3⁻¹ := by group
    _ = z3 * u3⁻¹ := by rw [h]

private theorem u3_inv_mul_u3_inv : u3⁻¹ * u3⁻¹ = z3⁻¹ * u3 := by
  have h := u3_cube
  calc u3⁻¹ * u3⁻¹ = (u3 ^ 3)⁻¹ * u3 := by group
    _ = z3⁻¹ * u3 := by rw [h]

private theorem s3_inv_eq : s3⁻¹ = z3⁻¹ * s3 := by
  rw [← s3_mul_s3]
  group

private theorem sigma_zero_eq_u3_inv_mul_s3 : sigma (n := 3) ⟨0, by omega⟩ = u3⁻¹ * s3 := by
  rw [s3, garsideHalfTwist_three, u3]
  group

private theorem sigma_one_eq_s3_mul_u3_inv : sigma (n := 3) ⟨1, by omega⟩ = s3 * u3⁻¹ := by
  rw [s3, garsideHalfTwist_three,
    braid_adj_rel (n := 3) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) rfl, u3]
  group

private def evalAltBraid : List (Option Bool) → ArtinBraid 3
  | [] => 1
  | none :: t => s3 * evalAltBraid t
  | some true :: t => u3 * evalAltBraid t
  | some false :: t => u3⁻¹ * evalAltBraid t

private def IsAlt : List (Option Bool) → Prop
  | [] => True
  | [_] => True
  | none :: some _ :: t => IsAlt (some true :: t)
  | some _ :: none :: t => IsAlt (none :: t)
  | none :: none :: _ => False
  | some _ :: some _ :: _ => False

private theorem isAlt_tail {a : Option Bool} {t : List (Option Bool)}
    (h : IsAlt (a :: t)) : IsAlt t := by
  cases a with
  | none =>
    cases t with
    | nil => simp [IsAlt]
    | cons b t' =>
      cases b with
      | none => simp [IsAlt] at h
      | some e =>
        cases t' with
        | nil => simp [IsAlt]
        | cons c t'' =>
          cases c with
          | none => simpa [IsAlt] using h
          | some _ => simp [IsAlt] at h
  | some e =>
    cases t with
    | nil => simp [IsAlt]
    | cons b t' =>
      cases b with
      | none => simpa [IsAlt] using h
      | some _ => simp [IsAlt] at h

private theorem isAlt_some_iff {e₁ e₂ : Bool} {t : List (Option Bool)} :
    IsAlt (some e₁ :: t) ↔ IsAlt (some e₂ :: t) := by
  cases t with
  | nil => simp [IsAlt]
  | cons b t' =>
    cases b <;> simp [IsAlt]

private def HasNormalForm (b : ArtinBraid 3) : Prop :=
  ∃ (k : ℤ) (w : List (Option Bool)), IsAlt w ∧ b = z3 ^ k * evalAltBraid w

private theorem hasNormalForm_mul_z3 (m : ℤ) {b : ArtinBraid 3} (hb : HasNormalForm b) :
    HasNormalForm (z3 ^ m * b) := by
  rcases hb with ⟨k, w, hw, rfl⟩
  refine ⟨m + k, w, hw, ?_⟩
  rw [zpow_add, mul_assoc]

private theorem hasNormalForm_mul_s3 {b : ArtinBraid 3} (hb : HasNormalForm b) :
    HasNormalForm (s3 * b) := by
  rcases hb with ⟨k, w, hw, rfl⟩
  rw [← mul_assoc, ← z3_zpow_comm k s3, mul_assoc]
  cases w with
  | nil => exact ⟨k, [none], by simp [IsAlt], by simp [evalAltBraid]⟩
  | cons a t =>
    cases a with
    | none =>
      refine ⟨k + 1, t, isAlt_tail hw, ?_⟩
      simp only [evalAltBraid]
      rw [← mul_assoc s3 s3, s3_mul_s3, zpow_add_one]
      group
    | some e =>
      refine ⟨k, none :: some e :: t, ?_, rfl⟩
      simpa [IsAlt] using isAlt_some_iff.mp hw

private theorem hasNormalForm_mul_u3 {b : ArtinBraid 3} (hb : HasNormalForm b) :
    HasNormalForm (u3 * b) := by
  rcases hb with ⟨k, w, hw, rfl⟩
  rw [← mul_assoc, ← z3_zpow_comm k u3, mul_assoc]
  cases w with
  | nil => exact ⟨k, [some true], by simp [IsAlt], by simp [evalAltBraid]⟩
  | cons a t =>
    cases a with
    | none =>
      exact ⟨k, some true :: none :: t, by simpa [IsAlt] using hw, rfl⟩
    | some e =>
      cases e with
      | true =>
        refine ⟨k + 1, some false :: t, isAlt_some_iff.mp hw, ?_⟩
        simp only [evalAltBraid]
        rw [← mul_assoc u3 u3, u3_mul_u3, zpow_add_one]
        group
      | false =>
        refine ⟨k, t, isAlt_tail hw, ?_⟩
        simp only [evalAltBraid]
        group

private theorem hasNormalForm_mul_u3_inv {b : ArtinBraid 3} (hb : HasNormalForm b) :
    HasNormalForm (u3⁻¹ * b) := by
  rcases hb with ⟨k, w, hw, rfl⟩
  rw [← mul_assoc, ← z3_zpow_comm k u3⁻¹, mul_assoc]
  cases w with
  | nil => exact ⟨k, [some false], by simp [IsAlt], by simp [evalAltBraid]⟩
  | cons a t =>
    cases a with
    | none =>
      exact ⟨k, some false :: none :: t, by simpa [IsAlt] using hw, rfl⟩
    | some e =>
      cases e with
      | true =>
        refine ⟨k, t, isAlt_tail hw, ?_⟩
        simp only [evalAltBraid]
        group
      | false =>
        refine ⟨k - 1, some true :: t, isAlt_some_iff.mp hw, ?_⟩
        simp only [evalAltBraid]
        rw [← mul_assoc u3⁻¹ u3⁻¹, u3_inv_mul_u3_inv, zpow_sub_one]
        group

private theorem hasNormalForm_mul_s3_inv {b : ArtinBraid 3} (hb : HasNormalForm b) :
    HasNormalForm (s3⁻¹ * b) := by
  rw [s3_inv_eq, mul_assoc]
  simpa using hasNormalForm_mul_z3 (-1) (hasNormalForm_mul_s3 hb)

/-- Every element of `ArtinBraid 3` admits the normal form `Δ_3^{2k} * w` where `w` is an
alternating word in `s = Δ_3` and `{u, u⁻¹}` (`u = σ_0 σ_1`). -/
private theorem braidThree_normalForm (b : ArtinBraid 3) : HasNormalForm b := by
  let H : Subgroup (ArtinBraid 3) :=
    { carrier := {x | ∀ y, (HasNormalForm y → HasNormalForm (x * y)) ∧
        (HasNormalForm y → HasNormalForm (x⁻¹ * y))}
      mul_mem' := fun {a c} ha hc y => by
        simp only [Set.mem_ofPred_eq] at ha hc ⊢
        constructor
        · intro hy; rw [mul_assoc]; exact (ha _).1 ((hc y).1 hy)
        · intro hy; rw [mul_inv_rev, mul_assoc]; exact (hc _).2 ((ha y).2 hy)
      one_mem' := fun y => by simp
      inv_mem' := fun {a} ha y => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        exact ⟨(ha y).2, by simpa using (ha y).1⟩ }
  have hH : b ∈ H := generated_by_sigma H (fun i y => by
    fin_cases i
    · constructor
      · intro hy
        rw [sigma_zero_eq_u3_inv_mul_s3, mul_assoc]
        exact hasNormalForm_mul_u3_inv (hasNormalForm_mul_s3 hy)
      · intro hy
        rw [sigma_zero_eq_u3_inv_mul_s3, mul_inv_rev, inv_inv, mul_assoc]
        exact hasNormalForm_mul_s3_inv (hasNormalForm_mul_u3 hy)
    · constructor
      · intro hy
        rw [sigma_one_eq_s3_mul_u3_inv, mul_assoc]
        exact hasNormalForm_mul_s3 (hasNormalForm_mul_u3_inv hy)
      · intro hy
        rw [sigma_one_eq_s3_mul_u3_inv, mul_inv_rev, inv_inv, mul_assoc]
        exact hasNormalForm_mul_u3 (hasNormalForm_mul_s3_inv hy)) b
  have h1 : HasNormalForm (1 : ArtinBraid 3) := ⟨0, [], by simp [IsAlt], by simp [evalAltBraid]⟩
  simpa using (hH 1).1 h1

/-! #### Integer-cone Ping-Pong on `ℤ × ℤ` -/

private def actSL2 (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2)

private def l1Norm (v : ℤ × ℤ) : ℤ := |v.1| + |v.2|

private theorem actSL2_one (v : ℤ × ℤ) : actSL2 1 v = v := by
  simp [actSL2]

private theorem actSL2_negOne (v : ℤ × ℤ) : actSL2 sl2NegOne v = (-v.1, -v.2) := by
  simp [actSL2, sl2NegOne]

private theorem actSL2_mul (M N : Matrix.SpecialLinearGroup (Fin 2) ℤ) (v : ℤ × ℤ) :
    actSL2 (M * N) v = actSL2 M (actSL2 N v) := by
  ext <;>
    simp only [actSL2, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

private theorem actSL2_S (v : ℤ × ℤ) : actSL2 sl2S v = (v.2, -v.1) := by
  simp [actSL2, sl2S]

private theorem actSL2_U (v : ℤ × ℤ) : actSL2 sl2U v = (v.2, -v.1 + v.2) := by
  simp [actSL2, sl2U]

private theorem sl2U_inv_coe :
    ((sl2U⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, -1; 1, 0] := by
  have h : sl2U * ⟨!![1, -1; 1, 0], by decide⟩ = 1 := by
    ext r c; fin_cases r <;> fin_cases c <;> decide
  rw [inv_eq_of_mul_eq_one_right h]

private theorem actSL2_U_inv (v : ℤ × ℤ) : actSL2 sl2U⁻¹ v = (v.1 - v.2, v.1) := by
  change (((sl2U⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * v.1 +
      ((sl2U⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * v.2,
    ((sl2U⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * v.1 +
      ((sl2U⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * v.2) =
    (v.1 - v.2, v.1)
  rw [sl2U_inv_coe]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ext <;> ring

private theorem ping_S {v : ℤ × ℤ} (hv : 0 < v.1 * v.2) :
    (actSL2 sl2S v).1 * (actSL2 sl2S v).2 < 0 ∧ l1Norm (actSL2 sl2S v) = l1Norm v := by
  rw [actSL2_S]
  refine ⟨by nlinarith, ?_⟩
  simp only [l1Norm, abs_neg, add_comm]

private theorem ping_U {v : ℤ × ℤ} (hv : v.1 * v.2 < 0) :
    0 < (actSL2 sl2U v).1 * (actSL2 sl2U v).2 ∧ l1Norm v < l1Norm (actSL2 sl2U v) := by
  rw [actSL2_U]
  have hprod : 0 < v.2 * (-v.1 + v.2) := by nlinarith [sq_nonneg v.2]
  refine ⟨hprod, ?_⟩
  simp only [l1Norm]
  rcases lt_or_gt_of_ne (show v.1 ≠ 0 by intro h; rw [h, zero_mul] at hv; exact lt_irrefl 0 hv)
    with h1 | h1
  · have h2 : 0 < v.2 := by nlinarith
    rw [abs_of_neg h1, abs_of_pos h2, abs_of_pos (by linarith : 0 < -v.1 + v.2)]
    linarith
  · have h2 : v.2 < 0 := by nlinarith
    rw [abs_of_pos h1, abs_of_neg h2, abs_of_neg (by linarith : -v.1 + v.2 < 0)]
    linarith

private theorem ping_U_inv {v : ℤ × ℤ} (hv : v.1 * v.2 < 0) :
    0 < (actSL2 sl2U⁻¹ v).1 * (actSL2 sl2U⁻¹ v).2 ∧ l1Norm v < l1Norm (actSL2 sl2U⁻¹ v) := by
  rw [actSL2_U_inv]
  have hprod : 0 < (v.1 - v.2) * v.1 := by nlinarith [sq_nonneg v.1]
  refine ⟨hprod, ?_⟩
  simp only [l1Norm]
  rcases lt_or_gt_of_ne (show v.1 ≠ 0 by intro h; rw [h, zero_mul] at hv; exact lt_irrefl 0 hv)
    with h1 | h1
  · have h2 : 0 < v.2 := by nlinarith
    rw [abs_of_neg h1, abs_of_pos h2, abs_of_neg (by linarith : v.1 - v.2 < 0)]
    linarith
  · have h2 : v.2 < 0 := by nlinarith
    rw [abs_of_pos h1, abs_of_neg h2, abs_of_pos (by linarith : 0 < v.1 - v.2)]
    linarith

private def hasU : List (Option Bool) → Prop
  | [] => False
  | none :: t => hasU t
  | some _ :: _ => True

private def lastIsS : List (Option Bool) → Bool
  | [] => false
  | [none] => true
  | [some _] => false
  | _ :: b :: t => lastIsS (b :: t)

private theorem ping_pong_alt :
    ∀ (w : List (Option Bool)), IsAlt w → w ≠ [] →
      ∀ v : ℤ × ℤ,
        (if lastIsS w then 0 < v.1 * v.2 else v.1 * v.2 < 0) →
        let v' := actSL2 (braidThreeToSL2 (evalAltBraid w)) v
        (match w with
         | none :: _ => v'.1 * v'.2 < 0
         | some _ :: _ => 0 < v'.1 * v'.2
         | [] => True) ∧
        (l1Norm v ≤ l1Norm v') ∧
        (hasU w → l1Norm v < l1Norm v')
  | [], _, hne, _, _ => absurd rfl hne
  | [a], _, _, v, hv => by
    cases a with
    | none =>
      simp only [lastIsS, ↓reduceIte] at hv
      have hS : braidThreeToSL2 (evalAltBraid [none]) = sl2S := by
        simp [evalAltBraid, s3, braidThreeToSL2_garsideHalfTwist]
      rw [hS]
      have ⟨h1, h2⟩ := ping_S hv
      exact ⟨h1, le_of_eq h2.symm, fun h => False.elim h⟩
    | some e =>
      simp only [lastIsS, Bool.false_eq_true, ↓reduceIte] at hv
      cases e with
      | true =>
        have hU : braidThreeToSL2 (evalAltBraid [some true]) = sl2U := by
          rw [evalAltBraid, evalAltBraid, mul_one, u3, braidThreeToSL2_coxeter]
        rw [hU]
        have ⟨h1, h2⟩ := ping_U hv
        exact ⟨h1, le_of_lt h2, fun _ => h2⟩
      | false =>
        have hU : braidThreeToSL2 (evalAltBraid [some false]) = sl2U⁻¹ := by
          rw [evalAltBraid, evalAltBraid, mul_one, map_inv, u3, braidThreeToSL2_coxeter]
        rw [hU]
        have ⟨h1, h2⟩ := ping_U_inv hv
        exact ⟨h1, le_of_lt h2, fun _ => h2⟩
  | a :: b :: t, hw, _, v, hv => by
    have hlast : lastIsS (a :: b :: t) = lastIsS (b :: t) := by
      cases a <;> cases b <;> cases t <;> rfl
    rw [hlast] at hv
    have ih := ping_pong_alt (b :: t) (isAlt_tail hw) (List.cons_ne_nil b t) v hv
    rcases ih with ⟨hsign, hle, hlt⟩
    cases a with
    | none =>
      cases b with
      | none => simp [IsAlt] at hw
      | some e =>
        have heval : braidThreeToSL2 (evalAltBraid (none :: some e :: t)) =
            sl2S * braidThreeToSL2 (evalAltBraid (some e :: t)) := by
          conv_lhs => rw [evalAltBraid]
          rw [map_mul, s3, braidThreeToSL2_garsideHalfTwist]
        rw [heval, actSL2_mul]
        have ⟨h1, h2⟩ := ping_S hsign
        have hgt : l1Norm v < l1Norm (actSL2 (braidThreeToSL2 (evalAltBraid (some e :: t))) v) :=
          hlt trivial
        exact ⟨h1, le_of_lt (h2 ▸ hgt), fun _ => h2 ▸ hgt⟩
    | some e =>
      cases b with
      | some _ => simp [IsAlt] at hw
      | none =>
        cases e with
        | true =>
          have heval : braidThreeToSL2 (evalAltBraid (some true :: none :: t)) =
              sl2U * braidThreeToSL2 (evalAltBraid (none :: t)) := by
            conv_lhs => rw [evalAltBraid]
            rw [map_mul, u3, braidThreeToSL2_coxeter]
          rw [heval, actSL2_mul]
          have ⟨h1, h2⟩ := ping_U hsign
          exact ⟨h1, le_of_lt (lt_of_le_of_lt hle h2), fun _ => lt_of_le_of_lt hle h2⟩
        | false =>
          have heval : braidThreeToSL2 (evalAltBraid (some false :: none :: t)) =
              sl2U⁻¹ * braidThreeToSL2 (evalAltBraid (none :: t)) := by
            conv_lhs => rw [evalAltBraid]
            rw [map_mul, map_inv, u3, braidThreeToSL2_coxeter]
          rw [heval, actSL2_mul]
          have ⟨h1, h2⟩ := ping_U_inv hsign
          exact ⟨h1, le_of_lt (lt_of_le_of_lt hle h2), fun _ => lt_of_le_of_lt hle h2⟩

private theorem evalAltBraid_SL2_ne_pm_one {w : List (Option Bool)} (hw : IsAlt w) (hne : w ≠ []) :
    braidThreeToSL2 (evalAltBraid w) ≠ 1 ∧ braidThreeToSL2 (evalAltBraid w) ≠ sl2NegOne := by
  by_cases hwS : w = [none]
  · subst hwS
    have hS : braidThreeToSL2 (evalAltBraid [none]) = sl2S := by
      simp [evalAltBraid, s3, braidThreeToSL2_garsideHalfTwist]
    rw [hS]
    exact ⟨by decide, by decide⟩
  · have hhasU : hasU w := by
      cases w with
      | nil => exact absurd rfl hne
      | cons a t =>
        cases a with
        | some _ => trivial
        | none =>
          cases t with
          | nil => exact absurd rfl hwS
          | cons b t' =>
            cases b with
            | none => simp [IsAlt] at hw
            | some _ => trivial
    let v : ℤ × ℤ := if lastIsS w then (1, 1) else (1, -1)
    have hv : if lastIsS w then 0 < v.1 * v.2 else v.1 * v.2 < 0 := by
      dsimp [v]
      cases lastIsS w <;> norm_num
    have hgt : l1Norm v < l1Norm (actSL2 (braidThreeToSL2 (evalAltBraid w)) v) :=
      (ping_pong_alt w hw hne v hv).2.2 hhasU
    constructor
    · intro h1
      rw [h1, actSL2_one] at hgt
      exact lt_irrefl _ hgt
    · intro hneg
      rw [hneg, actSL2_negOne] at hgt
      have hnorm : l1Norm (-v.1, -v.2) = l1Norm v := by simp [l1Norm]
      rw [hnorm] at hgt
      exact lt_irrefl _ hgt

private theorem sl2NegOne_zpow (k : ℤ) :
    sl2NegOne ^ k = if Even k then 1 else sl2NegOne := by
  have hsq : sl2NegOne ^ 2 = 1 := by ext r c; fin_cases r <;> fin_cases c <;> decide
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    simp only [hev, ↓reduceIte]
    rw [← two_mul, zpow_mul, zpow_ofNat, hsq, one_zpow]
  · have hodd : ¬ Even (2 * m + 1) := by
      rintro ⟨r, hr⟩; omega
    simp only [hodd, ↓reduceIte]
    rw [zpow_add, zpow_mul, zpow_ofNat, hsq, one_zpow, one_mul, zpow_one]

/-- An element of `ArtinBraid 3` maps to `±I` in `SL₂(ℤ)` if and only if it is a power of `Δ_3²`. -/
theorem braidThreeToSL2_eq_pm_one_iff (b : ArtinBraid 3) :
    (braidThreeToSL2 b = 1 ∨ braidThreeToSL2 b = sl2NegOne) ↔
      b ∈ Subgroup.zpowers (garsideHalfTwist 3 ^ 2) := by
  constructor
  · intro hpm
    rcases braidThree_normalForm b with ⟨k, w, hw, rfl⟩
    have hmap : braidThreeToSL2 (z3 ^ k * evalAltBraid w) =
        sl2NegOne ^ k * braidThreeToSL2 (evalAltBraid w) := by
      rw [map_mul, map_zpow, z3, braidThreeToSL2_garsideFullTwist]
    rw [hmap, sl2NegOne_zpow] at hpm
    have hw_nil : w = [] := by
      by_contra hne
      have ⟨h1, hneg⟩ := evalAltBraid_SL2_ne_pm_one hw hne
      have hsq : sl2NegOne * sl2NegOne = 1 := by ext r c; fin_cases r <;> fin_cases c <;> decide
      split_ifs at hpm with hev
      · rw [one_mul] at hpm
        rcases hpm with h | h
        · exact h1 h
        · exact hneg h
      · rcases hpm with h | h
        · have h' := congrArg (sl2NegOne * ·) h
          rw [← mul_assoc, hsq, one_mul, mul_one] at h'
          exact hneg h'
        · have h' := congrArg (sl2NegOne * ·) h
          rw [← mul_assoc, hsq, one_mul] at h'
          exact h1 h'
    subst hw_nil
    simp only [evalAltBraid, mul_one]
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    rw [map_zpow, braidThreeToSL2_garsideFullTwist, sl2NegOne_zpow]
    split_ifs <;> simp

/-- The kernel of `braidThreeToSL2 : ArtinBraid 3 →* SL₂(ℤ)` is `⟨Δ_3⁴⟩`. -/
theorem ker_braidThreeToSL2 :
    braidThreeToSL2.ker = Subgroup.zpowers (garsideHalfTwist 3 ^ 4) := by
  ext b
  rw [MonoidHom.mem_ker, Subgroup.mem_zpowers_iff]
  constructor
  · intro hb
    have hmem : b ∈ Subgroup.zpowers (garsideHalfTwist 3 ^ 2) :=
      (braidThreeToSL2_eq_pm_one_iff b).mp (Or.inl hb)
    rcases hmem with ⟨k, rfl⟩
    rw [map_zpow, braidThreeToSL2_garsideFullTwist, sl2NegOne_zpow] at hb
    have hev : Even k := by
      by_contra hodd
      simp only [hodd, ↓reduceIte] at hb
      have hne : sl2NegOne ≠ 1 := by decide
      exact hne hb
    rcases hev with ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    have h4 : (garsideHalfTwist 3 ^ 4 : ArtinBraid 3) = (garsideHalfTwist 3 ^ 2) ^ 2 := by
      rw [← pow_mul]
    rw [h4, ← zpow_natCast, ← zpow_mul]
    congr 1
    omega
  · rintro ⟨m, rfl⟩
    rw [map_zpow, braidThreeToSL2_garsideHalfTwist_pow_four, one_zpow]

/-- **Magnus–Peluso Theorem**: the reduced Burau representation `B_3 → GL₂(ℤ[T, T⁻¹])` is
injective. -/
theorem reducedBurauRep_B3_injective : Function.Injective (reducedBurauRep 3) := by
  rw [injective_iff_map_eq_one]
  intro b hb
  have hSL : braidThreeToSL2 b = 1 := by
    apply Subtype.ext
    rw [← reducedBurauRep_B3_eval_neg_one, hb, Units.val_one, Matrix.SpecialLinearGroup.coe_one]
    rw [← RingHom.mapMatrix_apply, map_one]
  have hmem : b ∈ Subgroup.zpowers (garsideHalfTwist 3 ^ 2) :=
    (braidThreeToSL2_eq_pm_one_iff b).mp (Or.inl hSL)
  rcases hmem with ⟨k, rfl⟩
  rw [map_zpow, reducedBurauRep_three_garsideFullTwist] at hb
  have h00 := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) (LaurentPolynomial ℤ) =>
    (M : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) 0 0) hb
  rw [← map_zpow, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq, Units.val_one, Matrix.one_apply_eq] at h00
  rw [← zpow_natCast, ← zpow_mul, tUnit_zpow_val] at h00
  have hT0 : (1 : LaurentPolynomial ℤ) = LaurentPolynomial.T 0 := by simp
  rw [hT0] at h00
  have hk0 : (3 : ℤ) * k = 0 := laurent_T_injective h00
  have hk : k = 0 := by omega
  simp [hk]

/-- The center of `ArtinBraid 3` is the infinite cyclic subgroup generated by the Garside full
twist `Δ_3²`. -/
theorem center_artinBraid_three_eq_zpowers :
    Subgroup.center (ArtinBraid 3) = Subgroup.zpowers (garsideHalfTwist 3 ^ 2) := by
  apply le_antisymm
  · intro b hb
    have hcommA : braidThreeToSL2 b * sl2GenA = sl2GenA * braidThreeToSL2 b := by
      rw [← braidThreeToSL2_sigma_zero, ← map_mul, ← map_mul,
        Subgroup.mem_center_iff.mp hb (sigma ⟨0, by omega⟩)]
    have hcommB : braidThreeToSL2 b * sl2GenB = sl2GenB * braidThreeToSL2 b := by
      rw [← braidThreeToSL2_sigma_one, ← map_mul, ← map_mul,
        Subgroup.mem_center_iff.mp hb (sigma ⟨1, by omega⟩)]
    set M := braidThreeToSL2 b
    have hA00 := congrArg (fun X : Matrix.SpecialLinearGroup (Fin 2) ℤ =>
      (X : Matrix (Fin 2) (Fin 2) ℤ) 0 0) hcommA
    have hA01 := congrArg (fun X : Matrix.SpecialLinearGroup (Fin 2) ℤ =>
      (X : Matrix (Fin 2) (Fin 2) ℤ) 0 1) hcommA
    have hB00 := congrArg (fun X : Matrix.SpecialLinearGroup (Fin 2) ℤ =>
      (X : Matrix (Fin 2) (Fin 2) ℤ) 0 0) hcommB
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at hA00 hA01 hB00
    simp only [Matrix.mul_apply, Fin.sum_univ_two, sl2GenA, sl2GenB, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hA00 hA01 hB00
    have hr0 : (M : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by linarith
    have hq0 : (M : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := by linarith
    have hps : (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = (M : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by
      linarith
    have hdet : (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (M : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
        (M : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (M : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
      have := M.prop
      rw [Matrix.det_fin_two] at this
      exact this
    rw [hr0, hq0, mul_zero, sub_zero, ← hps] at hdet
    have hp : (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 ∨ (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = -1 :=
      (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet).elim
        (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    have hpm : M = 1 ∨ M = sl2NegOne := by
      rcases hp with hp1 | hpn1
      · left
        apply Subtype.ext
        refine Matrix.ext fun r c => ?_
        fin_cases r <;> fin_cases c <;> simp [hp1, ← hps, hq0, hr0]
      · right
        apply Subtype.ext
        refine Matrix.ext fun r c => ?_
        fin_cases r <;> fin_cases c <;> simp [sl2NegOne, hpn1, ← hps, hq0, hr0]
    exact (braidThreeToSL2_eq_pm_one_iff b).mp hpm
  · rw [Subgroup.zpowers_le]
    exact garsideFullTwist_mem_center 3

/-! ### Section 7: 3-strand and 4-strand half-twist and pillowcase relations -/

/-- The 3-strand Coxeter cube identity `(σ_0 σ_1)³ = Δ_3²`. -/
theorem braidThree_coxeter_cube :
    (sigma (n := 3) ⟨0, by omega⟩ * sigma ⟨1, by omega⟩) ^ 3 = garsideHalfTwist 3 ^ 2 :=
  u3_cube

/-- The 3-strand 4-half-twist / 6th-power identity `(σ_0 σ_1)⁶ = Δ_3⁴`. -/
theorem braidThree_four_half_twists :
    (sigma (n := 3) ⟨0, by omega⟩ * sigma ⟨1, by omega⟩) ^ 6 = garsideHalfTwist 3 ^ 4 := by
  calc (sigma (n := 3) ⟨0, by omega⟩ * sigma ⟨1, by omega⟩) ^ 6
      = ((sigma (n := 3) ⟨0, by omega⟩ * sigma ⟨1, by omega⟩) ^ 3) ^ 2 := by rw [← pow_mul]
    _ = (garsideHalfTwist 3 ^ 2) ^ 2 := by rw [braidThree_coxeter_cube]
    _ = garsideHalfTwist 3 ^ 4 := by rw [← pow_mul]

/-- Explicit word for the 4-strand Garside half-twist `Δ_4`. -/
theorem braidFour_halfTwist_eq :
    garsideHalfTwist 4 =
      (sigma ⟨0, by omega⟩ * sigma ⟨1, by omega⟩ * sigma ⟨2, by omega⟩) *
      (sigma ⟨0, by omega⟩ * sigma ⟨1, by omega⟩ * sigma ⟨0, by omega⟩) := by
  simp [garsideHalfTwist, sweep]

/-- The 4-strand Coxeter 4th-power identity `(σ_0 σ_1 σ_2)⁴ = Δ_4²`. -/
theorem braidFour_coxeter_pow_four :
    (sigma (n := 4) ⟨0, by omega⟩ * sigma ⟨1, by omega⟩ * sigma ⟨2, by omega⟩) ^ 4 =
      garsideHalfTwist 4 ^ 2 := by
  have h := sweep_pow_eq_garsideFullTwist 3
  have hsw : sweep 3 =
      sigma (n := 4) ⟨0, by omega⟩ * sigma ⟨1, by omega⟩ * sigma ⟨2, by omega⟩ := by
    simp [sweep]
  rw [hsw] at h
  exact h

/-- Explicit pure-braid factorization of the 4-strand full twist `Δ_4²`:
`Δ_4² = (σ_0 σ_1 σ_2² σ_1 σ_0) * (σ_1 σ_2² σ_1) * σ_2²`. -/
theorem braidFour_fullTwist_pure_factorization :
    garsideHalfTwist 4 ^ 2 =
      (sigma ⟨0, by omega⟩ * sigma ⟨1, by omega⟩ * sigma ⟨2, by omega⟩ ^ 2 *
        sigma ⟨1, by omega⟩ * sigma ⟨0, by omega⟩) *
      (sigma ⟨1, by omega⟩ * sigma ⟨2, by omega⟩ ^ 2 * sigma ⟨1, by omega⟩) *
      sigma ⟨2, by omega⟩ ^ 2 := by
  let a : ArtinBraid 4 := sigma ⟨0, by omega⟩
  let b : ArtinBraid 4 := sigma ⟨1, by omega⟩
  let c : ArtinBraid 4 := sigma ⟨2, by omega⟩
  have hΔ_left : garsideHalfTwist 4 = (b * c * b) * (a * b * c) := by
    change sweep 3 * embedSucc 3 (garsideHalfTwist 3) = (b * c * b) * (a * b * c)
    rw [sweep_mul_embedSucc 3 (garsideHalfTwist 3), garsideHalfTwist_three]
    simp [sweep, a, b, c, mul_assoc]
  have hΔ_rev : revAut 4 (garsideHalfTwist 4) = garsideHalfTwist 4 := by
    have h := garside_conj_elem 4 (garsideHalfTwist 4)
    exact (mul_right_cancel h).symm
  have hΔ_right : garsideHalfTwist 4 = (c * b * a) * (c * b * c) := by
    rw [← hΔ_rev, braidFour_halfTwist_eq]
    simp only [map_mul, revAut_sigma]
    rfl
  have hcbc : c * b * c = b * c * b :=
    (braid_adj_rel (n := 4) (i := ⟨1, by omega⟩) (j := ⟨2, by omega⟩) rfl).symm
  have hconj : (b * c * b)⁻¹ * garsideHalfTwist 4 ^ 2 * (b * c * b) =
      garsideHalfTwist 4 ^ 2 := by
    have hcomm := Subgroup.mem_center_iff.mp (garsideFullTwist_mem_center 4) (b * c * b)
    calc (b * c * b)⁻¹ * garsideHalfTwist 4 ^ 2 * (b * c * b)
        = (b * c * b)⁻¹ * (garsideHalfTwist 4 ^ 2 * (b * c * b)) := mul_assoc _ _ _
      _ = (b * c * b)⁻¹ * ((b * c * b) * garsideHalfTwist 4 ^ 2) := by rw [← hcomm]
      _ = garsideHalfTwist 4 ^ 2 := inv_mul_cancel_left _ _
  have hsq : garsideHalfTwist 4 ^ 2 =
      ((b * c * b) * (a * b * c)) * ((c * b * a) * (b * c * b)) := by
    rw [sq]
    exact (congrArg₂ (· * ·) hΔ_left hΔ_right).trans (by rw [hcbc])
  have h1 : garsideHalfTwist 4 ^ 2 =
      (a * b * c ^ 2 * b * a) * (b * c * b) ^ 2 := by
    rw [← hconj, hsq]
    simp only [sq]
    group
  have h2 : (b * c * b) ^ 2 = (b * c ^ 2 * b) * c ^ 2 := by
    calc (b * c * b) ^ 2 = (b * c * b) * (c * b * c) := by rw [sq, hcbc]
      _ = b * c * (b * c * b) * c := by group
      _ = b * c * (c * b * c) * c := by rw [← hcbc]
      _ = (b * c ^ 2 * b) * c ^ 2 := by simp only [sq]; group
  rw [h1, h2]
  change (a * b * c ^ 2 * b * a) * ((b * c ^ 2 * b) * c ^ 2) =
    (a * b * c ^ 2 * b * a) * (b * c ^ 2 * b) * c ^ 2
  group

/-- The pillowcase / hyperelliptic quotient homomorphism `B_4 →* B_3` sending
`σ_0 ↦ σ_0`, `σ_1 ↦ σ_1`, `σ_2 ↦ σ_0` (identifying opposite half-twists on the 4-punctured
sphere `T² / ι`). -/
def braidFourToThree : ArtinBraid 4 →* ArtinBraid 3 :=
  lift (fun i => if i.val = 1 then sigma ⟨1, by omega⟩ else sigma ⟨0, by omega⟩)
    (fun i j hij => by
      have hi : i.val = 0 := by have := j.isLt; omega
      have hj : j.val = 2 := by have := j.isLt; omega
      simp [hi, hj])
    (fun i j hij => by
      have hj := j.isLt
      have hcases : (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 2) := by omega
      rcases hcases with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · simp only [hi, hj, ↓reduceIte, zero_ne_one]
        exact braid_adj_rel (n := 3) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) rfl
      · simp only [hi, hj, ↓reduceIte, show (2 : ℕ) ≠ 1 by decide]
        exact (braid_adj_rel (n := 3) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) rfl).symm)

theorem braidFourToThree_surjective : Function.Surjective braidFourToThree := by
  intro b
  suffices h : b ∈ braidFourToThree.range from h
  exact generated_by_sigma braidFourToThree.range (fun i => by
    fin_cases i
    · exact ⟨sigma ⟨0, by omega⟩, by simp [braidFourToThree]⟩
    · exact ⟨sigma ⟨1, by omega⟩, by simp [braidFourToThree]⟩) b

/-- Under the pillowcase quotient `B_4 → B_3`, the 4-strand half-twist `Δ_4` maps to the
3-strand full twist `Δ_3²`. -/
theorem braidFourToThree_garsideHalfTwist :
    braidFourToThree (garsideHalfTwist 4) = garsideHalfTwist 3 ^ 2 := by
  rw [braidFour_halfTwist_eq, garsideHalfTwist_three]
  simp only [map_mul, braidFourToThree, lift_sigma, ↓reduceIte,
    show (0 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 1 by decide]
  rw [sq]

/-- Opposite half-twists `σ_0` and `σ_2` become equal under `braidFourToThree : B_4 →* B_3`. -/
theorem braidFourToThree_opposite_halfTwists :
    sigma (n := 4) ⟨0, by omega⟩ * (sigma ⟨2, by omega⟩)⁻¹ ∈ braidFourToThree.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_inv]
  simp [braidFourToThree]

end ExoticS4.ArtinBraidBurau
