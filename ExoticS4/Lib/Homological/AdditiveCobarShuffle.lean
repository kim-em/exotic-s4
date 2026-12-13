/-
Shuffle-product compatibility `cobarAntisymMap_wedgeProd` intertwining the exterior wedge
product with the signed cobar shuffle product (Paper X Thm. 8.5(1), l.5454).
-/
module

public import ExoticS4.Lib.Homological.AdditiveCobarComplex
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Shuffle Compatibility for the `𝔾_a^n` Cobar Antisymmetrization Map

Continuing `ExoticS4.Lib.Homological.AdditiveCobarComplex`: proves `cobarAntisymMap_wedgeProd`,
intertwining `wedgeProd` with `cobarShuffle`.
-/

@[expose] public noncomputable section

namespace ExoticS4.PolynomialKoszulExterior

open scoped TensorProduct DirectSum

section CobarAntisym

variable {k : Type*} [CommRing k] {n : ℕ}

/-- Integral cancellation of a sign-weighted sum over `Equiv.Perm α` invariant under a
transposition `Equiv.swap u v` (`u ≠ v`), valid in any characteristic. -/
theorem sum_perm_sign_eq_zero_of_swap_inv {α M : Type*} [Fintype α] [DecidableEq α]
    [AddCommGroup M] {u v : α} (huv : u ≠ v) (F : Equiv.Perm α → M)
    (hinv : ∀ σ : Equiv.Perm α, F (Equiv.swap u v * σ) = F σ) :
    ∑ σ : Equiv.Perm α, (Equiv.Perm.sign σ : ℤ) • F σ = 0 := by
  let A : Finset (Equiv.Perm α) := Finset.univ.filter fun σ => Equiv.Perm.sign σ = 1
  let B : Finset (Equiv.Perm α) := Finset.univ.filter fun σ => Equiv.Perm.sign σ = -1
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_filter]
    intro σ _ h1 h2
    rw [h1] at h2
    exact absurd h2 (by decide)
  have huniv : (Finset.univ : Finset (Equiv.Perm α)) = A ∪ B := by
    ext σ
    simp only [A, B, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact Int.units_eq_one_or (Equiv.Perm.sign σ)
  have hsumA : ∑ σ ∈ A, (Equiv.Perm.sign σ : ℤ) • F σ = ∑ σ ∈ A, F σ := by
    refine Finset.sum_congr rfl fun σ hσ => ?_
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rw [hσ, Units.val_one, one_smul]
  have hsumB : ∑ σ ∈ B, (Equiv.Perm.sign σ : ℤ) • F σ = -(∑ σ ∈ A, F σ) := by
    rw [← Finset.sum_neg_distrib]
    symm
    refine Finset.sum_bij (fun σ _ => Equiv.swap u v * σ) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [map_mul, Equiv.Perm.sign_swap huv, hσ, mul_one]
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel h
    · intro σ hσ
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      refine ⟨Equiv.swap u v * σ, ?_, by rw [← mul_assoc, Equiv.swap_mul_self, one_mul]⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [map_mul, Equiv.Perm.sign_swap huv, hσ, neg_mul_neg, one_mul]
    · intro σ hσ
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      rw [map_mul, Equiv.Perm.sign_swap huv, hσ, mul_one, Units.val_neg, Units.val_one,
        neg_one_smul, hinv σ]
  rw [huniv, Finset.sum_union hdisj, hsumA, hsumB, add_neg_cancel]

/-- Concatenate two functions on `Fin p` and `Fin q` into a function on `Fin (p + q)`. -/
private def finConcat {α : Type*} {p q : ℕ} (f : Fin p → α) (g : Fin q → α) : Fin (p + q) → α :=
  Fin.addCases f g

/-- Block-diagonal product of permutations in `Perm (Fin p) × Perm (Fin q) → Perm (Fin (p + q))`. -/
private def sumPerm {p q : ℕ} (σ₁ : Equiv.Perm (Fin p)) (σ₂ : Equiv.Perm (Fin q)) :
    Equiv.Perm (Fin (p + q)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ₁ σ₂).trans finSumFinEquiv)

private theorem sumPerm_castAdd {p q : ℕ} (σ₁ : Equiv.Perm (Fin p)) (σ₂ : Equiv.Perm (Fin q))
    (i : Fin p) :
    sumPerm σ₁ σ₂ (Fin.castAdd q i) = Fin.castAdd q (σ₁ i) := by
  simp [sumPerm, finSumFinEquiv_symm_apply_castAdd]

private theorem sumPerm_natAdd {p q : ℕ} (σ₁ : Equiv.Perm (Fin p)) (σ₂ : Equiv.Perm (Fin q))
    (j : Fin q) :
    sumPerm σ₁ σ₂ (Fin.natAdd p j) = Fin.natAdd p (σ₂ j) := by
  simp [sumPerm, finSumFinEquiv_symm_apply_natAdd]

private theorem sign_sumPerm {p q : ℕ} (σ₁ : Equiv.Perm (Fin p)) (σ₂ : Equiv.Perm (Fin q)) :
    Equiv.Perm.sign (sumPerm σ₁ σ₂) = Equiv.Perm.sign σ₁ * Equiv.Perm.sign σ₂ := by
  unfold sumPerm
  change Equiv.Perm.sign (Equiv.permCongr finSumFinEquiv (Equiv.Perm.sumCongr σ₁ σ₂)) = _
  rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

private theorem cobarCup_cobarPermMonomial {p q : ℕ} (f : Fin p → Fin n) (g : Fin q → Fin n) :
    cobarCup k n p q (cobarPermMonomial k f) (cobarPermMonomial k g) =
      cobarPermMonomial k (finConcat f g) := by
  simp only [cobarCup, LinearMap.coe_mk, AddHom.coe_mk, cobarPermMonomial, map_prod,
    MvPolynomial.rename_X]
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [finConcat]
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp [finConcat]

/-- Two strictly monotone maps `Fin m → Fin N` with the same image are equal. -/
private theorem strictMono_eq_of_same_image {m N : ℕ} (f g : Fin m → Fin N)
    (hf : StrictMono f) (hg : StrictMono g)
    (hfg : ∀ a, ∃ b, f a = g b) (hgf : ∀ a, ∃ b, g a = f b) : f = g := by
  have hs : (Finset.univ.image f) = (Finset.univ.image g) := by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha⟩ => by obtain ⟨b, hb⟩ := hfg a; exact ⟨b, hb.symm.trans ha⟩,
      fun ⟨a, ha⟩ => by obtain ⟨b, hb⟩ := hgf a; exact ⟨b, hb.symm.trans ha⟩⟩
  have hcard : (Finset.univ.image f).card = m := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_fin]
  have hef : f = (Finset.univ.image f).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard
      (fun a => Finset.mem_image_of_mem f (Finset.mem_univ a)) hf
  have heg : g = (Finset.univ.image f).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard
      (fun a => by rw [hs]; exact Finset.mem_image_of_mem g (Finset.mem_univ a)) hg
  exact hef.trans heg.symm

/-- Unique factorization of every permutation in `Perm (Fin (p + q))` as
`sumPerm σ₁ σ₂ * τ⁻¹` with `τ` a `(p, q)`-shuffle. -/
private theorem sum_shuffle_prod_perm {M : Type*} [AddCommGroup M] (p q : ℕ)
    (F : Equiv.Perm (Fin (p + q)) → M) :
    letI : DecidablePred (IsShuffle p q) := Classical.decPred _
    ∑ τ ∈ Finset.univ.filter (IsShuffle p q),
      ∑ σ₁ : Equiv.Perm (Fin p), ∑ σ₂ : Equiv.Perm (Fin q),
        F (sumPerm σ₁ σ₂ * τ⁻¹) =
      ∑ π : Equiv.Perm (Fin (p + q)), F π := by
  classical
  -- Bijection between `{(τ, σ₁, σ₂) | IsShuffle p q τ}` and `Perm (Fin (p + q))`
  let S := (Finset.univ.filter (IsShuffle p q)) ×ˢ
    ((Finset.univ : Finset (Equiv.Perm (Fin p))) ×ˢ
      (Finset.univ : Finset (Equiv.Perm (Fin q))))
  have hLHS : ∑ τ ∈ Finset.univ.filter (IsShuffle p q),
      ∑ σ₁ : Equiv.Perm (Fin p), ∑ σ₂ : Equiv.Perm (Fin q),
        F (sumPerm σ₁ σ₂ * τ⁻¹) =
      ∑ x ∈ S, F (sumPerm x.snd.fst x.snd.snd * x.fst⁻¹) := by
    simp only [S, Finset.sum_product]
  rw [hLHS]
  refine Finset.sum_bij (fun x _ => sumPerm x.snd.fst x.snd.snd * x.fst⁻¹) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro ⟨τ₁, σ₁, ρ₁⟩ hx₁ ⟨τ₂, σ₂, ρ₂⟩ hx₂ heq
    simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      at hx₁ hx₂
    -- First show `τ₁` and `τ₂` have the same image on `castAdd q` and `natAdd p`
    have hinv : τ₁ * (sumPerm σ₁ ρ₁)⁻¹ = τ₂ * (sumPerm σ₂ ρ₂)⁻¹ := by
      have := congrArg Inv.inv heq
      simpa [mul_inv_rev] using this
    have himg_l : ∀ i : Fin p, ∃ i' : Fin p, τ₁ (Fin.castAdd q i) = τ₂ (Fin.castAdd q i') := by
      intro i
      have h1 := Equiv.Perm.congr_fun hinv (Fin.castAdd q (σ₁ i))
      simp only [Equiv.Perm.mul_apply] at h1
      have hs1 : (sumPerm σ₁ ρ₁)⁻¹ (Fin.castAdd q (σ₁ i)) = Fin.castAdd q i := by
        rw [Equiv.Perm.inv_eq_iff_eq, sumPerm_castAdd]
      have hs2 : (sumPerm σ₂ ρ₂)⁻¹ (Fin.castAdd q (σ₁ i)) = Fin.castAdd q (σ₂⁻¹ (σ₁ i)) := by
        rw [Equiv.Perm.inv_eq_iff_eq, sumPerm_castAdd]; simp
      rw [hs1, hs2] at h1
      exact ⟨σ₂⁻¹ (σ₁ i), h1⟩
    have himg_r : ∀ j : Fin q, ∃ j' : Fin q, τ₁ (Fin.natAdd p j) = τ₂ (Fin.natAdd p j') := by
      intro j
      have h1 := Equiv.Perm.congr_fun hinv (Fin.natAdd p (ρ₁ j))
      simp only [Equiv.Perm.mul_apply] at h1
      have hs1 : (sumPerm σ₁ ρ₁)⁻¹ (Fin.natAdd p (ρ₁ j)) = Fin.natAdd p j := by
        rw [Equiv.Perm.inv_eq_iff_eq, sumPerm_natAdd]
      have hs2 : (sumPerm σ₂ ρ₂)⁻¹ (Fin.natAdd p (ρ₁ j)) = Fin.natAdd p (ρ₂⁻¹ (ρ₁ j)) := by
        rw [Equiv.Perm.inv_eq_iff_eq, sumPerm_natAdd]; simp
      rw [hs1, hs2] at h1
      exact ⟨ρ₂⁻¹ (ρ₁ j), h1⟩
    have himg_l' : ∀ i : Fin p, ∃ i' : Fin p, τ₂ (Fin.castAdd q i) = τ₁ (Fin.castAdd q i') := by
      intro i
      have h1 := Equiv.Perm.congr_fun hinv.symm (Fin.castAdd q (σ₂ i))
      simp only [Equiv.Perm.mul_apply] at h1
      have hs2 : (sumPerm σ₂ ρ₂)⁻¹ (Fin.castAdd q (σ₂ i)) = Fin.castAdd q i := by
        rw [Equiv.Perm.inv_eq_iff_eq, sumPerm_castAdd]
      have hs1 : (sumPerm σ₁ ρ₁)⁻¹ (Fin.castAdd q (σ₂ i)) = Fin.castAdd q (σ₁⁻¹ (σ₂ i)) := by
        rw [Equiv.Perm.inv_eq_iff_eq, sumPerm_castAdd]; simp
      rw [hs1, hs2] at h1
      exact ⟨σ₁⁻¹ (σ₂ i), h1⟩
    have himg_r' : ∀ j : Fin q, ∃ j' : Fin q, τ₂ (Fin.natAdd p j) = τ₁ (Fin.natAdd p j') := by
      intro j
      have h1 := Equiv.Perm.congr_fun hinv.symm (Fin.natAdd p (ρ₂ j))
      simp only [Equiv.Perm.mul_apply] at h1
      have hs2 : (sumPerm σ₂ ρ₂)⁻¹ (Fin.natAdd p (ρ₂ j)) = Fin.natAdd p j := by
        rw [Equiv.Perm.inv_eq_iff_eq, sumPerm_natAdd]
      have hs1 : (sumPerm σ₁ ρ₁)⁻¹ (Fin.natAdd p (ρ₂ j)) = Fin.natAdd p (ρ₁⁻¹ (ρ₂ j)) := by
        rw [Equiv.Perm.inv_eq_iff_eq, sumPerm_natAdd]; simp
      rw [hs1, hs2] at h1
      exact ⟨ρ₁⁻¹ (ρ₂ j), h1⟩
    have hτ_l := strictMono_eq_of_same_image
      (fun i => τ₁ (Fin.castAdd q i)) (fun i => τ₂ (Fin.castAdd q i))
      hx₁.1 hx₂.1 himg_l himg_l'
    have hτ_r := strictMono_eq_of_same_image
      (fun j => τ₁ (Fin.natAdd p j)) (fun j => τ₂ (Fin.natAdd p j))
      hx₁.2 hx₂.2 himg_r himg_r'
    have hτ : τ₁ = τ₂ := Equiv.Perm.ext fun x =>
      Fin.addCases (fun i => congrFun hτ_l i) (fun j => congrFun hτ_r j) x
    subst hτ
    have hsp : sumPerm σ₁ ρ₁ = sumPerm σ₂ ρ₂ := mul_right_cancel heq
    have hσ : σ₁ = σ₂ := Equiv.Perm.ext fun i => by
      have h1 := Equiv.Perm.congr_fun hsp (Fin.castAdd q i)
      rw [sumPerm_castAdd, sumPerm_castAdd] at h1
      exact Fin.castAdd_injective _ _ h1
    have hρ : ρ₁ = ρ₂ := Equiv.Perm.ext fun j => by
      have h1 := Equiv.Perm.congr_fun hsp (Fin.natAdd p j)
      rw [sumPerm_natAdd, sumPerm_natAdd] at h1
      exact Fin.natAdd_injective _ _ h1
    exact Prod.ext rfl (Prod.ext hσ hρ)
  · intro π _
    let A : Finset (Fin (p + q)) := Finset.univ.image fun i : Fin p => π⁻¹ (Fin.castAdd q i)
    let B : Finset (Fin (p + q)) := Finset.univ.image fun j : Fin q => π⁻¹ (Fin.natAdd p j)
    have hA_card : A.card = p := by
      dsimp only [A]
      rw [Finset.card_image_of_injective _
        (fun i₁ i₂ h => Fin.castAdd_injective p q (π⁻¹.injective h)), Finset.card_fin]
    have hB_card : B.card = q := by
      dsimp only [B]
      rw [Finset.card_image_of_injective _
        (fun j₁ j₂ h => Fin.natAdd_injective q p (π⁻¹.injective h)), Finset.card_fin]
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      simp only [A, B, Finset.mem_image, Finset.mem_univ, true_and] at hxA hxB
      rcases hxA with ⟨i, rfl⟩
      rcases hxB with ⟨j, hj⟩
      have := π⁻¹.injective hj
      have hval := congrArg Fin.val this
      simp at hval
      omega
    let eA : Fin p ↪o Fin (p + q) := A.orderEmbOfFin hA_card
    let eB : Fin q ↪o Fin (p + q) := B.orderEmbOfFin hB_card
    let τFun : Fin (p + q) → Fin (p + q) := Fin.addCases eA eB
    have hτInj : Function.Injective τFun := by
      intro x y hxy
      refine Fin.addCases (motive := fun x => τFun x = τFun y → x = y)
        (fun i => Fin.addCases (motive := fun y => τFun (Fin.castAdd q i) = τFun y → _)
          (fun i' h => by
            simp only [τFun, Fin.addCases_left] at h
            exact congrArg (Fin.castAdd q) (eA.injective h))
          (fun j' h => by
            simp only [τFun, Fin.addCases_left, Fin.addCases_right] at h
            have h1 : eA i ∈ A := Finset.orderEmbOfFin_mem A hA_card i
            have h2 : eB j' ∈ B := Finset.orderEmbOfFin_mem B hB_card j'
            exact absurd (h ▸ h1) (Finset.disjoint_right.mp hAB_disj h2)) y)
        (fun j => Fin.addCases (motive := fun y => τFun (Fin.natAdd p j) = τFun y → _)
          (fun i' h => by
            simp only [τFun, Fin.addCases_left, Fin.addCases_right] at h
            have h1 : eA i' ∈ A := Finset.orderEmbOfFin_mem A hA_card i'
            have h2 : eB j ∈ B := Finset.orderEmbOfFin_mem B hB_card j
            exact absurd (h.symm ▸ h1) (Finset.disjoint_right.mp hAB_disj h2))
          (fun j' h => by
            simp only [τFun, Fin.addCases_right] at h
            exact congrArg (Fin.natAdd p) (eB.injective h)) y) x hxy
    let τ : Equiv.Perm (Fin (p + q)) :=
      Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτInj)
    have hτ_left : ∀ i : Fin p, τ (Fin.castAdd q i) = eA i := fun i => by
      simp [τ, τFun]
    have hτ_right : ∀ j : Fin q, τ (Fin.natAdd p j) = eB j := fun j => by
      simp [τ, τFun]
    have hτ_shuf : IsShuffle p q τ := by
      constructor
      · intro i j hij
        rw [hτ_left, hτ_left]
        exact eA.lt_iff_lt.mpr hij
      · intro i j hij
        rw [hτ_right, hτ_right]
        exact eB.lt_iff_lt.mpr hij
    have hπτ_l : ∀ i : Fin p, (π (τ (Fin.castAdd q i))).val < p := by
      intro i
      have hmem : τ (Fin.castAdd q i) ∈ A := by
        rw [hτ_left]; exact Finset.orderEmbOfFin_mem A hA_card i
      simp only [A, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨i', hi'⟩
      rw [← hi']
      simp
    have hπτ_r : ∀ j : Fin q, p ≤ (π (τ (Fin.natAdd p j))).val := by
      intro j
      have hmem : τ (Fin.natAdd p j) ∈ B := by
        rw [hτ_right]; exact Finset.orderEmbOfFin_mem B hB_card j
      simp only [B, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨j', hj'⟩
      rw [← hj']
      simp
    let σ₁Fun : Fin p → Fin p := fun i => ⟨(π (τ (Fin.castAdd q i))).val, hπτ_l i⟩
    let σ₂Fun : Fin q → Fin q := fun j => ⟨(π (τ (Fin.natAdd p j))).val - p, by
      have := (π (τ (Fin.natAdd p j))).isLt; have := hπτ_r j; omega⟩
    have hσ₁Inj : Function.Injective σ₁Fun := by
      intro i₁ i₂ h
      have hv : (σ₁Fun i₁).val = (σ₁Fun i₂).val := congrArg Fin.val h
      dsimp [σ₁Fun] at hv
      exact Fin.castAdd_injective _ _ (τ.injective (π.injective (Fin.ext hv)))
    have hσ₂Inj : Function.Injective σ₂Fun := by
      intro j₁ j₂ h
      have hv := congrArg Fin.val h
      dsimp [σ₂Fun] at hv
      have h1 := hπτ_r j₁; have h2 := hπτ_r j₂
      have heq : (π (τ (Fin.natAdd p j₁))).val = (π (τ (Fin.natAdd p j₂))).val := by omega
      exact Fin.natAdd_injective _ _ (τ.injective (π.injective (Fin.ext heq)))
    let σ₁ : Equiv.Perm (Fin p) :=
      Equiv.ofBijective σ₁Fun (Finite.injective_iff_bijective.mp hσ₁Inj)
    let σ₂ : Equiv.Perm (Fin q) :=
      Equiv.ofBijective σ₂Fun (Finite.injective_iff_bijective.mp hσ₂Inj)
    refine ⟨(τ, σ₁, σ₂), ?_, ?_⟩
    · simp [S, hτ_shuf]
    · apply Equiv.Perm.ext
      intro x
      have hx : ∀ y : Fin (p + q), sumPerm σ₁ σ₂ y = π (τ y) := by
        intro y
        refine Fin.addCases (fun i => ?_) (fun j => ?_) y
        · rw [sumPerm_castAdd]
          exact Fin.ext rfl
        · rw [sumPerm_natAdd]
          apply Fin.ext
          have := hπτ_r j
          simp [σ₂, σ₂Fun]
          omega
      have := hx (τ⁻¹ x)
      simpa using this
  · intro _ _; rfl

/-- Explicit formula for `v.orderEmbOfFin` when `v = insert i u` with `i ∉ u`, placing `i` at
index `k0 = posIn i u`. -/
private theorem orderEmbOfFin_insert_eq {N M : ℕ} {u v : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ u) (hv : v = insert i u) (hu : u.card = N) (hM : M = N + 1)
    (hcard : v.card = M) (k0 : Fin M) (hk0 : k0.val = posIn i u) :
    (fun z : Fin M =>
      if hz : z.val < k0.val then
        u.orderEmbOfFin hu ⟨z.val, lt_of_lt_of_le hz (Nat.le_of_lt_succ (hM ▸ k0.isLt))⟩
      else if hz' : z.val = k0.val then i
      else u.orderEmbOfFin hu ⟨z.val - 1, by have := z.isLt; omega⟩) =
      (v.orderEmbOfFin hcard : Fin M → Fin n) := by
  let eU := u.orderEmbOfFin hu
  have heIns_lt_i : ∀ (y : Fin N), y.val < k0.val ↔ eU y < i := by
    intro y
    have hcard_lt : (u.filter (· < i)).card = k0.val := hk0.symm
    have himg : (Finset.univ.filter (fun z : Fin N => eU z < i)).card = k0.val := by
      rw [← hcard_lt]
      refine Finset.card_bij (fun z _ => eU z) ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact ⟨Finset.orderEmbOfFin_mem _ hu z, hz⟩
      · intro z₁ _ z₂ _ h; exact eU.injective h
      · intro x hx
        simp only [Finset.mem_filter] at hx
        have hx_ran : x ∈ Set.range eU := by
          rw [Finset.range_orderEmbOfFin]; exact hx.1
        rcases hx_ran with ⟨z, rfl⟩
        exact ⟨z, by simp [hx.2], rfl⟩
    constructor
    · intro hlt
      by_contra hge
      push Not at hge
      have hsub : Finset.univ.filter (fun z : Fin N => eU z < i) ⊆
          Finset.univ.filter (fun z : Fin N => z.val < y.val) := by
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact eU.lt_iff_lt.mp (lt_of_lt_of_le hz hge)
      have hle := Finset.card_le_card hsub
      have hcard_y : (Finset.univ.filter (fun z : Fin N => z.val < y.val)).card = y.val := by
        have : (Finset.univ.filter (fun z : Fin N => z.val < y.val)) =
            (Finset.range y.val).attach.map
              ⟨fun a => ⟨a.val, lt_trans (Finset.mem_range.mp a.property) y.isLt⟩,
                fun a b h => Subtype.ext (congrArg Fin.val h)⟩ := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun h => ⟨z.val, h, Fin.ext rfl⟩, fun ⟨a, ha, heq⟩ => by cases heq; exact ha⟩
        rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]
      rw [himg, hcard_y] at hle
      omega
    · intro hlt
      by_contra hge
      push Not at hge
      have hsub : Finset.univ.filter (fun z : Fin N => z.val ≤ y.val) ⊆
          Finset.univ.filter (fun z : Fin N => eU z < i) := by
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact lt_of_le_of_lt (eU.le_iff_le.mpr hz) hlt
      have hle := Finset.card_le_card hsub
      have hcard_y : (Finset.univ.filter (fun z : Fin N => z.val ≤ y.val)).card =
          y.val + 1 := by
        have : (Finset.univ.filter (fun z : Fin N => z.val ≤ y.val)) =
            (Finset.range (y.val + 1)).attach.map
              ⟨fun a => ⟨a.val, by have := Finset.mem_range.mp a.property; omega⟩,
                fun a b h => Subtype.ext (congrArg Fin.val h)⟩ := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun h => ⟨z.val, by omega, Fin.ext rfl⟩,
            fun ⟨a, ha, heq⟩ => by
              have hval : a = z.val := congrArg Fin.val heq
              omega⟩
        rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]
      rw [himg, hcard_y] at hle
      omega
  have hmono : StrictMono (fun z : Fin M =>
      if hz : z.val < k0.val then eU ⟨z.val, by omega⟩
      else if hz' : z.val = k0.val then i
      else eU ⟨z.val - 1, by omega⟩) := by
    intro a b hab
    have hab' : a.val < b.val := hab
    dsimp only
    by_cases ha1 : a.val < k0.val
    · simp only [ha1, ↓reduceDIte]
      by_cases hb1 : b.val < k0.val
      · simp only [hb1, ↓reduceDIte]
        exact eU.strictMono hab'
      · by_cases hb2 : b.val = k0.val
        · simp only [hb2, ↓reduceDIte, lt_irrefl]
          exact (heIns_lt_i ⟨a.val, by omega⟩).mp ha1
        · simp only [hb1, hb2, ↓reduceDIte]
          exact eU.strictMono (by change a.val < b.val - 1; omega)
    · by_cases ha2 : a.val = k0.val
      · have hb1 : ¬ (b.val < k0.val) := by omega
        have hb2 : ¬ (b.val = k0.val) := by omega
        simp only [ha2, hb1, hb2, ↓reduceDIte, lt_irrefl]
        have hge : ¬ (b.val - 1 < k0.val) := by omega
        have hnot_lt := mt (heIns_lt_i ⟨b.val - 1, by omega⟩).mpr hge
        push Not at hnot_lt
        exact lt_of_le_of_ne hnot_lt
          (fun h => hi (h ▸ Finset.orderEmbOfFin_mem _ hu _))
      · have hb1 : ¬ (b.val < k0.val) := by omega
        have hb2 : ¬ (b.val = k0.val) := by omega
        simp only [ha1, ha2, hb1, hb2, ↓reduceDIte]
        exact eU.strictMono (by change a.val - 1 < b.val - 1; omega)
  refine Finset.orderEmbOfFin_unique hcard (fun z => ?_) hmono
  have hsub : u ⊆ v := by rw [hv]; exact Finset.subset_insert i u
  split_ifs
  · exact hsub (Finset.orderEmbOfFin_mem _ hu _)
  · rw [hv]; exact Finset.mem_insert_self _ _
  · exact hsub (Finset.orderEmbOfFin_mem _ hu _)

/-- Auxiliary merge permutation sorting `finConcat (s.orderEmbOfFin) (t.orderEmbOfFin)` into
`(s ∪ t).orderEmbOfFin`, whose sign equals `(-1)^(invCount s t)`. -/
private theorem exists_mergePerm_sign {p q : ℕ} (s : FinSubset n p) (t : FinSubset n q)
    (hdisj : Disjoint s.val t.val) :
    ∃ ρ : Equiv.Perm (Fin (p + q)),
      (∀ x : Fin (p + q),
        finConcat (s.val.orderEmbOfFin s.property) (t.val.orderEmbOfFin t.property) x =
          (s.val ∪ t.val).orderEmbOfFin
            (by rw [Finset.card_union_of_disjoint hdisj, s.property, t.property]) (ρ x)) ∧
      (Equiv.Perm.sign ρ : ℤ) = (-1 : ℤ) ^ invCount s.val t.val := by
  induction p with
  | zero =>
    have hs : s.val = ∅ := Finset.card_eq_zero.mp s.property
    refine ⟨1, fun x => ?_, ?_⟩
    · refine Fin.addCases (fun i => i.elim0) (fun j => ?_) x
      simp only [finConcat, Fin.addCases_right, Equiv.Perm.coe_one, id_eq]
      have hun : s.val ∪ t.val = t.val := by rw [hs, Finset.empty_union]
      have hcard : (s.val ∪ t.val).card = 0 + q := by
        rw [Finset.card_union_of_disjoint hdisj, s.property, t.property]
      let e2 : Fin (0 + q) ↪o Fin n :=
        (Fin.castOrderIso (zero_add q)).toOrderEmbedding.trans (t.val.orderEmbOfFin t.property)
      have heq : (e2 : Fin (0 + q) → Fin n) = (s.val ∪ t.val).orderEmbOfFin hcard :=
        Finset.orderEmbOfFin_unique hcard
          (fun a => by rw [hun]; exact Finset.orderEmbOfFin_mem t.val t.property _) e2.strictMono
      have hval := congrFun heq (Fin.natAdd 0 j)
      simpa [e2, Fin.castOrderIso] using hval
    · simp [hs]
  | succ m ih =>
    have hs_ne : s.val.Nonempty := Finset.card_pos.mp (by rw [s.property]; omega)
    let i := s.val.min' hs_ne
    have hi_mem : i ∈ s.val := Finset.min'_mem s.val hs_ne
    let s' : FinSubset n m := eraseSub s hi_mem
    have hi_not_s' : i ∉ s'.val := Finset.notMem_erase i s.val
    have hdisj' : Disjoint s'.val t.val :=
      Finset.disjoint_of_subset_left (Finset.erase_subset i s.val) hdisj
    have hi_not_t : i ∉ t.val := Finset.disjoint_left.mp hdisj hi_mem
    have hi_lt_s' : ∀ x ∈ s'.val, i < x := fun x hx => by
      change x ∈ s.val.erase i at hx
      rw [Finset.mem_erase] at hx
      exact lt_of_le_of_ne (Finset.min'_le s.val x hx.2) (Ne.symm hx.1)
    obtain ⟨ρ', hρ'_eq, hρ'_sign⟩ := ih s' hdisj'
    have hk0_lt : posIn i t.val < m + 1 + q := by
      have : posIn i t.val ≤ t.val.card := Finset.card_filter_le _ _
      rw [t.property] at this; omega
    let k0 : Fin (m + 1 + q) := ⟨posIn i t.val, hk0_lt⟩
    let eShift : Fin (1 + (m + q)) ≃ Fin (m + 1 + q) := finCongr (by omega)
    let succPerm : Equiv.Perm (Fin (1 + (m + q))) := sumPerm (1 : Equiv.Perm (Fin 1)) ρ'
    let ρ : Equiv.Perm (Fin (m + 1 + q)) :=
      (Fin.cycleRange k0)⁻¹ * (Equiv.permCongr eShift succPerm)
    have hsign_succ : Equiv.Perm.sign succPerm = Equiv.Perm.sign ρ' := by
      rw [sign_sumPerm, Equiv.Perm.sign_one, one_mul]
    have hsign_ρ : (Equiv.Perm.sign ρ : ℤ) = (-1 : ℤ) ^ invCount s.val t.val := by
      rw [map_mul, map_inv, Fin.sign_cycleRange, Equiv.Perm.sign_permCongr, hsign_succ]
      have hinv_s : invCount s.val t.val = posIn i t.val + invCount s'.val t.val := by
        have hs_eq : s.val = ({i} : Finset (Fin n)) ∪ s'.val := by
          rw [Finset.singleton_union]
          exact (Finset.insert_erase hi_mem).symm
        have hd_is : Disjoint ({i} : Finset (Fin n)) s'.val :=
          Finset.disjoint_singleton_left.mpr hi_not_s'
        rw [hs_eq, invCount_union_left hd_is, invCount_singleton_left]
      rw [hinv_s, pow_add]
      simp only [Units.val_mul, Int.units_inv_eq_self, Units.val_pow_eq_pow_val,
        Units.val_neg, Units.val_one, hρ'_sign, k0]
    refine ⟨ρ, ?_, hsign_ρ⟩
    have hcard_st : (s.val ∪ t.val).card = m + 1 + q := by
      rw [Finset.card_union_of_disjoint hdisj, s.property, t.property]
    have hcard_s't : (s'.val ∪ t.val).card = m + q := by
      rw [Finset.card_union_of_disjoint hdisj', s'.property, t.property]
    let eST := (s.val ∪ t.val).orderEmbOfFin hcard_st
    let eS'T := (s'.val ∪ t.val).orderEmbOfFin hcard_s't
    have hi_not_s't : i ∉ s'.val ∪ t.val := by
      simp [hi_not_s', hi_not_t]
    have hst_eq : s.val ∪ t.val = insert i (s'.val ∪ t.val) := by
      rw [← Finset.insert_union]
      change s.val ∪ t.val = insert i (s.val.erase i) ∪ t.val
      rw [Finset.insert_erase hi_mem]
    have hpos_st : posIn i (s'.val ∪ t.val) = posIn i t.val := by
      unfold posIn
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hlt⟩
        · exact absurd (lt_trans (hi_lt_s' x hx) hlt) (lt_irrefl _)
        · exact ⟨hx, hlt⟩
      · rintro ⟨hx, hlt⟩
        exact ⟨Or.inr hx, hlt⟩
    let eInsFun : Fin (m + 1 + q) → Fin n := fun z =>
      if hz : z.val < k0.val then eS'T ⟨z.val, by omega⟩
      else if hz' : z.val = k0.val then i
      else eS'T ⟨z.val - 1, by omega⟩
    have heST_eq : eInsFun = (eST : Fin (m + 1 + q) → Fin n) :=
      orderEmbOfFin_insert_eq hi_not_s't hst_eq hcard_s't (by omega) hcard_st k0 hpos_st.symm
    have hs_emb0 : s.val.orderEmbOfFin s.property 0 = i :=
      Finset.orderEmbOfFin_zero s.property (by omega)
    have hs_emb_succ : ∀ r : Fin m,
        s.val.orderEmbOfFin s.property r.succ = s'.val.orderEmbOfFin s'.property r := by
      intro r
      let fS : Fin (m + 1) → Fin n := Fin.cons i (s'.val.orderEmbOfFin s'.property)
      have hfS_mono : StrictMono fS := by
        intro a b hab
        refine Fin.cases (motive := fun a => a < b → fS a < fS b)
          (fun hb => by
            refine Fin.cases (fun h => absurd h (lt_irrefl _)) (fun b' _ => ?_) b hb
            simp only [fS, Fin.cons_zero, Fin.cons_succ]
            exact hi_lt_s' _ (Finset.orderEmbOfFin_mem s'.val s'.property b'))
          (fun a' hab => by
            refine Fin.cases (fun h => absurd h (Fin.not_lt_zero _)) (fun b' h => ?_) b hab
            simp only [fS, Fin.cons_succ]
            exact (s'.val.orderEmbOfFin s'.property).strictMono (Fin.succ_lt_succ_iff.mp h)) a hab
      have hfS_eq : fS = (s.val.orderEmbOfFin s.property : Fin (m + 1) → Fin n) := by
        refine Finset.orderEmbOfFin_unique s.property (fun a => ?_) hfS_mono
        refine Fin.cases ?_ (fun a' => ?_) a
        · simp [fS, hi_mem]
        · simp only [fS, Fin.cons_succ]
          exact Finset.mem_of_mem_erase (Finset.orderEmbOfFin_mem s'.val s'.property a')
      have := congrFun hfS_eq r.succ
      simpa [fS] using this.symm
    intro x
    have hρ_apply : ∀ y : Fin (m + 1 + q),
        ρ y = (Fin.cycleRange k0)⁻¹ (eShift (succPerm (eShift.symm y))) := fun _ => rfl
    change finConcat _ _ x = eST (ρ x)
    rw [← heST_eq]
    have hcyc0 : (Fin.cycleRange k0)⁻¹ 0 = k0 := by
      rw [Equiv.Perm.inv_eq_iff_eq, Fin.cycleRange_self]
    have hcyc_natAdd : ∀ z : Fin (m + q),
        ((Fin.cycleRange k0)⁻¹ (eShift (Fin.natAdd 1 z))).val =
          if z.val < k0.val then z.val else z.val + 1 := by
      intro z
      have hval_e : (eShift (Fin.natAdd 1 z)).val = z.val + 1 := by
        simp [eShift]; omega
      by_cases hzk : z.val < k0.val
      · have hlt : (⟨z.val, by omega⟩ : Fin (m + 1 + q)) < k0 := hzk
        have h1 : Fin.cycleRange k0 ⟨z.val, by omega⟩ = eShift (Fin.natAdd 1 z) := by
          rw [Fin.cycleRange_of_lt hlt]
          apply Fin.ext
          rw [hval_e, Fin.val_add]
          have : NeZero (m + 1 + q) := ⟨by omega⟩
          rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m + 1 + q),
            Nat.mod_eq_of_lt (by omega : z.val + 1 < m + 1 + q)]
        have h2 : (Fin.cycleRange k0)⁻¹ (eShift (Fin.natAdd 1 z)) = ⟨z.val, by omega⟩ := by
          rw [Equiv.Perm.inv_eq_iff_eq]; exact h1.symm
        rw [h2]
        simp [hzk]
      · have hgt : k0 < eShift (Fin.natAdd 1 z) := by
          change k0.val < (eShift (Fin.natAdd 1 z)).val
          rw [hval_e]; omega
        have h1 : Fin.cycleRange k0 (eShift (Fin.natAdd 1 z)) = eShift (Fin.natAdd 1 z) :=
          Fin.cycleRange_of_gt hgt
        have h2 : (Fin.cycleRange k0)⁻¹ (eShift (Fin.natAdd 1 z)) = eShift (Fin.natAdd 1 z) := by
          rw [Equiv.Perm.inv_eq_iff_eq]; exact h1.symm
        rw [h2, hval_e]
        simp [hzk]
    have hstep : ∀ y : Fin (m + q),
        eInsFun ((Fin.cycleRange k0)⁻¹ (eShift (Fin.natAdd 1 y))) = eS'T y := by
      intro y
      have hval := hcyc_natAdd y
      by_cases hyk : y.val < k0.val
      · have hval' : ((Fin.cycleRange k0)⁻¹ (eShift (Fin.natAdd 1 y))).val = y.val := by
          simpa [hyk] using hval
        have hlt' : ((Fin.cycleRange k0)⁻¹ (eShift (Fin.natAdd 1 y))).val < k0.val := by omega
        unfold eInsFun
        simp only [hlt', ↓reduceDIte]
        congr 1
        exact Fin.ext hval'
      · have hval' : ((Fin.cycleRange k0)⁻¹ (eShift (Fin.natAdd 1 y))).val = y.val + 1 := by
          simpa [hyk] using hval
        have h1 : ¬ (((Fin.cycleRange k0)⁻¹ (eShift (Fin.natAdd 1 y))).val < k0.val) := by omega
        have h2 : ¬ (((Fin.cycleRange k0)⁻¹ (eShift (Fin.natAdd 1 y))).val = k0.val) := by omega
        unfold eInsFun
        simp only [h1, h2, ↓reduceDIte]
        congr 1
        refine Fin.ext ?_
        change ((Fin.cycleRange k0)⁻¹ (eShift (Fin.natAdd 1 y))).val - 1 = y.val
        omega
    refine Fin.addCases (fun a => ?_) (fun b => ?_) x
    · refine Fin.cases ?_ (fun a' => ?_) a
      · have he0 : eShift.symm (Fin.castAdd q (0 : Fin (m + 1))) = Fin.castAdd (m + q) 0 := by
          apply Fin.ext; simp [eShift]
        have hs0 : succPerm (Fin.castAdd (m + q) 0) = Fin.castAdd (m + q) 0 := by
          simp [succPerm, sumPerm_castAdd]
        have he0' : eShift (Fin.castAdd (m + q) 0) = 0 := by apply Fin.ext; simp [eShift]
        simp only [finConcat, Fin.addCases_left, hs_emb0, hρ_apply, he0, hs0, he0', hcyc0,
          eInsFun, lt_irrefl, ↓reduceDIte]
      · have he1 : eShift.symm (Fin.castAdd q a'.succ) = Fin.natAdd 1 (Fin.castAdd q a') := by
          apply Fin.ext; simp [eShift]; omega
        have hs1 : succPerm (Fin.natAdd 1 (Fin.castAdd q a')) =
            Fin.natAdd 1 (ρ' (Fin.castAdd q a')) := by
          simp [succPerm, sumPerm_natAdd]
        rw [hρ_apply, he1, hs1, hstep (ρ' (Fin.castAdd q a'))]
        have hih := hρ'_eq (Fin.castAdd q a')
        simp only [finConcat, Fin.addCases_left] at hih ⊢
        rw [hs_emb_succ a', hih]
    · have he1 : eShift.symm (Fin.natAdd (m + 1) b) = Fin.natAdd 1 (Fin.natAdd m b) := by
        apply Fin.ext; simp [eShift]; omega
      have hs1 : succPerm (Fin.natAdd 1 (Fin.natAdd m b)) =
          Fin.natAdd 1 (ρ' (Fin.natAdd m b)) := by
        simp [succPerm, sumPerm_natAdd]
      rw [hρ_apply, he1, hs1, hstep (ρ' (Fin.natAdd m b))]
      have hih := hρ'_eq (Fin.natAdd m b)
      simp only [finConcat, Fin.addCases_right] at hih ⊢
      exact hih

/-- **Shuffle-product compatibility (Paper X Thm 8.5(1))**: the antisymmetrization map intertwines
the exterior wedge product with the signed cobar shuffle product integrally over any commutative
ring `k`. -/
theorem cobarAntisymMap_wedgeProd (k : Type*) [CommRing k] (n p q : ℕ)
    (a : ExtTerm k n p) (b : ExtTerm k n q) :
    cobarAntisymMap k n (p + q) (wedgeProd k n p q a b) =
      cobarShuffle k n p q (cobarAntisymMap k n p a) (cobarAntisymMap k n q b) := by
  have hbasis : ∀ (s : FinSubset n p) (t : FinSubset n q),
      cobarAntisymMap k n (p + q) (wedgeProd k n p q (extSingle s 1) (extSingle t 1)) =
        cobarShuffle k n p q (cobarAntisymBasis k s) (cobarAntisymBasis k t) := by
    intro s t
    let _ : DecidablePred (IsShuffle p q) := Classical.decPred _
    have hRHS : cobarShuffle k n p q (cobarAntisymBasis k s) (cobarAntisymBasis k t) =
        ∑ π : Equiv.Perm (Fin (p + q)),
          (Equiv.Perm.sign π : ℤ) •
            cobarPermMonomial k (fun r =>
              finConcat (s.val.orderEmbOfFin s.property)
                (t.val.orderEmbOfFin t.property) (π r)) := by
      change ∑ τ ∈ Finset.univ.filter (IsShuffle p q),
        (Equiv.Perm.sign τ : ℤ) • cobarPermAct k τ
          (cobarCup k n p q (cobarAntisymBasis k s) (cobarAntisymBasis k t)) = _
      simp only [cobarAntisymBasis, map_sum, LinearMap.sum_apply, map_zsmul, LinearMap.smul_apply,
        Finset.smul_sum, smul_smul]
      rw [← sum_shuffle_prod_perm p q (fun π => (Equiv.Perm.sign π : ℤ) •
        cobarPermMonomial k (fun r =>
          finConcat (s.val.orderEmbOfFin s.property) (t.val.orderEmbOfFin t.property) (π r)))]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ₁ _ => Finset.sum_congr rfl fun σ₂ _ => ?_
      rw [cobarCup_cobarPermMonomial, cobarPermAct_cobarPermMonomial]
      have hsign : (Equiv.Perm.sign τ : ℤ) * ((Equiv.Perm.sign σ₂ : ℤ) * (Equiv.Perm.sign σ₁ : ℤ)) =
          (Equiv.Perm.sign (sumPerm σ₁ σ₂ * τ⁻¹) : ℤ) := by
        rw [map_mul, map_inv, sign_sumPerm]
        simp only [Units.val_mul, Int.units_inv_eq_self]
        ring
      rw [hsign]
      congr 1
      unfold cobarPermMonomial
      refine Finset.prod_congr rfl fun r _ => ?_
      congr 1
      refine Prod.ext rfl ?_
      change finConcat (fun i => s.val.orderEmbOfFin s.property (σ₁ i))
        (fun j => t.val.orderEmbOfFin t.property (σ₂ j)) (τ⁻¹ r) =
        finConcat (s.val.orderEmbOfFin s.property) (t.val.orderEmbOfFin t.property)
          (sumPerm σ₁ σ₂ (τ⁻¹ r))
      refine Fin.addCases (fun i => ?_) (fun j => ?_) (τ⁻¹ r)
      · rw [sumPerm_castAdd]; simp [finConcat]
      · rw [sumPerm_natAdd]; simp [finConcat]
    rw [hRHS, wedgeProd_single_single]
    by_cases hdisj : Disjoint s.val t.val
    · simp only [hdisj, ↓reduceDIte, mul_one, map_zsmul, cobarAntisymMap_single, one_smul]
      obtain ⟨ρ, hρ_eq, hρ_sign⟩ := exists_mergePerm_sign s t hdisj
      unfold cobarAntisymBasis
      rw [Finset.smul_sum]
      symm
      refine Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ fun π => ?_
      simp only [Equiv.coe_mulLeft, smul_smul, map_mul, Units.val_mul, hρ_sign]
      rw [mul_comm ((-1 : ℤ) ^ invCount s.val t.val), mul_assoc]
      have hsq : (-1 : ℤ) ^ invCount s.val t.val * (-1 : ℤ) ^ invCount s.val t.val = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, show (-1 : ℤ) ^ 2 = 1 by decide, one_pow]
      rw [mul_comm (Equiv.Perm.sign π : ℤ), ← mul_assoc, hsq, one_mul]
      congr 1
      unfold cobarPermMonomial
      refine Finset.prod_congr rfl fun r _ => ?_
      congr 1
      exact Prod.ext rfl (hρ_eq (π r))
    · simp only [hdisj, ↓reduceDIte, map_zero]
      rw [Finset.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨x, hxs, hxt⟩
      have hx1 : x ∈ Set.range (s.val.orderEmbOfFin s.property) := by
        rw [Finset.range_orderEmbOfFin]; exact hxs
      have hx2 : x ∈ Set.range (t.val.orderEmbOfFin t.property) := by
        rw [Finset.range_orderEmbOfFin]; exact hxt
      rcases hx1 with ⟨i₀, hi₀⟩
      rcases hx2 with ⟨j₀, hj₀⟩
      let u : Fin (p + q) := Fin.castAdd q i₀
      let v : Fin (p + q) := Fin.natAdd p j₀
      have huv : u ≠ v := by
        intro h; have := congrArg Fin.val h; simp [u, v] at this; omega
      symm
      refine sum_perm_sign_eq_zero_of_swap_inv huv _ fun π => ?_
      unfold cobarPermMonomial
      refine Finset.prod_congr rfl fun r _ => ?_
      congr 1
      refine Prod.ext rfl ?_
      change finConcat (s.val.orderEmbOfFin s.property) (t.val.orderEmbOfFin t.property)
        (Equiv.swap u v (π r)) =
        finConcat (s.val.orderEmbOfFin s.property) (t.val.orderEmbOfFin t.property) (π r)
      by_cases h1 : π r = u
      · rw [h1, Equiv.swap_apply_left]; simp [u, v, finConcat, hi₀, hj₀]
      · by_cases h2 : π r = v
        · rw [h2, Equiv.swap_apply_right]; simp [u, v, finConcat, hi₀, hj₀]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have ha : a = ∑ s : FinSubset n p, a s • extSingle s (1 : k) := by
    funext u; simp [extSingle, Finset.sum_apply, Pi.single_apply]
  have hb : b = ∑ t : FinSubset n q, b t • extSingle t (1 : k) := by
    funext u; simp [extSingle, Finset.sum_apply, Pi.single_apply]
  rw [ha, hb]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, cobarAntisymMap_single,
    one_smul]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hbasis s t]


end CobarAntisym

end ExoticS4.PolynomialKoszulExterior
