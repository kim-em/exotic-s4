/-
Paper X, Lemma 12.6: injectivity of the insertion of shifted identities.
-/
module

public import Mathlib

/-!
# Injectivity of the insertion map in Lemma 12.6 (X l.7912-7945)

Lemma 12.6 of paper X (X l.7912-7945) eliminates the nonvacuum horizontal classes in the proof of
Theorem 12.2. After filtering by the tensor filtration and deleting the slots that carry shifted
identities, its proof reduces to a combinatorial statement (X l.7926-7945). For a fixed remaining
word, the positions with nonzero block label are indexed by a finite set `J`, and `c j` counts the
deleted slots at position `j`. The terms are copies `e_c` of one coefficient complex, indexed by
`c : J →₀ ℕ`, and up to a common sign the insertion acts by
`e_c ↦ Σ_j (c_j + 1) e_{c + e_j}` (X l.7936-7939), since there are `c_j + 1` places to insert at
position `j`. The proof claims this is injective in characteristic zero when `J` is nonempty, and
that the insertion is zero when every position has label zero (X l.7940-7945).

This file proves the combinatorial statement. The copies of the coefficient complex form the
module `(J →₀ ℕ) →₀ M` of finitely supported families, where `M` is the coefficient module, and
`insertion R J M` is the map above. Only the absence of additive torsion in `M` is needed
(`HasUniqueDiv M`), which holds for every vector space over a field of characteristic zero.

**Proof.** This is the paper's argument (X l.7940-7943). Choose a position `j₀`. Among the nonzero
components of a nonzero family choose one, at `c`, with maximal count `c j₀`. The component of the
image at `c + e_{j₀}` is `(c j₀ + 1) • f c`, since any other contribution would come from a
component with larger count at `j₀`. It is nonzero because `M` has no additive torsion.

**Results.**
* `insertion` : the map `e_c ↦ Σ_j (c_j + 1) e_{c + e_j}` on `(J →₀ ℕ) →₀ M`.
* `insertion_single` : its value on the copy of `m` indexed by `c`.
* `insertion_apply_add_single_of_le` : the leading-term computation.
* `insertion_injective` : injectivity for nonempty `J` and torsion-free `M`.
* `insertion_injective_of_charZero` : the same over a field of characteristic zero.
* `insertion_basis_injective` : the version in the paper's terms, with the basis
  `e_c = Finsupp.single c 1` of the free `K`-module on `J →₀ ℕ`.
* `insertion_of_isEmpty` : the insertion vanishes when `J` is empty (the vacuum case).
-/

@[expose] public section

namespace ExoticS4.InsertionInjective

open Finsupp

variable (R : Type*) [Semiring R] (J : Type*) [Fintype J]
  (M : Type*) [AddCommGroup M] [Module R M]

/-- The insertion map of Lemma 12.6 (X l.7936-7939): the copy of `m` indexed by `c` is sent to
`Σ_j (c_j + 1) • m` placed at the indices `c + e_j`. -/
noncomputable def insertion : ((J →₀ ℕ) →₀ M) →ₗ[R] ((J →₀ ℕ) →₀ M) :=
  Finsupp.lsum ℕ fun c => ∑ j, (c j + 1) • Finsupp.lsingle (c + single j 1)

variable {R J M}

@[simp]
theorem insertion_single (c : J →₀ ℕ) (m : M) :
    insertion R J M (single c m) = ∑ j, single (c + single j 1) ((c j + 1) • m) := by
  simp [insertion, Finsupp.smul_single]

/-- The insertion vanishes when there are no positions, as for the length-zero vacuum
(X l.7943-7944). -/
theorem insertion_of_isEmpty [IsEmpty J] : insertion R J M = 0 := by
  ext c m : 2
  simp

/-- The leading-term computation (X l.7940-7943): if `c` has maximal count at `j₀` among the
indices where `f` is nonzero, the image of `f` at `c + e_{j₀}` is `(c j₀ + 1) • f c`. -/
theorem insertion_apply_add_single_of_le (f : (J →₀ ℕ) →₀ M) (c : J →₀ ℕ) (j₀ : J)
    (hmax : ∀ c' ∈ f.support, c' j₀ ≤ c j₀) :
    insertion R J M f (c + single j₀ 1) = (c j₀ + 1) • f c := by
  classical
  have key : ∀ c' j, c' + single j 1 = c + single j₀ 1 → (c' ∈ f.support) →
      c' = c ∧ j = j₀ := by
    intro c' j h hc'
    by_cases hj : j = j₀
    · subst hj
      exact ⟨add_right_cancel h, rfl⟩
    · have h₁ := congr($h j₀)
      simp [hj] at h₁
      have := hmax c' hc'
      omega
  conv_lhs => rw [← f.sum_single]
  rw [map_finsuppSum, Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single c]
  · rw [insertion_single, Finset.sum_apply', Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj
      rw [single_apply, ite_eq_right_iff]
      intro h
      have h₁ := congr($h j)
      simp [Ne.symm hj] at h₁
    · simp
  · intro c' hc' hne
    rw [insertion_single, Finset.sum_apply']
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [single_apply, ite_eq_right_iff]
    exact fun h => absurd (key c' j h.symm hc').1 hne
  · intro hc
    simp [Finsupp.notMem_support_iff.mp hc]

/-- **Lemma 12.6, combinatorial core** (X l.7936-7943). For a nonempty finite set of positions and
a coefficient module without additive torsion, the insertion `e_c ↦ Σ_j (c_j + 1) e_{c + e_j}` is
injective. -/
theorem insertion_injective [Nonempty J] [HasUniqueDiv M] :
    Function.Injective (insertion R J M) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hne
  obtain ⟨j₀⟩ := ‹Nonempty J›
  obtain ⟨c, hc, hmax⟩ :=
    f.support.exists_max_image (fun c => c j₀) (Finsupp.support_nonempty_iff.mpr (by exact hne))
  have h := insertion_apply_add_single_of_le (R := R) f c j₀ hmax
  rw [hf, Finsupp.coe_zero, Pi.zero_apply] at h
  exact Finsupp.mem_support_iff.mp hc
    (nsmul_right_injective (Nat.succ_ne_zero _) (h.symm.trans (smul_zero _).symm))

/-- **Lemma 12.6, combinatorial core, in characteristic zero.** Over a field of characteristic
zero the insertion on families of vectors is injective for nonempty `J`. -/
theorem insertion_injective_of_charZero (K : Type*) [Field K] [CharZero K] (V : Type*)
    [AddCommGroup V] [Module K V] [Nonempty J] :
    Function.Injective (insertion K J V) :=
  haveI := HasUniqueDiv.of_isTorsionFree K V
  insertion_injective

/-- **Lemma 12.6, in the paper's terms** (X l.7936-7943). On the free `K`-module with basis
`e_c = single c 1`, `c : J →₀ ℕ`, over a field of characteristic zero, the linear map determined by
`e_c ↦ Σ_j (c_j + 1) e_{c + e_j}` is injective when `J` is nonempty. -/
theorem insertion_basis_injective (K : Type*) [Field K] [CharZero K] [Nonempty J] :
    (∀ c : J →₀ ℕ, insertion K J K (single c 1) =
      ∑ j, ((c j + 1 : ℕ) : K) • single (c + single j 1) 1) ∧
      Function.Injective (insertion K J K) := by
  refine ⟨fun c => ?_, insertion_injective_of_charZero K K⟩
  simp [Finsupp.smul_single, nsmul_eq_mul]

end ExoticS4.InsertionInjective
