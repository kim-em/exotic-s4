module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Algebra.Module.ZMod
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Individual projective images from opposite root groups

For the individual surjection in X l.1537–1552, it suffices to realize the
transvections in both directions on a basis over the prime field. The argument
uses only the transvection identities and elementary generation of `SL₂`.
-/

@[expose] public section

namespace ExoticS4.Characters

open Matrix Module
open scoped MatrixGroups

variable {p : ℕ} {F : Type*} [Field F] [Module (ZMod p) F]

/-- A root subgroup is recovered from its basis parameters by addition and inversion
(X l.1546–1551, an elementary sufficient criterion). -/
theorem transvection_mem_of_additive_basis {ι : Type*} (basis : Basis ι (ZMod p) F)
    (H : Subgroup SL(2, F)) {i j : Fin 2} (hij : i ≠ j)
    (h : ∀ k, SpecialLinearGroup.transvection hij (basis k) ∈ H) (x : F) :
    SpecialLinearGroup.transvection hij x ∈ H := by
  let parameters : AddSubgroup F :=
    { carrier := {c | SpecialLinearGroup.transvection hij c ∈ H}
      zero_mem' := by simp
      add_mem' := fun ha hb ↦ by
        simpa only [Set.mem_ofPred_eq, SpecialLinearGroup.transvection_add] using H.mul_mem ha hb
      neg_mem' := fun ha ↦ by
        simpa only [Set.mem_ofPred_eq, SpecialLinearGroup.transvection_inv] using H.inv_mem ha }
  have hspan : Submodule.span (ZMod p) (Set.range basis) ≤
      AddSubgroup.toZModSubmodule p parameters :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr h)
  rw [basis.span_eq] at hspan
  exact hspan (Submodule.mem_top (R := ZMod p) (x := x))

/-- A subgroup containing both opposite root subgroups on a prime-field basis is
all of `SL₂` (X l.1546–1551, with the basis hypothesis in place of classification). -/
theorem eq_top_of_opposite_root_basis {ι : Type*} (basis : Basis ι (ZMod p) F)
    (H : Subgroup SL(2, F))
    (hupper : ∀ k, SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (basis k) ∈ H)
    (hlower : ∀ k, SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (basis k) ∈ H) :
    H = ⊤ := by
  apply le_antisymm le_top
  intro g _
  refine SL2.transvection_induction (· ∈ H) ?_ (fun _ _ ↦ H.mul_mem) g
  intro i j hij c
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact transvection_mem_of_additive_basis basis H _ hupper c
  · exact transvection_mem_of_additive_basis basis H _ hlower c
  · exact (hij rfl).elim

/-- The quotient by the scalar centre used for the prescriptions of X l.1546–1552. -/
def projectiveQuotient (F : Type*) [Field F] : SL(2, F) →* PSL(2, F) :=
  QuotientGroup.mk' (Subgroup.center SL(2, F))

/-- The individual projective surjection of X l.1546–1552 follows if words in the
representation realize the upper and lower transvections on an additive basis.
The certificates are equalities in the projective quotient, so either sign of
a determinant-one lift is allowed. -/
theorem surjective_projective_of_root_words {Γ ι : Type*} [Group Γ]
    (basis : Basis ι (ZMod p) F) (ρ : Γ →* SL(2, F))
    (hupper : ∀ k, ∃ w, projectiveQuotient F (ρ w) =
      projectiveQuotient F
        (SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (basis k)))
    (hlower : ∀ k, ∃ w, projectiveQuotient F (ρ w) =
      projectiveQuotient F
        (SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (basis k))) :
    Function.Surjective ((projectiveQuotient F).comp ρ) := by
  let H := ((projectiveQuotient F).comp ρ).range.comap (projectiveQuotient F)
  have hH := eq_top_of_opposite_root_basis basis H hupper hlower
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(2, F)) q
  have hg : g ∈ H := by rw [hH]; trivial
  exact hg

/-- In the form of the individual image assertion in X l.1546–1552, every
determinant-one matrix is the value of a word up to sign. -/
theorem exists_eq_or_neg_of_projective_surjective {E Γ : Type*} [Field E] [Group Γ]
    (ρ : Γ →* SL(2, E)) (h : Function.Surjective ((projectiveQuotient E).comp ρ))
    (g : SL(2, E)) : ∃ w, ρ w = g ∨ ρ w = -g := by
  obtain ⟨w, hw⟩ := h (projectiveQuotient E g)
  obtain ⟨z, hz, hwz⟩ := (QuotientGroup.mk'_eq_mk' (Subgroup.center SL(2, E))).mp hw
  rcases SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hz with rfl | rfl
  · exact ⟨w, Or.inl (by simpa using hwz)⟩
  · exact ⟨w, Or.inr (by simpa [mul_neg_one] using congrArg Neg.neg hwz)⟩

end ExoticS4.Characters
