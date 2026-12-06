module

public import ExoticS4.Paper.Characters.ProjectiveFixedPoints
public import ExoticS4.Paper.Characters.ProjectiveFrames
public import ExoticS4.Paper.Characters.ProjectiveNormalizer
public import ExoticS4.Paper.Characters.ProjectiveSemilinearTrace
public import ExoticS4.Paper.Characters.ProjectiveSylowLines

/-!
# Automorphisms of the finite projective special linear group

An abstract automorphism acts on the Sylow subgroups in the defining
characteristic and hence on the projective line. Once three points are
normalized, this permutation is a field automorphism. Faithfulness of
the projective action gives the projective semilinear formula.
-/

public noncomputable section

open Matrix Projectivization
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace ExoticS4.Characters

open ProjectiveNormalizer ProjectiveSylowLines

variable {F : Type*} [Field F]

local notation "Line" => ℙ F (Fin 2 → F)

private theorem eq_mapProjective_of_chart (τ : Equiv.Perm Line) (σ : F ≃+* F)
    (hi : τ (infinity F) = infinity F) (ha : ∀ x : F, τ (affinePoint x) = affinePoint (σ x))
    (P : Line) : τ P = σ.toRingHom.mapProjective P := by
  by_cases h : P = infinity F
  · rw [h, hi, infinity, ProjectiveLine.infinity, RingHom.mapProjective_mk]
    apply (Projectivization.mk_eq_mk_iff' _ _ _ _ _).2
    refine ⟨1, ?_⟩
    rw [one_smul]
    ext i
    fin_cases i <;> simp
  · obtain ⟨x, rfl⟩ := exists_affinePoint h
    rw [ha x]
    change mk F ![σ x, 1] _ = σ.toRingHom.mapProjective (mk F ![x, 1] _)
    rw [RingHom.mapProjective_mk]
    apply (Projectivization.mk_eq_mk_iff' _ _ _ _ _).2
    refine ⟨1, ?_⟩
    rw [one_smul]
    ext i
    fin_cases i <;> simp

/-- Every automorphism of the finite group `PSL₂(F)` is induced in the
projective action by an invertible linear matrix and a field automorphism. -/
theorem exists_projective_semilinear [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (φ : PSL(2, F) ≃* PSL(2, F)) :
    ∃ (c : PGL(2, F)) (σ : F ≃+* F), ∀ g,
      ProjectiveSpecialLinearGroup.toPGL (φ g) =
        c * ProjGenLinGroup.map σ.toRingHom (ProjectiveSpecialLinearGroup.toPGL g) * c⁻¹ := by
  obtain ⟨τ, hτ⟩ := exists_equivariant_projectivePermutation p φ
  obtain ⟨C, h₀, h₁, hInf, hnorm⟩ := exists_normalizing_frame τ
    (fun g => ⟨φ g, hτ g⟩)
  let ν := τ.trans (MulAction.toPerm C)
  have hi : ν (infinity F) = infinity F := hInf
  obtain ⟨σ, hσ⟩ := exists_fieldEquiv ν hi h₀ h₁ hnorm
  have hn := eq_mapProjective_of_chart ν σ hi hσ
  refine ⟨(ProjGenLinGroup.mk C)⁻¹, σ, ?_⟩
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨g', hg'⟩ := QuotientGroup.mk_surjective (φ (QuotientGroup.mk g))
  have hact (P : Line) : ν ((g : PSL(2, F)) • P) =
      (conjugateSL C g' : PSL(2, F)) • ν P := by
    change C • τ ((g : PSL(2, F)) • P) = (conjugateSL C g' : PSL(2, F)) • (C • τ P)
    rw [hτ, ← hg', conjugateSL_smul_point]
  have hmat : (conjugateSL C g' : PSL(2, F)) =
      (SpecialLinearGroup.map σ.toRingHom g : PSL(2, F)) := by
    apply eq_of_smul_eq_smul (α := Line)
    intro Q
    obtain ⟨P, rfl⟩ := ν.surjective Q
    rw [← hact]
    rw [hn, hn, ProjectiveLine.mapProjective_smul]
    rfl
  have he := congrArg (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := F)) hmat
  change ProjGenLinGroup.mk (SpecialLinearGroup.toGL (conjugateSL C g')) =
    ProjGenLinGroup.mk (SpecialLinearGroup.toGL (SpecialLinearGroup.map σ.toRingHom g)) at he
  have hGL : SpecialLinearGroup.toGL (SpecialLinearGroup.map σ.toRingHom g) =
      GeneralLinearGroup.map σ.toRingHom (SpecialLinearGroup.toGL g) := Units.ext rfl
  rw [conjugateSL_toGL, map_mul, map_mul, map_inv, hGL] at he
  change ProjectiveSpecialLinearGroup.toPGL (φ (QuotientGroup.mk g)) = _
  rw [← hg', ProjectiveSpecialLinearGroup.toPGL_mk, ProjectiveSpecialLinearGroup.toPGL_mk,
    ProjGenLinGroup.map_mk, ← he]
  simp [mul_assoc]

/-- On squared traces of determinant-one lifts, an automorphism of finite
`PSL₂(F)` acts by one power of Frobenius (X l.1553–1555). -/
theorem aut_PSL2_sq_trace [Fintype F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (φ : PSL(2, F) ≃* PSL(2, F)) :
    ∃ e : ℕ, ∀ g g' : SL(2, F),
      φ (QuotientGroup.mk g) = QuotientGroup.mk g' →
        g'.val.trace ^ 2 = (g.val.trace ^ 2) ^ p ^ e := by
  obtain ⟨c, σ, h⟩ := exists_projective_semilinear p φ
  exact aut_PSL2_sq_trace_of_semilinear p φ c σ h

end ExoticS4.Characters
