module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Matrix.Trace
import ExoticS4.Paper.Characters.ProjectiveNormalizer

/-!
# Squared traces under projective semilinear conjugacy

The determinant-one representatives in X l.1553–1555 are determined only up to
a scalar whose square is one. Conjugation preserves the trace, so the field
automorphism alone acts on the squared trace.
-/

public section

namespace ExoticS4.Characters

open Matrix
open scoped MatrixGroups

variable {F : Type*} [Field F]

/-- A projective semilinear conjugacy acts on the squared trace of any
determinant-one lift by its scalar map (X l.1553–1555). -/
theorem sq_trace_of_projective_semilinear (σ : F →+* F) (C : GL (Fin 2) F)
    {g g' : SpecialLinearGroup (Fin 2) F}
    (h : SpecialLinearGroup.toPGL g' = ProjGenLinGroup.mk C *
      ProjGenLinGroup.map σ (SpecialLinearGroup.toPGL g) * (ProjGenLinGroup.mk C)⁻¹) :
    g'.val.trace ^ 2 = σ (g.val.trace ^ 2) := by
  let A := SpecialLinearGroup.map σ g
  let B := C * SpecialLinearGroup.toGL A * C⁻¹
  have hB : ProjGenLinGroup.mk B = ProjGenLinGroup.mk (SpecialLinearGroup.toGL g') := by
    apply Eq.trans _ h.symm
    simp only [B, map_mul, map_inv, SpecialLinearGroup.toPGL, MonoidHom.comp_apply,
      ProjGenLinGroup.map_mk]
    have hmap : SpecialLinearGroup.toGL A = GeneralLinearGroup.map σ (SpecialLinearGroup.toGL g) :=
      Units.ext rfl
    rw [hmap]
  obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp hB
  have hscalar : (u : F) • B.val = g'.val := by
    ext i j
    simpa [GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, mul_comm] using
      congrArg (fun X : GL (Fin 2) F => X.val i j) hu
  have hdet : B.val.det = 1 := by
    change (GeneralLinearGroup.det B : F) = 1
    simp [B]
  have husq : (u : F) ^ 2 = 1 := by
    simpa [Matrix.det_smul, hdet] using congrArg Matrix.det hscalar
  have htr : B.val.trace = σ g.val.trace := by
    exact (Matrix.trace_units_conj C A.val).trans (AddMonoidHom.map_trace σ g.val).symm
  rw [← hscalar, Matrix.trace_smul, smul_eq_mul, mul_pow, husq, one_mul, htr, map_pow]

/-- Over a finite field the same Frobenius exponent works for every pair of
determinant-one lifts of an automorphism induced by projective semilinear conjugacy
(X l.1553–1555). -/
theorem aut_PSL2_sq_trace_of_semilinear [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (φ : PSL(2, F) ≃* PSL(2, F)) (c : PGL(2, F)) (σ : F ≃+* F)
    (h : ∀ x, ProjectiveSpecialLinearGroup.toPGL (φ x) =
      c * ProjGenLinGroup.map σ.toRingHom (ProjectiveSpecialLinearGroup.toPGL x) * c⁻¹) :
    ∃ e : ℕ, ∀ g g' : SpecialLinearGroup (Fin 2) F,
      φ (QuotientGroup.mk g) = QuotientGroup.mk g' →
        g'.val.trace ^ 2 = (g.val.trace ^ 2) ^ p ^ e := by
  obtain ⟨C, rfl⟩ := ProjGenLinGroup.mk_surjective c
  obtain ⟨e, he⟩ := ProjectiveNormalizer.exists_frobenius_power p σ
  refine ⟨e, fun g g' hg => ?_⟩
  have hp := h (QuotientGroup.mk g)
  rw [hg] at hp
  exact (sq_trace_of_projective_semilinear σ.toRingHom C hp).trans (he _)

end ExoticS4.Characters
