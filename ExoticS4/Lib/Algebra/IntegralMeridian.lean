module

public import ExoticS4.Lib.Algebra.PeripheralTrace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! # Matching meridians over the prescribed local ring (X l.1195–1198, 1394–1403) -/

@[expose] public section

open Matrix IsLocalRing
namespace ExoticS4.PeripheralTrace

variable {O : Type*} [CommRing O] [IsLocalRing O]
local notation "Mat" => Matrix (Fin 2) (Fin 2) O
local notation "SL" => SpecialLinearGroup (Fin 2) O

private theorem integral_companion_basis (m : SL)
    (hreg : IsUnit (m.val.trace ^ 2 - 4)) :
    ∃ C : Matˣ, m.val * (C : Mat) = (C : Mat) * !![0, -1; 1, m.val.trace] := by
  let π := residue O
  let A := m.val
  let B (x y : O) : Mat := !![x, A 0 0 * x + A 0 1 * y; y, A 1 0 * x + A 1 1 * y]
  have hdisc := (residue_ne_zero_iff_isUnit _).mpr hreg
  have hdet : π (A 0 0) * π (A 1 1) - π (A 0 1) * π (A 1 0) = 1 := by
    simpa only [A, Matrix.det_fin_two, map_sub, map_mul, map_one] using congrArg π m.det_coe
  have basis : ∃ x y, IsUnit (B x y).det := by
    by_cases hc : π (A 1 0) = 0
    · by_cases hb : π (A 0 1) = 0
      · refine ⟨1, 1, (residue_ne_zero_iff_isUnit _).mp ?_⟩
        have hd : π (A 1 1) ≠ π (A 0 0) := by
          intro he
          apply hdisc
          change π (A.trace ^ 2 - 4) = 0
          simp only [Matrix.trace_fin_two, map_sub, map_pow, map_add, map_ofNat, he]
          rw [hb, hc, he] at hdet
          linear_combination 4 * hdet
        change π (B 1 1).det ≠ 0
        simpa [B, Matrix.det_fin_two, hb, hc] using sub_ne_zero.mpr hd
      · exact ⟨0, 1, (residue_ne_zero_iff_isUnit _).mp (by
          change π (B 0 1).det ≠ 0
          simpa [B, Matrix.det_fin_two] using hb)⟩
    · exact ⟨1, 0, (residue_ne_zero_iff_isUnit _).mp (by
        change π (B 1 0).det ≠ 0
        simpa [B, Matrix.det_fin_two] using hc)⟩
  obtain ⟨x,y,hxy⟩ := basis
  refine ⟨Matrix.nonsingInvUnit (B x y) hxy, ?_⟩
  change A * B x y = B x y * !![0, -1; 1, A.trace]
  have formula : A * B x y = B x y * !![0, -A.det; 1, A.trace] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.trace_fin_two] <;> ring
  simpa only [show A.det = 1 from m.det_coe] using formula

/-- Equal traces and a discriminant which is a unit at the selected place
give a single integral conjugator. Its inverse also specializes there, so it
matches both fibers (X l.1195–1198, 1397–1405). -/
theorem exists_integral_meridian_intertwiner (m n : SL)
    (hm : m.val.trace = n.val.trace) (hreg : IsUnit (m.val.trace ^ 2 - 4)) :
    ∃ C : Matˣ, m.val * (C : Mat) = (C : Mat) * n.val := by
  obtain ⟨P, hP⟩ := integral_companion_basis m hreg
  obtain ⟨Q, hQ⟩ := integral_companion_basis n (hm ▸ hreg)
  rw [hm] at hP
  let J : Mat := !![0, -1; 1, n.val.trace]
  change m.val * (P : Mat) = (P : Mat) * J at hP
  change n.val * (Q : Mat) = (Q : Mat) * J at hQ
  have hi : J * (↑(Q⁻¹) : Mat) = (↑(Q⁻¹) : Mat) * n.val := by
    calc
      _ = ((↑(Q⁻¹) : Mat) * ((Q : Mat) * J)) * (↑(Q⁻¹) : Mat) := by simp [← mul_assoc]
      _ = _ := by rw [← hQ]; simp [mul_assoc]
  refine ⟨P * Q⁻¹, ?_⟩
  rw [Units.val_mul, ← mul_assoc, hP, mul_assoc, hi, mul_assoc]

end ExoticS4.PeripheralTrace
