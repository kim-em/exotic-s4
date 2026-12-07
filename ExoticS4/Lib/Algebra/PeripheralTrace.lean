module

public import ExoticS4.Paper.Characters.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Peripheral trace matching

In the realization step of Theorem 5.A (X l.2132-2136), equality of the traces
on the gluing torus must give one conjugation matching the two restrictions.
The meridian has squared trace different from four. Its characteristic polynomial
determines its conjugacy class over the ground field, and the two trace pairings
with the identity and the meridian determine each matrix in its centralizer.
-/

@[expose] public section

namespace ExoticS4.PeripheralTrace

open Matrix

variable {K : Type*} [Field K]

local notation "Mat" => Matrix (Fin 2) (Fin 2) K
local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2) K

private theorem nonscalar_of_regular {M : Mat} (hdet : M.det = 1)
    (hreg : M.trace ^ 2 ≠ 4) (a : K) : M ≠ a • 1 := by
  rintro rfl
  apply hreg
  simp only [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet
  simp
  linear_combination 4 * hdet

/-- In the basis with columns `v, Mv`, a nonscalar matrix has a companion
matrix depending only on its trace and determinant. -/
private theorem exists_companion_basis (M : Mat) (hM : ∀ a : K, M ≠ a • 1) :
    ∃ P : Matˣ, M * (P : Mat) = (P : Mat) * !![0, -M.det; 1, M.trace] := by
  let B (x y : K) : Mat :=
    !![x, M 0 0 * x + M 0 1 * y; y, M 1 0 * x + M 1 1 * y]
  have basis : ∃ x y, (B x y).det ≠ 0 := by
    by_cases hc : M 1 0 = 0
    · by_cases hb : M 0 1 = 0
      · refine ⟨1, 1, ?_⟩
        have hd : M 1 1 ≠ M 0 0 := by
          intro he
          apply hM (M 0 0)
          ext i j
          fin_cases i <;> fin_cases j <;> simp [he, hb, hc]
        simpa [B, Matrix.det_fin_two, hb, hc] using sub_ne_zero.mpr hd
      · exact ⟨0, 1, by simpa [B, Matrix.det_fin_two] using hb⟩
    · exact ⟨1, 0, by simpa [B, Matrix.det_fin_two] using hc⟩
  obtain ⟨x, y, hxy⟩ := basis
  refine ⟨Matrix.nonsingInvUnit (B x y) (isUnit_iff_ne_zero.mpr hxy), ?_⟩
  change M * B x y = B x y * !![0, -M.det; 1, M.trace]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.trace_fin_two] <;> ring

/-- A regular `SL₂` meridian is determined up to conjugacy by its trace.
The conjugating matrix lies in `GL₂` over the original coefficient field. -/
theorem exists_meridian_intertwiner (m n : SL₂)
    (htr : (m : Mat).trace = (n : Mat).trace) (hreg : (m : Mat).trace ^ 2 ≠ 4) :
    ∃ C : Matˣ, (m : Mat) * (C : Mat) = (C : Mat) * (n : Mat) := by
  obtain ⟨P, hP⟩ := exists_companion_basis _ (nonscalar_of_regular m.det_coe hreg)
  obtain ⟨Q, hQ⟩ := exists_companion_basis _
    (nonscalar_of_regular n.det_coe (htr ▸ hreg))
  rw [m.det_coe, htr] at hP
  rw [n.det_coe] at hQ
  let J : Mat := !![0, -1; 1, (n : Mat).trace]
  change (m : Mat) * (P : Mat) = (P : Mat) * J at hP
  change (n : Mat) * (Q : Mat) = (Q : Mat) * J at hQ
  have hi : J * (↑(Q⁻¹) : Mat) = (↑(Q⁻¹) : Mat) * (n : Mat) := by
    calc
      _ = ((↑(Q⁻¹) : Mat) * ((Q : Mat) * J)) * (↑(Q⁻¹) : Mat) := by simp [← mul_assoc]
      _ = _ := by rw [← hQ]; simp [mul_assoc]
  refine ⟨P * Q⁻¹, ?_⟩
  rw [Units.val_mul]
  rw [← mul_assoc, hP, mul_assoc, hi, mul_assoc]

section Ring

variable {R : Type*} [CommRing R]

local notation "MatR" => Matrix (Fin 2) (Fin 2) R
local notation "SL₂R" => Matrix.SpecialLinearGroup (Fin 2) R
open Characters.SL2

/-- In the centralizer of a matrix `M`, the trace pairings with `1` and `M` recover
the matrix after multiplication by the discriminant. The identity before division
also applies to coordinate rings with zero divisors. -/
theorem centralizer_trace_formula (M L : MatR) (hc : Commute L M) :
    (M.trace ^ 2 - 4 * M.det) • L =
      ((M.trace ^ 2 - 2 * M.det) * L.trace - M.trace * (M * L).trace) • 1 +
      (2 * (M * L).trace - M.trace * L.trace) • M := by
  have defect : (M.trace ^ 2 - 4 * M.det) • L -
      (((M.trace ^ 2 - 2 * M.det) * L.trace - M.trace * (M * L).trace) • 1 +
        (2 * (M * L).trace - M.trace * L.trace) • M) =
      M * (M * L - L * M) - (M * L - L * M) * M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring
  rw [hc.eq, sub_self, mul_zero, zero_mul, sub_self] at defect
  exact sub_eq_zero.mp defect

/-- X l.2135-2136: the cleared external-circle identity over the coefficient ring.
One extra power of the discriminant clears the centralizer calculation even
before the ring has been localized. Here `m = ab` is the meridian and `l` is
the longitude. -/
theorem external_trace_cleared (a b l : SL₂R) (hc : Commute l (a * b)) :
    let m := a * b
    let Δ := tr m ^ 2 - 4
    let q := tr a ^ 2 + tr b ^ 2 + tr m ^ 2 - tr m * tr a * tr b - 4
    Δ ^ 2 * (tr (a * l * a⁻¹ * l⁻¹) - 2) = Δ * (tr l ^ 2 - 4) * q := by
  let m := a * b
  let Δ := tr m ^ 2 - 4
  let u := 2 * tr (m * l) - tr m * tr l
  have hml : Commute (l : MatR) (m : MatR) :=
    congrArg (fun x : SL₂R => (x : MatR)) hc.eq
  have hcentral := centralizer_trace_formula (m : MatR) (l : MatR) hml
  rw [m.det_coe, mul_one, mul_one] at hcentral
  have hcross : Δ • ((a : MatR) * l - (l : MatR) * a) =
      u • ((a : MatR) * m - (m : MatR) * a) := by
    rw [smul_sub, ← Matrix.mul_smul, ← Matrix.smul_mul]
    change (a : MatR) * ((tr m ^ 2 - 4) • (l : MatR)) -
      ((tr m ^ 2 - 4) • (l : MatR)) * (a : MatR) = _
    rw [hcentral]
    simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, smul_sub,
      u, tr, SpecialLinearGroup.coe_mul]
    abel
  have hdet := congrArg Matrix.det hcross
  simp only [Matrix.det_smul, Fintype.card_fin] at hdet
  have hcomm : m * l * m⁻¹ * l⁻¹ = 1 := by
    rw [show m * l = l * m from hc.eq.symm, mul_assoc l m m⁻¹, mul_inv_cancel, mul_one,
      mul_inv_cancel]
  have hu : u ^ 2 = Δ * (tr l ^ 2 - 4) := by
    simpa only [hcomm, tr_one, sub_self, mul_zero, add_zero] using fricke_discriminant_form m l
  rw [hu] at hdet
  have ha := trace_commutator_sub_two a l
  have hb := trace_commutator_sub_two a m
  change tr (a * (a * b) * a⁻¹ * (a * b)⁻¹) - 2 = _ at hb
  rw [trace_commutator_mul_self, trace_commutator] at hb
  change Δ ^ 2 * (tr (a * l * a⁻¹ * l⁻¹) - 2) =
    Δ * (tr l ^ 2 - 4) * (tr a ^ 2 + tr b ^ 2 + tr m ^ 2 - tr m * tr a * tr b - 4)
  linear_combination Δ ^ 2 * ha - hdet - Δ * (tr l ^ 2 - 4) * hb

/-- On the regular meridian locus the cleared identity determines the external
trace from the four traces of `a`, `b`, `ab` and the longitude (X l.2135-2136). -/
theorem external_trace_of_isUnit (a b l : SL₂R) (hc : Commute l (a * b))
    (hreg : IsUnit (tr (a * b) ^ 2 - 4)) :
    (tr (a * b) ^ 2 - 4) * (tr (a * l * a⁻¹ * l⁻¹) - 2) =
      (tr l ^ 2 - 4) *
        (tr a ^ 2 + tr b ^ 2 + tr (a * b) ^ 2 - tr (a * b) * tr a * tr b - 4) := by
  apply hreg.mul_left_cancel
  simpa only [pow_two, mul_assoc] using external_trace_cleared a b l hc

/-- A change of basis matching the meridians also matches a commuting pair
once the traces of the pair and of its products with the meridians agree. -/
theorem intertwines_of_trace_pairings_of_unit (m n : SL₂R) (L N C : MatR)
    (hm : (m : MatR).trace = (n : MatR).trace) (hreg : IsUnit ((m : MatR).trace ^ 2 - 4))
    (hc : (m : MatR) * C = C * n) (hL : Commute L (m : MatR)) (hN : Commute N (n : MatR))
    (ht : L.trace = N.trace) (hs : ((m : MatR) * L).trace = ((n : MatR) * N).trace) :
    L * C = C * N := by
  have hr := centralizer_trace_formula (m : MatR) L hL
  have hn := centralizer_trace_formula (n : MatR) N hN
  rw [m.det_coe, mul_one, mul_one] at hr
  rw [n.det_coe, mul_one, mul_one] at hn
  have h : ((m : MatR).trace ^ 2 - 4) • (L * C - C * N) = 0 := by
    rw [smul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul, hr, hm, hn, ht, hs]
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hc, sub_self]
  apply Matrix.ext
  intro i j
  apply hreg.mul_left_cancel
  have hij := congrArg (fun M : MatR => M i j) h
  simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, mul_sub, Matrix.zero_apply,
    sub_eq_zero] using hij

end Ring

/-- A change of basis matching the meridians also matches a commuting pair
once the traces of the pair and of its products with the meridians agree. -/
theorem intertwines_of_trace_pairings (m n : SL₂) (L N C : Mat)
    (hm : (m : Mat).trace = (n : Mat).trace) (hreg : (m : Mat).trace ^ 2 ≠ 4)
    (hc : (m : Mat) * C = C * n) (hL : Commute L (m : Mat)) (hN : Commute N (n : Mat))
    (ht : L.trace = N.trace) (hs : ((m : Mat) * L).trace = ((n : Mat) * N).trace) :
    L * C = C * N :=
  intertwines_of_trace_pairings_of_unit m n L N C hm
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hreg)) hc hL hN ht hs

/-- Two peripheral representations with the same trace function and a meridian
of squared trace different from four are conjugate by a single change of basis.
The same conjugator therefore matches their images on every peripheral word. -/
theorem exists_peripheral_intertwiner {Γ : Type*} [CommGroup Γ] (ρ σ : Γ →* SL₂) (m : Γ)
    (htr : ∀ g, (ρ g : Mat).trace = (σ g : Mat).trace)
    (hreg : (ρ m : Mat).trace ^ 2 ≠ 4) :
    ∃ C : Matˣ, ∀ g, (ρ g : Mat) * (C : Mat) = (C : Mat) * (σ g : Mat) := by
  obtain ⟨C, hC⟩ := exists_meridian_intertwiner (ρ m) (σ m) (htr m) hreg
  refine ⟨C, fun g => ?_⟩
  have commute (τ : Γ →* SL₂) : Commute (τ g : Mat) (τ m : Mat) := by
    change (τ g : Mat) * (τ m : Mat) = (τ m : Mat) * (τ g : Mat)
    rw [← SpecialLinearGroup.coe_mul, ← SpecialLinearGroup.coe_mul, ← map_mul, ← map_mul,
      mul_comm g m]
  apply intertwines_of_trace_pairings (ρ m) (σ m) _ _ _ (htr m) hreg hC
    (commute ρ) (commute σ) (htr g)
  simpa only [map_mul, SpecialLinearGroup.coe_mul] using htr (m * g)

end ExoticS4.PeripheralTrace
