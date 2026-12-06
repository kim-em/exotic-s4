module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Leading coefficients in the rank-two cuff jet calculation

This is the additive generation in positive jet order used in X l.5631–5637.
-/

public section

namespace ExoticS4.Handles

open Matrix
open scoped commutatorElement

private def diagonal {R : Type*} [Ring R] (a : R) : Matrix (Fin 2) (Fin 2) R :=
  !![a, 0; 0, -a]

private def upperRoot {R : Type*} [Ring R] (a : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, a; 0, 0]

private def lowerRoot {R : Type*} [Ring R] (a : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, 0; a, 0]

private def upperUnipotent {R : Type*} [Ring R] (a : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, a; 0, 1]

private def lowerUnipotent {R : Type*} [Ring R] (a : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, 0; a, 1]

private theorem upperRoot_difference {R : Type*} [CommRing R] (a d : R) :
    upperUnipotent a * diagonal d * upperUnipotent (-a) - diagonal d =
      upperRoot (-(2 * d) * a) := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [upperUnipotent, diagonal, upperRoot]
  ring

private theorem lowerRoot_difference {R : Type*} [CommRing R] (a d : R) :
    lowerUnipotent a * diagonal d * lowerUnipotent (-a) - diagonal d =
      lowerRoot ((2 * d) * a) := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [lowerUnipotent, diagonal, lowerRoot]
  ring

private theorem diagonal_difference {R : Type*} [CommRing R] (a : R) :
    lowerUnipotent 1 * upperRoot (-a) * lowerUnipotent (-1) - upperRoot (-a) - lowerRoot a =
      diagonal a := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [lowerUnipotent, lowerRoot, upperRoot, diagonal]

private theorem traceZero_mem_of_three_lines {R : Type*} [CommRing R]
    (L : AddSubgroup (Matrix (Fin 2) (Fin 2) R))
    (hd : ∀ a, diagonal a ∈ L) (hu : ∀ a, upperRoot a ∈ L) (hl : ∀ a, lowerRoot a ∈ L)
    (m : Matrix (Fin 2) (Fin 2) R) (hm : m.trace = 0) : m ∈ L := by
  rw [Matrix.trace_fin_two] at hm
  have hlast : m 1 1 = -m 0 0 := eq_neg_of_add_eq_zero_right hm
  have hsplit : m = diagonal (m 0 0) + upperRoot (m 0 1) + lowerRoot (m 1 0) := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [diagonal, upperRoot, lowerRoot, hlast]
  exact hsplit ▸ L.add_mem (L.add_mem (hd _) (hu _)) (hl _)

/-- One nonzero diagonal leading coefficient and stability under the two constant
root groups force the full additive trace-zero space (X l.5631–5635). -/
theorem traceZero_mem_of_root_conjugation {K : Type*} [Field K] (h₂ : (2 : K) ≠ 0)
    (L : AddSubgroup (Matrix (Fin 2) (Fin 2) K))
    (stable : ∀ m ∈ L, ∀ a : K,
      !![1, a; 0, 1] * m * !![1, -a; 0, 1] ∈ L ∧
      !![1, 0; a, 1] * m * !![1, 0; -a, 1] ∈ L)
    {d : K} (hd : d ≠ 0) (hdL : !![d, 0; 0, -d] ∈ L)
    (m : Matrix (Fin 2) (Fin 2) K) (hm : m.trace = 0) : m ∈ L := by
  have hden : 2 * d ≠ 0 := mul_ne_zero h₂ hd
  have hu (a : K) : upperRoot a ∈ L := by
    have h : upperUnipotent (-(a / (2 * d))) * diagonal d *
          upperUnipotent (-(-(a / (2 * d)))) - diagonal d ∈ L :=
      L.sub_mem (stable _ hdL (-(a / (2 * d)))).1 hdL
    rwa [upperRoot_difference, neg_mul_neg, mul_comm (2 * d), div_mul_cancel₀ _ hden] at h
  have hl (a : K) : lowerRoot a ∈ L := by
    have h : lowerUnipotent (a / (2 * d)) * diagonal d *
          lowerUnipotent (-(a / (2 * d))) - diagonal d ∈ L :=
      L.sub_mem (stable _ hdL (a / (2 * d))).2 hdL
    rwa [lowerRoot_difference, mul_comm (2 * d), div_mul_cancel₀ _ hden] at h
  have hdiag (a : K) : diagonal a ∈ L := by
    have h : lowerUnipotent 1 * upperRoot (-a) * lowerUnipotent (-1) -
          upperRoot (-a) - lowerRoot a ∈ L :=
      L.sub_mem (L.sub_mem (stable _ (hu (-a)) 1).2 (hu (-a))) (hl a)
    rwa [diagonal_difference] at h
  exact traceZero_mem_of_three_lines L hdiag hu hl m hm

/-- The brackets of two available traceless leading coefficients additively
generate every next leading coefficient (X l.5635–5637). -/
theorem traceZero_mem_of_brackets {K : Type*} [Field K] (h₂ : (2 : K) ≠ 0)
    (L : AddSubgroup (Matrix (Fin 2) (Fin 2) K))
    (brackets : ∀ x y, x.trace = 0 → y.trace = 0 → x * y - y * x ∈ L)
    (m : Matrix (Fin 2) (Fin 2) K) (hm : m.trace = 0) : m ∈ L := by
  have htr (a : K) : (diagonal a).trace = 0 ∧ (upperRoot a).trace = 0 ∧
      (lowerRoot a).trace = 0 := by simp [Matrix.trace_fin_two, diagonal, upperRoot, lowerRoot]
  refine traceZero_mem_of_three_lines L ?_ ?_ ?_ m hm
  · intro a
    convert brackets (upperRoot a) (lowerRoot 1) (htr a).2.1 (htr 1).2.2 using 1
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [diagonal, upperRoot, lowerRoot]

  · intro a
    convert brackets (diagonal (a / 2)) (upperRoot 1) (htr (a / 2)).1 (htr 1).2.1 using 1
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [diagonal, upperRoot]
    rw [← two_mul, mul_comm, div_mul_cancel₀ _ h₂]

  · intro a
    convert brackets (lowerRoot 1) (diagonal (a / 2)) (htr 1).2.2 (htr (a / 2)).1 using 1
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [diagonal, lowerRoot]
    rw [← two_mul, mul_comm, div_mul_cancel₀ _ h₂]

/-- The commutator of a depth-`j` and a depth-one matrix has coefficient
`A * B - B * A` at depth `j + 1` (X l.5635–5637). Here the coefficient ring
has already been truncated after depth `j + 1`. -/
theorem cuffJet_commutator {R : Type*} [CommRing R] {j : ℕ} (hj : 1 ≤ j)
    (t : R) (ht : t ^ (j + 2) = 0) {A B : Matrix (Fin 2) (Fin 2) R}
    (x y : (Matrix (Fin 2) (Fin 2) R)ˣ)
    (hx : (x : Matrix (Fin 2) (Fin 2) R) = 1 + t ^ j • A)
    (hy : (y : Matrix (Fin 2) (Fin 2) R) = 1 + t • B) :
    (↑⁅x, y⁆ : Matrix (Fin 2) (Fin 2) R) = 1 + t ^ (j + 1) • (A * B - B * A) := by
  let X := t ^ j • A
  let Y := t • B
  let Z := t ^ (j + 1) • (A * B - B * A)
  change (↑⁅x, y⁆ : Matrix (Fin 2) (Fin 2) R) = 1 + Z
  have hXY : X * Y - Y * X = Z := by
    simp only [X, Y, Z, smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ,
      mul_comm t (t ^ j), smul_sub]
  have hZX : Z * X = 0 := by
    dsimp only [Z, X]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add,
      pow_eq_zero_of_le (by omega : j + 2 ≤ j + 1 + j) ht, zero_smul]
  have hZY : Z * Y = 0 := by
    dsimp only [Z, Y]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_succ, ht, zero_smul]
  have hZx : Z * (x : Matrix (Fin 2) (Fin 2) R) = Z := by
    rw [hx, mul_add, mul_one, hZX, add_zero]
  have hZy : Z * (y : Matrix (Fin 2) (Fin 2) R) = Z := by
    rw [hy, mul_add, mul_one, hZY, add_zero]
  apply (y * x).isUnit.mul_right_cancel
  rw [← Units.val_mul, show ⁅x, y⁆ * (y * x) = x * y from by
    simp [commutatorElement_def, mul_assoc]]
  simp only [Units.val_mul, add_mul, one_mul, ← mul_assoc, hZy, hZx]
  rw [← hXY, hx, hy]
  change (1 + X) * (1 + Y) = (1 + Y) * (1 + X) + (X * Y - Y * X)
  noncomm_ring


private theorem cuffLeading_mul {R : Type*} [CommRing R] (t : R) (ht : t * t = 0)
    (A B : Matrix (Fin 2) (Fin 2) R) :
    (1 + t • A) * (1 + t • B) = 1 + t • (A + B) := by
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    smul_smul, ht, zero_smul, add_zero, smul_add, add_assoc, add_comm, add_left_comm]

/-- Leading coefficients in a square-zero layer of a determinant-one subgroup
form an additive subgroup (X l.5632–5637). -/
def cuffLeadingCoefficients {K R : Type*} [CommRing K] [CommRing R] (f : K →+* R)
    (t : R) (ht : t * t = 0) (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) R)) :
    AddSubgroup (Matrix (Fin 2) (Fin 2) K) where
  carrier := {A | ∃ g ∈ H, g.val = 1 + t • f.mapMatrix A}
  zero_mem' := ⟨1, H.one_mem, by simp⟩
  add_mem' := by
    rintro A B ⟨g, hg, hgA⟩ ⟨h, hh, hhB⟩
    exact ⟨g * h, H.mul_mem hg hh, by
      change g.val * h.val = _
      rw [hgA, hhB, cuffLeading_mul t ht, map_add]⟩
  neg_mem' := by
    rintro A ⟨g, hg, hgA⟩
    refine ⟨g⁻¹, H.inv_mem hg, ?_⟩
    apply (Matrix.SpecialLinearGroup.toGL g).isUnit.mul_right_cancel
    change (g⁻¹).val * g.val = (1 + t • f.mapMatrix (-A)) * g.val
    calc
      (g⁻¹).val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
      _ = (1 + t • f.mapMatrix (-A)) * g.val := by
        rw [hgA, cuffLeading_mul t ht, ← map_add, neg_add_cancel, map_zero, smul_zero, add_zero]

/-- Membership in the additive leading-coefficient subgroup is witnessed by
an actual determinant-one point (X l.5632–5637). -/
theorem mem_cuffLeadingCoefficients {K R : Type*} [CommRing K] [CommRing R] (f : K →+* R)
    (t : R) (ht : t * t = 0) (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) R))
    (A : Matrix (Fin 2) (Fin 2) K) :
    A ∈ cuffLeadingCoefficients f t ht H ↔ ∃ g ∈ H, g.val = 1 + t • f.mapMatrix A :=
  Iff.rfl

/-- The commutator calculation is independent of any coefficients above the
leading terms of the two lifted matrices (X l.5635–5637). -/
theorem cuffJet_commutator_leading {K R : Type*} [CommRing K] [CommRing R]
    (f : K →+* R) {j : ℕ} (hj : 1 ≤ j) (t : R) (ht : t ^ (j + 2) = 0)
    (x y : Matrix.SpecialLinearGroup (Fin 2) R)
    (A B : Matrix (Fin 2) (Fin 2) K) (C D : Matrix (Fin 2) (Fin 2) R)
    (hx : x.val = 1 + t ^ j • (f.mapMatrix A + t • C))
    (hy : y.val = 1 + t • (f.mapMatrix B + t • D)) :
    (⁅x, y⁆).val = 1 + t ^ (j + 1) • f.mapMatrix (A * B - B * A) := by
  have hc := cuffJet_commutator hj t ht (Matrix.SpecialLinearGroup.toGL x)
    (Matrix.SpecialLinearGroup.toGL y) hx hy
  rw [← map_commutatorElement] at hc
  change (⁅x, y⁆).val = _ at hc
  rw [hc]
  have hvanish (M : Matrix (Fin 2) (Fin 2) R) : t ^ (j + 1) • (t • M) = 0 := by
    rw [smul_smul, ← pow_succ, ht, zero_smul]
  have hz : t ^ (j + 1) * (t * t) = 0 := by
    rw [← mul_assoc, ← pow_succ, ht, zero_mul]
  simp only [add_mul, mul_add, sub_eq_add_neg, smul_add, smul_neg, smul_mul_assoc,
    mul_smul_comm, hvanish, smul_smul, hz, zero_smul, add_zero, map_add, map_neg, map_mul]

end ExoticS4.Handles
