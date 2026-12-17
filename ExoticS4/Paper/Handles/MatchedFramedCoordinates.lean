module

public import ExoticS4.Lib.Algebra.Trace

/-!
# Coordinates of a framed handle with fixed meridian

After diagonalizing the meridian, the two signed traces determine the diagonal
entries of the free generator. Its determinant and one invertible off-diagonal
entry then determine its remaining entry (X 6132–6136).
-/

@[expose] public noncomputable section

namespace ExoticS4.Handles.MatchedArcs

open Matrix SpecialLinearGroup
open scoped MatrixGroups

variable {R : Type} [CommRing R]

/-- The fixed determinant-one diagonal meridian (X l.6132–6134). -/
def diagonalMeridian (q r : R) (hqr : q * r = 1) : SL(2, R) :=
  ⟨!![q, 0; 0, r], by simpa [Matrix.det_fin_two] using hqr⟩

/-- The trace of the second generator when the first generator times the second
is the fixed meridian (X l.6084–6085, 6132–6134). -/
def framedSecondTrace (q r : R) (g : SL(2, R)) : R :=
  q * g.val 1 1 + r * g.val 0 0

/-- In the diagonal meridian basis the trace of the second generator is linear in
the diagonal entries of the first (X l.6132–6134). -/
theorem framedSecondTrace_eq (q r : R) (hqr : q * r = 1) (g : SL(2, R)) :
    framedSecondTrace q r g = (g⁻¹ * diagonalMeridian q r hqr).val.trace := by
  change _ = (g.val.adjugate * (!![q, 0; 0, r] : Matrix (Fin 2) (Fin 2) R)).trace
  simp [framedSecondTrace, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  ring

/-- The first free generator reconstructed from the two traces and its upper-right
entry (X l.6132–6136). -/
def framedMatrix (q r x y : R) (s : Rˣ) : SL(2, R) := by
  let d₀ := (q * x - y) * Ring.inverse (q - r)
  let d₁ := (y - r * x) * Ring.inverse (q - r)
  refine ⟨(!![d₀, (s : R); (d₀ * d₁ - 1) * (↑s⁻¹ : R), d₁] :
    Matrix (Fin 2) (Fin 2) R), ?_⟩
  rw [Matrix.det_fin_two]
  change d₀ * d₁ - (s : R) * ((d₀ * d₁ - 1) * (↑s⁻¹ : R)) = 1
  linear_combination -(d₀ * d₁ - 1) * (Units.mul_inv s)

private theorem framedMatrix_trace (q r x y : R) (hq : IsUnit (q - r)) (s : Rˣ) :
    (framedMatrix q r x y s).val.trace = x := by
  rw [Matrix.trace_fin_two]
  change (q * x - y) * Ring.inverse (q - r) + (y - r * x) * Ring.inverse (q - r) = x
  rw [← add_mul]
  rw [show q * x - y + (y - r * x) = x * (q - r) by ring]
  exact Ring.mul_inverse_cancel_right _ _ hq

private theorem framedMatrix_secondTrace (q r x y : R) (hq : IsUnit (q - r)) (s : Rˣ) :
    framedSecondTrace q r (framedMatrix q r x y s) = y := by
  change q * ((y - r * x) * Ring.inverse (q - r)) +
    r * ((q * x - y) * Ring.inverse (q - r)) = y
  rw [← mul_assoc, ← mul_assoc, ← add_mul]
  rw [show q * (y - r * x) + r * (q * x - y) = y * (q - r) by ring]
  exact Ring.mul_inverse_cancel_right _ _ hq

/-- The inverse coordinate formulas on the framed open with invertible upper-right
entry (X l.6132–6136). The meridian eigenvalue difference is a unit. -/
def framedHandleEquiv (q r : R) (hq : IsUnit (q - r)) :
    {g : SL(2, R) // IsUnit (g.val 0 1)} ≃ R × R × Rˣ where
  toFun g := ⟨g.val.val.trace, framedSecondTrace q r g.val, g.property.unit⟩
  invFun t := ⟨framedMatrix q r t.1 t.2.1 t.2.2, by
    change IsUnit (t.2.2 : R)
    exact t.2.2.isUnit⟩
  left_inv := by
    rintro ⟨g, hg⟩
    have hd₀ :
        (q * g.val.trace - framedSecondTrace q r g) * Ring.inverse (q - r) = g.val 0 0 := by
      rw [show q * g.val.trace - framedSecondTrace q r g =
        g.val 0 0 * (q - r) by rw [Matrix.trace_fin_two, framedSecondTrace]; ring]
      exact Ring.mul_inverse_cancel_right _ _ hq
    have hd₁ :
        (framedSecondTrace q r g - r * g.val.trace) * Ring.inverse (q - r) = g.val 1 1 := by
      rw [show framedSecondTrace q r g - r * g.val.trace =
        g.val 1 1 * (q - r) by rw [Matrix.trace_fin_two, framedSecondTrace]; ring]
      exact Ring.mul_inverse_cancel_right _ _ hq
    have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
      rw [← Matrix.det_fin_two]
      exact g.property
    have hd : g.val 0 0 * g.val 1 1 - 1 = g.val 1 0 * g.val 0 1 := by
      linear_combination hdet
    apply Subtype.ext
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j
    · exact hd₀
    · exact hg.unit_spec
    · change (((q * g.val.trace - framedSecondTrace q r g) * Ring.inverse (q - r)) *
          ((framedSecondTrace q r g - r * g.val.trace) * Ring.inverse (q - r)) - 1) *
        (↑hg.unit⁻¹ : R) = g.val 1 0
      rw [hd₀, hd₁, hd]
      have hu := hg.unit_spec
      change (↑hg.unit : R) = g.val 0 1 at hu
      linear_combination g.val 1 0 * (Units.mul_inv hg.unit) -
        g.val 1 0 * (↑hg.unit⁻¹ : R) * hu
    · exact hd₁
  right_inv := by
    rintro ⟨x, y, s⟩
    apply Prod.ext (framedMatrix_trace q r x y hq s)
    apply Prod.ext (framedMatrix_secondTrace q r x y hq s)
    apply Units.ext
    exact IsUnit.unit_spec _

/-- The determinant fixes the off-diagonal product in the reconstructed matrix
(X l.6135–6136). Its invertibility is the ordinary irreducible open in this
diagonal basis. -/
theorem framedMatrix_offDiagonalProduct (q r x y : R) (s : Rˣ) :
    (framedMatrix q r x y s).val 0 1 * (framedMatrix q r x y s).val 1 0 =
      (q * x - y) * Ring.inverse (q - r) * ((y - r * x) * Ring.inverse (q - r)) - 1 := by
  change (s : R) * (((q * x - y) * Ring.inverse (q - r) *
    ((y - r * x) * Ring.inverse (q - r)) - 1) * (↑s⁻¹ : R)) = _
  linear_combination ((q * x - y) * Ring.inverse (q - r) *
    ((y - r * x) * Ring.inverse (q - r)) - 1) * (Units.mul_inv s)

private theorem diagonalProductTrace (q r : R) (hqr : q * r = 1) (b : SL(2, R)) :
    (diagonalMeridian q r hqr * b).val.trace = framedSecondTrace r q b := by
  change ((!![q, 0; 0, r] : Matrix (Fin 2) (Fin 2) R) * b.val).trace = _
  simp [Matrix.trace_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two, framedSecondTrace]
  ring

/-- On the split regular-semisimple slice for bar 45, prescribing the second trace
and the product trace gives a determinant-one second generator (X l.6127–6129,
6137–6138). -/
theorem diagonalFreePair_traces (q r x z : R) (hqr : q * r = 1)
    (hu : IsUnit (r - q)) (s : Rˣ) :
    (framedMatrix r q x z s).val.trace = x ∧
      (diagonalMeridian q r hqr * framedMatrix r q x z s).val.trace = z :=
  ⟨framedMatrix_trace r q x z hu s,
    (diagonalProductTrace q r hqr _).trans (framedMatrix_secondTrace r q x z hu s)⟩

private theorem framedMatrix_diagonalConj (q r x y : R) (s t : Rˣ) :
    let u := t * s⁻¹
    diagonal ![(u : R), 1] * (framedMatrix q r x y s).val * diagonal ![(↑u⁻¹ : R), 1] =
      (framedMatrix q r x y t).val := by
  let u := t * s⁻¹
  change diagonal ![(u : R), 1] * (framedMatrix q r x y s).val *
    diagonal ![(↑u⁻¹ : R), 1] = _
  let d₀ := (q * x - y) * Ring.inverse (q - r)
  let d₁ := (y - r * x) * Ring.inverse (q - r)
  have htop : (u : R) * (s : R) = (t : R) := by
    change ((u * s : Rˣ) : R) = (t : R)
    rw [show u * s = t by simp [u, mul_assoc]]
  have hbottom : (↑s⁻¹ : R) * (↑u⁻¹ : R) = (↑t⁻¹ : R) := by
    change ((s⁻¹ * u⁻¹ : Rˣ) : R) = (↑t⁻¹ : R)
    rw [← _root_.mul_inv_rev, show u * s = t by simp [u, mul_assoc]]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j
  · change (u : R) * d₀ * (↑u⁻¹ : R) = d₀
    rw [mul_comm (u : R) d₀, mul_assoc, Units.mul_inv, mul_one]
  · change (u : R) * (s : R) * 1 = t
    rw [mul_one, htop]
  · change (1 : R) * ((d₀ * d₁ - 1) * (↑s⁻¹ : R)) * (↑u⁻¹ : R) = _
    change _ = (d₀ * d₁ - 1) * (↑t⁻¹ : R)
    rw [one_mul, mul_assoc, hbottom]
  · change (1 : R) * d₁ * 1 = d₁
    rw [one_mul, mul_one]

/-- A unit commutator trace minus two forces both off-diagonal entries to
be units in the diagonal basis (X l.1195–1199, 6135–6138). -/
theorem diagonalFreePair_offDiagonal_units (q r : R) (hqr : q * r = 1)
    (b : SL(2, R))
    (h : IsUnit ((diagonalMeridian q r hqr * b *
      (diagonalMeridian q r hqr)⁻¹ * b⁻¹).val.trace - 2)) :
    IsUnit (b.val 0 1) ∧ IsUnit (b.val 1 0) := by
  let d := diagonalMeridian q r hqr
  have hcomm := ExoticS4.Characters.trace_commutator_sub_fin_two d.val b.val
  rw [d.property, b.property, mul_one, mul_one] at hcomm
  change IsUnit ((d * b * d⁻¹ * b⁻¹).val.trace - 2) at h
  have hu : IsUnit (-(d.val * b.val - b.val * d.val).det) := hcomm ▸ h
  have he : (d.val * b.val - b.val * d.val).det = (q - r) ^ 2 * (b.val 0 1 * b.val 1 0) := by
    change (((!![q, 0; 0, r] : Matrix (Fin 2) (Fin 2) R) * b.val) -
      (b.val * !![q, 0; 0, r])).det = _
    simp [Matrix.det_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring
  rw [he] at hu
  have hprod : IsUnit ((q - r) ^ 2 * (b.val 0 1 * b.val 1 0)) := by simpa using hu
  exact IsUnit.mul_iff.mp (isUnit_of_mul_isUnit_right hprod)

/-- On the split regular-semisimple slice of the free pair, the traces distinguish
conjugacy classes on the invertible upper-right open. The diagonal conjugation
fixes the first generator and accounts for the choice of upper-right entry
(X l.6135–6138). -/
theorem diagonalFreePair_conjugate (q r : R) (hqr : q * r = 1)
    (hu : IsUnit (r - q)) {b b' : SL(2, R)}
    (hb : IsUnit (b.val 0 1)) (hb' : IsUnit (b'.val 0 1))
    (ht : b.val.trace = b'.val.trace)
    (ht' : (diagonalMeridian q r hqr * b).val.trace =
      (diagonalMeridian q r hqr * b').val.trace) :
    ∃ u : Rˣ, diagonal ![(u : R), 1] * b.val * diagonal ![(↑u⁻¹ : R), 1] = b'.val := by
  rw [diagonalProductTrace q r hqr b, diagonalProductTrace q r hqr b'] at ht'
  let e := framedHandleEquiv r q hu
  have h₁ : framedMatrix r q b.val.trace (framedSecondTrace r q b) hb.unit = b :=
    congrArg Subtype.val (e.symm_apply_apply ⟨b, hb⟩)
  have h₂ : framedMatrix r q b.val.trace (framedSecondTrace r q b) hb'.unit = b' := by
    rw [ht, ht']
    exact congrArg Subtype.val (e.symm_apply_apply ⟨b', hb'⟩)
  refine ⟨hb'.unit * hb.unit⁻¹, ?_⟩
  have h := framedMatrix_diagonalConj r q b.val.trace (framedSecondTrace r q b) hb.unit hb'.unit
  dsimp only at h
  rwa [h₁, h₂] at h

end ExoticS4.Handles.MatchedArcs
