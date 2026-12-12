/-
Explicit `3 × 3` adjoint representation of `SL₂`, squared-trace identities, belt unipotent
eigenline stabilization, and the `9 × 9` Gram-determinant rigidity test.
-/
module

public import ExoticS4.Lib.Algebra.Gram
public import ExoticS4.Lib.Algebra.TraceFormRadical
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring

/-!
# Adjoint representation of `SL₂`, trace identities, and belt eigenline test

Blueprint `blueprint/notes-B-sec6-7.md`, §C item C.2(a),(c),(d) and §D.4 items 1–2
(Paper X Lemma 6.6, l. 3488–3512).

1. **Explicit `3 × 3` adjoint representation `adMat : SL₂(R) →* M₃(R)`**:
   In the ordered `(E, H, F)` basis of traceless `2 × 2` matrices (`E = !![0, 1; 0, 0]`,
   `H = !![1, 0; 0, -1]`, `F = !![0, 0; 1, 0]`), `adMat` is a `MonoidHom` satisfying
   `adMat (-g) = adMat g`, representing conjugation `X ↦ g X g⁻¹` on `sl₂(R)`, and over an
   integral domain `R` satisfying `adMat g = 1 ↔ g = 1 ∨ g = -1`.
2. **Adjoint trace identities (`trace_adMat`, `trace_adMat_mul`)**:
   `(adMat g).trace = g.val.trace ^ 2 - 1 = g.val.trace * (g⁻¹).val.trace - 1` and
   `(adMat g * adMat h).trace = (g.val * h.val).trace ^ 2 - 1` (Paper X's `p_{gh} - 1`).
3. **Belt unipotent differences (`belt_unipotent_diff_pos`, `belt_unipotent_diff_neg`)**:
   For `α = beltUnipotent = !![1, 1; 0, 1] ∈ SL₂(R)` and any `v ∈ SL₂(R)`,
   `(v * α).val.trace ^ 2 - v.val.trace ^ 2 = 2 * v.val.trace * v.val 1 0 + (v.val 1 0) ^ 2` and
   `(v * α⁻¹).val.trace ^ 2 - v.val.trace ^ 2 = -2 * v.val.trace * v.val 1 0 + (v.val 1 0) ^ 2`.
4. **Eigenline stabilization (`belt_fixes_eigenline_of_sqTrace_eq`)**:
   Over an integral domain `R` with `(2 : R) ≠ 0`, equality of squared traces for `v * α` and
   `v * α⁻¹` forces `v.val 1 0 = 0`, so `v` preserves the unique eigenline `R · ![1, 0]` of `α`.
5. **Gram-determinant rigidity (`eq_one_or_neg_one_of_gram_sqTrace`)**:
   If 9 words `v : Fin 9 → SL₂(K)` over a field `K` satisfy
   `det (fun i j => (v i * v j).val.trace ^ 2 - 1) ≠ 0` and
   `(c * v i).val.trace ^ 2 = (v i).val.trace ^ 2` for all `i`, then `adMat c = 1` and
   `c = 1 ∨ c = -1`. When `(2 : K) ≠ 0`, the 9 words cannot all satisfy the belt unipotent
   squared-trace equalities simultaneously.
-/

@[expose] public section

open Matrix Finset

namespace ExoticS4.AdjointSL2

section Basis

variable {R : Type*} [CommRing R]

/-- The upper-triangular nilpotent basis element `E = !![0, 1; 0, 0]` of `sl₂(R)`. -/
def sl2E : Matrix (Fin 2) (Fin 2) R := !![0, 1; 0, 0]

/-- The diagonal Cartan basis element `H = !![1, 0; 0, -1]` of `sl₂(R)`. -/
def sl2H : Matrix (Fin 2) (Fin 2) R := !![1, 0; 0, -1]

/-- The lower-triangular nilpotent basis element `F = !![0, 0; 1, 0]` of `sl₂(R)`. -/
def sl2F : Matrix (Fin 2) (Fin 2) R := !![0, 0; 1, 0]

/-- The ordered basis `(E, H, F)` of `sl₂(R)`. -/
def sl2BasisMat : Fin 3 → Matrix (Fin 2) (Fin 2) R := ![sl2E, sl2H, sl2F]

/-- Extract the `(E, H, F)` coordinates of a `2 × 2` matrix. -/
def sl2Coord (X : Matrix (Fin 2) (Fin 2) R) : Fin 3 → R := ![X 0 1, X 0 0, X 1 0]

/-- Reconstruct a traceless `2 × 2` matrix from its `(E, H, F)` coordinates. -/
def sl2OfCoord (v : Fin 3 → R) : Matrix (Fin 2) (Fin 2) R := !![v 1, v 0; v 2, -v 1]

@[simp]
theorem trace_sl2E : (sl2E (R := R)).trace = 0 := by
  simp [sl2E, Matrix.trace_fin_two]

@[simp]
theorem trace_sl2H : (sl2H (R := R)).trace = 0 := by
  simp [sl2H, Matrix.trace_fin_two]

@[simp]
theorem trace_sl2F : (sl2F (R := R)).trace = 0 := by
  simp [sl2F, Matrix.trace_fin_two]

@[simp]
theorem trace_sl2BasisMat (i : Fin 3) : (sl2BasisMat (R := R) i).trace = 0 := by
  fin_cases i <;> simp [sl2BasisMat]

@[simp]
theorem trace_sl2OfCoord (v : Fin 3 → R) : (sl2OfCoord v).trace = 0 := by
  simp [sl2OfCoord, Matrix.trace_fin_two]

/-- `sl2OfCoord v` is the linear combination `v 0 • E + v 1 • H + v 2 • F`. -/
theorem sl2OfCoord_eq_sum (v : Fin 3 → R) :
    sl2OfCoord v = ∑ i : Fin 3, v i • sl2BasisMat i := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [sl2OfCoord, sl2BasisMat, sl2E, sl2H, sl2F, Fin.sum_univ_three]

@[simp]
theorem sl2Coord_sl2OfCoord (v : Fin 3 → R) : sl2Coord (sl2OfCoord v) = v := by
  ext i
  fin_cases i <;> simp [sl2Coord, sl2OfCoord]

/-- Any traceless `2 × 2` matrix is recovered from its `(E, H, F)` coordinates. -/
theorem sl2OfCoord_sl2Coord {X : Matrix (Fin 2) (Fin 2) R} (hX : X.trace = 0) :
    sl2OfCoord (sl2Coord X) = X := by
  rw [Matrix.trace_fin_two] at hX
  have h11 : -X 0 0 = X 1 1 := by linear_combination -hX
  ext a b
  fin_cases a <;> fin_cases b <;> simp [sl2OfCoord, sl2Coord, h11]

theorem sl2OfCoord_injective : Function.Injective (sl2OfCoord (R := R)) := by
  intro u v h
  have := congrArg sl2Coord h
  simpa using this

end Basis

section AdjointMatrix

variable {R : Type*} [CommRing R]

/-- Explicit `3 × 3` matrix of the quadratic adjoint map `X ↦ M * X * adjugate M` on `sl₂(R)`
in the `(E, H, F)` basis. -/
def adMatVal (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 3) (Fin 3) R :=
  !![M 0 0 ^ 2, -(2 * M 0 0 * M 0 1), -(M 0 1 ^ 2);
     -(M 0 0 * M 1 0), M 0 0 * M 1 1 + M 0 1 * M 1 0, M 0 1 * M 1 1;
     -(M 1 0 ^ 2), 2 * M 1 0 * M 1 1, M 1 1 ^ 2]

theorem adMatVal_one : adMatVal (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adMatVal]

theorem adMatVal_mul (M N : Matrix (Fin 2) (Fin 2) R) :
    adMatVal (M * N) = adMatVal M * adMatVal N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adMatVal, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring

theorem adMatVal_neg (M : Matrix (Fin 2) (Fin 2) R) : adMatVal (-M) = adMatVal M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adMatVal]

/-- The explicit `3 × 3` adjoint representation `SL₂(R) →* M₃(R)` in the `(E, H, F)` basis of
`sl₂(R)`. -/
def adMat : Matrix.SpecialLinearGroup (Fin 2) R →* Matrix (Fin 3) (Fin 3) R where
  toFun g := adMatVal g.val
  map_one' := adMatVal_one
  map_mul' g h := adMatVal_mul g.val h.val

theorem adMat_apply_eq (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    adMat g = adMatVal g.val := rfl

@[simp]
theorem adMat_neg (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    adMat (-g) = adMat g := by
  change adMatVal (-g.val) = adMatVal g.val
  exact adMatVal_neg g.val

/-- Conjugation by `g ∈ SL₂(R)` on `sl₂(R)` matches left multiplication of `(E, H, F)` coordinate
vectors by `adMat g`. -/
theorem adMat_conj_sl2OfCoord (g : Matrix.SpecialLinearGroup (Fin 2) R) (v : Fin 3 → R) :
    g.val * sl2OfCoord v * (g⁻¹).val = sl2OfCoord (adMat g *ᵥ v) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [adMat, adMatVal, sl2OfCoord, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] <;>
    ring

/-- Action of conjugation by `g ∈ SL₂(R)` on each basis element `(E, H, F)` of `sl₂(R)`. -/
theorem adMat_conj_basis (g : Matrix.SpecialLinearGroup (Fin 2) R) (j : Fin 3) :
    g.val * sl2BasisMat j * (g⁻¹).val = ∑ i : Fin 3, adMat g i j • sl2BasisMat i := by
  have hbasis : sl2BasisMat (R := R) j = sl2OfCoord (Pi.single j 1) := by
    rw [sl2OfCoord_eq_sum]
    simp [Pi.single_apply]
  rw [hbasis, adMat_conj_sl2OfCoord, sl2OfCoord_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.mulVec_single]

/-- For any traceless `2 × 2` matrix `X`, the `(E, H, F)` coordinates of `g X g⁻¹` equal
`adMat g *ᵥ sl2Coord X`. -/
theorem adMat_conj_eq (g : Matrix.SpecialLinearGroup (Fin 2) R)
    {X : Matrix (Fin 2) (Fin 2) R} (hX : X.trace = 0) :
    sl2Coord (g.val * X * (g⁻¹).val) = adMat g *ᵥ sl2Coord X := by
  conv_lhs => rw [← sl2OfCoord_sl2Coord hX]
  rw [adMat_conj_sl2OfCoord, sl2Coord_sl2OfCoord]

/-- Over an integral domain `R`, the kernel of `adMat : SL₂(R) →* M₃(R)` is `{1, -1}`. -/
theorem adMat_eq_one_iff [IsDomain R] (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    adMat g = 1 ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro h
    have h00 : g.val 0 0 ^ 2 = 1 := by
      have := congrArg (fun M : Matrix (Fin 3) (Fin 3) R => M 0 0) h
      simpa [adMat, adMatVal] using this
    have h02 : -(g.val 0 1 ^ 2) = 0 := by
      have := congrArg (fun M : Matrix (Fin 3) (Fin 3) R => M 0 2) h
      simpa [adMat, adMatVal] using this
    have h20 : -(g.val 1 0 ^ 2) = 0 := by
      have := congrArg (fun M : Matrix (Fin 3) (Fin 3) R => M 2 0) h
      simpa [adMat, adMatVal] using this
    have hb : g.val 0 1 = 0 := sq_eq_zero_iff.mp (neg_eq_zero.mp h02)
    have hc : g.val 1 0 = 0 := sq_eq_zero_iff.mp (neg_eq_zero.mp h20)
    have hdet : g.val 0 0 * g.val 1 1 = 1 := by
      have hg := g.property
      rw [Matrix.det_fin_two, hb, hc] at hg
      simpa using hg
    rcases sq_eq_one_iff.mp h00 with ha | ha
    · left
      have hd : g.val 1 1 = 1 := by simpa [ha] using hdet
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
    · right
      have hd : g.val 1 1 = -1 := by
        have hneg : -g.val 1 1 = 1 := by simpa [ha] using hdet
        linear_combination -hneg
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
  · rintro (rfl | rfl)
    · exact map_one adMat
    · rw [adMat_neg, map_one]

/-- Over an integral domain `R`, two elements of `SL₂(R)` have the same adjoint matrix iff they
differ by a sign `±1`. -/
theorem adMat_eq_iff [IsDomain R] (g h : Matrix.SpecialLinearGroup (Fin 2) R) :
    adMat g = adMat h ↔ g = h ∨ g = -h := by
  have hiff : adMat g = adMat h ↔ adMat (g * h⁻¹) = 1 := by
    constructor
    · intro heq
      rw [map_mul, heq, ← map_mul, mul_inv_cancel, map_one]
    · intro heq
      calc adMat g = adMat (g * h⁻¹ * h) := by simp
        _ = adMat (g * h⁻¹) * adMat h := map_mul _ _ _
        _ = adMat h := by rw [heq, one_mul]
  rw [hiff, adMat_eq_one_iff]
  constructor
  · rintro (h1 | h1)
    · left; calc g = (g * h⁻¹) * h := by simp
        _ = h := by rw [h1, one_mul]
    · right; calc g = (g * h⁻¹) * h := by simp
        _ = -h := by rw [h1, neg_mul, one_mul]
  · rintro (rfl | rfl)
    · left; simp
    · right; simp

end AdjointMatrix

section TraceIdentities

variable {R : Type*} [CommRing R]

/-- For `g ∈ SL₂(R)`, `tr(g⁻¹) = tr(g)`. -/
theorem trace_inv_eq (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    (g⁻¹).val.trace = g.val.trace := by
  simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two, add_comm]

/-- **Adjoint trace identity** (Paper X Lemma 6.6, C.2(a)):
`tr(Ad g) = (tr g)² - 1` for every `g ∈ SL₂(R)`. -/
theorem trace_adMat (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    (adMat g).trace = g.val.trace ^ 2 - 1 := by
  have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact g.property
  simp [adMat, adMatVal, Matrix.trace_fin_three, Matrix.trace_fin_two]
  linear_combination -hdet

/-- Equivalent form of the adjoint trace identity: `tr(Ad g) = tr(g) · tr(g⁻¹) - 1`. -/
theorem trace_adMat_eq_trace_mul_inv (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    (adMat g).trace = g.val.trace * (g⁻¹).val.trace - 1 := by
  rw [trace_inv_eq, ← sq, trace_adMat]

/-- **Multiplicative adjoint trace identity** (Paper X Lemma 6.6, `p_{gh} - 1`):
`tr(Ad g · Ad h) = (tr(g h))² - 1` for all `g, h ∈ SL₂(R)`. -/
theorem trace_adMat_mul (g h : Matrix.SpecialLinearGroup (Fin 2) R) :
    (adMat g * adMat h).trace = (g.val * h.val).trace ^ 2 - 1 := by
  rw [← map_mul, trace_adMat]
  rfl

end TraceIdentities

section BeltUnipotent

variable {R : Type*} [CommRing R]

/-- The standard upper-triangular unipotent belt element `α = !![1, 1; 0, 1] ∈ SL₂(R)`. -/
def beltUnipotent : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

@[simp]
theorem coe_beltUnipotent :
    (beltUnipotent (R := R)).val = !![1, 1; 0, 1] := rfl

theorem coe_beltUnipotent_inv :
    (beltUnipotent (R := R))⁻¹.val = !![1, -1; 0, 1] := by
  change Matrix.adjugate (beltUnipotent (R := R)).val = !![1, -1; 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [beltUnipotent, Matrix.adjugate_fin_two]

theorem trace_beltUnipotent : (beltUnipotent (R := R)).val.trace = 2 := by
  simp [beltUnipotent, Matrix.trace_fin_two]
  ring

theorem sqTrace_beltUnipotent : (beltUnipotent (R := R)).val.trace ^ 2 = 4 := by
  rw [trace_beltUnipotent]
  norm_num

/-- Multiplying `v ∈ SL₂(R)` on the right by `α = !![1, 1; 0, 1]` shifts its trace by `v₁₀`. -/
theorem trace_mul_beltUnipotent (v : Matrix.SpecialLinearGroup (Fin 2) R) :
    (v * beltUnipotent).val.trace = v.val.trace + v.val 1 0 := by
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Multiplying `v ∈ SL₂(R)` on the right by `α⁻¹ = !![1, -1; 0, 1]` shifts its trace by `-v₁₀`. -/
theorem trace_mul_beltUnipotent_inv (v : Matrix.SpecialLinearGroup (Fin 2) R) :
    (v * beltUnipotent⁻¹).val.trace = v.val.trace - v.val 1 0 := by
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- **Positive belt unipotent squared-trace difference** (Paper X Lemma 6.6, C.2(d)):
`tr(v α)² - tr(v)² = 2 tr(v) v₁₀ + v₁₀²`. -/
theorem belt_unipotent_diff_pos (v : Matrix.SpecialLinearGroup (Fin 2) R) :
    (v * beltUnipotent).val.trace ^ 2 - v.val.trace ^ 2 =
      2 * v.val.trace * v.val 1 0 + (v.val 1 0) ^ 2 := by
  rw [trace_mul_beltUnipotent]
  ring

/-- **Negative belt unipotent squared-trace difference** (Paper X Lemma 6.6, C.2(d)):
`tr(v α⁻¹)² - tr(v)² = -2 tr(v) v₁₀ + v₁₀²`. -/
theorem belt_unipotent_diff_neg (v : Matrix.SpecialLinearGroup (Fin 2) R) :
    (v * beltUnipotent⁻¹).val.trace ^ 2 - v.val.trace ^ 2 =
      -2 * v.val.trace * v.val 1 0 + (v.val 1 0) ^ 2 := by
  rw [trace_mul_beltUnipotent_inv]
  ring

/-- The symmetric second difference isolates `2 * v₁₀²`:
`tr(v α)² + tr(v α⁻¹)² - 2 tr(v)² = 2 v₁₀²`. -/
theorem belt_unipotent_second_diff (v : Matrix.SpecialLinearGroup (Fin 2) R) :
    (v * beltUnipotent).val.trace ^ 2 + (v * beltUnipotent⁻¹).val.trace ^ 2 -
      2 * v.val.trace ^ 2 = 2 * (v.val 1 0) ^ 2 := by
  linear_combination belt_unipotent_diff_pos v + belt_unipotent_diff_neg v

/-- **Belt eigenline stabilization** (Paper X l. 3508–3512, C.2(d)):
Over an integral domain `R` with `(2 : R) ≠ 0`, if `tr(v α)² = tr(v)²` and
`tr(v α⁻¹)² = tr(v)²`, then `v₁₀ = 0` (so `v` is upper-triangular). -/
theorem belt_fixes_eigenline_of_sqTrace_eq [IsDomain R] (h2 : (2 : R) ≠ 0)
    {v : Matrix.SpecialLinearGroup (Fin 2) R}
    (h : (v * beltUnipotent).val.trace ^ 2 = v.val.trace ^ 2 ∧
      (v * beltUnipotent⁻¹).val.trace ^ 2 = v.val.trace ^ 2) :
    v.val 1 0 = 0 := by
  have hsq : 2 * (v.val 1 0) ^ 2 = 0 := by
    rw [← belt_unipotent_second_diff v, h.1, h.2]
    ring
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left h2)

/-- `![1, 0]` is a fixed vector of `beltUnipotent`. -/
theorem beltUnipotent_mulVec_e0 :
    (beltUnipotent (R := R)).val *ᵥ ![1, 0] = ![1, 0] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Over an integral domain `R`, every eigenvector of `beltUnipotent` lies on the unique fixed line
`R · ![1, 0]`. -/
theorem beltUnipotent_eigenvector_snd_eq_zero [IsDomain R] {x : Fin 2 → R} {lam : R}
    (hx : (beltUnipotent (R := R)).val *ᵥ x = lam • x) : x 1 = 0 := by
  have h0 : x 0 + x 1 = lam * x 0 := by
    have := congrFun hx 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have h1 : x 1 = lam * x 1 := by
    have := congrFun hx 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  by_contra hne
  have hlam : lam = 1 := by
    have hmul : (lam - 1) * x 1 = 0 := by linear_combination -h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne)
  rw [hlam, one_mul] at h0
  exact hne (by linear_combination h0)

/-- An upper-triangular matrix `v ∈ SL₂(R)` preserves the eigenline `R · ![1, 0]`. -/
theorem mulVec_e0_of_lower_left_eq_zero {v : Matrix.SpecialLinearGroup (Fin 2) R}
    (hv : v.val 1 0 = 0) :
    v.val *ᵥ ![1, 0] = v.val 0 0 • ![1, 0] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv]

/-- Combined geometric statement of Paper X l. 3508–3512: under the belt squared-trace equalities
in an integral domain with `2 ≠ 0`, `v` stabilizes the unique fixed line `R · ![1, 0]` of `α`. -/
theorem belt_stabilizes_e0_of_sqTrace_eq [IsDomain R] (h2 : (2 : R) ≠ 0)
    {v : Matrix.SpecialLinearGroup (Fin 2) R}
    (h : (v * beltUnipotent).val.trace ^ 2 = v.val.trace ^ 2 ∧
      (v * beltUnipotent⁻¹).val.trace ^ 2 = v.val.trace ^ 2) :
    v.val *ᵥ ![1, 0] = v.val 0 0 • ![1, 0] :=
  mulVec_e0_of_lower_left_eq_zero (belt_fixes_eigenline_of_sqTrace_eq h2 h)

end BeltUnipotent

section GramRigidity

/-- **Spanning-set pencil test over any commutative ring** (C.2(c)):
if the adjoint matrices `adMat (v i)` span `M₃(R)` and `tr(c vᵢ)² = tr(vᵢ)²` for all `i`, then
`adMat c = 1`. -/
theorem adMat_eq_one_of_span_eq_top {R : Type*} [CommRing R] {ι : Type*}
    {v : ι → Matrix.SpecialLinearGroup (Fin 2) R}
    (hspan : Submodule.span R (Set.range (fun i => adMat (v i))) = ⊤)
    {c : Matrix.SpecialLinearGroup (Fin 2) R}
    (htr : ∀ i, (c * v i).val.trace ^ 2 = (v i).val.trace ^ 2) :
    adMat c = 1 := by
  apply ExoticS4.TraceFormRadical.sub_eq_zero_of_forall_trace_mul_eq
    (adMat c) 1 (Set.range (fun i => adMat (v i))) hspan
  rintro B ⟨i, rfl⟩
  rw [Matrix.one_mul, trace_adMat_mul, trace_adMat]
  have hi := htr i
  change (c.val * (v i).val).trace ^ 2 = (v i).val.trace ^ 2 at hi
  rw [hi]

/-- Over an integral domain `R`, if the adjoint matrices `adMat (v i)` span `M₃(R)` and
`tr(c vᵢ)² = tr(vᵢ)²` for all `i`, then `c = 1 ∨ c = -1`. -/
theorem eq_one_or_neg_one_of_span_eq_top {R : Type*} [CommRing R] [IsDomain R] {ι : Type*}
    {v : ι → Matrix.SpecialLinearGroup (Fin 2) R}
    (hspan : Submodule.span R (Set.range (fun i => adMat (v i))) = ⊤)
    {c : Matrix.SpecialLinearGroup (Fin 2) R}
    (htr : ∀ i, (c * v i).val.trace ^ 2 = (v i).val.trace ^ 2) :
    c = 1 ∨ c = -1 :=
  (adMat_eq_one_iff c).mp (adMat_eq_one_of_span_eq_top hspan htr)

/-- Identification of the `9 × 9` Gram matrix of `fun i => adMat (v i)` with the squared-trace
matrix `fun i j => tr(vᵢ vⱼ)² - 1` (Paper X Lemma 6.6). -/
theorem gramMatrix_adMat {K : Type*} [Field K]
    (v : Fin 9 → Matrix.SpecialLinearGroup (Fin 2) K) :
    ExoticS4.GramMatrix.gramMatrix (fun i => adMat (v i)) =
      Matrix.of (fun i j => (v i * v j).val.trace ^ 2 - 1) := by
  ext i j
  rw [ExoticS4.GramMatrix.gramMatrix_apply, Matrix.of_apply, trace_adMat_mul]
  rfl

/-- **Gram-determinant rigidity test for `adMat`** (Paper X Lemma 6.6, C.2(a)+(c)):
if 9 words `v : Fin 9 → SL₂(K)` over a field `K` have nonvanishing Gram determinant
`det (fun i j => (v i * v j).val.trace ^ 2 - 1) ≠ 0` and
`(c * v i).val.trace ^ 2 = (v i).val.trace ^ 2` for all `i`, then `adMat c = 1`. -/
theorem adMat_eq_one_of_gram_sqTrace {K : Type*} [Field K]
    {v : Fin 9 → Matrix.SpecialLinearGroup (Fin 2) K}
    (hdet : (Matrix.of fun i j => (v i * v j).val.trace ^ 2 - 1).det ≠ 0)
    {c : Matrix.SpecialLinearGroup (Fin 2) K}
    (htr : ∀ i, (c * v i).val.trace ^ 2 = (v i).val.trace ^ 2) :
    adMat c = 1 := by
  have hgram : (ExoticS4.GramMatrix.gramMatrix (fun i => adMat (v i))).det ≠ 0 := by
    rwa [gramMatrix_adMat]
  apply ExoticS4.GramMatrix.eq_one_of_gramMatrix_det_ne_zero
    (X := fun i => adMat (v i)) (by decide : (9 : ℕ) = 3 * 3) hgram
  intro Z hZ
  induction hZ using Submodule.span_induction with
  | mem W hW =>
    obtain ⟨i, rfl⟩ := hW
    rw [trace_adMat_mul, trace_adMat]
    have hi := htr i
    change (c.val * (v i).val).trace ^ 2 = (v i).val.trace ^ 2 at hi
    rw [hi]
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, Matrix.trace_add, Matrix.trace_add, hx, hy]
  | smul r y _ hy => rw [mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul, hy]

/-- **Gram-determinant rigidity test in `SL₂(K)`** (Paper X Lemma 6.6, C.2(a)+(c)):
if 9 words `v : Fin 9 → SL₂(K)` over a field `K` have nonvanishing Gram determinant
`det (fun i j => (v i * v j).val.trace ^ 2 - 1) ≠ 0` and
`(c * v i).val.trace ^ 2 = (v i).val.trace ^ 2` for all `i`, then `c = 1 ∨ c = -1`. -/
theorem eq_one_or_neg_one_of_gram_sqTrace {K : Type*} [Field K]
    {v : Fin 9 → Matrix.SpecialLinearGroup (Fin 2) K}
    (hdet : (Matrix.of fun i j => (v i * v j).val.trace ^ 2 - 1).det ≠ 0)
    {c : Matrix.SpecialLinearGroup (Fin 2) K}
    (htr : ∀ i, (c * v i).val.trace ^ 2 = (v i).val.trace ^ 2) :
    c = 1 ∨ c = -1 :=
  (adMat_eq_one_iff c).mp (adMat_eq_one_of_gram_sqTrace hdet htr)

/-- **Contradiction for a nontrivial unipotent belt against a spanning 9-tuple**
(Paper X Lemma 6.6, l. 3508–3512): over a field `K` with `(2 : K) ≠ 0`, 9 words with nonvanishing
Gram determinant cannot all satisfy the belt unipotent squared-trace equalities simultaneously,
because every `adMat (v i)` would be upper-triangular (killing entry `(2, 0)`). -/
theorem not_forall_belt_sqTrace_eq_of_gram_det_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {v : Fin 9 → Matrix.SpecialLinearGroup (Fin 2) K}
    (hdet : (Matrix.of fun i j => (v i * v j).val.trace ^ 2 - 1).det ≠ 0)
    (hbelt : ∀ i, (v i * beltUnipotent).val.trace ^ 2 = (v i).val.trace ^ 2 ∧
      (v i * beltUnipotent⁻¹).val.trace ^ 2 = (v i).val.trace ^ 2) :
    False := by
  have hgram : (ExoticS4.GramMatrix.gramMatrix (fun i => adMat (v i))).det ≠ 0 := by
    rwa [gramMatrix_adMat]
  have hspan : Submodule.span K (Set.range (fun i => adMat (v i))) = ⊤ :=
    ExoticS4.GramMatrix.span_eq_top_of_gramMatrix_det_ne_zero
      (X := fun i => adMat (v i)) (by decide : (9 : ℕ) = 3 * 3) hgram
  have hsingle : Matrix.single (0 : Fin 3) (2 : Fin 3) (1 : K) = 0 := by
    apply ExoticS4.TraceFormRadical.eq_zero_of_forall_trace_mul_eq_zero
      (Matrix.single (0 : Fin 3) (2 : Fin 3) (1 : K)) (Set.range (fun i => adMat (v i))) hspan
    rintro B ⟨i, rfl⟩
    rw [Matrix.trace_mul_comm, Matrix.trace_mul_single]
    have h10 : (v i).val 1 0 = 0 := belt_fixes_eigenline_of_sqTrace_eq h2 (hbelt i)
    simp [adMat, adMatVal, h10]
  have := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M 0 2) hsingle
  simp at this

end GramRigidity

end ExoticS4.AdjointSL2
