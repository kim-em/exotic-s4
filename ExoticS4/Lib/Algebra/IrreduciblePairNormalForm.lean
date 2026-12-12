/-
Normal form and trivial `PGL₂`-stabilizer for irreducible `SL₂` matrix pairs.
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

/-!
# Normal form for irreducible `SL₂` pairs

Blueprint `blueprint/notes-A-sec4-5.md`, item C7 (Paper X, Lemma 4.1(a), l.1877–1887).

Over a commutative ring `R`, given `M₁ = diag(λ, λ⁻¹) ∈ SL₂(R)` with `λ - λ⁻¹` a unit and
`M₂ ∈ SL₂(R)` with invertible upper-right entry `b = M₂ 0 1`:

* `trace_commutator_sub_two_diag`: `tr (M₁ M₂ M₁⁻¹ M₂⁻¹) - 2 = -(λ - λ⁻¹)² b c`, together with
  explicit formulas for `tr M₁`, `tr M₂`, and `tr (M₁ * M₂)`.
* `irreducible_iff_offDiag_ne_zero`, `irreducible_iff_trace_commutator_ne_two`: over a field `K`
  with `λ ≠ λ⁻¹`, `(M₁, M₂)` has no common eigenvector (equivalently, no common 1-dimensional
  invariant subspace) iff `b ≠ 0 ∧ c ≠ 0` iff `tr (M₁ M₂ M₁⁻¹ M₂⁻¹) ≠ 2`.
* `existsUnique_diag_normalForm`, `existsUnique_scalar_of_conjMat_normalForm`: there is a unique
  diagonal matrix `D = diag(u, 1) ∈ GL₂(R)` (and unique `P ∈ GL₂(R)` up to scalar scaling)
  fixing `M₁` under conjugation and normalizing `(D M₂ D⁻¹) 0 1 = 1`.
* `normalForm_entries_of_traces`, `eq_of_normalForm_of_traces_eq`,
  `existsUnique_diag_conj_of_traces_eq`: the entries of a normalized `M₂'` are uniquely determined
  by explicit algebraic formulas in `(λ, tr M₂', tr (M₁ * M₂'))`, so normalized pairs with the
  same traces are equal and pairs with invertible `0 1` entry and the same traces are uniquely
  `diag(u, 1)`-conjugate.
* `centralizer_eq_scalar`, `pgl2_stabilizer_trivial`: the `GL₂(R)`-centralizer of `(M₁, M₂)`
  consists solely of scalar matrices `α • 1` (`α : Rˣ`), and when `tr M₁` and `tr M₂` are
  regular (non-zerodivisors), any `P ∈ GL₂(R)` with `P M₁ P⁻¹ = ε₁ • M₁` and
  `P M₂ P⁻¹ = ε₂ • M₂` satisfies `ε₁ = 1`, `ε₂ = 1`, and `P = α • 1` (trivial `PGL₂`-stabilizer).
-/

@[expose] public section

open Matrix

namespace ExoticS4.IrreduciblePairNormalForm

section Setup

variable {R : Type*} [CommRing R]

/-- The diagonal `SL₂(R)` matrix `diag(lam, lam⁻¹)`. -/
def diagSL (lam : Rˣ) : SpecialLinearGroup (Fin 2) R :=
  ⟨!![(lam : R), 0; 0, ((lam⁻¹ : Rˣ) : R)], by simp [Matrix.det_fin_two]⟩

@[simp]
theorem coe_diagSL (lam : Rˣ) :
    (diagSL lam : Matrix (Fin 2) (Fin 2) R) = !![(lam : R), 0; 0, ((lam⁻¹ : Rˣ) : R)] :=
  rfl

@[simp]
theorem diagSL_inv (lam : Rˣ) : (diagSL lam)⁻¹ = diagSL lam⁻¹ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

/-- The diagonal `GL₂(R)` matrix `diag(u, v)`. -/
def diagGL (u v : Rˣ) : GeneralLinearGroup (Fin 2) R where
  val := !![(u : R), 0; 0, (v : R)]
  inv := !![((u⁻¹ : Rˣ) : R), 0; 0, ((v⁻¹ : Rˣ) : R)]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem coe_diagGL (u v : Rˣ) :
    (diagGL u v : Matrix (Fin 2) (Fin 2) R) = !![(u : R), 0; 0, (v : R)] :=
  rfl

@[simp]
theorem diagGL_inv (u v : Rˣ) : (diagGL u v)⁻¹ = diagGL u⁻¹ v⁻¹ := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem diagGL_mul (u₁ v₁ u₂ v₂ : Rˣ) :
    diagGL u₁ v₁ * diagGL u₂ v₂ = diagGL (u₁ * u₂) (v₁ * v₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem diagGL_one : diagGL (1 : Rˣ) 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The scalar `GL₂(R)` matrix `α • 1 = diag(α, α)`. -/
def scalarGL (α : Rˣ) : GeneralLinearGroup (Fin 2) R :=
  diagGL α α

theorem coe_scalarGL (α : Rˣ) :
    (scalarGL α : Matrix (Fin 2) (Fin 2) R) = (α : R) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [scalarGL]

theorem scalarGL_injective : Function.Injective (scalarGL (R := R)) := by
  intro α β h
  have h00 := congrArg (fun G : GeneralLinearGroup (Fin 2) R =>
    (G : Matrix (Fin 2) (Fin 2) R) 0 0) h
  exact Units.ext (by simpa [scalarGL] using h00)

/-- Conjugation of a `2 × 2` matrix by `P ∈ GL₂(R)`: `P * M * P⁻¹`. -/
def conjMat (P : GeneralLinearGroup (Fin 2) R) (M : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R :=
  (P : Matrix (Fin 2) (Fin 2) R) * M *
    ((P⁻¹ : GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)

theorem conjMat_def (P : GeneralLinearGroup (Fin 2) R) (M : Matrix (Fin 2) (Fin 2) R) :
    conjMat P M = (P : Matrix (Fin 2) (Fin 2) R) * M *
      ((P⁻¹ : GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) :=
  rfl

@[simp]
theorem conjMat_one (M : Matrix (Fin 2) (Fin 2) R) : conjMat 1 M = M := by
  simp [conjMat]

theorem conjMat_mul (P Q : GeneralLinearGroup (Fin 2) R) (M : Matrix (Fin 2) (Fin 2) R) :
    conjMat (P * Q) M = conjMat P (conjMat Q M) := by
  simp only [conjMat, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

theorem conjMat_mul_mat (P : GeneralLinearGroup (Fin 2) R) (A B : Matrix (Fin 2) (Fin 2) R) :
    conjMat P (A * B) = conjMat P A * conjMat P B := by
  have hinv : ((P⁻¹ : GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
      (P : Matrix (Fin 2) (Fin 2) R) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  simp only [conjMat, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((P⁻¹ : GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)
    (P : Matrix (Fin 2) (Fin 2) R), hinv, Matrix.one_mul]

@[simp]
theorem conjMat_scalarGL (α : Rˣ) (M : Matrix (Fin 2) (Fin 2) R) :
    conjMat (scalarGL α) M = M := by
  rw [conjMat, show (scalarGL α)⁻¹ = scalarGL α⁻¹ from diagGL_inv α α, coe_scalarGL, coe_scalarGL]
  simp [smul_smul]

theorem trace_conjMat (P : GeneralLinearGroup (Fin 2) R) (M : Matrix (Fin 2) (Fin 2) R) :
    (conjMat P M).trace = M.trace := by
  have hinv : ((P⁻¹ : GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
      (P : Matrix (Fin 2) (Fin 2) R) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [conjMat, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hinv, Matrix.one_mul]

theorem det_conjMat (P : GeneralLinearGroup (Fin 2) R) (M : Matrix (Fin 2) (Fin 2) R) :
    (conjMat P M).det = M.det := by
  have hinv : ((P⁻¹ : GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
      (P : Matrix (Fin 2) (Fin 2) R) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hdet : ((P⁻¹ : GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).det *
      (P : Matrix (Fin 2) (Fin 2) R).det = 1 := by
    rw [← Matrix.det_mul, hinv, Matrix.det_one]
  simp only [conjMat, Matrix.det_mul]
  linear_combination M.det * hdet

theorem conjMat_eq_iff (P : GeneralLinearGroup (Fin 2) R) (M N : Matrix (Fin 2) (Fin 2) R) :
    conjMat P M = N ↔
      (P : Matrix (Fin 2) (Fin 2) R) * M = N * (P : Matrix (Fin 2) (Fin 2) R) := by
  have hmul : (P : Matrix (Fin 2) (Fin 2) R) *
      ((P⁻¹ : GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hinv : ((P⁻¹ : GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
      (P : Matrix (Fin 2) (Fin 2) R) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  constructor
  · intro h
    rw [← h, conjMat, Matrix.mul_assoc, hinv, Matrix.mul_one]
  · intro h
    rw [conjMat, h, Matrix.mul_assoc, hmul, Matrix.mul_one]

/-- Explicit formula for conjugation by `diag(u, v)`. -/
theorem conjMat_diagGL (u v : Rˣ) (M : Matrix (Fin 2) (Fin 2) R) :
    conjMat (diagGL u v) M =
      !![M 0 0, (u : R) * M 0 1 * ((v⁻¹ : Rˣ) : R);
        (v : R) * M 1 0 * ((u⁻¹ : Rˣ) : R), M 1 1] := by
  have hu : (u : R) * M 0 0 * ((u⁻¹ : Rˣ) : R) = M 0 0 := by
    rw [mul_comm (u : R), mul_assoc, Units.mul_inv, mul_one]
  have hv : (v : R) * M 1 1 * ((v⁻¹ : Rˣ) : R) = M 1 1 := by
    rw [mul_comm (v : R), mul_assoc, Units.mul_inv, mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hu, hv]

theorem conjMat_diagGL_diagSL (u v lam : Rˣ) :
    conjMat (diagGL u v) (diagSL lam : Matrix (Fin 2) (Fin 2) R) = diagSL lam := by
  rw [conjMat_diagGL]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Conjugation action of `GL₂(R)` on `SL₂(R)`. -/
def conjSL (P : GeneralLinearGroup (Fin 2) R) (M : SpecialLinearGroup (Fin 2) R) :
    SpecialLinearGroup (Fin 2) R :=
  ⟨conjMat P (M : Matrix (Fin 2) (Fin 2) R), by rw [det_conjMat, M.prop]⟩

@[simp]
theorem coe_conjSL (P : GeneralLinearGroup (Fin 2) R) (M : SpecialLinearGroup (Fin 2) R) :
    (conjSL P M : Matrix (Fin 2) (Fin 2) R) = conjMat P (M : Matrix (Fin 2) (Fin 2) R) :=
  rfl

@[simp]
theorem conjSL_diagGL_diagSL (u v lam : Rˣ) :
    conjSL (diagGL u v) (diagSL lam) = diagSL lam :=
  Subtype.ext (conjMat_diagGL_diagSL u v lam)

theorem conjSL_mul (P Q : GeneralLinearGroup (Fin 2) R) (M : SpecialLinearGroup (Fin 2) R) :
    conjSL (P * Q) M = conjSL P (conjSL Q M) :=
  Subtype.ext (conjMat_mul P Q (M : Matrix (Fin 2) (Fin 2) R))

end Setup

/-! ### 1. Explicit traces and commutator-trace formula -/

section Traces

variable {R : Type*} [CommRing R]

/-- Trace of the diagonal matrix `diag(lam, lam⁻¹)`. -/
theorem trace_diagSL (lam : Rˣ) :
    (diagSL lam : Matrix (Fin 2) (Fin 2) R).trace = (lam : R) + ((lam⁻¹ : Rˣ) : R) := by
  simp [Matrix.trace_fin_two]

/-- Trace of a matrix in `SL₂(R)`. -/
theorem trace_sl2 (M : SpecialLinearGroup (Fin 2) R) :
    (M : Matrix (Fin 2) (Fin 2) R).trace =
      (M : Matrix (Fin 2) (Fin 2) R) 0 0 + (M : Matrix (Fin 2) (Fin 2) R) 1 1 := by
  simp [Matrix.trace_fin_two]

/-- Explicit formula for `tr (diag(lam, lam⁻¹) * M₂)`. -/
theorem trace_diagSL_mul (lam : Rˣ) (M₂ : SpecialLinearGroup (Fin 2) R) :
    ((diagSL lam * M₂ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).trace =
      (lam : R) * (M₂ : Matrix (Fin 2) (Fin 2) R) 0 0 +
        ((lam⁻¹ : Rˣ) : R) * (M₂ : Matrix (Fin 2) (Fin 2) R) 1 1 := by
  simp [Matrix.trace_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Commutator-trace identity for `M₁ = diag(lam, lam⁻¹)` and `M₂ ∈ SL₂(R)`:
`tr (M₁ M₂ M₁⁻¹ M₂⁻¹) - 2 = -(lam - lam⁻¹)² * M₂ 0 1 * M₂ 1 0`. -/
theorem trace_commutator_sub_two_diag (lam : Rˣ) (M₂ : SpecialLinearGroup (Fin 2) R) :
    ((diagSL lam * M₂ * (diagSL lam)⁻¹ * M₂⁻¹ : SpecialLinearGroup (Fin 2) R) :
        Matrix (Fin 2) (Fin 2) R).trace - 2 =
      -(((lam : R) - ((lam⁻¹ : Rˣ) : R)) ^ 2) *
        (M₂ : Matrix (Fin 2) (Fin 2) R) 0 1 * (M₂ : Matrix (Fin 2) (Fin 2) R) 1 0 := by
  have hdet := M₂.prop
  rw [Matrix.det_fin_two] at hdet
  have hlam : (lam : R) * ((lam⁻¹ : Rˣ) : R) = 1 := lam.mul_inv
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, diagSL_inv, coe_diagSL,
    Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination
    2 * hdet + (2 * (M₂ : Matrix (Fin 2) (Fin 2) R) 0 0 * (M₂ : Matrix (Fin 2) (Fin 2) R) 1 1 -
      2 * (M₂ : Matrix (Fin 2) (Fin 2) R) 0 1 * (M₂ : Matrix (Fin 2) (Fin 2) R) 1 0) * hlam

end Traces

/-! ### 2. Irreducibility over a field -/

section Irreducibility

variable {K : Type*} [Field K]

/-- Two `2 × 2` matrices share a nonzero common eigenvector in `Fin 2 → K`. -/
def HasCommonEigenvector (M₁ M₂ : Matrix (Fin 2) (Fin 2) K) : Prop :=
  ∃ v : Fin 2 → K, v ≠ 0 ∧ (∃ μ₁ : K, M₁ *ᵥ v = μ₁ • v) ∧ (∃ μ₂ : K, M₂ *ᵥ v = μ₂ • v)

/-- Two `2 × 2` matrices preserve a common 1-dimensional subspace of `Fin 2 → K`. -/
def HasCommonInvariantLine (M₁ M₂ : Matrix (Fin 2) (Fin 2) K) : Prop :=
  ∃ W : Submodule K (Fin 2 → K),
    (∃ v : Fin 2 → K, v ≠ 0 ∧ W = Submodule.span K {v}) ∧
    (∀ w ∈ W, M₁ *ᵥ w ∈ W) ∧ (∀ w ∈ W, M₂ *ᵥ w ∈ W)

/-- A pair `(M₁, M₂)` of `2 × 2` matrices is irreducible if it has no common eigenvector. -/
def IsIrreduciblePair (M₁ M₂ : Matrix (Fin 2) (Fin 2) K) : Prop :=
  ¬ HasCommonEigenvector M₁ M₂

theorem hasCommonEigenvector_iff_hasCommonInvariantLine (M₁ M₂ : Matrix (Fin 2) (Fin 2) K) :
    HasCommonEigenvector M₁ M₂ ↔ HasCommonInvariantLine M₁ M₂ := by
  constructor
  · rintro ⟨v, hv, ⟨μ₁, h₁⟩, ⟨μ₂, h₂⟩⟩
    refine ⟨Submodule.span K {v}, ⟨v, hv, rfl⟩, ?_, ?_⟩
    · intro w hw
      rw [Submodule.mem_span_singleton] at hw ⊢
      rcases hw with ⟨r, rfl⟩
      exact ⟨r * μ₁, by rw [Matrix.mulVec_smul, h₁, smul_smul]⟩
    · intro w hw
      rw [Submodule.mem_span_singleton] at hw ⊢
      rcases hw with ⟨r, rfl⟩
      exact ⟨r * μ₂, by rw [Matrix.mulVec_smul, h₂, smul_smul]⟩
  · rintro ⟨W, ⟨v, hv, rfl⟩, h₁, h₂⟩
    have hvW : v ∈ Submodule.span K {v} := Submodule.subset_span (Set.mem_singleton v)
    obtain ⟨μ₁, hμ₁⟩ := Submodule.mem_span_singleton.mp (h₁ v hvW)
    obtain ⟨μ₂, hμ₂⟩ := Submodule.mem_span_singleton.mp (h₂ v hvW)
    exact ⟨v, hv, ⟨μ₁, hμ₁.symm⟩, ⟨μ₂, hμ₂.symm⟩⟩

theorem isIrreduciblePair_iff_no_invariantLine (M₁ M₂ : Matrix (Fin 2) (Fin 2) K) :
    IsIrreduciblePair M₁ M₂ ↔ ¬ HasCommonInvariantLine M₁ M₂ := by
  rw [IsIrreduciblePair, hasCommonEigenvector_iff_hasCommonInvariantLine]

/-- Every eigenvector of `diag(lam, lam⁻¹)` with `lam ≠ lam⁻¹` lies on a coordinate axis. -/
theorem eigenvector_diagSL_cases {lam : Kˣ} (hlam : (lam : K) ≠ ((lam⁻¹ : Kˣ) : K))
    {v : Fin 2 → K} {μ : K}
    (hv : (diagSL lam : Matrix (Fin 2) (Fin 2) K) *ᵥ v = μ • v) :
    v 1 = 0 ∨ v 0 = 0 := by
  have h0 : (lam : K) * v 0 = μ * v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 0
  have h1 : ((lam⁻¹ : Kˣ) : K) * v 1 = μ * v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 1
  by_cases hv1 : v 1 = 0
  · exact Or.inl hv1
  · right
    have hμ : ((lam⁻¹ : Kˣ) : K) = μ := mul_right_cancel₀ hv1 h1
    have hsub : ((lam : K) - ((lam⁻¹ : Kˣ) : K)) * v 0 = 0 := by
      linear_combination h0 - v 0 * hμ
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hlam)

/-- For `M₁ = diag(lam, lam⁻¹)` with `lam ≠ lam⁻¹`, `(M₁, M₂)` has a common eigenvector iff at
least one off-diagonal entry of `M₂` vanishes. -/
theorem hasCommonEigenvector_diagSL_iff {lam : Kˣ} (hlam : (lam : K) ≠ ((lam⁻¹ : Kˣ) : K))
    (M₂ : Matrix (Fin 2) (Fin 2) K) :
    HasCommonEigenvector (diagSL lam : Matrix (Fin 2) (Fin 2) K) M₂ ↔
      M₂ 0 1 = 0 ∨ M₂ 1 0 = 0 := by
  constructor
  · rintro ⟨v, hv, ⟨μ₁, h₁⟩, ⟨μ₂, h₂⟩⟩
    rcases eigenvector_diagSL_cases hlam h₁ with hv1 | hv0
    · right
      have hv0 : v 0 ≠ 0 := fun h0 => hv (by ext i; fin_cases i <;> assumption)
      have hc : M₂ 1 0 * v 0 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1] using congrFun h₂ 1
      exact (mul_eq_zero.mp hc).resolve_right hv0
    · left
      have hv1 : v 1 ≠ 0 := fun h1 => hv (by ext i; fin_cases i <;> assumption)
      have hb : M₂ 0 1 * v 1 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv0] using congrFun h₂ 0
      exact (mul_eq_zero.mp hb).resolve_right hv1
  · rintro (hb | hc)
    · refine ⟨![0, 1], fun h => by simpa using congrFun h 1, ⟨((lam⁻¹ : Kˣ) : K), ?_⟩,
        ⟨M₂ 1 1, ?_⟩⟩
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hb]
    · refine ⟨![1, 0], fun h => by simpa using congrFun h 0, ⟨(lam : K), ?_⟩, ⟨M₂ 0 0, ?_⟩⟩
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc]

/-- Over a field `K` with `lam ≠ lam⁻¹`, `(diag(lam, lam⁻¹), M₂)` is irreducible iff both
off-diagonal entries of `M₂` are nonzero. -/
theorem irreducible_iff_offDiag_ne_zero {lam : Kˣ} (hlam : (lam : K) ≠ ((lam⁻¹ : Kˣ) : K))
    (M₂ : Matrix (Fin 2) (Fin 2) K) :
    IsIrreduciblePair (diagSL lam : Matrix (Fin 2) (Fin 2) K) M₂ ↔
      M₂ 0 1 ≠ 0 ∧ M₂ 1 0 ≠ 0 := by
  rw [IsIrreduciblePair, hasCommonEigenvector_diagSL_iff hlam, not_or]

/-- For `M₂ ∈ SL₂(K)` and `lam ≠ lam⁻¹`, both off-diagonal entries of `M₂` are nonzero iff
`tr (M₁ M₂ M₁⁻¹ M₂⁻¹) ≠ 2`. -/
theorem offDiag_ne_zero_iff_trace_commutator_ne_two {lam : Kˣ}
    (hlam : (lam : K) ≠ ((lam⁻¹ : Kˣ) : K)) (M₂ : SpecialLinearGroup (Fin 2) K) :
    ((M₂ : Matrix (Fin 2) (Fin 2) K) 0 1 ≠ 0 ∧ (M₂ : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0) ↔
      ((diagSL lam * M₂ * (diagSL lam)⁻¹ * M₂⁻¹ : SpecialLinearGroup (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K).trace ≠ 2 := by
  have hlam' : (lam : K) - (lam : K)⁻¹ ≠ 0 := by
    simpa using sub_ne_zero.mpr hlam
  rw [show ((diagSL lam * M₂ * (diagSL lam)⁻¹ * M₂⁻¹ : SpecialLinearGroup (Fin 2) K) :
      Matrix (Fin 2) (Fin 2) K).trace ≠ 2 ↔
    ((diagSL lam * M₂ * (diagSL lam)⁻¹ * M₂⁻¹ : SpecialLinearGroup (Fin 2) K) :
      Matrix (Fin 2) (Fin 2) K).trace - 2 ≠ 0 from sub_ne_zero.symm,
    trace_commutator_sub_two_diag]
  simp [mul_eq_zero, not_or, hlam']

/-- Over a field `K` with `lam ≠ lam⁻¹`, `(diag(lam, lam⁻¹), M₂)` is irreducible iff
`tr (M₁ M₂ M₁⁻¹ M₂⁻¹) ≠ 2`. -/
theorem irreducible_iff_trace_commutator_ne_two {lam : Kˣ}
    (hlam : (lam : K) ≠ ((lam⁻¹ : Kˣ) : K)) (M₂ : SpecialLinearGroup (Fin 2) K) :
    IsIrreduciblePair (diagSL lam : Matrix (Fin 2) (Fin 2) K) (M₂ : Matrix (Fin 2) (Fin 2) K) ↔
      ((diagSL lam * M₂ * (diagSL lam)⁻¹ * M₂⁻¹ : SpecialLinearGroup (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K).trace ≠ 2 := by
  rw [irreducible_iff_offDiag_ne_zero hlam, offDiag_ne_zero_iff_trace_commutator_ne_two hlam]

end Irreducibility

/-! ### 3. Diagonal normal form and uniqueness -/

section NormalForm

variable {R : Type*} [CommRing R]

/-- Any matrix commuting with `diag(lam, lam⁻¹)` when `lam - lam⁻¹` is a unit is diagonal. -/
theorem offDiag_eq_zero_of_commute_diagSL {lam : Rˣ}
    (hδ : IsUnit ((lam : R) - ((lam⁻¹ : Rˣ) : R))) {P : Matrix (Fin 2) (Fin 2) R}
    (hcomm : P * (diagSL lam : Matrix (Fin 2) (Fin 2) R) =
      (diagSL lam : Matrix (Fin 2) (Fin 2) R) * P) :
    P 0 1 = 0 ∧ P 1 0 = 0 := by
  have h01 : P 0 1 * ((lam⁻¹ : Rˣ) : R) = (lam : R) * P 0 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hcomm 0) 1
  have h10 : P 1 0 * (lam : R) = ((lam⁻¹ : Rˣ) : R) * P 1 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hcomm 1) 0
  have h01' : ((lam : R) - ((lam⁻¹ : Rˣ) : R)) * P 0 1 = 0 := by linear_combination -h01
  have h10' : ((lam : R) - ((lam⁻¹ : Rˣ) : R)) * P 1 0 = 0 := by linear_combination h10
  exact ⟨hδ.mul_right_eq_zero.mp h01', hδ.mul_right_eq_zero.mp h10'⟩

/-- Every `P ∈ GL₂(R)` commuting with `diag(lam, lam⁻¹)` (`lam - lam⁻¹` a unit) is diagonal. -/
theorem exists_diagGL_of_commute_diagSL {lam : Rˣ}
    (hδ : IsUnit ((lam : R) - ((lam⁻¹ : Rˣ) : R))) {P : GeneralLinearGroup (Fin 2) R}
    (hcomm : (P : Matrix (Fin 2) (Fin 2) R) * (diagSL lam : Matrix (Fin 2) (Fin 2) R) =
      (diagSL lam : Matrix (Fin 2) (Fin 2) R) * (P : Matrix (Fin 2) (Fin 2) R)) :
    ∃ u v : Rˣ, P = diagGL u v := by
  obtain ⟨h01, h10⟩ := offDiag_eq_zero_of_commute_diagSL hδ hcomm
  let Q : Matrix (Fin 2) (Fin 2) R :=
    ((P⁻¹ : GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)
  have hPQ : (P : Matrix (Fin 2) (Fin 2) R) * Q = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h00 : (P : Matrix (Fin 2) (Fin 2) R) 0 0 * Q 0 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h01] using congrFun (congrFun hPQ 0) 0
  have h11 : (P : Matrix (Fin 2) (Fin 2) R) 1 1 * Q 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h10] using congrFun (congrFun hPQ 1) 1
  refine ⟨⟨(P : Matrix (Fin 2) (Fin 2) R) 0 0, Q 0 0, h00, by rw [mul_comm, h00]⟩,
    ⟨(P : Matrix (Fin 2) (Fin 2) R) 1 1, Q 1 1, h11, by rw [mul_comm, h11]⟩, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10]

/-- Existence and uniqueness of the diagonal normalizer `D = diag(u, 1) ∈ GL₂(R)`: when
`M₂ 0 1` is a unit, there is a unique `u : Rˣ` such that `diag(u, 1)` fixes `diag(lam, lam⁻¹)`
and conjugates `M₂` to have upper-right entry `1`. -/
theorem existsUnique_diag_normalForm (lam : Rˣ) (M₂ : SpecialLinearGroup (Fin 2) R)
    (hb : IsUnit ((M₂ : Matrix (Fin 2) (Fin 2) R) 0 1)) :
    ∃! u : Rˣ,
      conjSL (diagGL u 1) (diagSL lam) = diagSL lam ∧
      (conjSL (diagGL u 1) M₂ : Matrix (Fin 2) (Fin 2) R) 0 1 = 1 := by
  refine ⟨hb.unit⁻¹, ⟨conjSL_diagGL_diagSL _ _ _, ?_⟩, ?_⟩
  · simp [conjSL, conjMat_diagGL, IsUnit.unit_spec]
  · rintro u ⟨_, hu⟩
    have hmul : (u : R) * (hb.unit : R) = 1 := by
      simpa [conjSL, conjMat_diagGL, IsUnit.unit_spec] using hu
    apply Units.ext
    calc
      (u : R) = ((u : R) * (hb.unit : R)) * ((hb.unit⁻¹ : Rˣ) : R) := by
        rw [mul_assoc, Units.mul_inv, mul_one]
      _ = ((hb.unit⁻¹ : Rˣ) : R) := by rw [hmul, one_mul]

/-- Uniqueness up to scalar scaling in `GL₂(R)`: when `lam - lam⁻¹` and `M₂ 0 1` are units, any
`P ∈ GL₂(R)` fixing `diag(lam, lam⁻¹)` and normalizing `(P M₂ P⁻¹) 0 1 = 1` equals
`scalarGL α * diagGL hb.unit⁻¹ 1` for a unique `α : Rˣ`. -/
theorem existsUnique_scalar_of_conjMat_normalForm {lam : Rˣ}
    (hδ : IsUnit ((lam : R) - ((lam⁻¹ : Rˣ) : R)))
    {M₂ : SpecialLinearGroup (Fin 2) R}
    (hb : IsUnit ((M₂ : Matrix (Fin 2) (Fin 2) R) 0 1))
    {P : GeneralLinearGroup (Fin 2) R}
    (hfix : conjSL P (diagSL lam) = diagSL lam)
    (h01 : (conjSL P M₂ : Matrix (Fin 2) (Fin 2) R) 0 1 = 1) :
    ∃! α : Rˣ, P = scalarGL α * diagGL hb.unit⁻¹ 1 := by
  have hcomm := (conjMat_eq_iff P _ _).mp (congrArg Subtype.val hfix)
  obtain ⟨u, v, rfl⟩ := exists_diagGL_of_commute_diagSL hδ hcomm
  have huv : (u : R) * (hb.unit : R) * ((v⁻¹ : Rˣ) : R) = 1 := by
    simpa [conjSL, conjMat_diagGL, IsUnit.unit_spec] using h01
  have hu : u = v * hb.unit⁻¹ := by
    apply Units.ext
    calc
      (u : R) = (u : R) * (hb.unit : R) * ((v⁻¹ : Rˣ) : R) * (v : R) *
          ((hb.unit⁻¹ : Rˣ) : R) := by
        rw [mul_assoc ((u : R) * (hb.unit : R)), Units.inv_mul, mul_one, mul_assoc,
          Units.mul_inv, mul_one]
      _ = (v : R) * ((hb.unit⁻¹ : Rˣ) : R) := by rw [huv, one_mul]
  refine ⟨v, by simp [scalarGL, hu], ?_⟩
  intro α hα
  rw [scalarGL, diagGL_mul, mul_one] at hα
  have h11 := congrArg (fun G : GeneralLinearGroup (Fin 2) R =>
    (G : Matrix (Fin 2) (Fin 2) R) 1 1) hα
  exact Units.ext (by simpa using h11.symm)

/-! ### 4. Recovery of entries from traces and conjugacy rigidity -/

/-- When `lam - lam⁻¹` is a unit and `M₂ ∈ SL₂(R)` is normalized (`M₂ 0 1 = 1`), its entries
`M₂ 0 0`, `M₂ 1 1`, and `M₂ 1 0` are given by explicit algebraic formulas in
`(lam, tr M₂, tr (diag(lam, lam⁻¹) * M₂))`. -/
theorem normalForm_entries_of_traces {lam : Rˣ}
    (hδ : IsUnit ((lam : R) - ((lam⁻¹ : Rˣ) : R)))
    {M₂ : SpecialLinearGroup (Fin 2) R}
    (h01 : (M₂ : Matrix (Fin 2) (Fin 2) R) 0 1 = 1) :
    let t₂ := (M₂ : Matrix (Fin 2) (Fin 2) R).trace
    let t₁₂ := ((diagSL lam * M₂ : SpecialLinearGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R).trace
    let δinv : R := ((hδ.unit⁻¹ : Rˣ) : R)
    (M₂ : Matrix (Fin 2) (Fin 2) R) 0 0 = δinv * (t₁₂ - ((lam⁻¹ : Rˣ) : R) * t₂) ∧
    (M₂ : Matrix (Fin 2) (Fin 2) R) 1 1 = δinv * ((lam : R) * t₂ - t₁₂) ∧
    (M₂ : Matrix (Fin 2) (Fin 2) R) 1 0 =
      (δinv * (t₁₂ - ((lam⁻¹ : Rˣ) : R) * t₂)) * (δinv * ((lam : R) * t₂ - t₁₂)) - 1 := by
  intro t₂ t₁₂ δinv
  have ht₂ := trace_sl2 M₂
  have ht₁₂ := trace_diagSL_mul lam M₂
  have hδinv : δinv * ((lam : R) - ((lam⁻¹ : Rˣ) : R)) = 1 := by
    simp [δinv]
  have ha : (M₂ : Matrix (Fin 2) (Fin 2) R) 0 0 = δinv * (t₁₂ - ((lam⁻¹ : Rˣ) : R) * t₂) := by
    have hlin : ((lam : R) - ((lam⁻¹ : Rˣ) : R)) * (M₂ : Matrix (Fin 2) (Fin 2) R) 0 0 =
        t₁₂ - ((lam⁻¹ : Rˣ) : R) * t₂ := by
      linear_combination -ht₁₂ + ((lam⁻¹ : Rˣ) : R) * ht₂
    linear_combination -(M₂ : Matrix (Fin 2) (Fin 2) R) 0 0 * hδinv + δinv * hlin
  have hd : (M₂ : Matrix (Fin 2) (Fin 2) R) 1 1 = δinv * ((lam : R) * t₂ - t₁₂) := by
    have hlin : ((lam : R) - ((lam⁻¹ : Rˣ) : R)) * (M₂ : Matrix (Fin 2) (Fin 2) R) 1 1 =
        (lam : R) * t₂ - t₁₂ := by
      linear_combination ht₁₂ - (lam : R) * ht₂
    linear_combination -(M₂ : Matrix (Fin 2) (Fin 2) R) 1 1 * hδinv + δinv * hlin
  have hdet := M₂.prop
  rw [Matrix.det_fin_two, h01, one_mul] at hdet
  have hc : (M₂ : Matrix (Fin 2) (Fin 2) R) 1 0 =
      (M₂ : Matrix (Fin 2) (Fin 2) R) 0 0 * (M₂ : Matrix (Fin 2) (Fin 2) R) 1 1 - 1 := by
    linear_combination -hdet
  exact ⟨ha, hd, by rw [hc, ha, hd]⟩

/-- Two normalized matrices in `SL₂(R)` with the same `(tr M₂, tr (diag(lam, lam⁻¹) * M₂))`
are equal whenever `lam - lam⁻¹` is a unit. -/
theorem eq_of_normalForm_of_traces_eq {lam : Rˣ}
    (hδ : IsUnit ((lam : R) - ((lam⁻¹ : Rˣ) : R)))
    {M₂ M₂' : SpecialLinearGroup (Fin 2) R}
    (h01 : (M₂ : Matrix (Fin 2) (Fin 2) R) 0 1 = 1)
    (h01' : (M₂' : Matrix (Fin 2) (Fin 2) R) 0 1 = 1)
    (htr₂ : (M₂ : Matrix (Fin 2) (Fin 2) R).trace = (M₂' : Matrix (Fin 2) (Fin 2) R).trace)
    (htr₁₂ : ((diagSL lam * M₂ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).trace =
      ((diagSL lam * M₂' : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).trace) :
    M₂ = M₂' := by
  obtain ⟨ha, hd, hc⟩ := normalForm_entries_of_traces hδ h01
  obtain ⟨ha', hd', hc'⟩ := normalForm_entries_of_traces hδ h01'
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp
  · rw [ha, ha', htr₂, htr₁₂]
  · rw [h01, h01']
  · rw [hc, hc', htr₂, htr₁₂]
  · rw [hd, hd', htr₂, htr₁₂]

/-- Conjugacy rigidity: two `SL₂(R)` matrices with invertible upper-right entry and the same
`(tr M₂, tr (diag(lam, lam⁻¹) * M₂))` are conjugated by a unique `diag(u, 1) ∈ GL₂(R)` (which
also fixes `diag(lam, lam⁻¹)`). -/
theorem existsUnique_diag_conj_of_traces_eq {lam : Rˣ}
    (hδ : IsUnit ((lam : R) - ((lam⁻¹ : Rˣ) : R)))
    {M₂ M₂' : SpecialLinearGroup (Fin 2) R}
    (hb : IsUnit ((M₂ : Matrix (Fin 2) (Fin 2) R) 0 1))
    (hb' : IsUnit ((M₂' : Matrix (Fin 2) (Fin 2) R) 0 1))
    (htr₂ : (M₂ : Matrix (Fin 2) (Fin 2) R).trace = (M₂' : Matrix (Fin 2) (Fin 2) R).trace)
    (htr₁₂ : ((diagSL lam * M₂ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).trace =
      ((diagSL lam * M₂' : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).trace) :
    ∃! u : Rˣ,
      conjSL (diagGL u 1) (diagSL lam) = diagSL lam ∧ conjSL (diagGL u 1) M₂ = M₂' := by
  have hnorm_eq : conjSL (diagGL hb.unit⁻¹ 1) M₂ = conjSL (diagGL hb'.unit⁻¹ 1) M₂' := by
    apply eq_of_normalForm_of_traces_eq hδ
    · simp [conjSL, conjMat_diagGL, IsUnit.unit_spec]
    · simp [conjSL, conjMat_diagGL, IsUnit.unit_spec]
    · simp [conjSL, trace_conjMat, htr₂]
    · have hprod : ∀ (u : Rˣ) (N : SpecialLinearGroup (Fin 2) R),
          ((diagSL lam * conjSL (diagGL u 1) N : SpecialLinearGroup (Fin 2) R) :
            Matrix (Fin 2) (Fin 2) R).trace =
          ((diagSL lam * N : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).trace := by
        intro u N
        calc
          ((diagSL lam * conjSL (diagGL u 1) N : SpecialLinearGroup (Fin 2) R) :
              Matrix (Fin 2) (Fin 2) R).trace =
            (conjMat (diagGL u 1) (diagSL lam : Matrix (Fin 2) (Fin 2) R) *
              conjMat (diagGL u 1) (N : Matrix (Fin 2) (Fin 2) R)).trace := by
            simp only [SpecialLinearGroup.coe_mul, coe_conjSL, conjMat_diagGL_diagSL]
          _ = (conjMat (diagGL u 1) ((diagSL lam : Matrix (Fin 2) (Fin 2) R) *
                (N : Matrix (Fin 2) (Fin 2) R))).trace := by
            rw [← conjMat_mul_mat]
          _ = ((diagSL lam * N : SpecialLinearGroup (Fin 2) R) :
                Matrix (Fin 2) (Fin 2) R).trace := by
            rw [trace_conjMat]; rfl
      rw [hprod, hprod, htr₁₂]
  refine ⟨hb'.unit * hb.unit⁻¹, ⟨conjSL_diagGL_diagSL _ _ _, ?_⟩, ?_⟩
  · calc
      conjSL (diagGL (hb'.unit * hb.unit⁻¹) 1) M₂ =
          conjSL (diagGL hb'.unit 1 * diagGL hb.unit⁻¹ 1) M₂ := by simp
      _ = conjSL (diagGL hb'.unit 1) (conjSL (diagGL hb'.unit⁻¹ 1) M₂') := by
        rw [conjSL_mul, hnorm_eq]
      _ = M₂' := by
        rw [← conjSL_mul]; apply Subtype.ext; simp [conjSL]
  · rintro u ⟨_, hu⟩
    have h01 := congrArg (fun N : SpecialLinearGroup (Fin 2) R =>
      (N : Matrix (Fin 2) (Fin 2) R) 0 1) hu
    have hmul : (u : R) * (hb.unit : R) = (hb'.unit : R) := by
      simpa [conjSL, conjMat_diagGL, IsUnit.unit_spec] using h01
    apply Units.ext
    calc
      (u : R) = ((u : R) * (hb.unit : R)) * ((hb.unit⁻¹ : Rˣ) : R) := by
        rw [mul_assoc, Units.mul_inv, mul_one]
      _ = (hb'.unit : R) * ((hb.unit⁻¹ : Rˣ) : R) := by rw [hmul]

end NormalForm

/-! ### 5. Scalar centralizer and trivial `PGL₂`-stabilizer -/

section Stabilizer

variable {R : Type*} [CommRing R]

/-- Centralizer rigidity: if `P ∈ GL₂(R)` commutes with `M₁ = diag(lam, lam⁻¹)` (`lam - lam⁻¹`
a unit) and with `M₂` having at least one invertible off-diagonal entry, then `P = α • 1` for a
unique unit `α : Rˣ`. -/
theorem centralizer_eq_scalar {lam : Rˣ}
    (hδ : IsUnit ((lam : R) - ((lam⁻¹ : Rˣ) : R)))
    {M₂ : Matrix (Fin 2) (Fin 2) R}
    (hoff : IsUnit (M₂ 0 1) ∨ IsUnit (M₂ 1 0))
    {P : GeneralLinearGroup (Fin 2) R}
    (h1 : (P : Matrix (Fin 2) (Fin 2) R) * (diagSL lam : Matrix (Fin 2) (Fin 2) R) =
      (diagSL lam : Matrix (Fin 2) (Fin 2) R) * (P : Matrix (Fin 2) (Fin 2) R))
    (h2 : (P : Matrix (Fin 2) (Fin 2) R) * M₂ = M₂ * (P : Matrix (Fin 2) (Fin 2) R)) :
    ∃! α : Rˣ, P = scalarGL α := by
  obtain ⟨u, v, rfl⟩ := exists_diagGL_of_commute_diagSL hδ h1
  have huv : u = v := by
    rcases hoff with hb | hc
    · have h01 : (u : R) * M₂ 0 1 = M₂ 0 1 * (v : R) := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h2 0) 1
      have hsub : M₂ 0 1 * ((u : R) - (v : R)) = 0 := by linear_combination h01
      exact Units.ext (sub_eq_zero.mp (hb.mul_right_eq_zero.mp hsub))
    · have h10 : (v : R) * M₂ 1 0 = M₂ 1 0 * (u : R) := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h2 1) 0
      have hsub : M₂ 1 0 * ((u : R) - (v : R)) = 0 := by linear_combination -h10
      exact Units.ext (sub_eq_zero.mp (hc.mul_right_eq_zero.mp hsub))
  refine ⟨u, by simp [scalarGL, huv], fun α hα =>
    scalarGL_injective (by simpa [scalarGL, huv] using hα.symm)⟩

/-- Matrix-equation form of `centralizer_eq_scalar`: `P = (α : R) • 1` for a unique `α : Rˣ`. -/
theorem centralizer_eq_smul_one {lam : Rˣ}
    (hδ : IsUnit ((lam : R) - ((lam⁻¹ : Rˣ) : R)))
    {M₂ : Matrix (Fin 2) (Fin 2) R}
    (hoff : IsUnit (M₂ 0 1) ∨ IsUnit (M₂ 1 0))
    {P : GeneralLinearGroup (Fin 2) R}
    (h1 : (P : Matrix (Fin 2) (Fin 2) R) * (diagSL lam : Matrix (Fin 2) (Fin 2) R) =
      (diagSL lam : Matrix (Fin 2) (Fin 2) R) * (P : Matrix (Fin 2) (Fin 2) R))
    (h2 : (P : Matrix (Fin 2) (Fin 2) R) * M₂ = M₂ * (P : Matrix (Fin 2) (Fin 2) R)) :
    ∃! α : Rˣ, (P : Matrix (Fin 2) (Fin 2) R) = (α : R) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  obtain ⟨α, hα, huniq⟩ := centralizer_eq_scalar hδ hoff h1 h2
  exact ⟨α, by rw [hα, coe_scalarGL], fun β hβ => huniq β (Units.ext (by rw [hβ, coe_scalarGL]))⟩

/-- If `P M P⁻¹ = ε • M` and `tr M` is regular (a non-zerodivisor), then `ε = 1`. -/
theorem scalar_eq_one_of_conjMat_smul {P : GeneralLinearGroup (Fin 2) R}
    {M : Matrix (Fin 2) (Fin 2) R} {ε : R}
    (htr : IsRegular M.trace) (h : conjMat P M = ε • M) :
    ε = 1 := by
  have htr_eq : ε * M.trace = 1 * M.trace := by
    calc
      ε * M.trace = (ε • M).trace := by rw [Matrix.trace_smul, smul_eq_mul]
      _ = M.trace := by rw [← h, trace_conjMat]
      _ = 1 * M.trace := (one_mul _).symm
  exact htr.right htr_eq

/-- Trivial `PGL₂`-stabilizer (Paper X, Lemma 4.1(a), l.1877–1887): if `P ∈ GL₂(R)` conjugates
`M₁ = diag(lam, lam⁻¹)` to `ε₁ • M₁` and `M₂` to `ε₂ • M₂`, where `lam - lam⁻¹` is a unit,
at least one off-diagonal entry of `M₂` is a unit, and `tr M₁`, `tr M₂` are regular
(non-zerodivisors), then `ε₁ = 1`, `ε₂ = 1`, and `P = α • 1` for a unique unit `α : Rˣ`. -/
theorem pgl2_stabilizer_trivial {lam : Rˣ}
    (hδ : IsUnit ((lam : R) - ((lam⁻¹ : Rˣ) : R)))
    {M₂ : Matrix (Fin 2) (Fin 2) R}
    (hoff : IsUnit (M₂ 0 1) ∨ IsUnit (M₂ 1 0))
    (htr₁ : IsRegular (diagSL lam : Matrix (Fin 2) (Fin 2) R).trace)
    (htr₂ : IsRegular M₂.trace)
    {P : GeneralLinearGroup (Fin 2) R} {ε₁ ε₂ : R}
    (h1 : conjMat P (diagSL lam : Matrix (Fin 2) (Fin 2) R) =
      ε₁ • (diagSL lam : Matrix (Fin 2) (Fin 2) R))
    (h2 : conjMat P M₂ = ε₂ • M₂) :
    ε₁ = 1 ∧ ε₂ = 1 ∧ ∃! α : Rˣ, P = scalarGL α := by
  have hε₁ := scalar_eq_one_of_conjMat_smul htr₁ h1
  have hε₂ := scalar_eq_one_of_conjMat_smul htr₂ h2
  rw [hε₁, one_smul] at h1
  rw [hε₂, one_smul] at h2
  exact ⟨hε₁, hε₂, centralizer_eq_scalar hδ hoff
    ((conjMat_eq_iff P _ _).mp h1) ((conjMat_eq_iff P _ _).mp h2)⟩

/-- Unit-trace specialization of `pgl2_stabilizer_trivial`, matching the localization locus of
Paper X, Lemma 4.1(a) where `t₁ = (tr M₁)²` and `t₂ = (tr M₂)²` are inverted. -/
theorem pgl2_stabilizer_trivial_of_isUnit_trace {lam : Rˣ}
    (hδ : IsUnit ((lam : R) - ((lam⁻¹ : Rˣ) : R)))
    {M₂ : Matrix (Fin 2) (Fin 2) R}
    (hoff : IsUnit (M₂ 0 1) ∨ IsUnit (M₂ 1 0))
    (htr₁ : IsUnit (diagSL lam : Matrix (Fin 2) (Fin 2) R).trace)
    (htr₂ : IsUnit M₂.trace)
    {P : GeneralLinearGroup (Fin 2) R} {ε₁ ε₂ : R}
    (h1 : conjMat P (diagSL lam : Matrix (Fin 2) (Fin 2) R) =
      ε₁ • (diagSL lam : Matrix (Fin 2) (Fin 2) R))
    (h2 : conjMat P M₂ = ε₂ • M₂) :
    ε₁ = 1 ∧ ε₂ = 1 ∧ ∃! α : Rˣ, P = scalarGL α :=
  pgl2_stabilizer_trivial hδ hoff htr₁.isRegular htr₂.isRegular h1 h2

end Stabilizer

end ExoticS4.IrreduciblePairNormalForm
