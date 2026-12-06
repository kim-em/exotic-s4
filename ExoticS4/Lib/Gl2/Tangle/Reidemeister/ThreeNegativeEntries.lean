/-
The six negative R3 coefficient comparisons (paper F l.1272–1283).
-/
module
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNegativeComparison
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNegativeCubeSupport

/-! # Negative R3 entries
Compute the actual Schur correction using the named circle cap and reflected pivot.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.ReidemeisterThree
open Equiv CategoryTheory
open scoped Web
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The incoming cap followed by the reflected inverse pivot has a single boundary term. -/
theorem negativeCapInverse_apply (w : Bool) (σ τ : Arcs → Bool) :
    ((circleProjection (P := P) (k := k) w 2).val ⬝
      (negativeFirstMatrix (P := P) (k := k) w).transpose) σ τ =
      -(Web.chi ((resolution w true false true).Adm σ ∧
        (resolution w true false false).Adm τ ∧ boundary σ = boundary τ) *
          (((P.r (σ (.inl (.inl 2))))⁻¹ : Rˣ) : R)) := by
  rw [Matrix.mul_apply]
  erw [Finset.sum_eq_single (boundary σ)]
  all_goals simp [circleProjection_apply, Matrix.transpose_apply,
    negativeFirstMatrix_apply, Web.chi, eq_comm]
  · split_ifs <;> simp_all [eq_comm]
  · exact fun h _ _ hh => (h hh).elim

private theorem boundary_normalExpand (w : Bool) (i : Fin 5) (σ : Fin 3 → Bool) :
    boundary (normalExpand w i σ) = σ := by
  rw [normalExpand_eq]
  decide +revert

private theorem negativeLeft_corner_states (σ : Fin 3 → Bool) :
    (resolution true false false true).Adm (normalExpand true 3 σ) ∧
    (resolution true true false true).Adm (normalExpand true 3 σ) ∧
    ((resolution true true false false).Adm (normalExpand true 0 σ) ↔ σ 1 = σ 2) := by
  simp only [Web.Adm, normalExpand_eq, resolution_next, resolution_out, Set.mem_range]
  decide +revert

private theorem negativeRight_corner_states (σ : Fin 3 → Bool) :
    (resolution false false false true).Adm (normalExpand false 2 σ) ∧
    (resolution false true false true).Adm (normalExpand false 2 σ) ∧
    ((resolution false true false false).Adm (normalExpand false 1 σ) ↔ σ 0 = σ 2) := by
  simp only [Web.Adm, normalExpand_eq, resolution_next, resolution_out, Set.mem_range]
  decide +revert

private theorem negativeRight_corner_colours (σ : Fin 3 → Bool) :
    normalExpand false 2 σ (.inl (.inl 1)) = σ 1 ∧
    normalExpand false 2 σ (.inl (.inl 2)) = σ 1 ∧
    normalExpand false 1 σ (.inl (.inr 0)) = σ 0 ∧
    normalExpand false 1 σ (.inl (.inr 2)) = σ 2 := by
  simp only [normalExpand_eq]
  decide +revert

/-- The left Schur corner has the negative common saddle coefficient. -/
theorem negativeLeftSchur_coefficient (σ : Fin 3 → Bool) :
    negativeSchurMatrix (P := P) (k := k) true 3 0
      (normalExpand true 3 σ) (normalExpand true 0 σ) =
      -(Web.chi (σ 1 = σ 2) * (P.r (σ 1) : R)) := by
  simp [negativeSchurMatrix, normalBits, negativeCubeMatrix_zero_001110,
    negativeTop_edge_val, negativeMiddle_edge_val]
  rw [Matrix.mul_assoc, Matrix.diagonal_mul, negativeCapInverse_apply]
  simp only [(negativeLeft_corner_states σ).1, (negativeLeft_corner_states σ).2.1,
    (negativeLeft_corner_states σ).2.2, boundary_normalExpand]
  by_cases h : σ 1 = σ 2 <;>
    simp [normalExpand_eq, normalColourLabels, normalArcNumber, Web.chi, h]

/-- The right Schur corner has the negative common saddle coefficient. -/
theorem negativeRightSchur_coefficient (σ : Fin 3 → Bool) :
    negativeSchurMatrix (P := P) (k := k) false 2 1
      (normalExpand false 2 σ) (normalExpand false 1 σ) =
      -(Web.chi (σ 0 = σ 2) * (P.r (σ 0) : R)) := by
  simp [negativeSchurMatrix, normalBits, negativeCubeMatrix_zero_001110,
    negativeTop_edge_val, negativeMiddle_edge_val]
  rw [Matrix.mul_assoc, Matrix.diagonal_mul, negativeCapInverse_apply]
  simp only [(negativeRight_corner_states σ).1, (negativeRight_corner_states σ).2.1,
    (negativeRight_corner_states σ).2.2, boundary_normalExpand]
  simp only [(negativeRight_corner_colours σ).1, (negativeRight_corner_colours σ).2.1,
    (negativeRight_corner_colours σ).2.2.1, (negativeRight_corner_colours σ).2.2.2]
  by_cases h : σ 0 = σ 2 <;> simp [Web.chi, h]

open Fin.NatCast in
private theorem finNine_cast_one : (↑(1 : ℕ) : Fin 9) = 1 := rfl

set_option maxHeartbeats 2000000 in
-- Six finite positions retain dependent cube-object types.
/-- All six raw negative Schur coefficients agree across the two braid words. -/
theorem negativeSchur_coefficient_eq (i j : Fin 5) (h : normalEdge j i)
    (σ : Fin 3 → Bool) :
    negativeSchurMatrix (P := P) (k := k) true i j
      (normalExpand true i σ) (normalExpand true j σ) =
    negativeSchurMatrix (P := P) (k := k) false i j
      (normalExpand false i σ) (normalExpand false j σ) := by
  fin_cases i <;> fin_cases j <;> norm_num [normalEdge] at h
  case' «2».«1» => conv_rhs => erw [negativeRightSchur_coefficient (P := P) (k := k) σ]
  case' «3».«0» => conv_lhs => erw [negativeLeftSchur_coefficient (P := P) (k := k) σ]
  all_goals simp [negativeSchurMatrix, normalBits, negativeCubeMatrix_zero_010101, negativeCubeMatrix_zero_000101,
    negativeCubeMatrix_zero_100011, negativeCubeMatrix_zero_100010,
    negativeCubeMatrix_zero_100001, negativeTop_edge_val, negativeMiddle_edge_val,
    negativeBottom_edge_val]
  all_goals simp only [Matrix.diagonal_apply]
  all_goals simp [normalExpand_eq, normalColourLabels, normalArcNumber, funext_iff,
    Sum.forall, Fin.forall_fin_succ, Fin.exists_fin_succ, Web.Adm, resolution_next,
    resolution_out, Set.mem_range, successor, smoothing, Equiv.swap_apply_def]
  all_goals simp only [finNine_cast_one, Matrix.cons_val_one, Matrix.cons_val_zero]
  all_goals simp [Web.chi, eq_comm]
  all_goals exact fun hn he => (hn he).elim

/-- The six coefficient computations identify the actual negative Schur differentials. -/
theorem negativeNormalReducedDifferential_eq (i j : Fin 5) :
    negativeNormalReducedDifferential (P := P) (k := k) true i j =
      negativeNormalReducedDifferential false i j :=
  negativeNormalReducedDifferential_ext (fun a b h => normalHom_ext (fun σ =>
    (negativeNormalReducedDifferential_apply true a b h σ σ).trans
      ((negativeSchur_coefficient_eq a b h σ).trans
        (negativeNormalReducedDifferential_apply false a b h σ σ).symm))) i j

end ExoticS4.Gl2.Tangle.ReidemeisterThree
