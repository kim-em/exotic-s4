module

public import ExoticS4.Certificate.Quartic
public import ExoticS4.Paper.Characters.QuarticFiber
public import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# The matching quartic and its invariants

The quartic in the second conic coordinate gives the generic fibre over the first
coordinate line (X 1213–1252).
-/

@[expose] public section

open Polynomial TauCeti
open scoped Matrix

namespace ExoticS4.Characters.External

open ExoticS4.Certificate

variable {k F : Type*} [Field k] [Field F]

private theorem map_matrix (φ : k →+* F) (q : k) :
    (M q).map φ = M (φ q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, map_inv₀]

/-- The entries of the inverse conic matrix commute with field extension (X 1221–1223). -/
theorem map_inv_matrix_entry (φ : k →+* F) (q : k) (i j : Fin 2) :
    φ ((M q)⁻¹ i j) = (M (φ q))⁻¹ i j :=
  congrArg (fun A : Matrix (Fin 2) (Fin 2) F ↦ A i j)
    ((Matrix.map_nonsing_inv φ (M q)).trans (congrArg Inv.inv (map_matrix φ q)))

/-- The quartic on the chosen base fibre (X 1221–1225). -/
noncomputable def quarticAt (q Q h H' t : k) : BinaryQuartic k :=
  ![a₄ q Q h H' t, a₃ q Q h H' t, a₂ q Q h H' t, a₁ q Q h H' t, a₀ q Q h H' t]

/-- The `j`-invariant `1728 · 4I³/(4I³ - J₄²) ∈ k(T)` of the Jacobian of the generic fibre
`(U Z)² = F(U)` of the matching surface over the `T`-line (X 1251–1252), for parameters
`q, Q, h, H' ∈ k`. -/
noncomputable def jInvariant (q Q h H' : k) : RatFunc k :=
  1728 * (4 * invI (RatFunc.C q) (RatFunc.C Q) (RatFunc.C h) (RatFunc.C H') RatFunc.X ^ 3) /
    (4 * invI (RatFunc.C q) (RatFunc.C Q) (RatFunc.C h) (RatFunc.C H') RatFunc.X ^ 3 -
      invJ (RatFunc.C q) (RatFunc.C Q) (RatFunc.C h) (RatFunc.C H') RatFunc.X ^ 2)

/-- The binary quartic `F_T(U)` over the rational `T`-line (X 1221–1225). -/
noncomputable def matchingQuartic (q Q h H' : k) : BinaryQuartic (RatFunc k) :=
  quarticAt (RatFunc.C q) (RatFunc.C Q) (RatFunc.C h) (RatFunc.C H') RatFunc.X

/-- The quadratic invariant is the matching formula of X 1224–1225. -/
theorem quarticAt_invI (q Q h H' t : k) :
    (quarticAt q Q h H' t).invI = invI q Q h H' t := by
  simp only [BinaryQuartic.invI_def, invI, quarticI, quarticAt,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Matrix.cons_val_succ]

/-- The cubic invariant is the matching formula of X 1224–1225. -/
theorem quarticAt_invJ (q Q h H' t : k) :
    (quarticAt q Q h H' t).invJ = invJ q Q h H' t := by
  simp only [BinaryQuartic.invJ_def, invJ, quarticJ, quarticAt,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Matrix.cons_val_succ]
  ring

/-- Degree 36 of the matching `j`-function implies nonsingularity of its generic binary
quartic (X 1246–1252). -/
theorem matchingQuartic_disc_ne_zero {q Q h H' : k}
    (hdeg : max (jInvariant q Q h H').num.natDegree (jInvariant q Q h H').denom.natDegree = 36) :
    (matchingQuartic q Q h H').disc ≠ 0 := by
  intro hz
  unfold matchingQuartic at hz
  have hdisc := TauCeti.BinaryQuartic.disc_relation (matchingQuartic q Q h H')
  simp only [matchingQuartic, quarticAt_invI, quarticAt_invJ] at hdisc
  have hj : jInvariant q Q h H' = 0 := by
    rw [jInvariant, ← hdisc, hz, mul_zero, div_zero]
  simp [hj, RatFunc.num_zero, RatFunc.denom_zero] at hdeg

end ExoticS4.Characters.External
