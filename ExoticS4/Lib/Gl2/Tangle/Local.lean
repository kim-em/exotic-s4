/-
Local neck cutting for the foam complexes of F, Section 2.2.
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Relations
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.Basic

/-!
# Local foam calculus

Neck cutting splits the identity on a web with a bare circle into the two complementary
dotted cup-cap composites (F lines 1211–1212, 1233–1247). All equalities hold over the
equivariant lattice, before specialization.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

open Equiv CategoryTheory

namespace Web

variable {C E : Type} {R : Type*} [CommRing R] [Fintype E] [DecidableEq E]
  (P : Pigments R) (W : Web C E)

/-- The undotted death-birth composite, evaluated on two colourings. -/
theorem deathMat_mul_birthMat_apply (σ τ : Option E → Bool) :
    (W.deathMat P ⬝ W.birthMat P) σ τ =
      chi (W.Adm (σ ∘ some) ∧ τ ∘ some = σ ∘ some) *
        (((P.r (σ none))⁻¹ : Rˣ) : R) * (((P.r (τ none))⁻¹ : Rˣ) : R) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ ∘ some)]
  · by_cases h : W.Adm (σ ∘ some) <;>
      simp [deathMat, birthMat, h, chi_pos, chi_neg, mul_comm, mul_left_comm]
  · intro b _ hb
    simp [deathMat, Ne.symm hb, chi_neg]
  · simp

/-- Neck cutting: the two complementary dotted cap-cup composites sum to the cylinder.
This is the bare-circle splitting used in F lines 1211–1212 and 1233–1247. -/
theorem neck_cutting [Invertible (2 : R)] :
    (W.deathMat P ⬝ W.birthMat P) ⬝ W.addCircle.dotMat P none +
      W.addCircle.dotMat P none ⬝ (W.deathMat P ⬝ W.birthMat P) = W.addCircle.proj := by
  ext σ τ
  simp only [Matrix.add_apply, dotMat, Matrix.mul_diagonal, Matrix.diagonal_mul,
    deathMat_mul_birthMat_apply]
  by_cases hs : τ ∘ some = σ ∘ some
  · by_cases hA : W.Adm (σ ∘ some)
    · simp only [hs, hA, and_self, chi_pos, addCircle_adm, one_mul]
      by_cases hn : σ none = τ none
      · have heq : σ = τ := funext fun | none => hn | some p => congrFun hs.symm p
        subst τ
        rw [proj_apply_self, chi_pos (addCircle_adm.mpr hA)]
        calc
          _ = (2 * P.dot none σ) * ((((P.r (σ none))⁻¹ : Rˣ) : R) ^ 2) := by ring
          _ = 1 := by rw [P.two_mul_dot_apply, ← mul_pow, Units.mul_inv, one_pow]
      · have hz : P.dot none τ + P.dot none σ = 0 :=
          P.dot_add_dot_apply_of_ne (p := false) (q := true)
            (σ := fun b : Bool => bif b then σ none else τ none) (Ne.symm hn)
        rw [proj_apply_ne _ (fun h => hn (congrFun h none))]
        linear_combination (((P.r (σ none))⁻¹ : Rˣ) : R) * (((P.r (τ none))⁻¹ : Rˣ) : R) * hz
    · simp [hA, chi, proj, Matrix.diagonal_apply, addCircle_adm]
  · have hne : σ ≠ τ := fun h => hs (congrArg (· ∘ some) h.symm)
    simp [hs, chi, proj_apply_ne _ hne]

end Web

end ExoticS4.Gl2.Tangle
