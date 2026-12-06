import ExoticS4.Paper.Characters.PinSliceTests
import ExoticS4.Paper.Characters.LargeOrderProjectiveImage
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Projective generation at the selected pin evaluations

The test point estimate of X l.1537–1545 gives individual projective
surjectivity in all six zones by retaining the orders of the four shared
meridians. Each zone uses one of the meridians represented by a word in
that zone.
-/

namespace ExoticS4.Characters.Marking

open Matrix ProjectiveLine
open scoped MatrixGroups

local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

variable {B A : Type} [Field B] [Finite B] [CharP B 41] [CommRing A] [Algebra B A]

private theorem trace_eq_add_inv_of_unit_root {R : Type*} [CommRing R] [Nontrivial R]
    (m : SL(2, R)) (z : Rˣ) (hz : m.val.charpoly.IsRoot (z : R)) :
    m.val.trace = (z : R) + (↑z⁻¹ : R) := by
  have h : (z : R) ^ 2 - m.val.trace * (z : R) + 1 = 0 := by
    simpa only [Polynomial.IsRoot.def, Matrix.charpoly_fin_two, m.property, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] using hz
  apply z.isUnit.mul_right_cancel
  rw [add_mul, show (↑z⁻¹ : R) * (z : R) = 1 from z.inv_val]
  linear_combination -h

/-- I.24, X l.1537–1552. Once the open residue model supplies its six
representations and their shared split meridian words, there are at least
`q/4+1` evaluations satisfying the primitive trace test, all four split
order tests, and individual projective surjectivity, for every sufficiently
large extension degree.
The no-small-orbit hypothesis is the point and pair exclusion on the open. -/
theorem card_pin_projective_tests_of_trace_charts
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)] [Nontrivial A] (s : A)
    (trace : Fin 6 → A) (eigenvalue : Fin 4 → Aˣ)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (trace i))
    (meridian : Fin 4 → SL(2, A))
    (meridianChart : ∀ i, PinTraceChart.{0, 0, 0} B s ((meridian i).val.trace ^ 2))
    (ρ : ∀ i, Γ i →* SL(2, Localization.Away s))
    (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hEigen : ∀ j, (meridian j).val.charpoly.IsRoot (eigenvalue j : A))
    (hWord : ∀ i, ρ i (word i) =
      Matrix.SpecialLinearGroup.map (algebraMap A (Localization.Away s)) (meridian (shared i)))
    (hOpen : ∀ (E : Type) [Field E] [Fintype E] [Algebra B E] [CharP E 41]
      (x : Localization.Away s →ₐ[B] E) (i : Fin 6) (y : QuadraticLine E 41),
      2 < Nat.card (MulAction.orbit
        (((projectiveQuotient E).comp (Matrix.SpecialLinearGroup.map x.toRingHom)).comp
          (ρ i)).range y))
    (g R : ℕ) (hcount : PinSliceHasseWeilLowerBound B (Localization.Away s) g R) :
    ∃ d₀ : ℕ, ∀ (E : Type) [Field E] [Fintype E] [Algebra B E], d₀ ≤ Module.finrank B E →
      (Fintype.card E : ℝ) / 4 + 1 ≤
        (Nat.card {x : Localization.Away s →ₐ[B] E //
          (∀ i, Subfield.closure {x (algebraMap A (Localization.Away s) (trace i))} = ⊤) ∧
          (∀ j, (Fintype.card E).sqrt + 1 < orderOf
            (Units.map x.toRingHom.toMonoidHom
              (Units.map (algebraMap A (Localization.Away s)).toMonoidHom
                (eigenvalue j)) ^ 2)) ∧
          ∀ i, Function.Surjective
            (((projectiveQuotient E).comp (Matrix.SpecialLinearGroup.map x.toRingHom)).comp
              (ρ i))} : ℝ) := by
  classical
  have meridianChart' (j : Fin 4) : PinTraceChart.{0, 0, 0} B s
      (((eigenvalue j : A) + (↑(eigenvalue j)⁻¹ : A)) ^ 2) := by
    rw [← trace_eq_add_inv_of_unit_root (meridian j) (eigenvalue j) (hEigen j)]
    exact meridianChart j
  obtain ⟨d₀, hd₀⟩ := card_pin_large_order_tests_of_trace_charts s trace eigenvalue chart
    meridianChart' g R hcount
  refine ⟨d₀, fun E _ _ _ hd ↦ (hd₀ E hd).trans ?_⟩
  let : Finite (Localization.Away s →ₐ[B] E) := (chart 0).finite_points
  let : CharP E 41 := charP_of_injective_algebraMap (algebraMap B E).injective 41
  have hq : 41 ≤ Nat.card E := Nat.le_of_dvd Nat.card_pos (dvd_card_field (p := 41))
  let U := Localization.Away s
  let eta (j : Fin 4) := Units.map (algebraMap A U).toMonoidHom (eigenvalue j)
  let primitive (x : U →ₐ[B] E) := ∀ i, Subfield.closure {x (algebraMap A U (trace i))} = ⊤
  let Good := {x : U →ₐ[B] E // primitive x ∧ ∀ j, (Fintype.card E).sqrt + 1 <
    orderOf (Units.map x.toRingHom.toMonoidHom (eta j) ^ 2)}
  let Image := {x : U →ₐ[B] E // primitive x ∧ (∀ j, (Fintype.card E).sqrt + 1 <
    orderOf (Units.map x.toRingHom.toMonoidHom (eta j) ^ 2)) ∧ ∀ i, Function.Surjective
    (((projectiveQuotient E).comp (Matrix.SpecialLinearGroup.map x.toRingHom)).comp (ρ i))}
  let promote (x : Good) : Image := by
    refine ⟨x.val, x.property.1, x.property.2, fun i ↦ ?_⟩
    let σ := (Matrix.SpecialLinearGroup.map x.val.toRingHom).comp (ρ i)
    let z := Units.map x.val.toRingHom.toMonoidHom (eta (shared i))
    let L : Module.End E (Fin 2 → E) := (σ (word i)).val.mulVecLin
    have hval : L.HasEigenvalue (z : E) := by
      apply (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
      change (σ (word i)).val.mulVecLin.charpoly.IsRoot (z : E)
      rw [Matrix.charpoly_mulVecLin]
      change (((ρ i (word i)).val.map x.val.toRingHom).charpoly).IsRoot (z : E)
      rw [Matrix.charpoly_map]
      apply Polynomial.IsRoot.map
      rw [hWord]
      change (((meridian (shared i)).val.map (algebraMap A U)).charpoly).IsRoot
        (algebraMap A U (eigenvalue (shared i) : A))
      rw [Matrix.charpoly_map]
      exact (hEigen (shared i)).map (algebraMap A U)
    obtain ⟨v, hv⟩ := hval.exists_hasEigenvector
    have horder : (Nat.card E).sqrt + 1 < orderOf (z ^ 2) := by
      rw [Nat.card_eq_fintype_card]
      exact x.property.2 (shared i)
    exact surjective_projective_of_large_meridian (p := 41) (by decide) hq σ
      (hOpen E x.val i) (word i) z hv.2 hv.apply_eq_smul horder
  have hpromote : Function.Injective promote :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun y : Image ↦ y.val) h)
  change (Nat.card Good : ℝ) ≤ Nat.card Image
  exact_mod_cast Nat.card_le_card_of_injective promote hpromote

end ExoticS4.Characters.Marking
