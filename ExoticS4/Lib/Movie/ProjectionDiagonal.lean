/-
Whole-family projection double points, for GM.3 (F l.599-601).
-/
module

public import ExoticS4.Lib.Movie.ProjectionDoublePoints
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Projection double points without separated tracks

A single supported ambient linear tilt controls every distinct pair on a compact
space-time track, even arbitrarily close source points. The coefficient derivative
is evaluation on the nonzero ambient difference of the two embedded points.
This is the double-point part of Astra step 2a, for F l.599-601.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set Filter Function TauCeti
open scoped Manifold ContDiff Topology NNReal

variable {X V W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- One supported ambient linear tilt; coefficients are arbitrary linear maps
from ambient space to projection space. -/
def projectionTilt (lift : W →L[ℝ] V) (b : ℝ × V → ℝ)
    (T : V →L[ℝ] W) (z : ℝ × V) : V :=
  lift (T (b z • z.2))

/-- The actual projected double-point equation after a common ambient tilt. -/
def projectionTiltDifference (π : V →L[ℝ] W) (lift : W →L[ℝ] V)
    (e : ℝ × X → V) (b : ℝ × V → ℝ)
    (z : (ℝ × (X × X)) × (V →L[ℝ] W)) : W :=
  sheetDifference π e e (projectionTilt lift b z.2) z.1

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Joint smoothness of the ambient tilt, including its coefficients. -/
theorem contDiff_projectionTilt (lift : W →L[ℝ] V) {b : ℝ × V → ℝ}
    (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun z : (ℝ × V) × (V →L[ℝ] W) => projectionTilt lift b z.2 z.1) :=
  show ContDiff ℝ ∞ (fun z : (ℝ × V) × (V →L[ℝ] W) =>
    lift (z.2 (b z.1 • z.1.2))) from by fun_prop

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Smoothness of the actual difference in source points, time and tilt. -/
theorem contDiff_projectionTiltDifference (π : V →L[ℝ] W) (lift : W →L[ℝ] V)
    {e : ℝ × X → V} (he : ContDiff ℝ ∞ e) {b : ℝ × V → ℝ}
    (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (projectionTiltDifference π lift e b) :=
  show ContDiff ℝ ∞ (fun z : (ℝ × (X × X)) × (V →L[ℝ] W) =>
    π (e (z.1.1, z.1.2.1) + lift (z.2 (b (z.1.1, e (z.1.1, z.1.2.1)) •
      e (z.1.1, z.1.2.1)))) -
    π (e (z.1.1, z.1.2.2) + lift (z.2 (b (z.1.1, e (z.1.1, z.1.2.2)) •
      e (z.1.1, z.1.2.2))))) from by fun_prop

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- On a common plateau the tilt changes the difference by evaluation on the
actual ambient secant, with no separation hypothesis. -/
theorem projectionTiltDifference_eq (π : V →L[ℝ] W) (lift : W →L[ℝ] V)
    (hlift : ∀ w, π (lift w) = w) (e : ℝ × X → V) (b : ℝ × V → ℝ)
    (z : ℝ × (X × X)) (h₀ : b (z.1, e (z.1, z.2.1)) = 1)
    (h₁ : b (z.1, e (z.1, z.2.2)) = 1) (T : V →L[ℝ] W) :
    projectionTiltDifference π lift e b (z, T) =
      π (e (z.1, z.2.1)) - π (e (z.1, z.2.2)) +
        T (e (z.1, z.2.1) - e (z.1, z.2.2)) := by
  simp only [projectionTiltDifference, sheetDifference, projectionTilt, h₀, h₁,
    one_smul, map_add, hlift, map_sub]
  abel

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The coefficient derivative evaluates the tilt on the actual ambient secant. -/
theorem fderiv_projectionTiltDifference_parameter (π : V →L[ℝ] W) (lift : W →L[ℝ] V)
    (hlift : ∀ w, π (lift w) = w) {e : ℝ × X → V} (he : ContDiff ℝ ∞ e)
    {b : ℝ × V → ℝ} (hb : ContDiff ℝ ∞ b) (z : ℝ × (X × X))
    (h₀ : b (z.1, e (z.1, z.2.1)) = 1) (h₁ : b (z.1, e (z.1, z.2.2)) = 1)
    (T : V →L[ℝ] W) :
    (fderiv ℝ (projectionTiltDifference π lift e b) (z, T)).comp
      (ContinuousLinearMap.inr ℝ (ℝ × (X × X)) (V →L[ℝ] W)) =
      ContinuousLinearMap.apply ℝ W (e (z.1, z.2.1) - e (z.1, z.2.2)) := by
  rw [← fderiv_slice_right
    ((contDiff_projectionTiltDifference π lift he hb).differentiable (by simp) (z, T)),
    show (fun S => projectionTiltDifference π lift e b (z, S)) =
      (fun S : V →L[ℝ] W => π (e (z.1, z.2.1)) - π (e (z.1, z.2.2)) +
        S (e (z.1, z.2.1) - e (z.1, z.2.2))) from
      funext (projectionTiltDifference_eq π lift hlift e b z h₀ h₁)]
  exact ((ContinuousLinearMap.apply ℝ W
    (e (z.1, z.2.1) - e (z.1, z.2.2))).hasFDerivAt.const_add
      (π (e (z.1, z.2.1)) - π (e (z.1, z.2.2)))).fderiv

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Evaluation on a nonzero ambient secant is onto projection space. -/
theorem surjective_secantEvaluation {d : V} (hd : d ≠ 0) :
    Surjective (ContinuousLinearMap.apply ℝ W d) := by
  obtain ⟨φ, -, hφ⟩ := exists_dual_vector ℝ d (norm_ne_zero_iff.mpr hd)
  refine fun w => ⟨φ.smulRight (‖d‖⁻¹ • w), ?_⟩
  simp [hφ, smul_smul, norm_ne_zero_iff.mpr hd]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Actual universal transversality at every distinct pair, even arbitrarily
close pairs. Embeddedness is used only to make the ambient secant nonzero. -/
theorem surjective_fderiv_projectionTiltDifference
    (π : V →L[ℝ] W) (lift : W →L[ℝ] V) (hlift : ∀ w, π (lift w) = w)
    {e : ℝ × X → V} (he : ContDiff ℝ ∞ e) {b : ℝ × V → ℝ}
    (hb : ContDiff ℝ ∞ b) (z : ℝ × (X × X))
    (h₀ : b (z.1, e (z.1, z.2.1)) = 1) (h₁ : b (z.1, e (z.1, z.2.2)) = 1)
    (hne : e (z.1, z.2.1) ≠ e (z.1, z.2.2)) (T : V →L[ℝ] W) :
    Surjective (fderiv ℝ (projectionTiltDifference π lift e b) (z, T)) := by
  have h := surjective_secantEvaluation (W := W) (sub_ne_zero.mpr hne)
  exact Surjective.of_comp (g := ContinuousLinearMap.inr ℝ (ℝ × (X × X)) (V →L[ℝ] W))
    (show Surjective ((fderiv ℝ (projectionTiltDifference π lift e b) (z, T)).comp
      (ContinuousLinearMap.inr ℝ (ℝ × (X × X)) (V →L[ℝ] W))) from by
      rwa [fderiv_projectionTiltDifference_parameter π lift hlift he hb z h₀ h₁ T])

/-- A single finite-dimensional tilt family is universally transverse on any
configuration set whose two tracks lie in the same cutoff plateau. Distinctness
is source distinctness; ambient distinctness follows from the embedding. -/
theorem dense_regular_projectionTilt
    (π : V →L[ℝ] W) (lift : W →L[ℝ] V) (hlift : ∀ w, π (lift w) = w)
    {e : ℝ × X → V} (he : ContDiff ℝ ∞ e)
    (hinj : ∀ s, Injective (fun x => e (s, x)))
    {b : ℝ × V → ℝ} (hb : ContDiff ℝ ∞ b) {Q : Set (ℝ × (X × X))}
    (h₀ : ∀ z ∈ Q, b (z.1, e (z.1, z.2.1)) = 1)
    (h₁ : ∀ z ∈ Q, b (z.1, e (z.1, z.2.2)) = 1)
    (hne : ∀ z ∈ Q, z.2.1 ≠ z.2.2) :
    Dense {T | IsRegularParameterOn (projectionTiltDifference π lift e b)
      (Q ×ˢ univ) 0 T} := by
  apply dense_setOf_isRegularParameterOn (n := ∞)
  · exact fun _ _ _ => (contDiff_projectionTiltDifference π lift he hb).contDiffAt
  · exact fun z hz _ => surjective_fderiv_projectionTiltDifference π lift hlift he hb z.1
      (h₀ _ hz.1) (h₁ _ hz.1) (fun h => hne _ hz.1 (hinj z.1.1 h)) z.2
  · simp

end ExoticS4.Movie
