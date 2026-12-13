/- Regular planar projections of smooth curves (F l.582–586, 1272–1283). -/
module

public import ExoticS4.Lib.Movie.SmoothLinkProjectionGenericity

/-!
# Projected velocities and crossing equations

The coefficients act on the original ambient curves. Their first derivatives
can be prescribed at a nonzero tangent using linear polynomials inside the
same quadratic coefficient space used for double and triple incidence.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothLinkProjectionGenericity

open Set Function Filter TauCeti
open scoped ContDiff Manifold Topology

variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

set_option maxSynthPendingDepth 10 in
omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Smooth dependence of quadratic evaluation on the original curve point
(F l.582–586). -/
theorem contDiff_curvePolynomialEval {γ : ℝ → V} (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ (fun t => projectionPolynomialEval (W := W) (degree := 2) (γ t)) := by
  let B := (ContinuousLinearMap.id ℝ (ProjectionPolynomial V W 2)).flipMultilinear
  have heval := B.contDiff (n := (∞ : ℕ∞ω))
  exact heval.comp (contDiff_pi.mpr fun _ => contDiff_const.prodMk hγ)

/-- The coefficient differential of projected velocity along the curve
(F l.582–586). -/
def curveVelocityCoefficient (γ : ℝ → V) (u : ℝ) :
    ProjectionPolynomial V W 2 →L[ℝ] W :=
  deriv (fun t => projectionPolynomialEval (W := W) (degree := 2) (γ t)) u

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Evaluation commutes with differentiation of the operator-valued polynomial
evaluation along the original curve (F l.582–586). -/
theorem curveVelocityCoefficient_apply {γ : ℝ → V} (hγ : ContDiff ℝ ∞ γ)
    (u : ℝ) (a : ProjectionPolynomial V W 2) :
    curveVelocityCoefficient γ u a =
      deriv (fun t => projectionPolynomialEval (γ t) a) u := by
  simpa [curveVelocityCoefficient] using
    ((contDiff_curvePolynomialEval (W := W) hγ).differentiable (by simp) u).hasDerivAt.clm_apply
      (hasDerivAt_const u a) |>.deriv.symm

/-- Linear polynomials, represented in the quadratic coefficient space
(F l.582–586). -/
def linearCurvePolynomial (ℓ : V →L[ℝ] ℝ) (w : W) : ProjectionPolynomial V W 2 :=
  ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compContinuousLinearMap
    (fun j => if j = 0 then ContinuousLinearMap.fst ℝ ℝ V
      else ℓ.comp (ContinuousLinearMap.snd ℝ ℝ V))).smulRight w

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- These coefficients evaluate to the required linear polynomial
(F l.582–586). -/
@[simp] theorem eval_linearCurvePolynomial (ℓ : V →L[ℝ] ℝ) (w : W) (x : V) :
    projectionPolynomialEval x (linearCurvePolynomial ℓ w) = ℓ x • w := by
  simp [projectionPolynomialEval, linearCurvePolynomial, Fin.prod_univ_two]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- At any nonzero tangent, quadratic coefficients prescribe an arbitrary
projected velocity correction (F l.582–586). -/
theorem surjective_curveVelocityCoefficient {γ : ℝ → V} (hγ : ContDiff ℝ ∞ γ)
    (u : ℝ) (hu : deriv γ u ≠ 0) :
    Surjective (curveVelocityCoefficient (W := W) γ u) := by
  obtain ⟨ℓ, hℓ⟩ := surjective_secantEvaluation (W := ℝ) hu 1
  change ℓ (deriv γ u) = 1 at hℓ
  refine fun w => ⟨linearCurvePolynomial ℓ w, ?_⟩
  rw [curveVelocityCoefficient_apply hγ, show (fun t =>
    projectionPolynomialEval (γ t) (linearCurvePolynomial ℓ w)) =
      (fun t => ℓ (γ t) • w) from funext fun t => eval_linearCurvePolynomial ℓ w (γ t)]
  simpa only [Function.comp_def, hℓ, one_smul] using
    ((ℓ.hasFDerivAt.comp_hasDerivAt u
      ((hγ.differentiable (by simp) u).hasDerivAt)).smul_const w).deriv

/-- The actual projected velocity for fixed quadratic coefficients, written
as an affine function of those coefficients (F l.582–586). -/
def curveVelocity (π : V →L[ℝ] W) (γ : ℝ → V)
    (z : ℝ × ProjectionPolynomial V W 2) : W :=
  π (deriv γ z.1) + curveVelocityCoefficient γ z.1 z.2

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Projected velocity depends smoothly on the parameter and coefficients
(F l.582–586). -/
theorem contDiff_curveVelocity (π : V →L[ℝ] W) {γ : ℝ → V}
    (hγ : ContDiff ℝ ∞ γ) : ContDiff ℝ ∞ (curveVelocity π γ) := by
  exact (π.contDiff.comp (hγ.deriv'.comp contDiff_fst)).add
    ((((contDiff_curvePolynomialEval (W := W) hγ).deriv').comp contDiff_fst).clm_apply contDiff_snd)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The universal projected-velocity equation is a submersion wherever the
original curve is immersed (F l.582–586). -/
theorem surjective_fderiv_curveVelocity (π : V →L[ℝ] W) {γ : ℝ → V}
    (hγ : ContDiff ℝ ∞ γ) (u : ℝ) (hu : deriv γ u ≠ 0)
    (a : ProjectionPolynomial V W 2) :
    Surjective (fderiv ℝ (curveVelocity π γ) (u, a)) := by
  have hs := fderiv_slice_right ((contDiff_curveVelocity π hγ).differentiable (by simp) (u, a))
  change fderiv ℝ (fun b => π (deriv γ u) + curveVelocityCoefficient γ u b) a = _ at hs
  rw [((curveVelocityCoefficient (W := W) γ u).hasFDerivAt.const_add (π (deriv γ u))).fderiv] at hs
  exact Surjective.of_comp (g := ContinuousLinearMap.inr ℝ ℝ (ProjectionPolynomial V W 2))
    (show Surjective ((fderiv ℝ (curveVelocity π γ) (u, a)).comp
      (ContinuousLinearMap.inr ℝ ℝ (ProjectionPolynomial V W 2))) from
      hs ▸ surjective_curveVelocityCoefficient hγ u hu)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The velocity formula differentiates the actual perturbed projection,
with the same coefficients as the incidence equations (F l.582–586). -/
theorem curveVelocity_eq_deriv (π : V →L[ℝ] W) (lift : W →L[ℝ] V)
    (hπ : RightInverse lift π) {γ : ℝ → V} (hγ : ContDiff ℝ ∞ γ)
    (u : ℝ) (a : ProjectionPolynomial V W 2) :
    curveVelocity π γ (u, a) = deriv (fun t => π (perturbation lift (a, γ t))) u := by
  have heq : (fun t => π (perturbation lift (a, γ t))) =
      fun t => π (γ t) + projectionPolynomialEval (γ t) a := by
    simp [perturbation, projectionPolynomialDisplacement, map_add,
      show ∀ w, π (lift w) = w from hπ]
  simpa only [heq, Function.comp_def, curveVelocity, curveVelocityCoefficient,
    ContinuousLinearMap.map_zero, add_zero, Pi.add_def] using
    ((π.hasFDerivAt.comp_hasDerivAt u ((hγ.differentiable (by simp) u).hasDerivAt)).add
      (((contDiff_curvePolynomialEval (W := W) hγ).differentiable (by simp) u).hasDerivAt.clm_apply
        (hasDerivAt_const u a))).deriv.symm

/-- One generic quadratic coefficient simultaneously gives nonzero projected
velocities and regular double and triple incidence on every component tuple.
This is the common parameter selection used for smooth diagrams
(F l.582–586, 1272–1283). -/
theorem dense_regular_curveProjection {ι : Type*} [Countable ι]
    (π : V →L[ℝ] W) (lift : W →L[ℝ] V) (hπ : RightInverse lift π)
    (hW : Module.finrank ℝ W = 2) (γ : ι → ℝ → V)
    (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (himm : ∀ i u, deriv (γ i) u ≠ 0) :
    Dense {a : ProjectionPolynomial V W 2 |
      (∀ i u, curveVelocity π (γ i) (u, a) ≠ 0) ∧
      (∀ c : Fin 2 → ι, IsRegularParameterOn
        (curveIncidence π lift (fun j => γ (c j)))
        ({u | Injective (fun j => γ (c j) (u j))} ×ˢ univ) 0 a) ∧
      ∀ c : Fin 3 → ι, IsRegularParameterOn
        (curveIncidence π lift (fun j => γ (c j)))
        ({u | Injective (fun j => γ (c j) (u j))} ×ˢ univ) 0 a} := by
  borelize (ProjectionPolynomial V W 2)
  have hv : ∀ᵐ a ∂MeasureTheory.Measure.addHaar, ∀ i,
      IsRegularParameterOn (curveVelocity π (γ i)) univ 0 a :=
    MeasureTheory.ae_all_iff.2 fun i => ae_isRegularParameterOn
      MeasureTheory.Measure.addHaar (n := ∞)
      (fun _ _ _ => (contDiff_curveVelocity π (hγ i)).contDiffAt)
      (fun z _ _ => surjective_fderiv_curveVelocity π (hγ i) z.1 (himm i z.1) z.2)
      (by simp)
  have hi : ∀ᵐ a ∂MeasureTheory.Measure.addHaar, ∀ (k : Fin 2) (c : Fin (k.val + 2) → ι),
      IsRegularParameterOn (curveIncidence π lift (fun j => γ (c j)))
        ({u | Injective (fun j => γ (c j) (u j))} ×ˢ univ) 0 a :=
    MeasureTheory.ae_all_iff.2 fun k => MeasureTheory.ae_all_iff.2 fun c =>
      ae_isRegularParameterOn MeasureTheory.Measure.addHaar (n := ∞)
        (fun _ _ _ => (contDiff_curveIncidence π lift (fun j => hγ (c j))).contDiffAt)
        (fun z hz _ => surjective_fderiv_curveIncidence (degree := 2)
          (by omega : k.val + 1 ≤ 2) π lift hπ (fun j => hγ (c j)) z.1 hz.1 z.2)
        (by simp)
  apply MeasureTheory.Measure.dense_of_ae (μ := MeasureTheory.Measure.addHaar)
  filter_upwards [hv, hi] with a ha hb
  refine ⟨?_, hb 0, hb 1⟩
  intro i u hz
  have hbound := LinearMap.finrank_le_finrank_of_surjective
    (f := ((fderiv ℝ (curveVelocity π (γ i)) (u, a)).comp
      (ContinuousLinearMap.inl ℝ ℝ (ProjectionPolynomial V W 2))).toLinearMap)
    (isRegularParameterOn_iff.mp (ha i) u (mem_univ _) hz)
  simp [hW] at hbound

/-- Generic quadratic perturbations are immersed and have transverse double
incidence and no projected triples, for the same actual curves and coefficients
(F l.582–586). -/
theorem dense_regular_perturbation {ι : Type*} [Countable ι]
    (π : V →L[ℝ] W) (lift : W →L[ℝ] V) (hπ : RightInverse lift π)
    (hW : Module.finrank ℝ W = 2) (γ : ι → ℝ → V)
    (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (himm : ∀ i u, deriv (γ i) u ≠ 0) :
    Dense {a : ProjectionPolynomial V W 2 |
      (∀ i u, deriv (fun t => π (perturbation lift (a, γ i t))) u ≠ 0) ∧
      (∀ (c : Fin 2 → ι) (u : Fin 2 → ℝ), Injective (fun j => γ (c j) (u j)) →
        curveIncidence π lift (fun j => γ (c j)) (u, a) = 0 →
          Surjective (fderiv ℝ (fun v => curveIncidence π lift (fun j => γ (c j)) (v, a)) u)) ∧
      ∀ (c : Fin 3 → ι) (u : Fin 3 → ℝ), Injective (fun j => γ (c j) (u j)) →
        ¬ ∀ j, π (perturbation lift (a, γ (c j) (u j))) =
          π (perturbation lift (a, γ (c 0) (u 0)))} := by
  refine (dense_regular_curveProjection π lift hπ hW γ hγ himm).mono fun a ha => ?_
  refine ⟨fun i u => (curveVelocity_eq_deriv π lift hπ (hγ i) u a) ▸ ha.1 i u, ?_, ?_⟩
  · intro c u hu hz
    simpa only [← fderiv_slice_left
      ((contDiff_curveIncidence π lift (fun j => hγ (c j))).differentiable (by simp) (u, a))] using
      isRegularParameterOn_iff.mp (ha.2.1 c) u ⟨hu, mem_univ a⟩ hz
  · intro c u hu heq
    have hne := curveIncidence_ne_zero_of_regular π lift (fun j => γ (c j))
      (by simp [hW] : 2 + 1 < 2 * Module.finrank ℝ W) (ha.2.2 c) u hu
    exact hne (funext fun i => sub_eq_zero.mpr (heq i.succ))

end ExoticS4.Movie.SmoothLinkProjectionGenericity
