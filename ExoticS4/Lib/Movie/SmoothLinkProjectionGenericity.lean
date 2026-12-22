/- Polynomial perturbations of smooth link projections (F l.582–586, 1272–1283). -/
module

public import ExoticS4.Lib.Movie.SmoothFamilyNormalGraphs
public import ExoticS4.Lib.Movie.ProjectionMultisheet

/-!
# Projection incidence for smooth circles

Circle parameters are read through `Circle.exp`. Polynomial coefficients act
on the original ambient points. The configuration domain omits coincident
original points, without imposing a lower separation bound.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothLinkProjectionGenericity

open Set Function Filter TauCeti
open scoped ContDiff Manifold Topology

variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Projected differences for a stationary family of smooth curves, with no
artificial movie-time variable in the configuration space (F l.582–586). -/
def curveIncidence {degree k : ℕ} (π : V →L[ℝ] W) (lift : W →L[ℝ] V)
    (γ : Fin (k + 1) → ℝ → V)
    (z : (Fin (k + 1) → ℝ) × ProjectionPolynomial V W degree) : Fin k → W :=
  projectionPolynomialIncidence π lift (fun j x => γ j x.2) (fun _ => 1) ((0, z.1), z.2)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The static incidence equation is smooth in circle parameters and all
polynomial coefficients (F l.582–586). -/
theorem contDiff_curveIncidence {degree k : ℕ}
    (π : V →L[ℝ] W) (lift : W →L[ℝ] V) {γ : Fin (k + 1) → ℝ → V}
    (hγ : ∀ j, ContDiff ℝ ∞ (γ j)) :
    ContDiff ℝ ∞ (curveIncidence (degree := degree) π lift γ) := by
  exact (contDiff_projectionPolynomialIncidence π lift
    (fun j => (hγ j).comp contDiff_snd) contDiff_const).comp
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Independent polynomial values on distinct original points make the
configuration incidence universally transverse (F l.582–586). -/
theorem surjective_fderiv_curveIncidence {degree k : ℕ} (hk : k ≤ degree)
    (π : V →L[ℝ] W) (lift : W →L[ℝ] V) (hπ : RightInverse lift π)
    {γ : Fin (k + 1) → ℝ → V} (hγ : ∀ j, ContDiff ℝ ∞ (γ j))
    (u : Fin (k + 1) → ℝ) (hu : Injective (fun j => γ j (u j)))
    (a : ProjectionPolynomial V W degree) :
    Surjective (fderiv ℝ (curveIncidence π lift γ) (u, a)) := by
  let D := projectionPolynomialDifferenceEval (W := W) (degree := degree)
    (fun j => γ j (u j))
  let base := fun i : Fin k => π (γ i.succ (u i.succ)) - π (γ 0 (u 0))
  have hslice := fderiv_slice_right
    ((contDiff_curveIncidence π lift hγ).differentiable (by simp) (u, a))
  have heq : (fun t => curveIncidence π lift γ (u, t)) =
      fun t => base + D t :=
    funext fun t => projectionPolynomialIncidence_plateau π lift hπ
      (fun j x => γ j x.2) (fun _ => 1) (0, u) (fun _ => rfl) t
  rw [heq, ((D.hasFDerivAt (x := a)).const_add base).fderiv] at hslice
  apply Surjective.of_comp (g := ContinuousLinearMap.inr ℝ
    (Fin (k + 1) → ℝ) (ProjectionPolynomial V W degree))
  rw [← ContinuousLinearMap.coe_comp, ← hslice]
  exact surjective_projectionPolynomialDifferenceEval hk hu

/-- One generic coefficient controls every chart in a countable collection
of configurations of original curve points (F l.582–586). -/
theorem dense_forall_regular_curveIncidence {ι : Type*} [Countable ι]
    {degree : ℕ} (k : ι → ℕ) (hk : ∀ i, k i ≤ degree)
    (π : V →L[ℝ] W) (lift : W →L[ℝ] V) (hπ : RightInverse lift π)
    (γ : ∀ i, Fin (k i + 1) → ℝ → V) (hγ : ∀ i j, ContDiff ℝ ∞ (γ i j))
    (Q : ∀ i, Set (Fin (k i + 1) → ℝ))
    (hdistinct : ∀ i u, u ∈ Q i → Injective (fun j => γ i j (u j))) :
    Dense {a : ProjectionPolynomial V W degree | ∀ i,
      IsRegularParameterOn (curveIncidence π lift (γ i)) (Q i ×ˢ univ) 0 a} := by
  borelize (ProjectionPolynomial V W degree)
  exact MeasureTheory.Measure.dense_of_ae (μ := MeasureTheory.Measure.addHaar)
    (MeasureTheory.ae_all_iff.2 fun i => ae_isRegularParameterOn
      MeasureTheory.Measure.addHaar (n := ∞)
      (fun _ _ _ => (contDiff_curveIncidence π lift (hγ i)).contDiffAt)
      (fun z hz _ => surjective_fderiv_curveIncidence (hk i) π lift hπ (hγ i)
        z.1 (hdistinct i z.1 hz.1) z.2) (by simp))

omit [FiniteDimensional ℝ V] in
/-- A regular curve-configuration equation with more scalar equations than
source parameters has no solution. For a planar triple this is `4 > 3`
(F l.582–586). -/
theorem curveIncidence_ne_zero_of_regular {degree k : ℕ}
    (π : V →L[ℝ] W) (lift : W →L[ℝ] V) (γ : Fin (k + 1) → ℝ → V)
    {Q : Set (Fin (k + 1) → ℝ)} {a : ProjectionPolynomial V W degree}
    (hdim : k + 1 < k * Module.finrank ℝ W)
    (hregular : IsRegularParameterOn (curveIncidence π lift γ) (Q ×ˢ univ) 0 a)
    (u : Fin (k + 1) → ℝ) (hu : u ∈ Q) : curveIncidence π lift γ (u, a) ≠ 0 := by
  intro heq
  have hbound := LinearMap.finrank_le_finrank_of_surjective
    (f := ((fderiv ℝ (curveIncidence π lift γ) (u, a)).comp
      (ContinuousLinearMap.inl ℝ (Fin (k + 1) → ℝ)
        (ProjectionPolynomial V W degree))).toLinearMap)
    (isRegularParameterOn_iff.mp hregular u ⟨hu, mem_univ a⟩ heq)
  exact (not_le_of_gt hdim) (by simpa [Module.finrank_pi_fintype] using hbound)

/-- The actual ambient polynomial perturbation, with the original point at
coefficient zero. No link or projection regularity is an input (F l.582–586). -/
def perturbation {degree : ℕ} (lift : W →L[ℝ] V)
    (x : ProjectionPolynomial V W degree × V) : V :=
  x.2 + projectionPolynomialDisplacement lift (fun _ => 1) (0, x.2) x.1

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The ambient perturbation is jointly smooth in coefficients and points
(F l.582–586). -/
theorem contDiff_perturbation {degree : ℕ} (lift : W →L[ℝ] V) :
    ContDiff ℝ ∞ (perturbation (degree := degree) lift) :=
  contDiff_snd.add (((contDiff_projectionPolynomialDisplacement lift contDiff_const).comp
    (contDiff_const.prodMk contDiff_snd)).clm_apply contDiff_fst)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- At zero coefficients the perturbation is the identity on the original
ambient space (F l.582–586). -/
@[simp] theorem perturbation_zero {degree : ℕ} (lift : W →L[ℝ] V) (x : V) :
    perturbation (degree := degree) lift (0, x) = x := by
  simp [perturbation]

/-- Apply the same actual ambient perturbation to every point on a smooth
circle, retaining its original parameter (F l.582–586). -/
def circlePerturbation {degree : ℕ} (lift : W →L[ℝ] V) (f : Circle → V)
    (x : ProjectionPolynomial V W degree × Circle) : V :=
  perturbation lift (x.1, f x.2)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The perturbed circles form a jointly smooth finite-dimensional family
(F l.582–586). -/
theorem contMDiff_circlePerturbation {degree : ℕ} (lift : W →L[ℝ] V)
    {f : Circle → V} (hf : ContMDiff (𝓡 1) 𝓘(ℝ, V) ∞ f) :
    ContMDiff (ModelWithCorners.prod 𝓘(ℝ, ProjectionPolynomial V W degree) (𝓡 1))
      𝓘(ℝ, V) ∞ (circlePerturbation (degree := degree) lift f) :=
  (contDiff_perturbation (degree := degree) lift).comp_contMDiff
    (contMDiff_fst.prodMk_space (hf.comp contMDiff_snd))

/-- Generic quadratic coefficients exclude all projected triples of distinct
original points in a countable family of smooth curves. The same coefficient
is used on every component (F l.582–586). -/
theorem dense_no_triple_perturbation {ι : Type*} [Countable ι]
    (π : V →L[ℝ] W) (lift : W →L[ℝ] V) (hπ : RightInverse lift π)
    (hW : Module.finrank ℝ W = 2) (γ : ι → ℝ → V)
    (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) :
    Dense {a : ProjectionPolynomial V W 2 |
      ∀ (c : Fin 3 → ι) (u : Fin 3 → ℝ), Injective (fun j => γ (c j) (u j)) →
        ¬ ∀ j, π (perturbation lift (a, γ (c j) (u j))) =
          π (perturbation lift (a, γ (c 0) (u 0)))} := by
  have hd := dense_forall_regular_curveIncidence (fun _ : Fin 3 → ι => 2)
    (fun _ => le_rfl) π lift hπ (fun c j => γ (c j)) (fun c j => hγ (c j))
    (fun c => {u | Injective (fun j => γ (c j) (u j))}) (fun _ _ h => h)
  refine hd.mono fun a ha c u hu heq => ?_
  have hne := curveIncidence_ne_zero_of_regular π lift (fun j => γ (c j))
    (by simp [hW] : 2 + 1 < 2 * Module.finrank ℝ W) (ha c) u hu
  exact hne (funext fun i => sub_eq_zero.mpr (heq i.succ))

/-- The triple-avoidance conclusion applies to entire original circles, with
one coefficient for all components and all their circle parameters
(F l.582–586). -/
theorem dense_no_triple_circlePerturbation {ι : Type*} [Countable ι]
    (π : V →L[ℝ] W) (lift : W →L[ℝ] V) (hπ : RightInverse lift π)
    (hW : Module.finrank ℝ W = 2) (f : ι → Circle → V)
    (hf : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, V) ∞ (f i)) :
    Dense {a : ProjectionPolynomial V W 2 |
      ∀ (c : Fin 3 → ι) (z : Fin 3 → Circle), Injective (fun j => f (c j) (z j)) →
        ¬ ∀ j, π (circlePerturbation lift (f (c j)) (a, z j)) =
          π (circlePerturbation lift (f (c 0)) (a, z 0))} := by
  have hd := dense_no_triple_perturbation π lift hπ hW (fun i => f i ∘ Circle.exp)
    (fun i => contMDiff_iff_contDiff.mp ((hf i).comp contMDiff_circleExp))
  refine hd.mono fun a ha c z hz heq => ?_
  choose u hu using fun j => Circle.exp_surjective (z j)
  exact ha c u (by simpa only [comp_apply, hu] using hz)
    (by simpa only [comp_apply, hu, circlePerturbation] using heq)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- An arbitrarily small actual perturbation of the original spherical link
has no projected triple points and has a simultaneous smooth ambient
comparison with positive component parameters. The ordered normal equation
is the pullback by that motion. Immersion and finite transverse double points
remain separate conclusions to establish (F l.582–586, 1272–1283). -/
theorem exists_no_triple_ambient_perturbation (L : FramedLink) (p : LinkPole L)
    (π : E3 →L[ℝ] W) (lift : W →L[ℝ] E3) (hπ : RightInverse lift π)
    (hW : Module.finrank ℝ W = 2) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ a : ProjectionPolynomial E3 W 2, ‖a‖ < ρ ∧
      (∀ (c : Fin 3 → Fin (SphericalLinkCircles.count L)) (z : Fin 3 → Circle),
        Injective (fun j => SphericalLinkCircles.projected L p (c j) (z j)) →
        ¬ ∀ j, π (circlePerturbation lift (SphericalLinkCircles.projected L p (c j)) (a, z j)) =
          π (circlePerturbation lift (SphericalLinkCircles.projected L p (c 0)) (a, z 0))) ∧
      ∃ e : Fin (SphericalLinkCircles.count L) → Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle,
      ∃ Φ : Diffeotopy (𝓡 3) ∞ E3, ∃ K : Set E3,
        (∀ i z, TauCeti.Manifold.Orientation.IsOrientationPreservingAt
          circleOrientation circleOrientation (e i) z) ∧
        IsCompact K ∧ (∀ t y, y ∉ K → Φ (t, y) = y) ∧
        (∀ i z, Φ (1, SphericalLinkCircles.projected L p i z) =
          circlePerturbation lift (SphericalLinkCircles.projected L p i) (a, (e i).symm z)) ∧
        ∀ i z, SphericalLinkCircles.transportedEquation L p Φ 1
          (circlePerturbation lift (SphericalLinkCircles.projected L p i)
            (a, (e i).symm z)) = 0 := by
  obtain ⟨τ, R, -, hfamily⟩ := SmoothFamilyNormalGraphs.exists_framedSmoothDeformations
    (A := ProjectionPolynomial E3 W 2) L p
  obtain ⟨ε, hε, hdeform⟩ := hfamily
    (fun i => circlePerturbation lift (SphericalLinkCircles.projected L p i))
    (fun i => contMDiff_circlePerturbation lift (SphericalLinkCircles.contMDiff_projected L p i))
    (fun i z => perturbation_zero lift (SphericalLinkCircles.projected L p i z))
  obtain ⟨a, htriple, ha⟩ :=
    (dense_no_triple_circlePerturbation π lift hπ hW (SphericalLinkCircles.projected L p)
      (SphericalLinkCircles.contMDiff_projected L p)).exists_mem_open Metric.isOpen_ball
        ⟨0, Metric.mem_ball_self (lt_min hε hρ)⟩
  have hsmall : ‖a‖ < min ε ρ := by
    simpa only [Metric.mem_ball, dist_zero_right] using ha
  obtain ⟨e, s, Φ, K, hpositive, -, -, hK, hout, -, -, -, hend⟩ :=
    hdeform a (lt_of_lt_of_le hsmall (min_le_left _ _))
  exact ⟨a, lt_of_lt_of_le hsmall (min_le_right _ _), htriple,
    e, Φ, K, hpositive, hK, hout, hend, fun i z =>
      (congrArg (SphericalLinkCircles.transportedEquation L p Φ 1) (hend i z).symm).trans
        (SphericalLinkCircles.transportedEquation_zero L p Φ i 1 z)⟩

end ExoticS4.Movie.SmoothLinkProjectionGenericity
