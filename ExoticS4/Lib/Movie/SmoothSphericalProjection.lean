/- Regular projections of the actual spherical link (F l.582–586, 1272–1283). -/
module

public import ExoticS4.Lib.Movie.SmoothLinkDoublePoints

/-!
# Smooth planar projections of spherical links

The same quadratic coefficients give immersion, transverse finite double
incidence and triple avoidance. Small coefficients are then selected inside
the positive normal-graph neighborhood of the original spherical link.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothLinkProjectionGenericity

open Set Function Filter TauCeti
open scoped ContDiff Manifold Topology

variable {ι V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The actual planar curve obtained by perturbing the original ambient
circle and applying the fixed projection (F l.582–586). -/
def planarPerturbation (π : V →L[ℝ] W) (lift : W →L[ℝ] V)
    (f : ι → Circle → V) (a : ProjectionPolynomial V W 2) (i : ι) (z : Circle) : W :=
  π (circlePerturbation lift (f i) (a, z))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Every component of the actual perturbed projection is smooth
(F l.582–586). -/
theorem contMDiff_planarPerturbation (π : V →L[ℝ] W) (lift : W →L[ℝ] V)
    {f : ι → Circle → V} (hf : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, V) ∞ (f i))
    (a : ProjectionPolynomial V W 2) (i : ι) :
    ContMDiff (𝓡 1) 𝓘(ℝ, W) ∞ (planarPerturbation π lift f a i) := by
  exact π.contDiff.contMDiff.comp ((contMDiff_circlePerturbation lift (hf i)).comp
    (contMDiff_const.prodMk contMDiff_id))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The crossing equation is precisely the fixed-coefficient incidence map
used for parametric transversality (F l.582–586). -/
theorem doubleEquation_planarPerturbation (π : V →L[ℝ] W) (lift : W →L[ℝ] V)
    (f : ι → Circle → V) (a : ProjectionPolynomial V W 2) (c : Fin 2 → ι) :
    doubleEquation (planarPerturbation π lift f a) c =
      fun u => curveIncidence π lift (fun j => f (c j) ∘ Circle.exp) (u, a) := by
  exact funext fun u => funext fun j => (Subsingleton.elim j 0) ▸ rfl

/-- A regular planar projection of labelled circles: immersion,
transverse double incidence, no triples, and finitely many ordered crossings.
All conditions concern actual source points (F l.582–586). -/
def IsRegularCircleProjection (g : ι → Circle → W) : Prop :=
  (∀ i, Manifold.IsImmersion (𝓡 1) 𝓘(ℝ, W) ∞ (g i)) ∧
  (∀ (c : Fin 2 → ι) (u : Fin 2 → ℝ),
    (pairParameter c u).1 ≠ (pairParameter c u).2 →
    doubleEquation g c u = 0 →
    Surjective (fderiv ℝ (doubleEquation g c) u)) ∧
  (∀ (c : Fin 3 → ι) (z : Fin 3 → Circle),
    Injective (fun j => (⟨c j, z j⟩ : Σ _ : ι, Circle)) →
    ¬ ∀ j, g (c j) (z j) =
      g (c 0) (z 0)) ∧
  (crossingPairs (fun x : Σ _ : ι, Circle => g x.1 x.2)).Finite

/-- Generic quadratic coefficients give all regular-projection properties
for a finite embedded family of original circles. Finiteness is proved,
not supplied as a general-position hypothesis (F l.582–586). -/
theorem dense_regular_circleProjection [Finite ι]
    (π : V →L[ℝ] W) (lift : W →L[ℝ] V) (hπ : RightInverse lift π)
    (hW : Module.finrank ℝ W = 2) (f : ι → Circle → V)
    (hf : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, V) ∞ (f i))
    (hinj : Injective (fun x : Σ _ : ι, Circle => f x.1 x.2)) :
    Dense {a : ProjectionPolynomial V W 2 |
      IsRegularCircleProjection (planarPerturbation π lift f a)} := by
  have hd := dense_regular_perturbation π lift hπ hW (fun i => f i ∘ Circle.exp)
    (fun i => contMDiff_iff_contDiff.mp ((hf i).contMDiff.comp contMDiff_circleExp))
    (fun i u => (deriv_comp_circleExp_ne_zero_and_range_mfderiv
      ((hf i).isImmersion.mfderiv_injective (by simp) (Circle.exp u))).1)
  refine hd.mono fun a ha => ?_
  have hvel : ∀ i u, deriv (planarPerturbation π lift f a i ∘ Circle.exp) u ≠ 0 := by
    simpa only [planarPerturbation, circlePerturbation, Function.comp_def] using ha.1
  have hdouble : ∀ (c : Fin 2 → ι) (u : Fin 2 → ℝ),
      (pairParameter c u).1 ≠ (pairParameter c u).2 →
      doubleEquation (planarPerturbation π lift f a) c u = 0 →
      Surjective (fderiv ℝ (doubleEquation (planarPerturbation π lift f a) c) u) := by
    intro c u hne hz
    have hd : Injective (fun j => (f (c j) ∘ Circle.exp) (u j)) := by
      intro j k heq
      have he : (⟨c j, Circle.exp (u j)⟩ : Σ _ : ι, Circle) = ⟨c k, Circle.exp (u k)⟩ :=
        hinj (by simpa only [Function.comp_def] using heq)
      fin_cases j <;> fin_cases k <;> simp_all [pairParameter, componentParameter]
    rw [doubleEquation_planarPerturbation] at hz ⊢
    exact ha.2.1 c u hd hz
  refine ⟨?_, hdouble, ?_, finite_crossingPairs_circleFamily
    (planarPerturbation π lift f a)
    (contMDiff_planarPerturbation π lift (fun i => (hf i).contMDiff) a)
    hW hvel hdouble⟩
  · intro i
    exact (contMDiff_planarPerturbation π lift
      (fun i => (hf i).contMDiff) a i).isImmersion_of_injective_mfderiv (by simp)
        (Circle.exp_surjective.forall.mpr fun u =>
          injective_mfderiv_of_deriv_comp_circleExp_ne_zero (hvel i u))
  · intro c z hz heq
    choose u hu using fun j => Circle.exp_surjective (z j)
    have hdist : Injective (fun j => (f (c j) ∘ Circle.exp) (u j)) := by
      simpa only [Function.comp_def, hu] using hinj.comp hz
    exact ha.2.2 c u hdist (by
      simpa only [Function.comp_def, hu, planarPerturbation, circlePerturbation] using heq)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The labelled circle parameters distinguish every point of the original
link in its pole chart (F l.582–586). -/
theorem injective_sphericalLinkParameters (L : FramedLink) (p : LinkPole L) :
    Injective (fun x : Σ _ : Fin (SphericalLinkCircles.count L), Circle =>
      SphericalLinkCircles.projected L p x.1 x.2) := by
  rintro ⟨i, z⟩ ⟨j, w⟩ heq
  obtain rfl := SphericalLinkCircles.index_eq_of_projected_eq L p heq
  exact congrArg (Sigma.mk i) (SphericalLinkCircles.injective_projected L p i heq)

/-- Every spherical framed link has an arbitrarily small quadratic
perturbation with immersed planar projection, finite transverse double points,
and no triples. The same perturbation has a compactly supported simultaneous
ambient comparison with positive circle parameters and the transported original
normal equation (F l.582–586, 1189–1195, 1272–1283). -/
theorem exists_regular_ambient_perturbation (L : FramedLink) (p : LinkPole L)
    (π : E3 →L[ℝ] W) (lift : W →L[ℝ] E3) (hπ : RightInverse lift π)
    (hW : Module.finrank ℝ W = 2) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ a : ProjectionPolynomial E3 W 2, ‖a‖ < ρ ∧
      IsRegularCircleProjection (planarPerturbation π lift (SphericalLinkCircles.projected L p) a) ∧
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
  obtain ⟨a, hregular, ha⟩ :=
    (dense_regular_circleProjection π lift hπ hW (SphericalLinkCircles.projected L p)
      (SphericalLinkCircles.isSmoothEmbedding_projected L p)
      (injective_sphericalLinkParameters L p)).exists_mem_open Metric.isOpen_ball
        ⟨0, Metric.mem_ball_self (lt_min hε hρ)⟩
  have hsmall : ‖a‖ < min ε ρ := by
    simpa only [Metric.mem_ball, dist_zero_right] using ha
  obtain ⟨e, s, Φ, K, hpositive, -, -, hK, hout, -, -, -, hend⟩ :=
    hdeform a (lt_of_lt_of_le hsmall (min_le_left _ _))
  exact ⟨a, lt_of_lt_of_le hsmall (min_le_right _ _), hregular,
    e, Φ, K, hpositive, hK, hout, hend, fun i z =>
      (congrArg (SphericalLinkCircles.transportedEquation L p Φ 1) (hend i z).symm).trans
        (SphericalLinkCircles.transportedEquation_zero L p Φ i 1 z)⟩

end ExoticS4.Movie.SmoothLinkProjectionGenericity
