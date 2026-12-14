import ExoticS4.Paper.Manifold.SatelliteNearbyTransverseCollarGraphs
import ExoticS4.Paper.Manifold.SatelliteSmoothAnnularProductIsotopy
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# Interpolation of boundary parametrizations of a smooth annular product

Given degree-one smooth circle diffeomorphisms, convex interpolation of their positive
real angular lifts descends to a jointly smooth
family of circle diffeomorphisms with the prescribed endpoint phases
(X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open Manifold Set TauCeti
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open SignedDepth

private abbrev CircleDiff := Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)

/-- Given two smooth circle diffeomorphisms of degree one, construct a jointly smooth family
of circle diffeomorphisms joining them. The endpoint equalities are pointwise in the given
parametrizations
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_smoothCircleDiffeomorphInterpolation (e₀ e₁ : CircleDiff)
    (h₀ : e₀.toHomeomorph.toContinuousMap.circleDegree = 1)
    (h₁ : e₁.toHomeomorph.toContinuousMap.circleDegree = 1) :
    ∃ e : unitInterval → CircleDiff,
      ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓡 1) ∞
        (fun p : unitInterval × Circle ↦ e p.1 p.2) ∧
      (∀ w, e 0 w = e₀ w) ∧ (∀ w, e 1 w = e₁ w) := by
  obtain ⟨F₀, hs₀, hd₀, hp₀, he₀⟩ := exists_smooth_angular_lift e₀ h₀
  obtain ⟨F₁, hs₁, hd₁, hp₁, he₁⟩ := exists_smooth_angular_lift e₁ h₁
  let F (t x : ℝ) : ℝ := (1 - t) * F₀ x + t * F₁ x
  let L (p : ℝ × ℝ) : ℝ × ℝ := (F p.2 p.1, p.2)
  have hd (t x : ℝ) : F t (x + 1) = F t x + 1 := by
    dsimp [F]
    rw [hd₀, hd₁]
    ring
  have hs : ContDiff ℝ ∞ L :=
    ((((contDiff_const.sub contDiff_snd).mul (hs₀.comp contDiff_fst)).add
      (contDiff_snd.mul (hs₁.comp contDiff_fst))).prodMk contDiff_snd)
  have hL (x t : ℝ) (_ : t ∈ (univ : Set ℝ)) : L (x + 1, t) = L (x, t) + (1, 0) :=
    Prod.ext (hd t x) (add_zero t).symm
  have hp (t : unitInterval) (x : ℝ) : 0 < deriv (F t) x := by
    have H₀ := (hs₀.differentiable (by simp) x).hasDerivAt
    have H₁ := (hs₁.differentiable (by simp) x).hasDerivAt
    have hder : HasDerivAt (F t) ((1 - (t : ℝ)) * deriv F₀ x + (t : ℝ) * deriv F₁ x) x :=
      (H₀.const_mul (1 - (t : ℝ))).add (H₁.const_mul (t : ℝ))
    rw [hder.deriv]
    rcases t.property.1.eq_or_lt with ht | ht
    · simpa [← ht] using hp₀ x
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr t.property.2) (hp₀ x).le) (mul_pos ht (hp₁ x))
  have hslice (t : unitInterval) : ContDiff ℝ ∞ (F t) :=
    hs.fst.comp (contDiff_id.prodMk contDiff_const)
  have hex (t : unitInterval) :
      ∃ e : CircleDiff, ∀ x, e (unitAngle x) = unitAngle (F t x) := by
    let E := transverseCollarPhaseDiffeomorph (hslice t) (hp t) (hd t)
    obtain ⟨e, _, he⟩ := exists_degreeOneCircleDiffeomorph_of_angularLift E (hd t)
    exact ⟨e, he⟩
  choose e he using hex
  have hsurj : Function.Surjective unitAngle := by
    intro w
    obtain ⟨p, hp⟩ := cylinderProjection_surjective (w, 0)
    exact ⟨p.1, congrArg Prod.fst hp⟩
  have hphase (t : unitInterval) (w : Circle) : e t w = (cylinderDescent L (w, t)).1 := by
    obtain ⟨x, rfl⟩ := hsurj w
    exact (he t x).trans
      (congrArg Prod.fst (cylinderDescent_projection hL (x, (t : ℝ)) (mem_univ _))).symm
  have hdesc : ContMDiff CylinderModel CylinderModel ∞ (cylinderDescent L) := by
    simpa only [preimage_univ, contMDiffOn_univ] using
      cylinderDescent_smoothOn isOpen_univ hL hs.contDiffOn
  have hinc : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) CylinderModel ∞
      (fun p : unitInterval × Circle ↦ (p.2, (p.1 : ℝ))) :=
    contMDiff_snd.prodMk
      ((contMDiff_subtypeVal_Icc (x := 0) (y := 1)).comp contMDiff_fst)
  refine ⟨e, ?_, ?_, ?_⟩
  · have h : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓡 1) ∞
        (fun p : unitInterval × Circle ↦ (cylinderDescent L (p.2, p.1)).1) :=
      (hdesc.comp hinc).fst
    convert h using 1
    exact funext (fun p ↦ hphase p.1 p.2)
  · intro w
    obtain ⟨x, rfl⟩ := hsurj w
    rw [he]
    simpa [F] using he₀ x
  · intro w
    obtain ⟨x, rfl⟩ := hsurj w
    rw [he]
    simpa [F] using he₁ x

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {J : ModelWithCorners ℝ E H} [J.Boundaryless] [IsManifold J ∞ M]

/-- Given a smooth annular product embedding, two degree-one circle diffeomorphisms and
pointwise endpoint identities, construct a smooth isotopy with those endpoints pointwise
and its compact track is the entire annular image (X, §2.2, lines 652–656, and §2.4,
lines 864–883). -/
theorem exists_smoothIsotopyOfSmoothAnnularProductWithBoundaryDiffeomorphisms
    (P : SmoothEmbedding ((𝓡 1).prod (𝓡∂ 1)) J ∞ (Circle × unitInterval) M)
    {f g : C^∞⟮𝓡 1, Circle; J, M⟯} (e₀ e₁ : CircleDiff)
    (hdeg₀ : e₀.toHomeomorph.toContinuousMap.circleDegree = 1)
    (hdeg₁ : e₁.toHomeomorph.toContinuousMap.circleDegree = 1)
    (h₀ : ∀ w, P (e₀ w, 0) = f w) (h₁ : ∀ w, P (e₁ w, 1) = g w) :
    ∃ F : SmoothIsotopy f g, range F = range P ∧ IsCompact (range F) := by
  obtain ⟨e, he, he₀, he₁⟩ := exists_smoothCircleDiffeomorphInterpolation e₀ e₁ hdeg₀ hdeg₁
  let F : SmoothIsotopy f g :=
    { toContMDiffMap := ⟨fun p ↦ P (e p.1 p.2, p.1),
        P.contMDiff.comp (he.prodMk contMDiff_fst)⟩
      map_zero_left := fun w ↦ by
        change P (e 0 w, 0) = f w
        rw [he₀, h₀]
      map_one_left := fun w ↦ by
        change P (e 1 w, 1) = g w
        rw [he₁, h₁]
      isSmoothEmbedding := fun t ↦
        isSmoothEmbedding_comp_diffeomorph (e t) (isSmoothEmbedding_smoothAnnularProductSlice P t) }
  have hrange : range F = range P := by
    apply Subset.antisymm
    · rintro _ ⟨⟨t, w⟩, rfl⟩
      exact ⟨(e t w, t), rfl⟩
    · rintro _ ⟨⟨w, t⟩, rfl⟩
      obtain ⟨v, hv⟩ := (e t).surjective w
      change e t v = w at hv
      refine ⟨(t, v), ?_⟩
      change P (e t v, t) = P (w, t)
      rw [hv]
  exact ⟨F, hrange, hrange.symm ▸ isCompact_range P.contMDiff.continuous⟩

end ExoticS4.KnotBar.Satellite
