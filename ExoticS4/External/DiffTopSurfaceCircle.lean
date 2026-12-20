module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Orientation.Sphere.Basic
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Lie.RightInvariantVectorField
import TauCeti.Geometry.Manifold.Riemannian.Orientation.AlmostComplex
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.UnitSection
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.UnitSection

/-! # A two-sided tubular neighborhood of a parametrized surface circle -/

public noncomputable section

open Bundle Set TauCeti Topology
open scoped Manifold ContDiff
namespace ExoticS4.External.DiffTop

variable {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

set_option maxSynthPendingDepth 1 in
/-- Martelli, *Manifolds: An Introduction to Differential Topology and Geometry*,
Proposition 4.7.5, p. 130. The normal line of an orientable hypersurface in an
orientable manifold is trivial. X l.1619–1624 needs the resulting smooth
coordinates along the parametrized circle, carrying each zero to its own fibre.

The proof rotates a unit tangent field by a right angle and trivializes the normal line by
the resulting unit section. The fibre instances of the normal metric time out under the
project's `maxSynthPendingDepth = 3`. -/
theorem exists_surfaceCircle_normalCoordinates (_o : Manifold.Orientation (𝓡 2) S (Fin 2))
    (e : SmoothEmbedding (𝓡 1) (𝓡 2) ∞ Circle S) :
    letI := e.instTopologicalSpaceNormalBundle (K := ℝ) (by simp)
    letI := e.normalSpaceFiberBundle (P := ℝ) (by simp) (by simp)
    ∃ τ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ), (𝓡 1).prod 𝓘(ℝ)⟯
        TotalSpace ℝ (fun x => e.isImmersion.NormalSpace x (by simp)),
      ∀ z : Circle, τ (z, 0) = zeroSection ℝ _ z := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  -- A smooth Riemannian metric on the surface.
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := 𝓡 2) (n := ⊤)
    (F := EuclideanSpace ℝ (Fin 2)) (E := fun y : S ↦ TangentSpace (𝓡 2) y)
  let : RiemannianBundle (fun y : S ↦ TangentSpace (𝓡 2) y) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun y : S ↦ TangentSpace (𝓡 2) y) := Bundle.instIsContMDiffRiemannianBundle g
  -- A smooth nowhere-vanishing tangent field on the circle.
  let X : (z : Circle) → TangentSpace (𝓡 1) z :=
    mulRightInvariantVectorField (EuclideanSpace.single 0 1 : GroupLieAlgebra (𝓡 1) Circle)
  have hX : ContMDiff (𝓡 1) (𝓡 1).tangent ∞
      (fun z : Circle ↦ (⟨z, X z⟩ : TangentBundle (𝓡 1) Circle)) :=
    contMDiff_mulRightInvariantVectorField_infty _
  have hX0 (z : Circle) : X z ≠ 0 := by
    intro h
    have h0 : mulRightInvariantVectorField (0 : GroupLieAlgebra (𝓡 1) Circle) z = 0 :=
      (mulRightInvariantVectorField_apply _ _).trans (map_zero _)
    have := (bijective_mulRightInvariantVectorField (I := 𝓡 1) z).1 (h.trans h0.symm)
    exact one_ne_zero (congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) this)
  -- Its image along the embedding, and the normalized image.
  let T : (z : Circle) → TangentSpace (𝓡 2) (e z) := fun z ↦ mfderiv (𝓡 1) (𝓡 2) e z (X z)
  have hT : ContMDiff (𝓡 1) (𝓡 2).tangent ∞
      (fun z ↦ (⟨e z, T z⟩ : TangentBundle (𝓡 2) S)) :=
    (e.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp hX
  have hT0 (z : Circle) : T z ≠ 0 :=
    (map_ne_zero_iff _ (e.isImmersion.mfderiv_injective hn z)).2 (hX0 z)
  have hTT : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (fun z ↦ inner ℝ (T z) (T z)) :=
    ContMDiff.inner_bundle hT hT
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (fun z ↦ ‖T z‖⁻¹) := by
    intro z
    have hpos : 0 < inner ℝ (T z) (T z) := real_inner_self_pos.2 (hT0 z)
    have h := ContDiffAt.comp_contMDiffAt (g := fun t : ℝ ↦ (√t)⁻¹)
      (f := fun w ↦ inner ℝ (T w) (T w)) (x := z)
      ((Real.contDiffAt_sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne') (hTT z)
    convert h using 1
    funext w
    simp only [Function.comp_apply, norm_eq_sqrt_real_inner]
  have hU : ContMDiff (𝓡 1) (𝓡 2).tangent ∞
      (fun z ↦ (⟨e z, ‖T z‖⁻¹ • T z⟩ : TangentBundle (𝓡 2) S)) :=
    ContMDiff.smul_totalSpace hc hT
  -- Rotating by a right angle gives a smooth unit normal field.
  let Jst := _o.rightAngleAlmostComplexStructure
  let ν : (z : Circle) → TangentSpace (𝓡 2) (e z) := fun z ↦ Jst (e z) (‖T z‖⁻¹ • T z)
  have hν : ContMDiff (𝓡 1) (𝓡 2).tangent ∞
      (fun z ↦ (⟨e z, ν z⟩ : TangentBundle (𝓡 2) S)) :=
    Jst.contMDiff_apply hU
  have hνeq (z : Circle) : ν z = (letI := _o.fact_finrank_tangentSpace (e z)
      (_o.orientationAt (e z)).rightAngleRotation (‖T z‖⁻¹ • T z)) :=
    _o.rightAngleAlmostComplexStructure_apply (e z) _
  have hνunit (z : Circle) : ‖ν z‖ = 1 ∧ ν z ∈ orthogonalNormalSpace (𝓡 1) (𝓡 2) e z := by
    let := _o.fact_finrank_tangentSpace (e z)
    refine ⟨?_, ?_⟩
    · rw [hνeq, LinearIsometryEquiv.norm_map, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hT0 z))]
    · rw [mem_orthogonalNormalSpace_iff]
      intro u
      have h1 : Module.finrank ℝ (TangentSpace (𝓡 1) z) = 1 := finrank_euclideanSpace_fin
      obtain ⟨k, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' (X z) (hX0 z)).1 h1 u
      have key : inner ℝ (T z) ((_o.orientationAt (e z)).rightAngleRotation (T z)) = 0 := by
        rw [real_inner_comm]
        exact (_o.orientationAt (e z)).inner_rightAngleRotation_self (T z)
      rw [hνeq, map_smul, LinearIsometryEquiv.map_smul, real_inner_smul_left,
        real_inner_smul_right]
      change k * (‖T z‖⁻¹ * inner ℝ (T z) ((_o.orientationAt (e z)).rightAngleRotation (T z)))
        = 0
      rw [key, mul_zero, mul_zero]
  -- The corresponding unit section of the intrinsic normal bundle trivializes it.
  obtain ⟨u, hu, hu1, -⟩ := e.exists_intrinsicUnitSection (by simp) ν hν hνunit
  have : IsManifold (𝓡 1) (∞ + 1) Circle := by
    simpa using (inferInstance : IsManifold (𝓡 1) ∞ Circle)
  have : IsManifold (𝓡 2) (∞ + 1) S := by simpa using (inferInstance : IsManifold (𝓡 2) ∞ S)
  let F := fun x ↦ e.isImmersion.NormalSpace x hn
  let := e.normalSpaceFiberBundle (P := ℝ) hn (by simp)
  let := e.normalSpaceVectorBundle (P := ℝ) hn (by simp)
  let : RiemannianBundle F := ⟨e.normalRiemannianMetric hn⟩
  let : ∀ x, NormedAddCommGroup (F x) := fun _ ↦ inferInstance
  let : ∀ x, InnerProductSpace ℝ (F x) := fun _ ↦ inferInstance
  have := e.isContMDiffRiemannianBundle_normalRiemannianMetric (P := ℝ) (m := ∞) hn (by simp)
    (by simp)
  refine ⟨VectorBundle.unitSectionDiffeomorph (𝓡 1) ℝ F (Module.finrank_self ℝ) hu hu1,
    fun z ↦ ?_⟩
  rw [VectorBundle.unitSectionDiffeomorph_apply, zero_smul]
  rfl

/-- Hirsch, *Differential Topology*, Chapter 4, §5, Theorem 5.2 (tubular
neighborhoods), applied in the open surface `U`. The orientations of the
curve and surface orient the normal line, hence trivialize it. The zero
section keeps the given parametrization (X l.1619–1624). -/
theorem exists_surfaceCircle_collar (_o : TauCeti.Manifold.Orientation (𝓡 2) S (Fin 2))
    (d : C(Circle, S)) (_he : IsEmbedding d) (_hs : ContMDiff (𝓡 1) (𝓡 2) ∞ d)
    (_hi : ∀ z, Function.Injective (mfderiv (𝓡 1) (𝓡 2) d z))
    (U : Set S) (_hU : IsOpen U) (_hd : range d ⊆ U) :
    ∃ c : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) (Circle × ℝ) S ∞,
      c.source = univ ∧ c.target ⊆ U ∧ ∀ z : Circle, c (z, 0) = d z := by
  let e : SmoothEmbedding (𝓡 1) (𝓡 2) ∞ Circle S :=
    .ofIsSmoothEmbedding d ⟨_hs.isImmersion_of_injective_mfderiv (by simp) _hi, _he⟩
  let := e.instTopologicalSpaceNormalBundle (K := ℝ) (by simp)
  let := e.normalSpaceFiberBundle (P := ℝ) (by simp) (by simp)
  obtain ⟨τ, hτ⟩ := exists_surfaceCircle_normalCoordinates _o e
  obtain ⟨W, hWU, Φ, hΦ, -⟩ := e.exists_diffeomorph_normalBundle_subset (P := ℝ)
    (by simp) _hU (by simpa [e] using _hd)
  let incl := PartialDiffeomorph.subtypeVal (𝓡 2) ∞ W ⟨(τ.trans Φ) (1, 0)⟩
  refine ⟨(τ.trans Φ).toPartialDiffeomorph.trans incl, ?_, ?_, fun z => ?_⟩
  · simp [incl, Diffeomorph.toPartialDiffeomorph_toPartialEquiv]
  · simpa [incl, Diffeomorph.toPartialDiffeomorph_toPartialEquiv] using hWU
  · simpa [incl, hτ, e] using hΦ z

end ExoticS4.External.DiffTop
