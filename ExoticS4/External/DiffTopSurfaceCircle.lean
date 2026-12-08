module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Orientation.Sphere
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Circle
public import TauCeti.Geometry.Manifold.Riemannian.Orientation.Rotation
public import TauCeti.Geometry.Manifold.Riemannian.Orientation.AlmostComplex
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.UnitSection
public import TauCeti.Geometry.Manifold.VectorBundle.FrameTrivialization
public import TauCeti.Geometry.Manifold.VectorBundle.MaximalAtlas
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-! # A two-sided tubular neighborhood of a parametrized surface circle -/

public noncomputable section

open Bundle Set TauCeti Topology
open scoped Manifold ContDiff Bundle InnerProductSpace
namespace ExoticS4.External.DiffTop

variable {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

/-- Martelli, *Manifolds: An Introduction to Differential Topology and Geometry*,
Proposition 4.7.5, p. 130. The normal line of an orientable hypersurface in an
orientable manifold is trivial. X l.1619–1624 needs the resulting smooth
coordinates along the parametrized circle, carrying each zero to its own fibre. -/
theorem exists_surfaceCircle_normalCoordinates (_o : Manifold.Orientation (𝓡 2) S (Fin 2))
    (e : SmoothEmbedding (𝓡 1) (𝓡 2) ∞ Circle S) :
    letI := e.instTopologicalSpaceNormalBundle (K := ℝ) (by simp)
    letI := e.normalSpaceFiberBundle (P := ℝ) (by simp) (by simp)
    ∃ τ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ), (𝓡 1).prod 𝓘(ℝ)⟯
        TotalSpace ℝ (fun x => e.isImmersion.NormalSpace x (by simp)),
      ∀ z : Circle, τ (z, 0) = zeroSection ℝ _ z := by
  classical
  haveI : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  -- Step 0: ambient metric and orientation data.
  haveI : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) S
  haveI : IsManifold (𝓡 2) (∞ + 1) S := by simpa using (inferInstance : IsManifold (𝓡 2) ∞ S)
  obtain ⟨g⟩ := TauCeti.nonempty_contMDiffRiemannianMetric
    (IB := 𝓡 2) (n := ⊤) (F := EuclideanSpace ℝ (Fin 2))
    (E := fun x : S ↦ TangentSpace (𝓡 2) x)
  letI : RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x) := ⟨g.toRiemannianMetric⟩
  haveI : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  -- Step 1: set up the normal bundle with its metric.
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hdim : Module.finrank ℝ ℝ = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))
      - Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by
    rw [finrank_euclideanSpace, finrank_euclideanSpace]; simp
  letI := e.instTopologicalSpaceNormalBundle (K := ℝ) hn
  letI := e.normalSpaceFiberBundle (P := ℝ) hn hdim
  letI := e.normalSpaceVectorBundle hn hdim
  let F : Circle → Type := fun x => e.isImmersion.NormalSpace x hn
  letI : RiemannianBundle F := ⟨e.normalRiemannianMetric hn⟩
  haveI : IsContMDiffRiemannianBundle (𝓡 1) ∞ ℝ F :=
    e.isContMDiffRiemannianBundle_normalRiemannianMetric (m := ∞) hn (by simp) hdim
  sorry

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
  obtain ⟨W, hWU, Φ, hΦ⟩ := e.exists_diffeomorph_normalBundle_subset (P := ℝ)
    (by simp) _hU (by simpa [e] using _hd)
  let incl := PartialDiffeomorph.subtypeVal (𝓡 2) ∞ W ⟨(τ.trans Φ) (1, 0)⟩
  refine ⟨(τ.trans Φ).toPartialDiffeomorph.trans incl, ?_, ?_, fun z => ?_⟩
  · simp [incl, Diffeomorph.toPartialDiffeomorph_toPartialEquiv]
  · simpa [incl, Diffeomorph.toPartialDiffeomorph_toPartialEquiv] using hWU
  · simpa [incl, hτ, e] using hΦ z

end ExoticS4.External.DiffTop
