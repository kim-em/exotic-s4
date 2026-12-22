/-
Polar coordinates on a three-dimensional parameter family.
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Basic
public import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Polar coordinates in parameter families

The real polar parametrization `(r, u) ↦ r • u` of a ball in `ℝ³` has the model
`[0, ∞) × S²`, while a manifold with boundary in dimension three is modeled on the half-space.
`ExoticS4.polarModelDiffeomorph` identifies the two product models with a parameter factor
`ℝᵈ`, so charts of the polar domain can be read in the half-space model. The direction map
`ExoticS4.sphereProj` is smooth away from the origin (`ExoticS4.contMDiffAt_sphereProj`), and a
smooth map through the image of a local diffeomorphism lifts along it
(`ExoticS4.exists_contMDiffAt_lift`).
-/

@[expose] public noncomputable section

open Set Function Manifold TauCeti Metric Topology
open scoped ContDiff Manifold Topology

local notation "V₃" => EuclideanSpace ℝ (Fin 3)
local notation "S₂" => sphere (0 : V₃) 1

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

namespace ExoticS4

variable (d : ℕ)

/-- Identify the polar model, parameter times radius times sphere chart, with the half-space
model, parameter times half-space. -/
def polarModelDiffeomorphProd :
    (EuclideanSpace ℝ (Fin d) × EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 2))
      ≃ₘ^∞⟮(𝓡 d).prod ((𝓡∂ 1).prod (𝓡 2)), (𝓡 d).prod (𝓡∂ 3)⟯
      (EuclideanSpace ℝ (Fin d) × EuclideanHalfSpace 3) :=
  let e : (EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 2))
      ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 2), 𝓡∂ 3⟯ EuclideanHalfSpace 3 := by
    exact (Diffeomorph.prodComm (𝓡∂ 1) (𝓡 2) (EuclideanHalfSpace 1)
      (EuclideanSpace ℝ (Fin 2)) ∞).trans
      (EuclideanHalfSpace.collarDiffeomorph 2)
  { toEquiv := (Equiv.refl _).prodCongr e.toEquiv
    contMDiff_toFun := contMDiff_fst.prodMk (e.contMDiff.comp contMDiff_snd)
    contMDiff_invFun := contMDiff_fst.prodMk (e.symm.contMDiff.comp contMDiff_snd) }

/-- A map of product models that is smooth for the product charts is smooth for the models
charted over themselves. -/
theorem contMDiff_modelProd_of_prod
    {f : EuclideanSpace ℝ (Fin d) × EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin d) × EuclideanHalfSpace 3}
    (h : ContMDiff ((𝓡 d).prod ((𝓡∂ 1).prod (𝓡 2))) ((𝓡 d).prod (𝓡∂ 3)) ∞ f) :
    ContMDiff ((𝓡 d).prod ((𝓡∂ 1).prod (𝓡 2))) ((𝓡 d).prod (𝓡∂ 3))
      (M := ModelProd (EuclideanSpace ℝ (Fin d))
        (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 2))))
      (M' := ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 3)) ∞ f := by
  rw [chartedSpaceSelf_prod, chartedSpaceSelf_prod] at h
  erw [chartedSpaceSelf_prod (H := EuclideanSpace ℝ (Fin d))
    (H' := ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 2)))] at h
  exact h

/-- A map of product models that is smooth for the product charts is smooth for the models
charted over themselves, in the inverse direction. -/
theorem contMDiff_modelProd_of_prod'
    {f : EuclideanSpace ℝ (Fin d) × EuclideanHalfSpace 3 →
      EuclideanSpace ℝ (Fin d) × EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 2)}
    (h : ContMDiff ((𝓡 d).prod (𝓡∂ 3)) ((𝓡 d).prod ((𝓡∂ 1).prod (𝓡 2))) ∞ f) :
    ContMDiff ((𝓡 d).prod (𝓡∂ 3)) ((𝓡 d).prod ((𝓡∂ 1).prod (𝓡 2)))
      (M := ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 3))
      (M' := ModelProd (EuclideanSpace ℝ (Fin d))
        (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 2)))) ∞ f := by
  rw [chartedSpaceSelf_prod, chartedSpaceSelf_prod] at h
  erw [chartedSpaceSelf_prod (H := EuclideanSpace ℝ (Fin d))
    (H' := ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 2)))] at h
  exact h

/-- The polar model identification, for the model spaces charted over themselves. -/
def polarModelDiffeomorph :
    ModelProd (EuclideanSpace ℝ (Fin d))
        (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 2)))
      ≃ₘ^∞⟮(𝓡 d).prod ((𝓡∂ 1).prod (𝓡 2)), (𝓡 d).prod (𝓡∂ 3)⟯
      ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 3) where
  toEquiv := (polarModelDiffeomorphProd d).toEquiv
  contMDiff_toFun := contMDiff_modelProd_of_prod d (polarModelDiffeomorphProd d).contMDiff
  contMDiff_invFun := contMDiff_modelProd_of_prod' d (polarModelDiffeomorphProd d).symm.contMDiff



/-- Nonnegative multiples of unit vectors agree only if the factors agree, and then the unit
vectors agree unless the factor is zero. -/
theorem smul_eq_smul_sphere {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) {u v : S₂}
    (h : r • (u : V₃) = s • (v : V₃)) : r = s ∧ (r ≠ 0 → u = v) := by
  have hn := congrArg norm h
  simp only [norm_smul, norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v, mul_one,
    Real.norm_eq_abs, abs_of_nonneg hr, abs_of_nonneg hs] at hn
  subst hn
  exact ⟨rfl, fun hr0 ↦ Subtype.ext (smul_right_injective _ hr0 h)⟩

/-- A fixed unit vector. -/
def sphereBase : S₂ := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The direction of a vector, with a fixed value at the origin. -/
def sphereProj (x : V₃) : S₂ :=
  if h : x = 0 then sphereBase else ⟨‖x‖⁻¹ • x, by simp [norm_smul, h]⟩

/-- Away from the origin, `sphereProj` normalizes. -/
theorem coe_sphereProj {x : V₃} (h : x ≠ 0) : (sphereProj x : V₃) = ‖x‖⁻¹ • x := by
  simp [sphereProj, h]

/-- The direction of a vector depends continuously on it away from the origin. -/
theorem continuousOn_sphereProj : ContinuousOn sphereProj {x | x ≠ 0} := by
  rw [IsInducing.subtypeVal.continuousOn_iff]
  refine ContinuousOn.congr (f := fun y : V₃ ↦ ‖y‖⁻¹ • y) ?_ fun x hx ↦ coe_sphereProj hx
  exact (continuous_norm.continuousOn.inv₀ fun x hx ↦ norm_ne_zero_iff.2 hx).smul
    continuousOn_id

/-- The direction of a vector depends smoothly on it away from the origin. -/
theorem contMDiffAt_sphereProj {x : V₃} (hx : x ≠ 0) :
    ContMDiffAt (𝓡 3) (𝓡 2) ∞ sphereProj x := by
  let U : TopologicalSpace.Opens V₃ := ⟨{y | y ≠ 0}, isOpen_ne⟩
  have hg : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun y : U ↦ ‖(y : V₃)‖⁻¹ • (y : V₃)) := fun y ↦ by
    refine contMDiffAt_subtype_iff (f := fun y : V₃ ↦ ‖y‖⁻¹ • y) (x := y)
      (I := 𝓡 3) (I' := 𝓡 3) |>.2 ?_
    exact (((contDiffAt_norm ℝ y.property).inv (norm_ne_zero_iff.2 y.property)).smul
      contDiffAt_id).contMDiffAt
  have hmem : ∀ y : U, ‖(y : V₃)‖⁻¹ • (y : V₃) ∈ sphere (0 : V₃) 1 := fun y ↦ by
    have : (y : V₃) ≠ 0 := y.property
    simp [norm_smul, this]
  have hs := hg.codRestrict_sphere (n := 2) hmem
  have : (fun y : U ↦ sphereProj (y : V₃)) = Set.codRestrict _ _ hmem := by
    funext y
    exact Subtype.ext (coe_sphereProj y.property)
  exact contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : U)).1 (this ▸ hs _)

/-- A map that is `C^n` at `x` and passes through the image of a local diffeomorphism lifts
along it near `x`. -/
theorem exists_contMDiffAt_lift {𝕂 : Type*} [NontriviallyNormedField 𝕂]
    {E F K : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E] [NormedAddCommGroup F]
    [NormedSpace 𝕂 F] [NormedAddCommGroup K] [NormedSpace 𝕂 K]
    {H G L : Type*} [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace L]
    {I : ModelWithCorners 𝕂 E H} {J : ModelWithCorners 𝕂 F G} {I' : ModelWithCorners 𝕂 K L}
    {P D X : Type*} [TopologicalSpace P] [ChartedSpace H P] [TopologicalSpace D]
    [ChartedSpace G D] [TopologicalSpace X] [ChartedSpace L X] {k : ℕ∞ω}
    {ι : P → D} {y : P} (hι : IsLocalDiffeomorphAt I J k ι y) {F' : X → D} {x : X}
    (hF : ContMDiffAt I' J k F' x) (hx : F' x = ι y) :
    ∃ T : X → P, ContMDiffAt I' I k T x ∧ ι ∘ T =ᶠ[𝓝 x] F' ∧ T x = y := by
  refine ⟨hι.localInverse ∘ F', ?_, ?_, ?_⟩
  · have h := hι.contMDiffAt_localInverse
    rw [← hx] at h
    exact h.comp x hF
  · have h := hι.localInverse_eventuallyEq_right
    rw [← hx] at h
    exact hF.continuousAt.eventually h
  · simp [hx, hι.localInverse_left_inv hι.localInverse_mem_target]

end ExoticS4
