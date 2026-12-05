/-
Smooth boundary comparison for radial input surfaces (F l.590-598).
-/
module

public import ExoticS4.Lib.Movie.InputBoundary
public import TauCeti.Geometry.Manifold.Boundary.Charts
public import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# The radial boundary has the supplied link's smooth structure

The boundary atlas of the exterior cone and the regular-level atlas of the
original spherical link agree smoothly. The comparison is the identity on ambient
points; it keeps every component and the full defining normal germ.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FramedCone

open Set TauCeti
open scoped Manifold ContDiff Topology

variable (L : FramedLink)

/-- The original regular-level atlas on the uncut cone. -/
local instance : ChartedSpace (Fin 2 → ℝ) L.cone := chartedSpace L
/-- Smoothness of the original cone atlas. -/
local instance : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ L.cone := isManifold L
/-- The original half-space atlas on the radial exterior. -/
local instance : ChartedSpace (EuclideanHalfSpace (1 + 1)) (exterior L) := exteriorChartedSpace L
/-- Smoothness of the radial exterior atlas. -/
local instance : IsManifold (𝓡∂ (1 + 1)) ∞ (exterior L) := exterior_isManifold L

/-- Smoothness of the canonical boundary atlas. -/
local instance : IsManifold (𝓡 1) ∞ ↥((𝓡∂ 2).boundary (exterior L)) :=
  isManifold_boundary (n := 1) (k := ∞) (exterior L)

/-- The unchanged ambient inclusion of the actual radial boundary. -/
def boundaryInclusion (x : ↥((𝓡∂ 2).boundary (exterior L))) : E4 := x.val.val

/-- The radial exterior inclusion has injective differential also at the boundary. -/
theorem exterior_mfderiv_injective (x : exterior L) :
    Function.Injective (mfderiv (𝓡∂ 2) (𝓡 4)
      (Subtype.val : exterior L → E4) x) := by
  rw [show (Subtype.val : exterior L → E4) =
    (Subtype.val : L.cone → E4) ∘ exteriorToCone L from rfl,
    mfderiv_comp x ((embedding L).contMDiff.mdifferentiableAt (by simp))
      ((exteriorToCone_contMDiff L).mdifferentiableAt (by simp)),
    ContinuousLinearMap.coe_comp]
  exact ((embedding L).isImmersion.mfderiv_injective (by simp) _).comp
    (exteriorToCone_isInvertible L x).injective

/-- F l.590-598: the boundary atlas embeds smoothly in the original four-space. -/
theorem boundary_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 4) ∞ (boundaryInclusion L) := by
  refine ⟨ContMDiff.isImmersion_of_injective_mfderiv
    ((exterior_contMDiff L).comp
      (isImmersion_subtypeVal_boundary (n := 1) (k := ∞) (exterior L)).contMDiff)
    (by simp) ?_,
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal⟩
  intro x
  rw [show boundaryInclusion L = (Subtype.val : exterior L → E4) ∘
      (Subtype.val : ↥((𝓡∂ 2).boundary (exterior L)) → exterior L) from rfl,
    mfderiv_comp x ((exterior_contMDiff L).mdifferentiableAt (by simp))
      ((isImmersion_subtypeVal_boundary (n := 1) (k := ∞) (exterior L)).contMDiff.mdifferentiableAt
        (by simp)), ContinuousLinearMap.coe_comp]
  exact (exterior_mfderiv_injective L x.val).comp
    ((isImmersion_subtypeVal_boundary (n := 1) (k := ∞) (exterior L)).mfderiv_injective (by simp) x)

/-- The supplied link atlas, independently constructed as a regular level. -/
local instance : ChartedSpace (Fin 1 → ℝ) (linkSupport L) := framedLinkChartedSpace L
/-- Smoothness of the supplied spherical-link atlas. -/
local instance : IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ (linkSupport L) := isManifold_framedLink L

/-- F l.590-598: the canonical boundary atlas and the supplied link's regular-level
atlas are diffeomorphic by the identity on ambient points. -/
def exteriorBoundaryDiffeomorph :
    ↥((𝓡∂ 2).boundary (exterior L)) ≃ₘ^∞⟮𝓡 1, 𝓘(ℝ, Fin 1 → ℝ)⟯ linkSupport L where
  toEquiv := (exteriorBoundaryHomeomorph L).toEquiv
  contMDiff_toFun := (ContMDiff.iff_comp_isImmersion
    (isSmoothEmbedding_framedLink L).isImmersion).mpr
      ⟨(exteriorBoundaryHomeomorph L).continuous, (boundary_isSmoothEmbedding L).contMDiff⟩
  contMDiff_invFun := (ContMDiff.iff_comp_isImmersion
    (boundary_isSmoothEmbedding L).isImmersion).mpr
      ⟨(exteriorBoundaryHomeomorph L).symm.continuous,
        (isSmoothEmbedding_framedLink L).contMDiff⟩

/-- The smooth boundary comparison changes no ambient point. -/
@[simp] theorem exteriorBoundaryDiffeomorph_coe
    (x : ↥((𝓡∂ 2).boundary (exterior L))) :
    (exteriorBoundaryDiffeomorph L x : E4) = x.val.val := rfl

/-- The inverse smooth boundary comparison changes no ambient point. -/
@[simp] theorem exteriorBoundaryDiffeomorph_symm_coe (x : linkSupport L) :
    ((exteriorBoundaryDiffeomorph L).symm x).val.val = (x : E4) := rfl

/-- The derivative of the boundary comparison preserves the actual ambient tangent
vectors, not merely their underlying points (F l.596-598). -/
theorem boundary_mfderiv_comparison
    (x : ↥((𝓡∂ 2).boundary (exterior L))) :
    mfderiv (𝓡 1) (𝓡 4) (boundaryInclusion L) x =
      (mfderiv 𝓘(ℝ, Fin 1 → ℝ) (𝓡 4) (Subtype.val : linkSupport L → E4)
        (exteriorBoundaryDiffeomorph L x)).comp
        (mfderiv (𝓡 1) 𝓘(ℝ, Fin 1 → ℝ) (exteriorBoundaryDiffeomorph L) x) :=
  mfderiv_comp x ((isSmoothEmbedding_framedLink L).contMDiff.mdifferentiableAt (by simp))
    ((exteriorBoundaryDiffeomorph L).contMDiff.mdifferentiableAt (by simp))

/-- The boundary tangent line is the simultaneous kernel of the original normal
germ and the sphere equation. This is for the canonical manifold-boundary atlas. -/
theorem boundary_range_mfderiv (x : ↥((𝓡∂ 2).boundary (exterior L))) :
    (mfderiv (𝓡 1) (𝓡 4) (boundaryInclusion L) x).range =
      (mfderiv (𝓡 4) 𝓘(ℝ, E2 × ℝ) (linkEquation L) x.val.val).ker := by
  rw [boundary_mfderiv_comparison]
  change LinearMap.range
    ((mfderiv 𝓘(ℝ, Fin 1 → ℝ) (𝓡 4) (Subtype.val : linkSupport L → E4)
      (exteriorBoundaryDiffeomorph L x)).toLinearMap.comp
      (mfderiv (𝓡 1) 𝓘(ℝ, Fin 1 → ℝ) (exteriorBoundaryDiffeomorph L) x).toLinearMap) = _
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
    (((exteriorBoundaryDiffeomorph L).isLocalDiffeomorph x).isInvertible_mfderiv
      (by simp)).surjective)]
  exact range_mfderiv_coe_regularLevelOn
    (fun y hy => (contMDiffAt_linkEquation L hy.1).of_le (by simp))
    (exists_linkEquation_open L).choose_spec
    (fun y hy => isRegularPoint_linkEquation L hy) (by simp)
    (exteriorBoundaryDiffeomorph L x)

end ExoticS4.Movie.FramedCone
