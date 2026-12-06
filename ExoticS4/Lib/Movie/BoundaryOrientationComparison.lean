/-
Independent input-link and induced boundary orientations (F l.590-598).
-/
module

public import ExoticS4.Lib.Movie.BoundaryKernel
public import ExoticS4.Lib.Movie.RadialOrientation
public import ExoticS4.Lib.Movie.LinkOrientation

/-!
# Comparing the two input-link orientations

The exterior boundary uses the outward vector pointing into the deleted ball.
The independent link orientation orders tangent, two normals, and positive radius.
These conventions agree: the outward sign and the odd permutation cancel.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FramedCone

open Set Filter Function Module TauCeti
open scoped Manifold ContDiff Topology RealInnerProductSpace

variable (L : FramedLink)

/-- The original cone atlas, used to compare its tangent-first orientation. -/
local instance coneChartedSpaceForBoundaryOrientation :
    ChartedSpace (Fin 2 → ℝ) L.cone := chartedSpace L
/-- Smoothness of the original cone atlas in the orientation comparison. -/
local instance coneSmoothForBoundaryOrientation :
    IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ L.cone := isManifold L
/-- The actual radial exterior retains its original half-space atlas. -/
local instance exteriorChartedSpaceForBoundaryOrientation :
    ChartedSpace (EuclideanHalfSpace (1 + 1)) (exterior L) := exteriorChartedSpace L
/-- Smoothness of the radial exterior in its original half-space atlas. -/
local instance exteriorSmoothForBoundaryOrientation :
    IsManifold (𝓡∂ (1 + 1)) ∞ (exterior L) := exterior_isManifold L
/-- The canonical boundary atlas is the one compared to the independent link. -/
local instance boundarySmoothForBoundaryOrientation :
    IsManifold (𝓡 1) ∞ ↥((𝓡∂ 2).boundary (exterior L)) :=
  isManifold_boundary (n := 1) (k := ∞) (exterior L)
/-- The independent spherical-link regular-level atlas. -/
local instance linkChartedSpaceForBoundaryOrientation :
    ChartedSpace (Fin 1 → ℝ) (linkSupport L) := framedLinkChartedSpace L
/-- Smoothness of the independently supplied spherical-link atlas. -/
local instance linkSmoothForBoundaryOrientation :
    IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ (linkSupport L) := isManifold_framedLink L

/-- The actual exterior tangent plane and the original normal differential
remain an exact sequence at the input boundary. -/
theorem exterior_normal_exact (x : exterior L) :
    Exact (mfderiv (𝓡∂ 2) (𝓡 4) (Subtype.val : exterior L → E4) x).toLinearMap
      (mfderiv (𝓡 4) 𝓘(ℝ, E2) L.f (x : E4)).toLinearMap :=
  LinearMap.exact_iff.mpr (exterior_range_mfderiv L x).symm

/-- The orientation of the actual exterior retains the tangent-first normal rule. -/
theorem exterior_shortExact (x : exterior L) :
    _root_.Orientation.shortExact (exterior_mfderiv_injective L x)
      (exterior_normal_exact L x)
      (isRegularPoint_iff.mp ((patch L).regularOfCover (cover L)
        (exteriorToCone L x) x.property.1))
      ((exteriorOrientation L).orientationAt x) RegularPatch.normalOrientation
      (by simp) (by simp) = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation := by
  obtain ⟨D, hD, hoD⟩ :=
    (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ x).mp
      (exteriorToCone_orientationPreserving L x)
  have hcomp := mfderiv_comp x
    ((embedding L).contMDiff.mdifferentiableAt (by simp))
    ((exteriorToCone_contMDiff L).mdifferentiableAt (by simp))
  change mfderiv (𝓡∂ 2) (𝓡 4) (Subtype.val : exterior L → E4) x = _ at hcomp
  rw [← hD] at hcomp
  have H := _root_.Orientation.map_shortExact
    (exterior_mfderiv_injective L x) (exterior_normal_exact L x)
    (isRegularPoint_iff.mp ((patch L).regularOfCover (cover L)
      (exteriorToCone L x) x.property.1)) (by simp) (by simp)
    ((embedding L).isImmersion.mfderiv_injective (by simp) (exteriorToCone L x))
    ((patch L).tangent_normal_exact (cover L) (exteriorToCone L x))
    (isRegularPoint_iff.mp ((patch L).regularOfCover (cover L)
      (exteriorToCone L x) x.property.1))
    D.toLinearEquiv (LinearEquiv.refl ℝ E4) (LinearEquiv.refl ℝ E2)
    (congrArg ContinuousLinearMap.toLinearMap hcomp.symm) rfl
    ((exteriorOrientation L).orientationAt x) RegularPatch.normalOrientation
  erw [_root_.Orientation.map_refl, _root_.Orientation.map_refl] at H
  simp only [hoD, orientationAt_orientation] at H
  erw [Equiv.refl_apply, Equiv.refl_apply, RegularPatch.shortExact_tangentOrientationAt] at H
  exact H.trans (TauCeti.Manifold.Orientation.orientationAt_model _ _ _)

/-- The independent combined differential uses the original normal map and
positive squared radius, in that order. -/
theorem boundary_normalRadius_derivative (x : ↥((𝓡∂ 2).boundary (exterior L))) :
    linkNormalDerivative L (exteriorBoundaryDiffeomorph L x) =
      (mfderiv (𝓡 4) 𝓘(ℝ, E2) L.f x.val.val).prod (2 • innerSL ℝ x.val.val) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [linkNormalDerivative, mfderiv_eq_fderiv, exteriorBoundaryDiffeomorph_coe]
  change fderiv ℝ (linkEquation L) x.val.val v =
    ((fderiv ℝ L.f x.val.val).prod (2 • innerSL ℝ x.val.val)) v
  exact congrArg (fun A : E4 →L[ℝ] E2 × ℝ => A v)
    (hasFDerivAt_linkEquation L x.val.property.1).fderiv

/-- Squared radius on the actual exterior reads the ambient radial differential. -/
theorem exterior_normSq_derivative (x : exterior L)
    (v : TangentSpace (𝓡∂ 2) x) :
    mvfderiv (𝓡∂ 2) (fun y : exterior L => ‖(y : E4)‖ ^ 2) x v =
      (2 • innerSL ℝ (x : E4))
        (mfderiv (𝓡∂ 2) (𝓡 4) (Subtype.val : exterior L → E4) x v) := by
  have H := mvfderiv_comp_apply x
    ((hasStrictFDerivAt_norm_sq (x : E4)).hasFDerivAt.differentiableAt.mdifferentiableAt)
    ((exterior_contMDiff L).mdifferentiableAt (by simp)) v
  simp only [mvfderiv_eq_fderiv,
    (hasStrictFDerivAt_norm_sq (x : E4)).hasFDerivAt.fderiv] at H
  exact H

/-- Positive radius increases inward at every actual input-boundary point. -/
theorem exterior_radius_inward (x : ↥((𝓡∂ 2).boundary (exterior L))) :
    ∃ a : ℝ, 0 < a ∧ ∀ v : TangentSpace (𝓡∂ 2) x.val,
      (2 • innerSL ℝ x.val.val)
        (mfderiv (𝓡∂ 2) (𝓡 4) (Subtype.val : exterior L → E4) x.val v) =
          a * EuclideanSpace.proj (0 : Fin 2) v := by
  have hρ : mvfderiv (𝓡∂ 2) (fun y : exterior L => ‖(y : E4)‖ ^ 2) x.val =
      (2 • innerSL ℝ x.val.val).comp
        (mfderiv (𝓡∂ 2) (𝓡 4) (Subtype.val : exterior L → E4) x.val) :=
    ContinuousLinearMap.ext (exterior_normSq_derivative L x.val)
  have hs := surjective_scalar_on_exact_kernel (exterior_normal_exact L x.val)
    ((boundary_normalRadius_derivative L x) ▸
      surjective_linkNormalDerivative L (exteriorBoundaryDiffeomorph L x))
  have hne : mvfderiv (𝓡∂ 2) (fun y : exterior L => ‖(y : E4)‖ ^ 2) x.val ≠ 0 :=
    fun hz => let ⟨v, hv⟩ := hs 1
      one_ne_zero (hv.symm.trans (congrArg (fun A => A v) (hρ.symm.trans hz)))
  have hmin : IsLocalMin (fun y : exterior L => ‖(y : E4)‖ ^ 2) x.val :=
    Filter.Eventually.of_forall fun y => by
      nlinarith [(mem_boundary_exterior L x.val).mp x.property, y.property.2,
        sq_nonneg (‖(y : E4)‖ - 1)]
  obtain ⟨a, ha, H⟩ :=
    exists_pos_mvfderiv_eq_smul_chartAt_of_isLocalMin x.property hmin hne
  refine ⟨a, ha, fun v => ?_⟩
  rw [← exterior_normSq_derivative L x.val v, H, smul_apply,
    mvfderiv_chartAt_normal_apply, mfderiv_extChartAt_self]
  rfl

/-- The boundary inclusion inserts zero in the canonical inward coordinate before
applying the actual exterior inclusion differential. -/
theorem boundary_mfderiv_exterior (x : ↥((𝓡∂ 2).boundary (exterior L))) :
    mfderiv (𝓡 1) (𝓡 4) (boundaryInclusion L) x =
      (mfderiv (𝓡∂ 2) (𝓡 4) (Subtype.val : exterior L → E4) x.val).comp
        (euclideanHalfSpaceBoundaryParam 1) := by
  have H := mfderiv_comp x ((exterior_contMDiff L).mdifferentiableAt (by simp))
    ((isImmersion_subtypeVal_boundary (n := 1) (k := ∞) (exterior L)).contMDiff.mdifferentiableAt
      (by simp))
  change mfderiv (𝓡 1) (𝓡 4) (boundaryInclusion L) x = _ at H
  exact H.trans (congrArg
    (fun A => (mfderiv (𝓡∂ 2) (𝓡 4) (Subtype.val : exterior L → E4) x.val).comp A)
    (mfderiv_subtypeVal_boundary x))

/-- The tangent-first orientation of the original ordered normal/radius equation
on the canonical boundary tangent line. -/
def boundaryKernelTangentOrientationAt (x : ↥((𝓡∂ 2).boundary (exterior L))) :
    _root_.Orientation ℝ (TangentSpace (𝓡 1) x) (Fin 1) :=
  _root_.Orientation.shortExactLeft (a := 1) (c := 3)
    ((boundary_isSmoothEmbedding L).isImmersion.mfderiv_injective (by simp) x)
    (LinearMap.exact_iff.mpr (boundary_range_mfderiv L x).symm)
    (surjective_linkNormalDerivative L (exteriorBoundaryDiffeomorph L x))
    (by simp) (by simp) (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
    linkNormalRadiusBasis.orientation

/-- F l.590-598: the independently ordered normal/radius orientation on the
canonical boundary is precisely the induced outward-first orientation. -/
theorem boundaryKernelTangentOrientationAt_eq
    (x : ↥((𝓡∂ 2).boundary (exterior L))) :
    boundaryKernelTangentOrientationAt L x = (boundaryOrientation L).orientationAt x := by
  obtain ⟨a, ha, hra⟩ := exterior_radius_inward L x
  have he : Exact (mfderiv (𝓡 1) (𝓡 4) (boundaryInclusion L) x).toLinearMap
      (linkNormalDerivative L (exteriorBoundaryDiffeomorph L x)).toLinearMap :=
    LinearMap.exact_iff.mpr (boundary_range_mfderiv L x).symm
  rw [boundary_mfderiv_exterior, boundary_normalRadius_derivative] at he
  have H := halfSpaceBoundary_eq_normalRadius
    (mfderiv (𝓡∂ 2) (𝓡 4) (Subtype.val : exterior L → E4) x.val).toLinearMap
    (mfderiv (𝓡 4) 𝓘(ℝ, E2) L.f x.val.val).toLinearMap
    (2 • innerSL ℝ x.val.val).toLinearMap
    (exterior_mfderiv_injective L x.val) (exterior_normal_exact L x.val)
    (isRegularPoint_iff.mp ((patch L).regularOfCover (cover L)
      (exteriorToCone L x.val) x.val.property.1)) ha hra he
    (show Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) L.f x.val.val).prod
      (2 • innerSL ℝ x.val.val)) from (boundary_normalRadius_derivative L x) ▸
        surjective_linkNormalDerivative L (exteriorBoundaryDiffeomorph L x))
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
    RegularPatch.normalOrientation (by simp)
    ((exteriorOrientation L).orientationAt x.val) (exterior_shortExact L x.val)
  have hN : _root_.Orientation.prod RegularPatch.normalOrientation
      (Basis.singleton (Fin 1) ℝ).orientation (by simp) (finrank_self ℝ) =
        linkNormalRadiusBasis.orientation :=
    _root_.Orientation.prod_basis_orientation
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (Basis.singleton (Fin 1) ℝ)
      (by simp) (finrank_self ℝ)
  erw [hN] at H
  have K := shortExactLeft_congr (a := 1) (c := 3)
    (congrArg ContinuousLinearMap.toLinearMap (boundary_mfderiv_exterior L x))
    (congrArg ContinuousLinearMap.toLinearMap (boundary_normalRadius_derivative L x))
    ((boundary_isSmoothEmbedding L).isImmersion.mfderiv_injective (by simp) x)
    (LinearMap.exact_iff.mpr (boundary_range_mfderiv L x).symm)
    (surjective_linkNormalDerivative L (exteriorBoundaryDiffeomorph L x))
    (fun v w hvw => (euclideanHalfSpaceBoundaryParam_injective 1)
      ((exterior_mfderiv_injective L x.val) hvw)) he
    (show Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) L.f x.val.val).prod
      (2 • innerSL ℝ x.val.val)) from (boundary_normalRadius_derivative L x) ▸
        surjective_linkNormalDerivative L (exteriorBoundaryDiffeomorph L x))
    (by simp) (by simp) (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
    linkNormalRadiusBasis.orientation
  exact (K.trans H).trans
    (TauCeti.orientationAt_boundaryOrientation (exteriorOrientation L) x).symm

/-- The independently fixed link orientation is the left orientation of its
actual tangent/normal-radius exact sequence. -/
theorem linkTangentOrientationAt_eq_shortExactLeft (y : linkSupport L) :
    linkTangentOrientationAt L y =
      _root_.Orientation.shortExactLeft (a := 1) (c := 3)
        (injective_linkInclusionDerivative L y)
        (LinearMap.exact_iff.mpr (range_linkInclusionDerivative L y).symm)
        (surjective_linkNormalDerivative L y) (by simp) (by simp)
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
        linkNormalRadiusBasis.orientation := by
  have H := map_exactKernelEquiv_shortExactLeft (a := 1) (c := 3)
    (injective_linkInclusionDerivative L y)
    (LinearMap.exact_iff.mpr (range_linkInclusionDerivative L y).symm)
    (surjective_linkNormalDerivative L y) (by simp) (by simp)
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation linkNormalRadiusBasis.orientation
  exact (_root_.Orientation.map (Fin 1) (linkTangentKernelEquiv L y)).injective
    ((map_linkTangentOrientationAt L y).trans H.symm)

/-- F l.590-598: the unchanged boundary/link diffeomorphism preserves the
independently fixed ordered normal/radius orientation. -/
theorem exteriorBoundaryDiffeomorph_independentOrientationPreserving
    (x : ↥((𝓡∂ 2).boundary (exterior L))) :
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (boundaryOrientation L) (linkOrientation L) (exteriorBoundaryDiffeomorph L) x := by
  obtain ⟨D, hD⟩ :=
    ((exteriorBoundaryDiffeomorph L).isLocalDiffeomorph x).isInvertible_mfderiv (by simp)
  apply (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq
    (boundaryOrientation L) (linkOrientation L) (exteriorBoundaryDiffeomorph L) x D hD).mpr
  have hcomp := boundary_mfderiv_comparison L x
  rw [← hD] at hcomp
  have H := map_shortExactLeft_sameNormal (a := 1) (c := 3)
    ((boundary_isSmoothEmbedding L).isImmersion.mfderiv_injective (by simp) x)
    (LinearMap.exact_iff.mpr (boundary_range_mfderiv L x).symm)
    (surjective_linkNormalDerivative L (exteriorBoundaryDiffeomorph L x))
    (injective_linkInclusionDerivative L (exteriorBoundaryDiffeomorph L x))
    (LinearMap.exact_iff.mpr (range_linkInclusionDerivative L
      (exteriorBoundaryDiffeomorph L x)).symm)
    (surjective_linkNormalDerivative L (exteriorBoundaryDiffeomorph L x))
    (by simp) (by simp) D.toLinearEquiv (LinearEquiv.refl ℝ E4)
    (congrArg ContinuousLinearMap.toLinearMap hcomp.symm) rfl
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation linkNormalRadiusBasis.orientation
  have hO : _root_.Orientation.map (Fin 4) (LinearEquiv.refl ℝ E4)
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation =
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation := by
    simp only [_root_.Orientation.map_refl, Equiv.refl_apply]
  erw [hO] at H
  exact (congrArg (_root_.Orientation.map (Fin 1) D.toLinearEquiv)
    (boundaryKernelTangentOrientationAt_eq L x)).symm.trans
      (H.trans ((linkTangentOrientationAt_eq_shortExactLeft L
        (exteriorBoundaryDiffeomorph L x)).symm.trans
          (linkOrientation_orientationAt L (exteriorBoundaryDiffeomorph L x)).symm))

/-- The induced input-boundary link orientation equals the independently fixed
normal-then-positive-radius orientation, with sign `+1` (F l.590-598). -/
theorem linkBoundaryOrientation_eq_linkOrientation :
    linkBoundaryOrientation L = linkOrientation L := by
  exact ((TauCeti.Manifold.Orientation.eq_pullback_iff (o := linkOrientation L)
    (boundaryOrientation L)
    ((exteriorBoundaryDiffeomorph L).symm.contMDiff.of_le (by simp))
    (fun y => ((exteriorBoundaryDiffeomorph L).symm.isLocalDiffeomorph y).isInvertible_mfderiv
      (by simp)) (by simp)).mpr fun y => by
        simpa using (exteriorBoundaryDiffeomorph_independentOrientationPreserving L
          ((exteriorBoundaryDiffeomorph L).symm y)).diffeomorph_symm (by simp)).symm

end ExoticS4.Movie.FramedCone
