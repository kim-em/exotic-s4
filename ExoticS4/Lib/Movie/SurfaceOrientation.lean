/-
The tangent-first orientation determined by a defining germ (F l.596-598).
-/
module

public import ExoticS4.Lib.Movie.Continuation
public import TauCeti.LinearAlgebra.Orientation.ShortExact

/-!
# Tangent orientations and their compatibility

The ambient orientation and the ordered defining normal coordinates orient the
tangent planes by the short exact sequence, with tangent vectors first. This file
constructs the pointwise orientations of the actual regular sheet and proves their
characterization. `Movie/OrientationContinuity.lean` proves local constancy and
constructs the corresponding manifold orientation.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie.RegularPatch

open Set Filter TauCeti
open scoped Manifold ContDiff Topology

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {S : SurfaceData W} (P : RegularPatch S) (hcover : S.carrier ⊆ P.domain)

/-- The standard ordered orientation of the normal coordinate space. -/
def normalOrientation : _root_.Orientation ℝ E2 (Fin 2) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation

/-- The derivative of the carrier inclusion and the defining differential form a
short exact sequence, including at the old boundary points in a continuation. -/
theorem tangent_normal_exact : letI := P.chartedSpaceOfCover hcover
    ∀ x : S.carrier,
      Function.Exact
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) (Subtype.val : S.carrier → W) x).toLinearMap
        (mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f (x : W)).toLinearMap := by
  exact fun x => LinearMap.exact_iff.mpr (P.range_mfderivOfCover hcover x).symm

/-- F l.596-598: ambient orientation plus ordered normal coordinates determine the
orientation of the actual tangent plane, with the tangent basis placed first. -/
def tangentOrientationAt (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4))
    (x : S.carrier) : letI := P.chartedSpaceOfCover hcover
      _root_.Orientation ℝ (TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x) (Fin 2) :=
  letI := P.chartedSpaceOfCover hcover
  _root_.Orientation.shortExactLeft
    ((P.isSmoothEmbeddingOfCover hcover).isImmersion.mfderiv_injective (by simp) x)
    (P.tangent_normal_exact hcover x)
    (isRegularPoint_iff.mp (P.regularOfCover hcover x x.property))
    (by simp) (by simp) (o.orientationAt (x : W)) normalOrientation

/-- The induced orientation is characterized by recovering the ambient orientation
from tangent vectors followed by lifts of the ordered normal basis. -/
theorem shortExact_tangentOrientationAt
    (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)) :
    letI := P.chartedSpaceOfCover hcover
    ∀ x : S.carrier,
      _root_.Orientation.shortExact
        ((P.isSmoothEmbeddingOfCover hcover).isImmersion.mfderiv_injective (by simp) x)
        (P.tangent_normal_exact hcover x)
        (isRegularPoint_iff.mp (P.regularOfCover hcover x x.property))
        (P.tangentOrientationAt hcover o x) normalOrientation (by simp) (by simp) =
          o.orientationAt (x : W) := by
  exact fun x => _root_.Orientation.shortExact_shortExactLeft _ _ _ _ _ _ _

/-- The tangent orientation is uniquely determined by the tangent-first rule.
This is independent of any choice of normal lifts or tangent basis. -/
theorem tangentOrientationAt_eq_iff
    (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)) :
    letI := P.chartedSpaceOfCover hcover
    ∀ (x : S.carrier) (q : _root_.Orientation ℝ
      (TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x) (Fin 2)),
      P.tangentOrientationAt hcover o x = q ↔
        _root_.Orientation.shortExact
          ((P.isSmoothEmbeddingOfCover hcover).isImmersion.mfderiv_injective (by simp) x)
          (P.tangent_normal_exact hcover x)
          (isRegularPoint_iff.mp (P.regularOfCover hcover x x.property))
          q normalOrientation (by simp) (by simp) = o.orientationAt (x : W) := by
  exact fun x q => _root_.Orientation.shortExactLeft_eq_iff _ _ _ _ _ _ _ _

end ExoticS4.Movie.RegularPatch
