/-
Continuous orientations on radial input surfaces and their boundaries (F l.590-598).
-/
module

public import ExoticS4.Lib.Movie.OrientationContinuity
public import ExoticS4.Lib.Movie.BoundaryComparison
public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.Boundary.InducedOrientation

/-!
# Orienting the radial exterior and its actual boundary

The cone is oriented by its original defining normal coordinates. Its exterior
inherits that orientation through the unchanged tangent plane, including at the
boundary. The canonical outward-first boundary orientation transports through the
boundary/link diffeomorphism to the supplied link atlas.

The link orientation below is explicitly the one induced by the exterior. No
comparison with a separately chosen sphere/normal ordering convention is asserted.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FramedCone

open TauCeti
open scoped Manifold ContDiff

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
/-- The original regular-level atlas on the supplied spherical link. -/
local instance : ChartedSpace (Fin 1 → ℝ) (linkSupport L) := framedLinkChartedSpace L
/-- Smoothness of the supplied spherical-link atlas. -/
local instance : IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ (linkSupport L) := isManifold_framedLink L

/-- F l.596-598: the original cone has a continuous tangent-first orientation from
standard ambient orientation and the original ordered normal defining map. -/
def orientation : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin 2 → ℝ) L.cone (Fin 2) :=
  (patch L).tangentOrientation (cover L) stdOrientation

/-- The cone orientation retains the original short-exact-sequence convention. -/
@[simp] theorem orientationAt_orientation (x : L.cone) :
    (orientation L).orientationAt x =
      (patch L).tangentOrientationAt (cover L) stdOrientation x :=
  (patch L).orientationAt_tangentOrientation (cover L) stdOrientation x

/-- The radial exterior inherits its continuous orientation from the uncut cone.
Its inclusion has invertible differential even at the boundary. -/
def exteriorOrientation : TauCeti.Manifold.Orientation (𝓡∂ 2) (exterior L) (Fin 2) :=
  (orientation L).pullback ((exteriorToCone_contMDiff L).of_le (by simp))
    (exteriorToCone_isInvertible L) (by simp)

/-- The unchanged tangent-plane identification preserves orientation, including
at all original input-boundary points (F l.596-598). -/
theorem exteriorToCone_orientationPreserving (x : exterior L) :
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (exteriorOrientation L) (orientation L) (exteriorToCone L) x :=
  TauCeti.Manifold.Orientation.isOrientationPreservingAt_pullback (orientation L)
    ((exteriorToCone_contMDiff L).of_le (by simp)) (exteriorToCone_isInvertible L) (by simp) x

/-- The exterior orientation is characterized by preserving the cone's orientation
under the unchanged tangent-plane identification. -/
theorem exteriorOrientation_unique
    (q : TauCeti.Manifold.Orientation (𝓡∂ 2) (exterior L) (Fin 2)) :
    q = exteriorOrientation L ↔ ∀ x,
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt
        q (orientation L) (exteriorToCone L) x :=
  TauCeti.Manifold.Orientation.eq_pullback_iff (orientation L)
    ((exteriorToCone_contMDiff L).of_le (by simp)) (exteriorToCone_isInvertible L) (by simp)

/-- The actual radial boundary, oriented with its outward vector first. -/
def boundaryOrientation : TauCeti.Manifold.Orientation (𝓡 1)
    ↥((𝓡∂ 2).boundary (exterior L)) (Fin 1) :=
  TauCeti.boundaryOrientation (n := 1) (exteriorOrientation L)

/-- The orientation of the supplied spherical-link atlas induced by the exterior
boundary. The comparison uses its original ambient points. -/
def linkBoundaryOrientation : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin 1 → ℝ)
    (linkSupport L) (Fin 1) :=
  (boundaryOrientation L).pullback
    ((exteriorBoundaryDiffeomorph L).symm.contMDiff.of_le (by simp))
    (fun x => ((exteriorBoundaryDiffeomorph L).symm.isLocalDiffeomorph x).isInvertible_mfderiv
      (by simp)) (by simp)

/-- The supplied link atlas identifies with the oriented actual radial boundary. -/
theorem exteriorBoundaryDiffeomorph_symm_orientationPreserving (x : linkSupport L) :
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (linkBoundaryOrientation L) (boundaryOrientation L) (exteriorBoundaryDiffeomorph L).symm x :=
  TauCeti.Manifold.Orientation.isOrientationPreservingAt_pullback (boundaryOrientation L)
    ((exteriorBoundaryDiffeomorph L).symm.contMDiff.of_le (by simp))
    (fun y => ((exteriorBoundaryDiffeomorph L).symm.isLocalDiffeomorph y).isInvertible_mfderiv
      (by simp)) (by simp) x

/-- The boundary/link comparison preserves the induced outward-first orientation
in both directions. -/
theorem exteriorBoundaryDiffeomorph_orientationPreserving
    (x : ↥((𝓡∂ 2).boundary (exterior L))) :
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (boundaryOrientation L) (linkBoundaryOrientation L) (exteriorBoundaryDiffeomorph L) x := by
  simpa only [Diffeomorph.symm_symm] using
    (exteriorBoundaryDiffeomorph_symm_orientationPreserving L
      (exteriorBoundaryDiffeomorph L x)).diffeomorph_symm (by simp)

end ExoticS4.Movie.FramedCone
