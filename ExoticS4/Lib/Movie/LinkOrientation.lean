/-
The ordered framing-and-radius kernel on the actual link (F l.582–586, 590–591).
-/
module

public import ExoticS4.Lib.Movie.LinkCharts
public import TauCeti.Analysis.Normed.Module.Orientation
public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Topology.VectorBundle.Trivialization
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The regular-level orientation of the actual spherical link

The original two normal coordinates followed by squared radius give an ordered
rank-three equation in the original four-space. Its kernel is the actual tangent
line. Compatibility with an outward-first sphere/cone orientation requires its
own ordering comparison; no blue-orientation convention is silently changed.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Function Module TauCeti
open scoped Manifold ContDiff Topology

variable (L : FramedLink)

/-- Use the regular-level atlas on the original spherical carrier. -/
local instance : ChartedSpace (Fin 1 → ℝ) (linkSupport L) := framedLinkChartedSpace L
/-- The original spherical carrier is smooth for its regular-level atlas. -/
local instance : IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ (linkSupport L) := isManifold_framedLink L

/-- The ordered normal/radius differential, in the original ambient coordinates. -/
def linkNormalDerivative (x : linkSupport L) : E4 →L[ℝ] E2 × ℝ :=
  mfderiv (𝓡 4) 𝓘(ℝ, E2 × ℝ) (linkEquation L) (x : E4)

/-- The original component has the full rank-three defining differential. -/
theorem surjective_linkNormalDerivative (x : linkSupport L) :
    Surjective (linkNormalDerivative L x) :=
  isRegularPoint_iff.mp (isRegularPoint_linkEquation L x.property)

/-- The differential of the original inclusion in the regular-level atlas. -/
def linkInclusionDerivative (x : linkSupport L) :
    TangentSpace 𝓘(ℝ, Fin 1 → ℝ) x →L[ℝ] E4 :=
  mfderiv 𝓘(ℝ, Fin 1 → ℝ) (𝓡 4) (Subtype.val : linkSupport L → E4) x

/-- No original tangent direction is collapsed. -/
theorem injective_linkInclusionDerivative (x : linkSupport L) :
    Injective (linkInclusionDerivative L x) :=
  (isSmoothEmbedding_framedLink L).isImmersion.mfderiv_injective (by simp) x

/-- The kernel is exactly the original tangent line, not just an abstract line of
matching dimension. -/
theorem range_linkInclusionDerivative (x : linkSupport L) :
    (linkInclusionDerivative L x).range = (linkNormalDerivative L x).ker := by
  exact range_mfderiv_coe_regularLevelOn
    (fun y hy => (contMDiffAt_linkEquation L hy.1).of_le (by simp))
    (exists_linkEquation_open L).choose_spec
    (fun y hy => isRegularPoint_linkEquation L hy) (by simp) x

/-- The actual tangent space identified with the actual ambient kernel. -/
def linkTangentKernelEquiv (x : linkSupport L) :
    TangentSpace 𝓘(ℝ, Fin 1 → ℝ) x ≃ₗ[ℝ] (linkNormalDerivative L x).ker :=
  (LinearEquiv.ofInjective (linkInclusionDerivative L x).toLinearMap
    (injective_linkInclusionDerivative L x)).trans
    (LinearEquiv.ofEq _ _ (range_linkInclusionDerivative L x))

/-- The kernel equivalence is the unchanged ambient inclusion differential. -/
@[simp] theorem coe_linkTangentKernelEquiv (x : linkSupport L)
    (v : TangentSpace 𝓘(ℝ, Fin 1 → ℝ) x) :
    (linkTangentKernelEquiv L x v : E4) = linkInclusionDerivative L x v := by
  rfl

/-- The original normal/radius kernel has dimension one. -/
theorem finrank_linkNormalDerivative_ker (x : linkSupport L) :
    Module.finrank ℝ (linkNormalDerivative L x).ker = 1 := by
  simpa using (linkTangentKernelEquiv L x).finrank_eq.symm

/-- The fixed ordered normal coordinates followed by the radius coordinate. -/
def linkNormalRadiusBasis : Basis (Fin 3) ℝ (E2 × ℝ) :=
  ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.prod
    (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv

/-- Pointwise kernel orientation, tangent first and normal/radius coordinates
last. This fixed ordering has not been identified with outward-first sphere orientation. -/
def linkKernelOrientationAt (x : linkSupport L) :
    _root_.Orientation ℝ (linkNormalDerivative L x).ker (Fin 1) :=
  _root_.Orientation.shortExactLeft (LinearMap.ker _).subtype_injective
    (LinearMap.exact_subtype_ker_map _) (surjective_linkNormalDerivative L x)
    (finrank_linkNormalDerivative_ker L x) (by simp)
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation linkNormalRadiusBasis.orientation

/-- The corresponding pointwise orientation on the original tangent line. -/
def linkTangentOrientationAt (x : linkSupport L) :
    _root_.Orientation ℝ (TangentSpace 𝓘(ℝ, Fin 1 → ℝ) x) (Fin 1) :=
  _root_.Orientation.map (Fin 1) (linkTangentKernelEquiv L x).symm (linkKernelOrientationAt L x)

/-- The tangent orientation reads as the original ordered kernel orientation. -/
@[simp] theorem map_linkTangentOrientationAt (x : linkSupport L) :
    _root_.Orientation.map (Fin 1) (linkTangentKernelEquiv L x) (linkTangentOrientationAt L x) =
      linkKernelOrientationAt L x := by
  simp [linkTangentOrientationAt]

/-- The original ordered differential varies continuously along the actual carrier. -/
theorem continuous_linkNormalDerivative : Continuous (linkNormalDerivative L) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  convert! ((contMDiffAt_linkEquation L x.property.1).contDiffAt.continuousAt_fderiv
    (by simp)).comp continuous_subtypeVal.continuousAt using 1
  ext y v <;> simp only [linkNormalDerivative, mfderiv_eq_fderiv] <;> rfl

/-- A fixed tangent coordinate gives a continuous actual ambient tangent vector. -/
theorem continuousAt_linkChartVector (x : linkSupport L) (v : Fin 1 → ℝ) :
    ContinuousAt (fun y => linkInclusionDerivative L y
      ((trivializationAt (Fin 1 → ℝ) (TangentSpace 𝓘(ℝ, Fin 1 → ℝ)) x).symm y v)) x := by
  have hs : ContinuousAt (fun y : linkSupport L =>
      (⟨y, (trivializationAt (Fin 1 → ℝ) (TangentSpace 𝓘(ℝ, Fin 1 → ℝ)) x).symm y v⟩ :
        TangentBundle 𝓘(ℝ, Fin 1 → ℝ) (linkSupport L))) x :=
    ((trivializationAt (Fin 1 → ℝ) (TangentSpace 𝓘(ℝ, Fin 1 → ℝ)) x).continuousAt_mk_symm
      (FiberBundle.mem_baseSet_trivializationAt' x) v).comp
        (f := fun y : linkSupport L => (y, v))
        (continuousAt_id.prodMk continuousAt_const)
  exact continuous_snd.continuousAt.comp
    ((tangentBundleModelSpaceHomeomorph (𝓡 4)).continuous.continuousAt.comp
      (((isSmoothEmbedding_framedLink L).contMDiff.continuous_tangentMap
        (by simp)).continuousAt.comp hs))

/-- The framing/radius orientation is locally constant in the actual tangent atlas. -/
theorem eventually_map_linkTangentOrientationAt (x : linkSupport L) :
    ∀ᶠ y in 𝓝 x, ∀ hy : y ∈
      (trivializationAt (Fin 1 → ℝ) (TangentSpace 𝓘(ℝ, Fin 1 → ℝ)) x).baseSet,
      (trivializationAt (Fin 1 → ℝ) (TangentSpace 𝓘(ℝ, Fin 1 → ℝ)) x).mapOrientation (Fin 1)
        hy (linkTangentOrientationAt L y) =
      (trivializationAt (Fin 1 → ℝ) (TangentSpace 𝓘(ℝ, Fin 1 → ℝ)) x).mapOrientation (Fin 1)
        (FiberBundle.mem_baseSet_trivializationAt' x) (linkTangentOrientationAt L x) := by
  let e := trivializationAt (Fin 1 → ℝ) (TangentSpace 𝓘(ℝ, Fin 1 → ℝ)) x
  let k (y : linkSupport L) (hy : y ∈ e.baseSet) :
      Basis (Fin 1) ℝ (linkNormalDerivative L y).ker :=
    (Pi.basisFun ℝ (Fin 1)).map
      ((e.linearEquivAt ℝ y hy).symm.trans (linkTangentKernelEquiv L y))
  have hv : Tendsto (fun y i => linkInclusionDerivative L y
      (e.symm y (Pi.basisFun ℝ (Fin 1) i))) (𝓝 x)
        (𝓝 fun i => (k x (FiberBundle.mem_baseSet_trivializationAt' x) i : E4)) :=
    tendsto_pi_nhds.mpr fun i => (continuousAt_linkChartVector L x _).tendsto
  have h := _root_.Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto
    (continuous_linkNormalDerivative L).continuousAt.tendsto
    (surjective_linkNormalDerivative L x) (k x (FiberBundle.mem_baseSet_trivializationAt' x)) hv
    (show finrank ℝ (E2 × ℝ) = 3 by simp)
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation linkNormalRadiusBasis.orientation
  filter_upwards [h] with y hy
  intro hybase
  have hk := hy (surjective_linkNormalDerivative L y) (finrank_linkNormalDerivative_ker L y)
    (k y hybase) (fun _ => rfl)
  change (k y hybase).orientation = linkKernelOrientationAt L y ↔
    (k x (FiberBundle.mem_baseSet_trivializationAt' x)).orientation =
      linkKernelOrientationAt L x at hk
  simp only [k, Basis.orientation_map, _root_.Orientation.map_trans,
    ← map_linkTangentOrientationAt, Equiv.apply_eq_iff_eq] at hk
  simp only [← _root_.Orientation.map_symm, Equiv.symm_apply_eq] at hk
  exact ((Pi.basisFun ℝ (Fin 1)).eq_iff_eq_orientation_iff _ _).mpr
    (by simpa only [Bundle.Trivialization.mapOrientation_apply, eq_comm] using hk)

/-- The actual link tangent bundle with its continuous ordered-kernel orientation. -/
def linkTangentBundleOrientation :
    TauCeti.VectorBundleOrientation (Fin 1 → ℝ)
      (TangentSpace 𝓘(ℝ, Fin 1 → ℝ) : linkSupport L → Type) (Fin 1) where
  toFun := linkTangentOrientationAt L
  eventually_mapOrientation_eq' := eventually_map_linkTangentOrientationAt L

/-- A manifold orientation constructed from the original framing and radius.
The convention is tangent first, then the two normal coordinates, then radius. -/
def linkOrientation : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin 1 → ℝ) (linkSupport L) (Fin 1) :=
  TauCeti.Manifold.Orientation.ofVectorBundleOrientation (Pi.basisFun ℝ (Fin 1)).orientation
    (by simp) (linkTangentBundleOrientation L)

/-- The constructed manifold orientation has exactly the original kernel orientation. -/
@[simp] theorem linkOrientation_orientationAt (x : linkSupport L) :
    (linkOrientation L).orientationAt x = linkTangentOrientationAt L x :=
  TauCeti.Manifold.Orientation.orientationAt_ofVectorBundleOrientation _ _ _ _

end ExoticS4.Movie
