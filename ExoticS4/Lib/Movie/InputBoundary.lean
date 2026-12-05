/-
Half-space charts on the radial input model (F l.590-598).
-/
module

public import ExoticS4.Lib.Movie.LinkCharts
public import ExoticS4.Lib.Movie.ClosedSurface
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic

/-!
# The actual radial carrier with boundary

The cone over a framed spherical link has its original regular-level atlas. Cutting
it outside the unit ball gives a smooth half-space atlas with boundary exactly the
original spherical support. All statements concern the original subspace topology.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Metric Filter TauCeti
open scoped Manifold ContDiff Topology RealInnerProductSpace

/-- A single regular patch covers the entire open cone, without adding its vertex. -/
theorem exists_framedConePatch (L : FramedLink) :
    ∃ P : RegularPatch L.toSurfaceData, L.cone ⊆ P.domain := by
  obtain ⟨U, hU, hcone, hgood⟩ := eventually_nhdsSet_iff_exists.mp (L.smooth.and L.zeros)
  exact ⟨{ domain := ⟨U, hU⟩
           zero_iff := fun y => ⟨(hgood y y.property).2, L.f_eq_zero y⟩
           smooth := fun y => (hgood y y.property).1.contMDiffAt
           regular := fun y hy => isRegularPoint_iff_surjective_fderiv.mpr
             (L.submersion y ((hgood y y.property).2 hy)) }, hcone⟩

namespace FramedCone

variable (L : FramedLink)

/-- A covering regular presentation of the original cone. -/
def patch : RegularPatch L.toSurfaceData := (exists_framedConePatch L).choose

/-- The regular presentation covers every original cone point. -/
theorem cover : L.cone ⊆ (patch L).domain := (exists_framedConePatch L).choose_spec

/-- The actual cone, with its subspace topology, is charted by its defining germ. -/
@[instance_reducible]
def chartedSpace : ChartedSpace (Fin 2 → ℝ) L.cone :=
  (patch L).chartedSpaceOfCover (cover L)

/-- The regular-level atlas used locally on the original cone. -/
local instance : ChartedSpace (Fin 2 → ℝ) L.cone := chartedSpace L

/-- The open radial cone is a smooth surface. -/
theorem isManifold : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ L.cone :=
  (patch L).isManifoldOfCover (cover L)

local instance : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ L.cone := isManifold L

/-- The unchanged inclusion of the radial cone is a smooth embedding. -/
theorem embedding : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞
    (Subtype.val : L.cone → E4) := (patch L).isSmoothEmbeddingOfCover (cover L)

/-- Negative squared radius cuts out the exterior as a regular sublevel. -/
def radius (y : L.cone) : ℝ := -‖(y : E4)‖ ^ 2

/-- Squared radius is smooth on the actual cone. -/
theorem smooth_radius : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) ∞ (radius L) :=
  ((contDiff_norm_sq ℝ).contMDiff.neg).comp (embedding L).contMDiff

/-- The radial vector is tangent to the actual cone. -/
theorem exists_radial_tangent (y : L.cone) :
    ∃ v : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) y,
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) (Subtype.val : L.cone → E4) y v =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (y : E4)).symm (y : E4) := by
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (y : E4)).symm (y : E4) ∈
    (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) (Subtype.val : L.cone → E4) y).range
  refine ((patch L).range_mfderivOfCover (cover L) y).symm ▸ ?_
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mfderiv_eq_fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  exact (congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (L.f y)).symm
    (framedLink_fderiv_radial L y.property)).trans (map_zero _)

/-- The radial derivative of negative squared radius is strictly negative. -/
theorem radius_radial (y : L.cone) (v : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) y)
    (hv : mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) (Subtype.val : L.cone → E4) y v =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (y : E4)).symm (y : E4)) :
    mvfderiv 𝓘(ℝ, Fin 2 → ℝ) (radius L) y v = -2 * ‖(y : E4)‖ ^ 2 := by
  change mvfderiv 𝓘(ℝ, Fin 2 → ℝ)
    ((-(fun z : E4 => ‖z‖ ^ 2)) ∘ (Subtype.val : L.cone → E4)) y v = _
  rw [mvfderiv_comp_apply y
    ((hasStrictFDerivAt_norm_sq (y : E4)).hasFDerivAt.neg.differentiableAt.mdifferentiableAt)
    (((embedding L).contMDiff y).mdifferentiableAt (by simp)) v, hv]
  simp only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    (hasStrictFDerivAt_norm_sq (y : E4)).hasFDerivAt.neg.fderiv,
    neg_apply, two_nsmul, add_apply, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, neg_mul]
  ring

/-- Every radial level is regular on the cone; its vertex is excluded. -/
theorem regular_radius (y : L.cone) :
    IsRegularPoint 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) (radius L) y := by
  obtain ⟨v, hv⟩ := exists_radial_tangent L y
  refine isRegularPoint_iff_mvfderiv_ne_zero.mpr fun h => ?_
  have hz : -2 * ‖(y : E4)‖ ^ 2 = 0 :=
    (radius_radial L y v hv).symm.trans (congrArg (fun D => D v) h)
  exact (mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr fun hy => L.zero_notMem (hy ▸ y.property)))) hz

/-- The time-one radial cut is regular on the cone. -/
theorem regularValue_radius : IsRegularValue 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) (radius L) (-1) :=
  isRegularValue_iff.mpr fun y _ => regular_radius L y

/-- The scalar sublevel is precisely the exterior radial carrier. -/
theorem radius_le_iff (y : L.cone) : radius L y ≤ -1 ↔ 1 ≤ ‖(y : E4)‖ := by
  change -‖(y : E4)‖ ^ 2 ≤ -1 ↔ 1 ≤ ‖(y : E4)‖
  constructor <;> intro h <;> nlinarith [norm_nonneg (y : E4)]

/-- The radial boundary level is the original unit sphere. -/
theorem radius_eq_iff (y : L.cone) : radius L y = -1 ↔ ‖(y : E4)‖ = 1 := by
  change -‖(y : E4)‖ ^ 2 = -1 ↔ ‖(y : E4)‖ = 1
  constructor <;> intro h <;> nlinarith [norm_nonneg (y : E4)]

/-- The regular radial sublevel carries its preferred half-space atlas. -/
@[instance_reducible]
def sublevelChartedSpace : ChartedSpace (EuclideanHalfSpace 2)
    {y : L.cone | radius L y ≤ -1} :=
  scalarRegularSublevelChartedSpace ((smooth_radius L).of_le (by simp))
    (regularValue_radius L) (by simp)

/-- The preferred half-space atlas used locally on the radial sublevel. -/
local instance : ChartedSpace (EuclideanHalfSpace 2)
    {y : L.cone | radius L y ≤ -1} := sublevelChartedSpace L

/-- The exterior cone is a smooth surface with boundary. -/
theorem sublevel_isManifold : IsManifold (𝓡∂ 2) ∞ {y : L.cone | radius L y ≤ -1} :=
  isManifold_scalarRegularSublevel (regularValue_radius L) (by simp) (by simp) (smooth_radius L)

local instance : IsManifold (𝓡∂ 2) ∞ {y : L.cone | radius L y ≤ -1} := sublevel_isManifold L

/-- The regular radial sublevel includes smoothly into the open cone. -/
theorem sublevel_contMDiff : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℝ) ∞
    (Subtype.val : {y : L.cone | radius L y ≤ -1} → L.cone) :=
  contMDiff_subtypeVal_scalarRegularSublevel (regularValue_radius L) (by simp)
    (by simp) (smooth_radius L)

/-- The actual radial carrier outside the unit input ball. -/
def exterior : Set E4 := {y | y ∈ L.cone ∧ 1 ≤ ‖y‖}

/-- The sublevel and exterior descriptions have precisely the same points and topology. -/
def exteriorHomeomorph : exterior L ≃ₜ {y : L.cone | radius L y ≤ -1} where
  toFun y := ⟨⟨y, y.property.1⟩, (radius_le_iff L _).mpr y.property.2⟩
  invFun y := ⟨y.val.val, y.val.property, (radius_le_iff L _).mp y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The half-space atlas is on the original exterior carrier in four-space. -/
@[instance_reducible]
def exteriorChartedSpace : ChartedSpace (EuclideanHalfSpace 2) (exterior L) :=
  (exteriorHomeomorph L).pullbackChartedSpace

/-- F l.590-598: the radial model's original exterior carrier is a smooth manifold
with boundary, rather than merely a boundaryless continuation of that carrier. -/
theorem exterior_isManifold : letI := exteriorChartedSpace L
    IsManifold (𝓡∂ 2) ∞ (exterior L) :=
  (exteriorHomeomorph L).pullback_isManifold (𝓡∂ 2) ∞

/-- The sublevel boundary is exactly the unit-radius slice of the cone. -/
theorem mem_boundary_sublevel (y : {y : L.cone | radius L y ≤ -1}) :
    y ∈ (𝓡∂ 2).boundary {y : L.cone | radius L y ≤ -1} ↔ ‖(y.val : E4)‖ = 1 :=
  (Set.ext_iff.mp (boundary_scalarRegularSublevel (regularValue_radius L) (by simp)
    (by simp) (smooth_radius L)) y).trans (radius_eq_iff L y.val)

/-- The original exterior carrier has boundary precisely the original spherical link. -/
theorem mem_boundary_exterior (y : exterior L) : letI := exteriorChartedSpace L
    y ∈ (𝓡∂ 2).boundary (exterior L) ↔ ‖(y : E4)‖ = 1 := by
  let := exteriorChartedSpace L
  have := exterior_isManifold L
  have h := (((exteriorHomeomorph L).pullbackDiffeomorph (𝓡∂ 2) ∞).isLocalDiffeomorph y
    |>.isBoundaryPoint_iff (by simp))
  simp only [Homeomorph.coe_pullbackDiffeomorph] at h
  exact h.trans (mem_boundary_sublevel L ((exteriorHomeomorph L) y))

/-- The exterior carrier includes smoothly into four-space, also at its boundary. -/
theorem exterior_contMDiff : letI := exteriorChartedSpace L
    ContMDiff (𝓡∂ 2) (𝓡 4) ∞ (Subtype.val : exterior L → E4) := by
  let := exteriorChartedSpace L
  have h := ((embedding L).contMDiff.comp (sublevel_contMDiff L)).comp
    ((exteriorHomeomorph L).pullbackDiffeomorph (𝓡∂ 2) ∞).contMDiff
  simp only [Homeomorph.coe_pullbackDiffeomorph] at h
  convert h using 1
  rfl

/-- Identifying the boundary with the original labelled spherical support changes
neither its points nor its topology. No circle parametrization is chosen. -/
def exteriorBoundaryHomeomorph :
    letI := exteriorChartedSpace L
    ↥((𝓡∂ 2).boundary (exterior L)) ≃ₜ linkSupport L :=
  letI := exteriorChartedSpace L
  { toFun := fun y => ⟨y.val.val, y.val.property.1,
      mem_sphere_zero_iff_norm.mpr ((mem_boundary_exterior L y.val).mp y.property)⟩
    invFun := fun y => ⟨⟨y.val, y.property.1,
      (mem_sphere_zero_iff_norm.mp y.property.2).ge⟩,
      (mem_boundary_exterior L _).mpr (mem_sphere_zero_iff_norm.mp y.property.2)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

section ExteriorDifferential

/-- The pulled-back half-space atlas used for exterior tangent calculations. -/
local instance : ChartedSpace (EuclideanHalfSpace 2) (exterior L) := exteriorChartedSpace L
local instance : IsManifold (𝓡∂ 2) ∞ (exterior L) := exterior_isManifold L

/-- The exterior-to-cone inclusion, keeping all original points. -/
def exteriorToCone (y : exterior L) : L.cone := ⟨y, y.property.1⟩

/-- The inclusion into the uncut cone is smooth across the radial boundary. -/
theorem exteriorToCone_contMDiff : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℝ) ∞
    (exteriorToCone L) := by
  have h := (sublevel_contMDiff L).comp
    ((exteriorHomeomorph L).pullbackDiffeomorph (𝓡∂ 2) ∞).contMDiff
  simp only [Homeomorph.coe_pullbackDiffeomorph] at h
  convert h using 1
  rfl

/-- Cutting at unit radius does not change the tangent plane, even at the boundary. -/
theorem exteriorToCone_isInvertible (y : exterior L) :
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℝ) (exteriorToCone L) y).IsInvertible := by
  let := sublevelChartedSpace L
  have h := ((exteriorHomeomorph L).pullbackDiffeomorph (𝓡∂ 2) ∞).isLocalDiffeomorph y
  simp only [Homeomorph.coe_pullbackDiffeomorph] at h
  exact isInvertible_mfderiv_comp
    (isInvertible_mfderiv_subtypeVal_scalarRegularSublevel (n := 1)
      ((smooth_radius L).of_le (by simp)) (regularValue_radius L) (by simp)
      ((exteriorHomeomorph L) y)) (h.isInvertible_mfderiv (by simp))

/-- F l.596-598: the original defining differential cuts out the full tangent plane
of the exterior, including its boundary points. -/
theorem exterior_range_mfderiv (y : exterior L) :
    (mfderiv (𝓡∂ 2) (𝓡 4) (Subtype.val : exterior L → E4) y).range =
      (mfderiv (𝓡 4) 𝓘(ℝ, E2) L.f (y : E4)).ker := by
  have hcomp := mfderiv_comp y
    ((embedding L).contMDiff.mdifferentiableAt (by simp))
    ((exteriorToCone_contMDiff L).mdifferentiableAt (by simp))
  change mfderiv (𝓡∂ 2) (𝓡 4) (Subtype.val : exterior L → E4) y = _ at hcomp
  rw [hcomp]
  change LinearMap.range
    ((mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) (Subtype.val : L.cone → E4)
      (exteriorToCone L y)).toLinearMap.comp
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℝ) (exteriorToCone L) y).toLinearMap) = _
  rw [LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (exteriorToCone_isInvertible L y).surjective)]
  exact (patch L).range_mfderivOfCover (cover L) (exteriorToCone L y)

end ExteriorDifferential

end FramedCone

section Filling

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {H : FramedLink → Type} {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}
  {c : SurfaceData W}

/-- F l.590-598: the original filling agrees with the half-space radial carrier
on both sides of its input sphere. The interior side is excluded by the actual hole. -/
theorem filling_inputCarrierGerm (F : Filling H W o c) (i : Fin F.n) :
    ∀ᶠ y in 𝓝ˢ (sphere (0 : E4) 1),
      F.chart i y ∈ F.surface.carrier ↔ y ∈ FramedCone.exterior (F.link i) := by
  filter_upwards [F.collar i] with y hy
  by_cases hr : 1 ≤ ‖y‖
  · simpa only [FramedCone.exterior, mem_ofPred_eq, hr, and_true] using hy.2 hr
  · have hh : F.chart i y ∈ ⋃ j, F.chart j '' ball (0 : E4) 1 :=
      mem_iUnion.mpr ⟨i, ⟨y, mem_ball_zero_iff.mpr (lt_of_not_ge hr), rfl⟩⟩
    have hn : F.chart i y ∉ F.surface.carrier :=
      fun hs => Set.disjoint_left.mp F.isFramedSurface.disjoint hs hh
    simp [FramedCone.exterior, hr, hn]

/-- F l.590-598: one neighbourhood of the whole input sphere simultaneously retains
the original oriented ambient chart, the full defining map and the exterior carrier. -/
theorem filling_exists_inputModel (F : Filling H W o c) (i : Fin F.n) :
    ∃ U : TopologicalSpace.Opens E4, sphere (0 : E4) 1 ⊆ U ∧
      InjOn (F.chart i) U ∧ ∀ y ∈ U,
        IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (F.chart i) y ∧
        TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o (F.chart i) y ∧
        F.surface.f (F.chart i y) = (F.link i).f y ∧
        (F.chart i y ∈ F.surface.carrier ↔ y ∈ FramedCone.exterior (F.link i)) := by
  obtain ⟨A, hA, hSA, hmodel⟩ := eventually_nhdsSet_iff_exists.mp
    ((F.collar i).and (filling_inputCarrierGerm F i))
  obtain ⟨B, hB, hBB, hinj, hdiff⟩ := F.isBallChart i
  exact ⟨⟨A ∩ B, hA.inter hB⟩,
    fun y hy => ⟨hSA hy, hBB (sphere_subset_closedBall hy)⟩,
    hinj.mono inter_subset_right,
    fun y hy => ⟨(hdiff y hy.2).1, (hdiff y hy.2).2,
      (hmodel y hy.1).1.1, (hmodel y hy.1).2⟩⟩

/-- The input model is carried by one actual open ambient embedding around the
whole input sphere; its normal map and exterior carrier are unchanged (F l.590-598). -/
theorem filling_exists_inputEmbeddingModel (F : Filling H W o c) (i : Fin F.n) :
    ∃ U : TopologicalSpace.Opens E4, sphere (0 : E4) 1 ⊆ U ∧
      Topology.IsOpenEmbedding (fun y : U => F.chart i y) ∧ ∀ y : U,
        F.surface.f (F.chart i y) = (F.link i).f y ∧
        (F.chart i y ∈ F.surface.carrier ↔ y.val ∈ FramedCone.exterior (F.link i)) := by
  obtain ⟨U, hU, hinj, hmodel⟩ := filling_exists_inputModel F i
  have hlocal : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (fun y : U => F.chart i y) :=
    fun y => IsLocalDiffeomorphAt.comp (hg := (hmodel y y.property).1)
      (hf := isLocalDiffeomorph_subtype_val y)
  exact ⟨U, hU, hlocal.isLocalHomeomorph.isOpenEmbedding_of_injective
    (fun y z h => Subtype.ext (hinj y.property z.property h)),
    fun y => (hmodel y y.property).2.2⟩

/-- F l.590-598: an open piece of the original radial exterior is homeomorphic to
an open piece of the original filling carrier, by exactly the supplied input chart.
The homeomorphism covers the whole input sphere and uses the subspace topologies. -/
theorem filling_exists_inputSurfaceHomeomorph (F : Filling H W o c) (i : Fin F.n) :
    ∃ (U : TopologicalSpace.Opens E4) (V : TopologicalSpace.Opens W),
      sphere (0 : E4) 1 ⊆ U ∧
      ∃ e : {y : U | y.val ∈ FramedCone.exterior (F.link i)} ≃ₜ
        {x : V | x.val ∈ F.surface.carrier},
        ∀ y, ((e y).val : W) = F.chart i y.val.val := by
  obtain ⟨U, hU, hemb, hmodel⟩ := filling_exists_inputEmbeddingModel F i
  let V : TopologicalSpace.Opens W := ⟨range (fun y : U => F.chart i y), hemb.isOpen_range⟩
  let e : U ≃ₜ V := hemb.isEmbedding.toHomeomorph
  have he (y : U) : (e y : W) = F.chart i y :=
    hemb.isEmbedding.toHomeomorph_apply_coe y
  let e' : {y : U | y.val ∈ FramedCone.exterior (F.link i)} ≃ₜ
      {x : V | x.val ∈ F.surface.carrier} :=
    e.subtype (fun y => by simpa only [Set.mem_ofPred_eq, he] using (hmodel y).2.symm)
  exact ⟨U, V, hU, e', fun y => by
    simpa only [e', Homeomorph.subtype_apply_coe] using he y.val⟩

end Filling

end ExoticS4.Movie
