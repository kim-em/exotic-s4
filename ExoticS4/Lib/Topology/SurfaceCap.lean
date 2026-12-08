/-
Capping the boundary circles of a compact oriented surface by disks.
-/
module

public import TauCeti.Geometry.Manifold.Orientation.OneDimensional
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
public import TauCeti.Geometry.Manifold.Instances.HalfLine
public import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
public import TauCeti.Geometry.Manifold.Boundary.Interior
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
public import ExoticS4.Paper.Manifold.OpenGlue
public import TauCeti.Geometry.Manifold.Orientation.Glue
public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.Orientation.Euclidean
public import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.Boundary.Collar.Interior
public import TauCeti.Geometry.Manifold.Boundary.InducedOrientation
public import TauCeti.Geometry.Manifold.Boundary.Collar.Existence

/-!
# Capping a compact oriented surface

Let `N` be a compact connected oriented smooth surface with boundary. Each boundary component is
a circle (`ExoticS4.SurfaceCap.exists_circle_connectedComponent`). We glue a disk of radius two
to the interior of `N` along each circle, matching the annulus `1 < |z| < 2` with a collar of the
circle (`ExoticS4.SurfaceCap.CapData.Capped`). Precomposing some of the circles with complex
conjugation makes every gluing map preserve orientation (`ExoticS4.SurfaceCap.exists_flip`), so
the result is oriented (`ExoticS4.SurfaceCap.CapData.nonempty_orientation`). Pushing the
punctured disks radially into the collar shows that the surface minus the disk centres is
homotopy equivalent to `N` (`ExoticS4.SurfaceCap.CapData.nonempty_homotopyEquiv_compl_centres`).

The main result is `ExoticS4.SurfaceCap.exists_capped`.
-/

@[expose] public section
open Set Function TauCeti TauCeti.EuclideanHalfSpace Filter Topology
open scoped ContDiff Manifold ContinuousMap

namespace ExoticS4.SurfaceCap

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
variable {B : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin 1)) B] [IsManifold (𝓡 1) ∞ B]

/-- Each component of a compact oriented `1`-manifold is the image of an injective local
diffeomorphism from the circle. -/
theorem exists_circle_connectedComponent (o : Manifold.Orientation (𝓡 1) B (Fin 1)) (x : B) :
    ∃ φ : Circle → B, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ φ ∧ Injective φ ∧
      range φ = connectedComponent x := by
  have : LocallyConnectedSpace B := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) B
  let C : TopologicalSpace.Opens B := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have : CompactSpace C := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : PreconnectedSpace C :=
    Subtype.preconnectedSpace isPreconnected_connectedComponent
  obtain ⟨e, -, -⟩ := exists_diffeomorph_circle_apply_one_eq_and_isOrientationPreservingAt
    (o.restrict C) ⟨x, mem_connectedComponent⟩
  refine ⟨Subtype.val ∘ e, ?_, Subtype.val_injective.comp e.injective, ?_⟩
  · exact fun z ↦ IsLocalDiffeomorphAt.comp (hf := e.isLocalDiffeomorph z)
      (hg := isLocalDiffeomorph_subtype_val (e z))
  · rw [range_comp, (show range e = univ from range_eq_univ.2 e.surjective), image_univ,
      Subtype.range_coe]; rfl

/-- The direction of a complex number, with a fixed value at the origin. -/
noncomputable def circleProj (z : ℂ) : Circle :=
  if h : z = 0 then 1 else
    ⟨‖z‖⁻¹ • z, show ‖z‖⁻¹ • z ∈ Metric.sphere (0 : ℂ) 1 by simp [h]⟩

/-- The radial projection of a nonzero complex number to the circle. -/
theorem coe_circleProj {z : ℂ} (h : z ≠ 0) : (circleProj z : ℂ) = ‖z‖⁻¹ • z := by
  simp [circleProj, h]

/-- The radial projection to the circle is smooth away from `0`. -/
theorem contMDiffAt_circleProj {z : ℂ} (hz : z ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ circleProj z := by
  let U : TopologicalSpace.Opens ℂ := ⟨{y | y ≠ 0}, isOpen_ne⟩
  have hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y : U ↦ ‖(y : ℂ)‖⁻¹ • (y : ℂ)) := fun y ↦ by
    refine contMDiffAt_subtype_iff (f := fun y : ℂ ↦ ‖y‖⁻¹ • y) (x := y)
      (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) |>.2 ?_
    exact (((contDiffAt_norm ℝ y.property).inv (norm_ne_zero_iff.2 y.property)).smul
      contDiffAt_id).contMDiffAt
  have hmem : ∀ y : U, ‖(y : ℂ)‖⁻¹ • (y : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := fun y ↦ by
    have : (y : ℂ) ≠ 0 := y.property
    simp [this]
  have hs := hg.codRestrict_sphere (n := 1) hmem
  have : (fun y : U ↦ circleProj (y : ℂ)) = Set.codRestrict _ _ hmem := by
    funext y
    exact Subtype.ext (coe_circleProj y.property)
  exact contMDiffAt_subtype_iff (x := (⟨z, hz⟩ : U)).1 (this ▸ hs _)

/-- Polar coordinates outside the unit disc: direction and distance to the unit circle. -/
noncomputable def polarOut (z : ℂ) : Circle × EuclideanHalfSpace 1 :=
  (circleProj z, normalRay (‖z‖ - 1))

/-- The inverse of `polarOut`. -/
noncomputable def polarOutInv (p : Circle × EuclideanHalfSpace 1) : ℂ :=
  (1 + p.2.val 0) • (p.1 : ℂ)

/-- The inverse polar map is smooth. -/
theorem contMDiff_polarOutInv :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞ polarOutInv := by
  have h1 : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      (fun p : Circle × EuclideanHalfSpace 1 ↦ 1 + p.2.val 0) :=
    contMDiff_const.add (contMDiff_val_zero.comp contMDiff_snd)
  have h2 : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞
      (fun p : Circle × EuclideanHalfSpace 1 ↦ (p.1 : ℂ)) :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_fst
  exact (contDiff_smul (𝕜 := ℝ) (F := ℂ)).contMDiff.comp (h1.prodMk_space h2)

/-- The inverse polar map inverts `polarOut` outside the open unit disk. -/
theorem polarOutInv_polarOut {z : ℂ} (hz : 1 ≤ ‖z‖) : polarOutInv (polarOut z) = z := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le one_pos hz)
  simp only [polarOutInv, polarOut, normalRay_coe_apply_of_nonneg (sub_nonneg.2 hz),
    coe_circleProj hz0, add_sub_cancel, smul_smul]
  rw [mul_inv_cancel₀ (norm_ne_zero_iff.2 hz0), one_smul]

/-- The polar map is smooth outside the closed unit disk. -/
theorem contMDiffAt_polarOut {z : ℂ} (hz : 1 < ‖z‖) :
    ContMDiffAt 𝓘(ℝ, ℂ) ((𝓡 1).prod (𝓡∂ 1)) ∞ polarOut z := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans hz)
  refine (contMDiffAt_circleProj hz0).prodMk ?_
  have hr : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (fun y : ℂ ↦ ‖y‖ - 1) z :=
    ((contDiffAt_norm ℝ hz0).sub contDiffAt_const).contMDiffAt
  exact ((contMDiffOn_normalRay (k := ∞)).contMDiffAt
    (Ici_mem_nhds (by simpa using hz))).comp z hr

/-- The polar map is a local diffeomorphism outside the closed unit disk. -/
theorem isLocalDiffeomorphAt_polarOut {z : ℂ} (hz : 1 < ‖z‖) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) ((𝓡 1).prod (𝓡∂ 1)) ∞ polarOut z := by
  have hs : IsOpen {y : ℂ | 1 < ‖y‖} := isOpen_lt continuous_const continuous_norm
  refine isLocalDiffeomorphAt_of_injective_mfderiv (s := {y : ℂ | 1 < ‖y‖})
    (fun y hy ↦ (contMDiffAt_polarOut hy).contMDiffWithinAt) hs hz
    (BoundarylessManifold.isInteriorPoint) (by simp) ?_ (by simp)
  have hcomp : polarOutInv ∘ polarOut =ᶠ[𝓝 z] id := by
    filter_upwards [hs.mem_nhds hz] with y hy using polarOutInv_polarOut (le_of_lt hy)
  have h := mfderiv_comp z ((contMDiff_polarOutInv (polarOut z)).mdifferentiableAt (by simp))
    ((contMDiffAt_polarOut hz).mdifferentiableAt (by simp))
  rw [hcomp.mfderiv_eq, mfderiv_id] at h
  intro v w hvw
  have hv := congrArg (fun L ↦ L v) h
  have hw := congrArg (fun L ↦ L w) h
  simp only [ContinuousLinearMap.comp_apply, hvw] at hv hw
  exact hv.trans hw.symm

section LocalDiffeo

variable {E F E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H G H' : Type*}
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G} {K : ModelWithCorners ℝ E' H'}
  {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y]
  [ChartedSpace G Y] [TopologicalSpace Z] [ChartedSpace H' Z]

/-- A map is a local diffeomorphism at `x` if its composite with a local diffeomorphism at its
value is, provided it is continuous at `x`. -/
theorem isLocalDiffeomorphAt_of_comp_left {g : X → Y} {f : Y → Z} {x : X} {n : ℕ∞ω}
    (hfg : IsLocalDiffeomorphAt I K n (f ∘ g) x) (hf : IsLocalDiffeomorphAt J K n f (g x))
    (hg : ContinuousAt g x) : IsLocalDiffeomorphAt I J n g x := by
  refine (IsLocalDiffeomorphAt.comp (hf := hfg)
    (hg := hf.localInverse_isLocalDiffeomorphAt)).congr_of_eventuallyEq ?_
  filter_upwards [hg.eventually hf.localInverse_eventuallyEq_left] with y hy
  exact hy.symm

/-- A map into an open subset is a local diffeomorphism at `x` if its composite with the
inclusion is. -/
theorem isLocalDiffeomorphAt_of_subtypeVal_comp {U : TopologicalSpace.Opens Y} {g : X → U}
    {x : X} {n : ℕ∞ω} (h : IsLocalDiffeomorphAt I J n (Subtype.val ∘ g) x) :
    IsLocalDiffeomorphAt I J n g x :=
  isLocalDiffeomorphAt_of_comp_left (f := Subtype.val) h (isLocalDiffeomorph_subtype_val _)
    (IsInducing.subtypeVal.continuousAt_iff.2 h.contMDiffAt.continuousAt)

end LocalDiffeo

section CapMap

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 2) N]
  [IsManifold (𝓡∂ 2) ∞ N]

local instance : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary N) := isManifold_boundary (n := 1) N

/-- The depth below the unit circle of a point of the plane, clamped into `[0, 1)`. -/
noncomputable def capDepth (z : ℂ) : normalIioOpens 1 :=
  if h : ‖z‖ < 2 then ⟨normalRay (‖z‖ - 1), by
    rw [mem_normalIioOpens, normalRay_coe_apply]
    exact max_lt (by linarith) one_pos⟩
  else normalIioOpensZero one_pos

open Classical in
/-- Restrict a point of the half-line to `[0, 1)`, with a fixed value outside. -/
noncomputable def normalIioRestrict (t : EuclideanHalfSpace 1) : normalIioOpens 1 :=
  if h : t ∈ normalIioOpens 1 then ⟨t, h⟩ else normalIioOpensZero one_pos

/-- The restriction to the open half-line of depths below `1` is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_normalIioRestrict {t : EuclideanHalfSpace 1}
    (ht : t ∈ normalIioOpens 1) :
    IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ normalIioRestrict t := by
  refine isLocalDiffeomorphAt_of_subtypeVal_comp
    (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph t).congr_of_eventuallyEq
      ?_)
  filter_upwards [(normalIioOpens 1).isOpen.mem_nhds ht] with s hs
  simp only [comp_apply, normalIioRestrict, dite_eq_left (show s ∈ normalIioOpens 1 from hs)]
  rfl

variable (c : SmoothCollar 1 ∞ N)

/-- The point of the collar of `N` read from polar coordinates around the unit circle, along a
parametrization `φ` of boundary points. -/
noncomputable def capMap (φ : Circle → (𝓡∂ 2).boundary N) (z : ℂ) : N :=
  c (φ (circleProj z), capDepth z)

omit [IsManifold (𝓡∂ 2) ∞ N] in
/-- The cap map is a local diffeomorphism on the annulus `1 < ‖z‖ < 2`. -/
theorem isLocalDiffeomorphAt_capMap {φ : Circle → (𝓡∂ 2).boundary N}
    (hφ : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ φ) {z : ℂ} (hz : 1 < ‖z‖) (hz2 : ‖z‖ < 2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (capMap c φ) z := by
  have hmem : (polarOut z).2 ∈ normalIioOpens 1 := by
    rw [mem_normalIioOpens, polarOut, normalRay_coe_apply]
    exact max_lt (by linarith) one_pos
  have h := IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorphAt_polarOut hz)
    (hg := IsLocalDiffeomorphAt.comp
      (hf := (hφ (polarOut z).1).prodMap (isLocalDiffeomorphAt_normalIioRestrict hmem))
      (hg := c.isLocalDiffeomorph _))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz2] with y
    (hy : ‖y‖ < 2)
  have hy' : (polarOut y).2 ∈ normalIioOpens 1 := by
    rw [mem_normalIioOpens, polarOut, normalRay_coe_apply]
    exact max_lt (by linarith) one_pos
  simp only [capMap, capDepth, comp_apply, Prod.map, normalIioRestrict, dite_eq_left hy,
    dite_eq_left hy']
  rfl

end CapMap

/-- The plane `ℝ²` identified with `ℂ`. -/
noncomputable def planeEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

/-- Translating and identifying the plane with `ℂ` is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_planeEquiv_sub (a : ℂ) (y : EuclideanSpace ℝ (Fin 2)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℂ) ∞
      (fun y ↦ planeEquiv y - a) y := by
  have hg : ContDiff ℝ ∞ (fun y ↦ planeEquiv y - a) :=
    planeEquiv.toContinuousLinearEquiv.contDiff.sub contDiff_const
  refine isLocalDiffeomorphAt_of_fderiv_eq hg.contDiffOn isOpen_univ (mem_univ y) (by simp)
    (e := planeEquiv.toContinuousLinearEquiv) ?_
  rw [fderiv_sub_const]
  exact (planeEquiv.toContinuousLinearEquiv.fderiv).symm

section Caps

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 2) N]
  [IsManifold (𝓡∂ 2) ∞ N] (c : SmoothCollar 1 ∞ N) {P : Type*}
  (φ : P → Circle → (𝓡∂ 2).boundary N) (cen : P → ℂ)

local instance : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary N) := isManifold_boundary (n := 1) N

/-- The disjoint union of the discs of radius `2` about the centres `cen`. -/
noncomputable def capSet : TopologicalSpace.Opens ℝ² :=
  ⟨⋃ κ, (fun y ↦ planeEquiv y - cen κ) ⁻¹' Metric.ball 0 2,
    isOpen_iUnion fun _ ↦ Metric.isOpen_ball.preimage
      (planeEquiv.continuous.sub continuous_const)⟩

/-- Membership in the caps. -/
theorem mem_capSet {y : ℝ²} : y ∈ capSet cen ↔ ∃ κ, ‖planeEquiv y - cen κ‖ < 2 := by
  simp [capSet]

variable {cen}

/-- The index of the disc containing a point of `capSet`. -/
noncomputable def capIndex (y : capSet cen) : P := (mem_capSet cen |>.1 y.property).choose

/-- A point of the caps lies in the disk about the centre of its index. -/
theorem norm_sub_capIndex_lt (y : capSet cen) : ‖planeEquiv y - cen (capIndex y)‖ < 2 :=
  (mem_capSet cen |>.1 y.property).choose_spec

variable (hcen : Pairwise fun κ κ' ↦ 4 < ‖cen κ - cen κ'‖)
include hcen

/-- The index of a point of the caps is the index of any disk containing it. -/
theorem capIndex_eq {y : capSet cen} {κ : P} (h : ‖planeEquiv y - cen κ‖ < 2) :
    capIndex y = κ := by
  by_contra hne
  have := hcen hne
  have h' := norm_sub_capIndex_lt y
  have he : cen (capIndex y) - cen κ =
      (planeEquiv y - cen κ) - (planeEquiv y - cen (capIndex y)) := by ring
  have := norm_sub_le (planeEquiv y - cen κ) (planeEquiv y - cen (capIndex y))
  rw [← he] at this
  linarith

/-- The index of a point of the caps is locally constant. -/
theorem eventually_capIndex_eq (y : capSet cen) :
    ∀ᶠ z in 𝓝 y, capIndex z = capIndex y := by
  have ho : IsOpen {z : capSet cen | ‖planeEquiv z - cen (capIndex y)‖ < 2} :=
    isOpen_lt ((planeEquiv.continuous.comp continuous_subtypeVal).sub continuous_const).norm
      continuous_const
  filter_upwards [ho.mem_nhds (norm_sub_capIndex_lt y)] with z hz using capIndex_eq hcen hz

omit hcen

/-- The position of a point of `capSet` relative to the centre of its disc. -/
noncomputable def capCoord (y : capSet cen) : ℂ := planeEquiv y - cen (capIndex y)

include hcen in
/-- Near a point, the cap coordinate is computed using that point's index. -/
theorem eventually_capCoord_eq (y : capSet cen) :
    ∀ᶠ z in 𝓝 y, capCoord z = planeEquiv (z : ℝ²) - cen (capIndex y) := by
  filter_upwards [eventually_capIndex_eq hcen y] with z hz
  rw [capCoord, hz]

include hcen in
/-- The cap coordinate is continuous. -/
theorem continuous_capCoord : Continuous (capCoord (cen := cen)) :=
  continuous_iff_continuousAt.2 fun y ↦ ContinuousAt.congr
    ((planeEquiv.continuous.comp continuous_subtypeVal).sub continuous_const).continuousAt
    (Filter.EventuallyEq.symm (eventually_capCoord_eq hcen y))

/-- The annuli `1 < |y - cen κ| < 2` along which the caps are glued. -/
def capAnnulus : Set (capSet cen) := {y | 1 < ‖capCoord y‖}

include hcen in
/-- The annuli are open. -/
theorem isOpen_capAnnulus : IsOpen (capAnnulus (cen := cen)) :=
  isOpen_lt continuous_const (continuous_capCoord hcen).norm

omit [IsManifold (𝓡∂ 2) ∞ N] in
/-- The cap map sends the annulus into the interior of `N`. -/
theorem capMap_mem_interior {φ : Circle → (𝓡∂ 2).boundary N} {z : ℂ} (h1 : 1 < ‖z‖)
    (h2 : ‖z‖ < 2) : capMap c φ z ∈ (𝓡∂ 2).interior N := by
  rw [capMap, c.apply_mem_interior_iff, capDepth, dite_eq_left h2]
  simp only [normalRay_coe_apply]
  exact (lt_max_of_lt_left (by linarith)).ne'

/-- A fixed point of the collar at depth one half. -/
noncomputable def halfDepth : normalIioOpens 1 :=
  ⟨normalRay (1 / 2), by rw [mem_normalIioOpens, normalRay_coe_apply]; norm_num⟩

/-- The gluing map from the caps to the interior of `N`: on the annulus around `cen κ` it reads
the collar of `N` in polar coordinates along `φ κ`. -/
noncomputable def capGlue (y : capSet cen) : (𝓡∂ 2).interior N :=
  if h : 1 < ‖capCoord y‖ then
    ⟨capMap c (φ (capIndex y)) (capCoord y), capMap_mem_interior c h (by
      simpa [capCoord] using norm_sub_capIndex_lt y)⟩
  else ⟨c (φ (capIndex y) 1, halfDepth), by
    rw [c.apply_mem_interior_iff]; simp [halfDepth, normalRay_coe_apply]⟩

omit [IsManifold (𝓡∂ 2) ∞ N] in
/-- On the annuli, the gluing map is the cap map. -/
theorem coe_capGlue {y : capSet cen} (hy : y ∈ capAnnulus) :
    (capGlue c φ y : N) = capMap c (φ (capIndex y)) (capCoord y) := by
  simp [capGlue, dite_eq_left (show 1 < ‖capCoord y‖ from hy)]

include hcen in
/-- The gluing map is a local diffeomorphism on the annuli. -/
theorem isLocalDiffeomorphAt_capGlue (hφ : ∀ κ, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (φ κ))
    {y : capSet cen} (hy : y ∈ capAnnulus) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) ∞ (capGlue c φ) y := by
  have h2 : ‖capCoord y‖ < 2 := by simpa [capCoord] using norm_sub_capIndex_lt y
  have hloc := IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorph_subtype_val y)
    (hg := IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorphAt_planeEquiv_sub
      (cen (capIndex y)) (y : ℝ²))
      (hg := isLocalDiffeomorphAt_capMap c (hφ (capIndex y)) hy h2))
  have heq : Subtype.val ∘ capGlue c φ =ᶠ[𝓝 y]
      (capMap c (φ (capIndex y)) ∘ fun w : ℝ² ↦ planeEquiv w - cen (capIndex y)) ∘
        Subtype.val := by
    filter_upwards [(isOpen_capAnnulus hcen).mem_nhds hy, eventually_capIndex_eq hcen y]
      with z hz hzi
    simp only [comp_apply, coe_capGlue c φ hz, capCoord, hzi]
  have hval : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ²) (𝓡∂ 2) ∞ (Subtype.val ∘ capGlue c φ) y :=
    hloc.congr_of_eventuallyEq heq
  exact isLocalDiffeomorphAt_of_comp_left hval ((𝓡∂ 2).isLocalDiffeomorph_subtypeVal_interior _)
    (IsInducing.subtypeVal.continuousAt_iff.2 hval.contMDiffAt.continuousAt)

variable {φ}

omit [IsManifold (𝓡∂ 2) ∞ N] in
/-- The gluing map is injective on the annuli. -/
theorem injOn_capGlue (hφi : ∀ κ, Injective (φ κ))
    (hφd : ∀ κ κ' w w', φ κ w = φ κ' w' → κ = κ') :
    InjOn (capGlue c φ) (capAnnulus (cen := cen)) := by
  intro y hy y' hy' h
  have h := congrArg Subtype.val h
  rw [coe_capGlue c φ hy, coe_capGlue c φ hy', capMap, capMap] at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (c.injective h)
  have hκ := hφd _ _ _ _ h1
  rw [hκ] at h1
  have hd := congrArg (fun t : normalIioOpens 1 ↦ (t : EuclideanHalfSpace 1).val 0) h2
  have hz : capCoord y = capCoord y' := by
    have a2 : ‖capCoord y‖ < 2 := by simpa [capCoord] using norm_sub_capIndex_lt y
    have a2' : ‖capCoord y'‖ < 2 := by simpa [capCoord] using norm_sub_capIndex_lt y'
    simp only [capDepth, dite_eq_left a2, dite_eq_left a2', normalRay_coe_apply] at hd
    have hn : ‖capCoord y‖ = ‖capCoord y'‖ := by
      have b1 : (1 : ℝ) < ‖capCoord y‖ := hy
      have b1' : (1 : ℝ) < ‖capCoord y'‖ := hy'
      rw [max_eq_left (by linarith), max_eq_left (by linarith)] at hd
      linarith
    have hc : (circleProj (capCoord y) : ℂ) = circleProj (capCoord y') :=
      congrArg (fun w : Circle ↦ (w : ℂ)) (hφi _ h1)
    rw [coe_circleProj (norm_pos_iff.1 (one_pos.trans hy)),
      coe_circleProj (norm_pos_iff.1 (one_pos.trans hy')), hn] at hc
    have b1' : (1 : ℝ) < ‖capCoord y'‖ := hy'
    exact smul_right_injective ℂ (inv_ne_zero (by linarith : ‖capCoord y'‖ ≠ 0)) hc
  simp only [capCoord, hκ, sub_left_inj] at hz
  exact Subtype.ext (planeEquiv.injective hz)

/-- Radial projection of a positive multiple of a point of the circle. -/
theorem circleProj_smul {r : ℝ} (hr : 0 < r) (w : Circle) : circleProj (r • (w : ℂ)) = w := by
  have h0 : r • (w : ℂ) ≠ 0 := smul_ne_zero hr.ne' (by simp)
  apply Subtype.ext
  rw [coe_circleProj h0, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le,
    smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

omit [IsManifold (𝓡∂ 2) ∞ N] in
include hcen in
/-- Every point of `N` in the image of the collar at positive depth is glued to a cap. -/
theorem exists_capGlue_eq (hφs : ∀ b, ∃ κ w, φ κ w = b) (p : (𝓡∂ 2).interior N)
    (q : (𝓡∂ 2).boundary N × normalIioOpens 1) (hq : c q = p) :
    ∃ y ∈ capAnnulus (cen := cen), capGlue c φ y = p := by
  obtain ⟨b, t⟩ := q
  obtain ⟨κ, w, rfl⟩ := hφs b
  set r : ℝ := (t : EuclideanHalfSpace 1).val 0 with hr
  have hr0 : r ≠ 0 := (c.apply_mem_interior_iff _).1 (hq ▸ p.property)
  have hr0' : 0 ≤ r := (t : EuclideanHalfSpace 1).property
  have hr1 : r < 1 := mem_normalIioOpens.1 t.property
  have hnorm : ‖(1 + r) • (w : ℂ)‖ = 1 + r := by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by linarith)]
  have hsub : planeEquiv (planeEquiv.symm (cen κ + (1 + r) • (w : ℂ))) - cen κ =
      (1 + r) • (w : ℂ) := by rw [LinearIsometryEquiv.apply_symm_apply, add_sub_cancel_left]
  have hmem : planeEquiv.symm (cen κ + (1 + r) • (w : ℂ)) ∈ capSet cen :=
    (mem_capSet cen).2 ⟨κ, by rw [hsub, hnorm]; linarith⟩
  set y : capSet cen := ⟨_, hmem⟩
  have hi : capIndex y = κ := capIndex_eq hcen (by
    change ‖planeEquiv (planeEquiv.symm _) - cen κ‖ < 2
    rw [hsub, hnorm]; linarith)
  have hc : capCoord y = (1 + r) • (w : ℂ) := by rw [capCoord, hi]; exact hsub
  have hy : y ∈ capAnnulus := by
    change 1 < ‖capCoord y‖
    rw [hc, hnorm]; exact lt_add_of_pos_right 1 (lt_of_le_of_ne hr0' (Ne.symm hr0))
  refine ⟨y, hy, Subtype.ext ?_⟩
  rw [coe_capGlue c φ hy, ← hq, capMap, hc, hi, circleProj_smul (by linarith) w]
  congr 2
  apply Subtype.ext
  rw [capDepth, dite_eq_left (by rw [hnorm]; linarith)]
  change normalRay (‖(1 + r) • (w : ℂ)‖ - 1) = (t : EuclideanHalfSpace 1)
  rw [hnorm, add_sub_cancel_left, hr, normalRay_normalCoord]

end Caps


section Sign

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- Orientation preservation at a point only depends on the germ of the map there. -/
theorem isOrientationPreservingAt_of_eventuallyEq {E E' H H' M M' ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [Fintype ι]
    [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
    {o : Manifold.Orientation I M ι} {o' : Manifold.Orientation I' M' ι} {f g : M → M'} {x : M}
    (hf : Manifold.Orientation.IsOrientationPreservingAt o o' f x) (h : f =ᶠ[𝓝 x] g) :
    Manifold.Orientation.IsOrientationPreservingAt o o' g x := by
  have hx : f x = g x := h.eq_of_nhds
  have hd : mfderiv I I' f x = mfderiv I I' g x := h.mfderiv_eq
  obtain ⟨e, he, ho⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).1 hf
  refine (Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).2 ⟨e, he.trans hd, ?_⟩
  clear he hd h
  revert e
  rw [hx]
  exact fun e ho ↦ ho

/-- Complex conjugation on the plane. -/
noncomputable def planeConj : ℝ² ≃ₗᵢ[ℝ] ℝ² :=
  planeEquiv.trans (Complex.conjLIE.trans planeEquiv.symm)

/-- Conjugation of the plane, read in `ℂ`. -/
theorem planeEquiv_planeConj (y : ℝ²) :
    planeEquiv (planeConj y) = (starRingEnd ℂ) (planeEquiv y) := by
  simp [planeConj]

/-- Conjugation of the plane has determinant `-1`. -/
theorem det_planeConj :
    LinearMap.det (planeConj.toContinuousLinearEquiv : ℝ² →ₗ[ℝ] ℝ²) = -1 := by
  have h := LinearMap.det_conj (Complex.conjAe.toLinearEquiv.toLinearMap)
    planeEquiv.symm.toLinearEquiv
  rw [Complex.det_conjAe] at h
  convert h using 2
  ext y
  simp [planeConj]

/-- Radial projection commutes with conjugation. -/
theorem circleProj_conj (z : ℂ) : circleProj ((starRingEnd ℂ) z) = (circleProj z)⁻¹ := by
  by_cases hz : z = 0
  · simp [circleProj, hz]
  · have hz' : (starRingEnd ℂ) z ≠ 0 := by simpa using hz
    apply Subtype.ext
    rw [Circle.coe_inv_eq_conj, coe_circleProj hz', coe_circleProj hz, Complex.norm_conj]
    simp [Complex.real_smul]

/-- The depth of a point is invariant under conjugation. -/
theorem capDepth_conj (z : ℂ) : capDepth ((starRingEnd ℂ) z) = capDepth z := by
  simp [capDepth]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 2) N]
  [IsManifold (𝓡∂ 2) ∞ N] (c : SmoothCollar 1 ∞ N) {P : Type}
  (φ : P → Circle → (𝓡∂ 2).boundary N) {cen : P → ℂ}

local instance : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary N) := isManifold_boundary (n := 1) N

omit [IsManifold (𝓡∂ 2) ∞ N] in
/-- Precomposing a boundary circle with inversion conjugates the cap map. -/
theorem capMap_comp_inv (ψ : Circle → (𝓡∂ 2).boundary N) (z : ℂ) :
    capMap c (ψ ∘ (·⁻¹)) z = capMap c ψ ((starRingEnd ℂ) z) := by
  simp [capMap, circleProj_conj, capDepth_conj]

/-- The orientation of the interior of `N` induced by an orientation of `N`. -/
noncomputable def interiorOrientation (o : Manifold.Orientation (𝓡∂ 2) N (Fin 2)) :
    Manifold.Orientation 𝓘(ℝ, ℝ²) ((𝓡∂ 2).interior N) (Fin 2) :=
  o.pullback (ModelWithCorners.contMDiff_subtypeVal_interior (I := 𝓡∂ 2))
    (fun x ↦ ((𝓡∂ 2).isLocalDiffeomorph_subtypeVal_interior (n := ∞) x).isInvertible_mfderiv
      (by simp)) (by simp)

/-- The standard orientation of the caps. -/
noncomputable def capOrientation (cen : P → ℂ) :
    Manifold.Orientation 𝓘(ℝ, ℝ²) (capSet cen) (Fin 2) :=
  (Manifold.Orientation.euclideanSpace 2).restrict (capSet cen)

section Reflect

variable (hcen : Pairwise fun κ κ' ↦ 4 < ‖cen κ - cen κ'‖) (hreal : ∀ κ, (cen κ).im = 0)

include hreal in
/-- Conjugation commutes with subtracting a real centre. -/
theorem conj_sub_cen (w : ℂ) (κ : P) :
    (starRingEnd ℂ) w - cen κ = (starRingEnd ℂ) (w - cen κ) := by
  apply Complex.ext <;> simp [hreal κ]

include hreal in
/-- Conjugation preserves the caps when all centres are real. -/
theorem planeConj_mem_capSet (y : capSet cen) : planeConj (y : ℝ²) ∈ capSet cen :=
  (mem_capSet cen).2 ⟨capIndex y, by
    rw [planeEquiv_planeConj, conj_sub_cen hreal, Complex.norm_conj]
    exact norm_sub_capIndex_lt y⟩

/-- Complex conjugation of the caps, which maps each cap to itself. -/
noncomputable def capReflect (y : capSet cen) : capSet cen :=
  ⟨planeConj y, planeConj_mem_capSet hreal y⟩

include hcen hreal in
/-- Conjugation preserves the index of a point of the caps. -/
theorem capIndex_capReflect (y : capSet cen) : capIndex (capReflect hreal y) = capIndex y :=
  capIndex_eq hcen (by
    change ‖planeEquiv (planeConj (y : ℝ²)) - _‖ < 2
    rw [planeEquiv_planeConj, conj_sub_cen hreal, Complex.norm_conj]
    exact norm_sub_capIndex_lt y)

include hcen hreal in
/-- Conjugation conjugates the cap coordinate. -/
theorem capCoord_capReflect (y : capSet cen) :
    capCoord (capReflect hreal y) = (starRingEnd ℂ) (capCoord y) := by
  change planeEquiv (planeConj (y : ℝ²)) - cen (capIndex (capReflect hreal y)) = _
  rw [capIndex_capReflect hcen hreal, planeEquiv_planeConj, conj_sub_cen hreal]
  rfl

include hcen hreal in
/-- Conjugation preserves the annuli. -/
theorem capReflect_mem_capAnnulus_iff {y : capSet cen} :
    capReflect hreal y ∈ capAnnulus ↔ y ∈ capAnnulus := by
  change 1 < ‖capCoord _‖ ↔ 1 < ‖capCoord _‖
  rw [capCoord_capReflect hcen hreal, Complex.norm_conj]

omit [IsManifold (𝓡∂ 2) ∞ N] in
/-- The gluing map at a point only depends on the boundary circle of its index. -/
theorem capGlue_congr {φ' : P → Circle → (𝓡∂ 2).boundary N} {y : capSet cen}
    (h : φ' (capIndex y) = φ (capIndex y)) : capGlue c φ' y = capGlue c φ y := by
  simp only [capGlue, h]

omit [IsManifold (𝓡∂ 2) ∞ N] in
include hcen in
/-- Precomposing the boundary circle with inversion precomposes the gluing map with conjugation. -/
theorem capGlue_inv {φ' : P → Circle → (𝓡∂ 2).boundary N} {y : capSet cen}
    (h : φ' (capIndex y) = φ (capIndex y) ∘ (·⁻¹)) :
    capGlue c φ' y = capGlue c φ (capReflect hreal y) := by
  apply Subtype.ext
  by_cases hy : y ∈ capAnnulus
  · have hy' := (capReflect_mem_capAnnulus_iff hcen hreal).2 hy
    rw [coe_capGlue c φ' hy, coe_capGlue c φ hy', h, capMap_comp_inv,
      capIndex_capReflect hcen hreal, capCoord_capReflect hcen hreal]
  · have hy' : capReflect hreal y ∉ capAnnulus := fun h' ↦
      hy ((capReflect_mem_capAnnulus_iff hcen hreal).1 h')
    simp only [capGlue, dite_eq_right (show ¬ 1 < ‖capCoord y‖ from hy),
      dite_eq_right (show ¬ 1 < ‖capCoord (capReflect hreal y)‖ from hy'), h,
      capIndex_capReflect hcen hreal, comp_apply, inv_one]

include hreal in
/-- Conjugation of the caps reverses orientation. -/
theorem isOrientationReversingAt_capReflect (y : capSet cen) :
    Manifold.Orientation.IsOrientationReversingAt (capOrientation cen) (capOrientation cen)
      (capReflect hreal) y := by
  refine (Manifold.Orientation.isOrientationReversingAt_restrict_iff_of_comp_eq
    (A := planeConj.toContinuousLinearEquiv) rfl _ _ y).2 ?_
  exact Manifold.Orientation.isOrientationReversingAt_of_det_neg _ _
    (by rw [det_planeConj]; norm_num) _

include hcen in
/-- Each annulus is preconnected. -/
theorem isPreconnected_capAnnulus_index (κ : P) :
    IsPreconnected {y : capSet cen | y ∈ capAnnulus ∧ capIndex y = κ} := by
  classical
  rcases eq_empty_or_nonempty {y : capSet cen | y ∈ capAnnulus ∧ capIndex y = κ} with he | ⟨y₀, -⟩
  · rw [he]; exact isPreconnected_empty
  have hmem (p : ℝ × Circle) (hp : p.1 ∈ Ioo (1 : ℝ) 2) :
      ‖planeEquiv (planeEquiv.symm (cen κ + p.1 • (p.2 : ℂ))) - cen κ‖ = p.1 := by
    rw [LinearIsometryEquiv.apply_symm_apply, add_sub_cancel_left, norm_smul, Circle.norm_coe,
      mul_one, Real.norm_of_nonneg (by linarith [hp.1])]
  let F : ℝ × Circle → capSet cen := fun p ↦
    if h : planeEquiv.symm (cen κ + p.1 • (p.2 : ℂ)) ∈ capSet cen then ⟨_, h⟩ else y₀
  have hF (p : ℝ × Circle) (hp : p.1 ∈ Ioo (1 : ℝ) 2) :
      (F p : ℝ²) = planeEquiv.symm (cen κ + p.1 • (p.2 : ℂ)) := by
    have h : planeEquiv.symm (cen κ + p.1 • (p.2 : ℂ)) ∈ capSet cen :=
      (mem_capSet cen).2 ⟨κ, by rw [hmem p hp]; exact hp.2⟩
    simp only [F, dite_eq_left h]
  have hcont : ContinuousOn F (Ioo 1 2 ×ˢ univ) := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr (f := fun p : ℝ × Circle ↦ planeEquiv.symm (cen κ + p.1 • (p.2 : ℂ)))
      ?_ fun p hp ↦ hF p hp.1
    exact (planeEquiv.symm.continuous.comp (continuous_const.add
      (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)))).continuousOn
  convert (isPreconnected_Ioo.prod isPreconnected_univ).image F hcont using 1
  ext y
  constructor
  · rintro ⟨hy, rfl⟩
    have hy1 : (1 : ℝ) < ‖capCoord y‖ := hy
    have hz : capCoord y ≠ 0 := norm_pos_iff.1 (one_pos.trans hy1)
    have h2 : ‖capCoord y‖ < 2 := by simpa [capCoord] using norm_sub_capIndex_lt y
    refine ⟨(‖capCoord y‖, circleProj (capCoord y)), ⟨⟨hy1, h2⟩, mem_univ _⟩, Subtype.ext ?_⟩
    rw [hF _ ⟨hy1, h2⟩]
    simp only [coe_circleProj hz, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz), one_smul]
    rw [capCoord, add_sub_cancel, LinearIsometryEquiv.symm_apply_apply]
  · rintro ⟨p, ⟨hp, -⟩, rfl⟩
    have hx : ‖planeEquiv (F p) - cen κ‖ < 2 := by rw [hF p hp, hmem p hp]; exact hp.2
    have hi : capIndex (F p) = κ := capIndex_eq hcen hx
    refine ⟨?_, hi⟩
    change 1 < ‖planeEquiv (F p) - cen (capIndex (F p))‖
    rw [hi, hF p hp, hmem p hp]
    exact hp.1

include hcen hreal in
/-- Precomposing some of the boundary circles with conjugation makes all gluing maps preserve
orientation. -/
theorem exists_flip (hφ : ∀ κ, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (φ κ))
    (o : Manifold.Orientation (𝓡∂ 2) N (Fin 2)) :
    ∃ φ' : P → Circle → (𝓡∂ 2).boundary N, (∀ κ, φ' κ = φ κ ∨ φ' κ = φ κ ∘ (·⁻¹)) ∧
      ∀ y ∈ capAnnulus (cen := cen), Manifold.Orientation.IsOrientationPreservingAt
        (capOrientation cen) (interiorOrientation o) (capGlue c φ') y := by
  classical
  let good : P → Prop := fun κ ↦ ∀ y ∈ capAnnulus (cen := cen), capIndex y = κ →
    Manifold.Orientation.IsOrientationPreservingAt (capOrientation cen) (interiorOrientation o)
      (capGlue c φ) y
  refine ⟨fun κ ↦ if good κ then φ κ else φ κ ∘ (·⁻¹),
    fun κ ↦ by by_cases h : good κ <;> simp [h], ?_⟩
  intro y hy
  by_cases hg : good (capIndex y)
  · refine isOrientationPreservingAt_of_eventuallyEq (hg y hy rfl) ?_
    filter_upwards [eventually_capIndex_eq hcen y] with z hz
    exact (capGlue_congr c φ (by simp [hz, hg])).symm
  · have hloc (z : capSet cen) (hz : z ∈ capAnnulus) :=
      isLocalDiffeomorphAt_capGlue c φ hcen hφ hz
    have hg' := hg
    simp only [good, not_forall] at hg'
    obtain ⟨z, hz, hzi, hzn⟩ := hg'
    have hRy : capReflect hreal y ∈ capAnnulus := (capReflect_mem_capAnnulus_iff hcen hreal).2 hy
    have hnot : ¬ Manifold.Orientation.IsOrientationPreservingAt (capOrientation cen)
        (interiorOrientation o) (capGlue c φ) (capReflect hreal y) := fun h ↦ hzn <|
      ((isPreconnected_capAnnulus_index hcen (capIndex y)).isOrientationPreservingAt_iff
        (fun x hx ↦ (hloc x hx.1).contMDiffAt.of_le (by simp))
        (fun x hx ↦ (hloc x hx.1).isInvertible_mfderiv (by simp)) _ _
        ⟨hRy, capIndex_capReflect hcen hreal y⟩ ⟨hz, hzi⟩).1 h
    have hrev := ((hloc _ hRy).isOrientationPreservingAt_or_isOrientationReversingAt (by simp)
      (capOrientation cen) (interiorOrientation o)).resolve_left hnot
    refine isOrientationPreservingAt_of_eventuallyEq
      (Manifold.Orientation.IsOrientationReversingAt.comp hrev
        (isOrientationReversingAt_capReflect hreal y)) ?_
    filter_upwards [eventually_capIndex_eq hcen y] with w hw
    exact (capGlue_inv c φ hcen hreal (by simp [hw, hg])).symm

end Reflect

end Sign


section Radial

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The radial reparametrization used to push the punctured caps off their unit discs: at time
`s` it moves radius `r` to `(1 - s) r + s max r (1 + r / 4)`. -/
noncomputable def radFactor (s r : ℝ) : ℝ := (1 - s) * r + s * max r (1 + r / 4)

/-- The radial reparametrization is jointly continuous. -/
theorem continuous_radFactor : Continuous fun p : ℝ × ℝ ↦ radFactor p.1 p.2 := by
  unfold radFactor
  fun_prop

variable {s r : ℝ}

/-- The radial reparametrization does not decrease the radius. -/
theorem le_radFactor (hs0 : 0 ≤ s) : r ≤ radFactor s r := by
  unfold radFactor
  nlinarith [le_max_left r (1 + r / 4)]

/-- The radial reparametrization keeps radii below `2`. -/
theorem radFactor_lt_two (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hr : r < 2) : radFactor s r < 2 := by
  unfold radFactor
  have hm : max r (1 + r / 4) < 2 := max_lt hr (by linarith)
  rcases hs0.eq_or_lt with rfl | hs
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_left hr.le (sub_nonneg.2 hs1), mul_lt_mul_of_pos_left hm hs]

/-- The radial reparametrization fixes radii at least `4 / 3`. -/
theorem radFactor_of_le (hr : 4 / 3 ≤ r) : radFactor s r = r := by
  rw [radFactor, max_eq_left (by linarith)]; ring

/-- The radial reparametrization at time `0` is the identity. -/
theorem radFactor_zero : radFactor 0 r = r := by simp [radFactor]

/-- At time `1`, the radial reparametrization pushes positive radii past `1`. -/
theorem one_lt_radFactor_one (hr : 0 < r) : 1 < radFactor 1 r := by
  simp only [radFactor, sub_self, zero_mul, one_mul, zero_add]
  exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

variable {P : Type} {cen : P → ℂ}

/-- The radial reparametrization of a cap at time `s`, fixing the centre. -/
noncomputable def capRad (s : ℝ) (y : capSet cen) : capSet cen :=
  open Classical in
  if h : planeEquiv.symm (cen (capIndex y) +
      (radFactor s ‖capCoord y‖ / ‖capCoord y‖) • capCoord y) ∈ capSet cen then ⟨_, h⟩ else y


/-- A point of the caps is its centre plus its cap coordinate. -/
theorem planeEquiv_symm_cen_add_capCoord (y : capSet cen) :
    planeEquiv.symm (cen (capIndex y) + capCoord y) = y := by
  simp [capCoord]

/-- The radial reparametrization fixes points whose radius it fixes. -/
theorem capRad_eq_self {s : ℝ} {y : capSet cen}
    (h : radFactor s ‖capCoord y‖ = ‖capCoord y‖) : capRad s y = y := by
  have hc : (radFactor s ‖capCoord y‖ / ‖capCoord y‖) • capCoord y = capCoord y := by
    rcases eq_or_ne (capCoord y) 0 with h0 | h0
    · simp [h0]
    · rw [h, div_self (norm_ne_zero_iff.2 h0), one_smul]
  have hmem : planeEquiv.symm (cen (capIndex y) +
      (radFactor s ‖capCoord y‖ / ‖capCoord y‖) • capCoord y) ∈ capSet cen := by
    rw [hc, planeEquiv_symm_cen_add_capCoord]; exact y.property
  simp only [capRad, dite_eq_left hmem]
  exact Subtype.ext (by simp only [hc, planeEquiv_symm_cen_add_capCoord])

/-- The radial reparametrization of the caps at time `0` is the identity. -/
theorem capRad_zero (y : capSet cen) : capRad 0 y = y := capRad_eq_self radFactor_zero

/-- The radial reparametrization fixes points of radius at least `4 / 3`. -/
theorem capRad_of_le {s : ℝ} {y : capSet cen} (hy : 4 / 3 ≤ ‖capCoord y‖) : capRad s y = y :=
  capRad_eq_self (radFactor_of_le hy)

variable (hcen : Pairwise fun κ κ' ↦ 4 < ‖cen κ - cen κ'‖)
include hcen

/-- Index and coordinate of the radial reparametrization of a point off the centres. -/
theorem capRad_spec {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {y : capSet cen}
    (hy : capCoord y ≠ 0) :
    capIndex (capRad s y) = capIndex y ∧
      capCoord (capRad s y) = (radFactor s ‖capCoord y‖ / ‖capCoord y‖) • capCoord y := by
  have hn : ‖capCoord y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have h2 : ‖capCoord y‖ < 2 := by simpa [capCoord] using norm_sub_capIndex_lt y
  have hpos : 0 < ‖capCoord y‖ := norm_pos_iff.2 hy
  have hsub : planeEquiv (planeEquiv.symm (cen (capIndex y) +
      (radFactor s ‖capCoord y‖ / ‖capCoord y‖) • capCoord y)) - cen (capIndex y) =
      (radFactor s ‖capCoord y‖ / ‖capCoord y‖) • capCoord y := by
    rw [LinearIsometryEquiv.apply_symm_apply, add_sub_cancel_left]
  have hnorm : ‖(radFactor s ‖capCoord y‖ / ‖capCoord y‖) • capCoord y‖ =
      radFactor s ‖capCoord y‖ := by
    have h0 : 0 ≤ radFactor s ‖capCoord y‖ := hpos.le.trans (le_radFactor hs0)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg h0 hpos.le), div_mul_cancel₀ _ hn]
  have hlt : ‖planeEquiv (planeEquiv.symm (cen (capIndex y) +
      (radFactor s ‖capCoord y‖ / ‖capCoord y‖) • capCoord y)) - cen (capIndex y)‖ < 2 := by
    rw [hsub, hnorm]; exact radFactor_lt_two hs0 hs1 h2
  have hmem := (mem_capSet cen).2 ⟨_, hlt⟩
  have heq : capRad s y = ⟨_, hmem⟩ := by simp only [capRad, dite_eq_left hmem]
  have hi : capIndex (capRad s y) = capIndex y := by rw [heq]; exact capIndex_eq hcen hlt
  refine ⟨hi, ?_⟩
  change planeEquiv (capRad s y : ℝ²) - cen (capIndex (capRad s y)) = _
  rw [hi, heq]
  exact hsub

/-- The radius of the radial reparametrization of a point off the centres. -/
theorem norm_capCoord_capRad {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {y : capSet cen}
    (hy : capCoord y ≠ 0) : ‖capCoord (capRad s y)‖ = radFactor s ‖capCoord y‖ := by
  have hpos : 0 < ‖capCoord y‖ := norm_pos_iff.2 hy
  rw [(capRad_spec hcen hs0 hs1 hy).2, norm_smul, Real.norm_of_nonneg
    (div_nonneg (hpos.le.trans (le_radFactor hs0)) hpos.le),
    div_mul_cancel₀ _ hpos.ne']

/-- The radial reparametrization does not decrease the radius. -/
theorem le_norm_capCoord_capRad {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (y : capSet cen) :
    ‖capCoord y‖ ≤ ‖capCoord (capRad s y)‖ := by
  rcases eq_or_ne (capCoord y) 0 with h0 | h0
  · rw [h0, norm_zero]; exact norm_nonneg _
  · rw [norm_capCoord_capRad hcen hs0 hs1 h0]; exact le_radFactor hs0

/-- The radial reparametrization is continuous off the centres. -/
theorem continuousAt_capRad {t : unitInterval} {y : capSet cen} (hy : capCoord y ≠ 0) :
    ContinuousAt (fun p : unitInterval × capSet cen ↦ capRad (p.1 : ℝ) p.2) (t, y) := by
  rw [IsInducing.subtypeVal.continuousAt_iff]
  have hc := continuous_capCoord hcen
  have hev : ∀ᶠ p : unitInterval × capSet cen in 𝓝 (t, y),
      ((capRad (p.1 : ℝ) p.2 : capSet cen) : ℝ²) = planeEquiv.symm (cen (capIndex y) +
        (radFactor p.1 ‖capCoord p.2‖ / ‖capCoord p.2‖) • capCoord p.2) := by
    filter_upwards [continuous_snd.continuousAt.eventually (eventually_capIndex_eq hcen y),
      continuous_snd.continuousAt.eventually
        ((hc.continuousAt).eventually_ne hy)] with p hi hne
    rw [← planeEquiv_symm_cen_add_capCoord (capRad _ _),
      (capRad_spec hcen p.1.property.1 p.1.property.2 hne).1,
      (capRad_spec hcen p.1.property.1 p.1.property.2 hne).2, hi]
  refine ContinuousAt.congr ?_ (hev.mono fun _ h ↦ h.symm)
  have hn : ContinuousAt (fun p : unitInterval × capSet cen ↦ ‖capCoord p.2‖) (t, y) :=
    (hc.comp continuous_snd).norm.continuousAt
  refine planeEquiv.symm.continuous.continuousAt.comp (continuousAt_const.add ?_)
  refine ContinuousAt.smul (ContinuousAt.div ?_ hn (norm_ne_zero_iff.2 hy))
    (hc.comp continuous_snd).continuousAt
  exact (continuous_radFactor.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
    (hc.comp continuous_snd).norm)).continuousAt

/-- For finitely many caps, the closed disks of radius `r < 2` are compact. -/
theorem isCompact_capCoord_le [Finite P] {r : ℝ} (hr : r < 2) :
    IsCompact {y : capSet cen | ‖capCoord y‖ ≤ r} := by
  rw [Subtype.isCompact_iff]
  have : (Subtype.val '' {y : capSet cen | ‖capCoord y‖ ≤ r} : Set ℝ²) =
      ⋃ κ, (fun z : ℂ ↦ planeEquiv.symm (z + cen κ)) '' Metric.closedBall 0 r := by
    ext x
    simp only [mem_image, mem_iUnion, Metric.mem_closedBall, dist_zero_right, mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨capIndex y, capCoord y, hy, by simp [capCoord]⟩
    · rintro ⟨κ, z, hz, rfl⟩
      have hsub : planeEquiv (planeEquiv.symm (z + cen κ)) - cen κ = z := by
        rw [LinearIsometryEquiv.apply_symm_apply, add_sub_cancel_right]
      have hx : ‖planeEquiv (planeEquiv.symm (z + cen κ)) - cen κ‖ < 2 := by
        rw [hsub]; linarith
      let y : capSet cen := ⟨_, (mem_capSet cen).2 ⟨κ, hx⟩⟩
      have hi : capIndex y = κ := capIndex_eq hcen (y := y) hx
      refine ⟨y, ?_, rfl⟩
      change ‖planeEquiv (planeEquiv.symm (z + cen κ)) - cen (capIndex y)‖ ≤ r
      rw [hi, hsub]
      exact hz
  rw [this]
  exact isCompact_iUnion fun κ ↦ (isCompact_closedBall 0 r).image
    (planeEquiv.symm.continuous.comp (continuous_id.add continuous_const))

end Radial

/-- If a homotopy starting at the identity of `X` ends in `A` and keeps `A` inside itself at all
times, then the inclusion of `A` is a homotopy equivalence. -/
theorem nonempty_homotopyEquiv_of_deform {X : Type*} [TopologicalSpace X] (A : Set X)
    (H : C(unitInterval × X, X)) (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, H (1, x) ∈ A)
    (hA : ∀ t, ∀ x ∈ A, H (t, x) ∈ A) : Nonempty (A ≃ₕ X) := by
  let r : C(X, A) := ⟨fun x ↦ ⟨H (1, x), h1 x⟩,
    (H.continuous.comp (Continuous.prodMk_right 1)).subtype_mk _⟩
  refine ⟨⟨⟨Subtype.val, continuous_subtypeVal⟩, r, ?_, ?_⟩⟩
  · refine ⟨(⟨⟨fun p ↦ ⟨H (p.1, p.2), hA p.1 p.2 p.2.property⟩, ?_⟩, ?_, ?_⟩ :
      ContinuousMap.Homotopy (ContinuousMap.id A) _).symm⟩
    · exact (H.continuous.comp (continuous_fst.prodMk
        (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
    · intro a; exact Subtype.ext (h0 a)
    · intro a; rfl
  · exact ⟨(⟨H, h0, fun _ ↦ rfl⟩ : ContinuousMap.Homotopy (ContinuousMap.id X) _).symm⟩


section Glued

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 2) N]
  [IsManifold (𝓡∂ 2) ∞ N]

local instance : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary N) := isManifold_boundary (n := 1) N

/-- The data for capping the boundary circles of a surface `N`: a smooth collar, a family of
circles parametrizing the boundary, and separated centres for the caps. -/
structure CapData (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 2) N]
    [IsManifold (𝓡∂ 2) ∞ N] where
  /-- The collar of `N`. -/
  c : SmoothCollar 1 ∞ N
  /-- The index type of the boundary circles. -/
  P : Type
  /-- The boundary circles. -/
  φ : P → Circle → (𝓡∂ 2).boundary N
  /-- The centres of the caps. -/
  cen : P → ℂ
  hcen : Pairwise fun κ κ' ↦ 4 < ‖cen κ - cen κ'‖
  hφ : ∀ κ, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (φ κ)
  hφi : ∀ κ, Injective (φ κ)
  hφd : ∀ κ κ' w w', φ κ w = φ κ' w' → κ = κ'
  hφs : ∀ b, ∃ κ w, φ κ w = b

namespace CapData

variable (D : CapData N)

section Glue

variable [Nonempty (capSet D.cen)]

/-- The caps, as a partial diffeomorphism from the annuli onto the collar of `N`. -/
noncomputable def capPD : PartialDiffeomorph 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) (capSet D.cen)
    ((𝓡∂ 2).interior N) ∞ :=
  IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn
    (fun y ↦ isLocalDiffeomorphAt_capGlue D.c D.φ D.hcen D.hφ y.property) (isOpen_capAnnulus D.hcen)
    (injOn_capGlue D.c (cen := D.cen) D.hφi D.hφd)

/-- The gluing map, from the collar of `N` to the annuli of the caps. -/
noncomputable def glueMap : OpenPartialHomeomorph ((𝓡∂ 2).interior N) (capSet D.cen) :=
  D.capPD.toOpenPartialHomeomorph.symm

/-- The capped surface. -/
abbrev Capped := OpenGlue D.glueMap

/-- The graph of the gluing map is the graph of `capGlue` on the annuli. -/
theorem mem_graph_iff {p : (𝓡∂ 2).interior N} {y : capSet D.cen} :
    (p, y) ∈ OpenGlue.graph D.glueMap ↔ y ∈ capAnnulus ∧ capGlue D.c D.φ y = p := by
  have hinj := injOn_capGlue D.c (cen := D.cen) D.hφi D.hφd
  have hs : D.glueMap.source = capGlue D.c D.φ '' capAnnulus (cen := D.cen) :=
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target _ _ _
  have ha : D.glueMap p = invFunOn (capGlue D.c D.φ) (capAnnulus (cen := D.cen)) p :=
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_symm_apply _ _ _ _
  change p ∈ D.glueMap.source ∧ D.glueMap p = y ↔ _
  rw [hs, ha]
  constructor
  · rintro ⟨⟨y₀, hy₀, rfl⟩, rfl⟩
    rw [hinj.leftInvOn_invFunOn hy₀]
    exact ⟨hy₀, rfl⟩
  · rintro ⟨hy, rfl⟩
    exact ⟨mem_image_of_mem _ hy, hinj.leftInvOn_invFunOn hy⟩

end Glue

/-- The collar of `N` up to depth `ε`. -/
def thinCollar (ε : ℝ) : Set N :=
  D.c '' (univ ×ˢ {t : normalIioOpens 1 | (t : EuclideanHalfSpace 1).val 0 ≤ ε})

/-- The collar up to depth `ε < 1` is compact. -/
theorem isCompact_thinCollar [CompactSpace N] {ε : ℝ} (hε : ε < 1) :
    IsCompact (D.thinCollar ε) := by
  have hB : IsCompact (univ : Set ((𝓡∂ 2).boundary N)) := by
    have : CompactSpace ((𝓡∂ 2).boundary N) := isCompact_iff_compactSpace.1
      ((𝓡∂ 2).isClosed_boundary (M := N) (by simp : (∞ : ℕ∞ω) ≠ 0)).isCompact
    exact isCompact_univ
  have hT : IsCompact {t : normalIioOpens 1 | (t : EuclideanHalfSpace 1).val 0 ≤ ε} := by
    rw [Subtype.isCompact_iff]
    convert (isCompact_Icc (a := (0 : ℝ)) (b := ε)).image continuous_normalRay using 1
    ext t
    simp only [mem_image, mem_ofPred_eq, mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, ⟨t.val.property, ht⟩, normalRay_normalCoord _⟩
    · rintro ⟨r, ⟨hr0, hr⟩, rfl⟩
      refine ⟨⟨normalRay r, ?_⟩, ?_, rfl⟩
      · rw [mem_normalIioOpens, normalRay_coe_apply]
        exact max_lt (by linarith) one_pos
      · change (normalRay r).val 0 ≤ ε
        rw [normalRay_coe_apply]
        exact max_le hr (hr0.trans hr)
  exact (hB.prod hT).image D.c.continuous

/-- The gluing map sends points of radius at most `1 + ε` into the collar up to depth `ε`. -/
theorem capGlue_mem_thinCollar {y : capSet D.cen} (hy : y ∈ capAnnulus) {ε : ℝ}
    (hε : ‖capCoord y‖ ≤ 1 + ε) : (capGlue D.c D.φ y : N) ∈ D.thinCollar ε := by
  rw [coe_capGlue D.c D.φ hy, capMap]
  refine ⟨_, ⟨mem_univ _, ?_⟩, rfl⟩
  have h2 : ‖capCoord y‖ < 2 := by simpa [capCoord] using norm_sub_capIndex_lt y
  change (capDepth (capCoord y) : EuclideanHalfSpace 1).val 0 ≤ ε
  rw [capDepth, dite_eq_left h2]
  change (normalRay _).val 0 ≤ ε
  have h1 : (1 : ℝ) < ‖capCoord y‖ := hy
  rw [normalRay_coe_apply, max_eq_left (by linarith)]
  linarith

/-- Every interior point avoids the collar up to some positive depth. -/
theorem exists_notMem_thinCollar (p : (𝓡∂ 2).interior N) :
    ∃ ε, 0 < ε ∧ ε < 1 ∧ (p : N) ∉ D.thinCollar ε := by
  by_cases hp : ∃ q, D.c q = p
  · obtain ⟨q, hq⟩ := hp
    have hs : (q.2 : EuclideanHalfSpace 1).val 0 ≠ 0 :=
      (D.c.apply_mem_interior_iff q).1 (hq ▸ p.property)
    have hs0 : 0 < (q.2 : EuclideanHalfSpace 1).val 0 :=
      lt_of_le_of_ne (q.2 : EuclideanHalfSpace 1).property (Ne.symm hs)
    have hs1 : (q.2 : EuclideanHalfSpace 1).val 0 < 1 := mem_normalIioOpens.1 q.2.property
    refine ⟨(q.2 : EuclideanHalfSpace 1).val 0 / 2, by positivity, by linarith, ?_⟩
    rintro ⟨q', ⟨-, hq'⟩, h⟩
    rw [← hq] at h
    obtain rfl := D.c.injective h
    change (q'.2 : EuclideanHalfSpace 1).val 0 ≤ (q'.2 : EuclideanHalfSpace 1).val 0 / 2 at hq'
    linarith
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    rintro ⟨q, -, h⟩
    exact hp ⟨q, h⟩

/-- The graph of the gluing map is closed. -/
theorem isClosed_graph [CompactSpace N] [T2Space N] [Nonempty (capSet D.cen)] :
    IsClosed (OpenGlue.graph D.glueMap) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨p, y⟩ hpy
  rw [mem_compl_iff, mem_graph_iff] at hpy
  by_cases hy : y ∈ capAnnulus
  · have hne : p ≠ capGlue D.c D.φ y := fun h ↦ hpy ⟨hy, h.symm⟩
    obtain ⟨u, v, hu, hv, hpu, hgv, huv⟩ := t2_separation hne
    have hcont : ContinuousOn (capGlue D.c D.φ) capAnnulus := fun z hz ↦
      (isLocalDiffeomorphAt_capGlue D.c D.φ D.hcen D.hφ hz).contMDiffAt.continuousAt
        |>.continuousWithinAt
    have hW := hcont.isOpen_inter_preimage (isOpen_capAnnulus D.hcen) hv
    filter_upwards [prod_mem_nhds (hu.mem_nhds hpu) (hW.mem_nhds ⟨hy, hgv⟩)]
    rintro ⟨p', y'⟩ ⟨hp', -, hy'v⟩ hg
    rw [mem_graph_iff] at hg
    obtain ⟨-, rfl⟩ := hg
    exact disjoint_left.1 huv hp' hy'v
  · obtain ⟨ε, hε0, hε1, hp⟩ := D.exists_notMem_thinCollar p
    have hK : IsOpen (Subtype.val ⁻¹' (D.thinCollar ε)ᶜ : Set ((𝓡∂ 2).interior N)) :=
      ((D.isCompact_thinCollar hε1).isClosed.isOpen_compl).preimage continuous_subtypeVal
    have hV : IsOpen {y' : capSet D.cen | ‖capCoord y'‖ < 1 + ε} :=
      isOpen_lt (continuous_capCoord D.hcen).norm continuous_const
    have hyV : ‖capCoord y‖ < 1 + ε := by
      have : ¬ 1 < ‖capCoord y‖ := hy
      linarith
    filter_upwards [prod_mem_nhds (hK.mem_nhds hp) (hV.mem_nhds hyV)]
    rintro ⟨p', y'⟩ ⟨hp', hy'⟩ hg
    rw [mem_graph_iff] at hg
    obtain ⟨hya, rfl⟩ := hg
    exact hp' (D.capGlue_mem_thinCollar hya (le_of_lt hy'))

/-- A point of the annuli is identified with its image under the gluing map. -/
theorem inl_capGlue [Nonempty (capSet D.cen)] {y : capSet D.cen} (hy : y ∈ capAnnulus) :
    OpenGlue.inl D.glueMap (capGlue D.c D.φ y) = OpenGlue.inr D.glueMap y :=
  OpenGlue.inl_eq_inr_iff.2 ((D.mem_graph_iff).2 ⟨hy, rfl⟩)

/-- The gluing map sends a point of radius `r` to collar depth `r - 1`. -/
theorem capGlue_eq_collar {y : capSet D.cen} (hy : y ∈ capAnnulus) :
    ∃ q : (𝓡∂ 2).boundary N × normalIioOpens 1, (capGlue D.c D.φ y : N) = D.c q ∧
      (q.2 : EuclideanHalfSpace 1).val 0 = ‖capCoord y‖ - 1 := by
  have h2 : ‖capCoord y‖ < 2 := by simpa [capCoord] using norm_sub_capIndex_lt y
  have h1 : (1 : ℝ) < ‖capCoord y‖ := hy
  refine ⟨_, coe_capGlue D.c D.φ hy, ?_⟩
  change (capDepth (capCoord y) : EuclideanHalfSpace 1).val 0 = _
  rw [capDepth, dite_eq_left h2]
  change (normalRay _).val 0 = _
  rw [normalRay_coe_apply, max_eq_left (by linarith)]

/-- The capped surface is compact. -/
theorem compactSpace [CompactSpace N] [Nonempty (capSet D.cen)] [Finite D.P] :
    CompactSpace D.Capped := by
  set S : Set N :=
    D.c '' (univ ×ˢ {t : normalIioOpens 1 | (t : EuclideanHalfSpace 1).val 0 < 1 / 2})
  have hS : IsOpen S := by
    refine D.c.isLocalDiffeomorph.isOpenMap _ (isOpen_univ.prod ?_)
    exact isOpen_lt ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _ |>.comp
      (continuous_subtypeVal.comp continuous_subtypeVal))) continuous_const
  have hSB : (𝓡∂ 2).boundary N ⊆ S := fun b hb ↦
    ⟨(⟨b, hb⟩, normalIioOpensZero one_pos), ⟨mem_univ _, by
      change ((normalIioOpensZero one_pos : normalIioOpens 1) : EuclideanHalfSpace 1).val 0 < 1 / 2
      rw [coe_normalIioOpensZero]; norm_num [val_zero_apply]⟩,
      D.c.apply_zero _⟩
  set K : Set ((𝓡∂ 2).interior N) := Subtype.val ⁻¹' Sᶜ
  have hK : IsCompact K := by
    rw [Subtype.isCompact_iff]
    convert hS.isClosed_compl.isCompact using 1
    ext x
    refine ⟨fun ⟨p, hp, hpx⟩ ↦ hpx ▸ hp, fun hx ↦ ⟨⟨x, ?_⟩, hx, rfl⟩⟩
    rw [← ModelWithCorners.compl_boundary]
    exact fun hb ↦ hx (hSB hb)
  set L : Set (capSet D.cen) := {y | ‖capCoord y‖ ≤ 3 / 2}
  have hL : IsCompact L := by
    rw [Subtype.isCompact_iff]
    have : (Subtype.val '' L : Set ℝ²) = ⋃ κ, (fun z : ℂ ↦ planeEquiv.symm (z + D.cen κ)) ''
        Metric.closedBall 0 (3 / 2) := by
      ext x
      simp only [mem_image, mem_iUnion, Metric.mem_closedBall, dist_zero_right]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨capIndex y, capCoord y, hy, by simp [capCoord]⟩
      · rintro ⟨κ, z, hz, rfl⟩
        have hsub : planeEquiv (planeEquiv.symm (z + D.cen κ)) - D.cen κ = z := by
          rw [LinearIsometryEquiv.apply_symm_apply, add_sub_cancel_right]
        have hx : ‖planeEquiv (planeEquiv.symm (z + D.cen κ)) - D.cen κ‖ < 2 := by
          rw [hsub]; linarith
        let y : capSet D.cen := ⟨_, (mem_capSet D.cen).2 ⟨κ, hx⟩⟩
        have hi : capIndex y = κ := capIndex_eq D.hcen (y := y) hx
        refine ⟨y, ?_, rfl⟩
        change ‖planeEquiv (planeEquiv.symm (z + D.cen κ)) - D.cen (capIndex y)‖ ≤ 3 / 2
        rw [hi, hsub]
        exact hz
    rw [this]
    exact isCompact_iUnion fun κ ↦ (isCompact_closedBall 0 (3 / 2)).image
      (planeEquiv.symm.continuous.comp (continuous_id.add continuous_const))
  refine OpenGlue.compactSpace hK hL (eq_univ_of_forall fun x ↦ ?_)
  obtain ⟨p | y, rfl⟩ := OpenGlue.mk_surjective x
  · by_cases hp : (p : N) ∈ S
    · obtain ⟨q, ⟨-, hq⟩, hqp⟩ := hp
      obtain ⟨y, hy, rfl⟩ := exists_capGlue_eq D.c D.hcen D.hφs p q hqp
      refine Or.inr ⟨y, ?_, (D.inl_capGlue hy).symm⟩
      obtain ⟨q', hq'1, hq'2⟩ := D.capGlue_eq_collar hy
      obtain rfl := D.c.injective (hqp.trans hq'1)
      change (q.2 : EuclideanHalfSpace 1).val 0 < 1 / 2 at hq
      change ‖capCoord y‖ ≤ 3 / 2
      linarith
    · exact Or.inl ⟨p, hp, rfl⟩
  · by_cases hy : ‖capCoord y‖ ≤ 3 / 2
    · exact Or.inr ⟨y, hy, rfl⟩
    · have hya : y ∈ capAnnulus := show 1 < ‖capCoord y‖ by linarith
      refine Or.inl ⟨capGlue D.c D.φ y, ?_, D.inl_capGlue hya⟩
      rintro ⟨q, ⟨-, hq⟩, hqp⟩
      obtain ⟨q', hq'1, hq'2⟩ := D.capGlue_eq_collar hya
      obtain rfl := D.c.injective (hqp.trans hq'1)
      change (q.2 : EuclideanHalfSpace 1).val 0 < 1 / 2 at hq
      linarith

section Smooth

variable [Nonempty (capSet D.cen)]

/-- The gluing map is smooth on its source. -/
theorem contMDiffOn_glueMap : ContMDiffOn 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) ∞ D.glueMap D.glueMap.source :=
  D.capPD.contMDiffOn_invFun

/-- The inverse of the gluing map is smooth on its target. -/
theorem contMDiffOn_glueMap_symm :
    ContMDiffOn 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) ∞ D.glueMap.symm D.glueMap.target :=
  D.capPD.contMDiffOn_toFun

/-- The charts of the capped surface. -/
noncomputable instance : ChartedSpace ℝ² D.Capped := OpenGlue.chartedSpace D.glueMap

/-- The capped surface is smooth. -/
instance : IsManifold 𝓘(ℝ, ℝ²) ∞ D.Capped :=
  OpenGlue.isManifold D.contMDiffOn_glueMap D.contMDiffOn_glueMap_symm

/-- The inclusion of the interior of `N` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_inl :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) ∞ (OpenGlue.inl D.glueMap) :=
  OpenGlue.isLocalDiffeomorph_inl D.contMDiffOn_glueMap D.contMDiffOn_glueMap_symm

/-- The inclusion of the caps is a local diffeomorphism. -/
theorem isLocalDiffeomorph_inr :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) ∞ (OpenGlue.inr D.glueMap) :=
  OpenGlue.isLocalDiffeomorph_inr D.contMDiffOn_glueMap D.contMDiffOn_glueMap_symm

end Smooth

include D in
/-- An annulus point of the cap with index `κ`. -/
theorem exists_mem_capAnnulus (κ : D.P) :
    ∃ y : capSet D.cen, y ∈ capAnnulus ∧ capIndex y = κ := by
  have hsub : planeEquiv (planeEquiv.symm (D.cen κ + 3 / 2)) - D.cen κ = 3 / 2 := by
    rw [LinearIsometryEquiv.apply_symm_apply, add_sub_cancel_left]
  have hn : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
  have hx : ‖planeEquiv (planeEquiv.symm (D.cen κ + 3 / 2)) - D.cen κ‖ < 2 := by
    rw [hsub, hn]; norm_num
  let y : capSet D.cen := ⟨_, (mem_capSet D.cen).2 ⟨κ, hx⟩⟩
  have hi : capIndex y = κ := capIndex_eq D.hcen (y := y) hx
  refine ⟨y, ?_, hi⟩
  change 1 < ‖planeEquiv (planeEquiv.symm (D.cen κ + 3 / 2)) - D.cen (capIndex y)‖
  rw [hi, hsub, hn]; norm_num

/-- The capped surface is connected. -/
theorem connectedSpace [ConnectedSpace N] [Nonempty (capSet D.cen)] :
    ConnectedSpace D.Capped := by
  obtain ⟨y₀⟩ := ‹Nonempty (capSet D.cen)›
  obtain ⟨y₁, hy₁, -⟩ := D.exists_mem_capAnnulus (capIndex y₀)
  have hl : IsPreconnected (range (OpenGlue.inl D.glueMap)) :=
    isPreconnected_range OpenGlue.continuous_inl
  -- The disc of index `κ`, read in the caps.
  classical
  let toCap : ℝ² → capSet D.cen := fun w ↦ if h : w ∈ capSet D.cen then ⟨w, h⟩ else y₀
  have hdisc (κ : D.P) : IsPreconnected
      (OpenGlue.inr D.glueMap ∘ toCap '' (planeEquiv.symm '' Metric.ball (D.cen κ) 2)) := by
    have hb : (planeEquiv.symm '' Metric.ball (D.cen κ) 2) ⊆ capSet D.cen := by
      rintro _ ⟨z, hz, rfl⟩
      exact (mem_capSet D.cen).2 ⟨κ, by simpa [dist_eq_norm] using hz⟩
    refine ((convex_ball _ _).isPreconnected.image _
      planeEquiv.symm.continuous.continuousOn).image _ ?_
    refine OpenGlue.continuous_inr.comp_continuousOn ?_
    rw [IsInducing.subtypeVal.continuousOn_iff]
    refine continuousOn_id.congr fun w hw ↦ ?_
    have hw' : w ∈ capSet D.cen := hb hw
    simp only [comp_apply, toCap, dite_eq_left hw', id]
  have key : ∀ x : D.Capped, ∃ t, range (OpenGlue.inl D.glueMap) ⊆ t ∧ x ∈ t ∧
      IsPreconnected t := by
    intro x
    obtain ⟨p | y, rfl⟩ := OpenGlue.mk_surjective x
    · exact ⟨_, subset_rfl, mem_range_self p, hl⟩
    · obtain ⟨y₂, hy₂, hi₂⟩ := D.exists_mem_capAnnulus (capIndex y)
      have hmem (z : capSet D.cen) (hz : capIndex z = capIndex y) :
          OpenGlue.mk D.glueMap (.inr z) ∈ OpenGlue.inr D.glueMap ∘ toCap ''
            (planeEquiv.symm '' Metric.ball (D.cen (capIndex y)) 2) := by
        refine ⟨z, ⟨planeEquiv z, ?_, by simp⟩, by simp [toCap]; rfl⟩
        simpa [dist_eq_norm, hz] using norm_sub_capIndex_lt z
      refine ⟨_, subset_union_left, Or.inr (hmem y rfl), hl.union _
        (⟨capGlue D.c D.φ y₂, rfl⟩ : _ ∈ range _) ?_ (hdisc _)⟩
      rw [D.inl_capGlue hy₂]
      exact hmem y₂ hi₂
  have : PreconnectedSpace D.Capped := by
    refine ⟨isPreconnected_of_forall (OpenGlue.inl D.glueMap (capGlue D.c D.φ y₁)) fun x _ ↦ ?_⟩
    obtain ⟨t, ht, hx, htc⟩ := key x
    exact ⟨t, subset_univ _, ht (mem_range_self _), hx, htc⟩
  have : Nonempty D.Capped := ⟨OpenGlue.inr D.glueMap y₀⟩
  exact ⟨‹_›⟩

/-- The capped surface is oriented when the gluing maps preserve orientation. -/
theorem nonempty_orientation [Nonempty (capSet D.cen)] (o : Manifold.Orientation (𝓡∂ 2) N (Fin 2))
    (hsign : ∀ y ∈ capAnnulus (cen := D.cen), Manifold.Orientation.IsOrientationPreservingAt
      (capOrientation D.cen) (interiorOrientation o) (capGlue D.c D.φ) y) :
    Nonempty (Manifold.Orientation 𝓘(ℝ, ℝ²) D.Capped (Fin 2)) := by
  have hf := D.isLocalDiffeomorph_inl
  have hg := D.isLocalDiffeomorph_inr
  have hc : range (OpenGlue.inl D.glueMap) ∪ range (OpenGlue.inr D.glueMap) = univ :=
    OpenGlue.range_inl_union_range_inr
  refine ⟨Manifold.Orientation.glue hf hg OpenGlue.inl_injective OpenGlue.inr_injective hc
    (o₁ := interiorOrientation o) (o₂ := capOrientation D.cen) ?_⟩
  intro x y hxy
  obtain ⟨hya, rfl⟩ := (D.mem_graph_iff).1 (OpenGlue.inl_eq_inr_iff.1 hxy)
  have hρ : OpenGlue.inl D.glueMap ∘ capGlue D.c D.φ =ᶠ[𝓝 y] OpenGlue.inr D.glueMap ∘ id := by
    filter_upwards [(isOpen_capAnnulus D.hcen).mem_nhds hya] with z hz
    exact D.inl_capGlue hz
  have h1 := hsign y hya
  have h2 := Manifold.Orientation.isOrientationPreservingAt_id (capOrientation D.cen) y
  have h3 := (isLocalDiffeomorphAt_capGlue D.c D.φ D.hcen D.hφ hya).mdifferentiableAt
    (by simp)
  have h4 : MDifferentiableAt 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) (id : capSet D.cen → capSet D.cen) y :=
    mdifferentiableAt_id
  have key := Manifold.Orientation.map_orientationAt_eq_of_comp_eventuallyEq hf hg h1 h2 h3 h4 hρ
  exact key

section Punctured

variable [Nonempty (capSet D.cen)]

/-- The centres of the caps. -/
noncomputable def centres : Set D.Capped := OpenGlue.inr D.glueMap '' {y | capCoord y = 0}

/-- The inclusion of the interior of `N` is an open embedding. -/
theorem isOpenEmbedding_inl : IsOpenEmbedding (OpenGlue.inl D.glueMap) :=
  D.isLocalDiffeomorph_inl.isLocalHomeomorph.isOpenEmbedding_of_injective OpenGlue.inl_injective

/-- The inclusion of the caps is an open embedding. -/
theorem isOpenEmbedding_inr : IsOpenEmbedding (OpenGlue.inr D.glueMap) :=
  D.isLocalDiffeomorph_inr.isLocalHomeomorph.isOpenEmbedding_of_injective OpenGlue.inr_injective

/-- A point of the caps identified with an interior point lies in the annuli. -/
theorem mem_capAnnulus_of_inl_eq_inr {p : (𝓡∂ 2).interior N} {y : capSet D.cen}
    (h : OpenGlue.inl D.glueMap p = OpenGlue.inr D.glueMap y) : y ∈ capAnnulus :=
  ((D.mem_graph_iff).1 (OpenGlue.inl_eq_inr_iff.1 h)).1

/-- No interior point of `N` is a centre. -/
theorem inl_notMem_centres (p : (𝓡∂ 2).interior N) : OpenGlue.inl D.glueMap p ∉ D.centres := by
  rintro ⟨y, hy, h⟩
  have h1 : (1 : ℝ) < ‖capCoord y‖ := D.mem_capAnnulus_of_inl_eq_inr h.symm
  rw [show capCoord y = 0 from hy, norm_zero] at h1
  exact absurd h1 (by norm_num)

open Classical in
/-- The radial deformation of the capped surface, at time `t`. -/
noncomputable def deform (t : unitInterval) (q : D.Capped) : D.Capped :=
  if h : ∃ y, OpenGlue.inr D.glueMap y = q then OpenGlue.inr D.glueMap (capRad t h.choose)
  else q

/-- The deformation on the caps is the radial reparametrization. -/
theorem deform_inr (t : unitInterval) (y : capSet D.cen) :
    D.deform t (OpenGlue.inr D.glueMap y) = OpenGlue.inr D.glueMap (capRad t y) := by
  have h : ∃ y', OpenGlue.inr D.glueMap y' = OpenGlue.inr D.glueMap y := ⟨y, rfl⟩
  rw [deform, dite_eq_left h, OpenGlue.inr_injective h.choose_spec]

/-- The deformation fixes points away from the disks of radius `4 / 3`. -/
theorem deform_of_forall {t : unitInterval} {q : D.Capped}
    (hq : ∀ y, OpenGlue.inr D.glueMap y = q → 4 / 3 ≤ ‖capCoord y‖) : D.deform t q = q := by
  by_cases h : ∃ y, OpenGlue.inr D.glueMap y = q
  · obtain ⟨y, rfl⟩ := h
    rw [deform_inr, capRad_of_le (hq y rfl)]
  · rw [deform, dite_eq_right h]

/-- The deformation at time `0` is the identity. -/
theorem deform_zero (q : D.Capped) : D.deform 0 q = q := by
  by_cases h : ∃ y, OpenGlue.inr D.glueMap y = q
  · obtain ⟨y, rfl⟩ := h
    rw [deform_inr, show ((0 : unitInterval) : ℝ) = 0 from rfl, capRad_zero]
  · rw [deform, dite_eq_right h]

/-- The deformation preserves the complement of the centres. -/
theorem deform_notMem_centres (t : unitInterval) {q : D.Capped} (hq : q ∉ D.centres) :
    D.deform t q ∉ D.centres := by
  by_cases h : ∃ y, OpenGlue.inr D.glueMap y = q
  · obtain ⟨y, rfl⟩ := h
    have hy : capCoord y ≠ 0 := fun h0 ↦ hq ⟨y, h0, rfl⟩
    rw [deform_inr]
    rintro ⟨z, hz, hzy⟩
    obtain rfl := OpenGlue.inr_injective hzy
    have := le_norm_capCoord_capRad D.hcen t.property.1 t.property.2 y
    rw [show capCoord (capRad t y) = 0 from hz, norm_zero] at this
    exact hy (norm_le_zero_iff.1 this)
  · rwa [deform, dite_eq_right h]

/-- The deformation preserves the image of the interior of `N`. -/
theorem deform_mem_range_inl {t : unitInterval} {q : D.Capped}
    (hq : q ∈ range (OpenGlue.inl D.glueMap)) : D.deform t q ∈ range (OpenGlue.inl D.glueMap) := by
  by_cases h : ∃ y, OpenGlue.inr D.glueMap y = q
  · obtain ⟨y, rfl⟩ := h
    obtain ⟨p, hp⟩ := hq
    have hy : (1 : ℝ) < ‖capCoord y‖ := D.mem_capAnnulus_of_inl_eq_inr hp
    have hy' : capRad t y ∈ capAnnulus :=
      show (1 : ℝ) < _ from hy.trans_le (le_norm_capCoord_capRad D.hcen t.property.1 t.property.2 y)
    rw [deform_inr]
    exact ⟨_, D.inl_capGlue hy'⟩
  · rwa [deform, dite_eq_right h]

/-- At time `1`, the deformation moves the punctured surface into the image of `N`. -/
theorem deform_one_mem_range_inl {q : D.Capped} (hq : q ∉ D.centres) :
    D.deform 1 q ∈ range (OpenGlue.inl D.glueMap) := by
  by_cases h : ∃ y, OpenGlue.inr D.glueMap y = q
  · obtain ⟨y, rfl⟩ := h
    have hy : capCoord y ≠ 0 := fun h0 ↦ hq ⟨y, h0, rfl⟩
    have h1 : (1 : ℝ) < ‖capCoord (capRad 1 y)‖ := by
      rw [norm_capCoord_capRad D.hcen zero_le_one le_rfl hy]
      exact one_lt_radFactor_one (norm_pos_iff.2 hy)
    have hy' : capRad 1 y ∈ capAnnulus := h1
    rw [deform_inr, show ((1 : unitInterval) : ℝ) = 1 from rfl]
    exact ⟨_, D.inl_capGlue hy'⟩
  · rw [deform, dite_eq_right h]
    have := (OpenGlue.range_inl_union_range_inr (e := D.glueMap)).symm ▸ mem_univ q
    exact this.resolve_right h

/-- The deformation is continuous off the centres. -/
theorem continuousAt_deform [CompactSpace N] [T2Space N] [Finite D.P] {t : unitInterval}
    {q : D.Capped} (hq : q ∉ D.centres) :
    ContinuousAt (fun p : unitInterval × D.Capped ↦ D.deform p.1 p.2) (t, q) := by
  by_cases h : ∃ y, OpenGlue.inr D.glueMap y = q
  · obtain ⟨y, rfl⟩ := h
    have hy : capCoord y ≠ 0 := fun h0 ↦ hq ⟨y, h0, rfl⟩
    have he := (IsOpenEmbedding.id (X := unitInterval)).prodMap D.isOpenEmbedding_inr
    change ContinuousAt _ (Prod.map id (OpenGlue.inr D.glueMap) (t, y))
    rw [← he.continuousAt_iff]
    have : (fun p : unitInterval × D.Capped ↦ D.deform p.1 p.2) ∘
        Prod.map id (OpenGlue.inr D.glueMap) =
        OpenGlue.inr D.glueMap ∘ fun p : unitInterval × capSet D.cen ↦ capRad (p.1 : ℝ) p.2 := by
      funext p; exact D.deform_inr p.1 p.2
    rw [this]
    exact OpenGlue.continuous_inr.continuousAt.comp (continuousAt_capRad D.hcen hy)
  · have := OpenGlue.t2Space D.isClosed_graph
    have hK : IsClosed (OpenGlue.inr D.glueMap '' {y : capSet D.cen | ‖capCoord y‖ ≤ 4 / 3}) :=
      ((isCompact_capCoord_le D.hcen (by norm_num)).image OpenGlue.continuous_inr).isClosed
    have hqK : q ∉ OpenGlue.inr D.glueMap '' {y : capSet D.cen | ‖capCoord y‖ ≤ 4 / 3} :=
      fun ⟨y, _, hy⟩ ↦ h ⟨y, hy⟩
    refine continuousAt_snd.congr ?_
    filter_upwards [continuous_snd.continuousAt.eventually (hK.isOpen_compl.mem_nhds hqK)]
      with p hp
    refine (D.deform_of_forall fun y hy ↦ ?_).symm
    by_contra hlt
    exact hp ⟨y, le_of_lt (not_le.1 hlt), hy⟩

/-- The interior of `N` is homotopy equivalent to the capped surface minus the centres. -/
theorem nonempty_homotopyEquiv_compl_centres [CompactSpace N] [T2Space N] [Finite D.P] :
    Nonempty ((𝓡∂ 2).interior N ≃ₕ (D.centresᶜ : Set D.Capped)) := by
  let X := (D.centresᶜ : Set D.Capped)
  let A : Set X := {q | (q : D.Capped) ∈ range (OpenGlue.inl D.glueMap)}
  let H : C(unitInterval × X, X) :=
    ⟨fun p ↦ ⟨D.deform p.1 p.2, D.deform_notMem_centres p.1 p.2.property⟩,
    by
      refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun p ↦ ?_) _
      exact ContinuousAt.comp (g := fun p : unitInterval × D.Capped ↦ D.deform p.1 p.2)
        (f := fun p : unitInterval × X ↦ (p.1, (p.2 : D.Capped))) (x := p)
        (D.continuousAt_deform (t := p.1) p.2.property)
        (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).continuousAt⟩
  obtain ⟨hA⟩ := nonempty_homotopyEquiv_of_deform A H (fun x ↦ Subtype.ext (D.deform_zero x))
    (fun x ↦ D.deform_one_mem_range_inl x.property) (fun t x hx ↦ D.deform_mem_range_inl hx)
  let f : (𝓡∂ 2).interior N → A := fun p ↦ ⟨⟨_, D.inl_notMem_centres p⟩, p, rfl⟩
  have hf : IsEmbedding f := by
    rw [← IsEmbedding.subtypeVal.of_comp_iff, ← IsEmbedding.subtypeVal.of_comp_iff]
    exact D.isOpenEmbedding_inl.isEmbedding
  have hs : Surjective f := by
    rintro ⟨⟨q, hq⟩, p, hp⟩
    exact ⟨p, Subtype.ext (Subtype.ext hp)⟩
  exact ⟨(hf.toHomeomorphOfSurjective hs).toHomotopyEquiv.trans hA⟩

omit [Nonempty (capSet D.cen)] in
/-- The centres lie in the caps. -/
theorem centre_mem (κ : D.P) : planeEquiv.symm (D.cen κ) ∈ capSet D.cen :=
  (mem_capSet D.cen).2 ⟨κ, by simp⟩

omit [Nonempty (capSet D.cen)] in
/-- The index of a centre. -/
theorem capIndex_centre (κ : D.P) : capIndex (⟨_, D.centre_mem κ⟩ : capSet D.cen) = κ :=
  capIndex_eq D.hcen (by simp)

omit [Nonempty (capSet D.cen)] in
/-- The cap coordinate of a centre is `0`. -/
theorem capCoord_centre (κ : D.P) : capCoord (⟨_, D.centre_mem κ⟩ : capSet D.cen) = 0 := by
  change planeEquiv (planeEquiv.symm (D.cen κ)) - D.cen (capIndex _) = 0
  rw [D.capIndex_centre, LinearIsometryEquiv.apply_symm_apply, sub_self]

/-- The cap centres are indexed by the boundary circles. -/
noncomputable def centresEquiv : D.P ≃ D.centres :=
  Equiv.ofBijective (fun κ ↦ ⟨OpenGlue.inr D.glueMap ⟨_, D.centre_mem κ⟩, _, D.capCoord_centre κ,
    rfl⟩) ⟨fun κ κ' h ↦ by
      have h' := OpenGlue.inr_injective (Subtype.ext_iff.1 h)
      rw [← D.capIndex_centre κ, ← D.capIndex_centre κ', h'], by
      rintro ⟨_, y, hy, rfl⟩
      refine ⟨capIndex y, Subtype.ext ?_⟩
      change OpenGlue.inr D.glueMap ⟨_, _⟩ = OpenGlue.inr D.glueMap y
      congr 1
      apply Subtype.ext
      change planeEquiv.symm (D.cen (capIndex y)) = y
      rw [← planeEquiv_symm_cen_add_capCoord y, show capCoord y = 0 from hy, add_zero]⟩

end Punctured

end CapData

/-- Inversion of the circle, as a diffeomorphism. -/
noncomputable def circleInv : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle where
  toEquiv := Equiv.inv Circle
  contMDiff_toFun := contMDiff_inv (𝓡 1) ∞
  contMDiff_invFun := contMDiff_inv (𝓡 1) ∞

/-- Distinct natural numbers are at distance at least `1`. -/
theorem one_le_abs_sub_of_ne {i j : ℕ} (h : i ≠ j) : 1 ≤ |(i : ℝ) - j| := by
  rcases lt_or_gt_of_ne h with h | h
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith

/-- Centres of the caps, spaced along the real axis. -/
noncomputable def realCen (P : Type) [Finite P] (κ : P) : ℂ :=
  ((5 * (Finite.equivFin P κ : ℕ) : ℝ) : ℂ)

/-- The real centres are more than `4` apart. -/
theorem realCen_pairwise (P : Type) [Finite P] :
    Pairwise fun κ κ' : P ↦ 4 < ‖realCen P κ - realCen P κ'‖ := by
  intro κ κ' h
  have hne : (Finite.equivFin P κ : ℕ) ≠ Finite.equivFin P κ' := fun h' ↦
    h ((Finite.equivFin P).injective (Fin.ext h'))
  rw [realCen, realCen, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
  nlinarith [one_le_abs_sub_of_ne hne]

/-- The real centres are real. -/
theorem realCen_im (P : Type) [Finite P] (κ : P) : (realCen P κ).im = 0 := by
  simp [realCen]

/-- A compact oriented surface with boundary has cap data whose gluing maps preserve the
orientations, indexed by the boundary components. -/
theorem exists_capData [T2Space N] [CompactSpace N] (o : Manifold.Orientation (𝓡∂ 2) N (Fin 2)) :
    ∃ D : CapData N, Finite D.P ∧ Nonempty (D.P ≃ ConnectedComponents ((𝓡∂ 2).boundary N)) ∧
      ∀ y ∈ capAnnulus (cen := D.cen), Manifold.Orientation.IsOrientationPreservingAt
        (capOrientation D.cen) (interiorOrientation o) (capGlue D.c D.φ) y := by
  let B := (𝓡∂ 2).boundary N
  have : CompactSpace B := isCompact_iff_compactSpace.mp
    ((𝓡∂ 2).isClosed_boundary (M := N) (by simp : (∞ : ℕ∞ω) ≠ 0)).isCompact
  have : LocallyConnectedSpace B := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  have : DiscreteTopology (ConnectedComponents B) :=
    ConnectedComponents.discreteTopology_iff.2 fun _ ↦ isOpen_connectedComponent
  have : Finite (ConnectedComponents B) := finite_of_compact_of_discrete
  let P := ConnectedComponents B
  let ob : Manifold.Orientation (𝓡 1) B (Fin 1) := boundaryOrientation (n := 1) o
  have hφ0 (κ : P) := exists_circle_connectedComponent ob κ.out
  choose φ hφ hφi hφr using hφ0
  obtain ⟨c⟩ := nonempty_smoothCollar (n := 1) (M := N)
  have hout (κ : P) : (κ.out : P) = κ := Quotient.out_eq κ
  have hφd : ∀ κ κ' w w', φ κ w = φ κ' w' → κ = κ' := by
    intro κ κ' w w' h
    have h1 : φ κ w ∈ connectedComponent κ.out := hφr κ ▸ mem_range_self w
    have h2 : φ κ w ∈ connectedComponent κ'.out := h ▸ hφr κ' ▸ mem_range_self w'
    calc κ = ConnectedComponents.mk κ.out := (hout κ).symm
      _ = ConnectedComponents.mk κ'.out := ConnectedComponents.coe_eq_coe.2
        ((connectedComponent_eq h1).trans (connectedComponent_eq h2).symm)
      _ = κ' := hout κ'
  have hφs : ∀ b, ∃ κ w, φ κ w = b := by
    intro b
    have hb : b ∈ connectedComponent (ConnectedComponents.mk b).out := by
      rw [ConnectedComponents.coe_eq_coe.1 (hout _)]
      exact mem_connectedComponent
    rw [← hφr] at hb
    obtain ⟨w, hw⟩ := hb
    exact ⟨_, w, hw⟩
  obtain ⟨φ', hφ', hsign⟩ := exists_flip c φ (realCen_pairwise P) (realCen_im P) hφ o
  have hg (κ : P) : ∃ g : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle, φ' κ = φ κ ∘ g := by
    rcases hφ' κ with h | h
    · exact ⟨Diffeomorph.refl _ _ _, by rw [h]; rfl⟩
    · exact ⟨circleInv, by rw [h]; rfl⟩
  choose g hg using hg
  refine ⟨⟨c, P, φ', realCen P, realCen_pairwise P, fun κ ↦ ?_, fun κ ↦ ?_, ?_, ?_⟩,
    by exact (inferInstance : Finite P), ⟨Equiv.refl _⟩, hsign⟩
  · rw [hg κ]
    exact fun x ↦ IsLocalDiffeomorphAt.comp (hf := (g κ).isLocalDiffeomorph x) (hg := hφ κ _)
  · rw [hg κ]; exact (hφi κ).comp (g κ).injective
  · intro κ κ' w w' h
    rw [hg κ, hg κ'] at h
    exact hφd _ _ _ _ h
  · intro b
    obtain ⟨κ, w, hw⟩ := hφs b
    refine ⟨κ, (g κ).symm w, ?_⟩
    rw [hg κ, comp_apply, Diffeomorph.apply_symm_apply, hw]

end Glued

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- An oriented smooth surface modelled on `ℝ²` carries charts on `Fin 2 → ℝ` for which it is a
smooth manifold with a homological orientation. -/
theorem exists_piCharts (X : Type) [TopologicalSpace X] [T2Space X] [ChartedSpace ℝ² X]
    [IsManifold 𝓘(ℝ, ℝ²) ∞ X] (oX : Manifold.Orientation 𝓘(ℝ, ℝ²) X (Fin 2)) :
    ∃ cs : ChartedSpace (Fin 2 → ℝ) X, (letI := cs; IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ X) ∧
      (letI := cs; Nonempty (HomologicalOrientation X (Fin 2 → ℝ) 2)) := by
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  let Φ : ℝ² ≃ₘ^∞⟮𝓘(ℝ, ℝ²), 𝓘(ℝ, Fin 2 → ℝ)⟯ (Fin 2 → ℝ) :=
    { toEquiv := e.toLinearEquiv.toEquiv
      contMDiff_toFun := e.contDiff.contMDiff
      contMDiff_invFun := e.symm.contDiff.contMDiff }
  let cs := Φ.toHomeomorph.chartedSpaceComp X
  have hm : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ X := Φ.isManifold_chartedSpaceComp X
  refine ⟨cs, hm, ?_⟩
  let ψ := Φ.chartedSpaceCompDiffeomorph X
  let o' : Manifold.Orientation 𝓘(ℝ, Fin 2 → ℝ) X (Fin 2) :=
    oX.pullback (ψ.contMDiff.of_le (by simp))
      (fun x ↦ (ψ.isLocalDiffeomorph x).isInvertible_mfderiv (by simp)) (by simp)
  exact ⟨o'.toHomologicalOrientation (n := 1) (by simp)⟩


/-- The interior of a surface with empty boundary is homotopy equivalent to the surface. -/
theorem capped_of_isEmpty {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 2) N] [IsManifold (𝓡∂ 2) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 2) N (Fin 2)) (hB : IsEmpty ((𝓡∂ 2).boundary N)) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (Fin 2 → ℝ) M)
      (_ : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ M) (P : Set M),
      Nonempty (HomologicalOrientation M (Fin 2 → ℝ) 2) ∧
      Nonempty (N ≃ₕ ↥Pᶜ) ∧ Nonempty (P ≃ ConnectedComponents ((𝓡∂ 2).boundary N)) := by
  let M := (𝓡∂ 2).interior N
  have hK : IsCompact ((𝓡∂ 2).boundary N) := by
    rw [isEmpty_coe_sort.1 hB]; exact isCompact_empty
  have hM : (𝓡∂ 2).interior N = univ := by
    rw [← ModelWithCorners.compl_boundary, isEmpty_coe_sort.1 hB, compl_empty]
  have : CompactSpace ((𝓡∂ 2).interior N) :=
    isCompact_iff_compactSpace.1 (by rw [hM]; exact isCompact_univ)
  have : IsEmpty (ConnectedComponents ((𝓡∂ 2).boundary N)) :=
    ⟨fun κ ↦ isEmptyElim (ConnectedComponents.surjective_coe κ).choose⟩
  obtain ⟨cs, hm, ho⟩ := exists_piCharts M (interiorOrientation o)
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, cs, hm, ∅, ho,
    ⟨(interiorHomotopyEquiv (n := 1) hK).symm.trans
      ((Homeomorph.Set.univ M).symm.trans (Homeomorph.setCongr compl_empty.symm)).toHomotopyEquiv⟩,
    ⟨Equiv.equivOfIsEmpty _ _⟩⟩

/-- **Capping a compact oriented surface.** A compact connected oriented surface `N` embeds in a
closed oriented surface `M` as the complement of finitely many open disks, one per boundary
component. Removing the disk centres `P` leaves a space homotopy equivalent to `N`. -/
theorem exists_capped {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 2) N] [IsManifold (𝓡∂ 2) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 2) N (Fin 2)) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (Fin 2 → ℝ) M)
      (_ : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ M) (P : Set M),
      Nonempty (HomologicalOrientation M (Fin 2 → ℝ) 2) ∧
      Nonempty (N ≃ₕ ↥Pᶜ) ∧ Nonempty (P ≃ ConnectedComponents ((𝓡∂ 2).boundary N)) := by
  rcases isEmpty_or_nonempty ((𝓡∂ 2).boundary N) with hB | hB
  · exact capped_of_isEmpty o hB
  obtain ⟨b⟩ := hB
  obtain ⟨D, hfin, ⟨eP⟩, hsign⟩ := exists_capData o
  have : Nonempty (capSet D.cen) :=
    ⟨⟨_, (mem_capSet D.cen).2 ⟨eP.symm (ConnectedComponents.mk b), by
      rw [LinearIsometryEquiv.apply_symm_apply, sub_self, norm_zero]; norm_num⟩⟩⟩
  have hK : IsCompact ((𝓡∂ 2).boundary N) :=
    ((𝓡∂ 2).isClosed_boundary (M := N) (by simp : (∞ : ℕ∞ω) ≠ 0)).isCompact
  have : T2Space D.Capped := OpenGlue.t2Space D.isClosed_graph
  obtain ⟨oD⟩ := D.nonempty_orientation o hsign
  obtain ⟨cs, hm, ho⟩ := exists_piCharts D.Capped oD
  obtain ⟨hD⟩ := D.nonempty_homotopyEquiv_compl_centres
  exact ⟨D.Capped, inferInstance, inferInstance, D.compactSpace, D.connectedSpace, cs, hm,
    D.centres, ho, ⟨(interiorHomotopyEquiv (n := 1) hK).symm.trans hD⟩,
    ⟨D.centresEquiv.symm.trans eP⟩⟩

end ExoticS4.SurfaceCap
