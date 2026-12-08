import ExoticS4.Paper.Manifold.OpenGlue
import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
import TauCeti.Geometry.Manifold.Boundary.InducedOrientation
import TauCeti.Geometry.Manifold.Boundary.Interior
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.Geometry.Manifold.ModelTransport.EuclideanSpace
import TauCeti.Geometry.Manifold.Orientation.Glue
import TauCeti.Geometry.Manifold.Orientation.Prod

/-!
# Outward completion of a compact bar factor

Attach the full outward half-cylinder to the actual compact bar, with the old boundary
as its zero slice. A smooth inward collar gives the two open pieces: the original
interior and the full cylinder on the boundary. The outward height is an ambient real
coordinate, so rays of nonnegative height are closed (X l.618–623, 649–656, 857–869).
-/

open Set Topology TauCeti TauCeti.EuclideanHalfSpace
open scoped ContDiff Manifold

namespace ExoticS4.KnotBar.CompactBarCompletion

noncomputable section

variable (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

local notation "∂M" => ModelWithCorners.boundary (I := 𝓡∂ 3) M
local notation "M₀" => ModelWithCorners.interior (I := 𝓡∂ 3) M

/-- The compact factor at height zero with a half-cylinder attached along its boundary. -/
def support : Set (M × ℝ) := {p | 0 ≤ p.2 ∧ (p.2 = 0 ∨ p.1 ∈ ∂M)}

/-- The outward completion, with the topology from the compact factor times a line. -/
abbrev Space := ↥(support M)

instance [T2Space M] : T2Space (Space M) := inferInstanceAs (T2Space ↥(support M))

/-- The inclusion of the entire original compact bar, including its boundary. -/
def includeCore : C(M, Space M) :=
  ⟨fun x ↦ ⟨(x, 0), le_rfl, Or.inl rfl⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩

@[simp] theorem includeCore_apply (x : M) : (includeCore M x).val = (x, 0) := rfl

/-- The exterior height is zero exactly on the compact factor. -/
theorem range_includeCore : range (includeCore M) = {p : Space M | p.val.2 = 0} := by
  ext ⟨⟨x, t⟩, hp⟩
  constructor
  · rintro ⟨y, hy⟩
    exact (congrArg (fun q : Space M ↦ q.val.2) hy).symm
  · intro ht
    exact ⟨x, Subtype.ext (Prod.ext rfl ht.symm)⟩

variable {M}

private def depth (t : ℝ) : normalIioOpens 1 :=
  ⟨normalRay (1 - Real.exp t), by
    rw [mem_normalIioOpens, normalRay_coe_apply]
    exact max_lt (by linarith [Real.exp_pos t]) (by norm_num)⟩

private lemma depth_coord (t : ℝ) : (depth t).val.val 0 = max (1 - Real.exp t) 0 := rfl

private lemma depth_of_nonneg {t : ℝ} (ht : 0 ≤ t) : depth t = normalIioOpensZero one_pos := by
  apply (homeomorphNormalIioOpens 1).injective
  apply Subtype.ext
  rw [coe_homeomorphNormalIioOpens, coe_homeomorphNormalIioOpens, depth_coord]
  rw [max_eq_right (sub_nonpos.mpr (Real.one_le_exp_iff.mpr ht))]
  rfl

private lemma depth_log (d : normalIioOpens 1) : depth (Real.log (1 - d.val.val 0)) = d := by
  have hd' : d.val.val 0 < 1 := mem_normalIioOpens.mp d.property
  apply Subtype.ext
  change normalRay (1 - Real.exp (Real.log (1 - d.val.val 0))) = d.val
  rw [Real.exp_log (sub_pos.mpr hd'), sub_sub_cancel, normalRay_normalCoord]

private lemma log_depth {t : ℝ} (ht : t ≤ 0) : Real.log (1 - (depth t).val.val 0) = t := by
  rw [depth_coord, max_eq_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr ht)),
    sub_sub_cancel, Real.log_exp]

private lemma continuous_depth : Continuous depth :=
  (continuous_normalRay.comp (continuous_const.sub Real.continuous_exp)).subtype_mk _

variable (c : SmoothCollar 2 ∞ M)

private def cylinderPoint (p : ∂M × ℝ) : M × ℝ :=
  (c (p.1, depth p.2), max 0 p.2)

private theorem cylinderPoint_mem (p : ∂M × ℝ) : cylinderPoint c p ∈ support M := by
  change 0 ≤ max 0 p.2 ∧ (max 0 p.2 = 0 ∨ c (p.1, depth p.2) ∈ ∂M)
  refine ⟨le_max_left _ _, ?_⟩
  rcases le_total p.2 0 with hp | hp
  · exact Or.inl (max_eq_left hp)
  · right
    rw [depth_of_nonneg hp, c.apply_zero]
    exact p.1.property

private theorem continuous_cylinderPoint : Continuous (cylinderPoint c) :=
  (c.continuous.comp (continuous_fst.prodMk (continuous_depth.comp continuous_snd))).prodMk
    (continuous_const.max continuous_snd)

/-- Use the inward collar at negative heights and the added cylinder at nonnegative heights. -/
def cylinder : C(∂M × ℝ, Space M) :=
  ⟨fun p ↦ ⟨cylinderPoint c p, cylinderPoint_mem c p⟩,
    (continuous_cylinderPoint c).subtype_mk _⟩

/-- Positive heights leave the point on the original boundary and change only the
outward coordinate. -/
theorem cylinder_of_nonneg (x : ∂M) {t : ℝ} (ht : 0 ≤ t) :
    (cylinder c (x, t)).val = (x.val, t) := by
  change (c (x, depth t), max 0 t) = (x.val, t)
  rw [depth_of_nonneg ht, c.apply_zero, max_eq_right ht]

/-- The full cylinder extends the original marked boundary at height zero. -/
@[simp] theorem cylinder_zero (x : ∂M) : cylinder c (x, 0) = includeCore M x.val := by
  exact Subtype.ext (cylinder_of_nonneg c x le_rfl)

private def collarNeighborhood : Set (Space M) := {p | p.val.1 ∈ range c}

private theorem isOpen_collarNeighborhood : IsOpen (collarNeighborhood c) :=
  c.isOpen_range.preimage (continuous_fst.comp continuous_subtypeVal)

private def nativeCoordinates (p : collarNeighborhood c) : ∂M × normalIioOpens 1 :=
  c.diffeomorphOpensRange.symm ⟨p.val.val.1, p.property⟩

private theorem continuous_nativeCoordinates : Continuous (nativeCoordinates c) :=
  c.diffeomorphOpensRange.symm.continuous.comp
    ((continuous_fst.comp continuous_subtypeVal |>.comp continuous_subtypeVal).subtype_mk _)

private theorem apply_nativeCoordinates (p : collarNeighborhood c) :
    c (nativeCoordinates c p) = p.val.val.1 :=
  congrArg Subtype.val (c.diffeomorphOpensRange.apply_symm_apply ⟨p.val.val.1, p.property⟩)

private def cylinderCoordinates (p : collarNeighborhood c) : ∂M × ℝ :=
  ((nativeCoordinates c p).1,
    Real.log (1 - (nativeCoordinates c p).2.val.val 0) + p.val.val.2)

private theorem continuous_cylinderCoordinates : Continuous (cylinderCoordinates c) := by
  have hd : Continuous (fun p : collarNeighborhood c ↦ (nativeCoordinates c p).2.val.val 0) :=
    (EuclideanHalfSpace.contMDiff_val_zero (k := ∞)).continuous.comp
      (continuous_subtypeVal.comp (continuous_snd.comp (continuous_nativeCoordinates c)))
  have hlog : Continuous fun p : collarNeighborhood c ↦
      Real.log (1 - (nativeCoordinates c p).2.val.val 0) := by
    refine continuous_iff_continuousAt.mpr fun p ↦ ?_
    have hcont : ContinuousAt (fun q ↦ 1 - (nativeCoordinates c q).2.val.val 0) p :=
      (continuous_const.sub hd).continuousAt
    have hne : 1 - (nativeCoordinates c p).2.val.val 0 ≠ 0 :=
      (sub_pos.mpr (mem_normalIioOpens.mp (nativeCoordinates c p).2.property)).ne'
    exact ContinuousAt.comp (f := fun q : collarNeighborhood c ↦ 1 - (nativeCoordinates c q).2.val.val 0)
      (g := Real.log) (Real.continuousAt_log hne) hcont
  exact (continuous_fst.comp (continuous_nativeCoordinates c)).prodMk
    (hlog.add (continuous_snd.comp (continuous_subtypeVal.comp continuous_subtypeVal)))

private def cylinderHomeomorph : (∂M × ℝ) ≃ₜ collarNeighborhood c where
  toFun p := ⟨cylinder c p, ⟨(p.1, depth p.2), rfl⟩⟩
  invFun := cylinderCoordinates c
  left_inv p := by
    have h : nativeCoordinates c ⟨cylinder c p, (show (cylinder c p).val.1 ∈ range c from
      ⟨(p.1, depth p.2), rfl⟩)⟩ = (p.1, depth p.2) :=
      c.diffeomorphOpensRange.left_inv _
    change cylinderCoordinates c ⟨cylinder c p, _⟩ = p
    rw [cylinderCoordinates, h]
    change (p.1, Real.log (1 - (depth p.2).val.val 0) + max 0 p.2) = (p.1, p.2)
    apply congrArg (Prod.mk p.1)
    rcases le_total p.2 0 with ht | ht
    · rw [log_depth ht, max_eq_left ht, add_zero]
    · rw [depth_of_nonneg ht, max_eq_right ht]
      simp [coe_normalIioOpensZero]
  right_inv p := by
    have h0 := p.val.property.1
    have haq := apply_nativeCoordinates c p
    apply Subtype.ext
    apply Subtype.ext
    change (c ((nativeCoordinates c p).1, depth ((cylinderCoordinates c p).2)),
      max 0 (cylinderCoordinates c p).2) = p.val.val
    rcases p.val.property.2 with he | hb
    · have hpos : 0 < 1 - (nativeCoordinates c p).2.val.val 0 := sub_pos.mpr
        (mem_normalIioOpens.mp (nativeCoordinates c p).2.property)
      have hle : 1 - (nativeCoordinates c p).2.val.val 0 ≤ 1 :=
        sub_le_self _ (nativeCoordinates c p).2.val.property
      have ht : Real.log (1 - (nativeCoordinates c p).2.val.val 0) ≤ 0 :=
        Real.log_nonpos hpos.le hle
      change p.val.val.2 = 0 at he
      rw [cylinderCoordinates, he, add_zero, depth_log, max_eq_left ht]
      exact Prod.ext haq he.symm
    · have hq : nativeCoordinates c p = (⟨p.val.val.1, hb⟩, normalIioOpensZero one_pos) :=
        c.injective (haq.trans (c.apply_zero ⟨p.val.val.1, hb⟩).symm)
      have he : (cylinderCoordinates c p).2 = p.val.val.2 := by
        simp [cylinderCoordinates, hq, coe_normalIioOpensZero]
      rw [he, depth_of_nonneg h0, max_eq_right h0]
      exact Prod.ext (hq ▸ haq) rfl
  continuous_toFun := (cylinder c).continuous.subtype_mk _
  continuous_invFun := continuous_cylinderCoordinates c

/-- The actual cylinder is an open chart domain in the outward completion. -/
theorem isOpenEmbedding_cylinder : IsOpenEmbedding (cylinder c) :=
  (isOpen_collarNeighborhood c).isOpenEmbedding_subtypeVal.comp (cylinderHomeomorph c).isOpenEmbedding

/-- A nonnegative ray in the cylinder is the preimage of an ordinary closed ray in the
ambient height coordinate. -/
theorem isClosed_cylinder_ray (r : ℝ) (hr : 0 ≤ r) :
    IsClosed (cylinder c '' {p | r ≤ p.2}) := by
  have he : cylinder c '' {p | r ≤ p.2} =
      {p : Space M | r ≤ p.val.2 ∧ p.val.1 ∈ ∂M} := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      change r ≤ q.2 at hq
      change r ≤ max 0 q.2 ∧ c (q.1, depth q.2) ∈ ∂M
      rw [max_eq_right (hr.trans hq), depth_of_nonneg (hr.trans hq), c.apply_zero]
      exact ⟨hq, q.1.property⟩
    · rintro ⟨hp, hb⟩
      change r ≤ p.val.2 at hp
      refine ⟨(⟨p.val.1, hb⟩, p.val.2), hp, Subtype.ext ?_⟩
      change (c (⟨p.val.1, hb⟩, depth p.val.2), max 0 p.val.2) = p.val
      rw [max_eq_right p.property.1, depth_of_nonneg p.property.1, c.apply_zero]
  rw [he]
  exact (isClosed_Ici.preimage (continuous_snd.comp continuous_subtypeVal)).inter
    (((𝓡∂ 3).isClosed_boundary_of_finiteDimensional M).preimage
      (continuous_fst.comp continuous_subtypeVal))

/-- Every point lies in the actual compact factor or on the outward half-cylinder. -/
theorem range_includeCore_union_cylinder :
    range (includeCore M) ∪ cylinder c '' {p | 0 ≤ p.2} = univ := by
  refine eq_univ_of_forall fun p ↦ ?_
  by_cases hp : p.val.2 = 0
  · exact Or.inl ((Set.ext_iff.mp (range_includeCore M) p).mpr hp)
  · have hb := p.property.2.resolve_left hp
    refine Or.inr ⟨(⟨p.val.1, hb⟩, p.val.2), p.property.1, Subtype.ext ?_⟩
    change (c (⟨p.val.1, hb⟩, depth p.val.2), max 0 p.val.2) = p.val
    rw [max_eq_right p.property.1, depth_of_nonneg p.property.1, c.apply_zero]

/-- The compact factor is entirely outside every strictly positive collar height. -/
theorem disjoint_includeCore_cylinder_pos {r : ℝ} (hr : 0 < r) :
    Disjoint (range (includeCore M)) (cylinder c '' {p | r ≤ p.2}) := by
  refine disjoint_left.2 ?_
  rintro p hp ⟨q, hq, rfl⟩
  have h0 := (Set.ext_iff.mp (range_includeCore M) (cylinder c q)).mp hp
  change max 0 q.2 = 0 at h0
  exact (ne_of_gt (hr.trans_le (hq.trans (le_max_right 0 q.2)))) h0

include c in
/-- The outward completion is connected if the compact bar and its boundary are connected. -/
theorem connectedSpace [ConnectedSpace M] [ConnectedSpace ∂M] : ConnectedSpace (Space M) := by
  rw [connectedSpace_iff_univ]
  have hcover : range (includeCore M) ∪ range (cylinder c) = univ := by
    refine eq_univ_of_forall fun p ↦ ?_
    rcases eq_univ_iff_forall.1 (range_includeCore_union_cylinder c) p with hp | ⟨q, -, hq⟩
    · exact Or.inl hp
    · exact Or.inr ⟨q, hq⟩
  rw [← hcover]
  obtain ⟨q⟩ := (inferInstance : Nonempty ∂M)
  exact IsConnected.union ⟨cylinder c (q, 0), ⟨q.val, (cylinder_zero c q).symm⟩, ⟨(q, 0), rfl⟩⟩
    (isConnected_range (includeCore M).continuous) (isConnected_range (cylinder c).continuous)

private def interiorNeighborhood : Set (Space M) := {p | p.val.1 ∈ M₀}

private theorem isOpen_interiorNeighborhood : IsOpen (interiorNeighborhood (M := M)) :=
  ((𝓡∂ 3).isOpen_interior_of_finiteDimensional M).preimage
    (continuous_fst.comp continuous_subtypeVal)

private theorem eq_zero_of_mem_interiorNeighborhood {p : Space M}
    (hp : p ∈ interiorNeighborhood (M := M)) : p.val.2 = 0 :=
  p.property.2.resolve_right (fun hb ↦ (𝓡∂ 3).disjoint_interior_boundary.notMem_of_mem_left hp hb)

/-- The native interior remains in its original coordinates at height zero. -/
def includeInterior : C(M₀, Space M) :=
  (includeCore M).comp ⟨Subtype.val, continuous_subtypeVal⟩

private def interiorHomeomorph : M₀ ≃ₜ interiorNeighborhood (M := M) where
  toFun x := ⟨includeInterior x, x.property⟩
  invFun x := ⟨x.val.val.1, x.property⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (Subtype.ext (Prod.ext rfl (eq_zero_of_mem_interiorNeighborhood x.property).symm))
  continuous_toFun := includeInterior.continuous.subtype_mk _
  continuous_invFun := (continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _

/-- The original manifold interior is open in the outward completion. -/
theorem isOpenEmbedding_includeInterior : IsOpenEmbedding (includeInterior (M := M)) :=
  isOpen_interiorNeighborhood.isOpenEmbedding_subtypeVal.comp interiorHomeomorph.isOpenEmbedding

/-- In the cylinder chart, the original interior is exactly the negative half-cylinder. -/
theorem cylinder_mem_range_includeInterior_iff (p : ∂M × ℝ) :
    cylinder c p ∈ range (includeInterior (M := M)) ↔ p.2 < 0 := by
  have hr : range (includeInterior (M := M)) = interiorNeighborhood (M := M) := by
    ext q
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.property, fun hq ↦
      ⟨interiorHomeomorph.symm ⟨q, hq⟩, congrArg Subtype.val (interiorHomeomorph.apply_symm_apply _)⟩⟩
  rw [hr]
  change c (p.1, depth p.2) ∈ M₀ ↔ p.2 < 0
  rw [c.apply_mem_interior_iff]
  constructor
  · contrapose!
    intro hp
    rw [depth_of_nonneg hp]
    rfl
  · intro hp
    change (depth p.2).val.val 0 ≠ 0
    rw [depth_coord, max_eq_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hp.le))]
    exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr hp)).ne'

/-- The original interior and the full cylinder cover the completion by open pieces. -/
theorem range_includeInterior_union_cylinder :
    range (includeInterior (M := M)) ∪ range (cylinder c) = univ := by
  refine eq_univ_of_forall fun p ↦ ?_
  by_cases hp : p.val.1 ∈ ∂M
  · refine Or.inr ⟨(⟨p.val.1, hp⟩, p.val.2), Subtype.ext ?_⟩
    change (c (⟨p.val.1, hp⟩, depth p.val.2), max 0 p.val.2) = p.val
    rw [max_eq_right p.property.1, depth_of_nonneg p.property.1, c.apply_zero]
  · have hp' : p.val.1 ∈ M₀ := by
      change p.val.1 ∈ (∂M)ᶜ at hp
      rwa [(𝓡∂ 3).compl_boundary] at hp
    exact Or.inl ⟨⟨p.val.1, hp'⟩, Subtype.ext (Prod.ext rfl
      (eq_zero_of_mem_interiorNeighborhood hp').symm)⟩

section Smooth

variable [IsManifold (𝓡∂ 3) ∞ M]

private def realDepth : PartialDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞ where
  toFun t := 1 - Real.exp t
  invFun d := Real.log (1 - d)
  source := univ
  target := Iio 1
  map_source' t _ := sub_lt_self _ (Real.exp_pos t)
  map_target' _ _ := mem_univ _
  left_inv' t _ := by simp
  right_inv' d hd := by
    have hpos : (0 : ℝ) < 1 - d := sub_pos.mpr hd
    rw [Real.exp_log hpos, sub_sub_cancel]
  open_source := isOpen_univ
  open_target := isOpen_Iio
  contMDiffOn_toFun := (contDiff_const.sub Real.contDiff_exp).contDiffOn.contMDiffOn
  contMDiffOn_invFun := ((contDiff_const.sub contDiff_id).contDiffOn.log fun _ hd ↦
    (sub_pos.mpr hd).ne').contMDiffOn

private theorem depth_local {t : ℝ} (ht : t < 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ) (𝓡∂ 1) ∞ depth t := by
  have hr : IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ ↦ 1 - Real.exp t) t :=
    isLocalDiffeomorphAt_of_eqOn (Φ := realDepth) (mem_univ t) fun _ _ ↦ rfl
  have h : IsLocalDiffeomorphAt 𝓘(ℝ) (𝓡∂ 1) ∞ (Subtype.val ∘ depth) t :=
    hr.comp (hg := isLocalDiffeomorphAt_normalRay (sub_pos.mpr (Real.exp_lt_one_iff.mpr ht)))
  exact h.of_comp_left (f := Subtype.val) (e := depth)
    (isLocalDiffeomorph_subtype_val _) continuous_depth.continuousAt

private def interiorModel : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓘(ℝ, ℂ × ℝ)⟯ (ℂ × ℝ) :=
  (ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod]) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (ℂ × ℝ)).toDiffeomorph

private def cylinderVectorModel : ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ
    ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) where
  toEquiv := (EuclideanSpace.swapConsDiffeomorph 2 ⊤).toEquiv
  contMDiff_toFun := (EuclideanSpace.swapConsDiffeomorph 2 ∞).contMDiff.congr fun _ ↦ by simp
  contMDiff_invFun := (EuclideanSpace.swapConsDiffeomorph 2 ∞).symm.contMDiff.congr fun _ ↦ by simp

private def cylinderModel : ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ
    ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), 𝓘(ℝ, ℂ × ℝ)⟯ (ℂ × ℝ) :=
  cylinderVectorModel.trans interiorModel

/-- The native interior atlas expressed in the common three-dimensional model. -/
local instance interiorChartedSpace : ChartedSpace (ℂ × ℝ) M₀ :=
  interiorModel.toHomeomorph.chartedSpaceComp M₀

local instance : IsManifold 𝓘(ℝ, ℂ × ℝ) ∞ M₀ :=
  interiorModel.isManifold_chartedSpaceComp M₀

/-- The boundary cylinder atlas expressed in the common three-dimensional model. -/
local instance cylinderChartedSpace : ChartedSpace (ℂ × ℝ) (∂M × ℝ) :=
  cylinderModel.toHomeomorph.chartedSpaceComp (∂M × ℝ)

local instance : IsManifold 𝓘(ℝ, ℂ × ℝ) ∞ (∂M × ℝ) := by
  let _ := isManifold_boundary (n := 2) (k := ∞) M
  exact cylinderModel.isManifold_chartedSpaceComp (∂M × ℝ)

private theorem interiorSubtype_local : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡∂ 3) ∞
    (Subtype.val : M₀ → M) := fun x ↦
  ((interiorModel.chartedSpaceCompDiffeomorph M₀).isLocalDiffeomorph x).comp (hg :=
    (𝓡∂ 3).isLocalDiffeomorph_subtypeVal_interior (interiorModel.chartedSpaceCompDiffeomorph M₀ x))

private lemma depth_ne_zero {t : ℝ} (ht : t < 0) : (depth t).val.val 0 ≠ 0 := by
  rw [depth_coord, max_eq_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr ht.le))]
  exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr ht)).ne'

private def cylinderToNative [Nonempty M₀] (p : ∂M × ℝ) : M₀ :=
  if h : p.2 < 0 then ⟨c (p.1, depth p.2), (c.apply_mem_interior_iff _).2 (depth_ne_zero h)⟩
  else Classical.arbitrary _

omit [IsManifold (𝓡∂ 3) ∞ M] in
private lemma includeInterior_cylinderToNative [Nonempty M₀] {p : ∂M × ℝ} (hp : p.2 < 0) :
    includeInterior (cylinderToNative c p) = cylinder c p := by
  apply Subtype.ext
  simp [cylinderToNative, hp, cylinderPoint, includeInterior, cylinder, max_eq_left hp.le]

private theorem cylinderToNative_local [Nonempty M₀] {p : ∂M × ℝ} (hp : p.2 < 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ (cylinderToNative c) p := by
  have hf : Continuous (fun q : ∂M × ℝ ↦ c (q.1, depth q.2)) :=
    c.continuous.comp (continuous_fst.prodMk (continuous_depth.comp continuous_snd))
  have hc : ContinuousAt (cylinderToNative c) p := by
    apply (IsEmbedding.subtypeVal.continuousAt_iff).mpr
    refine hf.continuousAt.congr ?_
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hp] with q hq
    change q.2 < (0 : ℝ) at hq
    simp only [Function.comp_apply, cylinderToNative, dite_eq_left hq]
  have hProd : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡∂ 1)) ∞
      (fun q : ∂M × ℝ ↦ (q.1, depth q.2)) p :=
    ((Diffeomorph.refl (𝓡 2) ∂M ∞).isLocalDiffeomorph p.1).prodMap (depth_local hp)
  have ho : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ 3) ∞
      (fun q : ∂M × ℝ ↦ c (q.1, depth q.2)) p :=
    (((cylinderModel.chartedSpaceCompDiffeomorph (∂M × ℝ)).isLocalDiffeomorph p).comp
      (hg := hProd)).comp (hg := c.isLocalDiffeomorph (p.1, depth p.2))
  have he : (fun q : ∂M × ℝ ↦ c (q.1, depth q.2)) =ᶠ[𝓝 p]
      (Subtype.val ∘ cylinderToNative c) := by
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hp] with q hq
    change q.2 < (0 : ℝ) at hq
    simp only [Function.comp_apply, cylinderToNative, dite_eq_left hq]
  exact (ho.congr_of_eventuallyEq he.symm).of_comp_left (f := Subtype.val) (e := cylinderToNative c)
    (interiorSubtype_local _) hc

private def overlap [Nonempty M₀] [Nonempty ∂M] :
    PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (∂M × ℝ) M₀ ∞ :=
  IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn
    (s := {p : ∂M × ℝ | p.2 < 0})
    (fun p ↦ cylinderToNative_local c p.property)
    (isOpen_lt continuous_snd continuous_const)
    (fun _ hx _ hy h ↦ (isOpenEmbedding_cylinder c).injective
      ((includeInterior_cylinderToNative c hx).symm.trans
        ((congrArg (includeInterior (M := M)) h).trans (includeInterior_cylinderToNative c hy))))

local notation "BarPiece" => OpenGlue.Piece M₀ (∂M × ℝ)

private def incl (b : Bool) : BarPiece b → Space M :=
  match b with
  | false => includeInterior
  | true => cylinder c

omit [IsManifold (𝓡∂ 3) ∞ M] in
private theorem incl_open (b : Bool) : IsOpenEmbedding (incl c b) :=
  match b with
  | false => isOpenEmbedding_includeInterior
  | true => isOpenEmbedding_cylinder c

omit [IsManifold (𝓡∂ 3) ∞ M] in
private theorem incl_cover (p : Space M) : ∃ b y, incl c b y = p := by
  have hp := eq_univ_iff_forall.1 (range_includeInterior_union_cylinder c) p
  rcases hp with ⟨x, hx⟩ | ⟨x, hx⟩
  · exact ⟨false, x, hx⟩
  · exact ⟨true, x, hx⟩

/-- The completion has the smooth charts of the original interior and the full collar. -/
@[instance_reducible] def chartedSpace : ChartedSpace (ℂ × ℝ) (Space M) :=
  TauCeti.chartedSpaceOfIsOpenEmbedding (incl_open c) (incl_cover c)

private theorem overlap_agrees [Nonempty M₀] [Nonempty ∂M] {x : ∂M × ℝ} (hx : x ∈ (overlap c).source) :
    includeInterior (overlap c x) = cylinder c x :=
  includeInterior_cylinderToNative c hx

private theorem deck [Nonempty M₀] [Nonempty ∂M] :
    ∀ (j k : Bool) (x : BarPiece j) (y : BarPiece k), incl c j x = incl c k y →
      ∃ T : BarPiece j → BarPiece k,
        ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ T x ∧ incl c k ∘ T =ᶠ[𝓝 x] incl c j
  | false, false, _, _, _ => ⟨id, contMDiffAt_id, .rfl⟩
  | true, true, _, _, _ => ⟨id, contMDiffAt_id, .rfl⟩
  | true, false, x, y, h => by
    have hx : x ∈ (overlap c).source :=
      (cylinder_mem_range_includeInterior_iff c x).mp ⟨y, h.symm⟩
    refine ⟨overlap c, (overlap c).contMDiffOn.contMDiffAt ((overlap c).open_source.mem_nhds hx), ?_⟩
    filter_upwards [(overlap c).open_source.mem_nhds hx] with z hz
    exact overlap_agrees c hz
  | false, true, x, y, h => by
    have hy : y ∈ (overlap c).source := (cylinder_mem_range_includeInterior_iff c y).mp ⟨x, h⟩
    have hxy : overlap c y = x := isOpenEmbedding_includeInterior.injective
      ((overlap_agrees c hy).trans h.symm)
    have hx : x ∈ (overlap c).target := hxy ▸ (overlap c).map_source hy
    refine ⟨(overlap c).symm, (overlap c).symm.contMDiffOn.contMDiffAt
      ((overlap c).open_target.mem_nhds hx), ?_⟩
    filter_upwards [(overlap c).open_target.mem_nhds hx] with z hz
    exact (overlap_agrees c ((overlap c).map_target hz)).symm.trans
      (congrArg (includeInterior (M := M)) ((overlap c).right_inv hz))

/-- The two open parts of the completion agree by a smooth change of depth. -/
theorem isManifold [Nonempty M₀] [Nonempty ∂M] :
    letI := chartedSpace c
    IsManifold 𝓘(ℝ, ℂ × ℝ) ∞ (Space M) :=
  TauCeti.isManifold_chartedSpaceOfIsOpenEmbedding (incl_open c) (incl_cover c) (deck c)

/-- The cylinder is a local diffeomorphism in its original product model. -/
theorem cylinder_isLocalDiffeomorph [Nonempty M₀] [Nonempty ∂M] :
    letI := chartedSpace c
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ × ℝ) ∞ (cylinder c) := by
  let _ := chartedSpace c
  have h : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ (cylinder c) :=
    TauCeti.isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding
      (incl_open c) (incl_cover c) (deck c) true
  intro q
  exact ((cylinderModel.chartedSpaceCompDiffeomorph (∂M × ℝ)).symm.isLocalDiffeomorph q).comp
    (hg := h q)

/-- The inclusion of the native interior is locally diffeomorphic in the transported model. -/
theorem includeInterior_isLocalDiffeomorph [Nonempty M₀] [Nonempty ∂M] :
    letI := chartedSpace c
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ (includeInterior (M := M)) :=
  TauCeti.isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding (incl_open c) (incl_cover c) (deck c) false

open TauCeti.Manifold.Orientation in
private def interiorOrientation (o : TauCeti.Manifold.Orientation (𝓡∂ 3) M (Fin 3)) :
    TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ × ℝ) M₀ (Fin 3) :=
  o.pullback (interiorSubtype_local.contMDiff.of_le (by simp))
    (fun p ↦ (interiorSubtype_local p).isInvertible_mfderiv (by simp))
    (by simp [Module.finrank_prod])

private def cylinderOrientation (o : TauCeti.Manifold.Orientation (𝓡∂ 3) M (Fin 3)) :
    TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ × ℝ) (∂M × ℝ) (Fin 3) := by
  let _ := isManifold_boundary (n := 2) (k := ∞) M
  let e := cylinderModel.chartedSpaceCompDiffeomorph (∂M × ℝ)
  exact ((boundaryOrientation (n := 2) o).prod TauCeti.Manifold.Orientation.real).pullback
    (e.contMDiff.of_le (by simp)) (fun p ↦ (e.isLocalDiffeomorph p).isInvertible_mfderiv (by simp))
    (by simp [Module.finrank_prod])

open TauCeti.Manifold.Orientation in
private theorem exists_matching_orientation [Nonempty M₀]
    [ConnectedSpace ↥(ModelWithCorners.boundary (I := 𝓡∂ 3) M)]
    (o : TauCeti.Manifold.Orientation (𝓡∂ 3) M (Fin 3)) :
    ∃ o' : TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ × ℝ) (∂M × ℝ) (Fin 3),
      ∀ p ∈ (overlap c).source, IsOrientationPreservingAt o' (interiorOrientation o) (overlap c) p := by
  have hl (p : ∂M × ℝ) (hp : p ∈ (overlap c).source) :
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ (overlap c) p :=
    isLocalDiffeomorphAt_of_eqOn hp (fun _ _ ↦ rfl)
  have hs : IsPreconnected (overlap c).source := by
    have hsource : (overlap c).source = (univ : Set ∂M) ×ˢ Iio (0 : ℝ) := by
      ext q
      change q.2 < 0 ↔ q.1 ∈ univ ∧ q.2 < 0
      simp
    rw [hsource]
    exact isPreconnected_univ.prod (convex_Iio (0 : ℝ)).isPreconnected
  let p : ∂M × ℝ := (Classical.arbitrary _, -1)
  have hp : p ∈ (overlap c).source := show (-1 : ℝ) < 0 by norm_num
  have hprop (o' : TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ × ℝ) (∂M × ℝ) (Fin 3))
      (h : IsOrientationPreservingAt o' (interiorOrientation o) (overlap c) p) :
      ∀ q ∈ (overlap c).source, IsOrientationPreservingAt o' (interiorOrientation o) (overlap c) q :=
    fun q hq ↦ (hs.isOrientationPreservingAt_iff
      (fun r hr ↦ (hl r hr).contMDiffAt.of_le (by simp))
      (fun r hr ↦ (hl r hr).isInvertible_mfderiv (by simp)) o' (interiorOrientation o) hp hq).mp h
  rcases (hl p hp).isOrientationPreservingAt_or_isOrientationReversingAt (by simp)
    (cylinderOrientation o) (interiorOrientation o) with h | h
  · exact ⟨_, hprop _ h⟩
  · exact ⟨_, hprop _ ((isOrientationPreservingAt_neg_left _ _ _ _).mpr h)⟩

open TauCeti.Manifold.Orientation in
/-- The outward completion inherits an orientation from the original compact manifold. -/
def orientation [Nonempty M₀]
    [ConnectedSpace ↥(ModelWithCorners.boundary (I := 𝓡∂ 3) M)]
    (o : TauCeti.Manifold.Orientation (𝓡∂ 3) M (Fin 3)) :
    letI := chartedSpace c
    TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ × ℝ) (Space M) (Fin 3) := by
  let _ := chartedSpace c
  let _ : IsManifold 𝓘(ℝ, ℂ × ℝ) 1 (Space M) := (isManifold c).of_le (by simp)
  let o' := (exists_matching_orientation c o).choose
  have hpres := (exists_matching_orientation c o).choose_spec
  have hcy : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ (cylinder c) :=
    TauCeti.isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding
      (incl_open c) (incl_cover c) (deck c) true
  refine glue (I := 𝓘(ℝ, ℂ × ℝ)) (n := ∞)
    (includeInterior_isLocalDiffeomorph c) hcy isOpenEmbedding_includeInterior.injective
    (isOpenEmbedding_cylinder c).injective (range_includeInterior_union_cylinder c)
    (o₁ := interiorOrientation o) (o₂ := o') ?_
  intro x y h
  have hy : y ∈ (overlap c).source :=
    (cylinder_mem_range_includeInterior_iff c y).mp ⟨x, h⟩
  have hx : overlap c y = x :=
    isOpenEmbedding_includeInterior.injective ((overlap_agrees c hy).trans h.symm)
  subst x
  have ho : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (overlap c) y :=
    ((overlap c).contMDiffOn.mdifferentiableOn (by simp) _ hy).mdifferentiableAt
      ((overlap c).open_source.mem_nhds hy)
  have hagree : includeInterior ∘ overlap c =ᶠ[𝓝 y] cylinder c ∘ id := by
    filter_upwards [(overlap c).open_source.mem_nhds hy] with z hz
    exact overlap_agrees c hz
  have hmap := map_orientationAt_eq_of_comp_eventuallyEq (I := 𝓘(ℝ, ℂ × ℝ))
    (I' := 𝓘(ℝ, ℂ × ℝ)) (n := ∞) (ρ₁ := overlap c) (ρ₂ := id) (w := y)
    (oP := o') (o₁ := interiorOrientation o) (o₂ := o')
    (includeInterior_isLocalDiffeomorph c) hcy (hpres y hy)
    (isOrientationPreservingAt_id o' y) ho mdifferentiableAt_id hagree
  exact hmap

end Smooth

end

end ExoticS4.KnotBar.CompactBarCompletion
