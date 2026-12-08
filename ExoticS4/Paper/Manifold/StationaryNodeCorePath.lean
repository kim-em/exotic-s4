import ExoticS4.Paper.Manifold.OuterCableNodePlacement
import ExoticS4.Paper.Manifold.SeamFiveStationaryProduct

/-!
# The C-node connector from the cable strip to seam five

Interpolate the two radii in the actual 5|7 node at fixed torus phases.
The cable endpoint is the one read by the cap sector. At the stationary
endpoint the fibre radius is 2 plus the original cuff depth, and the seam-five
height tends to positive infinity as that depth tends to zero. At orbit radius
11/8 this is the height-zero collar with fibre radius 17/8 (X l.505–509, 537–539, 597–605).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.CableBar

open BarPantsCollar

private abbrev NodePoint := ↥slotFiveSevenChart.target
private abbrev FiberRadius := Ioo (5 / 4 : ℝ) (9 / 4)
private abbrev BaseRadius := Ioo (0 : ℝ) (1 / 4)

private theorem node_mem {x : ℂ × ℂ} (hx : x ∈ slotFiveSevenChart.target) :
    x ∈ (nodeAnnulus 2 : Set ℂ) ×ˢ (baseEndAnnulus 1 : Set ℂ) := by
  rwa [slotFiveSevenChart_target] at hx

private def fiberRadius (q : NodePoint) : FiberRadius :=
  ⟨‖q.val.1 - 2‖, (node_mem q.property).1⟩

private def baseRadius (q : NodePoint) : BaseRadius :=
  ⟨‖q.val.2 - 1‖, (node_mem q.property).2⟩

private def fiberDirection (q : NodePoint) : Circle :=
  PantsShear.circlePhase (q.val.1 - 2) (norm_pos_iff.mp
    (lt_trans (by norm_num : (0 : ℝ) < 5 / 4) (fiberRadius q).property.1))

private def baseDirection (q : NodePoint) : Circle :=
  PantsShear.circlePhase (q.val.2 - 1) (norm_pos_iff.mp (baseRadius q).property.1)

private def polar (c : ℂ) (r : ℝ) (u : Circle) : ℂ := c + (r : ℂ) * (u : ℂ)

private theorem polar_norm (c : ℂ) {r : ℝ} (hr : 0 ≤ r) (u : Circle) : ‖polar c r u - c‖ = r := by
  simp [polar, Real.norm_of_nonneg hr]

private theorem polar_original (c z : ℂ) (hz : z - c ≠ 0) :
    polar c ‖z - c‖ (PantsShear.circlePhase (z - c) hz) = z := by
  change c + (‖z - c‖ : ℂ) * ((z - c) / (‖z - c‖ : ℂ)) = z
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]
  ring

private def farRadius (s : cuffRegion fixedCuffBase) : FiberRadius :=
  ⟨2 + cuffDepth s, by constructor <;> linarith [(cuffDepth_bounds s).1, (cuffDepth_bounds s).2]⟩

private def farFiber (q : NodePoint) (s : cuffRegion fixedCuffBase) : ℂ := polar 2 (farRadius s) (fiberDirection q)

private theorem farFiber_radius (q : NodePoint) (s : cuffRegion fixedCuffBase) : ‖farFiber q s - 2‖ = 2 + cuffDepth s :=
  polar_norm 2 (by linarith [(cuffDepth_bounds s).1] : 0 ≤ 2 + cuffDepth s) _

private theorem farFiber_notMem (q : NodePoint) (s : cuffRegion fixedCuffBase) : farFiber q s ∉ punctures := by
  have hr := farFiber_radius q s
  simp only [punctures, mem_insert_iff, mem_singleton_iff]
  rintro (he | he | he) <;> norm_num [he] at hr <;> linarith [(cuffDepth_bounds s).1, (cuffDepth_bounds s).2]

private def farPants (q : NodePoint) (s : cuffRegion fixedCuffBase) : ↥PantsShear.pants :=
  ⟨seamFiveFiberInv (farFiber q s), seamFiveFiberInv_mem (farFiber_notMem q s) (by
    rw [farFiber_radius]; linarith [(cuffDepth_bounds s).1])⟩

/-- Send the inner radial edge toward the positive stationary end. At the
marked orbit radius 11/8 the resulting collar height is zero. -/
def outerCableStationaryHeight (s : cuffRegion fixedCuffBase) : ℝ := unitLogit (1 - 4 * cuffDepth s)

theorem outerCableStationaryHeight_marked (t : I) (v : Circle) :
    outerCableStationaryHeight (cNodeMarkedSection t v) = 0 := by
  simp only [outerCableStationaryHeight, cuffDepth, cNodeMarkedSection_orbit, cNodeOrbitLoop_radius, unitLogit]
  norm_num

/-- The actual seam-five parameter reached from a tapered cable point. -/
def outerCableSeamFiveParameter (s : cuffRegion fixedCuffBase) (h : Band) : Domain :=
  let q : NodePoint := ⟨outerCableNodeParam s h, (outerCableNode_overlap s h).1⟩
  (baseDirection q, farPants q s, outerCableStationaryHeight s)

/-- The ratio of the terminal base radius to the stationary cuff bound is
one minus four times the original cable depth. -/
theorem outerCableSeamFiveParameter_radius (s : cuffRegion fixedCuffBase) (h : Band) :
    let p := outerCableSeamFiveParameter s h
    baseSeamRadius p.2.1 p.2.2 = (1 / 64 : ℝ) * (1 - 4 * cuffDepth s) * pantsTaper p.2.1 := by
  have hσ : unitSigmoid (unitLogit (1 - 4 * cuffDepth s)) = 1 - 4 * cuffDepth s :=
    unitSigmoid_unitLogit (by linarith [(cuffDepth_bounds s).2]) (by linarith [(cuffDepth_bounds s).1])
  exact congrArg (fun z : ℝ ↦ (1 / 64 : ℝ) * z * pantsTaper (outerCableSeamFiveParameter s h).2.1) hσ

/-- The pants parameter in the terminal stationary collar shrinks with
the original cuff depth while its height runs outward. -/
theorem outerCableSeamFiveParameter_norm (s : cuffRegion fixedCuffBase) (h : Band) :
    ‖((outerCableSeamFiveParameter s h).2.1 : ℂ)‖ = cuffDepth s := by
  let q : NodePoint := ⟨outerCableNodeParam s h, (outerCableNode_overlap s h).1⟩
  have he : ‖2 - farFiber q s‖ = 2 + cuffDepth s := (norm_sub_rev _ _).trans (farFiber_radius q s)
  change ‖outerFiberInv (2 - farFiber q s)‖ = _
  rw [norm_outerFiberInv (by rw [he]; linarith [(cuffDepth_bounds s).1]), he]
  ring

/-- At the inner cap radius the physical seam-five endpoint runs out
the positive end of bar 45. -/
theorem outerCableStationaryHeight_tendsto_atTop {ι : Type*} {l : Filter ι}
    (s : ι → cuffRegion fixedCuffBase) (hd : Tendsto (fun i ↦ cuffDepth (s i)) l (𝓝 0)) :
    Tendsto (fun i ↦ outerCableStationaryHeight (s i)) l atTop := by
  rw [tendsto_atTop]
  intro R
  filter_upwards [hd.eventually_lt_const (show 0 < (1 - unitSigmoid R) / 4 by
    linarith [unitSigmoid_lt_one R])] with i hi
  apply unitSigmoid_strictMono.le_iff_le.mp
  rw [outerCableStationaryHeight, unitSigmoid_unitLogit (by linarith [(cuffDepth_bounds (s i)).2])
    (by linarith [(cuffDepth_bounds (s i)).1])]
  linarith

/-- At the marked meridian the stationary fibre radius is exactly 17/8,
and the terminal collar height is zero. -/
theorem outerCableSeamFiveParameter_marked (t : I) (v : Circle) (h : Band) :
    let p := outerCableSeamFiveParameter (cNodeMarkedSection t v) h
    ‖(seamFiveCoord p).1 - 2‖ = 17 / 8 ∧ p.2.2 = 0 := by
  let s := cNodeMarkedSection t v
  let q : NodePoint := ⟨outerCableNodeParam s h, (outerCableNode_overlap s h).1⟩
  refine ⟨?_, outerCableStationaryHeight_marked t v⟩
  change ‖seamFiveFiberMap (seamFiveFiberInv (farFiber q s)) - 2‖ = _
  rw [seamFiveFiberMap_inv (by rw [farFiber_radius]; linarith [(cuffDepth_bounds s).1]), farFiber_radius]
  norm_num [s, cuffDepth, cNodeMarkedSection_orbit, cNodeOrbitLoop_radius]

/-- A native seam-five family with height tending to positive infinity
leaves the actual compact bar core and has no limit in the rounded bar. -/
theorem seamFiveNativeBar_escape_of_height {ι : Type*} {l : Filter ι} [NeBot l]
    (p : ι → Domain) (a b : ℤ) (ht : Tendsto (fun i ↦ (p i).2.2) l atTop) :
    let q := fun i ↦ BarPantsCollar.collar ProductBar.roundedProductBarPiece 1 a b (p i)
    (∀ᶠ i in l, (q i).2 ∉ ProductBar.roundedProductBarPiece.space.core) ∧
      ∀ y, ¬ Tendsto q l (𝓝 y) := by
  let H := ProductBar.roundedProductBarPiece
  let q := fun i ↦ BarPantsCollar.collar H 1 a b (p i)
  constructor
  · filter_upwards [(tendsto_atTop.mp ht) 2] with i hi
    intro hm
    exact Set.disjoint_left.mp H.space.core_disjoint_tail hm
      ⟨((H.space.boundary.pantsChart 1).symm (p i).2.1, (p i).2.2), by change 1 < (p i).2.2; linarith, rfl⟩
  · intro y hy
    have hπ : Tendsto (fun i ↦ (q i).2) l (𝓝 y.2) := continuous_snd.continuousAt.tendsto.comp hy
    have hr (R : ℝ) : y.2 ∈ H.space.collar '' {z | R ≤ z.2} := by
      apply (ProductBar.roundedEnd_isClosed_ray R).mem_of_tendsto hπ
      filter_upwards [tendsto_atTop.mp ht R] with i hi
      exact ⟨((H.space.boundary.pantsChart 1).symm (p i).2.1, (p i).2.2), hi, rfl⟩
    obtain ⟨z, _, hzy⟩ := hr 0
    obtain ⟨w, hw, hwy⟩ := hr (z.2 + 1)
    have he := H.space.collar.injOn (H.space.collar_source.symm ▸ mem_univ z)
      (H.space.collar_source.symm ▸ mem_univ w) (hzy.trans hwy.symm)
    change z.2 + 1 ≤ w.2 at hw
    linarith [congrArg Prod.snd he]

/-- At the inner cap radius the physical endpoint eventually leaves the
compact rounded bar core and has no limit anywhere in that native bar. -/
theorem outerCableSeamFiveParameter_bar_escape {ι : Type*} {l : Filter ι} [NeBot l]
    (s : ι → cuffRegion fixedCuffBase) (h : ι → Band) (a b : ℤ)
    (hd : Tendsto (fun i ↦ cuffDepth (s i)) l (𝓝 0)) :
    let q := fun i ↦ BarPantsCollar.collar ProductBar.roundedProductBarPiece 1 a b
      (outerCableSeamFiveParameter (s i) (h i))
    (∀ᶠ i in l, (q i).2 ∉ ProductBar.roundedProductBarPiece.space.core) ∧
      ∀ y, ¬ Tendsto q l (𝓝 y) :=
  seamFiveNativeBar_escape_of_height _ a b (outerCableStationaryHeight_tendsto_atTop s hd)

private def farBaseRadius (q : NodePoint) (s : cuffRegion fixedCuffBase) (level : ℝ) : BaseRadius :=
  SeamFiveStationary.collarRadius (baseDirection q, farPants q s, level)

private def interpolate {lo hi : ℝ} (a b : Ioo lo hi) (t : I) : Ioo lo hi :=
  ⟨AffineMap.lineMap (a : ℝ) b (t : ℝ), (convex_Ioo lo hi).lineMap_mem a.property b.property t.property⟩

private def radialPoint (q : NodePoint) (s : cuffRegion fixedCuffBase) (level : ℝ) (t : I) : ℂ × ℂ :=
  (polar 2 (interpolate (fiberRadius q) (farRadius s) t) (fiberDirection q),
    polar 1 (interpolate (baseRadius q) (farBaseRadius q s level) t) (baseDirection q))

private theorem radialPoint_continuous (q : NodePoint) (s : cuffRegion fixedCuffBase) (level : ℝ) :
    Continuous (radialPoint q s level) := by
  have hpolar (c : ℂ) (a b : ℝ) (u : Circle) :
      Continuous (fun t : I ↦ polar c (AffineMap.lineMap a b (t : ℝ)) u) := by
    simp only [polar, AffineMap.lineMap_apply_ring]
    fun_prop
  exact (hpolar 2 _ _ _).prodMk (hpolar 1 _ _ _)

private theorem radialPoint_mem (q : NodePoint) (s : cuffRegion fixedCuffBase) (level : ℝ) (t : I) :
    radialPoint q s level t ∈ slotFiveSevenChart.target := by
  rw [slotFiveSevenChart_target]
  change (5 / 4 < ‖polar 2 _ _ - 2‖ ∧ ‖polar 2 _ _ - 2‖ < 9 / 4) ∧
    0 < ‖polar 1 _ _ - 1‖ ∧ ‖polar 1 _ _ - 1‖ < 1 / 4
  let r := interpolate (fiberRadius q) (farRadius s) t
  let b := interpolate (baseRadius q) (farBaseRadius q s level) t
  rw [polar_norm 2 (by linarith [r.property.1] : 0 ≤ r.val), polar_norm 1 b.property.1.le]
  exact ⟨r.property, b.property⟩

private theorem radialPoint_zero (q : NodePoint) (s : cuffRegion fixedCuffBase) (level : ℝ) :
    radialPoint q s level 0 = q.val := by
  simp only [radialPoint, interpolate, Set.Icc.coe_zero, AffineMap.lineMap_apply_zero]
  exact Prod.ext (polar_original _ _ _) (polar_original _ _ _)

private theorem radialPoint_one (q : NodePoint) (s : cuffRegion fixedCuffBase) (level : ℝ) :
    radialPoint q s level 1 = seamFiveCoord (baseDirection q, farPants q s, level) := by
  simp only [radialPoint, interpolate, Set.Icc.coe_one, AffineMap.lineMap_apply_one]
  refine Prod.ext ?_ rfl
  change farFiber q s = seamFiveFiberMap (seamFiveFiberInv (farFiber q s))
  exact (seamFiveFiberMap_inv (by rw [farFiber_radius]; linarith [(cuffDepth_bounds s).1])).symm

private theorem radialPoint_stationary (q : NodePoint) (s : cuffRegion fixedCuffBase) (level : ℝ) :
    radialPoint q s level 1 ∈ seamFiveRegion := by
  rw [radialPoint_one]
  have hm := seamFiveCoord_mem (baseDirection q, farPants q s, level)
  have ht := seamFiveImage_subset_target hm
  rw [seamFiveChart_target] at ht
  exact ⟨ht.1.2, ht.2⟩

/-- The explicit fixed-phase connector through the core from the positive
cable overlap to a point of the actual seam-five collar. -/
def outerCableCoreConnector (s : cuffRegion fixedCuffBase) (h : Band) :
    Path (taperedRightCollar (s.val, h)) (seamFiveCollar (outerCableSeamFiveParameter s h)) := by
  let q : NodePoint := ⟨outerCableNodeParam s h, (outerCableNode_overlap s h).1⟩
  let level := outerCableStationaryHeight s
  let a := radialPoint q s level
  refine ⟨⟨fun t ↦ slotFiveSevenChart.symm (a t),
    slotFiveSevenChart.continuousOn_symm.comp_continuous (radialPoint_continuous q s level)
      (radialPoint_mem q s level)⟩, ?_, ?_⟩
  · exact (congrArg slotFiveSevenChart.symm (radialPoint_zero q s level)).trans (outerCableNode_overlap s h).2
  · have hm := radialPoint_mem q s level 1
    rw [slotFiveSevenChart_target] at hm
    change slotFiveSevenChart.symm (radialPoint q s level 1) = _
    rw [slotFiveSevenChart_symm_outer hm.1 (radialPoint_stationary q s level), radialPoint_one]
    exact congrArg seamFiveChart.symm (seamFiveParam_apply (outerCableSeamFiveParameter s h)).symm

/-- Every point of the connector is in the actual node, and its two
centred circle phases are constant. -/
theorem outerCableCoreConnector_phases (s : cuffRegion fixedCuffBase) (h : Band) (t : I) :
    let y := outerCableCoreConnector s h t
    let x := taperedRightCollar (s.val, h)
    y ∈ slotFiveSevenChart.source ∧
      (PantsShear.phase ((slotFiveSevenChart y).1 - 2), PantsShear.phase ((slotFiveSevenChart y).2 - 1)) =
      (PantsShear.phase ((slotFiveSevenChart x).1 - 2), PantsShear.phase ((slotFiveSevenChart x).2 - 1)) := by
  let q : NodePoint := ⟨outerCableNodeParam s h, (outerCableNode_overlap s h).1⟩
  let level := outerCableStationaryHeight s
  change slotFiveSevenChart.symm (radialPoint q s level t) ∈ _ ∧ _
  refine ⟨slotFiveSevenChart.map_target (radialPoint_mem q s level t), ?_⟩
  have hc := (outerCableNode_overlap s h).2
  change (PantsShear.phase ((slotFiveSevenChart (slotFiveSevenChart.symm (radialPoint q s level t))).1 - 2),
    PantsShear.phase ((slotFiveSevenChart (slotFiveSevenChart.symm (radialPoint q s level t))).2 - 1)) = _
  rw [slotFiveSevenChart.right_inv (radialPoint_mem q s level t), ← hc, slotFiveSevenChart.right_inv q.property]
  let r := interpolate (fiberRadius q) (farRadius s) t
  let b := interpolate (baseRadius q) (farBaseRadius q s level) t
  change (PantsShear.phase (2 + (r.val : ℂ) * (fiberDirection q : ℂ) - 2),
    PantsShear.phase (1 + (b.val : ℂ) * (baseDirection q : ℂ) - 1)) = _
  rw [add_sub_cancel_left, add_sub_cancel_left, PantsShear.phase_pos_mul (by linarith [r.property.1] : 0 < r.val),
    PantsShear.phase_pos_mul b.property.1]
  rfl

/-- The centred base radius along the connector is the linear interpolation
of the native cable radius and the actual seam-five taper radius. -/
theorem outerCableCoreConnector_baseRadius (s : cuffRegion fixedCuffBase) (h : Band) (t : I) :
    let p := outerCableSeamFiveParameter s h
    ‖(slotFiveSevenChart (outerCableCoreConnector s h t)).2 - 1‖ =
      AffineMap.lineMap ‖(outerCableNodeParam s h).2 - 1‖ (baseSeamRadius p.2.1 p.2.2) (t : ℝ) := by
  let q : NodePoint := ⟨outerCableNodeParam s h, (outerCableNode_overlap s h).1⟩
  let level := outerCableStationaryHeight s
  change ‖(slotFiveSevenChart (slotFiveSevenChart.symm (radialPoint q s level t))).2 - 1‖ = _
  rw [slotFiveSevenChart.right_inv (radialPoint_mem q s level t)]
  exact polar_norm 1 (interpolate (baseRadius q) (farBaseRadius q s level) t).property.1.le _

/-- The centred fibre radius of the node path interpolates between the
actual cable fibre and the stationary radius two plus cuff depth. -/
theorem outerCableCoreConnector_fiberRadius (s : cuffRegion fixedCuffBase) (h : Band) (t : I) :
    ‖(slotFiveSevenChart (outerCableCoreConnector s h t)).1 - 2‖ =
      AffineMap.lineMap ‖(outerCableNodeParam s h).1 - 2‖ (2 + cuffDepth s) (t : ℝ) := by
  let q : NodePoint := ⟨outerCableNodeParam s h, (outerCableNode_overlap s h).1⟩
  let level := outerCableStationaryHeight s
  change ‖(slotFiveSevenChart (slotFiveSevenChart.symm (radialPoint q s level t))).1 - 2‖ = _
  rw [slotFiveSevenChart.right_inv (radialPoint_mem q s level t)]
  let r := interpolate (fiberRadius q) (farRadius s) t
  exact polar_norm 2 (by linarith [r.property.1] : 0 ≤ r.val) _

end ExoticS4.KnotBar.CableBar

namespace ExoticS4.KnotBar.FourBarAttachment

open CableBar ProductBar BarAttachment BarPantsCollar

variable (H₁₂ H₀₃ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ)
local notation "j" => coreMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "T" => threeBarMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "A" => CableHandleAttachment.handlesMap H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅ taperedEndCollars
local notation "C₂" => barFortyFiveBasedCover H₁₂ a₁₂ b₁₂ a₄₅ b₄₅
local notation "ov" => barOverlapImage H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃

/-- The connector between the terminal overlap of polygon-0 strip 9 and
the entering overlap of strip 7, in the actual four-bar space. -/
def polygonZeroNodeConnector (s : cuffRegion fixedCuffBase) (h : Band) :
    Path (j (taperedRightCollar (s.val, h))) (j (seamFiveCollar (outerCableSeamFiveParameter s h))) :=
  (outerCableCoreConnector s h).map (j).continuous

/-- The two endpoints belong to the indicated (distinct) bar overlaps, and
the intervening path lies entirely in the original core. -/
theorem polygonZeroNodeConnector_placement (s : cuffRegion fixedCuffBase) (h : Band) :
    j (taperedRightCollar (s.val, h)) ∈ ov (s.val, h) (stripBar 9) (stripSides 9 true).2 ∧
    j (seamFiveCollar (outerCableSeamFiveParameter s h)) ∈ ov (s.val, h) (stripBar 7) (stripSides 7 false).1 ∧
    ∀ t, polygonZeroNodeConnector H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ s h t ∈ range j := by
  let C₃ := cableBasedCover H₁₂ a₁₂ b₁₂ a₄₅ b₄₅ (s.val, h)
  let d := outerCableSeamFiveParameter s h
  refine ⟨?_, ?_, fun t ↦ mem_range_self (outerCableCoreConnector s h t)⟩
  · have hr := C₃.point_mem 1
    refine ⟨⟨_, hr⟩, congrArg T ?_⟩
    exact (OpenGlue.inl_eq_inr (C₃.overlaps.region_subset_source 1 hr)).symm
  · let u := BarAttachment.coreMap barTwelveSeamPair H₁₂ a₁₂ b₁₂ (seamFiveCollar d)
    have hr : u ∈ (C₂).overlaps.regions 1 := ⟨d, rfl⟩
    refine ⟨⟨u, hr⟩, congrArg ((T).comp A) ?_⟩
    exact (OpenGlue.inl_eq_inr ((C₂).overlaps.region_subset_source 1 hr)).symm

open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen

local notation "cyl" => cylinderMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "native" => straightCablePassage H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "connector" => polygonZeroNodeConnector H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃

private theorem connector_start (p : Section × Band) :
    cyl (rightEnd p) = j (taperedRightCollar p) := by
  let B := CableHandleAttachment.cableMap H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅ taperedEndCollars
  have hi := DFunLike.congr_fun (CableHandleAttachment.cableMap_comp_core H₁₂ roundedProductBarPiece
    a₁₂ b₁₂ a₄₅ b₄₅ taperedEndCollars) (taperedRightCollar p)
  calc
    _ = T (B (CableBar.cylinderMap taperedEndCollars (rightEnd p))) := by
      simp only [B, CableHandleAttachment.cableMap, CableBar.cylinderMap, ContinuousMap.coe_mk,
        OpenGlue.lift_inr]
      rfl
    _ = T (B (CableBar.coreMap taperedEndCollars (taperedRightCollar p))) :=
      congrArg (fun y ↦ T (B y)) (core_right_eq_cylinder taperedEndCollars p).symm
    _ = _ := congrArg T hi

/-- The actual straight cable traversal followed by the stationary node
connector. Its endpoint is in the entering overlap of strip 7. -/
def polygonZeroCableToSeamFive (s : cuffRegion fixedCuffBase) (h : Band) :
    Path (cyl (leftEnd (s.val, h))) (j (seamFiveCollar (outerCableSeamFiveParameter s h))) :=
  (native (s.val, h)).trans
    ((connector s h).cast (connector_start H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ (s.val, h)) rfl)

/-- With core basing tails the explicit path from the incoming cable
overlap to seam five realizes the positive bar-67 letter of polygon 0. -/
theorem polygonZeroCableToSeamFive_reading (s : cuffRegion fixedCuffBase) (h : Band)
    (h₁₂ : a₁₂ 1 + b₁₂ 1 = 0) (h₄₅ : a₄₅ 1 + b₄₅ 1 = 1) (h₀₃ : a₀₃ 1 + b₀₃ 1 = 0)
    (α : Path (j oBase) (cyl (leftEnd (s.val, h))))
    (β : Path (j oBase) (j (seamFiveCollar (outerCableSeamFiveParameter s h))))
    (hα : ∀ t, α t ∈ range j) (hβ : ∀ t, β t ∈ range j) :
    let γ := polygonZeroCableToSeamFive H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ s h
    toLoop (Path.Homotopic.Quotient.mk α ▷ Path.Homotopic.Quotient.mk γ ▷
      (Path.Homotopic.Quotient.mk β).symm) =
        paperStableLetter H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ (s.val, h) .b67 := by
  have hp := (straightAcross_passagePlacement H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ (s.val, h)).1
  let η := (connector s h).cast (connector_start H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ (s.val, h)) rfl
  have hc : ∀ t, η t ∈ range j :=
    (polygonZeroNodeConnector_placement H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ s h).2.2
  have hh := PassagePlacement.read_trans_core _ _ _ _ _ _ _ _ (s.val, h) h₁₂ h₄₅ h₀₃ hp η hc α β hα hβ
  have hw : (PolygonPassage.strip 9 true).word = FreeGroup.of Pi1.Bar.b67 := rfl
  simpa only [polygonZeroCableToSeamFive, polygonPassageValue, hw, FreeGroup.lift_apply_of] using hh

end ExoticS4.KnotBar.FourBarAttachment
