import ExoticS4.Paper.Manifold.OuterCableCapCoordinates
import ExoticS4.Paper.Manifold.CableTaperHausdorff

/-!
# A tapered cap sector on the outer cable cuff

The positive normal quarter-turn in polygon 0 runs from seam 6 to seam 7.
The angular margin beyond either endpoint shrinks towards the inner cap
radius, where neither original attaching collar has a limit in the core
(X l.597–605, 619–623, 658–669, 692–711).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped unitInterval Real

namespace ExoticS4.KnotBar
namespace CableBar

/-- The two crossing levels approach the inner edges of the bar's attaching
bands at the outer orbit end. The marked radius 11/8 has crossing level 1. -/
def outerCrossingBand (s : cuffRegion fixedCuffBase) : Band :=
  ⟨1 / 2 + 4 * cuffDepth s, by constructor <;> linarith [(cuffDepth_bounds s).1, (cuffDepth_bounds s).2]⟩

@[fun_prop] private theorem continuous_outerCrossingBand :
    Continuous (fun s : cuffRegion fixedCuffBase ↦ (outerCrossingBand s : ℝ)) :=
  continuous_const.add (continuous_const.mul continuous_cuffDepth)

theorem outerCrossingBand_marked {s : cuffRegion fixedCuffBase}
    (hs : ‖sectionOrbit s.val.val - 1‖ = 11 / 8) : outerCrossingBand s = unitSectorBand := by
  apply Subtype.ext
  norm_num [outerCrossingBand, cuffDepth, unitSectorBand, hs]

/-- The sector extends past both endpoints of the normalized quarter turn.
Its extra angular width decreases to zero as the orbit reaches the end. -/
def outerSectorWindow : TopologicalSpace.Opens OuterSectorDomain :=
  ⟨{q | |(q.2 : ℝ)| < 1 + cuffDepth q.1},
    isOpen_lt ((continuous_subtypeVal.comp continuous_snd).abs)
      (continuous_const.add (continuous_cuffDepth.comp continuous_fst))⟩

private theorem outerSectorWindow_bound (p : outerSectorWindow) :
    |(outerCrossingBand p.val.1 : ℝ) * (p.val.2 : ℝ)| ≤ 1 / 2 + 11 / 2 * cuffDepth p.val.1 := by
  let d := cuffDepth p.val.1
  obtain ⟨hd, hd'⟩ := cuffDepth_bounds p.val.1
  have hy : |(p.val.2 : ℝ)| < 1 + d := p.property
  rw [abs_mul, abs_of_pos (lt_trans (by norm_num) (outerCrossingBand p.val.1).property.1)]
  change (1 / 2 + 4 * d) * _ ≤ 1 / 2 + 11 / 2 * d
  calc
    _ ≤ (1 / 2 + 4 * d) * (1 + d) := mul_le_mul_of_nonneg_left hy.le (by dsimp [d]; positivity)
    _ ≤ _ := by dsimp only [d]; nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd'.le)]

/-- Native height of a point with normalized angular coordinate in the sector. -/
def outerSectorHeight (p : outerSectorWindow) : Height :=
  ⟨(outerCrossingBand p.val.1 : ℝ) * (p.val.2 : ℝ), by
    apply abs_lt.mp
    linarith [outerSectorWindow_bound p, (cuffDepth_bounds p.val.1).2]⟩

/-- In particular, as the orbit radius tends to 3/2, a core-visible sector
point must approach height 1/2 or −1/2. -/
theorem outerSectorHeight_bound (p : outerSectorWindow) :
    |(outerSectorHeight p : ℝ)| ≤ 1 / 2 + 11 / 2 * cuffDepth p.val.1 :=
  outerSectorWindow_bound p

/-- A family in the tapered sector tending to the inner cap radius cannot
converge in the native cable cylinder. -/
theorem outerSector_no_cylinder_limit {ι : Type*} (l : Filter ι) [NeBot l] (p : ι → outerSectorWindow)
    (hd : Tendsto (fun i ↦ cuffDepth (p i).val.1) l (𝓝 0)) (x : Cylinder) :
    ¬ Tendsto (fun i ↦ ((p i).val.1.val, outerSectorHeight (p i))) l (𝓝 x) := by
  intro hx
  have hc : Continuous (fun q : Cylinder ↦ 3 / 2 - ‖sectionOrbit q.1.val - 1‖) :=
    continuous_const.sub (((continuous_sectionOrbit.comp
      (continuous_subtypeVal.comp continuous_fst)).sub continuous_const).norm)
  have he : 3 / 2 - ‖sectionOrbit x.1.val - 1‖ = 0 := tendsto_nhds_unique (hc.continuousAt.tendsto.comp hx) hd
  have hr := x.1.property.1
  change ‖sectionOrbit x.1.val - 1‖ < 3 / 2 at hr
  linarith

/-- When such a family lies in either end overlap, its band heights tend
to 1/2. Neither of the two attaching maps then has a limit in the core. -/
theorem outerSector_no_core_limit {ι : Type*} (l : Filter ι) [NeBot l] (p : ι → outerSectorWindow)
    (h : ι → Band) (hh : ∀ i, (h i : ℝ) = |(outerSectorHeight (p i) : ℝ)|)
    (hd : Tendsto (fun i ↦ cuffDepth (p i).val.1) l (𝓝 0)) (x : OSpace) :
    (¬ Tendsto (fun i ↦ taperedEndCollars.left ((p i).val.1.val, h i)) l (𝓝 x)) ∧
      ¬ Tendsto (fun i ↦ taperedRightCollar ((p i).val.1.val, h i)) l (𝓝 x) := by
  have hu : Tendsto (fun i ↦ 1 / 2 + 11 / 2 * cuffDepth (p i).val.1) l (𝓝 (1 / 2)) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := (1 / 2 : ℝ))).add ((tendsto_const_nhds (x := (11 / 2 : ℝ))).mul hd)
  have ht : Tendsto (fun i ↦ (h i : ℝ)) l (𝓝 (1 / 2)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun i ↦ (h i).property.1.le)
      (fun i ↦ hh i ▸ outerSectorHeight_bound (p i))
  constructor
  · intro hx
    apply taperedLeft_height_ne_half (x, 1 / 2) _ rfl
    exact mem_closure_of_tendsto (hx.prodMk_nhds ht) (.of_forall fun i ↦ ⟨(_, h i), rfl⟩)
  · intro hx
    apply taperedRight_height_ne_half (x, 1 / 2) _ rfl
    exact mem_closure_of_tendsto (hx.prodMk_nhds ht) (.of_forall fun i ↦ ⟨(_, h i), rfl⟩)

/-- A cap family approaches its inner annular circle precisely when its
cuff depth tends to zero. -/
theorem outerSector_depth_tendsto_iff {ι : Type*} (l : Filter ι) (p : ι → outerSectorWindow) :
    Tendsto (fun i ↦ cuffDepth (p i).val.1) l (𝓝 0) ↔
      Tendsto (fun i ↦ ‖((outerSectorCapParam (p i).val).2 : ℂ)‖) l (𝓝 (1 / 2)) := by
  simp only [outerSectorCapParam_radius]
  constructor
  · intro h
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := (1 / 2 : ℝ))).add ((tendsto_const_nhds (x := (2 : ℝ))).mul h)
  · intro h
    have hh := (h.sub_const (1 / 2)).div_const 2
    simpa only [add_sub_cancel_left, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      sub_self, zero_div] using hh

/-- At the C-overlap end the disk angle tends to the terminal quarter ray.
This is the ray shared with the next polygon sector. -/
theorem outerSector_right_angle_limit {ι : Type*} (l : Filter ι) (p : ι → outerSectorWindow)
    (hh : ∀ i, 1 / 2 < (outerSectorHeight (p i) : ℝ))
    (hd : Tendsto (fun i ↦ cuffDepth (p i).val.1) l (𝓝 0)) :
    Tendsto (fun i ↦ Complex.arg ((outerSectorCapParam (p i).val).2 : ℂ)) l (𝓝 (π / 4)) := by
  have affine (k : ℝ) : Tendsto (fun i ↦ 1 / 2 + k * cuffDepth (p i).val.1) l (𝓝 (1 / 2)) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := (1 / 2 : ℝ))).add ((tendsto_const_nhds (x := k)).mul hd)
  have ht : Tendsto (fun i ↦ (outerSectorHeight (p i) : ℝ)) l (𝓝 (1 / 2)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (affine _) (fun i ↦ (hh i).le)
      (fun i ↦ (le_abs_self _).trans (outerSectorHeight_bound (p i)))
  have hb : Tendsto (fun i ↦ (outerCrossingBand (p i).val.1 : ℝ)) l (𝓝 (1 / 2)) := affine 4
  have hy : Tendsto (fun i ↦ ((p i).val.2 : ℝ)) l (𝓝 1) := by
    convert ht.div hb (by norm_num) using 1
    · funext i
      exact (mul_div_cancel_left₀ _ (by linarith [(outerCrossingBand (p i).val.1).property.1])).symm
    · norm_num
  simpa only [outerSectorCapParam_arg, mul_one] using (tendsto_const_nhds (x := π / 4)).mul hy

private def scaleCylinderHeight :
    (cuffRegion fixedCuffBase × ℝ) ≃ₜ (cuffRegion fixedCuffBase × ℝ) where
  toFun p := (p.1, (outerCrossingBand p.1 : ℝ) * p.2)
  invFun p := (p.1, p.2 / (outerCrossingBand p.1 : ℝ))
  left_inv p := Prod.ext rfl (mul_div_cancel_left₀ _ (by linarith [(outerCrossingBand p.1).property.1]))
  right_inv p := Prod.ext rfl (mul_div_cancel₀ _ (by linarith [(outerCrossingBand p.1).property.1]))
  continuous_toFun := continuous_fst.prodMk ((continuous_outerCrossingBand.comp continuous_fst).mul continuous_snd)
  continuous_invFun := continuous_fst.prodMk (continuous_snd.div
    (continuous_outerCrossingBand.comp continuous_fst) (fun p ↦ by linarith [(outerCrossingBand p.1).property.1]))

private theorem outerSectorNative_open :
    IsOpenEmbedding (fun p : outerSectorWindow ↦ (p.val.1, outerSectorHeight p)) := by
  let incl : OuterSectorDomain → cuffRegion fixedCuffBase × ℝ := fun q ↦ (q.1, q.2.val)
  have hi : IsOpenEmbedding incl := IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal
  exact hi.of_comp _ (scaleCylinderHeight.isOpenEmbedding.comp (hi.comp outerSectorWindow.isOpen.isOpenEmbedding_subtypeVal))

private def quarterWindow (s : cuffRegion fixedCuffBase) (t : I) : outerSectorWindow :=
  ⟨(s, (straightAcross (s.val, unitSectorBand) t).2), by
    change |(2 * (t : ℝ) - 1) * 1| < 1 + cuffDepth s
    rw [abs_lt]
    constructor <;> linarith [(cuffDepth_bounds s).1, t.property.1, t.property.2]⟩

private theorem quarterWindow_height (s : cuffRegion fixedCuffBase) (t : I) :
    outerSectorHeight (quarterWindow s t) = (straightAcross (s.val, outerCrossingBand s) t).2 := by
  apply Subtype.ext
  change (outerCrossingBand s : ℝ) * ((2 * (t : ℝ) - 1) * 1) = (2 * (t : ℝ) - 1) * (outerCrossingBand s : ℝ)
  ring

private instance : Nonempty ↥outerSectorWindow := ⟨quarterWindow (cNodeMarkedSection 0 1) 0⟩

end CableBar

namespace FourBarAttachment

open CableBar

variable (H₁₂ H₀₃ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ)
local notation "Y" => Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "cyl" => cylinderMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃

/-- The tapered sector of the outer cable cuff in the actual four-bar space. -/
def outerCableExteriorParam (p : outerSectorWindow) : Y := cyl (p.val.1.val, outerSectorHeight p)

local notation "extParam" => outerCableExteriorParam H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃

theorem outerCableExteriorParam_open : IsOpenEmbedding extParam := by
  have hc : IsOpenEmbedding cyl := OpenGlue.isOpenEmbedding_inl.comp OpenGlue.isOpenEmbedding_inr
  exact (hc.comp ((cuffRegion fixedCuffBase).isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id)).comp
    outerSectorNative_open

private theorem windowCap_open : IsOpenEmbedding (fun p : outerSectorWindow ↦ outerSectorCapParam p.val) :=
  outerSectorCapParam_open.comp outerSectorWindow.isOpen.isOpenEmbedding_subtypeVal

/-- The C-facing sector of polygon 0 in the four-bar space. Its angular
margin past the crossing shrinks at the radial end of the actual cable cuff. -/
def outerCableSectorChart : OpenPartialHomeomorph Y PolygonCap.Cap :=
  ((outerCableExteriorParam_open H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃).toOpenPartialHomeomorph extParam).symm.trans
    (windowCap_open.toOpenPartialHomeomorph _)

local notation "chart" => outerCableSectorChart H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃

/-- The source consists precisely of the embedded native sector points. -/
theorem outerCableSectorChart_source : (chart).source = range extParam := by
  simp [outerCableSectorChart,
    IsOpenEmbedding.toOpenPartialHomeomorph_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]

/-- In the actual cylinder, the cuff radii are 5/4 to 3/2 and the
permitted native heights have absolute value below `(1/2+4δ)(1+δ)`. -/
theorem outerCableSectorChart_source_eq_cuff :
    (chart).source = cyl '' {q : Cylinder | let d := 3 / 2 - ‖sectionOrbit q.1.val - 1‖
      0 < d ∧ d < 1 / 4 ∧ |(q.2 : ℝ)| < (1 / 2 + 4 * d) * (1 + d)} := by
  rw [outerCableSectorChart_source]
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨(p.val.1.val, outerSectorHeight p), ⟨(cuffDepth_bounds _).1, (cuffDepth_bounds _).2, ?_⟩, rfl⟩
    change |(outerCrossingBand p.val.1 : ℝ) * (p.val.2 : ℝ)| < (outerCrossingBand p.val.1 : ℝ) * _
    have hb : 0 < (outerCrossingBand p.val.1 : ℝ) := lt_trans (by norm_num) (outerCrossingBand _).property.1
    rw [abs_mul, abs_of_pos hb]
    exact mul_lt_mul_of_pos_left p.property hb
  · rintro ⟨⟨s, h⟩, ⟨hd, hd', hh⟩, rfl⟩
    let d := 3 / 2 - ‖sectionOrbit s.val - 1‖
    change 0 < d at hd
    change d < 1 / 4 at hd'
    let s' : cuffRegion fixedCuffBase := ⟨s, by
      change 5 / 4 < ‖sectionOrbit s.val - 1‖ ∧ ‖sectionOrbit s.val - 1‖ < 3 / 2
      dsimp [d] at hd hd'
      constructor <;> linarith⟩
    let b := (outerCrossingBand s' : ℝ)
    have hb : 0 < b := lt_trans (by norm_num) (outerCrossingBand s').property.1
    have hy : |(h : ℝ) / b| < 1 + d := by
      rw [abs_div, abs_of_pos hb, div_lt_iff₀ hb, mul_comm]
      exact hh
    let y : Height := ⟨(h : ℝ) / b, abs_lt.mp (hy.trans (by linarith))⟩
    let p : outerSectorWindow := ⟨(s', y), hy⟩
    refine ⟨p, congrArg cyl (Prod.ext rfl (Subtype.ext ?_))⟩
    exact mul_div_cancel₀ _ hb.ne'

/-- The target is the part of the parametrized annulus with
`|y| < 1 + δ`, where `π y / 4` is the disk angle and `δ` is the cuff depth. -/
theorem outerCableSectorChart_target : (chart).target = outerSectorCapParam '' outerSectorWindow := by
  have ht : (chart).target = range (fun p : outerSectorWindow ↦ outerSectorCapParam p.val) := by
    simp [outerCableSectorChart, IsOpenEmbedding.toOpenPartialHomeomorph_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target]
  rw [ht]
  ext z
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.val, p.property, hp⟩, fun ⟨p, hp, he⟩ ↦ ⟨⟨p, hp⟩, he⟩⟩

/-- In cap coordinates the angular margin of the sector is positive at
every attaching radius, and tends to zero at the inner annular circle. -/
theorem outerCableSectorChart_target_eq :
    (chart).target = {z | z ∈ PolygonCap.annulus ∧ 0 < (z.2 : ℂ).re ∧
      |Complex.arg (z.2 : ℂ)| < π / 4 * (1 + (‖(z.2 : ℂ)‖ - 1 / 2) / 2)} := by
  rw [outerCableSectorChart_target]
  ext z
  have hk : 0 < π / 4 := by positivity
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hm := (Set.ext_iff.mp outerSectorCapParam_range _).mp (mem_range_self p)
    refine ⟨hm.1, hm.2, ?_⟩
    rw [outerSectorCapParam_arg, outerSectorCapParam_radius, abs_mul, abs_of_pos hk]
    apply mul_lt_mul_of_pos_left _ hk
    change |(p.2 : ℝ)| < 1 + cuffDepth p.1 at hp
    simpa only [add_sub_cancel_left, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hp
  · rintro ⟨hm, hre, ha⟩
    obtain ⟨p, rfl⟩ := (Set.ext_iff.mp outerSectorCapParam_range _).mpr ⟨hm, hre⟩
    rw [outerSectorCapParam_arg, outerSectorCapParam_radius, abs_mul, abs_of_pos hk,
      add_sub_cancel_left, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at ha
    exact ⟨p, (mul_lt_mul_iff_right₀ hk).mp ha, rfl⟩

/-- On the two chart domains the parametrizations agree exactly. -/
theorem outerCableSectorChart_symm_param (q : outerSectorWindow) :
    (chart).symm (outerSectorCapParam q.val) = extParam q := by
  change extParam ((windowCap_open.toOpenPartialHomeomorph _).symm (outerSectorCapParam q.val)) = _
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

/-- The positive quarter of the actual cap meridian stays in the chart target
and lifts to the straight path on the outer cable cuff with no homotopy. -/
theorem outerCableSectorChart_positive_quarter (s : cuffRegion fixedCuffBase) (t : I) :
    let z := PolygonCap.meridian (outerSectorStart s) (quarterTime t)
    z ∈ (chart).target ∧ (chart).symm z = cyl (straightAcross (s.val, outerCrossingBand s) t) := by
  dsimp only
  rw [← outerSectorCapParam_quarter, outerCableSectorChart_target]
  let p := quarterWindow s t
  refine ⟨⟨p.val, p.property, rfl⟩, (outerCableSectorChart_symm_param _ _ _ _ _ _ _ _ p).trans ?_⟩
  apply congrArg cyl
  exact Prod.ext rfl (quarterWindow_height s t)


/-- On the actual marked C orbit the native traversal is precisely from
height −1 to height 1, at cap radius 3/4. -/
theorem outerCableSectorChart_marked_quarter (v : Circle) (t₀ t : I) :
    let s := cNodeMarkedSection t₀ v
    let z := PolygonCap.meridian (outerSectorStart s) (quarterTime t)
    ‖(z.2 : ℂ)‖ = 3 / 4 ∧ (chart).symm z = cyl (straightAcross (s.val, unitSectorBand) t) := by
  let s := cNodeMarkedSection t₀ v
  have hr : ‖sectionOrbit s.val.val - 1‖ = 11 / 8 := by rw [cNodeMarkedSection_orbit, cNodeOrbitLoop_radius]
  refine ⟨?_, ?_⟩
  · rw [← outerSectorCapParam_quarter, outerSectorCapParam_radius]
    change 1 / 2 + 2 * (3 / 2 - ‖sectionOrbit s.val.val - 1‖) = _
    rw [hr]
    norm_num
  · have hb : outerCrossingBand s = unitSectorBand := outerCrossingBand_marked (s := s) hr
    rw [← hb]
    exact (outerCableSectorChart_positive_quarter H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ s t).2

/-- If a marked cap collar extends the outer cable sector, the second
quarter of its positive exterior meridian satisfies the geometric placement of strip 9
in polygon 0. No ambient-path or fundamental-group comparison is assumed. -/
theorem exteriorMeridian_outerCable_passage (D : PolygonCap.Collar Y)
    (hag : ∀ z ∈ (chart).target, D.chart.symm z = (chart).symm z) (s : cuffRegion fixedCuffBase) :
    let l := PolygonCap.exteriorMeridian D (outerPolygonZeroStart s) (outerPolygonZeroStart_mem_annulus s)
    PassagePlacement H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ (s.val, outerCrossingBand s)
      (l.subpath (quarterTime 1) halfTime) (.strip 9 true) := by
  let l := PolygonCap.exteriorMeridian D (outerPolygonZeroStart s) (outerPolygonZeroStart_mem_annulus s)
  let g := straightCablePassage H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ (s.val, outerCrossingBand s)
  have he (t : I) : l.subpath (quarterTime 1) halfTime t = g t := by
    change D.chart.symm (PolygonCap.meridian (outerPolygonZeroStart s)
      (Set.Icc.convexComb (quarterTime 1) halfTime t)) = g t
    rw [outerPolygonZeroStart_second_quarter]
    obtain ⟨hm, hz⟩ := outerCableSectorChart_positive_quarter H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ s t
    exact (hag _ hm).trans hz
  have hstart : l (quarterTime 1) = g 0 := (l.subpath (quarterTime 1) halfTime).source.symm.trans (he 0)
  have hend : l halfTime = g 1 := (l.subpath (quarterTime 1) halfTime).target.symm.trans (he 1)
  have hp := (straightAcross_passagePlacement H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ (s.val, outerCrossingBand s)).1
  exact ⟨(hstart.trans g.source) ▸ hp.1, (hend.trans g.target) ▸ hp.2.1, fun t ↦ he t ▸ hp.2.2 t⟩

end FourBarAttachment
end ExoticS4.KnotBar
