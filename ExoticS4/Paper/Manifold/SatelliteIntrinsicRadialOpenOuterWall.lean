import ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialRescaledEndPantsLocal
import ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialExteriorCollar
import ExoticS4.Paper.Manifold.SatelliteRadialOuterCut

/-!
# Open exterior wall of the radial standard pants

Log-polar coordinates give local diffeomorphisms from the opened strips to
the standard pants. Given plane diffeomorphisms fixing the two punctures and
a boundary homeomorphism with the prescribed rescaled radial formula on the
pants, this formula agrees with the physical exterior wall parametrization
at interior heights on each retained rim arc.
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883).
-/

open TauCeti Topology TopologicalSpace Manifold
open Set hiding center
open scoped unitInterval Manifold ContDiff

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open EndPantsAnnuli SeparatingSlit DrilledTube CornerRounding StandardMarking AnnulusEndpoint

attribute [local instance] finrank_real_complex_fact'

private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ, ℝ)
private abbrev PlaneDiff := ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ

open private stripPlane from ExoticS4.Paper.Manifold.SatelliteCutPantsPlane
open private logTime logTime_local
  from ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialEndPantsLocal

/-- The retained part of the opened cylinder, with the product smooth structure
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def openStripParameters (b : Bool) : Opens (Circle × ℝ) :=
  ⟨{q | q.2 ∈ Ioo (-(2 : ℝ)) 2 ∧ ¬(1 / 4 ≤ facing b q.1 ∧ |q.2| ≤ 1 / 2)}, by
    have hf : Continuous (fun q : Circle × ℝ ↦ facing b q.1) := by
      cases b <;> simp only [facing, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
    exact (isOpen_Ioo.preimage continuous_snd).inter
      ((isClosed_le continuous_const hf).inter
        (isClosed_le continuous_snd.abs continuous_const)).isOpen_compl⟩

/-- The inclusion from the open product parameter domain into the topological
strip (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def toStripSide (b : Bool) (x : openStripParameters b) : stripSide b :=
  ⟨(x.val.1, ⟨x.val.2, x.property.1⟩), x.property.2⟩

private def rawPants (b : Bool) (x : openStripParameters b) : planarPants :=
  ProductBar.pantsMobius (sectorPantsDiffeomorph (stripPlane b (toStripSide b x)))

/-- The standard pants point determined by open strip parameters and a plane
diffeomorphism fixing `0` and `1`
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def normalizedStripPoint (E : PlaneDiff) (h₀ : E 0 = 0) (h₁ : E 1 = 1)
    (b : Bool) (x : openStripParameters b) : planarPants :=
  ⟨E (rawPants b x).val, fun h ↦ (rawPants b x).property.1 (E.injective (h.trans h₀.symm)),
    fun h ↦ (rawPants b x).property.2 (E.injective (h.trans h₁.symm))⟩

/-- Given a plane diffeomorphism fixing `0` and `1`, the inverse normalized
pants coordinates recover the physical placement of each open strip point
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem normalizedChart_strip_symm (p : ℕ) (hp : Odd p) (n : ℤ) (s : I) (E : PlaneDiff)
    (h₀ : E 0 = 0) (h₁ : E 1 = 1) (b : Bool) (x : openStripParameters b) :
    (normalizedChart p hp n s b E).symm (normalizedStripPoint E h₀ h₁ b x).val =
      physicalAmbient p hp n s (stripHomeomorph p hp n b (toStripSide b x)).val := by
  change physicalAmbient p hp n s ((planarChart p hp n b).symm (E.symm (E _))) = _
  rw [E.symm_apply_apply, planarChart_symm_apply]
  apply congrArg (physicalAmbient p hp n s)
  apply congrArg Subtype.val
  apply (planarEquiv p hp n b).injective
  simp [planarEquiv, rawPants]

private theorem stripPlane_local (b : Bool) (x : openStripParameters b) :
    IsLocalDiffeomorphAt CylinderModel 𝓘(ℝ, ℂ) ∞
      (fun y : openStripParameters b ↦ (stripPlane b (toStripSide b y)).val) x := by
  have hl := logTime_local x.property.1
  have hc := (isLocalDiffeomorph_subtype_val («I» := CylinderModel) x).comp
    (hg := ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph x.val.1).prodMap hl)
  have hp := hc.comp (hg := isLocalDiffeomorph_polar (V := ℂ) _)
  let d : ℂ ≃ₘ[ℝ] ℂ :=
    if b then (ContinuousLinearEquiv.neg ℝ : ℂ ≃L[ℝ] ℂ).toDiffeomorph
    else Diffeomorph.refl _ _ _
  have he : (fun y : openStripParameters b ↦ (stripPlane b (toStripSide b y)).val) =
      d ∘ TauCeti.polar ∘ Prod.map (id : Circle → Circle) logTime ∘ Subtype.val := by
    funext y
    let t := (toStripSide b y).val.2
    have hr : 0 < (2 + t.val) / (2 - t.val) :=
      div_pos (by linarith [t.property.1]) (by linarith [t.property.2])
    change ((endRadius t : ℝ) : ℂ) * (markedAngle b y.val.1 : ℂ) =
      d (Real.exp ((1 + Real.log ((2 + t.val) / (2 - t.val))) - 1) • (y.val.1 : ℂ))
    rw [add_sub_cancel_left, Real.exp_log hr, Complex.real_smul]
    cases b <;> simp [d, markedAngle, endRadius, t]
  rw [he]
  exact hp.comp (hg := d.isLocalDiffeomorph _)

/-- Given a plane diffeomorphism fixing `0` and `1`, the normalized open strip
parametrization is a local diffeomorphism to the standard pants
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem normalizedStripPoint_local (E : PlaneDiff) (h₀ : E 0 = 0) (h₁ : E 1 = 1)
    (b : Bool) : IsLocalDiffeomorph CylinderModel 𝓘(ℝ, ℂ) ∞ (normalizedStripPoint E h₀ h₁ b) := by
  intro x
  have h := stripPlane_local b x
  have hS : IsLocalDiffeomorphAt CylinderModel 𝓘(ℝ, ℂ) ∞
      (fun y ↦ stripPlane b (toStripSide b y)) x :=
    IsLocalDiffeomorphAt.of_comp_left (f := Subtype.val) h (isLocalDiffeomorph_subtype_val _)
      (IsInducing.subtypeVal.continuousAt_iff.mpr h.contMDiffAt.continuousAt)
  have hP := (hS.comp (hg := sectorPantsDiffeomorph.isLocalDiffeomorph _)).comp
    (hg := ProductBar.pantsMobius.isLocalDiffeomorph _)
  have hE := (hP.comp (hg := isLocalDiffeomorph_subtype_val _)).comp (hg := E.isLocalDiffeomorph _)
  exact IsLocalDiffeomorphAt.of_comp_left (f := Subtype.val) hE (isLocalDiffeomorph_subtype_val _)
    (IsInducing.subtypeVal.continuousAt_iff.mpr hE.contMDiffAt.continuousAt)

open EndPantsAnnuli.RadialCollar
open private diskRadius disk_edge disk_poly root_bounds radius_disk_eq chordSlope
  from ExoticS4.Paper.Manifold.SatelliteEndPantsAnnuli

private theorem radius_eq_rimRadius (b : Bool) (w : Circle) {r : ℝ}
    (hr : 0 ≤ r) (hn : ‖ray b w r‖ = 2) : r = rimRadius b w := by
  cases b
  · simpa [ray, center, rimRadius, norm_mul, Circle.norm_coe, Real.norm_of_nonneg hr] using hn
  · have hh := disk_poly w r
    rw [hn] at hh
    have hpos : 0 < r + (w : ℂ).re + √((w : ℂ).re ^ 2 + 3) := by
      linarith [(abs_lt.mp (root_bounds (w : ℂ).re)).1]
    have hz : (r - diskRadius true w) *
        (r + (w : ℂ).re + √((w : ℂ).re ^ 2 + 3)) = 0 := by
      rw [← hh]
      norm_num
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hpos.ne')

private def rimDirection (b : Bool) (w : Circle) : Circle :=
  ⟨(1 / 2 : ℝ) • ray b w (rimRadius b w), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, show ‖ray b w (rimRadius b w)‖ = 2 from disk_edge b w]
    norm_num)⟩

private def fromCenter (b : Bool) (w : Circle) : ℂ := (2 : ℝ) • (w : ℂ) - center b

private theorem fromCenter_ne_zero (b : Bool) (w : Circle) : fromCenter b w ≠ 0 := by
  intro h
  have he := congrArg norm (sub_eq_zero.mp h)
  rw [norm_smul, Circle.norm_coe, mul_one] at he
  cases b <;> norm_num [center] at he

private def centerDirection (b : Bool) (w : Circle) : Circle :=
  ⟨‖fromCenter b w‖⁻¹ • fromCenter b w, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (fromCenter_ne_zero b w))])⟩

private theorem centerDirection_rim (b : Bool) (w : Circle) :
    centerDirection b (rimDirection b w) = w := by
  have hv : fromCenter b (rimDirection b w) = rimRadius b w • (w : ℂ) := by
    change (2 : ℝ) • ((1 / 2 : ℝ) • ray b w (rimRadius b w)) - center b = _
    rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
    simp [ray, Complex.real_smul]
  apply Subtype.ext
  change ‖fromCenter b (rimDirection b w)‖⁻¹ • fromCenter b (rimDirection b w) = _
  have hr : 0 < rimRadius b w := lt_of_lt_of_le zero_lt_one (one_le_rimRadius b w)
  rw [hv, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le, smul_smul,
    inv_mul_cancel₀ hr.ne', one_smul]

private theorem rimDirection_center (b : Bool) (w : Circle) :
    rimDirection b (centerDirection b w) = w := by
  let r := ‖fromCenter b w‖
  have hr : 0 < r := norm_pos_iff.mpr (fromCenter_ne_zero b w)
  have hv : ray b (centerDirection b w) r = (2 : ℝ) • (w : ℂ) := by
    change center b + (r : ℂ) * (r⁻¹ • fromCenter b w) = _
    rw [← Complex.real_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    simp [fromCenter]
  have hnorm : ‖ray b (centerDirection b w) r‖ = 2 := by
    rw [hv, norm_smul, Circle.norm_coe, mul_one]
    norm_num
  apply Subtype.ext
  change (1 / 2 : ℝ) • ray b (centerDirection b w) (rimRadius b (centerDirection b w)) = _
  rw [← radius_eq_rimRadius b _ hr.le hnorm, hv, smul_smul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

private theorem rimRadius_smooth (b : Bool) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (rimRadius b) := by
  have hre : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun w : Circle ↦ (w : ℂ).re) :=
    Complex.reCLM.contDiff.contMDiff.comp contMDiff_coe_sphere
  cases b
  · exact contMDiff_const
  · intro w
    change ContMDiffAt _ _ _ (fun x : Circle ↦ √((x : ℂ).re ^ 2 + 3) - (x : ℂ).re) w
    have hinner := (hre.contMDiffAt (x := w)).pow 2 |>.add
      (contMDiffAt_const (c := (3 : ℝ)))
    exact (((Real.contDiffAt_sqrt (by positivity : (w : ℂ).re ^ 2 + 3 ≠ 0)).contMDiffAt).comp
      w hinner).sub hre.contMDiffAt

/-- The diffeomorphism from directions about a puncture center to angular
coordinates on the physical radius-two rim
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def rimDirectionDiffeomorph (b : Bool) : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle where
  toFun := rimDirection b
  invFun := centerDirection b
  left_inv := centerDirection_rim b
  right_inv := rimDirection_center b
  contMDiff_toFun := by
    apply ContMDiff.codRestrict_sphere
    change ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w : Circle ↦ (1 / 2 : ℝ) •
      (center b + rimRadius b w • (w : ℂ)))
    have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w : Circle ↦ (w : ℂ)) := contMDiff_coe_sphere
    have hs : ContDiff ℝ ∞ (fun z : ℂ ↦ (1 / 2 : ℝ) • z) := contDiff_id.const_smul _
    exact hs.contMDiff.comp (contMDiff_const.add ((rimRadius_smooth b).smul hc))
  contMDiff_invFun := by
    apply ContMDiff.codRestrict_sphere
    change ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w : Circle ↦ ‖fromCenter b w‖⁻¹ • fromCenter b w)
    have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w : Circle ↦ (w : ℂ)) := contMDiff_coe_sphere
    have hs : ContDiff ℝ ∞ (fun z : ℂ ↦ (2 : ℝ) • z - center b) :=
      (contDiff_id.const_smul _).sub contDiff_const
    have hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fromCenter b) :=
      hs.contMDiff.comp hc
    intro w
    have h : ContDiffAt ℝ ∞ (fun z : ℂ ↦ ‖z‖⁻¹) (fromCenter b w) :=
      (contDiffAt_norm ℝ (fromCenter_ne_zero b w)).inv
        (norm_ne_zero_iff.mpr (fromCenter_ne_zero b w))
    have hinv : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun y ↦ ‖fromCenter b y‖⁻¹) w :=
      h.contMDiffAt.comp w hf.contMDiffAt
    exact hinv.smul hf.contMDiffAt

open BarAtlas
open private trace stripToPolar from ExoticS4.Paper.Manifold.SatelliteCutPantsStrips
open private wallQ from ExoticS4.Paper.Manifold.SatelliteRoundedCuff
open private outsideHeight from ExoticS4.Paper.Manifold.SatelliteIntrinsicFaces

/-- Interior heights over the strict rim side of the opened strip
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def openOuterWallParameters (b : Bool) : Opens (Circle × ℝ) :=
  ⟨{x | facing b x.1 < 1 / 4 ∧ x.2 ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)}, by
    have hf : Continuous (fun x : Circle × ℝ ↦ facing b x.1) := by
      cases b <;> simp only [facing, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
    exact (isOpen_lt hf continuous_const).inter (isOpen_Ioo.preimage continuous_snd)⟩

/-- The inclusion of the open exterior wall parameters into the open strip
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def outerWallToStrip (b : Bool) (x : openOuterWallParameters b) : openStripParameters b :=
  ⟨x.val, ⟨by constructor <;> linarith [x.property.2.1, x.property.2.2],
    fun h ↦ x.property.1.not_ge h.1⟩⟩

/-- In physical torus coordinates, the open exterior wall is parametrized by
the rim angle and height translated by one half
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def outerWallTorusPoint (b : Bool) (x : openOuterWallParameters b) : Circle × outsideHeights :=
  (rimDirectionDiffeomorph b x.val.1,
    ⟨x.val.2 + 1 / 2, by constructor <;> linarith [x.property.2.1, x.property.2.2]⟩)

private theorem outerWall_level (b : Bool) (x : openOuterWallParameters b) :
    (openRimParam (toStripSide b (outerWallToStrip b x)).val.2).val =
      (1, outsideHeight (outerWallTorusPoint b x).2) := by
  have hl := x.property.2.1
  have hu := x.property.2.2
  apply Prod.ext
  · exact (openRimParam_outer _).mpr (abs_le.mpr ⟨hl.le, hu.le⟩)
  · apply Subtype.ext
    change (trace x.val.2).2 = x.val.2 + 1 / 2
    rw [trace, ite_eq_right (by linarith : ¬ x.val.2 ≤ -(3 / 2)), ite_eq_right (not_le.mpr hl),
      ite_eq_left hu.le]

private theorem outerWall_place (p : ℕ) (hp : Odd p) (n : ℤ)
    (b : Bool) (x : openOuterWallParameters b) :
    (stripHomeomorph p hp n b (toStripSide b (outerWallToStrip b x))).val =
      placementHomeomorph p hp n
        (wallQ (outerWallTorusPoint b x).1 (outsideHeight (outerWallTorusPoint b x).2)) := by
  apply (placementHomeomorph p hp n).symm.injective
  rw [Homeomorph.symm_apply_apply]
  apply Subtype.ext
  rw [strip_coordinates, outerWall_level]
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  change (halfAnnulus b (x.val.1, 1)).val.val =
    2 * (rimDirection b x.val.1 : ℂ)
  rw [halfAnnulus_outer]
  have hr : outerRadius b x.val.1 = rimRadius b x.val.1 :=
    (radius_disk_eq b x.val.1).mpr
      ((chord_lt_rimSlope_iff b x.val.1).mpr x.property.1).le
  rw [hr]
  change ray b x.val.1 (rimRadius b x.val.1) =
    2 * ((1 / 2 : ℝ) • ray b x.val.1 (rimRadius b x.val.1))
  rw [Complex.real_smul]
  push_cast
  ring

set_option maxRecDepth 1024 in
private theorem outerWall_rescaling (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (b : Bool) (x : openOuterWallParameters b) :
    radialRescaledPhysicalBoundary p hp n s
      (physicalAmbient p hp n s (stripHomeomorph p hp n b
        (toStripSide b (outerWallToStrip b x))).val) =
    radialPhysicalBoundary p hp n s
      (physicalAmbient p hp n s (stripHomeomorph p hp n b
        (toStripSide b (outerWallToStrip b x))).val) := by
  apply radialRescaledPhysicalBoundary_polar_of_ge
  change (1 / 6 : ℝ) ≤
    ((openRimParam (toStripSide b (outerWallToStrip b x)).val.2).val.1 : ℝ)
  rw [outerWall_level]
  norm_num

private def wallHeightTranslate : ℝ ≃ₘ[ℝ] ℝ where
  toFun t := t + 1 / 2
  invFun t := t - 1 / 2
  left_inv t := by simp
  right_inv t := by simp
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff

private theorem outerWallToStrip_local (b : Bool) (x : openOuterWallParameters b) :
    IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ (outerWallToStrip b) x := by
  exact IsLocalDiffeomorphAt.of_comp_left
    (f := (Subtype.val : openStripParameters b → Circle × ℝ))
    (isLocalDiffeomorph_subtype_val x) (isLocalDiffeomorph_subtype_val _)
    (continuous_subtypeVal.subtype_mk _).continuousAt

private theorem outerWallTorusPoint_local (b : Bool) (x : openOuterWallParameters b) :
    IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ (outerWallTorusPoint b) x := by
  let g (y : Circle × outsideHeights) : Circle × ℝ := (y.1, y.2.val)
  have hg (y : Circle × outsideHeights) : IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ g y :=
    ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph y.1).prodMap
      (isLocalDiffeomorph_subtype_val y.2)
  have h := (isLocalDiffeomorph_subtype_val («I» := CylinderModel) x).comp (hg :=
    ((rimDirectionDiffeomorph b).isLocalDiffeomorph x.val.1).prodMap
      (wallHeightTranslate.isLocalDiffeomorph x.val.2))
  have hc : Continuous (outerWallTorusPoint b) :=
    ((rimDirectionDiffeomorph b).continuous.comp
      (continuous_fst.comp continuous_subtypeVal)).prodMk
      ((continuous_snd.comp continuous_subtypeVal).add continuous_const |>.subtype_mk _)
  exact IsLocalDiffeomorphAt.of_comp_left (f := g) h (hg _) hc.continuousAt

/-- The compact bar atlas for the open exterior wall (Paper X, §2.4, lines 864–883). -/
local instance openOuterWallBarCharts (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) :=
  barChartedSpace p hp

/-- The smooth structure of the compact bar (Paper X, §2.4, lines 864–883). -/
local instance openOuterWallBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

/-- The induced smooth structure on the boundary of the compact bar
(Paper X, §2.4, lines 864–883). -/
local instance openOuterWallBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

set_option maxRecDepth 1024 in
/-- Given plane diffeomorphisms fixing both punctures and a boundary
homeomorphism satisfying the rescaled radial formula on the pants, the
restriction to the standard pants agrees locally with the physical exterior
wall parametrization and is a local diffeomorphism on each retained rim arc
at interior heights (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem intrinsicRadialRescaledStandardBoundary_openWall_local
    (p : ℕ) (hp : Odd p) (n : ℤ) (s : I) (E : Bool → PlaneDiff)
    (hE : ∀ b, E b 0 = 0 ∧ E b 1 = 1)
    (H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp))
    (hH : ∀ (i : Fin 2) (z : planarPants), physicalBar p hp (H (pantsInclusion i z)).val =
      (radialRescaledPhysicalBoundary p hp n s
        ((normalizedChart p hp n s (decide (i = 1)) (E (decide (i = 1)))).symm z.val)).val)
    (i : Fin 2) (x : openOuterWallParameters (decide (i = 1))) :
    let b := decide (i = 1)
    let z := normalizedStripPoint (E b) (hE b).1 (hE b).2 b (outerWallToStrip b x)
    H (pantsInclusion i z) = radialOuterBank p hp n s (outerWallTorusPoint b x) ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun v ↦ H (pantsInclusion i v)) z := by
  let b := decide (i = 1)
  let Z := normalizedStripPoint (E b) (hE b).1 (hE b).2 b ∘ outerWallToStrip b
  have hZ (y : openOuterWallParameters b) :
      H (pantsInclusion i (Z y)) = radialOuterBank p hp n s (outerWallTorusPoint b y) := by
    apply Subtype.ext
    apply (physicalBar p hp).injective
    rw [hH]
    change (radialRescaledPhysicalBoundary p hp n s
      ((normalizedChart p hp n s b (E b)).symm
        (normalizedStripPoint (E b) (hE b).1 (hE b).2 b (outerWallToStrip b y)).val)).val = _
    rw [normalizedChart_strip_symm, outerWall_rescaling, outerWall_place]
    exact radialOuterBank_place p hp n s (outerWallTorusPoint b y)
  refine ⟨hZ x, ?_⟩
  have hcomp : (fun v ↦ H (pantsInclusion i v)) ∘ Z =
      radialOuterBank p hp n s ∘ outerWallTorusPoint b := funext hZ
  have hf := (outerWallTorusPoint_local b x).comp (hg := radialOuterBank_local p hp n s _)
  have hZlocal : IsLocalDiffeomorphAt CylinderModel 𝓘(ℝ, ℂ) ∞ Z x :=
    (outerWallToStrip_local b x).comp
      (hg := normalizedStripPoint_local (E b) (hE b).1 (hE b).2 b _)
  change IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun v ↦ H (pantsInclusion i v)) (Z x)
  exact IsLocalDiffeomorphAt.of_comp_right (hcomp.symm ▸ hf) hZlocal

private theorem outerWallTorusPoint_exists (x : Circle × outsideHeights)
    (hx : (2 * (x.1 : ℂ)).re ≠ 1 / 2) :
    ∃ (i : Fin 2) (z : openOuterWallParameters (decide (i = 1))),
      outerWallTorusPoint (decide (i = 1)) z = x := by
  let b := decide (1 / 2 ≤ (2 * (x.1 : ℂ)).re)
  let i : Fin 2 := if b then 1 else 0
  have hi : decide (i = 1) = b := by
    change decide ((if b then 1 else 0 : Fin 2) = 1) = b
    generalize b = c
    cases c <;> decide
  let q : halfPants b := ⟨outerCuff x.1, by
    change inHalf b (2 * (x.1 : ℂ))
    by_cases h : 1 / 2 ≤ (2 * (x.1 : ℂ)).re
    · have hb : b = true := decide_eq_true h
      simpa only [inHalf, hb, ite_true] using h
    · have hb : b = false := decide_eq_false h
      simpa only [inHalf, hb, Bool.false_eq_true, ite_false] using (lt_of_not_ge h).le⟩
  obtain ⟨⟨w, r⟩, hq⟩ := (halfAnnulus b).surjective q
  have hz : (halfAnnulus b (w, r)).val.val = 2 * (x.1 : ℂ) :=
    congrArg (fun y : halfPants b ↦ y.val.val) hq
  have hr : r = 1 := by
    by_contra hn
    have hb := (halfAnnulus_before_outer b w hn).1
    rw [hz] at hb
    have hnorm : ‖2 * (x.1 : ℂ)‖ = 2 := by simp
    exact hb.ne hnorm
  subst r
  have hw : facing b w < 1 / 4 := by
    apply lt_of_not_ge
    intro h
    have hc := (halfAnnulus_on_chord b w).mpr h
    rw [hz] at hc
    exact hx hc
  let z : openOuterWallParameters b := ⟨(w, x.2.val - 1 / 2), hw, by
    constructor <;> linarith [x.2.property.1, x.2.property.2]⟩
  refine ⟨i, ?_⟩
  rw [hi]
  refine ⟨z, ?_⟩
  apply Prod.ext
  · apply Subtype.ext
    change (1 / 2 : ℝ) • ray b w (rimRadius b w) = (x.1 : ℂ)
    have hrim : outerRadius b w = rimRadius b w :=
      (radius_disk_eq b w).mpr ((chord_lt_rimSlope_iff b w).mpr hw).le
    rw [← hrim, ← halfAnnulus_outer, hz, Complex.real_smul]
    push_cast
    ring
  · apply Subtype.ext
    change x.2.val - 1 / 2 + 1 / 2 = x.2.val
    ring

/-- Given plane diffeomorphisms fixing both punctures and a boundary
homeomorphism satisfying the rescaled radial formula on the pants, each
interior-height exterior wall point off the separating chord is the image of
a standard pants point where the restriction is a local diffeomorphism
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem intrinsicRadialRescaledStandardBoundary_openWall_cover
    (p : ℕ) (hp : Odd p) (n : ℤ) (s : I) (E : Bool → PlaneDiff)
    (hE : ∀ b, E b 0 = 0 ∧ E b 1 = 1)
    (H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp))
    (hH : ∀ (i : Fin 2) (z : planarPants), physicalBar p hp (H (pantsInclusion i z)).val =
      (radialRescaledPhysicalBoundary p hp n s
        ((normalizedChart p hp n s (decide (i = 1)) (E (decide (i = 1)))).symm z.val)).val)
    (x : Circle × outsideHeights) (hx : (2 * (x.1 : ℂ)).re ≠ 1 / 2) :
    ∃ i z, H (pantsInclusion i z) = radialOuterBank p hp n s x ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun v ↦ H (pantsInclusion i v)) z := by
  obtain ⟨i, y, hy⟩ := outerWallTorusPoint_exists x hx
  obtain ⟨he, hloc⟩ :=
    intrinsicRadialRescaledStandardBoundary_openWall_local p hp n s E hE H hH i y
  exact ⟨i, _, he.trans (congrArg (radialOuterBank p hp n s) hy), hloc⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
