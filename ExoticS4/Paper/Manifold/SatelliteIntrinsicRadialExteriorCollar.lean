import ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialEndPantsLocal

/-!
# The exterior collar of the radial satellite marking

The rounded exterior wall retains the height. Its angular coordinate includes
the phase changes from rounding and winding (Paper X, lines 652–656 and 864–883).
-/

open TauCeti Set Filter Topology Manifold
open scoped unitInterval Manifold ContDiff

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open EndPantsAnnuli SeparatingSlit DrilledTube CornerRounding StandardMarking BarAtlas

open private turn width width_gt wallQ wall_moved wall_placed
  from ExoticS4.Paper.Manifold.SatelliteRoundedCuff
open private outsideHeight outsideTorus from ExoticS4.Paper.Manifold.SatelliteIntrinsicFaces

attribute [local instance] finrank_real_complex_fact'

private abbrev cyl := (𝓡 1).prod 𝓘(ℝ,ℝ)

/-- The meridian phase adjustment induced by rounding and winding the exterior wall
(Paper X, lines 864–883). -/
def outerPhase (n : ℤ) (s : I) (t : outsideHeights) : Circle :=
  Circle.exp (n*(2*Real.pi)*(1-t.val)) * Circle.exp (turn n s (outsideHeight t))

private theorem outerPhase_smooth (n : ℤ) (s : I) :
    ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ (outerPhase n s) := by
  let P (a : ℝ) := (1-s.val)*a+s.val*(a*Real.smoothTransition (32*a-1))
  have hP : ContDiff ℝ ∞ P := by unfold P; fun_prop
  let T (a : ℝ) := windingRate true n * ((width*a - P (width*a)) -
    (width*(1-a)-P (width*(1-a))))
  have hT : ContDiff ℝ ∞ T := by unfold T; fun_prop
  have he (t : outsideHeights) : turn n s (outsideHeight t) = T t.val := by
    have hw : 0 ≤ width := by linarith [width_gt]
    have ht := t.property
    change 0 < t.val ∧ t.val < 1 at ht
    simp [turn,positive,T,P,outsideHeight,max_eq_left (mul_nonneg hw ht.1.le),
      max_eq_left (mul_nonneg hw (sub_nonneg.mpr ht.2.le))]
  unfold outerPhase
  simp_rw [he]
  apply ContMDiff.mul
  · apply contMDiff_circleExp.comp
    exact contMDiff_const.mul (contMDiff_const.sub contMDiff_subtypeVal)
  · exact contMDiff_circleExp.comp (hT.contMDiff.comp contMDiff_subtypeVal)

/-- Multiplication by the meridian phase defines a smooth angular shear of the exterior
cylinder (Paper X, lines 864–883). -/
def outerShear (n : ℤ) (s : I) :
    (Circle × outsideHeights) ≃ₘ⟮cyl,cyl⟯ (Circle × outsideHeights) where
  toFun x := (outerPhase n s x.2 * x.1,x.2)
  invFun x := ((outerPhase n s x.2)⁻¹ * x.1,x.2)
  left_inv x := by simp
  right_inv x := by simp
  contMDiff_toFun :=
    (((outerPhase_smooth n s).comp contMDiff_snd).mul contMDiff_fst).prodMk contMDiff_snd
  contMDiff_invFun :=
    (((outerPhase_smooth n s).comp contMDiff_snd).inv.mul contMDiff_fst).prodMk contMDiff_snd

/-- The compact bar atlas used in the exterior collar comparison (Paper X, lines 861–867). -/
local instance radialExteriorBarCharts (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) :=
  barChartedSpace p hp

/-- The smooth structure of the compact bar (Paper X, lines 861–867). -/
local instance radialExteriorBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

/-- The induced smooth structure on the boundary of the compact bar
(Paper X, lines 861–867). -/
local instance radialExteriorBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

/-- The original open exterior wall parameters mapped into the rounded and wound
torus face of the intrinsic boundary (Paper X, lines 864–883). -/
def radialOuterWall (p : ℕ) (hp : Odd p) (n : ℤ) (s : I) (x : Circle × outsideHeights) :=
  (outsideFaceDiffeomorph p hp (outerShear n s x)).val

/-- The torus-face diffeomorphism expresses the exterior wall map by the wound meridian
phase and the original complementary longitude (Paper X, lines 864–883). -/
theorem radialOuterWall_torusFace (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (x : Circle × outsideHeights) :
    radialOuterWall p hp n s x =
      (torusFaceDiffeomorph p hp (outsideTorus (outerPhase n s x.2 * x.1,x.2))).val := rfl

/-- The rounded and wound wall parametrization is a local diffeomorphism into the
intrinsic boundary (Paper X, lines 864–883). -/
theorem radialOuterWall_local (p : ℕ) (hp : Odd p) (n : ℤ) (s : I) :
    IsLocalDiffeomorph cyl (𝓡 2) ∞ (radialOuterWall p hp n s) := fun x ↦
  (((outerShear n s).isLocalDiffeomorph x).comp
    (hg := (outsideFaceDiffeomorph p hp).isLocalDiffeomorph _)).comp
      (hg := isLocalDiffeomorph_subtype_val _)

/-- The radial change fixes the outer wall of the pants product pointwise
(Paper X, lines 864–883). -/
theorem radialProductBoundary_outer (w : Circle) (t : I) :
    radialProductBoundary (wallQ w t) = wallQ w t := by
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  change radialPants _ = _
  apply radialPants_fixed
  exact Or.inr (Or.inr (Or.inl ((mem_outerWall _).mp ⟨(w,t),rfl⟩)))

/-- The radial physical boundary map on the original exterior wall agrees with the
torus-face parametrization after placement in the compact bar (Paper X, lines 864–883). -/
theorem radialOuterWall_place (p : ℕ) (hp : Odd p) (n : ℤ) (s : I) (x : Circle × outsideHeights) :
    (radialPhysicalBoundary p hp n s
      (physicalAmbient p hp n s (placementHomeomorph p hp n (wallQ x.1 (outsideHeight x.2))))).val =
        physicalBar p hp (radialOuterWall p hp n s x).val := by
  rw [radialPhysicalBoundary_placed,radialProductBoundary_outer]
  change (placementHomeomorph p hp n (modelAmbient n s
    ((placementHomeomorph p hp n).symm (placementHomeomorph p hp n _)))).val = _
  rw [Homeomorph.symm_apply_apply,wall_moved,wall_placed]
  apply congrArg (physicalBar p hp)
  rw [radialOuterWall,outsideFaceDiffeomorph_apply_coe]
  apply congrArg (outsideAnnulus p hp)
  exact Prod.ext (mul_assoc _ _ _).symm rfl

open private derivative_apply from ExoticS4.Paper.Manifold.SatelliteSectorCollapse

/-- Given a point in the closed unit square (`‖v‖ ≤ 1`), the derivative of the logarithmic
collapse vanishes there. The collapse is used in the model of the separating cut on the
exterior wall (Paper X, lines 868–883). -/
theorem fderiv_sectorCollapse_on_square {v : ℝ × ℝ} (hv : ‖v‖ ≤ 1) :
    fderiv ℝ SectorCollapse.collapse v = 0 := by
  have hw : SectorCollapse.weight v = 0 := le_antisymm
    (le_of_not_gt (fun h ↦ hv.not_gt ((SectorCollapse.weight_pos_iff v).mp h)))
    (SectorCollapse.weight_nonneg v)
  have hm : IsLocalMin SectorCollapse.weight v :=
    Filter.Eventually.of_forall (fun y ↦ hw ▸ SectorCollapse.weight_nonneg y)
  apply ContinuousLinearMap.ext
  intro w
  simp [derivative_apply,hw,hm.fderiv_eq_zero]

/-- Given a curve differentiable at a parameter value where it meets the closed unit square,
its composite with the logarithmic collapse has zero derivative there. The square models
the separating cut (Paper X, lines 868–883). -/
theorem sectorCollapse_deriv_curve {q : ℝ → ℝ × ℝ} {a : ℝ}
    (hq : DifferentiableAt ℝ q a) (ha : ‖q a‖ ≤ 1) :
    HasDerivAt (SectorCollapse.collapse ∘ q) 0 a := by
  have hc :=
    (SectorCollapse.collapse_smooth.differentiable (by simp) (q a)).hasFDerivAt
  have h := hc.comp_hasDerivAt a hq.hasDerivAt
  simpa only [fderiv_sectorCollapse_on_square ha,zero_apply] using h

open private sector_smooth from ExoticS4.Paper.Manifold.SatelliteSectorPlane

/-- Given a sector lift through the closed square whose composite with collapse and the
sector map agrees with the standard radial collar path for nonnegative parameters near
zero, the lift is not differentiable at zero. This is a property of the collar model for
the separating curve (Paper X, lines 652–656 and 868–883). -/
theorem not_differentiable_sectorLift {q : ℝ → ℝ × ℝ} (w : Circle) (hq : ‖q 0‖ ≤ 1)
    (he : (fun t ↦ sectorMap (SectorCollapse.collapse (q t))) =ᶠ[𝓝[≥] 0]
      (fun t : ℝ ↦ 1 - ((2*t/(1+3*t) : ℝ) : ℂ)*(w : ℂ))) :
    ¬ DifferentiableAt ℝ q 0 := by
  intro hd
  have hc := (sector_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
    (sectorCollapse_deriv_curve hd hq)
  have hc' : HasDerivWithinAt (fun t ↦ 1 - ((2*t/(1+3*t) : ℝ) : ℂ)*(w : ℂ)) 0 (Ici 0) 0 := by
    simpa using
      hc.hasDerivWithinAt.congr_of_eventuallyEq he.symm (he.symm.eq_of_nhdsWithin (by simp))
  have hr : HasDerivAt (fun t : ℝ ↦ 2*t/(1+3*t)) 2 0 := by
    convert (((hasDerivAt_id (0:ℝ)).const_mul 2).div
      (((hasDerivAt_id (0:ℝ)).const_mul 3).const_add 1) (by norm_num)) using 1
    · rfl
    · norm_num
  have hw := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hr).mul_const (w:ℂ)).const_sub 1
  have hbad := (uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _ hc' hw.hasDerivWithinAt
  simp [Circle.coe_ne_zero] at hbad

open private diskRadius diskRadius_pos disk_edge disk_eq radius_disk_eq slope_order from
  ExoticS4.Paper.Manifold.SatelliteEndPantsAnnuli

private def rimPoint (b : Bool) (w : Circle) : Circle :=
  ⟨ray b w (diskRadius b w) / 2,mem_sphere_zero_iff_norm.mpr (by simp [disk_edge])⟩

private theorem rim_delta_ne (b : Bool) (z : Circle) : 2*(z:ℂ)-center b ≠ 0 := by
  intro h
  have he := congrArg norm (sub_eq_zero.mp h)
  cases b <;> norm_num [EndPantsAnnuli.center] at he

private def rimCenterDirection (b : Bool) (z : Circle) : Circle :=
  PantsShear.circlePhase _ (rim_delta_ne b z)

private theorem rimCenterDirection_rimPoint (b : Bool) (w : Circle) :
    rimCenterDirection b (rimPoint b w) = w := by
  apply Subtype.ext
  change PantsShear.phase (2*(ray b w (diskRadius b w)/2)-center b) = _
  rw [show 2*(ray b w (diskRadius b w)/2)-center b = (diskRadius b w:ℂ)*(w:ℂ) by unfold ray; ring]
  simp [PantsShear.phase,Real.norm_of_nonneg (diskRadius_pos b w).le, (diskRadius_pos b w).ne']

private theorem rimPoint_rimCenterDirection (b : Bool) (z : Circle) :
    rimPoint b (rimCenterDirection b z) = z := by
  let v := 2*(z:ℂ)-center b
  let w := rimCenterDirection b z
  have hv : v ≠ 0 := rim_delta_ne b z
  have he : ray b w ‖v‖ = 2*(z:ℂ) := by
    change center b + (‖v‖ : ℂ)*(v/(‖v‖:ℂ)) = _
    rw [mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hv)]
    simp [v]
  have hr : ‖v‖ = diskRadius b w := (disk_eq b w (norm_nonneg v)).mp (by rw [he]; simp)
  apply Subtype.ext
  change ray b w (diskRadius b w)/2 = _
  rw [← hr,he]
  ring

private theorem rimPoint_smooth (b : Bool) : ContMDiff (𝓡 1) (𝓡 1) ∞ (rimPoint b) := by
  apply ContMDiff.codRestrict_sphere
  have hr : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ (diskRadius b) := by
    have hw : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ (fun w : Circle ↦ (w:ℂ).re) :=
      Complex.reCLM.contDiff.contMDiff.comp contMDiff_coe_sphere
    cases b
    · exact contMDiff_const
    · change ContMDiff _ _ _ (fun w : Circle ↦ √((w:ℂ).re^2+3)-(w:ℂ).re)
      have hd : ContDiff ℝ ∞ (fun r : ℝ ↦ √(r^2+3)-r) := by fun_prop (disch := intro x; positivity)
      exact hd.contMDiff.comp hw
  change ContMDiff _ _ _ (fun w : Circle ↦ (center b + ((diskRadius b w : ℝ):ℂ)*(w:ℂ))/2)
  exact (contMDiff_const.add
    ((Complex.ofRealCLM.contDiff.contMDiff.comp hr).mul contMDiff_coe_sphere)).div_const _

private theorem rimCenterDirection_smooth (b : Bool) :
    ContMDiff (𝓡 1) (𝓡 1) ∞ (rimCenterDirection b) := by
  apply ContMDiff.codRestrict_sphere
  exact PantsShear.contDiffOn_phase.contMDiffOn.comp_contMDiff
    ((contMDiff_const.mul contMDiff_coe_sphere).sub contMDiff_const) (rim_delta_ne b)

/-- Changing the center of the meridian angle from the puncture to the center of the
outer rim gives a diffeomorphism of the angular circle (Paper X, lines 864–878). -/
def rimAngleDiffeomorph (b : Bool) : Circle ≃ₘ⟮𝓡 1,𝓡 1⟯ Circle where
  toFun := rimPoint b
  invFun := rimCenterDirection b
  left_inv := rimCenterDirection_rimPoint b
  right_inv := rimPoint_rimCenterDirection b
  contMDiff_toFun := rimPoint_smooth b
  contMDiff_invFun := rimCenterDirection_smooth b

/-- The outer-rim angular diffeomorphism sends a direction about a puncture center to
half of the corresponding radius-two rim point (Paper X, lines 864–878). -/
theorem rimAngleDiffeomorph_coe (b : Bool) (w : Circle) :
    (rimAngleDiffeomorph b w : ℂ) = ray b w (RadialCollar.rimRadius b w) / 2 := rfl

/-- The open exterior wall parameters strictly on one side of the separating curve
(Paper X, lines 868–883). -/
def outerStripDomain (b : Bool) : TopologicalSpace.Opens (Circle × outsideHeights) :=
  ⟨{q | facing b q.1 < 1/4}, by
    apply isOpen_lt _ continuous_const
    cases b <;> unfold facing <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> fun_prop⟩

private def wallStrip (b : Bool) (x : outerStripDomain b) : stripSide b :=
  ⟨(x.val.1, ⟨x.val.2.val-1/2, by
    constructor <;> linarith [x.val.2.property.1,x.val.2.property.2]⟩),
    fun h ↦ x.property.not_ge h.1⟩

open private trace trace_on_outer from ExoticS4.Paper.Manifold.SatelliteCutPantsStrips
open private stripPlane from ExoticS4.Paper.Manifold.SatelliteCutPantsPlane
open private logTime logTime_local
  from ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialEndPantsLocal

/-- The original torus angle and height corresponding to a parameter in the open
exterior wall strip (Paper X, lines 864–883). -/
def wallParam (b : Bool) (x : outerStripDomain b) : Circle × outsideHeights :=
  (rimAngleDiffeomorph b x.val.1,x.val.2)

private theorem wallStrip_place (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) (x : outerStripDomain b) :
    (stripHomeomorph p hp n b (wallStrip b x)).val =
      placementHomeomorph p hp n (wallQ (wallParam b x).1 (outsideHeight x.val.2)) := by
  apply (placementHomeomorph p hp n).symm.injective
  apply Subtype.ext
  rw [strip_coordinates,Homeomorph.symm_apply_apply]
  have h := trace_on_outer x.val.2.val ⟨x.val.2.property.1.le,x.val.2.property.2.le⟩
  have hr : (openRimParam (wallStrip b x).val.2).val.1 = 1 := Subtype.ext (congrArg Prod.fst h)
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (congrArg Prod.snd h))
  rw [hr,halfAnnulus_outer]
  have hR := (radius_disk_eq b x.val.1).mpr (((slope_order b x.val.1).2).mpr x.property.le)
  change ray b x.val.1 (outerRadius b x.val.1) = 2*(ray b x.val.1 (diskRadius b x.val.1)/2)
  rw [hR]
  ring

/-- The standard planar pair-of-pants coordinate of the unrounded open exterior wall
strip (Paper X, lines 652–656 and 868–883). -/
def outerStripPants (b : Bool) (x : outerStripDomain b) : planarPants :=
  ProductBar.pantsMobius (sectorPantsDiffeomorph (stripPlane b (wallStrip b x)))

private def shiftHalf : ℝ ≃ₘ[ℝ] ℝ where
  toFun t := t-1/2
  invFun t := t+1/2
  left_inv t := by simp
  right_inv t := by simp
  contMDiff_toFun := (contDiff_id.sub contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff

/-- The map from the open exterior wall strip into the standard punctured-plane model
of the pair of pants is a local diffeomorphism (Paper X, lines 652–656 and 868–883). -/
theorem outerStripPants_local (b : Bool) :
    IsLocalDiffeomorph cyl 𝓘(ℝ,ℂ) ∞ (outerStripPants b) := by
  intro x
  have hT := ((isLocalDiffeomorph_subtype_val x.val.2).comp
    (hg := shiftHalf.isLocalDiffeomorph _)).comp
      (hg := logTime_local (wallStrip b x).val.2.property)
  have hc := (isLocalDiffeomorph_subtype_val («I» := cyl) x).comp
    (hg := ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph x.val.1).prodMap hT)
  have hp := hc.comp (hg := isLocalDiffeomorph_polar (V := ℂ) _)
  let d : ℂ ≃ₘ[ℝ] ℂ :=
    if b then (ContinuousLinearEquiv.neg ℝ : ℂ ≃L[ℝ] ℂ).toDiffeomorph
    else Diffeomorph.refl _ _ _
  have he : (fun y : outerStripDomain b ↦ (stripPlane b (wallStrip b y)).val) =
      d ∘ TauCeti.polar ∘
        Prod.map (id : Circle → Circle) (logTime ∘ shiftHalf ∘ Subtype.val) ∘ Subtype.val := by
    funext y
    let t := (wallStrip b y).val.2
    have hr : 0 < (2+t.val)/(2-t.val) :=
      div_pos (by linarith [t.property.1]) (by linarith [t.property.2])
    change ((endRadius t : ℝ) : ℂ)*(markedAngle b y.val.1 : ℂ) =
      d (Real.exp ((1+Real.log ((2+t.val)/(2-t.val)))-1) • (y.val.1 : ℂ))
    rw [add_sub_cancel_left,Real.exp_log hr,Complex.real_smul]
    cases b <;> simp [d,markedAngle,endRadius,t]
  have hP : IsLocalDiffeomorphAt cyl 𝓘(ℝ,ℂ) ∞ (fun y ↦ (stripPlane b (wallStrip b y)).val) x :=
    he.symm ▸ hp.comp (hg := d.isLocalDiffeomorph _)
  have hS : IsLocalDiffeomorphAt cyl 𝓘(ℝ,ℂ) ∞ (fun y ↦ stripPlane b (wallStrip b y)) x :=
    IsLocalDiffeomorphAt.of_comp_left (f := Subtype.val) hP (isLocalDiffeomorph_subtype_val _)
      (IsInducing.subtypeVal.continuousAt_iff.mpr hP.contMDiffAt.continuousAt)
  exact (hS.comp (hg := sectorPantsDiffeomorph.isLocalDiffeomorph _)).comp
    (hg := ProductBar.pantsMobius.isLocalDiffeomorph _)

private theorem roundedChart_wall_symm (p : ℕ) (hp : Odd p) (n : ℤ) (s : I) (b : Bool)
    (x : outerStripDomain b) :
    (roundedChart p hp n s b).symm (outerStripPants b x).val =
      physicalAmbient p hp n s
        (placementHomeomorph p hp n (wallQ (wallParam b x).1 (outsideHeight x.val.2))) := by
  change physicalAmbient p hp n s ((planarChart p hp n b).symm _) = _
  rw [planarChart_symm_apply,← wallStrip_place]
  apply congrArg (physicalAmbient p hp n s)
  apply congrArg Subtype.val
  apply (planarEquiv p hp n b).injective
  simp [planarEquiv,outerStripPants]

private theorem wallParam_local (b : Bool) (x : outerStripDomain b) :
    IsLocalDiffeomorphAt cyl cyl ∞ (wallParam b) x :=
  (isLocalDiffeomorph_subtype_val x).comp
    (hg := ((rimAngleDiffeomorph b).isLocalDiffeomorph x.val.1).prodMap
      ((Diffeomorph.refl 𝓘(ℝ,ℝ) outsideHeights ∞).isLocalDiffeomorph _))

attribute [local irreducible] radialPhysicalBoundary radialOuterWall roundedChart

private def placedPants (p : ℕ) (hp : Odd p) (n : ℤ) (s : I) (b : Bool) (z : planarPants) :=
  (physicalBoundary p hp).symm
    (radialPhysicalBoundary p hp n s ((roundedChart p hp n s b).symm z.val))

private theorem placedPants_wall (p : ℕ) (hp : Odd p) (n : ℤ) (s : I) (b : Bool)
    (x : outerStripDomain b) :
    placedPants p hp n s b (outerStripPants b x) = radialOuterWall p hp n s (wallParam b x) := by
  apply Subtype.ext
  apply (physicalBar p hp).injective
  change ((physicalBoundary p hp) ((physicalBoundary p hp).symm _)).val = _
  rw [Homeomorph.apply_symm_apply,roundedChart_wall_symm]
  exact radialOuterWall_place p hp n s (wallParam b x)

private theorem placedPants_wall_local (p : ℕ) (hp : Odd p) (n : ℤ) (s : I) (b : Bool)
    (x : outerStripDomain b) :
    IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) (𝓡 2) ∞ (placedPants p hp n s b) (outerStripPants b x) := by
  have he : placedPants p hp n s b ∘ outerStripPants b = radialOuterWall p hp n s ∘ wallParam b :=
    funext (placedPants_wall p hp n s b)
  exact IsLocalDiffeomorphAt.of_comp_right (he.symm ▸ (wallParam_local b x).comp
    (hg := radialOuterWall_local p hp n s _)) (outerStripPants_local b x)

/-- Given a marked homeomorphism with the radial physical exterior collar formula, a
point in either open half-collar whose pants coordinate belongs to the strict exterior
wall strip maps to the wound torus coordinate. The homeomorphism is a local
diffeomorphism in the collar coordinates there (Paper X, lines 652–656 and 864–883). -/
theorem radialMarkedCollar_outer_local (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp))
    (hH : ∀ x : Circle × ℝ, physicalBar p hp (H (cuffInclusion 2 x)).val =
      (radialPhysicalBoundary p hp n s (polarCollar p hp n s x)).val)
    (i : Fin 2) (x : Circle × ℝ) (hx : x ∈ (cuffToPants i 2).source)
    (v : outerStripDomain (decide (i=1))) (hv : cuffToPants i 2 x = outerStripPants _ v) :
    H (cuffInclusion 2 x) = radialOuterWall p hp n s (wallParam _ v) ∧
      IsLocalDiffeomorphAt cyl (𝓡 2) ∞ (fun y ↦ H (cuffInclusion 2 y)) x := by
  let b := decide (i=1)
  have he (y) (hy : y ∈ (cuffToPants i 2).source) :
      H (cuffInclusion 2 y) = placedPants p hp n s b (cuffToPants i 2 y) := by
    apply Subtype.ext
    apply (physicalBar p hp).injective
    rw [hH,polarCollar_standard p hp n s i y hy]
    exact (congrArg Subtype.val ((physicalBoundary p hp).apply_symm_apply
      (radialPhysicalBoundary p hp n s
        ((roundedChart p hp n s b).symm (cuffToPants i 2 y).val)))).symm
  refine ⟨(he x hx).trans (hv.symm ▸ placedPants_wall p hp n s b v),?_⟩
  let C : PartialDiffeomorph cyl 𝓘(ℝ,ℂ) (Circle × ℝ) planarPants ∞ := {
    toPartialEquiv := (cuffToPants i 2).toPartialEquiv
    open_source := (cuffToPants i 2).open_source
    open_target := (cuffToPants i 2).open_target
    contMDiffOn_toFun := cuffToPants_smooth i 2
    contMDiffOn_invFun := cuffToPants_symm_smooth i 2 }
  have hC : IsLocalDiffeomorphAt cyl 𝓘(ℝ,ℂ) ∞ (cuffToPants i 2) x :=
    C.isLocalDiffeomorphAt _ _ _ hx
  have hp' : IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) (𝓡 2) ∞ (placedPants p hp n s b) (cuffToPants i 2 x) :=
    hv.symm ▸ placedPants_wall_local p hp n s b v
  apply (hC.comp (hg := hp')).congr_of_eventuallyEq
  filter_upwards [(cuffToPants i 2).open_source.mem_nhds hx] with y hy
  exact he y hy

/-- The phase `-I` on the central cuff in the standard separating collar model
(Paper X, lines 652–656 and 868–883). -/
def centralPhase : Circle := ⟨-Complex.I,mem_sphere_zero_iff_norm.mpr (by simp)⟩

/-- The middle height of the complementary open annulus (Paper X, lines 864–883). -/
def rimHeight : outsideHeights := ⟨1/2, by constructor <;> norm_num⟩

/-- The meridian path at the middle height through the positive-angle endpoint of
the separating chord on the radius-two rim (Paper X, lines 864–883). -/
def nativeRay (r : ℝ) : Circle × outsideHeights := (Circle.exp (aperture*r),rimHeight)
private def halfAngle (r : ℝ) : ℝ := aperture*(SectorCollapse.collapse (r,0)).1/2
private def reciprocalCurve (a : ℝ) : Circle × ℝ :=
  (centralPhase*Circle.exp a,-Real.sin a/(1-3*Real.sin a))

private theorem halfAngle_zero : halfAngle 1 = 0 := by
  have h : SectorCollapse.collapse ((1:ℝ),0) = 0 :=
    (SectorCollapse.collapse_eq_zero _).mpr (by simp [Prod.norm_def])
  simp [halfAngle,h]

private theorem halfAngle_deriv : HasDerivAt halfAngle 0 1 := by
  have hc := sectorCollapse_deriv_curve (q := fun r : ℝ ↦ (r,(0:ℝ))) (by fun_prop)
    (a := 1) (by simp)
  have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 1 hc
  unfold halfAngle
  simpa [Function.comp_def] using (h.const_mul aperture).div_const 2

private theorem reciprocalCurve_value (a : ℝ) :
    ((2*Real.sin a : ℝ):ℂ)*((reciprocalCurve a).1 : ℂ) = 1-(Circle.exp (2*a) : ℂ) := by
  change _ * ((-Complex.I) * (Circle.exp a : ℂ)) = _
  rw [show 2*a=a+a by ring,Circle.exp_add,Circle.coe_mul,Circle.coe_exp]
  push_cast
  rw [Complex.two_sin]
  rw [neg_mul,Complex.exp_neg]
  field_simp [Complex.exp_ne_zero]
  linear_combination (by norm_num : Complex.I^2 = -1) * (Complex.exp ((a:ℂ)*Complex.I)^2-1)

open private aperture_lt cos_aperture from ExoticS4.Paper.Manifold.SatelliteCutPantsPlane
open private small_window map_slit read_map from ExoticS4.Paper.Manifold.SatelliteSectorPlane

private theorem nativeRay_place (p : ℕ) (hp : Odd p) (n : ℤ) (s : I) (r : ℝ)
    (hr : 1 < r) (hrπ : aperture * r < Real.pi) (hsmall : Real.sin (halfAngle r) < 1 / 3)
    (ha : 0 < Real.sin (halfAngle r)) :
    (radialPhysicalBoundary p hp n s
      (polarCollar p hp n s (reciprocalCurve (halfAngle r)))).val =
      physicalBar p hp (radialOuterWall p hp n s (nativeRay r)).val := by
  let a := halfAngle r
  let v : outerStripDomain false := ⟨nativeRay r,by
    change (Circle.exp (aperture*r) : ℂ).re < 1/4
    rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_re,← cos_aperture]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi aperture_pos.le hrπ.le (by nlinarith [aperture_pos])⟩
  have hV : wallParam false v = nativeRay r := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change ray false _ (diskRadius false _)/2 = _
    simp [ray,diskRadius,EndPantsAnnuli.center,v]
  have hZ : (outerStripPants false v).val = (1-(Circle.exp (2*a) : ℂ))⁻¹ := by
    change (1-sectorCollapse (stripPlane false (wallStrip false v)).val)⁻¹ = _
    have hs : (stripPlane false (wallStrip false v)).val = sectorMap (r,0) := by
      change ((endRadius _ : ℝ):ℂ)*(markedAngle false (nativeRay r).1 : ℂ) = _
      simp [nativeRay,endRadius,markedAngle,wallStrip,v,rimHeight,sectorMap]
    rw [hs,sectorCollapse,ite_eq_left (map_slit (x := (r,0)) (by
      change |aperture*r| < Real.pi
      rwa [abs_of_pos (mul_pos aperture_pos (by linarith))]))]
    rw [read_map (x := (r,0)) (by
      change |aperture*r| < Real.pi
      rwa [abs_of_pos (mul_pos aperture_pos (by linarith))])]
    simp [sectorMap,SectorCollapse.collapse,a,halfAngle]
    congr 1
    ring
  have ht : (reciprocalCurve a).2 < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr ha) (by linarith)
  have hrad : 2*|(reciprocalCurve a).2|/(1+3*|(reciprocalCurve a).2|) = 2*Real.sin a := by
    rw [abs_of_neg ht]
    change 2*(-(-Real.sin a/(1-3*Real.sin a)))/(1+3*(-(-Real.sin a/(1-3*Real.sin a)))) = _
    have hd : 0 < 1-3*Real.sin a := by linarith
    rw [neg_div,neg_neg]
    have he : 1+3*(Real.sin a/(1-3*Real.sin a)) = 1/(1-3*Real.sin a) := by field_simp; ring
    rw [he]
    field_simp [hd.ne',show 1-Real.sin a*3 ≠ 0 by linarith]
  change (radialPhysicalBoundary p hp n s
    (polarCollar p hp n s ((reciprocalCurve a).1,(reciprocalCurve a).2))).val = _
  rw [polarCollar_apply_ne_zero _ _ _ _ _ ht.ne,decide_eq_false ht.not_gt,
    ite_eq_right ht.not_gt,hrad,reciprocalCurve_value,← hZ,roundedChart_wall_symm]
  rw [← hV]
  exact radialOuterWall_place p hp n s (wallParam false v)

private theorem reciprocalCurve_smooth : ContMDiffAt 𝓘(ℝ,ℝ) cyl ∞ reciprocalCurve 0 := by
  apply ContMDiffAt.prodMk
  · exact contMDiffAt_const.mul contMDiff_circleExp.contMDiffAt
  · apply ContDiffAt.contMDiffAt
    change ContDiffAt ℝ ∞ (fun a : ℝ ↦ -Real.sin a/(1-3*Real.sin a)) 0
    fun_prop (disch := norm_num)

private theorem halfAngle_pos {r : ℝ} (hr : 1 < r) : 0 < halfAngle r := by
  have hw := (SectorCollapse.weight_pos_iff (r,0)).mpr
    (by simp [Prod.norm_def,abs_of_pos (by linarith : 0 < r),hr])
  change 0 < aperture * (SectorCollapse.weight (r,0)*r)/2
  exact div_pos (mul_pos aperture_pos (mul_pos hw (by linarith))) (by norm_num)

private theorem nativeRay_cont : Continuous nativeRay :=
  (Circle.exp.continuous.comp (continuous_const.mul continuous_id)).prodMk continuous_const

private theorem nativeRay_germ (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp))
    (hH : ∀ x : Circle × ℝ, physicalBar p hp (H (cuffInclusion 2 x)).val =
      (radialPhysicalBoundary p hp n s (polarCollar p hp n s x)).val) :
    (fun r ↦ H (cuffInclusion 2 (reciprocalCurve (halfAngle r)))) =ᶠ[𝓝[>] 1]
      fun r ↦ radialOuterWall p hp n s (nativeRay r) := by
  have hA := halfAngle_deriv.continuousAt
  have hπ : ∀ᶠ r : ℝ in 𝓝 1, aperture*r < Real.pi :=
    (continuous_const.mul continuous_id).continuousAt.eventually_lt_const
      (by change aperture*1 < Real.pi; rw [mul_one]; exact aperture_lt)
  have hsmall : ∀ᶠ r : ℝ in 𝓝 1, Real.sin (halfAngle r) < 1/3 :=
    (Real.continuous_sin.continuousAt.comp hA).eventually_lt_const
      (by change Real.sin (halfAngle 1) < 1/3; rw [halfAngle_zero]; norm_num)
  have hlt : ∀ᶠ r : ℝ in 𝓝 1, halfAngle r < Real.pi :=
    hA.eventually_lt_const (by rw [halfAngle_zero]; exact Real.pi_pos)
  filter_upwards [self_mem_nhdsWithin, hπ.filter_mono nhdsWithin_le_nhds,
    hsmall.filter_mono nhdsWithin_le_nhds,hlt.filter_mono nhdsWithin_le_nhds] with r hr hπ hs hl
  apply Subtype.ext
  apply (physicalBar p hp).injective
  rw [hH]
  exact nativeRay_place p hp n s r hr hπ hs (Real.sin_pos_of_pos_of_lt_pi (halfAngle_pos hr) hl)

private theorem central_value (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp))
    (hH : ∀ x : Circle × ℝ, physicalBar p hp (H (cuffInclusion 2 x)).val =
      (radialPhysicalBoundary p hp n s (polarCollar p hp n s x)).val) :
    H (cuffInclusion 2 (reciprocalCurve 0)) = radialOuterWall p hp n s (nativeRay 1) := by
  have hA : Tendsto halfAngle (𝓝[>] 1) (𝓝 0) :=
    halfAngle_zero ▸ halfAngle_deriv.continuousAt.continuousWithinAt
  have hL := H.continuous.continuousAt.tendsto.comp
    ((isOpenEmbedding_cuffInclusion 2).continuous.continuousAt.tendsto.comp
      (reciprocalCurve_smooth.continuousAt.tendsto.comp hA))
  have hR := ((radialOuterWall_local p hp n s (nativeRay 1)).contMDiffAt.continuousAt.comp
    nativeRay_cont.continuousAt).continuousWithinAt (s := Ioi 1)
  exact tendsto_nhds_unique (hL.congr' (nativeRay_germ p hp n s H hH)) hR

/-- Given a marked homeomorphism with the radial physical exterior collar formula,
its value at phase `-I` and depth zero is the positive-angle endpoint of the
separating chord at middle height. The exterior collar map is not differentiable
there for any winding or rounding parameter. The obstruction concerns the reciprocal
collar used to model the separating curve (Paper X, lines 652–656 and 864–883). -/
theorem radialMarkedCollar_central_obstruction (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp))
    (hH : ∀ x : Circle × ℝ, physicalBar p hp (H (cuffInclusion 2 x)).val =
      (radialPhysicalBoundary p hp n s (polarCollar p hp n s x)).val) :
    H (cuffInclusion 2 (centralPhase,0)) = radialOuterWall p hp n s (nativeRay 1) ∧
      ¬ MDifferentiableAt cyl (𝓡 2) (fun x ↦ H (cuffInclusion 2 x)) (centralPhase,0) := by
  have h0 : reciprocalCurve 0 = (centralPhase,0) := by simp [reciprocalCurve]
  have hval := central_value p hp n s H hH
  rw [← h0]
  refine ⟨hval,?_⟩
  intro hd
  let L := radialOuterWall_local p hp n s (nativeRay 1)
  let F (a : ℝ) : ℝ := ((L.localInverse (H (cuffInclusion 2 (reciprocalCurve a)))).1 : ℂ).re
  have hI := L.localInverse_isLocalDiffeomorphAt.contMDiffAt.mdifferentiableAt (by simp)
  have hg := hd.comp 0 (reciprocalCurve_smooth.mdifferentiableAt (by simp))
  rw [← hval] at hI
  have hG := hI.comp 0 hg
  have hre : ContMDiff cyl 𝓘(ℝ,ℝ) ∞ (fun y : Circle × outsideHeights ↦ (y.1 : ℂ).re) :=
    Complex.reCLM.contDiff.contMDiff.comp (contMDiff_coe_sphere.comp contMDiff_fst)
  have hF : DifferentiableAt ℝ F 0 :=
    ((hre.mdifferentiable (by simp) _).comp 0 hG).differentiableAt
  have hm : HasDerivAt (F ∘ halfAngle) 0 1 := by
    have hh := (halfAngle_zero.symm ▸ hF.hasDerivAt).comp 1 halfAngle_deriv
    simpa using hh
  have he : F ∘ halfAngle =ᶠ[𝓝[>] 1] fun r : ℝ ↦ Real.cos (aperture*r) := by
    have ht : ∀ᶠ r : ℝ in 𝓝 1, nativeRay r ∈ L.localInverse.target :=
      nativeRay_cont.continuousAt.preimage_mem_nhds
        (L.localInverse.open_target.mem_nhds L.localInverse_mem_target)
    filter_upwards [nativeRay_germ p hp n s H hH,ht.filter_mono nhdsWithin_le_nhds] with r hr hrt
    change ((L.localInverse (H (cuffInclusion 2 (reciprocalCurve (halfAngle r))))).1 : ℂ).re = _
    rw [hr,L.localInverse_left_inv hrt]
    exact Complex.exp_ofReal_mul_I_re _
  have hbase : (F ∘ halfAngle) 1 = Real.cos (aperture*1) := by
    change ((L.localInverse (H (cuffInclusion 2 (reciprocalCurve (halfAngle 1))))).1 : ℂ).re = _
    rw [halfAngle_zero,hval,L.localInverse_left_inv L.localInverse_mem_target]
    exact Complex.exp_ofReal_mul_I_re _
  have hD := ((hasDerivAt_id (1:ℝ)).const_mul aperture).cos
  have hEq := (uniqueDiffWithinAt_Ioi (1:ℝ)).eq_deriv _
    (hm.hasDerivWithinAt.congr_of_eventuallyEq he.symm hbase.symm) hD.hasDerivWithinAt
  have hs := Real.sin_pos_of_pos_of_lt_pi aperture_pos aperture_lt
  have hzero : 0 = -Real.sin aperture * aperture := by
    simpa only [id_eq, mul_one] using hEq
  exact (mul_ne_zero (neg_ne_zero.mpr hs.ne') aperture_pos.ne') hzero.symm

/-- There is a marked homeomorphism with the prescribed cuff and exterior collar
placement formulas. Its exterior collar map is a local diffeomorphism on both strict
exterior wall overlaps and is not differentiable at the central cuff point with
phase `-I` and depth zero (Paper X, lines 652–656 and 864–883). -/
theorem exists_intrinsicRadialStandardBoundary_exterior (p : ℕ) (hp : Odd p) (n : ℤ) (s : I) :
    ∃ H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp),
      (∀ r w, physicalBar p hp (H (markedCuff r w)).val =
        (threeCuffs p hp n s r (modelCuffPhase p hp n r w)).val) ∧
      (∀ x : Circle × ℝ, physicalBar p hp (H (cuffInclusion 2 x)).val =
        (radialPhysicalBoundary p hp n s (polarCollar p hp n s x)).val) ∧
      (∀ (i : Fin 2) (x : Circle × ℝ), x ∈ (cuffToPants i 2).source →
        ∀ v : outerStripDomain (decide (i=1)), cuffToPants i 2 x = outerStripPants _ v →
          H (cuffInclusion 2 x) = radialOuterWall p hp n s (wallParam _ v) ∧
            IsLocalDiffeomorphAt cyl (𝓡 2) ∞ (fun y ↦ H (cuffInclusion 2 y)) x) ∧
      H (cuffInclusion 2 (centralPhase,0)) = radialOuterWall p hp n s (nativeRay 1) ∧
        ¬ MDifferentiableAt cyl (𝓡 2) (fun x ↦ H (cuffInclusion 2 x)) (centralPhase,0) := by
  obtain ⟨_,_,h⟩ := exists_intrinsicRadialStandardBoundary p hp n
  obtain ⟨H,_,hc,he⟩ := h s
  exact ⟨H,hc,he,radialMarkedCollar_outer_local p hp n s H he,
    radialMarkedCollar_central_obstruction p hp n s H he⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
