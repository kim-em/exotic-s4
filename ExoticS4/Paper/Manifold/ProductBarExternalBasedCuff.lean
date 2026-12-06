/-
The positive external cuff of the rounded product bar.
-/
module

public import ExoticS4.Paper.Manifold.ProductBarBasedCuffs

import all ExoticS4.Paper.Manifold.ProductBarBasedCuffs
import all ExoticS4.Paper.Manifold.ProductBarCore
import all ExoticS4.Paper.Manifold.ProductBarPuncture
import all ExoticS4.Paper.Manifold.ProductBarCut
import all TauCeti.Topology.Circle.Degree.Square
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.Geometry.Manifold.Boundary.Collar.Interior
import TauCeti.Geometry.Manifold.Boundary.Invariance

/-!
# The external cuff and the round puncture meridian

The height-zero external cuff of the rounded product bar is a round circle in
the half-angle disk (X l.624–632). Its collar push at depth one half and its
radial push into the middle slice give the same oriented free loop in the
rounded interior. The round loop has the same positive winding as the small
square meridian. Together the two comparisons give a basing path that reads
the external cuff as the commutator in the marked free group (X l.720–721).
-/

public section

open Set Topology
open scoped Manifold ContDiff unitInterval commutatorElement
open TauCeti.EuclideanHalfSpace

namespace ExoticS4.KnotBar.ProductBar

noncomputable section

/-- The half-angle radius of the height-zero external cuff. -/
private abbrev externalCutRadius := Real.sqrt (1 / 2 : ℝ)

private def hoopDisk (r : ℝ) (hr : 0 ≤ r) (h : r < Real.sqrt 2) (u : Circle) : roundDiskOpen :=
  ⟨r • (u : ℂ), by
    change r • (u : ℂ) ∈ Metric.ball 0 (Real.sqrt 2)
    rwa [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr, Circle.norm_coe, mul_one]⟩

private theorem hoopDisk_radiusSq (r : ℝ) (hr : 0 ≤ r) (h : r < Real.sqrt 2) (u : Circle) :
    torusRadiusSq (punctureDiskDiffeomorph.symm (hoopDisk r hr h u)).val = r ^ 2 := by
  let z := hoopDisk r hr h u
  rw [← punctureDiskHomeomorph_norm_sq, ← punctureDiskDiffeomorph_apply,
    Diffeomorph.apply_symm_apply]
  change ‖r • (u : ℂ)‖ ^ 2 = r ^ 2
  rw [norm_smul, Real.norm_of_nonneg hr, Circle.norm_coe, mul_one]

private def planarHoop (r : ℝ) (hr : 0 ≤ r) (h : r < Real.sqrt 2) (u : Circle) : Ambient :=
  ((punctureDiskDiffeomorph.symm (hoopDisk r hr h u)).val, 0)

private theorem planarHoop_continuous {r : ℝ} (hr : 0 ≤ r) (h : r < Real.sqrt 2) :
    Continuous (planarHoop r hr h) := by
  have hc : Continuous (fun u : Circle ↦ (u : ℂ)) := continuous_subtypeVal
  have h₁ : Continuous (fun u : Circle ↦ r • (u : ℂ)) :=
    (continuous_const : Continuous (fun _ : Circle ↦ r)).smul hc
  have h₂ : Continuous (hoopDisk r hr h) := h₁.subtype_mk _
  exact (continuous_subtypeVal.comp (punctureDiskDiffeomorph.symm.continuous.comp h₂)).prodMk
    continuous_const

private theorem planarHoop_equation (r : ℝ) (hr : 0 ≤ r) (h : r < Real.sqrt 2) (u : Circle) :
    coreEquation (planarHoop r hr h u) = 1 / 2 - r ^ 2 := by
  change 0 ^ 2 + 1 / 2 -
    torusRadiusSq (punctureDiskDiffeomorph.symm (hoopDisk r hr h u)).val = _
  rw [hoopDisk_radiusSq]
  ring

/-- The positive round meridian in the middle slice of the product bar (X l.624–632). -/
private def roundMiddleCircle (r : ℝ) (hr : externalCutRadius < r) (h : r < Real.sqrt 2) :
    C(Circle, roundedInterior) where
  toFun u := ⟨planarHoop r ((Real.sqrt_nonneg _).trans hr.le) h u, by
    change coreEquation _ < 0
    rw [planarHoop_equation]
    apply sub_neg.mpr
    simpa [externalCutRadius, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
      (sq_lt_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hr.le)).mpr hr⟩
  continuous_toFun := (planarHoop_continuous _ _).subtype_mk _

private def externalCuffCore : C(Circle, roundedCore) :=
  ⟨fun u ↦ (externalCuff u).val, continuous_subtypeVal.comp externalCuff.continuous⟩

private def externalDepthCore (t : unitInterval) (u : Circle) : roundedCore :=
  roundedCoreCollar (externalCuff u, coreDepth t)

private theorem externalDepthCore_continuous :
    Continuous (fun p : unitInterval × Circle ↦ externalDepthCore p.1 p.2) :=
  roundedCoreCollar.continuous.comp ((externalCuff.continuous.comp continuous_snd).prodMk
    (coreDepth_continuous.comp continuous_fst))

private def externalDepthInterior (u : Circle) : roundedInterior :=
  ⟨(externalDepthCore 1 u).val, by
    have h := (roundedCoreCollar.apply_mem_interior_iff
      (externalCuff u, coreDepth 1)).2 (coreDepth_ne_zero one_ne_zero)
    exact (Set.ext_iff.mp roundedCore_interior _).mp h⟩

/-- The external cuff through the whole-core collar at depth one half (X l.624–632). -/
def externalCuffAtDepth : C(Circle, roundedInterior) where
  toFun := externalDepthInterior
  continuous_toFun :=
    ((continuous_subtypeVal : Continuous (Subtype.val : roundedCore → Ambient)).comp
      (externalDepthCore_continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk
        (fun u ↦ (externalDepthInterior u).property)

private def roundedInteriorInclusion : C(roundedInterior, roundedCore) where
  toFun p := ⟨p.val, show coreEquation p.val ≤ 0 from p.property.le⟩
  continuous_toFun := continuous_subtypeVal.subtype_mk _

private def depthHomotopy : externalCuffCore.Homotopy
    (roundedInteriorInclusion.comp externalCuffAtDepth) where
  toFun p := externalDepthCore p.1 p.2
  continuous_toFun := externalDepthCore_continuous
  map_zero_left u := by simp [externalDepthCore, coreDepth_zero, externalCuffCore]
  map_one_left _ := rfl

private def radialTrackRadius (r : ℝ) (t : unitInterval) : ℝ :=
  externalCutRadius + t.val * (r - externalCutRadius)

private theorem radialTrackRadius_ge (r : ℝ) (hr : externalCutRadius < r) (t : unitInterval) :
    externalCutRadius ≤ radialTrackRadius r t :=
  le_add_of_nonneg_right (mul_nonneg t.property.1 (sub_nonneg.mpr hr.le))

private theorem radialTrackRadius_le (r : ℝ) (hr : externalCutRadius < r) (t : unitInterval) :
    radialTrackRadius r t ≤ r := by
  have h := mul_le_of_le_one_left (sub_nonneg.mpr hr.le) t.property.2
  dsimp [radialTrackRadius]
  linarith [h]

private def radialTrack (r : ℝ) (hr : externalCutRadius < r) (h : r < Real.sqrt 2)
    (p : unitInterval × Circle) : roundedCore :=
  let a := radialTrackRadius r p.1
  let ha := (Real.sqrt_nonneg _).trans (radialTrackRadius_ge r hr p.1)
  let hb := (radialTrackRadius_le r hr p.1).trans_lt h
  ⟨planarHoop a ha hb p.2, by
    change coreEquation _ ≤ 0
    rw [planarHoop_equation]
    apply sub_nonpos.mpr
    have he := (sq_le_sq₀ (Real.sqrt_nonneg _) ha).mpr (radialTrackRadius_ge r hr p.1)
    rwa [Real.sq_sqrt (by norm_num)] at he⟩

private theorem radialTrack_continuous (r : ℝ) (hr : externalCutRadius < r) (h : r < Real.sqrt 2) :
    Continuous (radialTrack r hr h) := by
  apply Continuous.subtype_mk
  have hf : Continuous (fun p : unitInterval × Circle ↦ radialTrackRadius r p.1) :=
    continuous_const.add ((continuous_subtypeVal.comp continuous_fst).mul continuous_const)
  exact (continuous_subtypeVal.comp (punctureDiskDiffeomorph.symm.continuous.comp
    ((hf.smul (continuous_subtypeVal.comp continuous_snd)).subtype_mk _))).prodMk continuous_const

private theorem radialTrack_zero (r : ℝ) (hr : externalCutRadius < r) (h : r < Real.sqrt 2)
    (u : Circle) :
    radialTrack r hr h (0, u) = externalCuffCore u := by
  obtain ⟨z, hz, he⟩ := externalCuffCollar_disk u 0
  rw [externalHeightDiffeomorph_zero_val, zero_pow (by decide), add_zero] at hz
  rw [externalCuffCollar_zero] at he
  have hrad : radialTrackRadius r 0 = externalCutRadius := by simp [radialTrackRadius]
  apply Subtype.ext
  apply Prod.ext
  · change (punctureDiskDiffeomorph.symm (hoopDisk _ _ _ u)).val = (externalCuff u).val.val.1
    rw [he]
    apply congrArg (fun w : roundDiskOpen ↦ (punctureDiskDiffeomorph.symm w).val)
    apply Subtype.ext
    exact (congrArg (fun a : ℝ ↦ a • (u : ℂ)) hrad).trans hz.symm
  · have hh := externalCuffCollar_height u 0
    rw [externalCuffCollar_zero, Real.arctan_zero, zero_div] at hh
    exact hh.symm

private theorem radialTrack_one (r : ℝ) (hr : externalCutRadius < r) (h : r < Real.sqrt 2)
    (u : Circle) :
    radialTrack r hr h (1, u) = roundedInteriorInclusion (roundMiddleCircle r hr h u) := by
  have he : radialTrackRadius r 1 = r := by simp [radialTrackRadius]
  apply Subtype.ext
  apply Prod.ext
  · change (punctureDiskDiffeomorph.symm (hoopDisk _ _ _ u)).val =
      (punctureDiskDiffeomorph.symm (hoopDisk _ _ _ u)).val
    exact congrArg (fun z : roundDiskOpen ↦ (punctureDiskDiffeomorph.symm z).val)
      (Subtype.ext (congrArg (fun a : ℝ ↦ a • (u : ℂ)) he))
  · rfl

private def radialHomotopy (r : ℝ) (hr : externalCutRadius < r) (h : r < Real.sqrt 2) :
    externalCuffCore.Homotopy (roundedInteriorInclusion.comp (roundMiddleCircle r hr h)) where
  toFun := radialTrack r hr h
  continuous_toFun := radialTrack_continuous r hr h
  map_zero_left := radialTrack_zero r hr h
  map_one_left := radialTrack_one r hr h

private def coreInteriorCoordinates :
    roundedInterior ≃ₜ (𝓡∂ 3).interior roundedCore where
  toFun p := ⟨roundedInteriorInclusion p,
    (Set.ext_iff.mp roundedCore_interior (roundedInteriorInclusion p)).mpr p.property⟩
  invFun q := ⟨q.val.val, (Set.ext_iff.mp roundedCore_interior q.val).mp q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := roundedInteriorInclusion.continuous.subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

private def roundedCoreEquiv : ContinuousMap.HomotopyEquiv roundedInterior roundedCore :=
  coreInteriorCoordinates.toHomotopyEquiv.trans
    (TauCeti.interiorHomotopyEquiv
      ((𝓡∂ 3).isClosed_boundary_of_finiteDimensional roundedCore).isCompact)

private theorem roundedCoreEquiv_toFun : roundedCoreEquiv.toFun = roundedInteriorInclusion := by
  apply ContinuousMap.ext
  intro p
  exact congrFun (TauCeti.coe_interiorHomotopyEquiv _) (coreInteriorCoordinates p)

/-- In the rounded interior the actual external cuff at depth one half is freely homotopic
to the positive round meridian of any larger radius within the half-angle disk. -/
private theorem externalCuffAtDepth_homotopic_round (r : ℝ) (hr : externalCutRadius < r)
    (h : r < Real.sqrt 2) :
    externalCuffAtDepth.Homotopic (roundMiddleCircle r hr h) := by
  let e := roundedCoreEquiv
  have hc : (e.toFun.comp externalCuffAtDepth).Homotopic
      (e.toFun.comp (roundMiddleCircle r hr h)) := by
    rw [roundedCoreEquiv_toFun]
    exact ⟨depthHomotopy.symm.trans (radialHomotopy r hr h)⟩
  have H := (ContinuousMap.Homotopic.refl e.invFun).comp hc
  have H₁ := e.left_inv.comp (ContinuousMap.Homotopic.refl externalCuffAtDepth)
  have H₂ := e.left_inv.comp (ContinuousMap.Homotopic.refl (roundMiddleCircle r hr h))
  simpa [ContinuousMap.comp_assoc] using H₁.symm.trans (H.trans H₂)

/-- The depth used for the marked cuff loops in the whole-core collar (X l.624–632). -/
def roundedCoreHalfDepth : normalIioOpens 1 := coreDepth 1

/-- The real normal coordinate of the marked cuff slice. -/
theorem roundedCoreHalfDepth_coordinate : roundedCoreHalfDepth.val.val 0 = 1 / 2 := by
  rw [← coe_homeomorphNormalIioOpens]
  change ((homeomorphNormalIioOpens 1)
    ((homeomorphNormalIioOpens 1).symm ⟨(1 : I).val / 2, _⟩)).val = 1 / 2
  rw [Homeomorph.apply_symm_apply]
  rfl

/-- The based self loop lies on the common half-depth slice with its original cuff
parametrization (X l.626–632). -/
theorem selfCuffAtDepth_val (b : Bool) (t : I) :
    (selfCuffAtDepth b t).val =
      (roundedCoreCollar (selfCuff b (Circle.expLoop t), roundedCoreHalfDepth)).val := by rfl

/-- The external loop lies on the common half-depth slice with its original cuff
parametrization (X l.624–632). -/
theorem externalCuffAtDepth_val (u : Circle) :
    (externalCuffAtDepth u).val =
      (roundedCoreCollar (externalCuff u, roundedCoreHalfDepth)).val := by rfl


/-- The positive based loop on the external cuff measured in the whole-core collar. -/
def externalCuffDepthLoop : Path (externalCuffAtDepth 1) (externalCuffAtDepth 1) :=
  Circle.expLoop.map externalCuffAtDepth.continuous

/-- The positive based round meridian in the central slice. -/
private def roundMiddleLoop (r : ℝ) (hr : externalCutRadius < r) (h : r < Real.sqrt 2) :
    Path (roundMiddleCircle r hr h 1) (roundMiddleCircle r hr h 1) :=
  Circle.expLoop.map (roundMiddleCircle r hr h).continuous

/-- The actual collar loop and the round puncture meridian agree with basing transported along
a path between their basepoints (X l.624–632, l.720–721). -/
private theorem externalCuffDepthLoop_based_round (r : ℝ) (hr : externalCutRadius < r)
    (h : r < Real.sqrt 2) :
    ∃ p : Path (roundMiddleCircle r hr h 1) (externalCuffAtDepth 1),
      ((roundMiddleLoop r hr h).trans p).Homotopic (p.trans externalCuffDepthLoop) := by
  let H := (externalCuffAtDepth_homotopic_round r hr h).symm.some
  refine Path.exists_trans_homotopic_trans_of_homotopicWith ⟨?_⟩
  exact { toFun := fun p ↦ H (p.1, Circle.expLoop p.2)
          continuous_toFun := H.continuous.comp
            (continuous_fst.prodMk (Circle.expLoop.continuous.comp continuous_snd))
          map_zero_left := fun t ↦ H.map_zero_left (Circle.expLoop t)
          map_one_left := fun t ↦ H.map_one_left (Circle.expLoop t)
          prop' := fun t ↦ congrArg (fun u ↦ H (t, u))
            (Circle.expLoop.source.trans Circle.expLoop.target.symm) }

/-! ### Winding of the square meridian -/

private def halfAngleAt (t : I) : oppositeCircle :=
  ⟨Circle.expLoop (shrinkCoord 1 t), by
    change Circle.expLoop (shrinkCoord 1 t) ≠ 1
    intro he
    rw [Circle.expLoop_apply] at he
    let s : ℝ := (shrinkCoord 1 t : ℝ)
    have hs : s = (t : ℝ) / 2 + 1 / 4 := by
      change (1 - (1 : ℝ) / 2) * (t : ℝ) + (1 : ℝ) / 4 = _
      ring
    have h1 : 2 * Real.pi * s ∈ Ioc 0 (2 * Real.pi) := by
      refine ⟨mul_pos (by positivity) (by linarith [hs, t.property.1]), ?_⟩
      exact mul_le_of_le_one_right (by positivity) (by linarith [hs, t.property.2])
    have h2 : 2 * Real.pi ∈ Ioc 0 (2 * Real.pi) := ⟨by positivity, le_rfl⟩
    have hh : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi) := by
      rw [he]
      simp
    have h := Circle.exp_injOn_Ioc (a := 0) (b := 2 * Real.pi) (by simp) h1 h2 hh
    have hs1 := (mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
      (h.trans (mul_one _).symm))
    linarith [hs, t.property.2]⟩

private theorem halfAngleAt_continuous : Continuous halfAngleAt := by
  apply Continuous.subtype_mk
  have h : Continuous (shrinkCoord 1) := by unfold shrinkCoord; fun_prop
  exact Circle.expLoop.continuous.comp h

private theorem halfAngleAt_zero : halfAngle (halfAngleAt 0) = 1 := by
  have h : ((halfAngleAt 0).val : ℂ) = Complex.I := by
    change (Circle.expLoop (shrinkCoord 1 0) : ℂ) = _
    rw [Circle.expLoop_apply, show 2 * Real.pi * shrinkCoord 1 0 = Real.pi / 2 by
      change 2 * Real.pi * ((1 - 1 / 2) * 0 + 1 / 4) = Real.pi / 2; ring]
    simp [Circle.coe_exp]
  simp [halfAngle, h]

private theorem halfAngleAt_one : halfAngle (halfAngleAt 1) = -1 := by
  have h : ((halfAngleAt 1).val : ℂ) = -Complex.I := by
    change (Circle.expLoop (shrinkCoord 1 1) : ℂ) = _
    rw [Circle.expLoop_apply, show 2 * Real.pi * shrinkCoord 1 1 = Real.pi + Real.pi / 2 by
      change 2 * Real.pi * ((1 - 1 / 2) * 1 + 1 / 4) = Real.pi + Real.pi / 2; ring]
    simp [Circle.coe_exp, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
  simp [halfAngle, h]

private def squareHalfAngle (y : Fin 2 → I) : ℂ :=
  ⟨halfAngle (halfAngleAt (y 0)), halfAngle (halfAngleAt (y 1))⟩

private theorem squareHalfAngle_continuous : Continuous squareHalfAngle := by
  have h := continuous_subtypeVal.comp (halfAngleHomeomorph.continuous.comp halfAngleAt_continuous)
  have h0 := h.comp (show Continuous (fun y : Fin 2 → I ↦ y 0) from continuous_apply 0)
  have h1 := h.comp (show Continuous (fun y : Fin 2 → I ↦ y 1) from continuous_apply 1)
  exact Complex.equivRealProdCLM.symm.continuous.comp (h0.prodMk h1)

private theorem squareHalfAngle_boundary {y : Fin 2 → I}
    (hy : y ∈ Cube.boundary (Fin 2)) :
    (squareHalfAngle y).re = -2 * (TauCeti.squareCenterOffset y).re ∧
        (squareHalfAngle y).re ≠ 0 ∨
      (squareHalfAngle y).im = -2 * (TauCeti.squareCenterOffset y).im ∧
        (squareHalfAngle y).im ≠ 0 := by
  obtain ⟨i, hi⟩ := hy
  fin_cases i
  · left
    change y 0 = 0 ∨ y 0 = 1 at hi
    rcases hi with hi | hi
    · norm_num [squareHalfAngle, hi, halfAngleAt_zero, TauCeti.squareCenterOffset]
    · norm_num [squareHalfAngle, hi, halfAngleAt_one, TauCeti.squareCenterOffset]
  · right
    change y 1 = 0 ∨ y 1 = 1 at hi
    rcases hi with hi | hi
    · norm_num [squareHalfAngle, hi, halfAngleAt_zero, TauCeti.squareCenterOffset]
    · norm_num [squareHalfAngle, hi, halfAngleAt_one, TauCeti.squareCenterOffset]

private theorem squareHalfAngle_ne_zero {y : Fin 2 → I}
    (hy : y ∈ Cube.boundary (Fin 2)) : squareHalfAngle y ≠ 0 := by
  intro h
  rcases squareHalfAngle_boundary hy with hp | hp
  · exact hp.2 (congrArg Complex.re h)
  · exact hp.2 (congrArg Complex.im h)

private theorem squareBoundary_coordinates (t : I) :
    (squareBoundary t).val =
      (TauCeti.squareBoundaryLoop t 0, TauCeti.squareBoundaryLoop t 1) := by
  let f : (Fin 2 → I) → I × I := fun y ↦ (y 0, y 1)
  have hf : Continuous f := (continuous_apply 0).prodMk (continuous_apply 1)
  change (squareBoundary.map continuous_subtypeVal) t =
    (TauCeti.squareBoundaryLoop.map hf) t
  congr 1
  simp only [squareBoundary, TauCeti.squareBoundaryLoop, Path.map_trans]
  rfl

private def halfAngleDirection (y : Fin 2 → I) : Circle :=
  Circle.exp (Complex.arg (squareHalfAngle y))

private theorem coe_halfAngleDirection {y : Fin 2 → I} (hy : y ∈ Cube.boundary (Fin 2)) :
    (halfAngleDirection y : ℂ) = squareHalfAngle y / ‖squareHalfAngle y‖ := by
  rw [halfAngleDirection, Circle.coe_exp, Complex.exp_arg_mul_I (squareHalfAngle_ne_zero hy)]

private theorem halfAngleDirection_continuousOn :
    ContinuousOn halfAngleDirection (Cube.boundary (Fin 2)) :=
  (Topology.IsInducing.subtypeVal.continuousOn_iff).2 <|
    (squareHalfAngle_continuous.continuousOn.div
      (Complex.continuous_ofReal.comp squareHalfAngle_continuous.norm).continuousOn
      (fun y hy ↦ by simpa using squareHalfAngle_ne_zero hy)).congr
        (fun y hy ↦ coe_halfAngleDirection hy)

private theorem halfAngleDirection_ne_centerDirection {y : Fin 2 → I}
    (hy : y ∈ Cube.boundary (Fin 2)) : halfAngleDirection y ≠ TauCeti.squareCenterDirection y := by
  intro hh
  have h := congrArg Subtype.val hh
  have hn := squareHalfAngle_ne_zero hy
  have hc := TauCeti.squareCenterOffset_ne_zero_of_mem hy
  have hs : squareHalfAngle y * ↑‖TauCeti.squareCenterOffset y‖ =
      TauCeti.squareCenterOffset y * ↑‖squareHalfAngle y‖ := by
    apply (div_eq_div_iff (by simpa using hn) (by simpa using hc)).mp
    exact (coe_halfAngleDirection hy).symm.trans
      (h.trans (TauCeti.coe_squareCenterDirection hc))
  have hpos : 0 < 2 * ‖TauCeti.squareCenterOffset y‖ + ‖squareHalfAngle y‖ := by
    positivity
  rcases squareHalfAngle_boundary hy with he | he
  · have hr := congrArg Complex.re hs
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hr
    rw [he.1] at hr
    have hz : (TauCeti.squareCenterOffset y).re *
        (2 * ‖TauCeti.squareCenterOffset y‖ + ‖squareHalfAngle y‖) = 0 := by
      linear_combination -hr
    exact he.2 (by rw [he.1, (mul_eq_zero.mp hz).resolve_right hpos.ne', mul_zero])
  · have hi := congrArg Complex.im hs
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at hi
    rw [he.1] at hi
    have hz : (TauCeti.squareCenterOffset y).im *
        (2 * ‖TauCeti.squareCenterOffset y‖ + ‖squareHalfAngle y‖) = 0 := by
      linear_combination -hi
    exact he.2 (by rw [he.1, (mul_eq_zero.mp hz).resolve_right hpos.ne', mul_zero])

private def halfAngleDirectionLoop :
    Path (halfAngleDirection ![0, 0]) (halfAngleDirection ![0, 0]) :=
  TauCeti.squareBoundaryLoop.map'
    (halfAngleDirection_continuousOn.mono TauCeti.range_squareBoundaryLoop_subset)

private theorem degree_halfAngleDirectionLoop : Circle.degree halfAngleDirectionLoop = 1 := by
  let γ := TauCeti.squareBoundaryLoop.map' (TauCeti.continuousOn_squareCenterDirection.mono
    TauCeti.range_squareBoundaryLoop_subset)
  have hγ : Circle.degree γ = 1 :=
    (TauCeti.squareBoundaryDegree_eq_degree TauCeti.continuousOn_squareCenterDirection).symm.trans
      TauCeti.squareBoundaryDegree_squareCenterDirection
  let δ := (Path.refl (-1 : Circle)).mul γ
  have hδ : Circle.degree δ = 1 := by simp [δ, hγ]
  rw [← hδ]
  apply Circle.degree_eq_of_forall_ne_neg
  intro t ht
  apply halfAngleDirection_ne_centerDirection
    (TauCeti.range_squareBoundaryLoop_subset (mem_range_self t))
  simpa [halfAngleDirectionLoop, δ, γ, Path.map', neg_mul] using ht

private abbrev puncturedRectangle : Set ℂ := {z | z.re ∈ axis ∧ z.im ∈ axis ∧ z ≠ 0}

private def rectangleToTorus (z : puncturedRectangle) : puncturedTorus :=
  ⟨((halfAngleHomeomorph.symm ⟨z.val.re, z.property.1⟩).val,
      (halfAngleHomeomorph.symm ⟨z.val.im, z.property.2.1⟩).val), by
    intro h
    apply z.property.2.2
    have hz : (-1 : Circle) ≠ 1 := by
      intro he
      have hi := congrArg (fun u : Circle ↦ (u : ℂ).re) he
      norm_num at hi
    let c : oppositeCircle := ⟨-1, hz⟩
    have hzero : halfAngle c = 0 := by simp [halfAngle, c]
    apply Complex.ext
    · have h₁ : halfAngleHomeomorph.symm ⟨z.val.re, z.property.1⟩ = c :=
        Subtype.ext (congrArg Prod.fst h)
      have hx := congrArg Subtype.val (halfAngleHomeomorph.right_inv ⟨z.val.re, z.property.1⟩)
      exact hx.symm.trans
        ((congrArg (fun u : oppositeCircle ↦ halfAngle u) h₁).trans hzero)
    · have h₂ : halfAngleHomeomorph.symm ⟨z.val.im, z.property.2.1⟩ = c :=
        Subtype.ext (congrArg Prod.snd h)
      have hx := congrArg Subtype.val (halfAngleHomeomorph.right_inv ⟨z.val.im, z.property.2.1⟩)
      exact hx.symm.trans
        ((congrArg (fun u : oppositeCircle ↦ halfAngle u) h₂).trans hzero)⟩

private theorem rectangleToTorus_continuous : Continuous rectangleToTorus := by
  apply Continuous.subtype_mk
  exact ((continuous_subtypeVal.comp (halfAngleHomeomorph.symm.continuous.comp
    ((Complex.continuous_re.comp continuous_subtypeVal).subtype_mk _))).prodMk
      (continuous_subtypeVal.comp (halfAngleHomeomorph.symm.continuous.comp
        ((Complex.continuous_im.comp continuous_subtypeVal).subtype_mk _))))

private theorem round_mem_puncturedRectangle (r : ℝ) (hr : 0 < r) (h : r < Real.sqrt 2)
    (u : Circle) : r • (u : ℂ) ∈ puncturedRectangle := by
  have hn : ‖r • (u : ℂ)‖ = r := by
    rw [norm_smul, Circle.norm_coe, Real.norm_of_nonneg hr.le, mul_one]
  exact ⟨abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt (hn.trans_lt h)),
    abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt (hn.trans_lt h)),
    fun he ↦ hr.ne' (by simpa [he] using hn.symm)⟩

/-- A circle in the half-angle coordinates, viewed inside the punctured torus. -/
private def rectangularMeridian (r : ℝ) (hr : 0 < r) (h : r < Real.sqrt 2) :
    C(Circle, puncturedTorus) where
  toFun u := rectangleToTorus ⟨r • (u : ℂ), round_mem_puncturedRectangle r hr h u⟩
  continuous_toFun := rectangleToTorus_continuous.comp
    (((continuous_const : Continuous (fun _ : Circle ↦ r)).smul
      (continuous_subtypeVal : Continuous (fun u : Circle ↦ (u : ℂ)))).subtype_mk _)

private def boundaryTrack (r : ℝ) (p : I × I) : ℂ :=
  let y := TauCeti.squareBoundaryLoop p.2
  (1 - (p.1 : ℝ)) • squareHalfAngle y + (p.1 : ℝ) • (r • (halfAngleDirection y : ℂ))

private theorem boundaryTrack_continuous (r : ℝ) : Continuous (boundaryTrack r) := by
  have hd : Continuous (fun t : I ↦ halfAngleDirection (TauCeti.squareBoundaryLoop t)) :=
    halfAngleDirection_continuousOn.comp_continuous TauCeti.squareBoundaryLoop.continuous
      (fun t ↦ TauCeti.range_squareBoundaryLoop_subset (mem_range_self t))
  exact (((continuous_const.sub continuous_subtypeVal).comp continuous_fst).smul
    (squareHalfAngle_continuous.comp
      (TauCeti.squareBoundaryLoop.continuous.comp continuous_snd))).add
    ((continuous_subtypeVal.comp continuous_fst).smul
      ((continuous_const : Continuous (fun _ : I × I ↦ r)).smul
        (continuous_subtypeVal.comp (hd.comp continuous_snd))))

private theorem affineAxis {x y : ℝ} (hx : x ∈ axis) (hy : y ∈ axis) (t : I) :
    (1 - (t : ℝ)) * x + (t : ℝ) * y ∈ axis := by
  exact convex_Ioo _ _ hx hy (sub_nonneg.mpr t.property.2) t.property.1 (by ring)

private theorem boundaryTrack_mem (r : ℝ) (hr : 0 < r) (h : r < Real.sqrt 2) (p : I × I) :
    boundaryTrack r p ∈ puncturedRectangle := by
  let y := TauCeti.squareBoundaryLoop p.2
  have hy := TauCeti.range_squareBoundaryLoop_subset (mem_range_self p.2)
  have hm := round_mem_puncturedRectangle r hr h (halfAngleDirection y)
  refine ⟨?_, ?_, ?_⟩
  · simpa [boundaryTrack, squareHalfAngle, Complex.real_smul, y] using
      affineAxis (halfAngle_mem (halfAngleAt (y 0))) hm.1 p.1
  · simpa [boundaryTrack, squareHalfAngle, Complex.real_smul, y] using
      affineAxis (halfAngle_mem (halfAngleAt (y 1))) hm.2.1 p.1
  · let s : ℝ := 1 - (p.1 : ℝ) + (p.1 : ℝ) * (r / ‖squareHalfAngle y‖)
    have hs : 0 < s := by
      have hpos : 0 < r / ‖squareHalfAngle y‖ :=
        div_pos hr (norm_pos_iff.mpr (squareHalfAngle_ne_zero hy))
      by_cases hz : (p.1 : ℝ) = 0
      · simp [s, hz]
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr p.1.property.2)
          (mul_pos (lt_of_le_of_ne p.1.property.1 (Ne.symm hz)) hpos)
    have he : boundaryTrack r p = s • squareHalfAngle y := by
      dsimp [boundaryTrack, s, y]
      rw [coe_halfAngleDirection hy]
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_mul, Complex.ofReal_div]
      ring
    rw [he]
    exact smul_ne_zero hs.ne' (squareHalfAngle_ne_zero hy)

private def squareToCircleTrack (r : ℝ) (hr : 0 < r) (h : r < Real.sqrt 2) :
    C(I × I, puncturedTorus) :=
  ⟨fun p ↦ rectangleToTorus ⟨boundaryTrack r p, boundaryTrack_mem r hr h p⟩,
    rectangleToTorus_continuous.comp ((boundaryTrack_continuous r).subtype_mk _)⟩

private theorem squareToCircleTrack_zero (r : ℝ) (hr : 0 < r) (h : r < Real.sqrt 2) (t : I) :
    squareToCircleTrack r hr h (0, t) = smallSquareLoop t := by
  have he : boundaryTrack r (0, t) = squareHalfAngle (TauCeti.squareBoundaryLoop t) := by
    simp [boundaryTrack]
  apply Subtype.ext
  change ((halfAngleHomeomorph.symm ⟨(boundaryTrack r (0, t)).re, _⟩).val,
    (halfAngleHomeomorph.symm ⟨(boundaryTrack r (0, t)).im, _⟩).val) =
    (project (shrink (1, squareBoundary t))).val
  apply Prod.ext
  · change (halfAngleHomeomorph.symm ⟨(boundaryTrack r (0, t)).re, _⟩).val =
      Circle.expLoop (shrinkCoord 1 (squareBoundary t).val.1)
    have hk : (⟨(boundaryTrack r (0, t)).re, (boundaryTrack_mem r hr h (0, t)).1⟩ : axis) =
        halfAngleHomeomorph (halfAngleAt ((squareBoundary t).val.1)) :=
      Subtype.ext (by
        change (boundaryTrack r (0, t)).re = halfAngle (halfAngleAt _)
        rw [congrArg Complex.re he, squareBoundary_coordinates]
        rfl)
    rw [hk, Homeomorph.symm_apply_apply]
    rfl
  · change (halfAngleHomeomorph.symm ⟨(boundaryTrack r (0, t)).im, _⟩).val =
      Circle.expLoop (shrinkCoord 1 (squareBoundary t).val.2)
    have hk : (⟨(boundaryTrack r (0, t)).im, (boundaryTrack_mem r hr h (0, t)).2.1⟩ : axis) =
        halfAngleHomeomorph (halfAngleAt ((squareBoundary t).val.2)) :=
      Subtype.ext (by
        change (boundaryTrack r (0, t)).im = halfAngle (halfAngleAt _)
        rw [congrArg Complex.im he, squareBoundary_coordinates]
        rfl)
    rw [hk, Homeomorph.symm_apply_apply]
    rfl

private theorem squareToCircleTrack_one (r : ℝ) (hr : 0 < r) (h : r < Real.sqrt 2) (t : I) :
    squareToCircleTrack r hr h (1, t) = rectangularMeridian r hr h (halfAngleDirectionLoop t) := by
  change rectangleToTorus ⟨boundaryTrack r (1, t), _⟩ =
    rectangleToTorus ⟨r • (halfAngleDirectionLoop t : ℂ), _⟩
  congr 1
  apply Subtype.ext
  simp [boundaryTrack, halfAngleDirectionLoop, Path.map']

private theorem squareToCircleTrack_endpoints (r : ℝ) (hr : 0 < r) (h : r < Real.sqrt 2) (t : I) :
    squareToCircleTrack r hr h (t, 0) = squareToCircleTrack r hr h (t, 1) := by
  change rectangleToTorus ⟨boundaryTrack r (t, 0), _⟩ =
    rectangleToTorus ⟨boundaryTrack r (t, 1), _⟩
  congr 1
  exact Subtype.ext (by simp [boundaryTrack])

private theorem halfAngleDirectionLoop_based (q : Path (halfAngleDirection ![0, 0]) 1) :
    (q.symm.trans (halfAngleDirectionLoop.trans q)).Homotopic Circle.expLoop := by
  rw [← Path.Homotopic.Quotient.eq]
  have hEq : Circle.fundamentalGroupMulEquiv 1
      (FundamentalGroup.fromPath (.mk (q.symm.trans (halfAngleDirectionLoop.trans q)))) =
      Circle.fundamentalGroupMulEquiv 1 (FundamentalGroup.fromPath (.mk Circle.expLoop)) := by
    rw [Circle.fundamentalGroupMulEquiv_fromPath, Circle.fundamentalGroupMulEquiv_fromPath,
      Circle.degree_symm_trans_trans, degree_halfAngleDirectionLoop, Circle.degree_expLoop]
  exact congrArg FundamentalGroup.toPath ((Circle.fundamentalGroupMulEquiv _).injective hEq)

/-- The round positive puncture loop in the torus, in the uncut half-angle coordinates. -/
private def rectangularMeridianLoop (r : ℝ) (hr : 0 < r) (h : r < Real.sqrt 2) :
    Path (rectangularMeridian r hr h 1) (rectangularMeridian r hr h 1) :=
  Circle.expLoop.map (rectangularMeridian r hr h).continuous

private theorem torusSquare_to_round (r : ℝ) (hr : 0 < r) (h : r < Real.sqrt 2) :
    ∃ p : Path smallSquareBase (rectangularMeridian r hr h 1),
      (smallSquareLoop.trans p).Homotopic ((p.trans (rectangularMeridianLoop r hr h))) := by
  let f := rectangularMeridian r hr h
  let d := halfAngleDirectionLoop.map f.continuous
  obtain ⟨p, hp⟩ := Path.exists_trans_homotopic_trans_of_homotopicWith
    (γ₀ := smallSquareLoop) (γ₁ := d) ⟨{
      toFun := squareToCircleTrack r hr h
      continuous_toFun := (squareToCircleTrack r hr h).continuous
      map_zero_left := squareToCircleTrack_zero r hr h
      map_one_left := squareToCircleTrack_one r hr h
      prop' := squareToCircleTrack_endpoints r hr h }⟩
  let q := PathConnectedSpace.somePath (x := halfAngleDirection ![0, 0]) (y := (1 : Circle))
  let q' := q.map f.continuous
  have hq := (halfAngleDirectionLoop_based q).map f
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm] at hq
  change (q'.symm.trans (d.trans q')).Homotopic (rectangularMeridianLoop r hr h) at hq
  have hh : (d.trans q').Homotopic (q'.trans (rectangularMeridianLoop r hr h)) := by
    rw [← Path.Homotopic.Quotient.eq] at hq ⊢
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at hq ⊢
    rw [← hq, ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  refine ⟨p.trans q', ?_⟩
  rw [← Path.Homotopic.Quotient.eq] at hp hh ⊢
  simp only [Path.Homotopic.Quotient.mk_trans] at hp hh ⊢
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk smallSquareLoop),
    hp, Path.Homotopic.Quotient.trans_assoc, hh, Path.Homotopic.Quotient.trans_assoc]

private theorem transport_conjugated_loop {X : Type*} [TopologicalSpace X] {a b c : X}
    (χ : Path a b) (p : Path b c) {l : Path b b} {m : Path c c}
    (h : (l.trans p).Homotopic (p.trans m)) :
    (((χ.trans p).trans m).trans (χ.trans p).symm).Homotopic ((χ.trans l).trans χ.symm) := by
  rw [Path.trans_symm, ← Path.Homotopic.Quotient.eq]
  rw [← Path.Homotopic.Quotient.eq] at h
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h ⊢
  rw [Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk χ), ← h,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk p),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans,
    ← Path.Homotopic.Quotient.trans_assoc]

/-- The round puncture meridian represents the marked commutator after transporting
its basepoint to the intersection of the two cutting circles (X l.624–632, l.720–721). -/
private theorem torusGroupEquiv_rectangularMeridianLoop (r : ℝ) (hr : 0 < r) (h : r < Real.sqrt 2) :
    ∃ p : Path torusBase (rectangularMeridian r hr h 1),
      torusGroupEquiv (pathClass ((p.trans (rectangularMeridianLoop r hr h)).trans p.symm)) =
        ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of 1⁆ := by
  obtain ⟨p, hp⟩ := torusSquare_to_round r hr h
  refine ⟨smallSquareTail.trans p, ?_⟩
  rw [← torusGroupEquiv_basedSmallSquareLoop]
  congr 1
  exact pathClass_eq (transport_conjugated_loop smallSquareTail p hp)

/-! ### Transport to the based external cuff -/

private def torusMiddleInclusion : C(puncturedTorus, roundedInterior) where
  toFun q := roundedProductHomeomorph.symm (q, 0)
  continuous_toFun :=
    roundedProductHomeomorph.symm.continuous.comp (continuous_id.prodMk continuous_const)

private theorem torusMiddleInclusion_round (r : ℝ) (hr : externalCutRadius < r)
    (h : r < Real.sqrt 2) (hr₁ : 1 < r) (u : Circle) :
    torusMiddleInclusion (rectangularMeridian r ((Real.sqrt_nonneg _).trans_lt hr) h u) =
      roundMiddleCircle r hr h u := by
  let z := hoopDisk r ((Real.sqrt_nonneg _).trans hr.le) h u
  have hrect :
      (rectangularMeridian r ((Real.sqrt_nonneg _).trans_lt hr) h u).val =
        (punctureDiskDiffeomorph.symm z).val := rfl
  have hsq : 1 < r ^ 2 := by nlinarith
  have hg : 1 < torusRadiusSq
      (rectangularMeridian r ((Real.sqrt_nonneg _).trans_lt hr) h u).val := by
    rw [hrect, hoopDisk_radiusSq]
    exact hsq
  apply roundedInteriorHomeomorph.injective
  change roundedInteriorHomeomorph
    (roundedInteriorHomeomorph.symm
      (cutTorusHomeomorph (rectangularMeridian r ((Real.sqrt_nonneg _).trans_lt hr) h u), 0)) =
    roundedInteriorHomeomorph (roundMiddleCircle r hr h u)
  rw [Homeomorph.apply_symm_apply]
  apply Prod.ext
  · apply Subtype.ext
    rw [cutTorusHomeomorph_val_of_gt hg, roundedInteriorHomeomorph_proj]
    exact hrect
  · change (0 : ℝ) = (orderIsoIooNegOneOne ℝ).symm (normalizedHeight (roundMiddleCircle r hr h u))
    rw [orderIsoIooNegOneOne]
    change (0 : ℝ) = (0 / heightLimit (interiorProj (roundMiddleCircle r hr h u))) / (1 - |0 / _|)
    simp

private theorem roundedGroupEquiv_roundMiddleLoop (r : ℝ) (hr : externalCutRadius < r)
    (h : r < Real.sqrt 2) (hr₁ : 1 < r) :
    ∃ p : Path roundedBase (roundMiddleCircle r hr h 1),
      roundedGroupEquiv (pathClass ((p.trans (roundMiddleLoop r hr h)).trans p.symm)) =
        ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of 1⁆ := by
  let hr₀ := (Real.sqrt_nonneg _).trans_lt hr
  obtain ⟨p, hp⟩ := torusGroupEquiv_rectangularMeridianLoop r hr₀ h
  let m := rectangularMeridianLoop r hr₀ h
  let f := torusMiddleInclusion
  let q : Path roundedBase (roundMiddleCircle r hr h 1) :=
    (p.map f.continuous).cast rfl (torusMiddleInclusion_round r hr h hr₁ 1).symm
  have hm : roundMiddleLoop r hr h =
      (m.map f.continuous).cast (torusMiddleInclusion_round r hr h hr₁ 1).symm
        (torusMiddleInclusion_round r hr h hr₁ 1).symm := by
    apply Path.ext
    funext t
    exact (torusMiddleInclusion_round r hr h hr₁ (Circle.expLoop t)).symm
  have hq : (q.trans (roundMiddleLoop r hr h)).trans q.symm =
      roundedSliceLoop ((p.trans m).trans p.symm) := by
    rw [hm]
    change (q.trans _).trans q.symm = ((p.trans m).trans p.symm).map f.continuous
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
    exact Path.ext (by rfl)
  refine ⟨q, ?_⟩
  rw [hq, roundedGroupEquiv_slice]
  exact hp

/-- The positive external cuff through the actual whole-core collar at depth one half
is the marked commutator for a suitable basing path from the product basepoint
(X l.624–632, l.720–721). -/
theorem roundedGroupEquiv_externalCuffDepthLoop :
    ∃ p : Path roundedBase (externalCuffAtDepth 1),
      roundedGroupEquiv (pathClass ((p.trans externalCuffDepthLoop).trans p.symm)) =
        ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of 1⁆ := by
  have hr : externalCutRadius < (5 / 4 : ℝ) := by
    change Real.sqrt (1 / 2 : ℝ) < _
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h : (5 / 4 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  obtain ⟨p, hp⟩ := roundedGroupEquiv_roundMiddleLoop (5 / 4) hr h (by norm_num)
  obtain ⟨q, hq⟩ := externalCuffDepthLoop_based_round (5 / 4) hr h
  refine ⟨p.trans q, ?_⟩
  exact (congrArg roundedGroupEquiv (pathClass_eq (transport_conjugated_loop p q hq))).trans hp

end

end ExoticS4.KnotBar.ProductBar
