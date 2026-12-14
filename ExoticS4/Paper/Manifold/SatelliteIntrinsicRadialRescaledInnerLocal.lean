import ExoticS4.Paper.Manifold.SatelliteBoundaryRadialRescaledComparison
import ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialEndPantsLocal
import ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialInnerEdgeStandard
import ExoticS4.Paper.Manifold.GenusTwoSmooth

/-!
# Smooth rescaled standard comparison across the inner satellite edges

Given planar diffeomorphisms fixing zero and one and a marked boundary
homeomorphism satisfying the rescaled radial comparison formula on each pair of
pants, the signed opened-square coordinate gives one affine intrinsic depth
across the inner circle, through the puncture wall and the end pants. The
normalized source parametrization is a local diffeomorphism throughout this
neighborhood (Paper X, lines 652–656 and 864–883).
-/

open TauCeti Set Topology TopologicalSpace Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open EndPantsAnnuli SeparatingSlit DrilledTube CornerRounding StandardMarking
open AnnulusEndpoint BarAtlas

attribute [local instance] finrank_real_complex_fact'

private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev PlaneDiff := ℂ ≃ₘ[ℝ] ℂ

/-- An open band in the signed square coordinate centered at an inner edge
(Paper X, lines 652–656 and 864–883). -/
def rescaledInnerParameters : Opens (Circle × ℝ) :=
  ⟨Prod.snd ⁻¹' Ioo (-(1 / 192)) (1 / 192), isOpen_Ioo.preimage continuous_snd⟩

private def oldParameter (q : rescaledInnerParameters) : innerEdgeDepths :=
  ⟨q.val.2, by
    constructor
    · linarith [q.property.1]
    · linarith [q.property.2]⟩

/-- The rescaled signed square coordinate retains the meridian and has
intrinsic signed depth equal to its negative (Paper X, lines 652–656 and 864–883). -/
def rescaledInnerNativeParam (q : rescaledInnerParameters) : Circle × innerEdgeDepths :=
  (q.val.1, ⟨-q.val.2, by constructor <;> linarith [q.property.1, q.property.2]⟩)

open private innerStripParam rim_innerLevel squareRadius squareHeight
  roundedInnerEdgePoint roundedInnerEdgePoint_mem
  from ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialInnerEdgeStandard
open private stripToPolar from ExoticS4.Paper.Manifold.SatelliteCutPantsStrips
open private stripPlane from ExoticS4.Paper.Manifold.SatelliteCutPantsPlane
open private axial axialDiff logTime logTime_local
  from ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialEndPantsLocal

private def innerSectorPoint (b u : Bool) (x : rescaledInnerParameters) : sectorPants :=
  stripPlane b (innerStripParam b u x.val.1 (oldParameter x))

private theorem innerSectorPoint_local (b u : Bool) (x : rescaledInnerParameters) :
    IsLocalDiffeomorphAt CylinderModel 𝓘(ℝ, ℂ) ∞
      (fun q ↦ (innerSectorPoint b u q).val) x := by
  let t := radialStandardInnerLevel u (oldParameter x)
  have ht := ((axialDiff u).isLocalDiffeomorph x.val.2).comp (hg := logTime_local t.property)
  have hc := (isLocalDiffeomorph_subtype_val («I» := CylinderModel) x).comp
    (hg := ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph x.val.1).prodMap ht)
  have hp := hc.comp (hg := isLocalDiffeomorph_polar (V := ℂ) _)
  let d : ℂ ≃ₘ[ℝ] ℂ := if b then
    (ContinuousLinearEquiv.neg ℝ : ℂ ≃L[ℝ] ℂ).toDiffeomorph else Diffeomorph.refl _ _ _
  have he : (fun q : rescaledInnerParameters ↦ (innerSectorPoint b u q).val) =
      d ∘ TauCeti.polar ∘ Prod.map (id : Circle → Circle) (logTime ∘ axial u) ∘ Subtype.val := by
    funext q
    let l := radialStandardInnerLevel u (oldParameter q)
    have hr : 0 < (2 + l.val) / (2 - l.val) :=
      div_pos (by linarith [l.property.1]) (by linarith [l.property.2])
    change (endRadius l : ℂ) * (markedAngle b q.val.1 : ℂ) =
      d (Real.exp ((1 + Real.log ((2 + l.val) / (2 - l.val))) - 1) • (q.val.1 : ℂ))
    rw [add_sub_cancel_left, Real.exp_log hr, Complex.real_smul]
    cases b <;> simp [d, markedAngle, endRadius, l]
  rw [he]
  exact hp.comp (hg := d.isLocalDiffeomorph _)

variable (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)

/-- Given a planar diffeomorphism fixing zero and one, the normalized source
pants point of an inner-edge band parameter (Paper X, lines 652–656 and
864–883). -/
def radialRescaledInnerPoint (b u : Bool) (E : PlaneDiff) (h₀ : E 0 = 0) (h₁ : E 1 = 1)
    (x : rescaledInnerParameters) : planarPants :=
  radialStandardInnerPantsPoint p hp n s b u E h₀ h₁ x.val.1 (oldParameter x)

set_option maxRecDepth 4096 in
/-- Given a planar diffeomorphism fixing zero and one, the signed square
parametrization is a local diffeomorphism into the normalized source pants on
the whole band (Paper X, lines 652–656 and 864–883). -/
theorem radialRescaledInnerPoint_local (b u : Bool)
    (E : PlaneDiff) (h₀ : E 0 = 0) (h₁ : E 1 = 1) (x : rescaledInnerParameters) :
    IsLocalDiffeomorphAt CylinderModel 𝓘(ℝ, ℂ) ∞
      (radialRescaledInnerPoint p hp n s b u E h₀ h₁) x := by
  let Z := radialRescaledInnerPoint p hp n s b u E h₀ h₁
  have h := innerSectorPoint_local b u x
  have hS : IsLocalDiffeomorphAt CylinderModel 𝓘(ℝ, ℂ) ∞ (innerSectorPoint b u) x :=
    IsLocalDiffeomorphAt.of_comp_left (f := Subtype.val) h (isLocalDiffeomorph_subtype_val _)
      (IsInducing.subtypeVal.continuousAt_iff.mpr h.contMDiffAt.continuousAt)
  have hP := (hS.comp (hg := sectorPantsDiffeomorph.isLocalDiffeomorph _)).comp
    (hg := ProductBar.pantsMobius.isLocalDiffeomorph _)
  have hE := (hP.comp (hg := isLocalDiffeomorph_subtype_val _)).comp (hg := E.isLocalDiffeomorph _)
  have he : (Subtype.val : planarPants → ℂ) ∘ Z =
      E ∘ Subtype.val ∘ ProductBar.pantsMobius ∘ sectorPantsDiffeomorph ∘ innerSectorPoint b u := by
    funext q
    let v := innerStripParam b u q.val.1 (oldParameter q)
    let y := stripHomeomorph p hp n b v
    change E (planarChart p hp n b
        ((physicalAmbient p hp n s).symm (physicalAmbient p hp n s y.val))) = _
    rw [Homeomorph.symm_apply_apply, planarChart_apply p hp n b y]
    apply congrArg E
    simp [innerSectorPoint, planarEquiv, y, v]
  rw [← he] at hE
  exact IsLocalDiffeomorphAt.of_comp_left (f := Subtype.val) hE
    (isLocalDiffeomorph_subtype_val _)
    (IsInducing.subtypeVal.continuousAt_iff.mpr hE.contMDiffAt.continuousAt)

set_option maxRecDepth 4096 in
private theorem rescaledInnerPhysical (b u : Bool) (x : rescaledInnerParameters) :
    (radialRescaledPhysicalBoundary p hp n s
      (roundedInnerEdgePoint p hp n s b u x.val.1 (oldParameter x))).val =
        physicalBar p hp (innerEdgeStrip p hp b u (rescaledInnerNativeParam x)).val := by
  let a := oldParameter x
  let v := innerStripParam b u x.val.1 a
  let y := stripToPolar b v
  let P := placementHomeomorph p hp n
  let A := physicalAmbient p hp n s
  let R := radialRescaledPhysicalBoundary p hp n s
    (roundedInnerEdgePoint p hp n s b u x.val.1 a)
  let z := P.symm (A.symm R)
  have hy : y.val = ((x.val.1, squareRadius a), squareHeight u a) := by
    change ((x.val.1, (openRimParam (radialStandardInnerLevel u a)).val.1),
      (openRimParam (radialStandardInnerLevel u a)).val.2) = _
    rw [rim_innerLevel]
  have hrad : (squareRadius a : ℝ) ≤ 1 / 192 :=
    max_le x.property.2.le (by norm_num)
  have hsmall : (y.val.1.2 : ℝ) ≤ 1 / 192 := by rw [hy]; exact hrad
  have h := radialRescaledPhysicalBoundary_polar_inner p hp n s b y hsmall
  change (z.val.1.val, z.val.2) = (ray b y.val.1.1 (1 / 4 + (y.val.1.2 : ℝ)), y.val.2) at h
  rw [hy] at h
  have hfst : z.val.1.val = ray b x.val.1 (1 / 4 + (squareRadius a : ℝ)) :=
    congrArg Prod.fst h
  have hsnd : z.val.2 = squareHeight u a := congrArg Prod.snd h
  have hn : ‖z.val.1.val‖ ≤ 15 / 8 := by
    have hn₀ : 0 ≤ 1 / 4 + (squareRadius a : ℝ) := by linarith [(squareRadius a).property.1]
    rw [hfst]
    unfold ray
    apply (norm_add_le _ _).trans
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hn₀, Circle.norm_coe, mul_one]
    cases b <;> norm_num [EndPantsAnnuli.center] <;> linarith
  obtain ⟨k, hk, hr, ht⟩ := innerEdgeStrip_native p hp b u (rescaledInnerNativeParam x)
  have hz : z.val = k := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · rw [hfst, hr]
      have hc : EndPantsAnnuli.center b = InnerCorner.holeCenter b := by cases b <;> rfl
      simp [hc, ray, squareRadius, a, oldParameter, rescaledInnerNativeParam]
    · rw [hsnd, ht]
      cases u <;> rfl
  have hkeep : z.val ∈ retainedFaces := by
    rw [hz]
    apply (fromPants_boundary_iff p hp k).mp
    rw [← hk]
    exact (innerEdgeStrip p hp b u (rescaledInnerNativeParam x)).property
  have hplaced : (P z).val = physicalBar p hp (fromPants p hp z.val) := by
    let k' : retainedFaces := ⟨z.val, hkeep⟩
    change physicalBar p hp (boundarySurface p hp (boundaryTwist n z)) = _
    rw [show z = ⟨k'.val, Or.inl k'.property⟩ from rfl, boundaryTwist_retained,
      boundarySurface_retained]
  have hfix : A (P z) = P z := physicalAmbient_fixed_inner p hp n s z hn
  have hR : R = P z :=
    (A.apply_symm_apply R).symm.trans
      ((congrArg A (P.apply_symm_apply (A.symm R)).symm).trans hfix)
  exact (congrArg Subtype.val hR).trans (hplaced.trans
    (congrArg (physicalBar p hp) ((congrArg (fromPants p hp) hz).trans hk.symm)))

private abbrev IntrinsicBoundary := ↥((𝓡∂ 3).boundary (Bar p hp))

/-- The original compact bar atlas used by its intrinsic boundary
(Paper X, lines 861–867). -/
local instance radialRescaledInnerBarCharts :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) :=
  barChartedSpace p hp

/-- Smoothness for the compact bar atlas (Paper X, lines 861–867). -/
local instance radialRescaledInnerBarManifold :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) :=
  barIsManifold p hp

/-- The induced intrinsic boundary manifold (Paper X, lines 861–867). -/
local instance radialRescaledInnerBoundaryManifold : IsManifold (𝓡 2) ∞ (IntrinsicBoundary p hp) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

/-- The pointwise rescaled radial comparison formula on each of the two source
pairs of pants (Paper X, lines 652–656 and 864–883). -/
private abbrev StandardPantsFormula (E : Bool → PlaneDiff)
    (H : MarkedSurface ≃ₜ IntrinsicBoundary p hp) :=
  ∀ (i : Fin 2) (z : planarPants), physicalBar p hp (H (pantsInclusion i z)).val =
    (radialRescaledPhysicalBoundary p hp n s
      ((normalizedChart p hp n s (decide (i = 1)) (E (decide (i = 1)))).symm z.val)).val

/-- Given planar diffeomorphisms fixing zero and one and a marked boundary
homeomorphism satisfying the rescaled radial comparison formula on each pair of
pants, the homeomorphism preserves the meridian and gives signed intrinsic
depth `-x` throughout the band (Paper X, lines 652–656 and 864–883). -/
theorem intrinsicRadialRescaledStandardBoundary_inner_eq
    (E : Bool → PlaneDiff) (hE : ∀ b, E b 0 = 0 ∧ E b 1 = 1)
    (H : MarkedSurface ≃ₜ IntrinsicBoundary p hp) (hH : StandardPantsFormula p hp n s E H)
    (i : Fin 2) (u : Bool) (x : rescaledInnerParameters) :
    let b := decide (i = 1)
    H (pantsInclusion i (radialRescaledInnerPoint p hp n s b u (E b) (hE b).1 (hE b).2 x)) =
      innerEdgeStrip p hp b u (rescaledInnerNativeParam x) := by
  dsimp only
  let b := decide (i = 1)
  let z := radialRescaledInnerPoint p hp n s b u (E b) (hE b).1 (hE b).2 x
  apply Subtype.ext
  apply (physicalBar p hp).injective
  change physicalBar p hp (H (pantsInclusion i z)).val = _
  rw [hH i z]
  have hz : (normalizedChart p hp n s b (E b)).symm z.val =
      roundedInnerEdgePoint p hp n s b u x.val.1 (oldParameter x) :=
    (normalizedChart p hp n s b (E b)).left_inv
      (roundedInnerEdgePoint_mem p hp n s b u (E b) x.val.1 (oldParameter x))
  rw [hz]
  exact rescaledInnerPhysical p hp n s b u x

private theorem rescaledInnerNativeParam_local (x : rescaledInnerParameters) :
    IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ rescaledInnerNativeParam x := by
  let negD : ℝ ≃ₘ[ℝ] ℝ := (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph
  let incl (y : Circle × innerEdgeDepths) : Circle × ℝ := (y.1, y.2.val)
  have hIncl : IsLocalDiffeomorph CylinderModel CylinderModel ∞ incl :=
    (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph.prodMap
      (isLocalDiffeomorph_subtype_val (U := innerEdgeDepths))
  have h := (isLocalDiffeomorph_subtype_val («I» := CylinderModel) x).comp
    (hg := ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph x.val.1).prodMap
      (negD.isLocalDiffeomorph x.val.2))
  have hc : ContinuousAt rescaledInnerNativeParam x := by
    exact (continuous_fst.comp continuous_subtypeVal).continuousAt.prodMk
      (((continuous_snd.comp continuous_subtypeVal).neg).subtype_mk _).continuousAt
  exact IsLocalDiffeomorphAt.of_comp_left (f := incl) h (hIncl _) hc

private def smoothMarkedPantsChart (i : Fin 2) :
    PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) MarkedSurface ℂ ∞ where
  toPartialEquiv := (markedPantsChart i).toPartialEquiv
  open_source := (markedPantsChart i).open_source
  open_target := (markedPantsChart i).open_target
  contMDiffOn_toFun := markedPantsChart_smooth i
  contMDiffOn_invFun := markedPantsChart_symm_smooth i

private theorem pantsInclusion_local (i : Fin 2) (z : planarPants) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (pantsInclusion i) z := by
  have hz : z.val ∈ (smoothMarkedPantsChart i).symm.source := by
    change z.val ∈ (markedPantsChart i).target
    rw [markedPantsChart_target]
    exact z.property
  have h := (isLocalDiffeomorph_subtype_val z).comp
    (hg := PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ (smoothMarkedPantsChart i).symm hz)
  exact h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ (markedPantsChart_symm_apply i w).symm)

/-- Given planar diffeomorphisms fixing zero and one and a marked boundary
homeomorphism satisfying the rescaled radial comparison formula on each pair of
pants, the homeomorphism is a local diffeomorphism on the band across either
inner circle in either source pair of pants (Paper X, lines 652–656 and
864–883). -/
theorem intrinsicRadialRescaledStandardBoundary_inner_local
    (E : Bool → PlaneDiff) (hE : ∀ b, E b 0 = 0 ∧ E b 1 = 1)
    (H : MarkedSurface ≃ₜ IntrinsicBoundary p hp) (hH : StandardPantsFormula p hp n s E H)
    (i : Fin 2) (u : Bool) (x : rescaledInnerParameters) :
    let b := decide (i = 1)
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ H
      (pantsInclusion i (radialRescaledInnerPoint p hp n s b u (E b) (hE b).1 (hE b).2 x)) := by
  let b := decide (i = 1)
  let Z := radialRescaledInnerPoint p hp n s b u (E b) (hE b).1 (hE b).2
  have he : H ∘ pantsInclusion i ∘ Z = innerEdgeStrip p hp b u ∘ rescaledInnerNativeParam :=
    funext (intrinsicRadialRescaledStandardBoundary_inner_eq p hp n s E hE H hH i u)
  have h := (rescaledInnerNativeParam_local x).comp
    (hg := innerEdgeStrip_local p hp b u (rescaledInnerNativeParam x))
  have hsource := (radialRescaledInnerPoint_local p hp n s b u (E b) (hE b).1 (hE b).2 x).comp
    (hg := pantsInclusion_local i (Z x))
  have hcomp : IsLocalDiffeomorphAt CylinderModel (𝓡 2) ∞
      (H ∘ (pantsInclusion i ∘ Z)) x := he.symm ▸ h
  exact IsLocalDiffeomorphAt.of_comp_right (e := pantsInclusion i ∘ Z) (f := H) hcomp hsource

set_option maxRecDepth 4096 in
/-- For each rounding parameter there exists a marked boundary homeomorphism
satisfying the rescaled comparison formulas on the pants, the three cuffs and
the external annulus, and it is a local diffeomorphism on the bands across all
four inner edges (Paper X, lines 652–656 and 864–883). -/
theorem exists_intrinsicRadialRescaledStandardBoundary_inner_local :
    ∃ (E : Bool → PlaneDiff) (hE : ∀ b, E b 0 = 0 ∧ E b 1 = 1),
      ∀ s : I, ∃ H : MarkedSurface ≃ₜ IntrinsicBoundary p hp,
        StandardPantsFormula p hp n s E H ∧
        (∀ (r : Fin 3) (w : Circle), physicalBar p hp (H (markedCuff r w)).val =
          (threeCuffs p hp n s r (modelCuffPhase p hp n r w)).val) ∧
        (∀ x : Circle × ℝ, physicalBar p hp (H (cuffInclusion 2 x)).val =
          (radialRescaledPhysicalBoundary p hp n s
            (polarCollar p hp n s x)).val) ∧
        ∀ (i : Fin 2) (u : Bool) (x : rescaledInnerParameters),
          let b := decide (i = 1)
          let z := radialRescaledInnerPoint p hp n s b u (E b) (hE b).1 (hE b).2 x
          IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ H (pantsInclusion i z) := by
  obtain ⟨E, hE, h⟩ := exists_intrinsicRadialRescaledStandardBoundary p hp n
  refine ⟨E, hE, fun t ↦ ?_⟩
  obtain ⟨H, hpants, hcuff, hcollar⟩ := h t
  exact ⟨H, hpants, hcuff, hcollar,
    intrinsicRadialRescaledStandardBoundary_inner_local p hp n t E hE H hpants⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
