import ExoticS4.Paper.Manifold.SatelliteDrilledBoundaryIdentification
import ExoticS4.Paper.Manifold.SatelliteRoundedCuff
import TauCeti.Geometry.Manifold.Boundary.SmoothMap
import TauCeti.Geometry.Manifold.MFDeriv.Basic

/-!
# Smooth strips at the four rounded external cuff corners

The physical arcs across the ends of the contact annulus give smooth
two-dimensional charts on the intrinsic boundary. Their transverse parameter
is recovered by the prescribed unwinding of the native meridian phase.
-/

open TauCeti Set Topology TopologicalSpace Manifold Function Metric
open scoped Manifold ContDiff unitInterval NNReal

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas
open AnnulusEndpoint CornerRounding DrilledTube

/-- Transverse chord coordinate and signed corner parameter on an open native strip. -/
def outerStrip : Opens (ℝ × ℝ) :=
  ⟨Ioo (1/4) (3/4) ×ˢ Ioo (-(1/8)) (1/8),isOpen_Ioo.prod isOpen_Ioo⟩

private abbrev Plane := 𝓘(ℝ,ℝ × ℝ)

private def depth (q : outerStrip) : Band :=
  ⟨q.val.2,q.property.2.1.le,q.property.2.2.le⟩

private def nativeArc (p : ℕ) (hp : Odd p) (u s : Bool) (n : ℤ) (q : outerStrip) : Bar p hp :=
  arc p hp 1 u s n q.val.1 (depth q)

private def chartValue (u s : Bool) (n : ℤ) (q : outerStrip) : CornerSpace :=
  ((Circle.exp (polar 1 u s n q.val.1 q.val.2),q.val.2),0)

private theorem chartValue_smooth (u s : Bool) (n : ℤ) : ContMDiff Plane CornerModel ∞ (chartValue u s n) := by
  apply ContMDiff.prodMk _ contMDiff_const
  apply (meridianGraph_smooth u s n).comp_contMDiff contMDiff_subtypeVal
  intro q
  exact ⟨q.property.1,by constructor <;> linarith [q.property.2.1,q.property.2.2]⟩

private theorem native_source (p : ℕ) (hp : Odd p) (u s : Bool) (n : ℤ) (q : outerStrip) :
    nativeArc p hp u s n q ∈ (typedChart p hp (some u)).source := by
  rw [typedChart_endpoint_source]
  apply mem_chart_of_bounds
  · change |min q.val.2 0| < 1/4
    rw [abs_lt]
    exact ⟨lt_min (by linarith [q.property.2.1]) (by norm_num),(min_le_right _ _).trans_lt (by norm_num)⟩
  · have hh : |-(max q.val.2 0)| < 1/4 := by
      rw [abs_neg,abs_of_nonneg (le_max_right _ _)]
      exact max_lt (by linarith [q.property.2.2]) (by norm_num)
    cases u
    · exact hh
    · change |1-(1+max q.val.2 0)| < 1/4
      simpa only [sub_add_cancel_left] using hh

private theorem native_value (p : ℕ) (hp : Odd p) (u s : Bool) (n : ℤ) (q : outerStrip) :
    typedChart p hp (some u) (nativeArc p hp u s n q) = chartValue u s n q := by
  change smoothCornerCoordinates (chart p hp u (arc p hp 1 u s n q.val.1 (depth q))) = _
  rw [arc_chart]
  rfl

private theorem native_smooth (p : ℕ) (hp : Odd p) (u s : Bool) (n : ℤ) :
    ContMDiff Plane (𝓡∂ 3) ∞ (nativeArc p hp u s n) := by
  let e := typedChart p hp (some u)
  have he (q : outerStrip) : e.symm (chartValue u s n q) = nativeArc p hp u s n q := by
    rw [← native_value p hp u s n q]
    exact e.left_inv (native_source p hp u s n q)
  have hc : Continuous (nativeArc p hp u s n) := by
    apply Continuous.congr _ he
    exact e.continuousOn_symm.comp_continuous (chartValue_smooth u s n).continuous fun q ↦
      (native_value p hp u s n q) ▸ e.map_source (native_source p hp u s n q)
  intro q
  apply ((outer_local p hp (some u) (native_source p hp u s n q)).comp_contMDiffAt_iff hc.continuousAt).mp
  exact ((chartValue_smooth u s n).congr (native_value p hp u s n)).contMDiffAt

/-- The actual rounded strip as a map to the intrinsic boundary of the compact satellite bar. -/
def outerStripMap (p : ℕ) (hp : Odd p) (u s : Bool) (n : ℤ) (q : outerStrip) :
    (𝓡∂ 3).boundary (Bar p hp) :=
  ⟨nativeArc p hp u s n q,by
    have hm := (physicalArc p hp 1 u s n q.val.1 (depth q)).property
    change physicalBar p hp (nativeArc p hp u s n q) ∈ boundaryFaces p hp at hm
    rw [← physicalBar_image_boundary p hp] at hm
    obtain ⟨z,hz,he⟩ := hm
    exact (physicalBar p hp).injective he ▸ hz⟩

/-- The compact bar atlas in the successor dimension of the induced boundary. -/
local instance outerStripBarCharts (p : ℕ) (hp : Odd p) : ChartedSpace (EuclideanHalfSpace (2+1)) (Bar p hp) := barChartedSpace p hp
local instance outerStripBarManifold (p : ℕ) (hp : Odd p) : IsManifold (𝓡∂ (2+1)) ∞ (Bar p hp) := barIsManifold p hp
local instance outerStripBoundaryManifold (p : ℕ) (hp : Odd p) : IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private theorem map_smooth (p : ℕ) (hp : Odd p) (u s : Bool) (n : ℤ) :
    ContMDiff Plane (𝓡 2) ∞ (outerStripMap p hp u s n) :=
  contMDiff_iff_comp_subtypeVal_boundary.mpr (native_smooth p hp u s n)

private def read (p : ℕ) (hp : Odd p) (u : Bool) (n : ℤ) (w : (𝓡∂ 3).boundary (Bar p hp)) : ℝ × ℝ :=
  let v := typedChart p hp (some u) w.val
  (readStrip 1 u n v.1.1 v.1.2,v.1.2)

/-- The native inverse recovers both the transverse chord coordinate and the signed corner parameter. -/
theorem outerStripMap_read (p : ℕ) (hp : Odd p) (u s : Bool) (n : ℤ) (q : outerStrip) :
    let v := typedChart p hp (some u) (outerStripMap p hp u s n q).val
    (readStrip 1 u n v.1.1 v.1.2,v.1.2) = q.val := by
  change (fun v : CornerSpace ↦ (readStrip 1 u n v.1.1 v.1.2,v.1.2)) (typedChart p hp _ (nativeArc p hp u s n q)) = _
  rw [native_value]
  exact Prod.ext (readStrip_graph 1 u s n q.property.1 (show -(1/4) < q.val.2 by linarith [q.property.2.1])) rfl

local instance outerStripCircleDimension : Fact (Module.finrank ℝ ℂ = 1+1) := ⟨by simp⟩

private theorem read_smooth (p : ℕ) (hp : Odd p) (u s : Bool) (n : ℤ) (q : outerStrip) :
    ContMDiffAt (𝓡 2) Plane ∞ (read p hp u n) (outerStripMap p hp u s n q) := by
  let z := outerStripMap p hp u s n q
  let e := typedChart p hp (some u)
  have he : ContMDiffAt (𝓡 2) CornerModel ∞ (e ∘ Subtype.val) z :=
    (outer_local p hp _ (native_source p hp u s n q)).contMDiffAt.comp z
      ((isImmersion_subtypeVal_boundary (n := 2) (k := ∞) (Bar p hp)).contMDiff.contMDiffAt)
  have h₁ := contMDiffAt_fst.comp z he
  have hθ : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℂ) ∞ (fun w : (𝓡∂ 3).boundary (Bar p hp) ↦ ((e w.val).1.1 : ℂ)) z :=
    contMDiff_coe_sphere.contMDiffAt.comp _ (contMDiffAt_fst.comp _ h₁)
  have hv := contMDiffAt_snd.comp z h₁
  exact ((readStrip_smooth u n).contMDiff.contMDiffAt.comp z (hθ.prodMk_space hv)).prodMk_space hv

/-- The rounded strip is a local diffeomorphism across both sides of the physical corner. -/
theorem outerStripMap_local (p : ℕ) (hp : Odd p) (u s : Bool) (n : ℤ) :
    IsLocalDiffeomorph Plane (𝓡 2) ∞ (outerStripMap p hp u s n) := by
  let f := outerStripMap p hp u s n
  let g := read p hp u n
  have hc : g ∘ f = (Subtype.val : outerStrip → ℝ × ℝ) := funext (outerStripMap_read p hp u s n)
  intro q
  apply isLocalDiffeomorphAt_of_injective_mfderiv (map_smooth p hp u s n).contMDiffOn isOpen_univ
    (mem_univ q) BoundarylessManifold.isInteriorPoint (by simp) _ (by simp)
  have hd := mfderiv_comp q ((read_smooth p hp u s n q).mdifferentiableAt (by simp))
    ((map_smooth p hp u s n q).mdifferentiableAt (by simp))
  change mfderiv Plane Plane (g ∘ f) q = _ at hd
  rw [hc] at hd
  intro v w h
  apply ((isLocalDiffeomorph_subtype_val («I» := Plane) (n := ∞) q).mfderivToContinuousLinearEquiv (by simp)).injective
  change mfderiv Plane Plane (Subtype.val : outerStrip → ℝ × ℝ) q v = mfderiv Plane Plane (Subtype.val : outerStrip → ℝ × ℝ) q w
  rw [hd]
  exact congrArg (mfderiv (𝓡 2) Plane g (f q)) h

/-- Open native chart region swept out by each rounded corner strip. -/
def outerStripImage (p : ℕ) (hp : Odd p) (u s : Bool) (n : ℤ) : Opens ((𝓡∂ 3).boundary (Bar p hp)) :=
  ⟨range (outerStripMap p hp u s n),(outerStripMap_local p hp u s n).isOpenMap.isOpen_range⟩

/-- The prescribed chord and signed corner coordinates give a smooth chart
with smooth inverse on the whole open rounded strip. -/
def outerStripDiffeomorph (p : ℕ) (hp : Odd p) (u s : Bool) (n : ℤ) :
    outerStrip ≃ₘ⟮𝓘(ℝ,ℝ × ℝ),𝓡 2⟯ outerStripImage p hp u s n := by
  let f := outerStripMap p hp u s n
  let F : outerStrip → outerStripImage p hp u s n := fun q ↦ ⟨f q,mem_range_self q⟩
  have hl := outerStripMap_local p hp u s n
  have hh : IsLocalDiffeomorph Plane (𝓡 2) ∞ F := fun q ↦
    IsLocalDiffeomorphAt.of_comp_left (f := (Subtype.val : outerStripImage p hp u s n → (𝓡∂ 3).boundary (Bar p hp)))
      (e := F) (hl q) (isLocalDiffeomorph_subtype_val _) (hl.contMDiff.continuous.subtype_mk _).continuousAt
  refine hh.diffeomorphOfBijective ⟨?_,fun ⟨_,q,hq⟩ ↦ ⟨q,Subtype.ext hq⟩⟩
  intro x y he
  have h : read p hp u n (f x) = read p hp u n (f y) := congrArg (read p hp u n) (congrArg Subtype.val he)
  exact Subtype.ext ((outerStripMap_read p hp u s n x).symm.trans (h.trans (outerStripMap_read p hp u s n y)))

/-- At the middle chord the chart traces the actual globally based external cuff
of the fully rounded surface for every prescribed winding. -/
theorem outerStripDiffeomorph_center (p : ℕ) (hp : Odd p) (u s : Bool) (n : ℤ) (q : outerStrip)
    (hx : q.val.1 = 1/2) :
    physicalBar p hp (outerStripDiffeomorph p hp u s n q).val.val ∈ range (roundedCuff p hp n 1) := by
  change (physicalArc p hp 1 u s n q.val.1 (depth q)).val ∈ _
  rw [hx]
  exact physicalArc_mem_roundedCuff p hp n 1 u s (depth q)

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas
