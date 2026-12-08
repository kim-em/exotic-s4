import ExoticS4.Paper.Manifold.SatelliteSectorMarkedCollar
import ExoticS4.Paper.Manifold.SatelliteSectorPolarAngle
import ExoticS4.Paper.Manifold.SatelliteSectorRadialInverse

/-!
# Physical limits of ordinary polar rays in the actual satellite pants

The inverse rounded pants charts send large planar points on polar rays to the
prescribed points of the physical slit. Both the angular parameter and the reciprocal
radius may vary. The two actual pants have the same limits at conjugate phases.
-/

open Filter Metric Set Topology NormedSpace
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open DrilledTube SeparatingSlit CornerRounding

variable (p : ℕ) (hp : Odd p) (n : ℤ)

private def collapsedBand (s : I) (b : Bool) : C(SectorRim × CollapsedDepth,boundaryFaces p hp) :=
  (physicalAmbient p hp n s).toContinuousMap.comp
    ((closedSectorBand p hp n b).comp sectorRadialHomeomorph.symm.toContinuousMap)

private theorem collapsedBand_zero (s : I) (b : Bool) (v : SectorRim) :
    collapsedBand p hp n s b (v,⟨0,by norm_num⟩) = physicalAmbient p hp n s (sectorSlit p hp n b v) := by
  change physicalAmbient p hp n s (closedSectorBand p hp n b (sectorRadialHomeomorph.symm _)) = _
  rw [sectorRadialHomeomorph_symm_zero]
  rfl

private theorem collapsedBand_pos (s : I) (b : Bool) (v : SectorRim) (r : CollapsedDepth) (hr : 0 < r.val) :
    let q := collapsedBand p hp n s b (v,r)
    q ∈ (roundedChart p hp n s b).source ∧ sectorRead (1-(roundedChart p hp n s b q)⁻¹) = r.val • v.val := by
  dsimp only
  obtain ⟨d,hd,hmag⟩ := sectorRadialHomeomorph_symm_pos v r hr
  have hq : collapsedBand p hp n s b (v,r) = physicalAmbient p hp n s (sectorParallelPoint p hp n b v d).val := by
    change physicalAmbient p hp n s (closedSectorBand p hp n b (sectorRadialHomeomorph.symm _)) = _
    rw [hd,closedSectorBand_parallel]
  rw [hq]
  constructor
  · rw [roundedChart_source]
    exact (roundCutSide p hp n s b (sectorParallelPoint p hp n b v d)).property
  · rw [roundedChart_sectorParallel,hmag]

private def rimOr (x : ℝ × ℝ) (u : SectorRim) : SectorRim :=
  if h : x=0 then u else ⟨NormedSpace.normalize x,mem_sphere_zero_iff_norm.mpr (norm_normalize h)⟩

private def clippedRadius (x : ℝ × ℝ) : CollapsedDepth :=
  ⟨min ‖x‖ (6/5),le_min (norm_nonneg _) (by norm_num),min_le_right _ _⟩

/-- Ordinary polar approaches to the external puncture have a joint limit in the actual
rounded physical boundary. The argument is the phase of the reciprocal planar coordinate. -/
theorem tendsto_roundedChart_symm_polar (s : I) (b : Bool) {ι : Type*} {l : Filter ι}
    {r : ι → ℝ} {w : ι → Circle} {u : Circle} (hr : Tendsto r l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < r i)
    (hw : Tendsto w l (𝓝 u)) :
    Tendsto (fun i ↦ (roundedChart p hp n s b).symm (((r i:ℂ)*(w i:ℂ))⁻¹))
      l (𝓝 (physicalAmbient p hp n s (sectorSlit p hp n b (polarRim u)))) := by
  let x (i : ι) := sectorRead (1-(r i:ℂ)*(w i:ℂ))
  let v (i : ι) := rimOr (x i) (polarRim u)
  let d (i : ι) := clippedRadius (x i)
  have hx : Tendsto x l (𝓝 0) := tendsto_sectorRead_polar hr hw
  have hang : Tendsto (fun i ↦ NormedSpace.normalize (x i)) l (𝓝 (polarRim u).val) := tendsto_polarRim hr hpos hw
  have hne : ∀ᶠ i in l, x i ≠ 0 := by
    have hlim : (polarRim u).val ≠ 0 := by intro h; have hh := mem_sphere_zero_iff_norm.mp (polarRim u).property; simp [h] at hh
    filter_upwards [hang.eventually_ne hlim] with i hi
    exact fun h ↦ hi (by simp [h])
  have hv : Tendsto v l (𝓝 (polarRim u)) := by
    apply tendsto_subtype_rng.mpr
    apply hang.congr'
    filter_upwards [hne] with i hi
    simp [v,rimOr,hi]
  have hnorm : Tendsto (fun i ↦ ‖x i‖) l (𝓝 0) := by simpa using hx.norm
  have hsmall : ∀ᶠ i in l, ‖x i‖ < 6/5 := hnorm.eventually_lt_const (by norm_num)
  have hd : Tendsto d l (𝓝 (⟨0,by norm_num⟩ : CollapsedDepth)) := by
    apply tendsto_subtype_rng.mpr
    apply hnorm.congr'
    filter_upwards [hsmall] with i hi
    exact (min_eq_left hi.le).symm
  have he := (collapsedBand p hp n s b).continuous.continuousAt.tendsto.comp (hv.prodMk_nhds hd)
  rw [collapsedBand_zero] at he
  apply he.congr'
  filter_upwards [hne,hsmall,hr.eventually_lt_const (show (0:ℝ)<1 by norm_num),hpos] with i hi hsize hlt hpositive
  have hvr : (v i).val = NormedSpace.normalize (x i) := by simp [v,rimOr,hi]
  have hdr : (d i).val = ‖x i‖ := min_eq_left hsize.le
  let q := collapsedBand p hp n s b (v i,d i)
  obtain ⟨hq,hread⟩ := collapsedBand_pos p hp n s b (v i) (d i) (hdr ▸ norm_pos_iff.mpr hi)
  change sectorRead (1-(roundedChart p hp n s b q)⁻¹) = _ at hread
  rw [hvr,hdr,norm_smul_normalize] at hread
  have hy : roundedChart p hp n s b q ∈ PantsShear.pants := by
    rw [← roundedChart_target p hp n s b]
    exact (roundedChart p hp n s b).map_source hq
  have hL : 1-(roundedChart p hp n s b q)⁻¹ ≠ 0 := by
    intro h
    have heq : (roundedChart p hp n s b q)⁻¹ = 1 := (sub_eq_zero.mp h).symm
    exact hy.2 (inv_eq_one.mp heq)
  have hR : 1-(r i:ℂ)*(w i:ℂ) ≠ 0 := by
    intro h
    have hh := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg hpositive.le,Circle.norm_coe,mul_one] at hh
    linarith
  have hh := sectorRead_injOn hL hR hread
  have hz : roundedChart p hp n s b q = ((r i:ℂ)*(w i:ℂ))⁻¹ := by
    apply inv_injective
    rw [inv_inv]
    exact sub_right_inj.mp hh
  change q = _
  rw [← hz,(roundedChart p hp n s b).left_inv hq]

/-- Opposite reciprocal phases in the two cut pants give the very same physical slit point. -/
theorem polarSlit_opposite (s : I) (u : Circle) :
    physicalAmbient p hp n s (sectorSlit p hp n true (polarRim u⁻¹)) =
      physicalAmbient p hp n s (sectorSlit p hp n false (polarRim u)) := by
  rw [polarRim_inv,sectorSlit_reflect]

/-- In reciprocal polar coordinates the based four-edge traversal has this angular marking. -/
def perimeterPhase : Circle ≃ₜ Circle := (markedSectorRim p hp n).trans polarRim.symm

/-- Reading a polar approach in the based perimeter phase gives the original rounded
four-edge traversal on either bank, including its low upper corner at angle one. -/
theorem tendsto_roundedChart_symm_perimeter (s : I) (b : Bool) {ι : Type*} {l : Filter ι}
    {r : ι → ℝ} {w : ι → Circle} {u : Circle} (hr : Tendsto r l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < r i)
    (hw : Tendsto w l (𝓝 u)) :
    Tendsto (fun i ↦ (roundedChart p hp n s b).symm
      (((r i:ℂ)*((if b then (perimeterPhase p hp n (w i))⁻¹ else perimeterPhase p hp n (w i) : Circle):ℂ))⁻¹))
      l (𝓝 (roundedSectorCollar p hp n s (u,0))) := by
  have hg := (perimeterPhase p hp n).continuous.continuousAt.tendsto.comp hw
  have hlim : physicalAmbient p hp n s (sectorSlit p hp n false (polarRim (perimeterPhase p hp n u))) =
      roundedSectorCollar p hp n s (u,0) := by
    change physicalAmbient p hp n s (sectorSlit p hp n false (polarRim (polarRim.symm _))) =
      physicalAmbient p hp n s (markedSectorCollar p hp n (u,0))
    rw [polarRim.apply_symm_apply,markedSectorCollar_zero]
    exact congrArg (physicalAmbient p hp n s) (markedSectorRim_apply p hp n u)
  cases b
  · exact hlim ▸ tendsto_roundedChart_symm_polar p hp n s false hr hpos hg
  · have hh := tendsto_roundedChart_symm_polar p hp n s true hr hpos hg.inv
    rwa [polarSlit_opposite,hlim] at hh

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
