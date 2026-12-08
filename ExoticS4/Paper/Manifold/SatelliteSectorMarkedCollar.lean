import ExoticS4.Paper.Manifold.SatelliteSectorSignedBand
import ExoticS4.Paper.Manifold.SatelliteSlitBicollar

/-!
# The oriented external sector collar of the satellite boundary

The signed logarithmic banks define an open collar of the separating cuff with
the complete four-edge peripheral traversal as its zero section. Invariance of
domain in the existing slit collar and planar pants charts proves openness of
the image in the physical boundary (X l.652–656, 864–883).
-/

open Filter Metric Set Topology
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open EndPantsAnnuli SeparatingSlit DrilledTube CornerRounding

variable (p : ℕ) (hp : Odd p) (n : ℤ)

private theorem perimeter_emb : IsClosedEmbedding (perimeter p hp n).toCircle := by
  apply (perimeter p hp n).toCircle.continuous.isClosedEmbedding
  intro u v h
  exact (orientedCuff_closed p hp n).injective (congrArg Subtype.val h)

private theorem perimeter_range : range (perimeter p hp n).toCircle = range (sectorSlit p hp n false) := by
  apply (Subtype.val_injective.image_injective)
  rw [← range_comp, sectorSlit_range, ← range_comp]
  exact orientedCuff_range p hp n

/-- The angular parametrization carrying the four-edge boundary traversal to the native
logarithmic perimeter with its original low upper corner. -/
def markedSectorRim : Circle ≃ₜ SectorRim :=
  (perimeter_emb p hp n).isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr (perimeter_range p hp n)).trans (sectorSlit_embedding p hp n false).isEmbedding.toHomeomorph.symm)

theorem markedSectorRim_apply (w : Circle) :
    sectorSlit p hp n false (markedSectorRim p hp n w) = (perimeter p hp n).toCircle w := by
  let e := (sectorSlit_embedding p hp n false).isEmbedding.toHomeomorph
  let z : range (sectorSlit p hp n false) := Homeomorph.setCongr (perimeter_range p hp n)
    ((perimeter_emb p hp n).isEmbedding.toHomeomorph w)
  exact congrArg Subtype.val (e.apply_symm_apply z)

private def depth (t : ℝ) : SignedSectorDepth :=
  ⟨4/5 * (slitDepth t-1/2),by
    obtain ⟨hl,hu⟩ := (slitDepthHomeomorph t).property
    change 1/4 < slitDepth t at hl
    change slitDepth t < 3/4 at hu
    constructor <;> linarith⟩

private theorem depth_cont : Continuous depth :=
  (continuous_const.mul (slitDepth_smooth.continuous.sub continuous_const)).subtype_mk _

private theorem depth_nonpos (t : ℝ) : (depth t).val ≤ 0 ↔ t ≤ 0 := by
  change 4/5 * (slitDepth t-1/2) ≤ 0 ↔ t ≤ 0
  have hr : 4/5 * (slitDepth t-1/2) ≤ 0 ↔ slitDepth t ≤ 1/2 := by
    constructor <;> intro h <;> linarith
  rw [hr, slitDepth, div_le_iff₀ (by positivity), ← Real.exp_le_one_iff]
  constructor <;> intro h <;> linarith

private theorem depth_zero : depth 0 = ⟨0,by norm_num,by norm_num⟩ :=
  Subtype.ext (by change 4/5*(slitDepth 0-1/2)=0; simp)

private theorem depth_inj : Function.Injective depth := by
  intro t u he
  have h := congrArg Subtype.val he
  change 4/5 * (slitDepth t-1/2) = 4/5 * (slitDepth u-1/2) at h
  apply slitDepthHomeomorph.injective
  exact Subtype.ext (show slitDepth t = slitDepth u by linarith)

/-- The signed physical band with a full real axis and the oriented external cuff angle. -/
private def markedBand : C(Circle × ℝ,boundaryFaces p hp) :=
  (signedSectorBand p hp n).comp ⟨fun q ↦ (markedSectorRim p hp n q.1,depth q.2),
    ((markedSectorRim p hp n).continuous.comp continuous_fst).prodMk (depth_cont.comp continuous_snd)⟩

private theorem markedBand_inj : Function.Injective (markedBand p hp n) := by
  intro x y he
  have h := (signedSectorBand_embedding p hp n).injective he
  exact Prod.ext ((markedSectorRim p hp n).injective (congrArg (fun q : SectorRim × SignedSectorDepth ↦ q.1) h))
    (depth_inj (congrArg (fun q : SectorRim × SignedSectorDepth ↦ q.2) h))

private abbrev CylModel := EuclideanSpace ℝ (Fin 1) × ℝ

private local instance : ChartedSpace CylModel (Circle × ℝ) := prodChartedSpace _ _ _ _

private theorem image_nhds {Y Z F : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F Z]
    {f : Circle × ℝ → Y} (hc : Continuous f) (hi : Function.Injective f)
    (e : OpenPartialHomeomorph Y Z) {x : Circle × ℝ} (he : f x ∈ e.source)
    {U : Set (Circle × ℝ)} (hU : IsOpen U) (hx : x ∈ U) (hd : Module.finrank ℝ CylModel = Module.finrank ℝ F) :
    f '' U ∈ 𝓝 (f x) := by
  let V := U ∩ f ⁻¹' e.source
  have hV : IsOpen V := hU.inter (e.open_source.preimage hc)
  have hsub : MapsTo f V e.source := fun _ h ↦ h.2
  have ho : IsOpen ((e ∘ f) '' V) := hV.image_of_continuousOn_of_injOn
    (e.continuousOn.comp hc.continuousOn hsub) (e.injOn.comp hi.injOn hsub) hd
  have ht : (e ∘ f) '' V ⊆ e.target := by rintro _ ⟨y,hy,rfl⟩; exact e.map_source hy.2
  have hw := e.symm.isOpen_image_of_subset_source ho ht
  apply mem_of_superset (hw.mem_nhds (show f x ∈ e.symm '' ((e ∘ f) '' V) from
    ⟨e (f x),⟨x,⟨hx,he⟩,rfl⟩,e.left_inv he⟩))
  rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
  exact ⟨y,hy.1,(e.left_inv hy.2).symm⟩

private theorem markedBand_open : IsOpenMap (markedBand p hp n) := by
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨⟨w,t⟩,hx,rfl⟩
  let d := depth t
  let v := markedSectorRim p hp n w
  rcases lt_trichotomy d.val 0 with hl|he|hr
  · have hs : markedBand p hp n (w,t) ∈ (planarChart p hp n false).source := by
      obtain ⟨r,_,h⟩ := signedSectorBand_parallel p hp n v d hl.ne
      rw [planarChart_source]
      change signedSectorBand p hp n (v,d) ∈ _
      rw [h,ite_eq_left hl.le]
      exact (sectorParallelPoint p hp n false v r).property
    exact image_nhds (F:=ℂ) (markedBand p hp n).continuous (markedBand_inj p hp n) _ hs hU hx (by simp [CylModel])
  · have hz : d = ⟨0,by norm_num,by norm_num⟩ := Subtype.ext he
    have hh : markedBand p hp n (w,t) = (perimeter p hp n).toCircle w := by
      change signedSectorBand p hp n (v,d) = _
      rw [hz, signedSectorBand_zero]
      exact markedSectorRim_apply p hp n w
    have hs : markedBand p hp n (w,t) ∈ (slitCollar p hp n).symm.source := by
      rw [hh]
      have hmem : (orientedCuff p hp n w) ∈ range (cuff p hp n) :=
        orientedCuff_range p hp n ▸ mem_range_self w
      obtain ⟨a,ha⟩ := hmem
      have hh' : slitCollar p hp n (a,0) = (perimeter p hp n).toCircle w :=
        Subtype.ext ((slitCollar_zero p hp n a).trans ha)
      rw [← hh']
      exact (slitCollar p hp n).map_source (by simp)
    exact image_nhds (F:=CylModel) (markedBand p hp n).continuous (markedBand_inj p hp n)
      (slitCollar p hp n).symm hs hU hx rfl
  · have hs : markedBand p hp n (w,t) ∈ (planarChart p hp n true).source := by
      obtain ⟨r,_,h⟩ := signedSectorBand_parallel p hp n v d hr.ne'
      rw [planarChart_source]
      change signedSectorBand p hp n (v,d) ∈ _
      rw [h,ite_eq_right hr.not_ge]
      exact (sectorParallelPoint p hp n true (reflectSector v) r).property
    exact image_nhds (F:=ℂ) (markedBand p hp n).continuous (markedBand_inj p hp n) _ hs hU hx (by simp [CylModel])

/-- An open collar of the geometric satellite external cuff, parametrized by the actual
planar approach rays on both sides, with the original four-edge marking. -/
def markedSectorCollar : OpenPartialHomeomorph (Circle × ℝ) (boundaryFaces p hp) :=
  (IsOpenEmbedding.of_continuous_injective_isOpenMap (markedBand p hp n).continuous
    (markedBand_inj p hp n) (markedBand_open p hp n)).toOpenPartialHomeomorph _

@[simp] theorem markedSectorCollar_source : (markedSectorCollar p hp n).source = univ := rfl

theorem markedSectorCollar_zero (w : Circle) :
    markedSectorCollar p hp n (w,0) = (perimeter p hp n).toCircle w := by
  change signedSectorBand p hp n (markedSectorRim p hp n w,depth 0) = _
  rw [depth_zero, signedSectorBand_zero, markedSectorRim_apply]

/-- The two-sided external sector collar at every time of the actual boundary rounding. -/
def roundedSectorCollar (s : I) : OpenPartialHomeomorph (Circle × ℝ) (boundaryFaces p hp) :=
  (markedSectorCollar p hp n).trans (physicalAmbient p hp n s).toOpenPartialHomeomorph

@[simp] theorem roundedSectorCollar_source (s : I) : (roundedSectorCollar p hp n s).source = univ := by
  simp [roundedSectorCollar]

/-- Every point of the signed open collar lies on one of the two physical closed banks. -/
theorem roundedSectorCollar_on_bank (s : I) (w : Circle) (t : ℝ) :
    ∃ (b : Bool) (v : SectorRim) (r : SectorDepth), roundedSectorCollar p hp n s (w,t) =
      physicalAmbient p hp n s (closedSectorBand p hp n b (v,r)) := by
  change ∃ b v r, physicalAmbient p hp n s (signedSectorBand p hp n (markedSectorRim p hp n w,depth t)) = _
  simp only [signedSectorBand,ContinuousMap.coe_mk]
  split_ifs
  · exact ⟨false,_,_,rfl⟩
  · exact ⟨true,_,_,rfl⟩

/-- Every nonzero real collar level is exactly the corresponding physical approach parallel,
with the same radial scale on the two banks and the reflected angular argument on the right. -/
theorem roundedSectorCollar_parallel (s : I) (w : Circle) {t : ℝ} (ht : t ≠ 0) :
    ∃ r : Ioc (1:ℝ) (6/5), r.val = 1+|4/5*(slitDepth t-1/2)| ∧
      roundedSectorCollar p hp n s (w,t) = physicalAmbient p hp n s
        (if t ≤ 0 then (sectorParallelPoint p hp n false (markedSectorRim p hp n w) r).val
         else (sectorParallelPoint p hp n true (reflectSector (markedSectorRim p hp n w)) r).val) := by
  have hd : (depth t).val ≠ 0 := fun h ↦ ht (depth_inj ((Subtype.ext h).trans depth_zero.symm))
  obtain ⟨r,hr,h⟩ := signedSectorBand_parallel p hp n (markedSectorRim p hp n w) (depth t) hd
  refine ⟨r,hr,congrArg (physicalAmbient p hp n s) ?_⟩
  change signedSectorBand p hp n (markedSectorRim p hp n w,depth t) = _
  by_cases hle : t ≤ 0
  · simpa only [ite_eq_left hle, ite_eq_left ((depth_nonpos t).2 hle)] using h
  · simpa only [ite_eq_right hle, ite_eq_right (mt (depth_nonpos t).1 hle)] using h

/-- The zero section retains the original angular parametrization of the rounded external cuff. -/
theorem roundedSectorCollar_zero (s : I) (w : Circle) :
    (roundedSectorCollar p hp n s (w,0)).val = roundedCuff p hp n s w := by
  change (physicalAmbient p hp n s (markedSectorCollar p hp n (w,0))).val = _
  rw [markedSectorCollar_zero]
  rfl

/-- Reading the positively oriented collar angle gives the complete based four-edge path. -/
theorem roundedSectorCollar_perimeter (s t : I) :
    roundedSectorCollar p hp n s (TauCeti.unitToCircle t,0) = roundedPerimeter p hp n s t :=
  Subtype.ext ((roundedSectorCollar_zero p hp n s _).trans (roundedCuff_unitToCircle p hp n s t))

/-- At angle one the collar returns to the original upper corner of the low end pants. -/
theorem roundedSectorCollar_base (s : I) : roundedSectorCollar p hp n s (1,0) =
    endPantsOnBoundary p hp 0 (Or.inl rfl) (OneHoleContour.loop OneHoleContour.upperCut) := by
  simpa using roundedSectorCollar_perimeter p hp n s 0

/-- Invariance of domain for a cylinder mapping into the physical boundary wherever the
rounded pants charts and the marked external collar cover its image. -/
theorem isOpenMap_of_mem_collar_or_pants (s : I) {f : Circle × ℝ → boundaryFaces p hp}
    (hc : Continuous f) (hi : Function.Injective f) (h : ∀ x, f x ∈ (roundedSectorCollar p hp n s).target ∨
      ∃ b, f x ∈ (roundedChart p hp n s b).source) : IsOpenMap f := by
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  rcases h x with he|⟨b,he⟩
  · exact image_nhds (F:=CylModel) hc hi (roundedSectorCollar p hp n s).symm he hU hx rfl
  · exact image_nhds (F:=ℂ) hc hi (roundedChart p hp n s b) he hU hx (by simp [CylModel])

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
