import ExoticS4.Paper.Manifold.SatelliteRoundedPants
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# The external logarithmic parallels at the physical separating slit

In the closed radial interval, the actual exterior parallels extend continuously
through radius one in the two cut sides. At that endpoint their physical product
coordinates lie on the chord of the wound separating slit (X l.652–656, 864–883).
-/

open Filter Metric Set Topology
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open EndPantsAnnuli SeparatingSlit DrilledTube CornerRounding

/-- Perimeter of the logarithmic square parametrizing the external end. -/
abbrev SectorRim := sphere (0 : ℝ × ℝ) 1

/-- Closed radial interval from the geometric slit to the outermost parallel. -/
abbrev SectorDepth := Icc (1 : ℝ) (6/5)

private def native (b : Bool) (q : Cyl) : Pants × I :=
  ((halfAnnulus b (q.1,(openRimParam q.2).val.1)).val,(openRimParam q.2).val.2)

private theorem native_cont (b : Bool) : Continuous (native b) := by
  have hr : Continuous (fun q : Cyl ↦ (openRimParam q.2).val) :=
    continuous_subtypeVal.comp (openRimParam.continuous.comp continuous_snd)
  exact (continuous_subtypeVal.comp ((halfAnnulus b).continuous.comp
    (continuous_fst.prodMk (continuous_fst.comp hr)))).prodMk (continuous_snd.comp hr)

private theorem native_injective (b : Bool) : Function.Injective (native b) := by
  intro q q' h
  have hh := congrArg Prod.fst h
  have ht := congrArg Prod.snd h
  have hz : (halfAnnulus b (q.1,(openRimParam q.2).val.1)) = halfAnnulus b (q'.1,(openRimParam q'.2).val.1) :=
    Subtype.ext hh
  have hq := (halfAnnulus b).injective hz
  exact Prod.ext (congrArg (fun x : Circle × I ↦ x.1) hq)
    (openRimParam.injective (Subtype.ext (Prod.ext (congrArg (fun x : Circle × I ↦ x.2) hq) ht)))

private def plot (b : Bool) (v : ℝ × ℝ) (r : ℝ) : Pants × I :=
  native b (logarithmicCylinder b (r • v))

private theorem plot_cont (b : Bool) : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ plot b q.1 q.2) :=
  (native_cont b).comp ((logarithmicCylinder_continuous b).comp (continuous_snd.smul continuous_fst))

private theorem model_closed : IsClosed pantsProductBoundary := by
  have hh : pantsProductBoundary = (fun q : Pants × I ↦ ((q.1:ℂ),(q.2:ℝ))) ⁻¹'
      frontier (StandardMarking.compactPants ×ˢ Icc (0:ℝ) 1) :=
    Set.ext mem_pantsProductBoundary_iff_frontier
  rw [hh]
  exact isClosed_frontier.preimage ((continuous_subtypeVal.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd))

variable (p : ℕ) (hp : Odd p) (n : ℤ)
include p hp n in
private theorem plot_mem (b : Bool) (v : SectorRim) {r : ℝ} (hr : r ∈ Ioc (1:ℝ) (6/5)) :
    plot b v.val r ∈ pantsProductBoundary := by
  let q := (placementHomeomorph p hp n).symm (sectorParallelPoint p hp n b v ⟨r,hr⟩).val
  have he : q.val = plot b v.val r := sectorParallelPoint_product p hp n b v ⟨r,hr⟩
  exact he ▸ q.property

include p hp n in
private theorem plot_mem_closed (b : Bool) (v : SectorRim) (r : SectorDepth) :
    plot b v.val r.val ∈ pantsProductBoundary := by
  rcases r.property.1.eq_or_lt with he|hl
  · rw [← he]
    have hpair : Continuous (fun t : ℝ ↦ (v.val,t)) := continuous_const.prodMk continuous_id
    have hc := (plot_cont b).comp hpair
    have ht : Tendsto (fun t : ℝ ↦ plot b v.val t) (𝓝[>] 1) (𝓝 (plot b v.val 1)) :=
      hc.continuousAt.continuousWithinAt
    apply model_closed.mem_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds (by norm_num : (1:ℝ) < 6/5))] with t ht hu
    exact plot_mem p hp n b v ⟨ht,hu.le⟩
  · exact plot_mem p hp n b v ⟨hl,r.property.2⟩

/-- The actual closed exterior band on the selected side of the separating cuff. -/
def closedSectorBand (b : Bool) : C(SectorRim × SectorDepth,boundaryFaces p hp) :=
  (placementHomeomorph p hp n).toContinuousMap.comp
    ⟨fun q ↦ ⟨plot b q.1.val q.2.val,plot_mem_closed p hp n b q.1 q.2⟩,
      ((plot_cont b).comp ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd))).subtype_mk _⟩

/-- Every positive depth is exactly the previously selected physical parallel. -/
theorem closedSectorBand_parallel (b : Bool) (v : SectorRim) (r : Ioc (1:ℝ) (6/5)) :
    closedSectorBand p hp n b (v,⟨r.val,r.property.1.le,r.property.2⟩) =
      (sectorParallelPoint p hp n b v r).val := by
  apply (placementHomeomorph p hp n).symm.injective
  change (placementHomeomorph p hp n).symm ((placementHomeomorph p hp n) _) = _
  rw [Homeomorph.symm_apply_apply]
  exact Subtype.ext (sectorParallelPoint_product p hp n b v r).symm

/-- The full closed radial band embeds in the physical boundary, including the slit. -/
theorem closedSectorBand_embedding (b : Bool) : IsClosedEmbedding (closedSectorBand p hp n b) := by
  apply (closedSectorBand p hp n b).continuous.isClosedEmbedding
  rintro ⟨v,r⟩ ⟨w,t⟩ he
  have hm := congrArg Subtype.val ((placementHomeomorph p hp n).injective he)
  have hn := (native_injective b) hm
  have bound (u : SectorRim) (s : SectorDepth) : ‖s.val • u.val‖ = s.val := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith [s.property.1])]
    simp
  have h := logarithmicCylinder_injOn b (x₁:=r.val • v.val) (by simpa [bound] using r.property.2)
    (x₂:=t.val • w.val) (by simpa [bound] using t.property.2) hn
  have heq : r = t := Subtype.ext (by simpa only [bound] using congrArg norm h)
  subst t
  have hp' : r.val ≠ 0 := by linarith [r.property.1]
  exact Prod.ext (Subtype.ext ((smul_right_injective _ hp') h)) rfl

/-- The inner edge of the exterior band, with its native square-perimeter parameter. -/
def sectorSlit (b : Bool) : C(SectorRim,boundaryFaces p hp) :=
  (closedSectorBand p hp n b).comp ⟨fun v ↦ (v,⟨1,by norm_num,by norm_num⟩),continuous_id.prodMk continuous_const⟩

/-- Exterior parallels converge to the prescribed physical slit point, jointly in the
perimeter direction and radial depth. -/
theorem tendsto_sectorParallelPoint (b : Bool) {ι : Type*} {l : Filter ι}
    {u : ι → SectorRim} {v : SectorRim} (hu : Tendsto u l (𝓝 v))
    {r : ι → Ioc (1:ℝ) (6/5)} (hr : Tendsto (fun i ↦ (r i).val) l (𝓝 1)) :
    Tendsto (fun i ↦ (sectorParallelPoint p hp n b (u i) (r i)).val)
      l (𝓝 (sectorSlit p hp n b v)) := by
  let t (i : ι) : SectorDepth := ⟨(r i).val,(r i).property.1.le,(r i).property.2⟩
  let t₀ : SectorDepth := ⟨1,by norm_num,by norm_num⟩
  have ht : Tendsto t l (𝓝 t₀) := tendsto_subtype_rng.mpr hr
  rw [show sectorSlit p hp n b v = closedSectorBand p hp n b (v,t₀) from rfl]
  simpa only [Function.comp_def, t, closedSectorBand_parallel] using
    (closedSectorBand p hp n b).continuous.continuousAt.tendsto.comp (hu.prodMk_nhds ht)

/-- The endpoint of each approach ray lies on the physical separating chord. -/
theorem sectorSlit_on_chord (b : Bool) (v : SectorRim) :
    realCoordinate ((placementHomeomorph p hp n).symm (sectorSlit p hp n b v)) = 1/2 := by
  change realCoordinate ((placementHomeomorph p hp n).symm ((placementHomeomorph p hp n) _)) = _
  rw [Homeomorph.symm_apply_apply]
  change (halfAnnulus b ((logarithmicCylinder b ((1:ℝ) • v.val)).1,
    (openRimParam (logarithmicCylinder b ((1:ℝ) • v.val)).2).val.1)).val.val.re = _
  rw [one_smul]
  obtain ⟨ha,ht⟩ := logarithmicCylinder_square b (x:=v.val) (by simp)
  rw [(openRimParam_outer _).mpr ht]
  exact (halfAnnulus_on_chord b _).mpr ha

theorem sectorSlit_embedding (b : Bool) : IsClosedEmbedding (sectorSlit p hp n b) := by
  apply (sectorSlit p hp n b).continuous.isClosedEmbedding
  intro v w h
  exact congrArg Prod.fst ((closedSectorBand_embedding p hp n b).injective h)

/-- Every point of the wound geometric slit occurs as the limiting direction of one
and only one ray on the chosen side. -/
theorem sectorSlit_range (b : Bool) : range (sectorSlit p hp n b) =
    range (fun w : Circle ↦ placementHomeomorph p hp n (modelCuff w)) := by
  let e := modelCuff_closed.isEmbedding.toHomeomorph
  let k : Circle ≃ₜ SectorRim := TauCeti.sphereHomeomorphOfFinrankEq (by simp)
  let g (v : SectorRim) : range modelCuff :=
    ⟨(placementHomeomorph p hp n).symm (sectorSlit p hp n b v),modelCuff_range ▸ sectorSlit_on_chord p hp n b v⟩
  have hg : Continuous g := ((placementHomeomorph p hp n).symm.continuous.comp (sectorSlit p hp n b).continuous).subtype_mk _
  have hi : Function.Injective g := fun v w h ↦ (sectorSlit_embedding p hp n b).injective
    ((placementHomeomorph p hp n).symm.injective (congrArg Subtype.val h))
  have hs := Continuous.surjective_of_injective (E:=EuclideanSpace ℝ (Fin 1)) (F:=EuclideanSpace ℝ (Fin 1))
    (e.symm.continuous.comp (hg.comp k.continuous)) (e.symm.injective.comp (hi.comp k.injective)) rfl
  have hsur : Function.Surjective g := by
    intro y
    obtain ⟨w,hw⟩ := hs (e.symm y)
    exact ⟨k w,e.symm.injective hw⟩
  ext q
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨w,hw⟩ := (g v).property
    exact ⟨w,(placementHomeomorph p hp n).symm.injective (by simpa using hw)⟩
  · rintro ⟨w,rfl⟩
    obtain ⟨v,hv⟩ := hsur (e w)
    exact ⟨v,(placementHomeomorph p hp n).symm.injective (by simpa [g,e] using congrArg Subtype.val hv)⟩

/-- The two closed physical bands both end on the entire marked cuff at every rounding time. -/
theorem roundedSectorSlit_range (s : I) (b : Bool) :
    range (fun v ↦ (physicalAmbient p hp n s (sectorSlit p hp n b v)).val) = range (roundedCuff p hp n s) := by
  have hsharp : range (fun v ↦ (sectorSlit p hp n b v).val) = range (cuff p hp n) := by
    change range (Subtype.val ∘ sectorSlit p hp n b) = _
    rw [range_comp, sectorSlit_range, ← range_comp]
    rfl
  ext z
  constructor
  · rintro ⟨v,rfl⟩
    apply (mem_roundedCuff_iff p hp n s _).mpr
    exact hsharp ▸ mem_range_self v
  · rintro ⟨w,rfl⟩
    let y := (perimeter p hp n).toCircle w
    have hround : (physicalAmbient p hp n s y).val ∈ range (roundedCuff p hp n s) := ⟨w,rfl⟩
    obtain ⟨v,hv⟩ := hsharp.symm ▸ (mem_roundedCuff_iff p hp n s y).mp hround
    exact ⟨v,congrArg (fun q : boundaryFaces p hp ↦ (physicalAmbient p hp n s q).val) (Subtype.ext hv)⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
