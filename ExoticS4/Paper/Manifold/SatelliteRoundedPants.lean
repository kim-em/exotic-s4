import ExoticS4.Paper.Manifold.SatelliteCutPantsPlane
import ExoticS4.Paper.Manifold.SatelliteRoundedCuff

/-!
# Marked planar pants of the rounded physical satellite boundary

Transport the complete planar charts across the ambient isotopy of the marked
external cuff. The actual two strand meridians stay fixed pointwise. At each
stage the chart domains exhaust the complement of these two meridians and the
rounded external circle, whose based preferred word is the original commutator
(X l.652–656, 864–883).
-/

open Set Topology
open scoped unitInterval commutatorElement

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open EndPantsAnnuli SeparatingSlit DrilledTube CornerRounding

variable (p : ℕ) (hp : Odd p) (n : ℤ)

/-- The marked boundary isotopy fixes each complete actual self meridian pointwise. -/
theorem ambient_strandMeridian (s : I) (b : Bool) (w : Circle) :
    physicalAmbient p hp n s (strandMeridian p hp n b w) = strandMeridian p hp n b w := by
  let z := (placementHomeomorph p hp n).symm (strandMeridian p hp n b w)
  have he : z.val.1.val = EndPantsAnnuli.center b + (w : ℂ)/4 := by
    change ((placementHomeomorph p hp n).symm (placementHomeomorph p hp n _)).val.1.val = _
    rw [Homeomorph.symm_apply_apply]
    exact halfAnnulus_inner b w
  have hn : ‖z.val.1.val‖ ≤ 15/8 := by
    rw [he]
    apply (norm_add_le _ _).trans
    cases b <;> norm_num [EndPantsAnnuli.center]
  have h := physicalAmbient_fixed_inner p hp n s z hn
  simpa only [z, Homeomorph.apply_symm_apply] using h

private theorem mem_fixed_meridian (s : I) (b : Bool) (q : boundaryFaces p hp) :
    physicalAmbient p hp n s q ∈ range (strandMeridian p hp n b) ↔ q ∈ range (strandMeridian p hp n b) := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, (physicalAmbient p hp n s).injective ((ambient_strandMeridian p hp n s b w).trans hw)⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w, (ambient_strandMeridian p hp n s b w).symm⟩

/-- The selected physical side of the rounded external circle, cut by the original middle strand meridian. -/
def roundedSide (s : I) (b : Bool) := {q : boundaryFaces p hp |
  (physicalAmbient p hp n s).symm q ∈ strandRegion p hp n b ∧ q ∉ range (strandMeridian p hp n b)}

private theorem mem_roundedSide (s : I) (b : Bool) (q : boundaryFaces p hp) :
    physicalAmbient p hp n s q ∈ roundedSide p hp n s b ↔ q ∈ cutSide p hp n b := by
  change ((physicalAmbient p hp n s).symm (physicalAmbient p hp n s q) ∈ strandRegion p hp n b ∧
    physicalAmbient p hp n s q ∉ range (strandMeridian p hp n b)) ↔ _
  rw [Homeomorph.symm_apply_apply, mem_fixed_meridian]
  rfl

/-- The whole physical rounding identifies the corresponding marked cut pants sides. -/
def roundCutSide (s : I) (b : Bool) : cutSide p hp n b ≃ₜ roundedSide p hp n s b :=
  ((physicalAmbient p hp n s).image (cutSide p hp n b)).trans (.setCongr (by
    ext q
    obtain ⟨x, rfl⟩ := (physicalAmbient p hp n s).surjective q
    rw [(physicalAmbient p hp n s).injective.mem_set_image]
    exact (mem_roundedSide p hp n s b x).symm))

/-- The physical open charts on the two pants after rounding the external cuff. -/
def roundedChart (s : I) (b : Bool) : OpenPartialHomeomorph (boundaryFaces p hp) ℂ :=
  (physicalAmbient p hp n s).symm.toOpenPartialHomeomorph.trans (planarChart p hp n b)

/-- Every stage of the physical rounding keeps the exact logarithmic direction of each
exterior parallel in the selected planar chart. -/
theorem roundedChart_sectorParallel (s : I) (b : Bool) (v : Metric.sphere (0 : ℝ × ℝ) 1)
    (r : Ioc (1 : ℝ) (6/5)) :
    sectorRead (1-(roundedChart p hp n s b
      (physicalAmbient p hp n s (sectorParallelPoint p hp n b v r).val))⁻¹) =
      (r.val * SectorCollapse.weight (r.val • v.val)) • v.val := by
  change sectorRead (1-(planarChart p hp n b ((physicalAmbient p hp n s).symm
    ((physicalAmbient p hp n s) _)))⁻¹) = _
  rw [Homeomorph.symm_apply_apply, planarChart_apply]
  exact planarEquiv_sectorParallel p hp n b v r

/-- The selected rounded side is the exact source of its planar chart. -/
theorem roundedChart_source (s : I) (b : Bool) : (roundedChart p hp n s b).source = roundedSide p hp n s b := by
  rw [roundedChart, OpenPartialHomeomorph.trans_source, planarChart_source]
  ext q
  obtain ⟨x, rfl⟩ := (physicalAmbient p hp n s).surjective q
  change ((physicalAmbient p hp n s x) ∈ (univ : Set (boundaryFaces p hp)) ∧ (physicalAmbient p hp n s).symm (physicalAmbient p hp n s x) ∈ cutSide p hp n b) ↔ _
  rw [and_iff_right (mem_univ _), Homeomorph.symm_apply_apply, mem_roundedSide]

/-- Each rounded chart has the whole twice-punctured plane as target. -/
theorem roundedChart_target (s : I) (b : Bool) : (roundedChart p hp n s b).target = PantsShear.pants := by
  rw [roundedChart, OpenPartialHomeomorph.trans_target]
  change (planarChart p hp n b).target ∩ (planarChart p hp n b).symm ⁻¹' univ = _
  rw [preimage_univ, inter_univ, planarChart_target]

/-- The sources of the rounded charts are disjoint. -/
theorem roundedCharts_disjoint (s : I) :
    Disjoint (roundedChart p hp n s false).source (roundedChart p hp n s true).source := by
  rw [roundedChart_source, roundedChart_source]
  exact disjoint_left.mpr (fun _ h₀ h₁ ↦ (strandRegion_disjoint p hp n).le_bot ⟨h₀.1, h₁.1⟩)

/-- At every winding and time the two chart domains cover precisely the complement of the three actual cuffs. -/
theorem roundedCharts_cover (s : I) :
    (roundedChart p hp n s false).source ∪ (roundedChart p hp n s true).source =
      ((Subtype.val : boundaryFaces p hp → _) ⁻¹' range (roundedCuff p hp n s) ∪
        range (strandMeridian p hp n false) ∪ range (strandMeridian p hp n true))ᶜ := by
  rw [roundedChart_source, roundedChart_source]
  ext q
  obtain ⟨x, rfl⟩ := (physicalAmbient p hp n s).surjective q
  change (physicalAmbient p hp n s x ∈ roundedSide p hp n s false ∨ physicalAmbient p hp n s x ∈ roundedSide p hp n s true) ↔
    ¬(((physicalAmbient p hp n s x).val ∈ range (roundedCuff p hp n s) ∨
      physicalAmbient p hp n s x ∈ range (strandMeridian p hp n false)) ∨
        physicalAmbient p hp n s x ∈ range (strandMeridian p hp n true))
  rw [mem_roundedSide, mem_roundedSide, mem_roundedCuff_iff, mem_fixed_meridian, mem_fixed_meridian]
  exact Set.ext_iff.mp (cutSide_union p hp n) x

/-- The complete reciprocal marking across the external sector is transported along the ambient isotopy. -/
theorem exists_markedRoundedPants (s : I) (b : Bool) :
    ∃ (c : ℂ) (_ : c ≠ 0) (e : roundedSide p hp n s b ≃ₜ StandardMarking.planarPants) (m : C(Cyl, ℂ)),
      (∀ q : Cyl, m q = 0 ↔ 1/4 ≤ facing b q.1 ∧ |q.2.val| ≤ 1/2) ∧
      (∀ x : stripSide b, (e (roundCutSide p hp n s b (stripHomeomorph p hp n b x))).val⁻¹ = m x.val) ∧
      ∀ q : Cyl, (endRadius q.2 ≤ 1/2 ∨ 2 ≤ endRadius q.2) →
        m q = 1-(endRadius q.2 : ℂ)*(markedAngle b q.1 : ℂ)/c := by
  obtain ⟨c, hc, e, m, h₀, hm, hend⟩ := exists_markedPlanarPants p hp n b
  refine ⟨c, hc, (roundCutSide p hp n s b).symm.trans e, m, h₀, ?_, hend⟩
  intro x
  change (e ((roundCutSide p hp n s b).symm (roundCutSide p hp n s b _))).val⁻¹ = _
  rw [Homeomorph.symm_apply_apply]
  exact hm x

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
