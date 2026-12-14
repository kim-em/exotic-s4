import ExoticS4.Paper.Manifold.SatelliteActualFourRimSelfBandOffRectangles

/-! # Physical supports of the four rounded rim corrections -/

open TauCeti Set Topology Manifold
open scoped unitInterval Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open BarAtlas CornerRounding DrilledTube StandardMarking

private abbrev Boundary (p : ℕ) (hp : Odd p) := ↥((𝓡∂ 3).boundary (Bar p hp))

namespace ActualFourRoundedRimComparison

variable {p : ℕ} {hp : Odd p} {n : ℤ} {s : I} {M : MarkedSurface ≃ₜ Boundary p hp}
  {ε : ℝ} {P : ∀ b, RegularRimAngularIntervals b ε}

/-- Given a four-rim comparison, the union of the physical images of its four closed native
rim rectangles
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def physicalRimSupport (A : ActualFourRoundedRimComparison p hp n s M P) :
    Set (physicalExterior p hp) :=
  ⋃ i : Bool × Bool, (fun y : Boundary p hp ↦ physicalBar p hp y.val) ''
    range (A.rectangle i.1 i.2).target

/-- Given a four-rim comparison, the physical image of each closed native rim rectangle
is the physical image of the closure of its open marked patch
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem physicalRimSupport_eq_iUnion_image_closure
    (A : ActualFourRoundedRimComparison p hp n s M P) :
    A.physicalRimSupport =
      ⋃ i : Bool × Bool, ((fun y : Boundary p hp ↦ physicalBar p hp y.val) ∘ M) ''
        closure (markedRimPatch (if i.2 then 1 else 0) (A.rectangle i.1 i.2).old) := by
  unfold physicalRimSupport
  congr 1
  funext i
  rw [← (A.rectangle i.1 i.2).image_closure_eq_range, image_image]
  rfl

/-- Given a four-rim comparison at the final rounding time that agrees with the reference
off the open rectangles, and a self-height correction, its physical support is compact
and disjoint from the exterior cuff. The self-height-corrected comparison agrees
with its reference wherever the reference image avoids this union
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem physicalRimSupport_compact_disjoint_eqOn
    (A : ActualFourRoundedRimComparison p hp n 1 M P) (hA : A.AgreesOffOpenRectangles)
    {R : Bool → ℝ} {hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15)}
    {δ : Fin 2 → ℝ} (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1) :
    let S := intrinsicSmoothSelfBandCorrection hδ hR
    let T := S.trans M
    let T' := S.trans A.homeomorph
    IsCompact A.physicalRimSupport ∧
    Disjoint A.physicalRimSupport (range (roundedCuff p hp n 1)) ∧
    EqOn T' T ((((fun y : Boundary p hp ↦ physicalBar p hp y.val) ∘ T) ⁻¹'
      A.physicalRimSupport)ᶜ) := by
  intro S T T'
  refine ⟨?_, ?_, ?_⟩
  · rw [A.physicalRimSupport_eq_iUnion_image_closure]
    exact isCompact_iUnion fun _ ↦ isClosed_closure.isCompact.image
      (((physicalBar p hp).continuous.comp continuous_subtypeVal).comp M.continuous)
  · refine disjoint_left.mpr ?_
    intro y hy hc
    obtain ⟨i, ⟨_, ⟨q, rfl⟩, rfl⟩⟩ := mem_iUnion.mp hy
    obtain ⟨k, hk⟩ := hc
    obtain ⟨w, hw⟩ := (modelCuffPhase p hp n 2).surjective k
    have hphysical := A.physical_cuff 2 w
    rw [A.cuff 2 w, hw] at hphysical
    have he : M (markedCuff 2 w) =
        M (pantsInclusion (if i.2 then 1 else 0) ((A.rectangle i.1 i.2).old q)) := by
      rw [(A.rectangle i.1 i.2).original_seam]
      apply Subtype.ext
      apply (physicalBar p hp).injective
      exact hphysical.trans hk
    have hpants : pantsInclusion (if i.2 then 1 else 0) ((A.rectangle i.1 i.2).old q) ∈
        ⋃ j, range (pantsInclusion j) :=
      mem_iUnion_of_mem _ (mem_range_self _)
    rw [pants_complement_cuffs, ← M.injective he] at hpants
    exact hpants (mem_iUnion_of_mem 2 (mem_range_self w))
  · intro x hx
    have hy : T x ∉ ⋃ i : Bool × Bool, range (A.rectangle i.1 i.2).target := by
      intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact hx (mem_iUnion_of_mem i (mem_image_of_mem _ hi))
    have h := (A.selfBandCorrection_germs_off_rectangles hA (hR := hR) hδ (T x) hy).1
    change T'.symm (T x) = T.symm (T x) at h
    rw [T.symm_apply_apply] at h
    exact (T'.symm_apply_eq.mp h).symm

end ActualFourRoundedRimComparison

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
