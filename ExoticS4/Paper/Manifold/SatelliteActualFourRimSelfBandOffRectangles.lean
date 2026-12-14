import ExoticS4.Paper.Manifold.SatelliteActualFourRoundedRimClosedNonzero
import ExoticS4.Paper.Manifold.SatelliteActualFourRimSelfBandGerms

/-! # Comparison germs outside the four closed marked rim rectangles -/

open TauCeti Set Filter Topology Manifold
open scoped unitInterval Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open StandardMarking

private abbrev Boundary (p : ℕ) (hp : Odd p) := ↥((𝓡∂ 3).boundary (Bar p hp))
private abbrev Comparison (p : ℕ) (hp : Odd p) := MarkedSurface ≃ₜ Boundary p hp

open private germEq_at_image from
  ExoticS4.Paper.Manifold.SatelliteFourRimFrontier
open private BoundaryComparisonGermEq.precompose from
  ExoticS4.Paper.Manifold.SatelliteFourRimCorrectionsWithSmoothSelfBands

/-- Given pointwise agreement outside the four actual open marked rectangles, the
self-band-corrected comparisons and their inverses agree as germs over every target
outside the images of the four closed marked rectangles
(X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem ActualFourRoundedRimComparison.selfBandCorrection_germs_off_rectangles
    {p : ℕ} {hp : Odd p} {n : ℤ} {s : I} {M : Comparison p hp} {ε : ℝ}
    {P : ∀ b, RegularRimAngularIntervals b ε}
    (W : ActualFourRoundedRimComparison p hp n s M P) (hW : W.AgreesOffOpenRectangles)
    {R : Bool → ℝ} {hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15)}
    {δ : Fin 2 → ℝ} (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1)
    (y : Boundary p hp) (hy : y ∉ ⋃ i : Bool × Bool, range (W.rectangle i.1 i.2).target) :
    let S := intrinsicSmoothSelfBandCorrection hδ hR
    let J := S.trans W.homeomorph
    let T := S.trans M
    BoundaryComparisonGermEq J T y ∧ J.symm =ᶠ[𝓝 y] T.symm := by
  let A (i : Bool × Bool) := markedRimPatch (if i.2 then 1 else 0) (W.rectangle i.1 i.2).old
  have hx : M.symm y ∉ ⋃ i, closure (A i) := by
    intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    apply hy
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    rw [← (W.rectangle i.1 i.2).image_closure_eq_range]
    exact ⟨M.symm y, hi, M.apply_symm_apply y⟩
  have hclosed : IsClosed (⋃ i, closure (A i)) :=
    isClosed_iUnion_of_finite fun _ ↦ isClosed_closure
  have he : W.homeomorph =ᶠ[𝓝 (M.symm y)] M := by
    filter_upwards [hclosed.isOpen_compl.mem_nhds hx] with z hz
    apply hW
    intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact hz (mem_iUnion.mpr ⟨i, subset_closure hi⟩)
  have hg : BoundaryComparisonGermEq W.homeomorph M y := by
    simpa only [M.apply_symm_apply] using (germEq_at_image he)
  have hs := BoundaryComparisonGermEq.precompose hg (intrinsicSmoothSelfBandCorrection hδ hR)
  exact ⟨hs, hs.symm_eventuallyEq⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
