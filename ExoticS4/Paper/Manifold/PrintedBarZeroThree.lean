import ExoticS4.Paper.Manifold.SeamZeroPrintedCycle

/-!
# The independent printed-order seam pair for bar 03

Relabel only the first pants of the seam pair. The two physical seam
images and their closed height truncations are preserved, and the second
pants retains the existing seam-three marking (X l.589–605 and 640–648).
-/

set_option autoImplicit false

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar

open BarPantsCollar BarAttachment

private def printedParameters : Parameters ≃ₜ Parameters :=
  seamZeroPrintedDomain.sumCongr (Homeomorph.refl Domain)

private theorem printedParameters_smooth :
    ContMDiff model model ∞ printedParameters ∧ ContMDiff model model ∞ printedParameters.symm := by
  obtain ⟨hf,hi⟩ := seamZeroPrintedDomain_smooth
  exact ⟨(ContMDiff.inl.comp hf).sumElim ContMDiff.inr,(ContMDiff.inl.comp hi).sumElim ContMDiff.inr⟩

namespace BarAttachment.SeamPair

variable {M : Type} [TopologicalSpace M]

/-- Express the first side of a seam-zero pair in the printed coordinate,
both in the original core and after its open inclusion in the three-bar space. -/
def withPrintedSeamZero (S : SeamPair M) : SeamPair M where
  chart := printedParameters.toOpenPartialHomeomorph.trans S.chart
  source := by
    rw [OpenPartialHomeomorph.trans_source,S.source]
    simp

@[simp] theorem withPrintedSeamZero_inl (S : SeamPair M) (p : Domain) :
    S.withPrintedSeamZero.chart (.inl p) = S.chart (.inl (seamZeroPrintedDomain p)) := rfl

@[simp] theorem withPrintedSeamZero_inr (S : SeamPair M) (p : Domain) :
    S.withPrintedSeamZero.chart (.inr p) = S.chart (.inr p) := rfl

/-- The receiving region in the core is exactly the same open set. -/
@[simp] theorem withPrintedSeamZero_target (S : SeamPair M) :
    S.withPrintedSeamZero.chart.target = S.chart.target := by
  rw [withPrintedSeamZero,OpenPartialHomeomorph.trans_target]
  simp

/-- All closed height truncations are preserved under the printed relabeling. -/
theorem withPrintedSeamZero_hasClosedTruncations (S : SeamPair M) (hS : S.HasClosedTruncations) :
    S.withPrintedSeamZero.HasClosedTruncations := by
  refine ⟨fun R ↦ ?_,hS.2⟩
  have he : (fun p : Domain ↦ S.withPrintedSeamZero.chart (.inl p)) '' {p | p.2.2 ≤ R} =
      (fun p : Domain ↦ S.chart (.inl p)) '' {p | p.2.2 ≤ R} := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨seamZeroPrintedDomain p,hp,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      refine ⟨seamZeroPrintedDomain.symm p,hp,?_⟩
      exact congrArg (fun q ↦ S.chart (.inl q)) (seamZeroPrintedDomain.apply_symm_apply p)
  rw [he]
  exact hS.1 R

end BarAttachment.SeamPair

/-- Bar 03 with printed-order coordinates on seam zero and its existing
marked coordinates on seam three. -/
abbrev barZeroThreePrintedSeamPair := barZeroThreeMarkedSeamPair.withPrintedSeamZero

/-- Both directions of the alternative seam pair are smooth in the original
four-dimensional core atlas. -/
theorem barZeroThreePrintedSeamPair_smooth :
    ContMDiff model 𝓘(ℝ, ℂ × ℂ) ∞ barZeroThreePrintedSeamPair.chart ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) model ∞ barZeroThreePrintedSeamPair.chart.symm barZeroThreePrintedSeamPair.chart.target := by
  have ht : barZeroThreePrintedSeamPair.chart.target ⊆ barZeroThreeMarkedSeamPair.chart.target := fun _ h ↦ h.1
  exact ⟨barZeroThreeMarkedSeamPair_smooth.comp printedParameters_smooth.1,
    printedParameters_smooth.2.comp_contMDiffOn (barZeroThreeMarkedSeamPair_symm_smooth.mono ht)⟩

theorem barZeroThreePrintedSeamPair_hasClosedTruncations : barZeroThreePrintedSeamPair.HasClosedTruncations :=
  barZeroThreeMarkedSeamPair.withPrintedSeamZero_hasClosedTruncations barZeroThreeMarkedSeamPair_hasClosedTruncations

end ExoticS4.KnotBar
