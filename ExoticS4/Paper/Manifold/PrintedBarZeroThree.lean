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

attribute [local instance] finrank_real_complex_fact'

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

/-- At the physical point with printed parameter `p`, the printed attachment
uses exactly `p` on the bar side (X l.597–605, 633–648). -/
theorem attachment_withPrintedSeamZero_inl (S : SeamPair M) (H : KnotBarPiece)
    (a b : Fin 2 → ℤ) (p : Domain) :
    attachment S.withPrintedSeamZero H a b (S.chart (.inl (seamZeroPrintedDomain p))) =
      collar H 0 (a 0) (b 0) p :=
  attachment_chart S.withPrintedSeamZero H a b (.inl p)

/-- At the same physical point the previous attachment applies its shear
after the pants cycle. Pulling the shear back retains a constant rotation
as well as the two changed exponents (X l.597–605, 633–648). -/
theorem attachment_at_printedSeamZero (S : SeamPair M) (H : KnotBarPiece)
    (a b : Fin 2 → ℤ) (p : Domain) :
    attachment S H a b (S.chart (.inl (seamZeroPrintedDomain p))) =
      rawCollar H 0
        (p.1 * ((-1 : Circle) ^ (b 0) * multiplier (-a 0 - b 0) (a 0) p.2.1),
          (seamZeroPantsCycle p.2.1, p.2.2)) :=
  (attachment_chart S H a b (.inl (seamZeroPrintedDomain p))).trans
    (congrArg (rawCollar H 0)
      (Prod.ext (congrArg (p.1 * ·) (seamZeroPantsCycle_multiplier (a 0) (b 0) p.2.1)) rfl))

/-- Equality of the two gluing maps at a given seam-zero point, for the
same shears, is equivalent to the pants cycle fixing its parameter
(X l.597–605, 633–648). -/
theorem attachment_at_printedSeamZero_eq_iff (S : SeamPair M) (H : KnotBarPiece)
    (a b : Fin 2 → ℤ) (p : Domain) :
    attachment S H a b (S.chart (.inl (seamZeroPrintedDomain p))) =
      attachment S.withPrintedSeamZero H a b (S.chart (.inl (seamZeroPrintedDomain p))) ↔
        seamZeroPrintedDomain p = p := by
  simpa only [attachment_withPrintedSeamZero_inl, attachment_chart, paired, Sum.elim_inl]
    using (isOpenEmbedding_collar H 0 (a 0) (b 0)).injective.eq_iff

/-- The attachment maps with fixed circle shears differ on their common
first seam. The printed pants parameter 2 maps to the native parameter
1/2, so retaining the bar-side parametrization changes the gluing
(X l.597–605, 633–648). -/
theorem exists_attachment_ne_withPrintedSeamZero (S : SeamPair M) (H : KnotBarPiece)
    (a b : Fin 2 → ℤ) :
    ∃ p : Domain, attachment S H a b (S.chart (.inl (seamZeroPrintedDomain p))) ≠
      attachment S.withPrintedSeamZero H a b (S.chart (.inl (seamZeroPrintedDomain p))) := by
  let z : pants := ⟨2, by norm_num [pants, PantsShear.pants]⟩
  refine ⟨(1, z, 0), fun h ↦ ?_⟩
  have hz := congrArg (fun q : Domain ↦ (q.2.1 : ℂ))
    ((attachment_at_printedSeamZero_eq_iff S H a b _).mp h)
  change (seamZeroPantsCycle z : ℂ) = z.val at hz
  norm_num [seamZeroPantsCycle_apply, z] at hz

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

/-- The inverse of the printed attachment on seam zero, expressed in
the unsheared bar collar coordinates (X l.633–648). -/
theorem printedAttachment_symm_rawCollar (H : KnotBarPiece) (a b : Fin 2 → ℤ) (p : Domain) :
    (attachment barZeroThreePrintedSeamPair H a b).symm (rawCollar H 0 p) =
      seamZeroPrintedCollar (shear (-(a 0)) (-(b 0)) p) := by
  let S := barZeroThreePrintedSeamPair
  let e := attachment S H a b
  let q := (shearDiffeomorph (a 0) (b 0)).symm p
  have hx : S.chart (.inl q) ∈ e.source :=
    (attachment_source S H a b).symm ▸ S.chart.map_source (S.source.symm ▸ mem_univ _)
  have he : e (S.chart (.inl q)) = rawCollar H 0 p :=
    (attachment_chart S H a b (.inl q)).trans
      (congrArg (rawCollar H 0) ((shearDiffeomorph (a 0) (b 0)).apply_symm_apply p))
  exact (congrArg e.symm he).symm.trans (e.left_inv hx)

open TauCeti.Manifold.Orientation in
/-- The orientation comparison for the actual printed seam-zero gluing
in native bar coordinates (X l.633–648). -/
theorem printedAttachment_symm_orientationSign (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ × ℂ) OSpace
      (Fin (1 + (2 * Module.finrank ℂ ℂ + 1)))) (p : Domain) :
    let q := Complex.orientation.sphereOrientation.prod
      ((TauCeti.complexManifoldOrientation ℂ pants).prod real)
    let h := shear (-(a 0)) (-(b 0))
    orientationSign q o ((attachment barZeroThreePrintedSeamPair H a b).symm ∘ rawCollar H 0) p =
      orientationSign q o seamZeroBarCollar (seamZeroPrintedDomain (h p)) *
        orientationSign q q h p :=
  let q := Complex.orientation.sphereOrientation.prod
    ((TauCeti.complexManifoldOrientation ℂ pants).prod real)
  (congrArg (fun f : Domain → OSpace ↦ orientationSign q o f p)
    (funext (printedAttachment_symm_rawCollar H a b))).trans
    (seamZeroInverseAttachment_orientationSign o (a 0) (b 0) p)

theorem barZeroThreePrintedSeamPair_hasClosedTruncations : barZeroThreePrintedSeamPair.HasClosedTruncations :=
  barZeroThreeMarkedSeamPair.withPrintedSeamZero_hasClosedTruncations barZeroThreeMarkedSeamPair_hasClosedTruncations

end ExoticS4.KnotBar
