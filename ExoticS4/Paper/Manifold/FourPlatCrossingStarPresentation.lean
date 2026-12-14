import ExoticS4.Paper.Manifold.FourPlatCrossingStarUniversalProperty
import Mathlib.GroupTheory.PresentedGroup

/-!
# The presentation of the marked crossing complement

The five generators consist of the two upper basis elements, the nonpreferred
stable letter, and the two lower basis elements. The three outside and two inside
relators use the images of the corresponding overlap generators under the based vertex maps.
See X, lines 947–955 and 1034–1039.
-/

open Set Metric MulOpposite
open OAI.AlgebraicTopology.VanKampen

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

/-- Free bases at the actual marked vertices and overlaps of the crossing cover
(X l.947–955 and 1034–1039). -/
structure CrossingChartBases where
  /-- The upper vertex in traversal order. -/
  upper : crossingChartStar.CenterGroup ≃* FreeGroup (Fin 2)
  /-- The lower vertex in traversal order. -/
  lower : crossingChartStar.SideGroup () ≃* FreeGroup (Fin 2)
  /-- The outside overlap in Mathlib's fundamental group convention. -/
  outside : FundamentalGroup (Side ((closedBall (-1 : ℂ) 1)ᶜ)) outsideMark ≃* FreeGroup (Fin 3)
  /-- The inside overlap in Mathlib's fundamental group convention. -/
  inside : FundamentalGroup (Side (ball (-1 : ℂ) 1)) insideMark ≃* FreeGroup (Fin 2)

namespace CrossingChartBases

variable (B : CrossingChartBases)

/-- Given the upper vertex basis, express an upper vertex loop as a word in the presentation
(X l.947–955 and 1034–1039). -/
def upperWord : crossingChartStar.CenterGroup →* FreeGroup (Fin 3 ⊕ Bool) :=
  (FreeGroup.map (Sum.inl ∘ Fin.castSucc)).comp B.upper.toMonoidHom

/-- Given the lower vertex basis, express a lower vertex loop as a word in the presentation
(X l.947–955 and 1034–1039). -/
def lowerWord : crossingChartStar.SideGroup () →* FreeGroup (Fin 3 ⊕ Bool) :=
  (FreeGroup.map (fun i ↦ Sum.inr (i == 1))).comp B.lower.toMonoidHom

/-- The nonpreferred crossing stable letter, in its native traversal orientation
(X l.947–955 and 1034–1039). -/
def stableWord : FreeGroup (Fin 3 ⊕ Bool) := FreeGroup.of (Sum.inl 2)

/-- The outside relator for one marked generator, with lower word followed by inverse upper
word (X l.947–955 and 1034–1039). -/
def outsideRelator (i : Fin 3) : FreeGroup (Fin 3 ⊕ Bool) :=
  let p := op (B.outside.symm (FreeGroup.of i))
  B.lowerWord (crossingChartStar.right () false p) *
    (B.upperWord (crossingChartStar.left () false p))⁻¹

/-- The inside relator for one marked generator, with the upper word conjugated by the
inverse stable letter before comparing to the lower word (X l.947–955 and 1034–1039). -/
def insideRelator (i : Fin 2) : FreeGroup (Fin 3 ⊕ Bool) :=
  let p := op (B.inside.symm (FreeGroup.of i))
  stableWord⁻¹ * B.upperWord (crossingChartStar.left () true p) * stableWord *
    (B.lowerWord (crossingChartStar.right () true p))⁻¹

/-- The five actual marked overlap relators (X l.947–955 and 1034–1039). -/
def relators : Set (FreeGroup (Fin 3 ⊕ Bool)) :=
  range B.outsideRelator ∪ range B.insideRelator

private theorem presentationEdgeEquations :
    crossingChartStarEdgeEquations B.outside B.inside
      ((PresentedGroup.mk B.relators).comp B.upperWord)
      ((PresentedGroup.mk B.relators).comp B.lowerWord)
      (PresentedGroup.mk B.relators stableWord) := by
  let q := PresentedGroup.mk B.relators
  constructor
  · intro i
    let p : crossingChartStar.OverlapGroup () false := op (B.outside.symm (FreeGroup.of i))
    have hr : B.outsideRelator i ∈ B.relators := Or.inl (mem_range_self i)
    have h := PresentedGroup.one_of_mem hr
    change q (B.lowerWord (crossingChartStar.right () false p) *
      (B.upperWord (crossingChartStar.left () false p))⁻¹) = 1 at h
    rw [map_mul, map_inv, mul_inv_eq_one] at h
    exact h.symm
  · intro i
    let p : crossingChartStar.OverlapGroup () true := op (B.inside.symm (FreeGroup.of i))
    let u := q (B.upperWord (crossingChartStar.left () true p))
    let v := q (B.lowerWord (crossingChartStar.right () true p))
    let t := q stableWord
    have hr : B.insideRelator i ∈ B.relators := Or.inr (mem_range_self i)
    have h := PresentedGroup.one_of_mem hr
    change q (stableWord⁻¹ * B.upperWord (crossingChartStar.left () true p) * stableWord *
      (B.lowerWord (crossingChartStar.right () true p))⁻¹) = 1 at h
    simp only [map_mul, map_inv, mul_inv_eq_one] at h
    change t⁻¹ * u * t = v at h
    change u = t * v * t⁻¹
    rw [← h]
    group

private theorem exists_chartToPresentation :
    ∃ F : Loops ChartLinkComplement crossingChartStar.basepoint →* PresentedGroup B.relators,
      F.comp crossingChartStar.fromU = (PresentedGroup.mk B.relators).comp B.upperWord ∧
        F.comp (crossingChartStar.fromV ()) = (PresentedGroup.mk B.relators).comp B.lowerWord ∧
        F (crossingChartStar.stableLetter () true) = PresentedGroup.mk B.relators stableWord :=
  ((crossingChartStar_mapping_iff B.outside B.inside _ _ _).mpr B.presentationEdgeEquations).exists

private def chartToPresentation :
    Loops ChartLinkComplement crossingChartStar.basepoint →* PresentedGroup B.relators :=
  B.exists_chartToPresentation.choose

private theorem chartToPresentation_upper (p : crossingChartStar.CenterGroup) :
    B.chartToPresentation (crossingChartStar.fromU p) =
      PresentedGroup.mk B.relators (B.upperWord p) :=
  DFunLike.congr_fun B.exists_chartToPresentation.choose_spec.1 p

private theorem chartToPresentation_lower (p : crossingChartStar.SideGroup ()) :
    B.chartToPresentation (crossingChartStar.fromV () p) =
      PresentedGroup.mk B.relators (B.lowerWord p) :=
  DFunLike.congr_fun B.exists_chartToPresentation.choose_spec.2.1 p

private theorem chartToPresentation_stable :
    B.chartToPresentation (crossingChartStar.stableLetter () true) =
      PresentedGroup.mk B.relators stableWord :=
  B.exists_chartToPresentation.choose_spec.2.2

/-- The chart-complement loop corresponding to an alphabet symbol. The upper and lower
symbols use their chosen vertex bases in traversal order. The third generator denotes the
nonpreferred stable letter (X l.947–955 and 1034–1039). -/
def nativeGenerator : Fin 3 ⊕ Bool → Loops ChartLinkComplement crossingChartStar.basepoint
  | Sum.inl k => Fin.lastCases (crossingChartStar.stableLetter () true)
      (fun i ↦ crossingChartStar.fromU (B.upper.symm (FreeGroup.of i))) k
  | Sum.inr false => crossingChartStar.fromV () (B.lower.symm (FreeGroup.of 0))
  | Sum.inr true => crossingChartStar.fromV () (B.lower.symm (FreeGroup.of 1))

private def evaluateWord : FreeGroup (Fin 3 ⊕ Bool) →*
    Loops ChartLinkComplement crossingChartStar.basepoint :=
  FreeGroup.lift B.nativeGenerator

private theorem evaluateWord_upper (p : crossingChartStar.CenterGroup) :
    B.evaluateWord (B.upperWord p) = crossingChartStar.fromU p := by
  have he : B.evaluateWord.comp (FreeGroup.map (Sum.inl ∘ Fin.castSucc)) =
      crossingChartStar.fromU.comp B.upper.symm.toMonoidHom := by
    apply FreeGroup.ext_hom
    intro i
    simp [evaluateWord, nativeGenerator]
  have hp := DFunLike.congr_fun he (B.upper p)
  simpa only [upperWord, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, B.upper.symm_apply_apply]
    using hp

private theorem evaluateWord_lower (p : crossingChartStar.SideGroup ()) :
    B.evaluateWord (B.lowerWord p) = crossingChartStar.fromV () p := by
  have he : B.evaluateWord.comp (FreeGroup.map (fun i ↦ Sum.inr (i == 1))) =
      (crossingChartStar.fromV ()).comp B.lower.symm.toMonoidHom := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp [evaluateWord, nativeGenerator]
  have hp := DFunLike.congr_fun he (B.lower p)
  simpa only [lowerWord, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, B.lower.symm_apply_apply]
    using hp

private theorem evaluateWord_stable :
    B.evaluateWord stableWord = crossingChartStar.stableLetter () true := by
  rw [evaluateWord, stableWord, FreeGroup.lift_apply_of]
  change Fin.lastCases (motive := fun _ ↦ Loops ChartLinkComplement crossingChartStar.basepoint)
    (crossingChartStar.stableLetter () true)
    (fun j ↦ crossingChartStar.fromU (B.upper.symm (FreeGroup.of j))) (Fin.last 2) = _
  exact Fin.lastCases_last

private theorem evaluateWord_relators (r : FreeGroup (Fin 3 ⊕ Bool)) (hr : r ∈ B.relators) :
    B.evaluateWord r = 1 := by
  rcases hr with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · let p : crossingChartStar.OverlapGroup () false := op (B.outside.symm (FreeGroup.of i))
    have he := crossingChartStar.compat () false p
    have hpreferred : crossingChartStar.stableLetter () false = 1 :=
      crossingChartStar.stableLetter_preferred ()
    simp only [hpreferred, MulAut.conj_apply, one_mul, inv_one, mul_one] at he
    change B.evaluateWord (B.lowerWord (crossingChartStar.right () false p) *
      (B.upperWord (crossingChartStar.left () false p))⁻¹) = 1
    rw [map_mul, map_inv, evaluateWord_lower, evaluateWord_upper, he, mul_inv_cancel]
  · let p : crossingChartStar.OverlapGroup () true := op (B.inside.symm (FreeGroup.of i))
    have he := crossingChartStar.compat () true p
    simp only [MulAut.conj_apply] at he
    change B.evaluateWord (stableWord⁻¹ * B.upperWord (crossingChartStar.left () true p) *
      stableWord * (B.lowerWord (crossingChartStar.right () true p))⁻¹) = 1
    simp only [map_mul, map_inv, evaluateWord_upper, evaluateWord_lower, evaluateWord_stable, he]
    group

private def presentationToChart :
    PresentedGroup B.relators →* Loops ChartLinkComplement crossingChartStar.basepoint :=
  PresentedGroup.toGroup B.evaluateWord_relators

private theorem presentationToChart_of (a : Fin 3 ⊕ Bool) :
    B.presentationToChart (PresentedGroup.of a) = B.nativeGenerator a :=
  PresentedGroup.toGroup.of _

private theorem presentationToChart_mk (w : FreeGroup (Fin 3 ⊕ Bool)) :
    B.presentationToChart (PresentedGroup.mk B.relators w) = B.evaluateWord w :=
  rfl

private theorem chartToPresentation_leftInverse :
    B.presentationToChart.comp B.chartToPresentation =
      MonoidHom.id (Loops ChartLinkComplement crossingChartStar.basepoint) := by
  apply crossingChartStar_lift_unique
  · apply MonoidHom.ext
    intro p
    change B.presentationToChart (B.chartToPresentation (crossingChartStar.fromU p)) = _
    rw [chartToPresentation_upper, presentationToChart_mk, evaluateWord_upper]
    rfl
  · apply MonoidHom.ext
    intro p
    change B.presentationToChart (B.chartToPresentation (crossingChartStar.fromV () p)) = _
    rw [chartToPresentation_lower, presentationToChart_mk, evaluateWord_lower]
    rfl
  · change
      B.presentationToChart
          (B.chartToPresentation (crossingChartStar.stableLetter () true)) =
        crossingChartStar.stableLetter () true
    rw [chartToPresentation_stable, presentationToChart_mk, evaluateWord_stable]

private theorem chartToPresentation_rightInverse :
    B.chartToPresentation.comp B.presentationToChart =
      MonoidHom.id (PresentedGroup B.relators) := by
  apply PresentedGroup.ext
  intro a
  change B.chartToPresentation (B.presentationToChart (PresentedGroup.of a)) = PresentedGroup.of a
  rw [presentationToChart_of]
  rcases a with i | b
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · change B.chartToPresentation (Fin.lastCases (crossingChartStar.stableLetter () true)
        (fun j ↦ crossingChartStar.fromU (B.upper.symm (FreeGroup.of j))) (Fin.last 2)) = _
      rw [Fin.lastCases_last]
      exact B.chartToPresentation_stable
    · simp [nativeGenerator, chartToPresentation_upper, upperWord, PresentedGroup.of]
  · cases b <;>
      simp [nativeGenerator, chartToPresentation_lower, lowerWord, PresentedGroup.of]

/-- Given the two marked overlap bases and the rank-two vertex bases, the chart-complement
loop group is isomorphic to the free group on the five generators modulo the overlap relators
(X l.947–955 and 1034–1039). -/
def presentationEquiv :
    Loops ChartLinkComplement crossingChartStar.basepoint ≃* PresentedGroup B.relators :=
  MonoidHom.toMulEquiv B.chartToPresentation B.presentationToChart
    B.chartToPresentation_leftInverse B.chartToPresentation_rightInverse

/-- Given the crossing cover bases, the presentation sends each upper vertex class to its word
in the chosen upper basis (X l.947–955 and 1034–1039). -/
theorem presentationEquiv_upper (p : crossingChartStar.CenterGroup) :
    B.presentationEquiv (crossingChartStar.fromU p) =
      PresentedGroup.mk B.relators (B.upperWord p) :=
  B.chartToPresentation_upper p

/-- Given the crossing cover bases, the presentation sends each lower vertex class to its word
in the chosen lower basis (X l.947–955 and 1034–1039). -/
theorem presentationEquiv_lower (p : crossingChartStar.SideGroup ()) :
    B.presentationEquiv (crossingChartStar.fromV () p) =
      PresentedGroup.mk B.relators (B.lowerWord p) :=
  B.chartToPresentation_lower p

/-- Given the crossing cover bases, the presentation sends the nonpreferred stable letter to
the third generator
(X l.947–955 and 1034–1039). -/
theorem presentationEquiv_stable :
    B.presentationEquiv (crossingChartStar.stableLetter () true) =
      PresentedGroup.of (Sum.inl 2) :=
  B.chartToPresentation_stable

/-- Given the crossing cover bases, every presentation generator maps back to its specified
chart loop
(X l.947–955 and 1034–1039). -/
@[simp]
theorem presentationEquiv_symm_of (a : Fin 3 ⊕ Bool) :
    B.presentationEquiv.symm (PresentedGroup.of a) = B.nativeGenerator a :=
  B.presentationToChart_of a

/-- Given the crossing cover bases, each of the five specified chart loops maps to the
corresponding presentation generator
(X l.947–955 and 1034–1039). -/
@[simp]
theorem presentationEquiv_nativeGenerator (a : Fin 3 ⊕ Bool) :
    B.presentationEquiv (B.nativeGenerator a) = PresentedGroup.of a := by
  rw [← B.presentationEquiv_symm_of, MulEquiv.apply_symm_apply]

end CrossingChartBases

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
