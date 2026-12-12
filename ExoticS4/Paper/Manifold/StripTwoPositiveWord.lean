import ExoticS4.Paper.Manifold.PrintedFourBarCore

/-!
# The positive word of the physical strip-two crossing

In the printed-order four-bar model, the actual exterior traversal enters
bar 03 on seam zero and exits on seam three. The based loop therefore reads
the inverse of the cover letter, the positive bar-03 direction in the paper.
The preceding 5|0 core connector does not change this word (X l.844–855).
-/

set_option autoImplicit false

noncomputable section

open Set Topology OAI.AlgebraicTopology.VanKampen
open scoped unitInterval OAI.AlgebraicTopology.VanKampen

namespace ExoticS4.KnotBar.PrintedFourBar

open BarPantsCollar BarAttachment CableBar ProductBar FourBarAttachment

variable (H J : KnotBarPiece) (a b c d i j : Fin 2 → ℤ)
local notation "S" => SeamPair.withPrintedSeamZero (FourBarAttachment.seamPair H a b c d)
local notation "ι" => CableHandleAttachment.coreMap H roundedProductBarPiece a b c d taperedEndCollars
local notation "Y" => PrintedFourBar.Space H J a b c d i j
local notation "k" => PrintedFourBar.coreMap H J a b c d i j
local notation "bar" => BarAttachment.barMap S J i j
local notation "E" => BarAttachment.attachment S J i j
local notation "exit" => ExternalCuffTraversal.exit J (i 0) (j 0) (i 1) (j 1)
local notation "crossing" => stripTwo H J a b c d i j
local notation "cl" => Path.Homotopic.Quotient.mk

/-- The based final-bar cover for the printed seam-zero and marked
seam-three pair, with the original core as the source for basing tails. -/
def basedCover (p : Section × Band) : CoreBasedCover E ι := by
  let old := FourBarAttachment.barZeroThreeBasedCover H J a b c d i j p
  let _ := old.connectedLeft
  apply knotBarBasedCover _ old.coreOpen barZeroThreePrintedSeamPair _ J i j
  intro n q
  fin_cases n <;> rfl

local notation "C₄" => basedCover H J a b c d i j

/-- The paper's seam-zero-to-seam-three direction for the final stable
letter is the inverse of the cover's outgoing-1, returning-0 convention. -/
def positiveBar03 (p : Section × Band) : Loops Y (k oBase) := ((C₄ p).stableLetter)⁻¹

/-- The positive final-bar letter has degree one under a character
that kills the entire preceding three-bar space. -/
theorem exists_positiveBar03_degree_trivial_old (p : Section × Band) :
    ∃ χ : Loops Y (k oBase) →* Multiplicative ℤ,
      (∀ z, χ (OpenGlue.leftLoops E (ι oBase) z) = 1) ∧
        χ (positiveBar03 H J a b c d i j p) = Multiplicative.ofAdd 1 := by
  let C := C₄ p
  let _ := C.connectedLeft
  let _ := C.connectedRight
  let q : Loops _ (ι oBase) →* FreeGroup (Fin 0) := 1
  have hq : Function.Surjective q := fun z ↦ ⟨1,Subsingleton.elim _ _⟩
  obtain ⟨F,_,_,hold,hnew⟩ := OpenGlue.exists_freeQuotient C.overlaps (ι oBase) C.sidePoint
    (fun n ↦ ⟨ι (C.point n),C.point_mem n⟩) 0 (fun n ↦ (C.corePath n).map (ι).continuous)
    C.rightPath q hq (fun _ _ ↦ rfl)
  let score : FreeGroup (Fin 0 ⊕ {n : Fin 2 // n ≠ 0}) →* Multiplicative ℤ :=
    FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (-1 : ℤ)
  have hletter : F C.stableLetter = FreeGroup.of (Sum.inr ⟨1,by decide⟩) := hnew 1 (by decide)
  refine ⟨score.comp F,?_,?_⟩
  · intro z
    change score (F (OpenGlue.leftLoops E (ι oBase) z)) = 1
    rw [hold]
    change score (FreeGroup.map Sum.inl 1) = 1
    rw [map_one,map_one]
  change score (F C.stableLetter⁻¹) = _
  erw [map_inv,hletter,map_inv]

/-- The positive bar-03 letter has integral degree one in a cyclic
quotient of the entire printed four-bar group. -/
theorem exists_positiveBar03_degree (p : Section × Band) :
    ∃ χ : Loops Y (k oBase) →* Multiplicative ℤ, χ (positiveBar03 H J a b c d i j p) = Multiplicative.ofAdd 1 := by
  obtain ⟨χ,_,hχ⟩ := exists_positiveBar03_degree_trivial_old H J a b c d i j p
  exact ⟨χ,hχ⟩

/-- The explicit exterior path reads the positive bar-03 letter for any
basing tails in the physical core. -/
theorem stripTwo_reading (p : Section × Band) (e : ExternalCuffTraversal.Entry J)
    (h₁₂ : a 1 + b 1 = 0) (h₄₅ : c 1 + d 1 = 1) (h₀₃ : i 1 + j 1 = 0)
    (α : Path (k oBase) (k (seamZeroPrintedCollar e.val)))
    (β : Path (k oBase) (k (barZeroThreeMarkedSeamPair.chart (.inr (exit e)))))
    (hα : ∀ t, α t ∈ range k) (hβ : ∀ t, β t ∈ range k) :
    toLoop (cl α ▷ cl (crossing e) ▷ (cl β).symm) = positiveBar03 H J a b c d i j p := by
  let C := C₄ p
  let f := ContinuousMap.id Y
  have h₀ : k (seamZeroPrintedCollar e.val) ∈ C.overlapImage f 0 := by
    let x := ι (seamZeroPrintedCollar e.val)
    have hx : x ∈ C.overlaps.regions 0 := ⟨e.val,rfl⟩
    exact ⟨⟨x,hx⟩,(OpenGlue.inl_eq_inr (C.overlaps.region_subset_source 0 hx)).symm⟩
  have h₁ : k (barZeroThreeMarkedSeamPair.chart (.inr (exit e))) ∈ C.overlapImage f 1 := by
    let x := ι (barZeroThreeMarkedSeamPair.chart (.inr (exit e)))
    have hx : x ∈ C.overlaps.regions 1 := ⟨exit e,rfl⟩
    exact ⟨⟨x,hx⟩,(OpenGlue.inl_eq_inr (C.overlaps.region_subset_source 1 hx)).symm⟩
  obtain ⟨w,hw⟩ := C.exists_crossing_of_mem f IsOpenEmbedding.id h₀ h₁ α (crossing e) β
    hα (stripTwo_bar_placement H J a b c d i j e).1 hβ
  have hid : mapLoops f (C.nextCore oBase) = MonoidHom.id _ :=
    (mapLoops_eq_pathGroupMap _ _).trans (PathGroup.map_id _)
  erw [hid] at hw
  refine hw.symm.trans ?_
  exact w.read_zero_one (PrintedFourBar.map_core_eq_one H J a b c d i j h₁₂ h₄₅ h₀₃)
    (PrintedFourBar.map_finalBar_eq_one H J a b c d i j h₁₂ h₄₅ h₀₃ _)

/-- Adding the actual 5|0 core connector before the exterior crossing
retains the same positive word. -/
theorem sevenThroughTwo_reading (p : Section × Band) (v : StripSevenTwoConnector.Entry) (level : ℝ)
    (e : ExternalCuffTraversal.Entry J) (he : e.val = StripSevenTwoConnector.normalizedTarget v.val level)
    (h₁₂ : a 1 + b 1 = 0) (h₄₅ : c 1 + d 1 = 1) (h₀₃ : i 1 + j 1 = 0)
    (α : Path (k oBase) (k (seamFiveCollar v.val)))
    (β : Path (k oBase) (k (barZeroThreeMarkedSeamPair.chart (.inr (exit e)))))
    (hα : ∀ t, α t ∈ range k) (hβ : ∀ t, β t ∈ range k) :
    toLoop (cl α ▷ cl (sevenThroughTwo H J a b c d i j v level e he) ▷ (cl β).symm) =
      positiveBar03 H J a b c d i j p := by
  let γ := coreConnector H J a b c d i j v level e he
  have hcore : range (α.trans γ) ⊆ range k := by
    rw [Path.trans_range]
    exact union_subset (range_subset_iff.mpr hα) (range_subset_iff.mpr fun t ↦ mem_range_self _)
  have h := stripTwo_reading H J a b c d i j p e h₁₂ h₄₅ h₀₃ (α.trans γ) β (range_subset_iff.mp hcore) hβ
  simpa only [sevenThroughTwo,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.trans_assoc] using h

end ExoticS4.KnotBar.PrintedFourBar
