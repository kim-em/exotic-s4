import ExoticS4.Paper.Manifold.PrintedBarZeroThree
import ExoticS4.Paper.Manifold.StripTwoExternalEntry

/-!
# Attaching polygon-zero strip two in the printed four-bar model

The printed seam pair gives a separate four-bar attachment with the same
first three bar stages. Both ends of the exterior traversal are identified
with their physical core points. It therefore follows the original 5|0
core connector without changing the existing four-bar construction
(X l.589–605 and 640–648).
-/

set_option autoImplicit false

noncomputable section

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.PrintedFourBar

open BarPantsCollar BarAttachment CableBar ProductBar

variable (H₁₂ H₀₃ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ A B : Fin 2 → ℤ)

local notation "S" => SeamPair.withPrintedSeamZero (FourBarAttachment.seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅)
local notation "ι" => CableHandleAttachment.coreMap H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅ taperedEndCollars

/-- The four-bar attachment formed by using the independent printed
seam-zero marking in the final gluing. -/
abbrev Space := BarAttachment.Space S H₀₃ A B

local notation "Y" => Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ A B

/-- The original physical core in the printed-order attachment. -/
def coreMap : C(OSpace,Y) := (BarAttachment.coreMap S H₀₃ A B).comp ι

local notation "j" => coreMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ A B
local notation "bar" => BarAttachment.barMap S H₀₃ A B
local notation "exit" => ExternalCuffTraversal.exit H₀₃ (A 0) (B 0) (A 1) (B 1)

private theorem first_eq (p : Domain) :
    j (seamZeroPrintedCollar p) = bar (collar H₀₃ 0 (A 0) (B 0) p) :=
  (core_eq_bar_iff S H₀₃ A B _ _).mpr ⟨.inl p,rfl,rfl⟩

private theorem second_eq (p : Domain) :
    j (barZeroThreeMarkedSeamPair.chart (.inr p)) = bar (collar H₀₃ 1 (A 1) (B 1) p) :=
  (core_eq_bar_iff S H₀₃ A B _ _).mpr ⟨.inr p,rfl,rfl⟩

/-- The traversal through the actual final bar, with both endpoints
expressed in the original physical core. -/
def stripTwo (e : ExternalCuffTraversal.Entry H₀₃) :
    Path (j (seamZeroPrintedCollar e.val)) (j (barZeroThreeMarkedSeamPair.chart (.inr (exit e)))) :=
  ((ExternalCuffTraversal.path H₀₃ (A 0) (B 0) (A 1) (B 1) e).map (bar).continuous).cast
    (first_eq H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ A B _) (second_eq H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ A B _)

local notation "crossing" => stripTwo H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ A B

/-- The entire crossing has bar-03 placement, including the marked cuff
midpoint and the two core overlap endpoints. -/
theorem stripTwo_bar_placement (e : ExternalCuffTraversal.Entry H₀₃) :
    (∀ t, crossing e t ∈ range bar) ∧ ∃ u : Circle, crossing e ⟨1/2, by norm_num, by norm_num⟩ =
      bar (e.val.1 * multiplier (A 0) (B 0) e.val.2.1, H₀₃.space.collar (H₀₃.space.boundary.cuff 2 u,e.val.2.2)) := by
  refine ⟨fun t ↦ mem_range_self _,?_⟩
  obtain ⟨u,hu⟩ := ExternalCuffTraversal.path_midpoint H₀₃ (A 0) (B 0) (A 1) (B 1) e
  exact ⟨u,congrArg bar hu⟩

/-- The original physical core connector with its endpoint written in the
printed chart, ready for concatenation with the exterior strip. -/
def coreConnector (d : StripSevenTwoConnector.Entry) (level : ℝ) (e : ExternalCuffTraversal.Entry H₀₃)
    (he : e.val = StripSevenTwoConnector.normalizedTarget d.val level) :
    Path (j (seamFiveCollar d.val)) (j (seamZeroPrintedCollar e.val)) := by
  have he' : seamZeroPrintedCollar e.val = seamZeroBarCollar (StripSevenTwoConnector.target d.val level) := by
    rw [he]
    exact StripSevenTwoConnector.normalizedTarget_physical _ _
  exact ((StripSevenTwoConnector.path d level).map (j).continuous).cast rfl (congrArg j he')

local notation "connector" => coreConnector H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ A B

theorem coreConnector_apply (d : StripSevenTwoConnector.Entry) (level : ℝ) (e : ExternalCuffTraversal.Entry H₀₃)
    (he : e.val = StripSevenTwoConnector.normalizedTarget d.val level) (t : I) :
    connector d level e he t = j (StripSevenTwoConnector.path d level t) := rfl

/-- Concatenation from seam five through physical 5|0 and through strip
two to the actual seam-three core collar on the opposite side. -/
def sevenThroughTwo (d : StripSevenTwoConnector.Entry) (level : ℝ) (e : ExternalCuffTraversal.Entry H₀₃)
    (he : e.val = StripSevenTwoConnector.normalizedTarget d.val level) :
    Path (j (seamFiveCollar d.val)) (j (barZeroThreeMarkedSeamPair.chart (.inr (exit e)))) :=
  (connector d level e he).trans (crossing e)

local notation "outgoing" => FourBarAttachment.polygonZeroStripSevenExit (a₄₅ 1) (b₄₅ 1)

/-- One depth bound supplies both adjoining pieces for every actual
strip-seven exit, band and receiving height. -/
theorem exists_stripSeven_to_stripTwo :
    ∃ ε > 0, ∀ (s : cuffRegion fixedCuffBase) (h : Band) (level : ℝ), cuffDepth s < ε →
      let d := outgoing s h
      ∃ (hin : ‖StripSevenTwoConnector.normal d‖ < 5) (e : ExternalCuffTraversal.Entry H₀₃)
        (he : e.val = StripSevenTwoConnector.normalizedTarget d level),
        (∀ t, connector ⟨d,hin⟩ level e he t ∈ range j) ∧ (∀ t, crossing e t ∈ range bar) := by
  obtain ⟨ε,hε,he⟩ := StripSevenTwoConnector.exists_stripTwo_external_entry_depth H₀₃ (a₄₅ 1) (b₄₅ 1)
  obtain ⟨δ,hδ,hd⟩ := StripSevenTwoConnector.exists_stripSevenExit_entry_depth (a₄₅ 1) (b₄₅ 1)
  refine ⟨min ε δ, lt_min hε hδ,fun s h level hs ↦ ?_⟩
  intro d
  obtain ⟨e,heq⟩ := he s h level (hs.trans_le (min_le_left _ _))
  exact ⟨hd s h (hs.trans_le (min_le_right _ _)), e, heq, fun t ↦ mem_range_self _,
    (stripTwo_bar_placement H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ A B e).1⟩

end ExoticS4.KnotBar.PrintedFourBar
