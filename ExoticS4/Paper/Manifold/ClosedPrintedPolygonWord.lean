import ExoticS4.Paper.Manifold.ClosedPrintedPolygonZero
import ExoticS4.Paper.Manifold.PrintedFourBarPolygonWords

/-!
# The word of the physical four-strip circuit around polygon zero

With the three geometric shear identities, the full closed circuit reads
the product of the positive cable and final-bar letters (X l.844–855).
The choice of core path closing the circuit does not affect its word.
-/

set_option autoImplicit false

noncomputable section

open Set Topology OAI.AlgebraicTopology.VanKampen
open scoped unitInterval OAI.AlgebraicTopology.VanKampen

namespace ExoticS4.KnotBar.PrintedFourBar

open BarPantsCollar BarAttachment CableBar ProductBar

variable (H J : KnotBarPiece) (a b c d i j : Fin 2 → ℤ)
local notation "S" => SeamPair.withPrintedSeamZero (FourBarAttachment.seamPair H a b c d)
local notation "V" => BarAttachment.coreMap S J i j
local notation "Y" => PrintedFourBar.Space H J a b c d i j
local notation "k" => PrintedFourBar.coreMap H J a b c d i j
local notation "cyl" => PrintedFourBar.cylinderMap H J a b c d i j
local notation "u" => stripZeroExitCable J i j
local notation "s" => stripZeroFixedSection J i j
local notation "outgoing" => FourBarAttachment.polygonZeroStripSevenExit (c 1) (d 1)
local notation "exit" => ExternalCuffTraversal.exit J (i 0) (j 0) (i 1) (j 1)
local notation "t₆₇" => positiveBar67 H J a b c d i j
local notation "t₀₃" => positiveBar03 H J a b c d i j
local notation "cl" => Path.Homotopic.Quotient.mk

private def Reads {Z : Type} [TopologicalSpace Z] (f : C(OSpace,Z)) {x y : Z} (γ : Path x y)
    (g : Loops Z (f oBase)) : Prop :=
  ∀ (α : Path (f oBase) x) (β : Path (f oBase) y), (∀ t, α t ∈ range f) → (∀ t, β t ∈ range f) →
    toLoop (cl α ▷ cl γ ▷ (cl β).symm) = g

private theorem reads_trans {Z : Type} [TopologicalSpace Z] {f : C(OSpace,Z)} {x y z : Z}
    {γ : Path x y} {η : Path y z} {g h : Loops Z (f oBase)} (hy : y ∈ range f)
    (hg : Reads f γ g) (hh : Reads f η h) : Reads f (γ.trans η) (g*h) := by
  intro α β hα hβ
  obtain ⟨m,hm⟩ := hy
  let mid := ((PathConnectedSpace.somePath oBase m).map f.continuous).cast rfl hm.symm
  have hc (t : I) : mid t ∈ range f := ⟨_,rfl⟩
  rw [← hg α mid hα hc,← hh mid β hc hβ]
  apply toPathClass_injective _
  simp only [toPathClass_mul,toPathClass_toLoop,Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc,left_cancelled]

private theorem reads_trans_one {Z : Type} [TopologicalSpace Z] {f : C(OSpace,Z)} {x y z : Z}
    {γ : Path x y} {η : Path y z} {g : Loops Z (f oBase)} (hy : y ∈ range f)
    (hg : Reads f γ g) (hh : Reads f η 1) : Reads f (γ.trans η) g := by
  simpa only [mul_one] using reads_trans hy hg hh

/-- The polygon word has degree one under a character of the entire
printed four-bar group. The positive cable letter has degree zero. -/
theorem exists_closedPolygonZero_degree (p : Section × Band) :
    ∃ χ : Loops Y (k oBase) →* Multiplicative ℤ, χ (t₆₇ p) = 1 ∧ χ (t₆₇ p * t₀₃ p) = Multiplicative.ofAdd 1 := by
  obtain ⟨χ,hold,hnew⟩ := exists_positiveBar03_degree_trivial_old H J a b c d i j p
  have hc : χ (t₆₇ p) = 1 := by
    let C := FourBarAttachment.cableBasedCover H a b c d p
    let w : Loops Y (k oBase) := OpenGlue.leftLoops (BarAttachment.attachment S J i j)
      ((CableHandleAttachment.coreMap H roundedProductBarPiece a b c d taperedEndCollars) oBase) C.stableLetter
    have hw : χ w = 1 := hold C.stableLetter
    change χ w⁻¹ = 1
    rw [map_inv,hw,inv_one]
  exact ⟨χ,hc,by rw [map_mul,hc,one_mul,hnew]⟩

/-- The based word of polygon zero is nontrivial in the printed four-bar group. -/
theorem closedPolygonZero_word_ne_one (p : Section × Band) : t₆₇ p * t₀₃ p ≠ 1 := by
  intro h
  obtain ⟨χ,_,hχ⟩ := exists_closedPolygonZero_degree H J a b c d i j p
  rw [h,map_one] at hχ
  exact (by decide : (0 : ℤ) ≠ 1) (congrArg Multiplicative.toAdd hχ)

variable (h₁₂ : a 1 + b 1 = 0) (h₄₅ : c 1 + d 1 = 1) (h₀₃ : i 1 + j 1 = 0)
include h₁₂ h₄₅ h₀₃

private theorem read_core (p : Section × Band) {x y : Y} (γ : Path x y) (hc : ∀ t, γ t ∈ range k) :
    Reads k γ 1 := by
  intro α β hα hβ
  let C := basedCover H J a b c d i j p
  have hk : IsEmbedding k := (OpenGlue.isOpenEmbedding_inl.comp C.coreOpen).isEmbedding
  exact FourBarAttachment.coreConnector_reading_of_map_eq_one k hk oBase
    (PrintedFourBar.map_core_eq_one H J a b c d i j h₁₂ h₄₅ h₀₃) α γ β hα hc hβ

private theorem read_seven (p : Section × Band) (e : SelfCuffTraversal.Entry) :
    Reads k (stripZeroThroughSeven H J a b c d i j e) (t₆₇ p) := by
  unfold stripZeroThroughSeven
  apply reads_trans_one
  · let q := u e
    have hc := DFunLike.congr_fun (CableHandleAttachment.cableMap_comp_core H roundedProductBarPiece
      a b c d taperedEndCollars) (taperedRightCollar q)
    refine ⟨taperedRightCollar q,?_⟩
    exact (congrArg V hc).symm.trans (congrArg (fun y ↦ V (CableHandleAttachment.cableMap H roundedProductBarPiece
      a b c d taperedEndCollars y)) (core_right_eq_cylinder taperedEndCollars q))
  · exact stripZeroThroughNine_reading H J a b c d i j p e h₁₂ h₄₅ h₀₃
  · apply reads_trans_one
    · exact mem_range_self _
    · apply read_core H J a b c d i j h₁₂ h₄₅ h₀₃ p
      intro t
      exact mem_range_self _
    · apply seamFiveSelf_reading H J a b c d i j _ _ _ _ h₁₂ h₄₅ h₀₃
      intro t
      exact mem_range_self _

set_option maxHeartbeats 550000 in
/-- Basing the full physical four-strip circuit by any path in the
original core reads the ordered product of the two positive stable letters. -/
theorem closedStripZeroThroughTwo_reading (p : Section × Band) (e : SelfCuffTraversal.Entry) (level : ℝ)
    (hin : ‖StripSevenTwoConnector.normal (outgoing (s e) (u e).2)‖ < 5)
    (v : ExternalCuffTraversal.Entry J)
    (he : v.val = StripSevenTwoConnector.normalizedTarget (outgoing (s e) (u e).2) level)
    (γ : Path (barZeroThreeMarkedSeamPair.chart (.inr (exit v))) (seamZeroPrintedCollar e.val))
    (α : Path (k oBase) (k (seamZeroPrintedCollar e.val))) (hα : ∀ t, α t ∈ range k) :
    toLoop (cl α ▷ cl (closedStripZeroThroughTwo H J a b c d i j e level hin v he γ) ▷ (cl α).symm) =
      t₆₇ p * t₀₃ p := by
  have h : Reads k (closedStripZeroThroughTwo H J a b c d i j e level hin v he γ) (t₆₇ p * t₀₃ p) := by
    unfold closedStripZeroThroughTwo
    apply reads_trans_one (mem_range_self _)
    · let z : StripSevenTwoConnector.Entry := ⟨outgoing (s e) (u e).2,hin⟩
      have hlate : Reads k (sevenThroughTwo H J a b c d i j z level v he) (t₀₃ p) :=
        sevenThroughTwo_reading H J a b c d i j p z level v he h₁₂ h₄₅ h₀₃
      have hmeet : k (seamFiveCollar z.val) ∈ range k := mem_range_self _
      exact reads_trans hmeet (read_seven H J a b c d i j h₁₂ h₄₅ h₀₃ p e) hlate
    · exact read_core H J a b c d i j h₁₂ h₄₅ h₀₃ p _ (fun t ↦ mem_range_self _)
  exact h α α hα hα

/-- The physical four-strip circuit represents the first element of the
free basis of prescribed polygon words in the printed exterior
(X l.844–855). Its comparison with the positive cap angle is separate. -/
theorem closedStripZeroThroughTwo_eq_meridianBasis (p : Section × Band)
    (e : SelfCuffTraversal.Entry) (level : ℝ)
    (hin : ‖StripSevenTwoConnector.normal (outgoing (s e) (u e).2)‖ < 5)
    (v : ExternalCuffTraversal.Entry J)
    (he : v.val = StripSevenTwoConnector.normalizedTarget (outgoing (s e) (u e).2) level)
    (γ : Path (barZeroThreeMarkedSeamPair.chart (.inr (exit v))) (seamZeroPrintedCollar e.val))
    (α : Path (k oBase) (k (seamZeroPrintedCollar e.val))) (hα : ∀ t, α t ∈ range k) :
    ∃ B : FreeGroupBasis (Fin 4) (Loops Y (k oBase)),
      (∀ r, B r = polygonWordValue H J a b c d i j p r) ∧
        toLoop (cl α ▷ cl (closedStripZeroThroughTwo H J a b c d i j e level hin v he γ) ▷
          (cl α).symm) = B 0 := by
  obtain ⟨B, hB⟩ := polygonWordValue_freeBasis H J a b c d i j p h₁₂ h₄₅ h₀₃
  exact ⟨B, hB, (closedStripZeroThroughTwo_reading H J a b c d i j h₁₂ h₄₅ h₀₃
    p e level hin v he γ α hα).trans ((hB 0).trans (polygonWordValue_zero H J a b c d i j p)).symm⟩

/-- Every sufficiently deep incoming point supplies an actual closed
circuit with this word. The closing path stays in the prescribed punctured
A-end box, uniformly over all phases and heights. -/
theorem exists_closedStripZeroThroughTwo_reading (p : Section × Band) (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1) :
    ∃ ε > 0, ∀ e : SelfCuffTraversal.Entry, ‖(e.val.2.1 : ℂ)‖ < ε → ∀ level : ℝ,
      ∃ (hin : ‖StripSevenTwoConnector.normal (outgoing (s e) (u e).2)‖ < 5)
          (v : ExternalCuffTraversal.Entry J)
          (he : v.val = StripSevenTwoConnector.normalizedTarget (outgoing (s e) (u e).2) level)
          (γ : Path (barZeroThreeMarkedSeamPair.chart (.inr (exit v))) (seamZeroPrintedCollar e.val)),
        (∀ t, γ t ∈ aEndChart.source ∧ aEndNodeProductChart (γ t) ∈ aEndNodeBox r) ∧
        ∀ α : Path (k oBase) (k (seamZeroPrintedCollar e.val)), (∀ t, α t ∈ range k) →
          toLoop (cl α ▷ cl (closedStripZeroThroughTwo H J a b c d i j e level hin v he γ) ▷ (cl α).symm) =
            t₆₇ p * t₀₃ p := by
  obtain ⟨ε,hε,h⟩ := exists_closedStripZeroThroughTwo_data J c d i j r hr hr₁
  refine ⟨ε,hε,fun e hm level ↦ ?_⟩
  obtain ⟨hin,v,he,γ,hγ⟩ := h e hm level
  exact ⟨hin,v,he,γ,hγ,closedStripZeroThroughTwo_reading H J a b c d i j h₁₂ h₄₅ h₀₃ p e level hin v he γ⟩

/-- There are physical representatives of the polygon word arbitrarily
deep in the initial pants, at prescribed circle phase and both heights. -/
theorem exists_deep_closed_polygonZero (p : Section × Band) (r δ : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1) (hδ : 0 < δ)
    (phase : Circle) (height level : ℝ) :
    ∃ (e : SelfCuffTraversal.Entry) (hin : ‖StripSevenTwoConnector.normal (outgoing (s e) (u e).2)‖ < 5)
        (v : ExternalCuffTraversal.Entry J)
        (he : v.val = StripSevenTwoConnector.normalizedTarget (outgoing (s e) (u e).2) level)
        (γ : Path (barZeroThreeMarkedSeamPair.chart (.inr (exit v))) (seamZeroPrintedCollar e.val)),
      e.val.1 = phase ∧ e.val.2.2 = height ∧ ‖(e.val.2.1 : ℂ)‖ < δ ∧
      (∀ t, γ t ∈ aEndChart.source ∧ aEndNodeProductChart (γ t) ∈ aEndNodeBox r) ∧
      ∃ α : Path (k oBase) (k (seamZeroPrintedCollar e.val)), (∀ t, α t ∈ range k) ∧
        toLoop (cl α ▷ cl (closedStripZeroThroughTwo H J a b c d i j e level hin v he γ) ▷ (cl α).symm) =
          t₆₇ p * t₀₃ p := by
  obtain ⟨ε,hε,h⟩ := exists_closedStripZeroThroughTwo_reading H J a b c d i j h₁₂ h₄₅ h₀₃ p r hr hr₁
  obtain ⟨z,hz,hz'⟩ := exists_between (lt_min (lt_min hδ hε) (by norm_num : (0:ℝ) < 1 / 4))
  have hz₁ := hz'.trans_le (min_le_right _ _)
  have hzδε := hz'.trans_le (min_le_left _ _)
  have hnorm : ‖(z : ℂ)‖ = z := by simp [abs_of_pos hz]
  let q : BarPantsCollar.pants := ⟨(z : ℂ),by
    change (z : ℂ) ≠ 0 ∧ (z : ℂ) ≠ 1
    exact ⟨by exact_mod_cast hz.ne',by exact_mod_cast (show z ≠ 1 by linarith)⟩⟩
  let e : SelfCuffTraversal.Entry := ⟨(phase,q,height),by
    change ‖(z : ℂ)‖ < 1 / 4
    rw [hnorm]
    exact hz₁⟩
  have heε : ‖(e.val.2.1 : ℂ)‖ < ε := hnorm.symm ▸ hzδε.trans_le (min_le_right _ _)
  have heδ : ‖(e.val.2.1 : ℂ)‖ < δ := hnorm.symm ▸ hzδε.trans_le (min_le_left _ _)
  obtain ⟨hin,v,he,γ,hγ,hw⟩ := h e heε level
  let α := (PathConnectedSpace.somePath oBase (seamZeroPrintedCollar e.val)).map (k).continuous
  have hα (t : I) : α t ∈ range k := mem_range_self _
  exact ⟨e,hin,v,he,γ,rfl,rfl,heδ,hγ,α,hα,hw α hα⟩

end ExoticS4.KnotBar.PrintedFourBar
