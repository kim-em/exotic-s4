import ExoticS4.Paper.Manifold.StripZeroAEndClosure
import ExoticS4.Paper.Manifold.StripZeroThroughTwo

/-!
# A closed physical four-strip circuit for polygon zero

Every sufficiently deep incoming printed pants parameter gives the four
bar passages in their marked order, connected through the original core
and closed inside an arbitrarily small A-end product neighborhood.
These are pointwise circuits in the printed four-bar space
(X l.589–605 and 640–648).
-/

set_option autoImplicit false

noncomputable section

open Set Metric Topology Filter
open scoped unitInterval

namespace ExoticS4.KnotBar.PrintedFourBar

open BarPantsCollar BarAttachment CableBar ProductBar

variable (H J : KnotBarPiece) (a b c d i j : Fin 2 → ℤ)
local notation "k" => PrintedFourBar.coreMap H J a b c d i j
local notation "u" => stripZeroExitCable J i j
local notation "s" => stripZeroFixedSection J i j
local notation "outgoing" => FourBarAttachment.polygonZeroStripSevenExit (c 1) (d 1)
local notation "exit" => ExternalCuffTraversal.exit J (i 0) (j 0) (i 1) (j 1)

/-- Close the four explicit bar and node passages with their final
physical path in the original core. -/
def closedStripZeroThroughTwo (e : SelfCuffTraversal.Entry) (level : ℝ)
    (hin : ‖StripSevenTwoConnector.normal (outgoing (s e) (u e).2)‖ < 5)
    (v : ExternalCuffTraversal.Entry J)
    (he : v.val = StripSevenTwoConnector.normalizedTarget (outgoing (s e) (u e).2) level)
    (γ : Path (barZeroThreeMarkedSeamPair.chart (.inr (exit v))) (seamZeroPrintedCollar e.val)) :
    Path (k (seamZeroPrintedCollar e.val)) (k (seamZeroPrintedCollar e.val)) :=
  (stripZeroThroughTwo H J a b c d i j e level hin v he).trans (γ.map (k).continuous)

set_option maxHeartbeats 400000 in
/-- Given any sufficiently small A-end box, a single incoming puncture
disk supplies the data of the complete closed physical circuit, for all
incoming phases and heights and all receiving heights. -/
theorem exists_closedStripZeroThroughTwo_data (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1) :
    ∃ ε > 0, ∀ e : SelfCuffTraversal.Entry, ‖(e.val.2.1 : ℂ)‖ < ε → ∀ level : ℝ,
      ‖StripSevenTwoConnector.normal (outgoing (s e) (u e).2)‖ < 5 ∧
        ∃ v : ExternalCuffTraversal.Entry J,
          v.val = StripSevenTwoConnector.normalizedTarget (outgoing (s e) (u e).2) level ∧
          ∃ γ : Path (barZeroThreeMarkedSeamPair.chart (.inr (exit v))) (seamZeroPrintedCollar e.val),
            ∀ t, γ t ∈ aEndChart.source ∧ aEndNodeProductChart (γ t) ∈ aEndNodeBox r := by
  let X := {q : SelfCuffTraversal.Entry × ℝ × ExternalCuffTraversal.Entry J //
    q.2.2.val = StripSevenTwoConnector.normalizedTarget (outgoing (s q.1) (u q.1).2) q.2.1}
  let y (q : X) := (q.val.1.val.2.1 : ℂ)
  let l := comap y (𝓝 0)
  have hy : Tendsto y l (𝓝 0) := tendsto_comap
  let q (x : X) : PrintedZeroExit :=
    ⟨SelfCuffTraversal.exit J 0 (i 0) (j 0) x.val.1,SelfCuffTraversal.exit_pants J 0 (i 0) (j 0) x.val.1⟩
  have he := selfExit_tendsto_one J 0 (i 0) (j 0) (fun x : X ↦ x.val.1) hy
  have hd : Tendsto (fun x : X ↦ cuffDepth (s x.val.1)) l (𝓝 0) := printedZeroCableParameter_depth_tendsto q he
  have hc := StripSevenTwoConnector.eventually_exists_closing_core_connector J
    (fun x : X ↦ s x.val.1) (fun x : X ↦ (u x.val.1).2) (fun x : X ↦ x.val.2.1) (c 1) (d 1)
    (fun x : X ↦ x.val.2.2) (fun x ↦ x.property) hd i j (fun x : X ↦ x.val.1.val) hy r hr hr₁
  obtain ⟨U,hU,hsub⟩ := hc
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨ε,hε,hw⟩ := exists_stripZeroThroughTwo_puncture J c d i j
  refine ⟨min δ ε,lt_min hδ hε,fun e hm level ↦ ?_⟩
  obtain ⟨hin,v,hv⟩ := hw e (hm.trans_le (min_le_right _ _)) level
  let x : X := ⟨(e,level,v),hv⟩
  have hh : x ∈ y ⁻¹' U := by
    apply hs
    change dist (e.val.2.1 : ℂ) 0 < δ
    simpa only [dist_eq_norm,sub_zero] using hm.trans_le (min_le_left _ _)
  have hclose := @hsub x hh
  obtain ⟨γ,hγ⟩ := hclose
  exact ⟨hin,v,hv,γ,hγ⟩

/-- A single incoming puncture disk supplies the local continuous
closing families for every phase and both heights along the four actual
bar strips. Each such family permits independent endpoint perturbations
in the physical core while staying in the prescribed node box. -/
theorem exists_stripZeroThroughTwo_local_closing_family (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1) :
    ∃ ε > 0, ∀ e : SelfCuffTraversal.Entry, ‖(e.val.2.1 : ℂ)‖ < ε → ∀ level : ℝ,
      ‖StripSevenTwoConnector.normal (outgoing (s e) (u e).2)‖ < 5 ∧
        ∃ v : ExternalCuffTraversal.Entry J,
          v.val = StripSevenTwoConnector.normalizedTarget (outgoing (s e) (u e).2) level ∧
          HasLocalAEndClosingFamily r (barZeroThreeMarkedSeamPair.chart (.inr (exit v))) (seamZeroPrintedCollar e.val) := by
  obtain ⟨ε,hε,h⟩ := exists_closedStripZeroThroughTwo_data J c d i j r hr hr₁
  refine ⟨ε,hε,fun e hm level ↦ ?_⟩
  obtain ⟨hin,v,hv,γ,hγ⟩ := h e hm level
  have hx := hγ 0
  have hy := hγ 1
  rw [γ.source] at hx
  rw [γ.target] at hy
  exact ⟨hin,v,hv,exists_aEnd_closing_family_at hr hr₁ hx.1 hy.1 hx.2 hy.2⟩

end ExoticS4.KnotBar.PrintedFourBar
