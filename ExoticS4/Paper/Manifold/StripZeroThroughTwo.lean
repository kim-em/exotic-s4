import ExoticS4.Paper.Manifold.StripZeroFixedCuff

/-!
# Four consecutive physical strips of polygon zero

The first self cuff feeds the fixed cable section. Crossing its cylinder
and the 7|5 core connector gives the marked strip-seven entry, followed
by the 5|0 core connector and the exterior strip two. These paths stop
at the marked seam-three end (X l.589–605 and 640–648).
-/

set_option autoImplicit false

noncomputable section

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.PrintedFourBar

open BarPantsCollar BarAttachment CableBar ProductBar

variable (H J : KnotBarPiece) (a b c d i j : Fin 2 → ℤ)
local notation "K" => roundedProductBarPiece
local notation "L" => taperedEndCollars
local notation "S" => SeamPair.withPrintedSeamZero (FourBarAttachment.seamPair H a b c d)
local notation "k" => PrintedFourBar.coreMap H J a b c d i j
local notation "V" => BarAttachment.coreMap S J i j
local notation "A" => CableHandleAttachment.handlesMap H K a b c d L
local notation "B" => CableHandleAttachment.cableMap H K a b c d L
local notation "cyl" => PrintedFourBar.cylinderMap H J a b c d i j
local notation "u" => stripZeroExitCable J i j
local notation "X" => barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H a b

/-- The selected section of the fixed C cuff carrying the incoming
strip-zero family into strips nine and seven. -/
def stripZeroFixedSection (e : SelfCuffTraversal.Entry) : cuffRegion fixedCuffBase :=
  ⟨(u e).1,(printedZeroCableParameter_fixedCuff _).1⟩

local notation "s" => stripZeroFixedSection J i j

private theorem right_end_eq (e : SelfCuffTraversal.Entry) :
    cyl (rightEnd (u e)) = k (taperedRightCollar (u e)) := by
  let q := u e
  have hx := DFunLike.congr_fun (CableHandleAttachment.cableMap_comp_core H K a b c d L) (taperedRightCollar q)
  exact (congrArg (fun y ↦ V (B y)) (core_right_eq_cylinder L q).symm).trans (congrArg V hx)

/-- The rounded bar-45 inclusion into the printed four-bar model. -/
def roundedBarMap := ((V).comp A).comp (BarAttachment.barMap X K c d)

local notation "bar" => roundedBarMap H J a b c d i j

private theorem five_eq (p : Domain) :
    k (seamFiveCollar p) = bar (collar K 1 (c 1) (d 1) p) := by
  apply congrArg ((V).comp A)
  exact (core_eq_bar_iff X K c d _ _).mpr ⟨.inr p,rfl,rfl⟩

local notation "outgoing" => FourBarAttachment.polygonZeroStripSevenExit (c 1) (d 1)

/-- The actual path through strips zero, nine and seven, using the
physical C-end connector and the entire reflected seam-five self cuff. -/
def stripZeroThroughSeven (e : SelfCuffTraversal.Entry) :
    Path (k (seamZeroPrintedCollar e.val)) (k (seamFiveCollar (outgoing (s e) (u e).2))) := by
  let γ := ((outerCableCoreConnector (s e) (u e).2).map (k).continuous).cast (right_end_eq H J a b c d i j e) rfl
  let v := FourBarAttachment.polygonZeroStripSevenEntry (s e) (u e).2
  let η := ((SelfCuffTraversal.path K 1 (c 1) (d 1) v).map (bar).continuous).cast
    (five_eq H J a b c d i j _) (five_eq H J a b c d i j _)
  exact (stripZeroThroughNine H J a b c d i j e).trans (γ.trans η)

local notation "strip" => stripZeroThroughSeven H J a b c d i j
local notation "exit" => ExternalCuffTraversal.exit J (i 0) (j 0) (i 1) (j 1)

/-- The four successive physical strips, from the printed seam-zero
self-cuff entry to the actual seam-three endpoint of the external crossing. -/
def stripZeroThroughTwo (e : SelfCuffTraversal.Entry) (level : ℝ)
    (hin : ‖StripSevenTwoConnector.normal (outgoing (s e) (u e).2)‖ < 5)
    (v : ExternalCuffTraversal.Entry J)
    (he : v.val = StripSevenTwoConnector.normalizedTarget (outgoing (s e) (u e).2) level) :
    Path (k (seamZeroPrintedCollar e.val)) (k (barZeroThreeMarkedSeamPair.chart (.inr (exit v)))) :=
  (strip e).trans (sevenThroughTwo H J a b c d i j ⟨_,hin⟩ level v he)

/-- A single bound on the actual selected section depth supplies the
last connector and exterior strip, for every receiving height. -/
theorem exists_stripZeroThroughTwo_data :
    ∃ ε > 0, ∀ e : SelfCuffTraversal.Entry, cuffDepth (s e) < ε → ∀ level : ℝ,
      ‖StripSevenTwoConnector.normal (outgoing (s e) (u e).2)‖ < 5 ∧
        ∃ v : ExternalCuffTraversal.Entry J,
          v.val = StripSevenTwoConnector.normalizedTarget (outgoing (s e) (u e).2) level := by
  obtain ⟨ε,hε,h⟩ := exists_stripSeven_to_stripTwo J J i j c d i j
  refine ⟨ε,hε,fun e he level ↦ ?_⟩
  obtain ⟨hin,v,hv,_⟩ := h (s e) (u e).2 level he
  exact ⟨hin,v,hv⟩

/-- Reflecting the actual native self cuff takes every family approaching the
zero pants puncture to the one pants puncture, independently of height and
both circle phases. -/
theorem selfExit_tendsto_one {ι : Type*} {l : Filter ι} (piece : KnotBarPiece) (n : Fin 2)
    (a b : ℤ) (e : ι → SelfCuffTraversal.Entry)
    (hz : Filter.Tendsto (fun j ↦ ((e j).val.2.1 : ℂ)) l (𝓝 0)) :
    Filter.Tendsto (fun j ↦ ((SelfCuffTraversal.exit piece n a b (e j)).2.1 : ℂ)) l (𝓝 1) := by
  let M := piece.space.boundary
  let d (j : ι) := SelfCuffTraversal.exit piece n a b (e j)
  choose phase v hv he hp using fun j ↦ SelfCuffTraversal.exists_path_cuff_coordinates piece n a b (e j)
  have hdepth := M.selfCuff_depth_tendsto_of_pants_zero n _ phase v (fun j ↦ (e j).val.2.1.property) hv he hz
  have hc (j : ι) : M.cuffCollar n.castSucc (phase j,-v j) = (M.pantsChart n).symm ((d j).2.1 : ℂ) := by
    have hh := (hp j 1).symm.trans (SelfCuffTraversal.path piece n a b (e j)).target
    have hb : M.cuffCollar n.castSucc (phase j, (1 - 2 * ((1 : I) : ℝ)) * v j) =
        (M.pantsChart n).symm ((d j).2.1 : ℂ) :=
      congrArg Prod.fst (piece.space.isOpenEmbedding_collar.injective (congrArg Prod.snd hh))
    simpa only [Set.Icc.coe_one,mul_one,show (1:ℝ)-2 = -1 by norm_num,neg_one_mul] using hb
  have hd : Filter.Tendsto (fun j ↦ -v j) l (𝓝 0) := by simpa using hdepth.neg
  have hm := M.selfCuff_puncture_distance_tendsto n (fun j ↦ ((d j).2.1 : ℂ)) phase (fun j ↦ -v j) 2
    (.of_forall fun j ↦ ⟨(d j).2.1.property,?_,?_,hc j⟩) hd
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hm.eventually_lt_const hε] with j hj
    have hy := SelfCuffTraversal.exit_pants piece n a b (e j)
    change ‖((d j).2.1 : ℂ) - 1‖ < 1 / 4 at hy
    have hl := norm_sub_norm_le (1 : ℂ) ((d j).2.1 : ℂ)
    rw [norm_one,norm_sub_rev] at hl
    simpa only [dist_eq_norm,min_eq_right (by linarith : ‖((d j).2.1 : ℂ)-1‖ ≤ ‖((d j).2.1 : ℂ)‖)] using hj
  · exact M.selfCuff_native_norm_le_two n ⟨by linarith [(hv j).2],by linarith [(hv j).1]⟩ (d j).2.1.property (hc j)
  · exact ⟨by linarith [(hv j).2],by linarith [(hv j).1]⟩

/-- A uniform incoming *pants* puncture disk supplies all four pieces,
including the final 5|0 connector and strip two, for every phase and
every incoming and receiving height. -/
theorem exists_stripZeroThroughTwo_puncture :
    ∃ ε > 0, ∀ e : SelfCuffTraversal.Entry, ‖(e.val.2.1 : ℂ)‖ < ε → ∀ level : ℝ,
      ‖StripSevenTwoConnector.normal (outgoing (s e) (u e).2)‖ < 5 ∧
        ∃ v : ExternalCuffTraversal.Entry J,
          v.val = StripSevenTwoConnector.normalizedTarget (outgoing (s e) (u e).2) level := by
  let y (e : SelfCuffTraversal.Entry) := (e.val.2.1 : ℂ)
  let l := Filter.comap y (𝓝 0)
  have hy : Filter.Tendsto y l (𝓝 0) := Filter.tendsto_comap
  let q (e : SelfCuffTraversal.Entry) : PrintedZeroExit :=
    ⟨SelfCuffTraversal.exit J 0 (i 0) (j 0) e,SelfCuffTraversal.exit_pants J 0 (i 0) (j 0) e⟩
  have he := selfExit_tendsto_one J 0 (i 0) (j 0) id hy
  have hd : Filter.Tendsto (fun e ↦ cuffDepth (s e)) l (𝓝 0) := printedZeroCableParameter_depth_tendsto q he
  obtain ⟨δ,hδ,hw⟩ := exists_stripZeroThroughTwo_data J c d i j
  obtain ⟨U,hU,hsub⟩ := hd.eventually_lt_const hδ
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨ε,hε,fun e hm ↦ hw e (hsub (show e ∈ y ⁻¹' U from hs ?_))⟩
  change dist (y e) 0 < ε
  simpa only [dist_eq_norm,sub_zero] using hm

end ExoticS4.KnotBar.PrintedFourBar
