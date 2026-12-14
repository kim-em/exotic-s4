import ExoticS4.Paper.Manifold.PolygonThreeSectorCoordinates

/-!
# Point identifications in the truncated third polygon

Cut the native strips at the specified outward depth. The two interfaces and
two cut strips then have only their four specified intersections in the printed
exterior. Their quotient by those endpoint identifications maps injectively to
that exterior (X l.658–669 and Figure 3).
-/

set_option autoImplicit false

noncomputable section

open Set Topology Filter
open scoped unitInterval

namespace ExoticS4.KnotBar.PrintedFourBar

open PolygonThree PolygonCap BarPantsCollar ProductBar

local notation "M₄₅" => roundedProductBarPiece.space.boundary

/-- A point of one truncated interface above the common depth cutoff
(X Figure 3). -/
@[ext] structure CutInterfaceParameter (S : ℝ) where
  /-- The phases in the original interface coordinates. -/
  phase : Torus
  /-- The outward logarithmic depth. -/
  depth : outwardDepth
  /-- The fractional parameter from the external endpoint to the self endpoint. -/
  transverse : I
  pastCutoff : S < depth.val

/-- A point of a native strip cut at normal height at most the outward
depth (X Figure 3). -/
@[ext] structure CutStripParameter (S : ℝ) (ρ : (Circle × ℝ) × ℝ → ℝ) where
  /-- The bar fiber, the cuff coordinates and the native normal height. -/
  native : Circle × ((Circle × ℝ) × ℝ)
  /-- The outward logarithmic depth, determined by the strip radius. -/
  depth : ℝ
  pastCutoff : S < depth
  cuffParameter_mem : native.2.1.2 ∈ Ioo (-1 : ℝ) 1
  height_le_depth : native.2.2 ≤ depth
  radius_eq : ρ native.2 = Real.exp (-depth)

private theorem CutStripParameter.eq_of_native_eq {ρ : (Circle × ℝ) × ℝ → ℝ}
    {S : ℝ} {p q : CutStripParameter S ρ} (h : p.native = q.native) : p = q := by
  apply CutStripParameter.ext h
  exact neg_injective (Real.exp_injective
    (p.radius_eq.symm.trans ((congrArg (fun z : Circle × ((Circle × ℝ) × ℝ) ↦ ρ z.2) h).trans
      q.radius_eq)))

/-- The four cut pieces of polygon 3 in their original product coordinates
(X Figure 3). -/
inductive PolygonThreeCutPoint (H : KnotBarPiece) (S : ℝ) where
  | twoFour (p : CutInterfaceParameter S)
  | twoFive (p : CutInterfaceParameter S)
  | selfStrip (p : CutStripParameter S (H.space.boundary.selfStripRadius 1))
  | externalStrip (p : CutStripParameter S (M₄₅).externalStripRadius)

private def nativeMatches (M : GenusTwoMarking) (w : Fin 2) (l : Fin 3) (a b : ℤ)
    (p : Domain) (q : Circle × ((Circle × ℝ) × ℝ)) : Prop :=
  q.1 = (shear a b p).1 ∧ M.cuffCollar l q.2.1 = (M.pantsChart w).symm p.2.1 ∧
    q.2.2 = p.2.2

private def slotFourSelfEnd {S : ℝ} (p : CutInterfaceParameter S) : Domain :=
  truncationSeamTwo p.phase p.depth.val p.depth.property

private def slotFiveSelfEnd {S : ℝ} (p : CutInterfaceParameter S) : Domain :=
  truncationSeamTwoAtOne p.phase p.depth.val p.depth.property

private def slotFourExternalEnd {S : ℝ} (p : CutInterfaceParameter S) : Domain :=
  barFortyFiveReverse (truncationSeamFour p.phase p.depth.val p.depth.property)

private def slotFiveExternalEnd {S : ℝ} (p : CutInterfaceParameter S) : Domain :=
  truncationSeamFive p.phase p.depth.val p.depth.property

/-- The four endpoint identifications use the physical seam parameters,
including the reversal at seam 4 (X Figure 3). -/
inductive PolygonThreeCutIdentification (H : KnotBarPiece) (a b c d : Fin 2 → ℤ) (S : ℝ) :
    PolygonThreeCutPoint H S → PolygonThreeCutPoint H S → Prop where
  | fourSelf (p : CutInterfaceParameter S)
      (q : CutStripParameter S (H.space.boundary.selfStripRadius 1))
      (hd : q.depth = p.depth.val) (ht : (p.transverse : ℝ) = 1)
      (hq : nativeMatches H.space.boundary 1 1 (a 1) (b 1) (slotFourSelfEnd p) q.native) :
      PolygonThreeCutIdentification H a b c d S (.twoFour p) (.selfStrip q)
  | fiveSelf (p : CutInterfaceParameter S)
      (q : CutStripParameter S (H.space.boundary.selfStripRadius 1))
      (hd : q.depth = p.depth.val) (ht : (p.transverse : ℝ) = 1)
      (hq : nativeMatches H.space.boundary 1 1 (a 1) (b 1) (slotFiveSelfEnd p) q.native) :
      PolygonThreeCutIdentification H a b c d S (.twoFive p) (.selfStrip q)
  | fourExternal (p : CutInterfaceParameter S) (q : CutStripParameter S (M₄₅).externalStripRadius)
      (hd : q.depth = p.depth.val) (ht : (p.transverse : ℝ) = 0)
      (hq : nativeMatches (M₄₅) 0 2 (c 0) (d 0) (slotFourExternalEnd p) q.native) :
      PolygonThreeCutIdentification H a b c d S (.twoFour p) (.externalStrip q)
  | fiveExternal (p : CutInterfaceParameter S) (q : CutStripParameter S (M₄₅).externalStripRadius)
      (hd : q.depth = p.depth.val) (ht : (p.transverse : ℝ) = 0)
      (hq : nativeMatches (M₄₅) 1 2 (c 1) (d 1) (slotFiveExternalEnd p) q.native) :
      PolygonThreeCutIdentification H a b c d S (.twoFive p) (.externalStrip q)

variable (H J : KnotBarPiece) (a b c d i j : Fin 2 → ℤ)

local notation "k" => PrintedFourBar.coreMap H J a b c d i j
local notation "Y" => PrintedFourBar.Space H J a b c d i j

private theorem seamTwo_eq_selfStrip_iff (p : Domain) (q : Circle × ((Circle × ℝ) × ℝ)) :
    k (seamTwoCollar p) = rowThreeSelfStripPoint H J a b c d i j q.1 q.2.1 q.2.2 ↔
      nativeMatches H.space.boundary 1 1 (a 1) (b 1) p q := by
  rw [core_eq_rowThreeSelfStripPoint_iff]
  exact ⟨fun ⟨z, hz, hq⟩ ↦
    ((isOpenEmbedding_seamTwoCollar).injective hz).symm ▸ hq,
      fun hq ↦ ⟨p, rfl, hq⟩⟩

private theorem seamFour_eq_externalStrip_iff (p : Domain) (q : Circle × ((Circle × ℝ) × ℝ)) :
    k (seamFourCollar (barFortyFiveReverse p)) =
        rowThreeExternalStripPoint H J a b c d i j q.1 q.2.1 q.2.2 ↔
      nativeMatches (M₄₅) 0 2 (c 0) (d 0) p q := by
  rw [core_eq_rowThreeExternalStripPoint_iff]
  constructor
  · rintro ⟨w, z, hz, hq⟩
    fin_cases w
    · have h : p = z := barFortyFiveReverse_involutive.injective
        (isOpenEmbedding_seamFourCollar.injective hz)
      exact h.symm ▸ hq
    · exact (Set.disjoint_range_iff.mp disjoint_seamFourCollar_seamFiveCollar)
        (barFortyFiveReverse p) z hz |>.elim
  · exact fun hq ↦ ⟨0, p, rfl, hq⟩

private theorem seamFive_eq_externalStrip_iff (p : Domain) (q : Circle × ((Circle × ℝ) × ℝ)) :
    k (seamFiveCollar p) = rowThreeExternalStripPoint H J a b c d i j q.1 q.2.1 q.2.2 ↔
      nativeMatches (M₄₅) 1 2 (c 1) (d 1) p q := by
  rw [core_eq_rowThreeExternalStripPoint_iff]
  constructor
  · rintro ⟨w, z, hz, hq⟩
    fin_cases w
    · exact (Set.disjoint_range_iff.mp disjoint_seamFourCollar_seamFiveCollar)
        (barFortyFiveReverse z) p hz.symm |>.elim
    · exact (isOpenEmbedding_seamFiveCollar.injective hz).symm ▸ hq
  · exact fun hq ↦ ⟨1, p, rfl, hq⟩

private def cutPointInPrinted (S : ℝ) : PolygonThreeCutPoint H S → Y
  | .twoFour p => k (truncatedSlotTwoFourPoint p.phase p.depth.val p.depth.property p.transverse)
  | .twoFive p => k (truncatedSlotTwoFivePoint p.phase p.depth.val p.depth.property p.transverse)
  | .selfStrip p => rowThreeSelfStripPoint H J a b c d i j p.native.1 p.native.2.1 p.native.2.2
  | .externalStrip p =>
      rowThreeExternalStripPoint H J a b c d i j p.native.1 p.native.2.1 p.native.2.2

private theorem slotFour_self_endpoint {S : ℝ} (p : CutInterfaceParameter S)
    (ht : (p.transverse : ℝ) = 1) :
    truncatedSlotTwoFourPoint p.phase p.depth.val p.depth.property p.transverse =
      seamTwoCollar (slotFourSelfEnd p) :=
  (congrArg (truncatedSlotTwoFourPoint p.phase p.depth.val p.depth.property) ht).trans
    (truncatedSlotTwoFourPoint_one p.phase p.depth.val p.depth.property)

private theorem slotFive_self_endpoint {S : ℝ} (p : CutInterfaceParameter S)
    (ht : (p.transverse : ℝ) = 1) :
    truncatedSlotTwoFivePoint p.phase p.depth.val p.depth.property p.transverse =
      seamTwoCollar (slotFiveSelfEnd p) :=
  (congrArg (truncatedSlotTwoFivePoint p.phase p.depth.val p.depth.property) ht).trans
    (truncatedSlotTwoFivePoint_one p.phase p.depth.val p.depth.property)

private theorem slotFour_external_endpoint {S : ℝ} (p : CutInterfaceParameter S)
    (ht : (p.transverse : ℝ) = 0) :
    truncatedSlotTwoFourPoint p.phase p.depth.val p.depth.property p.transverse =
      seamFourCollar (barFortyFiveReverse (slotFourExternalEnd p)) := by
  have h := (congrArg (truncatedSlotTwoFourPoint p.phase p.depth.val p.depth.property) ht).trans
    (truncatedSlotTwoFourPoint_zero p.phase p.depth.val p.depth.property)
  exact h.trans (congrArg seamFourCollar (barFortyFiveReverse_involutive _).symm)

private theorem slotFive_external_endpoint {S : ℝ} (p : CutInterfaceParameter S)
    (ht : (p.transverse : ℝ) = 0) :
    truncatedSlotTwoFivePoint p.phase p.depth.val p.depth.property p.transverse =
      seamFiveCollar (slotFiveExternalEnd p) :=
  (congrArg (truncatedSlotTwoFivePoint p.phase p.depth.val p.depth.property) ht).trans
    (truncatedSlotTwoFivePoint_zero p.phase p.depth.val p.depth.property)

private theorem cutPointInPrinted_respects {S : ℝ} {x y : PolygonThreeCutPoint H S}
    (h : PolygonThreeCutIdentification H a b c d S x y) :
    cutPointInPrinted H J a b c d i j S x = cutPointInPrinted H J a b c d i j S y := by
  cases h with
  | fourSelf p q _ hp hq =>
      exact (congrArg k (slotFour_self_endpoint p hp)).trans
        ((seamTwo_eq_selfStrip_iff H J a b c d i j _ _).mpr hq)
  | fiveSelf p q _ hp hq =>
      exact (congrArg k (slotFive_self_endpoint p hp)).trans
        ((seamTwo_eq_selfStrip_iff H J a b c d i j _ _).mpr hq)
  | fourExternal p q _ hp hq =>
      exact (congrArg k (slotFour_external_endpoint p hp)).trans
        ((seamFour_eq_externalStrip_iff H J a b c d i j _ _).mpr hq)
  | fiveExternal p q _ hp hq =>
      exact (congrArg k (slotFive_external_endpoint p hp)).trans
        ((seamFive_eq_externalStrip_iff H J a b c d i j _ _).mpr hq)

/-- Evaluate the union of the four truncated pieces with the prescribed
endpoint identifications in the printed exterior (X Figure 3). -/
def polygonThreeCutAssembly (S : ℝ) :
    Quot (PolygonThreeCutIdentification H a b c d S) → Y :=
  Quot.lift (cutPointInPrinted H J a b c d i j S)
    (fun _ _ h ↦ cutPointInPrinted_respects H J a b c d i j h)

private theorem fourSelf_of_eq {S : ℝ} (p : CutInterfaceParameter S)
    (q : CutStripParameter S (H.space.boundary.selfStripRadius 1))
    (h : cutPointInPrinted H J a b c d i j S (.twoFour p) =
      cutPointInPrinted H J a b c d i j S (.selfStrip q)) :
    PolygonThreeCutIdentification H a b c d S (.twoFour p) (.selfStrip q) := by
  obtain ⟨hd, _, ht⟩ := truncatedSlotTwoFour_eq_selfStrip_only_at_endpoint H J a b c d i j
    p.phase p.depth p.transverse _ _ q.height_le_depth q.radius_eq h
  apply PolygonThreeCutIdentification.fourSelf _ _ hd ht
  apply (seamTwo_eq_selfStrip_iff H J a b c d i j _ _).mp
  exact (congrArg k (slotFour_self_endpoint p ht)).symm.trans h

private theorem fiveSelf_of_eq {S : ℝ} (p : CutInterfaceParameter S)
    (q : CutStripParameter S (H.space.boundary.selfStripRadius 1))
    (h : cutPointInPrinted H J a b c d i j S (.twoFive p) =
      cutPointInPrinted H J a b c d i j S (.selfStrip q)) :
    PolygonThreeCutIdentification H a b c d S (.twoFive p) (.selfStrip q) := by
  obtain ⟨hd, _, ht⟩ := truncatedSlotTwoFive_eq_selfStrip_only_at_endpoint H J a b c d i j
    p.phase p.depth p.transverse _ _ q.height_le_depth q.radius_eq h
  apply PolygonThreeCutIdentification.fiveSelf _ _ hd ht
  apply (seamTwo_eq_selfStrip_iff H J a b c d i j _ _).mp
  exact (congrArg k (slotFive_self_endpoint p ht)).symm.trans h

/-- At a common sufficiently large cutoff, the assembled four truncated
pieces inject into the printed exterior. All possible coincidences occur
at the four physical endpoint identifications (X Figure 3). -/
theorem exists_polygonThreeCutAssembly_injective :
    ∃ S : ℝ, 4 ≤ S ∧ Function.Injective (polygonThreeCutAssembly H J a b c d i j S) := by
  obtain ⟨S, hS, hFour, hFive⟩ :=
    exists_truncatedSlots_eq_externalStrip_only_at_endpoints H J a b c d i j
  let eval := cutPointInPrinted H J a b c d i j S
  have hfour (p : CutInterfaceParameter S) (q : CutStripParameter S (M₄₅).externalStripRadius)
      (h : eval (.twoFour p) = eval (.externalStrip q)) :
      PolygonThreeCutIdentification H a b c d S (.twoFour p) (.externalStrip q) := by
    obtain ⟨hd, _, ht⟩ := hFour p.phase p.depth p.transverse _ _ _ _ p.pastCutoff
      q.height_le_depth q.radius_eq h
    apply PolygonThreeCutIdentification.fourExternal _ _ hd ht
    apply (seamFour_eq_externalStrip_iff H J a b c d i j _ _).mp
    exact (congrArg k (slotFour_external_endpoint p ht)).symm.trans h
  have hfive (p : CutInterfaceParameter S) (q : CutStripParameter S (M₄₅).externalStripRadius)
      (h : eval (.twoFive p) = eval (.externalStrip q)) :
      PolygonThreeCutIdentification H a b c d S (.twoFive p) (.externalStrip q) := by
    obtain ⟨hd, _, ht⟩ := hFive p.phase p.depth p.transverse _ _ _ _ p.pastCutoff
      q.height_le_depth q.radius_eq h
    apply PolygonThreeCutIdentification.fiveExternal _ _ hd ht
    apply (seamFive_eq_externalStrip_iff H J a b c d i j _ _).mp
    exact (congrArg k (slotFive_external_endpoint p ht)).symm.trans h
  have hslots (p q : CutInterfaceParameter S) : eval (.twoFour p) ≠ eval (.twoFive q) :=
    truncatedSlotsTwoFourTwoFive_ne H J a b c d i j p.phase q.phase
      p.depth.property q.depth.property p.transverse q.transverse
  have hstrips (p : CutStripParameter S (H.space.boundary.selfStripRadius 1))
      (q : CutStripParameter S (M₄₅).externalStripRadius) :
      eval (.selfStrip p) ≠ eval (.externalStrip q) :=
    (Set.disjoint_range_iff.mp (rowThreeNativeStrips_disjoint H J a b c d i j)) p.native q.native
  refine ⟨S, hS, ?_⟩
  intro x y
  induction x using Quot.ind with
  | mk x =>
    induction y using Quot.ind with
    | mk y =>
      change eval x = eval y → _
      intro h
      rcases x with p | p | p | p <;> rcases y with q | q | q | q
      · obtain ⟨h₁, h₂, h₃⟩ := truncatedSlotTwoFourPoint_inj_in_printed H J a b c d i j
          p.depth.property q.depth.property h
        rw [CutInterfaceParameter.ext h₁ (Subtype.ext h₂) (Subtype.ext h₃)]
      · exact (hslots p q h).elim
      · exact Quot.sound (fourSelf_of_eq H J a b c d i j p q h)
      · exact Quot.sound (hfour p q h)
      · exact (hslots q p h.symm).elim
      · obtain ⟨h₁, h₂, h₃⟩ := truncatedSlotTwoFivePoint_inj_in_printed H J a b c d i j
          p.depth.property q.depth.property h
        rw [CutInterfaceParameter.ext h₁ (Subtype.ext h₂) (Subtype.ext h₃)]
      · exact Quot.sound (fiveSelf_of_eq H J a b c d i j p q h)
      · exact Quot.sound (hfive p q h)
      · exact (Quot.sound (fourSelf_of_eq H J a b c d i j q p h.symm)).symm
      · exact (Quot.sound (fiveSelf_of_eq H J a b c d i j q p h.symm)).symm
      · rw [CutStripParameter.eq_of_native_eq
          ((rowThreeSelfStrip_isOpenEmbedding H J a b c d i j).injective h)]
      · exact (hstrips p q h).elim
      · exact (Quot.sound (hfour q p h.symm)).symm
      · exact (Quot.sound (hfive q p h.symm)).symm
      · exact (hstrips q p h.symm).elim
      · rw [CutStripParameter.eq_of_native_eq
          ((rowThreeExternalStrip_isOpenEmbedding H J a b c d i j).injective h)]

/-- The outward depths on the four pieces before their endpoint
identifications (X Figure 3). -/
def polygonThreeCutPointDepth {S : ℝ} : PolygonThreeCutPoint H S → ℝ
  | .twoFour p => p.depth.val
  | .twoFive p => p.depth.val
  | .selfStrip p => p.depth
  | .externalStrip p => p.depth

/-- The outward depth descends through all four endpoint identifications
(X Figure 3). -/
def polygonThreeCutAssemblyDepth (S : ℝ) :
    Quot (PolygonThreeCutIdentification H a b c d S) → ℝ :=
  Quot.lift (polygonThreeCutPointDepth H) (fun _ _ h ↦ by
    cases h with
    | fourSelf _ _ hd _ _ => exact hd.symm
    | fiveSelf _ _ hd _ _ => exact hd.symm
    | fourExternal _ _ hd _ _ => exact hd.symm
    | fiveExternal _ _ hd _ _ => exact hd.symm)

/-- The union of the four actual cut pieces has no graph limit at the inner
cap radius. This is the row-3 finite-cover escape test for the cap closure
of task 56 (X l.692–711 and Figure 3). -/
theorem polygonThreeCutAssembly_inner_notMem_closure (hH : H.space.IsClosedRays) (S : ℝ)
    (cap : Quot (PolygonThreeCutIdentification H a b c d S) → Cap)
    (hr : ∀ p, ‖((cap p).2 : ℂ)‖ =
      (1 + Real.exp (-polygonThreeCutAssemblyDepth H a b c d S p)) / 2)
    (x : Y) (z : Cap) (hz : ‖(z.2 : ℂ)‖ = 1 / 2) :
    (x, z) ∉ closure (range fun p ↦ (polygonThreeCutAssembly H J a b c d i j S p, cap p)) := by
  let eval := cutPointInPrinted H J a b c d i j S
  let capAt (p : PolygonThreeCutPoint H S) := cap (Quot.mk _ p)
  have hrAt (p : PolygonThreeCutPoint H S) :
      ‖((capAt p).2 : ℂ)‖ = (1 + Real.exp (-polygonThreeCutPointDepth H p)) / 2 :=
    hr (Quot.mk _ p)
  let graph (p : PolygonThreeCutPoint H S) := (eval p, capAt p)
  let F : Fin 4 → Set (Y × Cap) :=
    ![range (graph ∘ PolygonThreeCutPoint.twoFour), range (graph ∘ PolygonThreeCutPoint.twoFive),
      range (graph ∘ PolygonThreeCutPoint.selfStrip),
      range (graph ∘ PolygonThreeCutPoint.externalStrip)]
  have hcover : (range fun p ↦ (polygonThreeCutAssembly H J a b c d i j S p, cap p)) ⊆
      ⋃ m, F m := by
    rintro _ ⟨p, rfl⟩
    induction p using Quot.ind with
    | mk p =>
      change graph p ∈ ⋃ m, F m
      cases p with
      | twoFour p => exact mem_iUnion.mpr ⟨0, mem_range_self p⟩
      | twoFive p => exact mem_iUnion.mpr ⟨1, mem_range_self p⟩
      | selfStrip p => exact mem_iUnion.mpr ⟨2, mem_range_self p⟩
      | externalStrip p => exact mem_iUnion.mpr ⟨3, mem_range_self p⟩
  intro h
  have hmem := closure_mono hcover h
  rw [closure_iUnion_of_finite] at hmem
  obtain ⟨m, hm⟩ := mem_iUnion.mp hmem
  fin_cases m
  · refine truncation_inner_notMem_closure (P := CutInterfaceParameter S)
      (fun p ↦ p.depth.val) (eval ∘ PolygonThreeCutPoint.twoFour)
      (capAt ∘ PolygonThreeCutPoint.twoFour) ?_ (fun p ↦ hrAt (.twoFour p)) x z hz hm
    intro l hl hs
    exact truncatedSlotTwoFour_no_printed_limit H J a b c d i j hH
      (ι := CutInterfaceParameter S) (l := l) CutInterfaceParameter.phase
      (fun p ↦ p.depth.val) CutInterfaceParameter.transverse (fun p ↦ p.depth.property) hs
  · refine truncation_inner_notMem_closure (P := CutInterfaceParameter S)
      (fun p ↦ p.depth.val) (eval ∘ PolygonThreeCutPoint.twoFive)
      (capAt ∘ PolygonThreeCutPoint.twoFive) ?_ (fun p ↦ hrAt (.twoFive p)) x z hz hm
    intro l hl hs
    exact truncatedSlotTwoFive_no_printed_limit H J a b c d i j hH
      (ι := CutInterfaceParameter S) (l := l) CutInterfaceParameter.phase
      (fun p ↦ p.depth.val) CutInterfaceParameter.transverse (fun p ↦ p.depth.property) hs
  · let P := CutStripParameter S (H.space.boundary.selfStripRadius 1)
    refine truncation_inner_notMem_closure (P := P) CutStripParameter.depth
      (eval ∘ PolygonThreeCutPoint.selfStrip) (capAt ∘ PolygonThreeCutPoint.selfStrip)
      ?_ (fun p ↦ hrAt (.selfStrip p)) x z hz hm
    intro l hl hs
    have hρ : Tendsto (fun p ↦ H.space.boundary.selfStripRadius 1 p.native.2) l (𝓝 0) :=
      ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp hs).congr
        (fun p ↦ p.radius_eq.symm)
    exact rowThreeSelfStrip_no_printed_limit H J a b c d i j hH (l := l)
      (fun p ↦ p.native.1) (fun p ↦ p.native.2.1) (fun p ↦ p.native.2.2)
      (fun p ↦ p.cuffParameter_mem) hρ
  · refine truncation_inner_notMem_closure (P := CutStripParameter S (M₄₅).externalStripRadius)
      CutStripParameter.depth (eval ∘ PolygonThreeCutPoint.externalStrip)
      (capAt ∘ PolygonThreeCutPoint.externalStrip) ?_ (fun p ↦ hrAt (.externalStrip p)) x z hz hm
    intro l hl hs
    have hρ : Tendsto (fun p ↦ (M₄₅).externalStripRadius p.native.2) l (𝓝 0) :=
      ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp hs).congr
        (fun p ↦ p.radius_eq.symm)
    exact rowThreeExternalStrip_no_printed_limit H J a b c d i j (l := l)
      (fun p ↦ p.native.1) (fun p ↦ p.native.2.1) (fun p ↦ p.native.2.2) hρ

end ExoticS4.KnotBar.PrintedFourBar
