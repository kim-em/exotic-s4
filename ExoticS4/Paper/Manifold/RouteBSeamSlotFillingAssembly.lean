/-
Paper X, Section 2.1 (Route B Seam, Slot & Corner-Filling Atlas Assembly):
Unifying all 15 `Paper.Manifold` stationary-seam, base-end-seam, slot-compatibility,
stationary-slot, Seam-6 half-turn & sections, Seam-7 product/sections/weighted-filling/cable,
Seam-0 exchanged-hole/slots/filled-coordinates/filling, and B/C node-slot-coordinate leaf
modules into five coherent geometric pillars.
-/
module

public import ExoticS4.Paper.Manifold.StationarySeams
public import ExoticS4.Paper.Manifold.BaseEndSeams
public import ExoticS4.Paper.Manifold.SlotCompatibility
public import ExoticS4.Paper.Manifold.StationarySlots
public import ExoticS4.Paper.Manifold.SeamSix
public import ExoticS4.Paper.Manifold.SeamSixSections
public import ExoticS4.Paper.Manifold.SeamSeven
public import ExoticS4.Paper.Manifold.SeamSevenSections
public import ExoticS4.Paper.Manifold.SeamSevenFilling
public import ExoticS4.Paper.Manifold.SeamSevenCable
public import ExoticS4.Paper.Manifold.SeamZero
public import ExoticS4.Paper.Manifold.SeamZeroSlots
public import ExoticS4.Paper.Manifold.SeamZeroFilledCoordinates
public import ExoticS4.Paper.Manifold.SeamZeroFilling
public import ExoticS4.Paper.Manifold.NodeSlotCoordinates

/-!
# Route B Seam, Slot & Corner-Filling Assembly (Paper X, §2.1)

This flagship Paper-layer assembly unifies all 15 `Paper.Manifold` Route B seam, slot,
node-frame, and corner-filling leaf modules into four geometric-topological packages and a
top-level master interface for Paper X, l.493–550 (and Table 1):

1. **Section 1 — Stationary Fiber & Base-End Seams, Compatibility & Stationary Slots Package
   (`StationarySeamsAndSlotsPackage`)**:
   Unifies `StationarySeams`, `BaseEndSeams`, `SlotCompatibility`, and `StationarySlots`.
   Establishes quantitative collar disjointness (`seamOneFiber ⊥ seamTwoFiber`,
   `baseEndAnnulus 0 ⊥ baseEndAnnulus 1`, `seamFourChart.source ⊥ seamFiveChart.source`,
   `seamOneChart.source ⊥ seamTwoChart.source`,
   `slotOneFourChart.source ⊥ slotOneSevenChart.source`),
   exact bundle-projection readouts across both slit blocks, identity chart transitions across
   slots `1|4`, `2|4`, and `2|5`, group algebra of `slotTranslation`, and a free torus-slope
   `Circle`-action `stationarySlotSlope` lifting into `OSpace` via `slotOneFourChart` and
   `slotOneSevenChart`.

2. **Section 2 — Seam 6 Half-Turn Collar, Exceptional Core, Sections & Node Slot Coordinates
   Package (`SeamSixAndNodesPackage`)**:
   Unifies `SeamSix`, `SeamSixSections`, and `NodeSlotCoordinates` (bridged to `BaseEndSeams`
   and `SeamSeven`).
   Establishes the full `ℤ × ℤ` additive `Circle`-action algebra of `seamSixSlope`, the general
   orbit-winding law `seamSixOrbit (seamSixSlope a b u q) = u ^ (2a - b) * seamSixOrbit q`,
   complete orbit-quotient classification and surjectivity on `seamSixSet` and `seamSixCoreBlock`,
   order-2 exceptional core stabilizer and meridian disk in `OSpace`, source disjointness of
   `seamSixChart` from `seamFourChart` and `seamFiveChart`, the groupoid algebra of `nodeFrame`,
   puncture-avoidance of `nodeAnnulus 0` and `nodeAnnulus 2`, and the exact cross-leaf bridges
   connecting `nodeOuterCoordinate` to `seamSixOrbit`, `seamFourChart`, `seamFiveChart`, and
   `seamSevenRegion`.

3. **Section 3 — Seam 7 Corner Filling, Sections, Weighted Chart & Global Cable Collar Package
   (`SeamSevenFillingCablePackage`)**:
   Unifies `SeamSeven`, `SeamSevenSections`, `SeamSevenFilling`, and `SeamSevenCable` (bridged
   to `StationarySlots` and `StationarySeams`).
   Identifies `seamSevenOrbitValue = cornerOrbit` and `seamSevenRotate = cornerSlope 1 (-2)`,
   proves the general orbit-winding law `cornerOrbit (cornerSlope a b u q) = u ^ (2a + b) *
   cornerOrbit q` and `Circle.degree` table (`0, 1, 1, 2` for `x₇, x₁₁, x₀, mer₇`), proves the
   exact `1|7` slot transition into `seamSevenWeightedChart`, establishes full orbit-quotient
   equivalence on `seamSevenCableBlock`, proves three-way agreement on the exceptional core
   between `OpenGlue.inr fillGlue`, `seamSevenWeightedChart.symm`, and `seamSevenCableChart.symm`,
   and proves equivariance of the normalized cable collar on both the core and the regular locus.

4. **Section 4 — Seam 0 Exchanged-Hole Collar, B/C Slots, Filled Coordinates & Global Pants
   Filling Package (`SeamZeroFillingSlotsPackage`)**:
   Unifies `SeamZero`, `SeamZeroSlots`, `SeamZeroFilledCoordinates`, and `SeamZeroFilling`
   (bridged to `SeamSix`, `BaseEndSeams`, `SeamSeven`, `SeamSevenFilling`, and `SeamSevenCable`).
   Establishes `slotZeroSix` equivariance with `seamSixRotate`, `slotZeroFive` on the `p`-sheet,
   and `seamSevenProductChart` on the `q`-sheet; proves the fundamental factorization identity
   `seamZeroRadius s * seamZeroCornerScale s = (s ^ 2 - 1) ^ 2` and
   `seamSevenOrbitValue (seamZeroFillCoordinates (d, s)) = seamZeroRadius s * d`; proves
   normal-phase equivariance with the `q`-meridian `cornerSlope 0 1`; proves filled `0|6`, `0|5`,
   and unified `0|7` cross-seam chart identities in `OSpace`; and proves the three-way core
   agreement plus the geometric filling meridian relation `x₇ = -2x₀` on the core `s = 1`.

5. **Section 5 — Master Route B Seam, Slot & Filling Assembly
   (`RouteBSeamSlotFillingMasterAssembly`)**:
   Unifies all four section packages with `RouteBSeamSlotCompatibilityAtlas` and proves three
   flagship end-to-end master theorems bridging all 15 `Paper.Manifold` leaf modules.
-/

set_option autoImplicit false

open Set Topology TopologicalSpace Metric
open ExoticS4.KnotBar
open scoped Manifold ContDiff unitInterval

@[expose] public noncomputable section

namespace ExoticS4.Paper.Manifold.RouteBSeamSlotFillingAssembly

/-! ## Section 1: Stationary Fiber & Base-End Seams, Compatibility & Stationary Slots -/

section StationarySeamsSlots

/-! ### Collar Geometry, Disjointness & Bundle Projection (`StationarySeams`, `BaseEndSeams`) -/

/-- Points in `seamOneFiber` satisfy `11 / 4 < ‖f‖ < 13 / 4`. -/
theorem seamOneFiber_norm_bounds {f : ℂ} (hf : f ∈ seamOneFiber) :
    11 / 4 < ‖f‖ ∧ ‖f‖ < 13 / 4 := by
  have hlt : ‖f - 3‖ < 1 / 4 := hf.2
  have hlow : (3 : ℝ) ≤ ‖f‖ + ‖f - 3‖ := by
    simpa using norm_le_norm_add_norm_sub f (3 : ℂ)
  have hhigh : ‖f‖ ≤ ‖f - 3‖ + 3 := by
    calc
      ‖f‖ = ‖(f - 3) + 3‖ := congrArg norm (by ring)
      _ ≤ ‖f - 3‖ + ‖(3 : ℂ)‖ := norm_add_le _ _
      _ = ‖f - 3‖ + 3 := by norm_num
  exact ⟨by linarith, by linarith⟩

/-- Points in `seamTwoFiber` satisfy `3 < ‖f - 2‖` and `2 < ‖f - 3‖`. -/
theorem seamTwoFiber_shifted_norms {f : ℂ} (hf : f ∈ seamTwoFiber) :
    3 < ‖f - 2‖ ∧ 2 < ‖f - 3‖ := by
  have h5 : 5 < ‖f‖ := hf
  have h2 : ‖f‖ - 2 ≤ ‖f - 2‖ := by simpa using norm_sub_norm_le f (2 : ℂ)
  have h3 : ‖f‖ - 3 ≤ ‖f - 3‖ := by simpa using norm_sub_norm_le f (3 : ℂ)
  exact ⟨by linarith, by linarith⟩

/-- The `y`-hole collar `seamOneFiber` and the outer collar `seamTwoFiber` are disjoint. -/
theorem disjoint_seamOneFiber_seamTwoFiber :
    Disjoint (seamOneFiber : Set ℂ) (seamTwoFiber : Set ℂ) := by
  rw [Set.disjoint_left]
  intro f h1 h2
  have hlt := (seamOneFiber_norm_bounds h1).2
  have hgt : 5 < ‖f‖ := h2
  linarith

/-- The `B`-end punctured base disc and the `C`-end punctured base disc are disjoint. -/
theorem disjoint_baseEndAnnulus_zero_one :
    Disjoint (baseEndAnnulus 0 : Set ℂ) (baseEndAnnulus 1 : Set ℂ) := by
  rw [Set.disjoint_left]
  intro w h0 h1
  linarith [baseEndAnnulus_zero_re h0, baseEndAnnulus_one_re h1]

/-- The stationary `B`-end region `seamFourRegion` and `C`-end region `seamFiveRegion` are
disjoint. -/
theorem disjoint_seamFourRegion_seamFiveRegion :
    Disjoint (seamFourRegion : Set (ℂ × ℂ)) (seamFiveRegion : Set (ℂ × ℂ)) := by
  rw [Set.disjoint_left]
  intro p h4 h5
  exact Set.disjoint_left.mp disjoint_baseEndAnnulus_zero_one h4.2 h5.2

/-- Every point of `baseEndAnnulus c` is distinct from its center `c`. -/
theorem baseEndAnnulus_ne_center {c w : ℂ} (hw : w ∈ baseEndAnnulus c) : w ≠ c :=
  sub_ne_zero.mp (norm_pos_iff.mp hw.1)

/-- Scaling by a unit complex number preserves the centered punctured disc `baseEndAnnulus 0`. -/
theorem mul_mem_baseEndAnnulus_zero (u : Circle) {w : ℂ} (hw : w ∈ baseEndAnnulus 0) :
    (u : ℂ) * w ∈ baseEndAnnulus 0 := by
  simpa [baseEndAnnulus, norm_mul] using hw

/-- `seamOneFiber` is literally equal to `baseEndAnnulus 3`. -/
theorem seamOneFiber_eq_baseEndAnnulus : seamOneFiber = baseEndAnnulus 3 := rfl

/-- The `1|4` raw slot region is contained in `seamOneFiber ×ˢ baseEndAnnulus 0`. -/
theorem smallSlotRegion_three_zero_eq :
    (smallSlotRegion 3 0 : Set (ℂ × ℂ)) =
      (seamOneFiber : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ) := rfl

/-- The `1|7` raw slot region is contained in `seamOneFiber ×ˢ baseEndAnnulus 1`. -/
theorem smallSlotRegion_three_one_eq :
    (smallSlotRegion 3 1 : Set (ℂ × ℂ)) =
      (seamOneFiber : Set ℂ) ×ˢ (baseEndAnnulus 1 : Set ℂ) := rfl

/-- The `1|4` raw slot region lies inside the stationary `B`-end region `seamFourRegion`. -/
theorem smallSlotRegion_three_zero_subset_seamFour :
    (smallSlotRegion 3 0 : Set (ℂ × ℂ)) ⊆ (seamFourRegion : Set (ℂ × ℂ)) :=
  fun _ hp ↦ ⟨seamOneFiber_two_lt_norm hp.1, hp.2⟩

/-- The `2|4` overlap region `seamTwoFiber ×ˢ baseEndAnnulus 0` lies inside `seamFourRegion`. -/
theorem seamTwo_prod_zero_subset_seamFour :
    (seamTwoFiber : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ) ⊆ (seamFourRegion : Set (ℂ × ℂ)) :=
  fun _ hp ↦ ⟨lt_trans (by norm_num : (2 : ℝ) < 5) hp.1, hp.2⟩

/-- The `2|5` overlap region `seamTwoFiber ×ˢ baseEndAnnulus 1` lies inside `seamFiveRegion`. -/
theorem seamTwo_prod_one_subset_seamFive :
    (seamTwoFiber : Set ℂ) ×ˢ (baseEndAnnulus 1 : Set ℂ) ⊆ (seamFiveRegion : Set (ℂ × ℂ)) :=
  fun _ hp ↦ ⟨lt_trans (by norm_num : (2 : ℝ) < 3) (seamTwoFiber_shifted_norms hp.1).1, hp.2⟩

/-- The open bundle inclusion into `OSpace` is globally injective. -/
theorem bundleOpenInclusion_injective : Function.Injective bundleOpenInclusion :=
  fun _ _ h ↦ OpenGlue.inl_injective h

/-- The image of `bundleOpenInclusion` is its `OpenPartialHomeomorph` target. -/
theorem bundleOpenInclusion_target_eq_range :
    bundleOpenInclusion.target = Set.range bundleOpenInclusion := by
  rw [← bundleOpenInclusion.image_source_eq_target, bundleInclusion_source, Set.image_univ]

/-- Every stationary region chart on `BundleSpace` preserves the base projection `p ↦ p.2`. -/
theorem stationaryRegionChart_symm_proj
    (U : TopologicalSpace.Opens (ℂ × ℂ))
    (hfix : ∀ w f, (f, w) ∈ U → pw (-1) w f = f)
    {p : ℂ × ℂ} (hp : p ∈ (stationaryRegionChart U hfix).target) :
    BundleSpace.proj ((stationaryRegionChart U hfix).symm p) = p.2 := by
  rw [stationaryRegionChart_target] at hp
  rcases (Set.ext_iff.mp baseA_union_baseB p.2).2 hp.2.2 with hA | hB
  · rw [stationaryRegionChart_symm_of_mem_baseA U hfix p hp.1 hA hp.2.1]
    rfl
  · rw [stationaryRegionChart_symm_of_mem_baseB U hfix p hp.1 hB hp.2.1]
    rfl

/-- Every fiber-only stationary chart on `BundleSpace` preserves the base projection `p ↦ p.2`. -/
theorem stationaryChart_symm_proj
    (U : TopologicalSpace.Opens ℂ)
    (hfix : ∀ w f, f ∈ U → pw (-1) w f = f)
    {p : ℂ × ℂ} (hp : p ∈ (stationaryChart U hfix).target) :
    BundleSpace.proj ((stationaryChart U hfix).symm p) = p.2 := by
  rw [← stationaryRegionChart_fiber U hfix] at hp ⊢
  exact stationaryRegionChart_symm_proj (stationaryFiberRegion U) (fun w f h ↦ hfix w f h) hp

/-- Every point in the source of `stationaryRegionOSpaceChart` lies in the open bundle image
and projects to the second coordinate of its chart value. -/
theorem stationaryRegionOSpaceChart_source_bundle
    (U : TopologicalSpace.Opens (ℂ × ℂ))
    (hfix : ∀ w f, (f, w) ∈ U → pw (-1) w f = f)
    {x : OSpace} (hx : x ∈ (stationaryRegionOSpaceChart U hfix).source) :
    ∃ b : BundleSpace, x = bundleOpenInclusion b ∧
      BundleSpace.proj b = (stationaryRegionOSpaceChart U hfix x).2 := by
  refine ⟨(stationaryRegionChart U hfix).symm (stationaryRegionOSpaceChart U hfix x), ?_, ?_⟩
  · have hinv := (stationaryRegionOSpaceChart U hfix).left_inv hx
    exact hinv.symm
  · exact stationaryRegionChart_symm_proj U hfix
      (by
        rw [← stationaryRegionOSpaceChart_target]
        exact (stationaryRegionOSpaceChart U hfix).map_source hx)

/-- Every point in the source of `stationaryOSpaceChart` lies in the open bundle image and
projects to the second coordinate of its chart value. -/
theorem stationaryOSpaceChart_source_bundle
    (U : TopologicalSpace.Opens ℂ)
    (hfix : ∀ w f, f ∈ U → pw (-1) w f = f)
    {x : OSpace} (hx : x ∈ (stationaryOSpaceChart U hfix).source) :
    ∃ b : BundleSpace, x = bundleOpenInclusion b ∧
      BundleSpace.proj b = (stationaryOSpaceChart U hfix x).2 := by
  refine ⟨(stationaryChart U hfix).symm (stationaryOSpaceChart U hfix x), ?_, ?_⟩
  · exact ((stationaryOSpaceChart U hfix).left_inv hx).symm
  · exact stationaryChart_symm_proj U hfix
      (by
        rw [← stationaryOSpaceChart_target]
        exact (stationaryOSpaceChart U hfix).map_source hx)

/-- Points in `seamFourChart.source` lie over the `B`-end base annulus `baseEndAnnulus 0`. -/
theorem seamFourChart_source_base {x : OSpace} (hx : x ∈ seamFourChart.source) :
    ∃ b : BundleSpace, x = bundleOpenInclusion b ∧ BundleSpace.proj b ∈ baseEndAnnulus 0 := by
  obtain ⟨b, rfl, hproj⟩ := stationaryRegionOSpaceChart_source_bundle
    seamFourRegion seamFourRegion_fixed hx
  have ht := seamFourChart.map_source hx
  rw [seamFourChart_target] at ht
  exact ⟨b, rfl, hproj.symm ▸ ht.2⟩

/-- Points in `seamFiveChart.source` lie over the `C`-end base annulus `baseEndAnnulus 1`. -/
theorem seamFiveChart_source_base {x : OSpace} (hx : x ∈ seamFiveChart.source) :
    ∃ b : BundleSpace, x = bundleOpenInclusion b ∧ BundleSpace.proj b ∈ baseEndAnnulus 1 := by
  obtain ⟨b, rfl, hproj⟩ := stationaryRegionOSpaceChart_source_bundle
    seamFiveRegion seamFiveRegion_fixed hx
  have ht := seamFiveChart.map_source hx
  rw [seamFiveChart_target] at ht
  exact ⟨b, rfl, hproj.symm ▸ ht.2⟩

/-- The `B`-end stationary collar `seamFourChart` and the `C`-end stationary collar
`seamFiveChart` have disjoint sources in `OSpace`. -/
theorem disjoint_seamFourChart_seamFiveChart_source :
    Disjoint seamFourChart.source seamFiveChart.source := by
  rw [Set.disjoint_left]
  intro x h4 h5
  obtain ⟨b4, hb4, hp4⟩ := seamFourChart_source_base h4
  obtain ⟨b5, hb5, hp5⟩ := seamFiveChart_source_base h5
  have hbeq : b4 = b5 := bundleOpenInclusion_injective (hb4.symm.trans hb5)
  exact Set.disjoint_left.mp disjoint_baseEndAnnulus_zero_one hp4 (hbeq ▸ hp5)

/-- The `y`-hole collar `seamOneChart` and the outer collar `seamTwoChart` have disjoint
sources in `OSpace`. -/
theorem disjoint_seamOneChart_seamTwoChart_source :
    Disjoint seamOneChart.source seamTwoChart.source := by
  rw [Set.disjoint_left]
  intro x h1 h2
  have ht1 := seamOneChart.map_source h1
  have ht2 := seamTwoChart.map_source h2
  rw [seamOneChart_target] at ht1
  rw [seamTwoChart_target] at ht2
  set p1 := seamOneChart x
  set p2 := seamTwoChart x
  have hEq : (stationaryChart seamOneFiber seamOneFiber_fixed).symm p1 =
      (stationaryChart seamTwoFiber seamTwoFiber_fixed).symm p2 := by
    apply bundleOpenInclusion_injective
    exact (seamOneChart.left_inv h1).trans (seamTwoChart.left_inv h2).symm
  have hp2 : p1.2 = p2.2 := by
    have hproj1 := stationaryChart_symm_proj seamOneFiber seamOneFiber_fixed
      (stationaryOSpaceChart_target seamOneFiber seamOneFiber_fixed ▸
        seamOneChart.map_source h1)
    have hproj2 := stationaryChart_symm_proj seamTwoFiber seamTwoFiber_fixed
      (stationaryOSpaceChart_target seamTwoFiber seamTwoFiber_fixed ▸
        seamTwoChart.map_source h2)
    rw [← hproj1, hEq, hproj2]
  rcases (Set.ext_iff.mp baseA_union_baseB p1.2).2 ht1.2 with hA | hB
  · have hA1 : (stationaryChart seamOneFiber seamOneFiber_fixed).symm p1 =
        OpenGlue.inl bundleGlue ⟨p1, seamOneFiber_notMem_punctures p1.1 ht1.1, hA⟩ := by
      rw [← stationaryRegionChart_fiber]
      exact stationaryRegionChart_symm_of_mem_baseA (stationaryFiberRegion seamOneFiber)
        (fun w f h ↦ seamOneFiber_fixed w f h) p1
        (seamOneFiber_notMem_punctures p1.1 ht1.1) hA ht1.1
    have hA2 : (stationaryChart seamTwoFiber seamTwoFiber_fixed).symm p2 =
        OpenGlue.inl bundleGlue ⟨p2, seamTwoFiber_notMem_punctures p2.1 ht2.1, hp2 ▸ hA⟩ := by
      rw [← stationaryRegionChart_fiber]
      exact stationaryRegionChart_symm_of_mem_baseA (stationaryFiberRegion seamTwoFiber)
        (fun w f h ↦ seamTwoFiber_fixed w f h) p2
        (seamTwoFiber_notMem_punctures p2.1 ht2.1) (hp2 ▸ hA) ht2.1
    have hpEq : p1 = p2 :=
      congrArg Subtype.val (OpenGlue.inl_injective (hA1.symm.trans (hEq.trans hA2)))
    exact Set.disjoint_left.mp disjoint_seamOneFiber_seamTwoFiber ht1.1 (hpEq ▸ ht2.1)
  · have hB1 : (stationaryChart seamOneFiber seamOneFiber_fixed).symm p1 =
        OpenGlue.inr bundleGlue ⟨p1, seamOneFiber_notMem_punctures p1.1 ht1.1, hB⟩ := by
      rw [← stationaryRegionChart_fiber]
      exact stationaryRegionChart_symm_of_mem_baseB (stationaryFiberRegion seamOneFiber)
        (fun w f h ↦ seamOneFiber_fixed w f h) p1
        (seamOneFiber_notMem_punctures p1.1 ht1.1) hB ht1.1
    have hB2 : (stationaryChart seamTwoFiber seamTwoFiber_fixed).symm p2 =
        OpenGlue.inr bundleGlue ⟨p2, seamTwoFiber_notMem_punctures p2.1 ht2.1, hp2 ▸ hB⟩ := by
      rw [← stationaryRegionChart_fiber]
      exact stationaryRegionChart_symm_of_mem_baseB (stationaryFiberRegion seamTwoFiber)
        (fun w f h ↦ seamTwoFiber_fixed w f h) p2
        (seamTwoFiber_notMem_punctures p2.1 ht2.1) (hp2 ▸ hB) ht2.1
    have hpEq : p1 = p2 :=
      congrArg Subtype.val (OpenGlue.inr_injective (hB1.symm.trans (hEq.trans hB2)))
    exact Set.disjoint_left.mp disjoint_seamOneFiber_seamTwoFiber ht1.1 (hpEq ▸ ht2.1)

/-! ### Stationary Coordinate Compatibility & Cross-Seam Transitions (`SlotCompatibility`) -/

/-- Exact agreement of `seamOneChart.symm` and `seamFourChart.symm` on the `1|4` overlap. -/
theorem seamOneChart_symm_eq_seamFourChart_symm {p : ℂ × ℂ}
    (h1 : p.1 ∈ seamOneFiber) (h0 : p.2 ∈ baseEndAnnulus 0) :
    seamFourChart.symm p = seamOneChart.symm p :=
  stationaryRegionOSpaceChart_symm_eq_fiber seamFourRegion seamFourRegion_fixed
    seamOneFiber seamOneFiber_fixed p
    (seamOneFiber_notMem_punctures p.1 h1) (baseEndAnnulus_zero_avoids h0)
    ⟨seamOneFiber_two_lt_norm h1, h0⟩ h1

/-- Exact identity forward transition from `seamOneChart` to `seamFourChart` on the `1|4`
overlap. -/
theorem seamFourChart_comp_seamOneChart_symm {p : ℂ × ℂ}
    (h1 : p.1 ∈ seamOneFiber) (h0 : p.2 ∈ baseEndAnnulus 0) :
    seamFourChart (seamOneChart.symm p) = p := by
  rw [← seamOneChart_symm_eq_seamFourChart_symm h1 h0]
  exact seamFourChart.right_inv (by
    rw [seamFourChart_target]
    exact ⟨⟨seamOneFiber_notMem_punctures p.1 h1, seamOneFiber_two_lt_norm h1⟩, h0⟩)

/-- Exact identity forward transition from `seamFourChart` to `seamOneChart` on the `1|4`
overlap. -/
theorem seamOneChart_comp_seamFourChart_symm {p : ℂ × ℂ}
    (h1 : p.1 ∈ seamOneFiber) (h0 : p.2 ∈ baseEndAnnulus 0) :
    seamOneChart (seamFourChart.symm p) = p := by
  rw [seamOneChart_symm_eq_seamFourChart_symm h1 h0]
  exact seamOneChart.right_inv (by
    rw [seamOneChart_target]
    exact ⟨h1, baseEndAnnulus_zero_avoids h0⟩)

/-- Exact agreement of `seamTwoChart.symm` and `seamFourChart.symm` on the `2|4` overlap. -/
theorem seamTwoChart_symm_eq_seamFourChart_symm {p : ℂ × ℂ}
    (h2 : p.1 ∈ seamTwoFiber) (h0 : p.2 ∈ baseEndAnnulus 0) :
    seamFourChart.symm p = seamTwoChart.symm p :=
  stationaryRegionOSpaceChart_symm_eq_fiber seamFourRegion seamFourRegion_fixed
    seamTwoFiber seamTwoFiber_fixed p
    (seamTwoFiber_notMem_punctures p.1 h2) (baseEndAnnulus_zero_avoids h0)
    (seamTwo_prod_zero_subset_seamFour ⟨h2, h0⟩) h2

/-- Exact identity forward transition from `seamTwoChart` to `seamFourChart` on `2|4`. -/
theorem seamFourChart_comp_seamTwoChart_symm {p : ℂ × ℂ}
    (h2 : p.1 ∈ seamTwoFiber) (h0 : p.2 ∈ baseEndAnnulus 0) :
    seamFourChart (seamTwoChart.symm p) = p := by
  rw [← seamTwoChart_symm_eq_seamFourChart_symm h2 h0]
  exact seamFourChart.right_inv (by
    rw [seamFourChart_target]
    exact ⟨⟨seamTwoFiber_notMem_punctures p.1 h2,
      (seamTwo_prod_zero_subset_seamFour ⟨h2, h0⟩).1⟩, h0⟩)

/-- Exact identity forward transition from `seamFourChart` to `seamTwoChart` on `2|4`. -/
theorem seamTwoChart_comp_seamFourChart_symm {p : ℂ × ℂ}
    (h2 : p.1 ∈ seamTwoFiber) (h0 : p.2 ∈ baseEndAnnulus 0) :
    seamTwoChart (seamFourChart.symm p) = p := by
  rw [seamTwoChart_symm_eq_seamFourChart_symm h2 h0]
  exact seamTwoChart.right_inv (by
    rw [seamTwoChart_target]
    exact ⟨h2, baseEndAnnulus_zero_avoids h0⟩)

/-- Exact agreement of `seamTwoChart.symm` and `seamFiveChart.symm` on the `2|5` overlap. -/
theorem seamTwoChart_symm_eq_seamFiveChart_symm {p : ℂ × ℂ}
    (h2 : p.1 ∈ seamTwoFiber) (h1 : p.2 ∈ baseEndAnnulus 1) :
    seamFiveChart.symm p = seamTwoChart.symm p :=
  stationaryRegionOSpaceChart_symm_eq_fiber seamFiveRegion seamFiveRegion_fixed
    seamTwoFiber seamTwoFiber_fixed p
    (seamTwoFiber_notMem_punctures p.1 h2) (baseEndAnnulus_one_avoids h1)
    (seamTwo_prod_one_subset_seamFive ⟨h2, h1⟩) h2

/-- Exact identity forward transition from `seamTwoChart` to `seamFiveChart` on `2|5`. -/
theorem seamFiveChart_comp_seamTwoChart_symm {p : ℂ × ℂ}
    (h2 : p.1 ∈ seamTwoFiber) (h1 : p.2 ∈ baseEndAnnulus 1) :
    seamFiveChart (seamTwoChart.symm p) = p := by
  rw [← seamTwoChart_symm_eq_seamFiveChart_symm h2 h1]
  exact seamFiveChart.right_inv (by
    rw [seamFiveChart_target]
    exact ⟨⟨seamTwoFiber_notMem_punctures p.1 h2,
      (seamTwo_prod_one_subset_seamFive ⟨h2, h1⟩).1⟩, h1⟩)

/-- Exact identity forward transition from `seamFiveChart` to `seamTwoChart` on `2|5`. -/
theorem seamTwoChart_comp_seamFiveChart_symm {p : ℂ × ℂ}
    (h2 : p.1 ∈ seamTwoFiber) (h1 : p.2 ∈ baseEndAnnulus 1) :
    seamTwoChart (seamFiveChart.symm p) = p := by
  rw [seamTwoChart_symm_eq_seamFiveChart_symm h2 h1]
  exact seamTwoChart.right_inv (by
    rw [seamTwoChart_target]
    exact ⟨h2, baseEndAnnulus_one_avoids h1⟩)

/-- Exact forward transition from a fiber-only stationary chart to a general stationary-region
chart on their common coordinate domain. -/
theorem stationaryRegionOSpaceChart_transition_fiber
    (U : TopologicalSpace.Opens (ℂ × ℂ))
    (hfixU : ∀ w f, (f, w) ∈ U → pw (-1) w f = f)
    (V : TopologicalSpace.Opens ℂ)
    (hfixV : ∀ w f, f ∈ V → pw (-1) w f = f)
    (p : ℂ × ℂ) (hf : p.1 ∉ punctures) (hw : p.2 ≠ 0 ∧ p.2 ≠ 1)
    (hU : p ∈ U) (hV : p.1 ∈ V) :
    stationaryRegionOSpaceChart U hfixU ((stationaryOSpaceChart V hfixV).symm p) = p := by
  rw [← stationaryRegionOSpaceChart_symm_eq_fiber U hfixU V hfixV p hf hw hU hV]
  exact (stationaryRegionOSpaceChart U hfixU).right_inv
    (by rw [stationaryRegionOSpaceChart_target, stationaryRegionChart_target]; exact ⟨hf, hU, hw⟩)

/-! ### Slot Translations, Torus Slopes & `1|4`/`1|7` Compatibility (`StationarySlots`) -/

/-- Zero translation is the identity homeomorphism on `ℂ × ℂ`. -/
theorem slotTranslation_zero : slotTranslation 0 0 = Homeomorph.refl (ℂ × ℂ) := by
  ext p <;> simp [slotTranslation]

/-- Composing two slot translations adds their shift vectors. -/
theorem slotTranslation_trans (c₁ d₁ c₂ d₂ : ℂ) :
    (slotTranslation c₁ d₁).trans (slotTranslation c₂ d₂) =
      slotTranslation (c₁ + c₂) (d₁ + d₂) := by
  ext p <;> simp [slotTranslation, sub_sub]

/-- The inverse of a slot translation is translation by the negated center. -/
theorem slotTranslation_symm_eq (c d : ℂ) :
    (slotTranslation c d).symm = slotTranslation (-c) (-d) := by
  ext p <;> simp [slotTranslation]

/-- The source of `slotOneFourChart` is contained in both `seamOneChart.source` and
`seamFourChart.source`. -/
theorem slotOneFourChart_source_subset :
    slotOneFourChart.source ⊆ seamOneChart.source ∩ seamFourChart.source := by
  intro x hx
  have ht : slotOneFourChart x ∈ (baseEndAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ) := by
    rw [← slotOneFourChart_target]
    exact slotOneFourChart.map_source hx
  have h1 := slotOneFourChart_symm_eq_seamOne (slotOneFourChart x) ht
  have h4 := slotOneFourChart_symm_eq_seamFour (slotOneFourChart x) ht
  rw [slotOneFourChart.left_inv hx] at h1 h4
  have hq := slotTranslation_symm_mem 3 0 ht
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact seamOneChart.map_target (by
      rw [seamOneChart_target]
      exact ⟨hq.1, baseEndAnnulus_zero_avoids hq.2⟩)
  · rw [h4]
    exact seamFourChart.map_target (by
      rw [seamFourChart_target]
      exact ⟨⟨seamOneFiber_notMem_punctures _ hq.1, seamOneFiber_two_lt_norm hq.1⟩, hq.2⟩)

/-- The source of `slotOneSevenChart` is contained in `seamOneChart.source`. -/
theorem slotOneSevenChart_source_subset_seamOne :
    slotOneSevenChart.source ⊆ seamOneChart.source := by
  intro x hx
  have ht : slotOneSevenChart x ∈ (baseEndAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ) := by
    rw [← slotOneSevenChart_target]
    exact slotOneSevenChart.map_source hx
  have h1 := slotOneSevenChart_symm_eq_seamOne (slotOneSevenChart x) ht
  rw [slotOneSevenChart.left_inv hx] at h1
  have hq := slotTranslation_symm_mem 3 1 ht
  rw [h1]
  exact seamOneChart.map_target (by
    rw [seamOneChart_target]
    exact ⟨hq.1, baseEndAnnulus_one_avoids hq.2⟩)

/-- Forward transition from `slotOneFourChart` to `seamOneChart` adds `(3, 0)`. -/
theorem seamOneChart_comp_slotOneFourChart_symm {p : ℂ × ℂ}
    (hp : p ∈ (baseEndAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ)) :
    seamOneChart (slotOneFourChart.symm p) = (p.1 + 3, p.2) := by
  rw [slotOneFourChart_symm_eq_seamOne p hp]
  have hq := slotTranslation_symm_mem 3 0 hp
  have hr := seamOneChart.right_inv (by
    rw [seamOneChart_target]
    exact ⟨hq.1, baseEndAnnulus_zero_avoids hq.2⟩)
  simpa [slotTranslation] using hr

/-- Forward transition from `slotOneFourChart` to `seamFourChart` adds `(3, 0)`. -/
theorem seamFourChart_comp_slotOneFourChart_symm {p : ℂ × ℂ}
    (hp : p ∈ (baseEndAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ)) :
    seamFourChart (slotOneFourChart.symm p) = (p.1 + 3, p.2) := by
  rw [slotOneFourChart_symm_eq_seamFour p hp]
  have hq := slotTranslation_symm_mem 3 0 hp
  have hr := seamFourChart.right_inv (by
    rw [seamFourChart_target]
    exact ⟨⟨seamOneFiber_notMem_punctures _ hq.1, seamOneFiber_two_lt_norm hq.1⟩, hq.2⟩)
  simpa [slotTranslation] using hr

/-- Forward transition from `slotOneSevenChart` to `seamOneChart` adds `(3, 1)`. -/
theorem seamOneChart_comp_slotOneSevenChart_symm {p : ℂ × ℂ}
    (hp : p ∈ (baseEndAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ)) :
    seamOneChart (slotOneSevenChart.symm p) = (p.1 + 3, p.2 + 1) := by
  rw [slotOneSevenChart_symm_eq_seamOne p hp]
  have hq := slotTranslation_symm_mem 3 1 hp
  have hr := seamOneChart.right_inv (by
    rw [seamOneChart_target]
    exact ⟨hq.1, baseEndAnnulus_one_avoids hq.2⟩)
  simpa [slotTranslation] using hr

/-- Forward transition from `seamOneChart` to `slotOneFourChart` subtracts `(3, 0)`. -/
theorem slotOneFourChart_comp_seamOneChart_symm {q : ℂ × ℂ}
    (hq : q ∈ smallSlotRegion 3 0) :
    slotOneFourChart (seamOneChart.symm q) = (q.1 - 3, q.2) := by
  have hp : (slotTranslation 3 0) q ∈
      (baseEndAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ) := by
    simpa [slotTranslation, smallSlotRegion, baseEndAnnulus] using hq
  have hsymm := slotOneFourChart_symm_eq_seamOne (slotTranslation 3 0 q) hp
  simp only [Homeomorph.symm_apply_apply] at hsymm
  rw [← hsymm, slotOneFourChart.right_inv (slotOneFourChart_target.symm ▸ hp)]
  simp [slotTranslation]

/-- Forward transition from `seamOneChart` to `slotOneSevenChart` subtracts `(3, 1)`. -/
theorem slotOneSevenChart_comp_seamOneChart_symm {q : ℂ × ℂ}
    (hq : q ∈ smallSlotRegion 3 1) :
    slotOneSevenChart (seamOneChart.symm q) = (q.1 - 3, q.2 - 1) := by
  have hp : (slotTranslation 3 1) q ∈
      (baseEndAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ) := by
    simpa [slotTranslation, smallSlotRegion, baseEndAnnulus] using hq
  have hsymm := slotOneSevenChart_symm_eq_seamOne (slotTranslation 3 1 q) hp
  simp only [Homeomorph.symm_apply_apply] at hsymm
  rw [← hsymm, slotOneSevenChart.right_inv (slotOneSevenChart_target.symm ▸ hp)]
  simp [slotTranslation]

/-- Slots `1|4` and `1|7` have disjoint sources in `OSpace`. -/
theorem disjoint_slotOneFourChart_slotOneSevenChart_source :
    Disjoint slotOneFourChart.source slotOneSevenChart.source := by
  rw [Set.disjoint_left]
  intro x h14 h17
  have ht14 : slotOneFourChart x ∈
      (baseEndAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ) := by
    rw [← slotOneFourChart_target]
    exact slotOneFourChart.map_source h14
  have ht17 : slotOneSevenChart x ∈
      (baseEndAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ) := by
    rw [← slotOneSevenChart_target]
    exact slotOneSevenChart.map_source h17
  have h1 := seamOneChart_comp_slotOneFourChart_symm ht14
  have h2 := seamOneChart_comp_slotOneSevenChart_symm ht17
  rw [slotOneFourChart.left_inv h14] at h1
  rw [slotOneSevenChart.left_inv h17] at h2
  have hbase : (slotOneFourChart x).2 = (slotOneSevenChart x).2 + 1 :=
    congrArg Prod.snd (h1.symm.trans h2)
  have hmem0 : (slotOneFourChart x).2 ∈ baseEndAnnulus 0 := ht14.2
  have hmem1 : (slotOneSevenChart x).2 + 1 ∈ baseEndAnnulus 1 := by
    simpa [baseEndAnnulus] using ht17.2
  exact Set.disjoint_left.mp disjoint_baseEndAnnulus_zero_one hmem0 (hbase ▸ hmem1)

/-- The standard torus slope `(a, b)` on the punctured-disc product `(baseEndAnnulus 0)²`. -/
def stationarySlotSlope (a b : ℤ) (u : Circle) (p : ℂ × ℂ) : ℂ × ℂ :=
  ((u : ℂ) ^ a * p.1, (u : ℂ) ^ b * p.2)

/-- Every torus slope preserves the standard punctured-disc slot target. -/
theorem stationarySlotSlope_mem (a b : ℤ) (u : Circle) {p : ℂ × ℂ}
    (hp : p ∈ (baseEndAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ)) :
    stationarySlotSlope a b u p ∈
      (baseEndAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ) := by
  simpa [stationarySlotSlope, baseEndAnnulus, norm_mul, norm_zpow,
    zpow_ne_zero _ u.coe_ne_zero] using hp

/-- Identity element fixes every slot coordinate under `stationarySlotSlope`. -/
@[simp]
theorem stationarySlotSlope_one (a b : ℤ) (p : ℂ × ℂ) :
    stationarySlotSlope a b 1 p = p := by
  simp [stationarySlotSlope]

/-- `stationarySlotSlope` defines a `Circle`-action for every integer slope `(a, b)`. -/
theorem stationarySlotSlope_mul (a b : ℤ) (u v : Circle) (p : ℂ × ℂ) :
    stationarySlotSlope a b (u * v) p =
      stationarySlotSlope a b u (stationarySlotSlope a b v p) := by
  simp only [stationarySlotSlope, Circle.coe_mul, mul_zpow]
  exact Prod.ext (by ring) (by ring)

/-- Composing two torus slopes at the same angle adds their slope vectors. -/
theorem stationarySlotSlope_add (a₁ b₁ a₂ b₂ : ℤ) (u : Circle) (p : ℂ × ℂ) :
    stationarySlotSlope a₁ b₁ u (stationarySlotSlope a₂ b₂ u p) =
      stationarySlotSlope (a₁ + a₂) (b₁ + b₂) u p := by
  simp only [stationarySlotSlope, zpow_add₀ u.coe_ne_zero]
  exact Prod.ext (by ring) (by ring)

/-- Arbitrary stationary slot slopes commute. -/
theorem stationarySlotSlope_comm (a₁ b₁ a₂ b₂ : ℤ) (u v : Circle) (p : ℂ × ℂ) :
    stationarySlotSlope a₁ b₁ u (stationarySlotSlope a₂ b₂ v p) =
      stationarySlotSlope a₂ b₂ v (stationarySlotSlope a₁ b₁ u p) := by
  simp only [stationarySlotSlope]
  exact Prod.ext (by ring) (by ring)

/-- Inverting the circle angle negates both slope exponents. -/
theorem stationarySlotSlope_inv (a b : ℤ) (u : Circle) (p : ℂ × ℂ) :
    stationarySlotSlope a b u⁻¹ p = stationarySlotSlope (-a) (-b) u p := by
  simp [stationarySlotSlope, zpow_neg]

/-- On the standard punctured-disc slot, the fiber meridian `(1, 0)` and base meridian `(0, 1)`
both act freely. -/
theorem stationarySlotSlope_free_coord {p : ℂ × ℂ}
    (hp : p ∈ (baseEndAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ)) (u : Circle) :
    (stationarySlotSlope 1 0 u p = p → u = 1) ∧
    (stationarySlotSlope 0 1 u p = p → u = 1) := by
  have hp1 : p.1 ≠ 0 := baseEndAnnulus_ne_center hp.1
  have hp2 : p.2 ≠ 0 := baseEndAnnulus_ne_center hp.2
  refine ⟨fun h ↦ Circle.coe_eq_one.mp ((mul_eq_right₀ hp1).mp ?_),
    fun h ↦ Circle.coe_eq_one.mp ((mul_eq_right₀ hp2).mp ?_)⟩
  · simpa [stationarySlotSlope] using congrArg Prod.fst h
  · simpa [stationarySlotSlope] using congrArg Prod.snd h

/-- Closed torus-slope loop pushed into `OSpace` through any `smallSlotChart`. -/
def smallSlotLoop (c d : ℂ)
    (hfix : ∀ w f, (f, w) ∈ smallSlotRegion c d → pw (-1) w f = f)
    (hfree : ∀ q ∈ smallSlotRegion c d, q.1 ∉ punctures ∧ q.2 ≠ 0 ∧ q.2 ≠ 1)
    (a b : ℤ) (p : ℂ × ℂ)
    (hp : p ∈ (baseEndAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ)) :
    Path ((smallSlotChart c d hfix).symm p) ((smallSlotChart c d hfix).symm p) where
  toFun t := (smallSlotChart c d hfix).symm (stationarySlotSlope a b (Circle.expLoop t) p)
  continuous_toFun := by
    have hc : Continuous (fun t : I ↦ stationarySlotSlope a b (Circle.expLoop t) p) := by
      have hcoe : Continuous (fun u : Circle ↦ (u : ℂ)) := continuous_subtypeVal
      exact ((hcoe.comp ((continuous_zpow a).comp Circle.expLoop.continuous)).mul
        continuous_const).prodMk
        ((hcoe.comp ((continuous_zpow b).comp Circle.expLoop.continuous)).mul continuous_const)
    exact (smallSlotChart c d hfix).continuousOn_invFun.comp_continuous hc fun t ↦ by
      rw [smallSlotChart_target c d hfix hfree]
      exact stationarySlotSlope_mem a b (Circle.expLoop t) hp
  source' := by simp [stationarySlotSlope]
  target' := by simp [stationarySlotSlope]

/-- The `1|4` slot loop in `OSpace` reads back its exact normalized coordinate winding numbers
in `seamOneChart` and `seamFourChart`. -/
theorem slotOneFourLoop_readout (a b : ℤ) {p : ℂ × ℂ}
    (hp : p ∈ (baseEndAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ)) (t : I) :
    let γ := smallSlotLoop 3 0 slotOneFour_fixed slotOneFour_free a b p hp
    seamOneChart (γ t) = ((seamSixExponentLoop a t : ℂ) * p.1 + 3,
        (seamSixExponentLoop b t : ℂ) * p.2) ∧
      seamFourChart (γ t) = ((seamSixExponentLoop a t : ℂ) * p.1 + 3,
        (seamSixExponentLoop b t : ℂ) * p.2) := by
  have hm := stationarySlotSlope_mem a b (Circle.expLoop t) hp
  have h1 := seamOneChart_comp_slotOneFourChart_symm hm
  have h4 := seamFourChart_comp_slotOneFourChart_symm hm
  exact ⟨by
      simpa [smallSlotLoop, slotOneFourChart, stationarySlotSlope, seamSixExponentLoop] using h1,
    by
      simpa [smallSlotLoop, slotOneFourChart, stationarySlotSlope, seamSixExponentLoop] using h4⟩

/-- The `1|7` slot loop in `OSpace` reads back its exact normalized coordinate winding numbers
in `seamOneChart`. -/
theorem slotOneSevenLoop_readout (a b : ℤ) {p : ℂ × ℂ}
    (hp : p ∈ (baseEndAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ)) (t : I) :
    let γ := smallSlotLoop 3 1 slotOneSeven_fixed slotOneSeven_free a b p hp
    seamOneChart (γ t) = ((seamSixExponentLoop a t : ℂ) * p.1 + 3,
        (seamSixExponentLoop b t : ℂ) * p.2 + 1) := by
  have hm := stationarySlotSlope_mem a b (Circle.expLoop t) hp
  have h1 := seamOneChart_comp_slotOneSevenChart_symm hm
  simpa [smallSlotLoop, slotOneSevenChart, stationarySlotSlope, seamSixExponentLoop] using h1

/-! ### Bundled Section 1 Package (`StationarySeamsAndSlotsPackage`) -/

/-- Bundled Section 1 package uniting `StationarySeams`, `BaseEndSeams`, `SlotCompatibility`,
and `StationarySlots`. -/
structure StationarySeamsAndSlotsPackage where
  /-- Stationary fiber collar chart of seam 1 around `y = 3`. -/
  seamOne : OpenPartialHomeomorph OSpace (ℂ × ℂ)
  /-- Stationary outer fiber collar chart of seam 2 around `z = ∞`. -/
  seamTwo : OpenPartialHomeomorph OSpace (ℂ × ℂ)
  /-- Stationary `B`-end collar chart of seam 4. -/
  seamFour : OpenPartialHomeomorph OSpace (ℂ × ℂ)
  /-- Stationary `C`-end collar chart of seam 5. -/
  seamFive : OpenPartialHomeomorph OSpace (ℂ × ℂ)
  /-- Vanishing-coordinate chart for slot `1|4`. -/
  slotOneFour : OpenPartialHomeomorph OSpace (ℂ × ℂ)
  /-- Vanishing-coordinate chart for slot `1|7`. -/
  slotOneSeven : OpenPartialHomeomorph OSpace (ℂ × ℂ)
  /-- Smoothness of all four stationary seam charts in both directions. -/
  seams_smooth :
    (ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamOne seamOne.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamOne.symm seamOne.target) ∧
    (ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamTwo seamTwo.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamTwo.symm seamTwo.target) ∧
    (ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamFour seamFour.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamFour.symm seamFour.target) ∧
    (ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamFive seamFive.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamFive.symm seamFive.target)
  /-- Smoothness of both stationary slot charts `1|4` and `1|7`. -/
  slots_smooth :
    (ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotOneFour slotOneFour.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotOneFour.symm slotOneFour.target) ∧
    (ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotOneSeven slotOneSeven.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotOneSeven.symm slotOneSeven.target)
  /-- Exact product targets of the four stationary seam charts. -/
  seams_targets :
    seamOne.target = (seamOneFiber : Set ℂ) ×ˢ {w : ℂ | w ≠ 0 ∧ w ≠ 1} ∧
    seamTwo.target = (seamTwoFiber : Set ℂ) ×ˢ {w : ℂ | w ≠ 0 ∧ w ≠ 1} ∧
    seamFour.target = {f : ℂ | f ∉ punctures ∧ 2 < ‖f‖} ×ˢ (baseEndAnnulus 0 : Set ℂ) ∧
    seamFive.target = {f : ℂ | f ∉ punctures ∧ 2 < ‖f - 2‖} ×ˢ (baseEndAnnulus 1 : Set ℂ)
  /-- Exact punctured-disc product targets of both stationary slots. -/
  slots_targets :
    slotOneFour.target = (baseEndAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ) ∧
    slotOneSeven.target = (baseEndAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ)
  /-- Source disjointness across fiber collars, base-end collars, and slots. -/
  source_disjointness :
    Disjoint seamOne.source seamTwo.source ∧
    Disjoint seamFour.source seamFive.source ∧
    Disjoint slotOneFour.source slotOneSeven.source
  /-- Exact cross-seam compatibility on slots `1|4`, `1|7`, `2|4`, and `2|5`. -/
  slot_compatibilities :
    (∀ p ∈ (baseEndAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ),
      slotOneFour.symm p = seamOne.symm ((slotTranslation 3 0).symm p) ∧
      slotOneFour.symm p = seamFour.symm ((slotTranslation 3 0).symm p) ∧
      slotOneSeven.symm p = seamOne.symm ((slotTranslation 3 1).symm p)) ∧
    (∀ p : ℂ × ℂ, p.1 ∈ seamTwoFiber → p.2 ∈ baseEndAnnulus 0 →
      seamFour.symm p = seamTwo.symm p) ∧
    (∀ p : ℂ × ℂ, p.1 ∈ seamTwoFiber → p.2 ∈ baseEndAnnulus 1 →
      seamFive.symm p = seamTwo.symm p)

/-- Canonical Section 1 package assembled from `StationarySeams`, `BaseEndSeams`,
`SlotCompatibility`, and `StationarySlots`. -/
def canonicalStationarySeamsAndSlotsPackage : StationarySeamsAndSlotsPackage where
  seamOne := seamOneChart
  seamTwo := seamTwoChart
  seamFour := seamFourChart
  seamFive := seamFiveChart
  slotOneFour := slotOneFourChart
  slotOneSeven := slotOneSevenChart
  seams_smooth := ⟨seamOneChart_smooth, seamTwoChart_smooth, seamFourChart_smooth,
    seamFiveChart_smooth⟩
  slots_smooth := ⟨slotOneFourChart_smooth, slotOneSevenChart_smooth⟩
  seams_targets := ⟨seamOneChart_target, seamTwoChart_target, seamFourChart_target,
    seamFiveChart_target⟩
  slots_targets := ⟨slotOneFourChart_target, slotOneSevenChart_target⟩
  source_disjointness := ⟨disjoint_seamOneChart_seamTwoChart_source,
    disjoint_seamFourChart_seamFiveChart_source, disjoint_slotOneFourChart_slotOneSevenChart_source⟩
  slot_compatibilities :=
    ⟨fun p hp ↦ ⟨slotOneFourChart_symm_eq_seamOne p hp,
        slotOneFourChart_symm_eq_seamFour p hp,
        slotOneSevenChart_symm_eq_seamOne p hp⟩,
      fun _ h2 h0 ↦ seamTwoChart_symm_eq_seamFourChart_symm h2 h0,
      fun _ h2 h1 ↦ seamTwoChart_symm_eq_seamFiveChart_symm h2 h1⟩

end StationarySeamsSlots

/-! ## Section 2: Seam 6 Half-Turn Collar, Exceptional Core, Sections & Node Slot Coordinates -/

section SeamSixAndNodes

/-! ### Slit-Root Algebra, Seam 6 Chart & Source Disjointness (`SeamSix`) -/

/-- The squared norm of the opposite-slit root `halfTurnRootB w` equals `‖w‖`. -/
theorem norm_halfTurnRootB_sq (w : ℂ) : ‖halfTurnRootB w‖ ^ 2 = ‖w‖ := by
  rw [← norm_pow, halfTurnRootB_sq]

/-- The squared norm of the principal square root `Complex.sqrt w` equals `‖w‖`. -/
theorem norm_halfTurnRoot_sq (w : ℂ) : ‖Complex.sqrt w‖ ^ 2 = ‖w‖ := by
  rw [← norm_pow, halfTurnRoot_sq]

/-- In the upper half-plane, `halfTurnRootB` agrees with `Complex.sqrt`. -/
theorem halfTurnRootB_upper {w : ℂ} (hw : 0 < w.im) : halfTurnRootB w = Complex.sqrt w := by
  rw [halfTurnRootB, halfTurnRoot_switch hw.ne', ite_eq_left hw]

/-- In the lower half-plane, `halfTurnRootB` is the negative of `Complex.sqrt`. -/
theorem halfTurnRootB_lower {w : ℂ} (hw : w.im < 0) : halfTurnRootB w = -Complex.sqrt w := by
  rw [halfTurnRootB, halfTurnRoot_switch hw.ne, ite_eq_right hw.not_gt]

/-- Every point of `seamSixSet` has base coordinate avoiding `{0, 1}` and scaled fiber norm
strictly below `3 / 4`. -/
theorem seamSixSet_bounds {q : ℂ × ℂ} (hq : q ∈ seamSixSet) :
    (q.2 ≠ 0 ∧ q.2 ≠ 1) ∧ ‖q.1‖ < 3 / 4 := by
  refine ⟨baseEndAnnulus_zero_avoids hq.1, ?_⟩
  have hw : ‖q.2‖ < 1 / 4 := by simpa [baseEndAnnulus] using hq.1.2
  have hsq : ‖q.1‖ ^ 2 < (3 / 4 : ℝ) ^ 2 := by
    calc
      ‖q.1‖ ^ 2 < (3 / 2 : ℝ) ^ 2 * ‖q.2‖ := hq.2.2
      _ < (3 / 2 : ℝ) ^ 2 * (1 / 4 : ℝ) := by
        exact mul_lt_mul_of_pos_left hw (by norm_num)
      _ = (3 / 4 : ℝ) ^ 2 := by norm_num
  exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3 / 4)).1 hsq

/-- Every point in `seamSixChart.source` lies in the open bundle image over `baseEndAnnulus 0`. -/
theorem seamSixChart_source_base {x : OSpace} (hx : x ∈ seamSixChart.source) :
    ∃ b : BundleSpace, x = bundleOpenInclusion b ∧ BundleSpace.proj b ∈ baseEndAnnulus 0 := by
  have ht : seamSixChart x ∈ seamSixSet := seamSixChart_target_eq ▸ seamSixChart.map_source hx
  refine ⟨seamSixBundleChart.symm (seamSixChart x), (seamSixChart.left_inv hx).symm, ?_⟩
  rw [seamSixBundleChart_symm_proj ht]
  exact ht.1

/-- `seamSixChart` (inner rotating `B`-end) and `seamFiveChart` (stationary `C`-end) have
disjoint sources in `OSpace`. -/
theorem disjoint_seamSixChart_seamFiveChart_source :
    Disjoint seamSixChart.source seamFiveChart.source := by
  rw [Set.disjoint_left]
  intro x h6 h5
  obtain ⟨b6, hb6, hp6⟩ := seamSixChart_source_base h6
  obtain ⟨b5, hb5, hp5⟩ := seamFiveChart_source_base h5
  have hbeq : b6 = b5 := bundleOpenInclusion_injective (hb6.symm.trans hb5)
  exact Set.disjoint_left.mp disjoint_baseEndAnnulus_zero_one hp6 (hbeq ▸ hp5)

/-- `seamSixChart` (inner rotating `B`-end disk `‖f‖ < 3/2`) and `seamFourChart` (outer
stationary `B`-end region `2 < ‖f‖`) have disjoint sources in `OSpace`. -/
theorem disjoint_seamSixChart_seamFourChart_source :
    Disjoint seamSixChart.source seamFourChart.source := by
  rw [Set.disjoint_left]
  intro x h6 h4
  have ht6 : seamSixChart x ∈ seamSixSet := seamSixChart_target_eq ▸ seamSixChart.map_source h6
  have ht4 : seamFourChart x ∈ seamFourChart.target := seamFourChart.map_source h4
  rw [seamFourChart_target] at ht4
  set q := seamSixChart x
  set p := seamFourChart x
  have hEq : seamSixBundleChart.symm q =
      (stationaryRegionChart seamFourRegion seamFourRegion_fixed).symm p :=
    bundleOpenInclusion_injective
      ((seamSixChart.left_inv h6).trans (seamFourChart.left_inv h4).symm)
  have hbase : q.2 = p.2 := by
    have hproj6 := seamSixBundleChart_symm_proj ht6
    have hproj4 := stationaryRegionChart_symm_proj seamFourRegion seamFourRegion_fixed
      (by rw [← stationaryRegionOSpaceChart_target]; exact seamFourChart.map_source h4)
    rw [← hproj6, hEq, hproj4]
  rcases (Set.ext_iff.mp baseA_union_baseB p.2).2 (baseEndAnnulus_zero_avoids ht4.2) with hA | hB
  · have hqA : q ∈ seamSixBlockAChart.target :=
      (seamSixBlockAChart_target q).2 ⟨ht6, hbase.symm ▸ hA⟩
    have hL : seamSixBundleChart.symm q = OpenGlue.inl bundleGlue (seamSixBlockAChart.symm q) :=
      OpenGlue.partialHomeomorph_symm_left _ _ seamSix_agree seamSix_inj hqA
    have hR : (stationaryRegionChart seamFourRegion seamFourRegion_fixed).symm p =
        OpenGlue.inl bundleGlue ⟨p, ht4.1.1, hA⟩ :=
      stationaryRegionChart_symm_of_mem_baseA seamFourRegion seamFourRegion_fixed p
        ht4.1.1 hA ⟨ht4.1.2, ht4.2⟩
    have hblk : seamSixBlockAChart.symm q = ⟨p, ht4.1.1, hA⟩ :=
      OpenGlue.inl_injective (hL.symm.trans (hEq.trans hR))
    have hsrc : (⟨p, ht4.1.1, hA⟩ : blockA) ∈ seamSixBlockAChart.source :=
      hblk ▸ seamSixBlockAChart.map_target hqA
    have hlt : ‖p.1‖ < 3 / 2 := ((seamSixBlockAChart_source _).1 hsrc).1
    linarith [ht4.1.2]
  · have hqB : q ∈ seamSixBlockBChart.target :=
      (seamSixBlockBChart_target q).2 ⟨ht6, hbase.symm ▸ hB⟩
    have hL : seamSixBundleChart.symm q = OpenGlue.inr bundleGlue (seamSixBlockBChart.symm q) :=
      OpenGlue.partialHomeomorph_symm_right _ _ seamSix_agree seamSix_inj hqB
    have hR : (stationaryRegionChart seamFourRegion seamFourRegion_fixed).symm p =
        OpenGlue.inr bundleGlue ⟨p, ht4.1.1, hB⟩ :=
      stationaryRegionChart_symm_of_mem_baseB seamFourRegion seamFourRegion_fixed p
        ht4.1.1 hB ⟨ht4.1.2, ht4.2⟩
    have hblk : seamSixBlockBChart.symm q = ⟨p, ht4.1.1, hB⟩ :=
      OpenGlue.inr_injective (hL.symm.trans (hEq.trans hR))
    have hsrc : (⟨p, ht4.1.1, hB⟩ : blockB) ∈ seamSixBlockBChart.source :=
      hblk ▸ seamSixBlockBChart.map_target hqB
    have hlt : ‖p.1‖ < 3 / 2 := ((seamSixBlockBChart_source _).1 hsrc).1
    linarith [ht4.1.2]

/-! ### Seam 6 Torus Slopes, Orbit Classification & Exceptional Core (`SeamSixSections`) -/

/-- Identity element fixes every coordinate under `seamSixSlope`. -/
@[simp]
theorem seamSixSlope_one (a b : ℤ) (q : ℂ × ℂ) : seamSixSlope a b 1 q = q := by
  simp [seamSixSlope]

/-- `seamSixSlope` is a `Circle`-action for every integer slope `(a, b)`. -/
theorem seamSixSlope_mul (a b : ℤ) (u v : Circle) (q : ℂ × ℂ) :
    seamSixSlope a b (u * v) q = seamSixSlope a b u (seamSixSlope a b v q) := by
  simp only [seamSixSlope, Circle.coe_mul, mul_zpow]
  exact Prod.ext (by ring) (by ring)

/-- Composing two `seamSixSlope` actions at the same angle adds their slope vectors. -/
theorem seamSixSlope_add (a₁ b₁ a₂ b₂ : ℤ) (u : Circle) (q : ℂ × ℂ) :
    seamSixSlope a₁ b₁ u (seamSixSlope a₂ b₂ u q) =
      seamSixSlope (a₁ + a₂) (b₁ + b₂) u q := by
  simp only [seamSixSlope, zpow_add₀ u.coe_ne_zero]
  exact Prod.ext (by ring) (by ring)

/-- Arbitrary `seamSixSlope` torus actions commute. -/
theorem seamSixSlope_comm (a₁ b₁ a₂ b₂ : ℤ) (u v : Circle) (q : ℂ × ℂ) :
    seamSixSlope a₁ b₁ u (seamSixSlope a₂ b₂ v q) =
      seamSixSlope a₂ b₂ v (seamSixSlope a₁ b₁ u q) := by
  simp only [seamSixSlope]
  exact Prod.ext (by ring) (by ring)

/-- Inverting the circle parameter negates both slope exponents in `seamSixSlope`. -/
theorem seamSixSlope_inv (a b : ℤ) (u : Circle) (q : ℂ × ℂ) :
    seamSixSlope a b u⁻¹ q = seamSixSlope (-a) (-b) u q := by
  simp [seamSixSlope, zpow_neg]

/-- `seamSixSlopePoint` inherits the full `Circle`-action and additive slope algebra on
`seamSixCoreBlock`. -/
theorem seamSixSlopePoint_algebra (a₁ b₁ a₂ b₂ : ℤ) (u v : Circle) (q : seamSixCoreBlock) :
    seamSixSlopePoint a₁ b₁ 1 q = q ∧
    seamSixSlopePoint a₁ b₁ (u * v) q =
      seamSixSlopePoint a₁ b₁ u (seamSixSlopePoint a₁ b₁ v q) ∧
    seamSixSlopePoint a₁ b₁ u (seamSixSlopePoint a₂ b₂ u q) =
      seamSixSlopePoint (a₁ + a₂) (b₁ + b₂) u q :=
  ⟨Subtype.ext (seamSixSlope_one a₁ b₁ q),
    Subtype.ext (seamSixSlope_mul a₁ b₁ u v q),
    Subtype.ext (seamSixSlope_add a₁ b₁ a₂ b₂ u q)⟩

/-- General orbit-projection winding law for `seamSixSlope`: slope `(a, b)` winds with
degree `2a - b` around the seam 6 orbit cone point. -/
theorem seamSixOrbit_slope (a b : ℤ) (u : Circle) (q : ℂ × ℂ) :
    seamSixOrbit (seamSixSlope a b u q) = (u : ℂ) ^ (2 * a - b) * seamSixOrbit q := by
  have hsq : ((u : ℂ) ^ a) ^ 2 = (u : ℂ) ^ (2 * a) := by
    rw [mul_comm (2 : ℤ) a, zpow_mul, zpow_ofNat]
  simp only [seamSixOrbit, seamSixSlope, mul_pow, hsq, zpow_sub₀ u.coe_ne_zero,
    div_eq_mul_inv, mul_inv]
  ring

/-- Complete seam 6 orbit-degree table: regular fiber `(1, 2)` has degree `0`, section 10
`(1, 1)` has degree `1`, meridian `(1, 0)` has degree `2`, and base turn `(0, 1)` has
degree `-1`. -/
theorem seamSix_orbit_degree_table :
    Circle.degree (seamSixExponentLoop (2 * 1 - 2)) = 0 ∧
    Circle.degree (seamSixExponentLoop (2 * 1 - 1)) = 1 ∧
    Circle.degree (seamSixExponentLoop (2 * 1 - 0)) = 2 ∧
    Circle.degree (seamSixExponentLoop (2 * 0 - 1)) = -1 :=
  ⟨degree_seamSixExponentLoop (2 * 1 - 2), degree_seamSixExponentLoop (2 * 1 - 1),
    degree_seamSixExponentLoop (2 * 1 - 0), degree_seamSixExponentLoop (2 * 0 - 1)⟩

/-- The half-period `-1 ∈ Circle` acts on `seamSixSet` as the deck involution `(z, w) ↦ (-z, w)`,
fixing the exceptional core `z = 0`. -/
theorem seamSixRotate_neg_one (q : ℂ × ℂ) :
    seamSixRotate (-1 : Circle) q = (-q.1, q.2) := by
  simp [seamSixRotate, seamSixSlope]

/-- Away from the exceptional core `q.1 = 0`, `seamSixRotate` acts freely on all of `ℂ × ℂ`. -/
theorem seamSixRotate_free {q : ℂ × ℂ} (hq : q.1 ≠ 0) (u : Circle)
    (h : seamSixRotate u q = q) : u = 1 :=
  Circle.coe_eq_one.mp ((mul_eq_right₀ hq).mp (by
    simpa [seamSixRotate, seamSixSlope] using congrArg Prod.fst h))

/-- `seamSixRotate` preserves both the base radius `‖q.2‖` and the orbit coordinate
`seamSixOrbit q`. -/
theorem seamSixRotate_invariants (u : Circle) (q : ℂ × ℂ) :
    ‖(seamSixRotate u q).2‖ = ‖q.2‖ ∧ seamSixOrbit (seamSixRotate u q) = seamSixOrbit q :=
  ⟨by simp [seamSixRotate, seamSixSlope, norm_pow], seamSixOrbit_regular u q⟩

/-- Exact orbit-equivalence criterion on `seamSixSet`: two points lie in the same
`seamSixRotate`-orbit if and only if they have the same base radius and the same orbit value. -/
theorem seamSixRotate_orbit_iff {p q : ℂ × ℂ} (hp : p ∈ seamSixSet) (hq : q ∈ seamSixSet) :
    (∃ u : Circle, seamSixRotate u q = p) ↔
      ‖p.2‖ = ‖q.2‖ ∧ seamSixOrbit p = seamSixOrbit q := by
  constructor
  · rintro ⟨u, rfl⟩
    exact seamSixRotate_invariants u q
  · rintro ⟨hr, hz⟩
    have hp2 : p.2 ≠ 0 := (baseEndAnnulus_zero_avoids hp.1).1
    have hq2 : q.2 ≠ 0 := (baseEndAnnulus_zero_avoids hq.1).1
    have hq2pos : 0 < ‖q.2‖ := norm_pos_iff.mpr hq2
    by_cases hq1 : q.1 = 0
    · have hp1 : p.1 = 0 := by
        simp only [seamSixOrbit, hq1, zero_pow two_ne_zero, zero_div, div_eq_zero_iff,
          pow_eq_zero_iff two_ne_zero, hp2, or_false] at hz
        exact hz
      let a := Complex.sqrt (p.2 / q.2)
      have ha : a ^ 2 = p.2 / q.2 := Complex.sq_sqrt _
      have hn : ‖a‖ = 1 := by
        have hsq : ‖a‖ ^ 2 = 1 := by
          simpa only [norm_pow, norm_div, hr, div_self hq2pos.ne'] using congrArg norm ha
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hsq.trans (one_pow 2).symm)
      let u : Circle := ⟨a, mem_sphere_zero_iff_norm.2 hn⟩
      refine ⟨u, Prod.ext (by simp [seamSixRotate, seamSixSlope, hq1, hp1]) ?_⟩
      change a ^ (2 : ℤ) * q.2 = p.2
      rw [zpow_ofNat, ha]
      exact div_mul_cancel₀ _ hq2
    · have hp1 : p.1 ≠ 0 := by
        intro h
        simp only [seamSixOrbit, h, zero_pow two_ne_zero, zero_div] at hz
        exact (div_ne_zero (pow_ne_zero 2 hq1) hq2) hz.symm
      have hn : ‖p.1‖ = ‖q.1‖ := by
        have hh := congrArg norm hz
        simp only [seamSixOrbit, norm_div, norm_pow, hr] at hh
        have hsq : ‖p.1‖ ^ 2 = ‖q.1‖ ^ 2 := by
          rwa [div_left_inj₀ hq2pos.ne'] at hh
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      let u : Circle := ⟨p.1 / q.1, mem_sphere_zero_iff_norm.2 (by simp [hn, hq1])⟩
      refine ⟨u, Prod.ext ?_ ?_⟩
      · simpa [seamSixRotate, seamSixSlope, u] using div_mul_cancel₀ p.1 hq1
      · change (p.1 / q.1) ^ (2 : ℤ) * q.2 = p.2
        rw [zpow_ofNat, div_pow]
        have hcross : p.1 ^ 2 * q.2 = q.1 ^ 2 * p.2 := by
          have := (div_eq_div_iff hp2 hq2).mp hz
          exact this
        rw [div_mul_eq_mul_div, hcross, mul_div_cancel_left₀ _ (pow_ne_zero 2 hq1)]

/-- Every allowed base radius `r ∈ (0, 1/4)` and orbit value `z` with `‖z‖ < 9/4` and `z ≠ 1`
is realized in `seamSixSet`. -/
theorem seamSixSet_orbit_surjective {r : ℝ} {z : ℂ} (hr : 0 < r ∧ r < 1 / 4)
    (hz : ‖z‖ < (3 / 2 : ℝ) ^ 2 ∧ z ≠ 1) :
    ∃ q ∈ seamSixSet, ‖q.2‖ = r ∧ seamSixOrbit q = z := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  let q : ℂ × ℂ := (Complex.sqrt (z * r), (r : ℂ))
  have hsq : q.1 ^ 2 = z * r := Complex.sq_sqrt _
  have hnorm_r : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  have horb : seamSixOrbit q = z := by
    simp only [seamSixOrbit, hsq]
    exact mul_div_cancel_right₀ z hrC
  refine ⟨q, ?_, hnorm_r, horb⟩
  refine ⟨?_, ?_, ?_⟩
  · change 0 < ‖(r : ℂ) - 0‖ ∧ ‖(r : ℂ) - 0‖ < 1 / 4
    rw [sub_zero, hnorm_r]
    exact hr
  · intro h
    exact hz.2 (mul_right_cancel₀ hrC (hsq.symm.trans (by simpa using h)))
  · have hqn : ‖q.1‖ ^ 2 = ‖z‖ * r := by
      simpa only [norm_pow, norm_mul, hnorm_r] using congrArg norm hsq
    rw [hqn, hnorm_r]
    exact mul_lt_mul_of_pos_right hz.1 hr.1

/-- Every base radius `r ∈ (0, 1/4)` and inner orbit value `‖z‖ < 1/4` is realized inside
`seamSixCoreBlock`. -/
theorem seamSixCoreBlock_orbit_surjective {r : ℝ} {z : ℂ} (hr : 0 < r ∧ r < 1 / 4)
    (hz : ‖z‖ < 1 / 4) :
    ∃ q : seamSixCoreBlock, ‖(q : ℂ × ℂ).2‖ = r ∧ seamSixOrbit q = z := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  let q : ℂ × ℂ := (Complex.sqrt (z * r), (r : ℂ))
  have hsq : q.1 ^ 2 = z * r := Complex.sq_sqrt _
  have hnorm_r : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  have hmem : q ∈ seamSixCoreBlock := by
    refine ⟨?_, ?_⟩
    · change 0 < ‖(r : ℂ) - 0‖ ∧ ‖(r : ℂ) - 0‖ < 1 / 4
      rw [sub_zero, hnorm_r]
      exact hr
    · have hqn : ‖q.1‖ ^ 2 = ‖z‖ * r := by
        simpa only [norm_pow, norm_mul, hnorm_r] using congrArg norm hsq
      rw [hqn, hnorm_r]
      exact mul_lt_mul_of_pos_right hz hr.1
  exact ⟨⟨q, hmem⟩, hnorm_r, by simp only [seamSixOrbit, hsq]; exact mul_div_cancel_right₀ z hrC⟩

/-- Closed torus-slope loop in `OSpace` inside the seam 6 exceptional-core neighborhood. -/
def seamSixSlopeLoopInO (a b : ℤ) (q : seamSixCoreBlock) :
    Path (seamSixCoreInO q) (seamSixCoreInO q) :=
  (seamSixSlopeLoop a b q).map contMDiff_seamSixCoreInO.continuous

/-- Along `seamSixSlopeLoopInO a b q`, the seam 6 orbit coordinate winds by `2a - b`. -/
theorem seamSixSlopeLoopInO_orbit (a b : ℤ) (q : seamSixCoreBlock) (t : I) :
    seamSixOrbit (seamSixChart (seamSixSlopeLoopInO a b q t)) =
      (seamSixExponentLoop (2 * a - b) t : ℂ) * seamSixOrbit q := by
  have hr : seamSixChart (seamSixCoreInO (seamSixSlopeLoop a b q t)) =
      (seamSixSlopeLoop a b q t : ℂ × ℂ) :=
    seamSixChart.right_inv (seamSixCore_mem_target _)
  change seamSixOrbit (seamSixChart (seamSixCoreInO (seamSixSlopeLoop a b q t))) = _
  rw [hr]
  simpa [seamSixSlopeLoop, seamSixSlopePoint, seamSixExponentLoop] using
    seamSixOrbit_slope a b (Circle.expLoop t) q

/-- The explicit seam 6 meridian disk pushed into `OSpace`. -/
def seamSixMeridianDiskInO (q : seamSixCoreBlock) :
    C(Metric.closedBall (0 : ℂ) 1, OSpace) :=
  ⟨fun z ↦ seamSixCoreInO (seamSixMeridianDisk q z),
    contMDiff_seamSixCoreInO.continuous.comp (seamSixMeridianDisk q).continuous⟩

/-- The center `z = 0` of `seamSixMeridianDiskInO q` lies on the exceptional core, and its
boundary is the meridian slope `(1, 0)`. -/
theorem seamSixMeridianDiskInO_center_and_boundary (q : seamSixCoreBlock) (u : Circle) :
    seamSixMeridianDiskInO q ⟨0, by simp [Metric.mem_closedBall]⟩ =
      seamSixCoreInO (seamSixCorePoint (q : ℂ × ℂ).2 q.property.1) ∧
    seamSixMeridianDiskInO q ⟨(u : ℂ), by simp [Metric.mem_closedBall, dist_zero_right]⟩ =
      seamSixCoreInO (seamSixSlopePoint 1 0 u q) :=
  ⟨congrArg seamSixCoreInO (Subtype.ext (by simp [seamSixMeridianDisk, seamSixCorePoint])),
    congrArg seamSixCoreInO (seamSixMeridianDisk_boundary q u)⟩

/-! ### Node Annuli, Frame Groupoid & Cross-Leaf Bridge (`NodeSlotCoordinates`) -/

/-- The zero angular shift produces the identity node frame. -/
@[simp]
theorem nodeFrame_zero (c : ℂ) (p : ℂ × ℂ) : nodeFrame c (fun _ ↦ 0) p = p := by
  simp [nodeFrame, twist]

/-- Node frames preserve the base coordinate `p.2`. -/
@[simp]
theorem nodeFrame_snd (c : ℂ) (angle : ℂ → ℝ) (p : ℂ × ℂ) :
    (nodeFrame c angle p).2 = p.2 := rfl

/-- Composing two node frames about the same center adds their angle functions. -/
theorem nodeFrame_comp (c : ℂ) (θ₁ θ₂ : ℂ → ℝ) (p : ℂ × ℂ) :
    nodeFrame c θ₁ (nodeFrame c θ₂ p) = nodeFrame c (fun w ↦ θ₁ w + θ₂ w) p := by
  refine Prod.ext ?_ rfl
  change twist c (θ₁ p.2) twistProfile (twist c (θ₂ p.2) twistProfile p.1) =
    twist c (θ₁ p.2 + θ₂ p.2) twistProfile p.1
  nth_rw 1 [twist]
  rw [normSq_twist_sub, twist_sub, mul_assoc, ← Complex.exp_add]
  nth_rw 1 [twist]
  push_cast
  ring_nf

/-- Negating the angle function inverts `nodeFrame c angle`. -/
theorem nodeFrame_neg_left (c : ℂ) (angle : ℂ → ℝ) (p : ℂ × ℂ) :
    nodeFrame c (fun w ↦ -angle w) (nodeFrame c angle p) = p := by
  rw [nodeFrame_comp]
  simp

/-- Right-inversion for `nodeFrame c angle`. -/
theorem nodeFrame_neg_right (c : ℂ) (angle : ℂ → ℝ) (p : ℂ × ℂ) :
    nodeFrame c angle (nodeFrame c (fun w ↦ -angle w) p) = p := by
  rw [nodeFrame_comp]
  simp

/-- The `B`-node annulus `nodeAnnulus 0` (`5/4 < ‖f‖ < 9/4`) avoids all three fiber
punctures `{-1, 1, 3}`. -/
theorem nodeAnnulus_zero_notMem_punctures {f : ℂ} (hf : f ∈ nodeAnnulus 0) : f ∉ punctures := by
  rintro (rfl | rfl | rfl) <;> norm_num [nodeAnnulus] at hf

/-- The `C`-node annulus `nodeAnnulus 2` (`5/4 < ‖f - 2‖ < 9/4`) avoids all three fiber
punctures `{-1, 1, 3}`. -/
theorem nodeAnnulus_two_notMem_punctures {f : ℂ} (hf : f ∈ nodeAnnulus 2) : f ∉ punctures := by
  rintro (rfl | rfl | rfl) <;> norm_num [nodeAnnulus] at hf

/-- The inner `B`-node sub-annulus (`5/4 < ‖f‖ < 3/2`) over `baseEndAnnulus 0` lies inside
`seamSixRegion`. -/
theorem nodeAnnulus_zero_inner_mem_seamSixRegion {p : ℂ × ℂ}
    (hf : 5 / 4 < ‖p.1‖ ∧ ‖p.1‖ < 3 / 2) (hw : p.2 ∈ baseEndAnnulus 0) :
    p.1 ∈ nodeAnnulus 0 ∧ p ∈ seamSixRegion :=
  ⟨⟨by simpa using hf.1, by simpa using lt_trans hf.2 (by norm_num : (3 / 2 : ℝ) < 9 / 4)⟩,
    ⟨hf.2, hw⟩⟩

/-- The outer `B`-node sub-annulus (`2 < ‖f‖ < 9/4`) over `baseEndAnnulus 0` lies inside
`seamFourRegion`, where `nodeFrame 0` is identically the identity. -/
theorem nodeAnnulus_zero_outer_eq_seamFour {p : ℂ × ℂ} (angle : ℂ → ℝ)
    (hf : 2 < ‖p.1‖ ∧ ‖p.1‖ < 9 / 4) (hw : p.2 ∈ baseEndAnnulus 0) :
    p.1 ∈ nodeAnnulus 0 ∧ p ∈ seamFourRegion ∧ nodeFrame 0 angle p = p :=
  ⟨⟨by simpa using lt_trans (by norm_num : (5 / 4 : ℝ) < 2) hf.1, by simpa using hf.2⟩,
    ⟨hf.1, hw⟩, nodeFrame_outer angle (by simpa using hf.1.le)⟩

/-- The inner `C`-node sub-annulus (`5/4 < ‖f - 2‖ < 3/2`) over `baseEndAnnulus 1` lies inside
`seamSevenRegion`. -/
theorem nodeAnnulus_two_inner_mem_seamSevenRegion {p : ℂ × ℂ}
    (hf : 5 / 4 < ‖p.1 - 2‖ ∧ ‖p.1 - 2‖ < 3 / 2) (hw : p.2 ∈ baseEndAnnulus 1) :
    p.1 ∈ nodeAnnulus 2 ∧ p ∈ seamSevenRegion :=
  ⟨⟨hf.1, lt_trans hf.2 (by norm_num : (3 / 2 : ℝ) < 9 / 4)⟩, ⟨hf.2, hw⟩⟩

/-- The outer `C`-node sub-annulus (`2 < ‖f - 2‖ < 9/4`) over `baseEndAnnulus 1` lies inside
`seamFiveRegion`, where `nodeFrame 2` is identically the identity. -/
theorem nodeAnnulus_two_outer_eq_seamFive {p : ℂ × ℂ} (angle : ℂ → ℝ)
    (hf : 2 < ‖p.1 - 2‖ ∧ ‖p.1 - 2‖ < 9 / 4) (hw : p.2 ∈ baseEndAnnulus 1) :
    p.1 ∈ nodeAnnulus 2 ∧ p ∈ seamFiveRegion ∧ nodeFrame 2 angle p = p :=
  ⟨⟨lt_trans (by norm_num : (5 / 4 : ℝ) < 2) hf.1, hf.2⟩,
    ⟨hf.1, hw⟩, nodeFrame_outer angle hf.1.le⟩

/-- **Cross-Leaf Bridge (`NodeSlotCoordinates` ↔ `SeamSix` & `SeamSixSections`)**:
On the inner `B`-node annulus, `nodeOuterCoordinate 0 0 2` applied to the principal `B`-node
frame equals `‖w‖ / seamSixOrbit (f * √w, w)`. -/
theorem nodeOuterCoordinate_B_innerA_eq_seamSixOrbit {p : ℂ × ℂ}
    (hw : p.2 ≠ 0) (hf : ‖p.1‖ ≤ 3 / 2) :
    nodeOuterCoordinate 0 0 2 (nodeFrame 0 (fun w ↦ Complex.arg w / 2) p) =
      (‖p.2‖ : ℂ) / seamSixOrbit (p.1 * Complex.sqrt p.2, p.2) := by
  have hB := nodeFrameB_innerA hw hf
  have hsq : ((Real.sqrt ‖p.2‖ : ℂ) * (nodeFrame 0 (fun w ↦ Complex.arg w / 2) p).1) ^ 2 =
      (p.1 * Complex.sqrt p.2) ^ 2 := congrArg (· ^ 2) hB
  rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg p.2)] at hsq
  have hnr : (‖p.2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hw).ne'
  have h1 : (nodeFrame 0 (fun w ↦ Complex.arg w / 2) p).1 ^ 2 =
      (p.1 * Complex.sqrt p.2) ^ 2 / (‖p.2‖ : ℂ) :=
    eq_div_of_mul_eq hnr (by simpa [mul_comm] using hsq)
  simp only [nodeOuterCoordinate, seamSixOrbit, sub_zero, nodeFrame_snd, h1]
  rw [div_div_eq_mul_div, div_div_eq_mul_div, mul_comm p.2 (‖p.2‖ : ℂ)]

/-- **Cross-Leaf Bridge (`NodeSlotCoordinates` ↔ `SeamSix` & `SeamSixSections`, second slit)**:
On the inner `B`-node annulus in the second slit, `nodeOuterCoordinate 0 0 2` applied to the
opposite `B`-node frame equals `‖w‖ / seamSixOrbit (f * halfTurnRootB w, w)`. -/
theorem nodeOuterCoordinate_B_innerB_eq_seamSixOrbit {p : ℂ × ℂ}
    (hw : p.2 ≠ 0) (hf : ‖p.1‖ ≤ 3 / 2) :
    nodeOuterCoordinate 0 0 2 (nodeFrame 0 (fun w ↦ oppositeNodeArg w / 2) p) =
      (‖p.2‖ : ℂ) / seamSixOrbit (p.1 * halfTurnRootB p.2, p.2) := by
  have hB := nodeFrameB_innerB hw hf
  have hsq : ((Real.sqrt ‖p.2‖ : ℂ) * (nodeFrame 0 (fun w ↦ oppositeNodeArg w / 2) p).1) ^ 2 =
      (p.1 * halfTurnRootB p.2) ^ 2 := congrArg (· ^ 2) hB
  rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg p.2)] at hsq
  have hnr : (‖p.2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hw).ne'
  have h1 : (nodeFrame 0 (fun w ↦ oppositeNodeArg w / 2) p).1 ^ 2 =
      (p.1 * halfTurnRootB p.2) ^ 2 / (‖p.2‖ : ℂ) :=
    eq_div_of_mul_eq hnr (by simpa [mul_comm] using hsq)
  simp only [nodeOuterCoordinate, seamSixOrbit, sub_zero, nodeFrame_snd, h1]
  rw [div_div_eq_mul_div, div_div_eq_mul_div, mul_comm p.2 (‖p.2‖ : ℂ)]

/-- Outer-leg winding kernels at the `B`-node (`turns = 2`, regular fiber slope `(a, d) = (2, 1)`)
and the `C`-node (`turns = 1`, regular fiber slope `(a, d) = (1, 1)`). -/
theorem nodeOuterCoordinate_BC_kernels (u : Circle) (p : ℂ × ℂ) :
    nodeOuterCoordinate 0 0 2
        (0 + (u : ℂ) ^ (1 : ℤ) * (p.1 - 0), 0 + (u : ℂ) ^ (2 : ℤ) * (p.2 - 0)) =
      nodeOuterCoordinate 0 0 2 p ∧
    nodeOuterCoordinate 2 1 1
        (2 + (u : ℂ) ^ (1 : ℤ) * (p.1 - 2), 1 + (u : ℂ) ^ (1 : ℤ) * (p.2 - 1)) =
      nodeOuterCoordinate 2 1 1 p := by
  refine ⟨?_, ?_⟩
  · simpa using nodeOuterCoordinate_slope 0 0 2 2 1 u p
  · simpa using nodeOuterCoordinate_slope 2 1 1 1 1 u p

/-- Degree-1 outer-leg sections at both the `B`-node and the `C`-node (`(a, d) = (1, 0)`). -/
theorem nodeOuterCoordinate_BC_sections (u : Circle) (p : ℂ × ℂ) :
    nodeOuterCoordinate 0 0 2
        (0 + (u : ℂ) ^ (0 : ℤ) * (p.1 - 0), 0 + (u : ℂ) ^ (1 : ℤ) * (p.2 - 0)) =
      (u : ℂ) * nodeOuterCoordinate 0 0 2 p ∧
    nodeOuterCoordinate 2 1 1
        (2 + (u : ℂ) ^ (0 : ℤ) * (p.1 - 2), 1 + (u : ℂ) ^ (1 : ℤ) * (p.2 - 1)) =
      (u : ℂ) * nodeOuterCoordinate 2 1 1 p := by
  refine ⟨?_, ?_⟩
  · simpa using nodeOuterCoordinate_slope 0 0 2 1 0 u p
  · simpa using nodeOuterCoordinate_slope 2 1 1 1 0 u p

/-! ### Bundled Section 2 Package (`SeamSixAndNodesPackage`) -/

/-- Bundled Section 2 package uniting `SeamSix`, `SeamSixSections`, and `NodeSlotCoordinates`. -/
structure SeamSixAndNodesPackage where
  /-- The seam 6 half-turn collar chart in `OSpace`. -/
  seamSix : OpenPartialHomeomorph OSpace (ℂ × ℂ)
  /-- Smoothness of `seamSix` in both directions. -/
  seamSix_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamSix seamSix.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamSix.symm seamSix.target
  /-- Exact target `seamSixSet` of the half-turn collar. -/
  seamSix_target : seamSix.target = seamSixSet
  /-- Source disjointness from the stationary `B`-end and `C`-end collars. -/
  seamSix_disjoint :
    Disjoint seamSix.source seamFourChart.source ∧
    Disjoint seamSix.source seamFiveChart.source
  /-- Order-2 stabilizer of every exceptional core point in `OSpace`. -/
  exceptional_stabilizer :
    ∀ (u : Circle) (w : ℂ) (hw : w ∈ baseEndAnnulus 0),
      seamSixCoreInO (seamSixCoreRotate u (seamSixCorePoint w hw)) =
        seamSixCoreInO (seamSixCorePoint w hw) ↔ (u : ℂ) = 1 ∨ (u : ℂ) = -1
  /-- Geometric section relation `2x₁₀ = x₆ + meridian` and meridian disk boundary. -/
  section_ten_and_disk :
    (∀ (u : Circle) (q : seamSixCoreBlock),
      seamSixSlopePoint 1 1 u (seamSixSlopePoint 1 1 u q) =
        seamSixSlopePoint 1 0 u (seamSixCoreRotate u q)) ∧
    (∀ (q : seamSixCoreBlock) (u : Circle),
      seamSixMeridianDisk q ⟨(u : ℂ), by simp [Metric.mem_closedBall, dist_zero_right]⟩ =
        seamSixSlopePoint 1 0 u q)
  /-- Exact orbit-quotient equivalence on `seamSixSet`. -/
  orbit_equivalence :
    ∀ {p q : ℂ × ℂ}, p ∈ seamSixSet → q ∈ seamSixSet →
      ((∃ u : Circle, seamSixRotate u q = p) ↔
        ‖p.2‖ = ‖q.2‖ ∧ seamSixOrbit p = seamSixOrbit q)
  /-- Orbit-projection `Circle.degree` table (`0, 1, 2, -1`). -/
  orbit_degrees :
    Circle.degree (seamSixExponentLoop (2 * 1 - 2)) = 0 ∧
    Circle.degree (seamSixExponentLoop (2 * 1 - 1)) = 1 ∧
    Circle.degree (seamSixExponentLoop (2 * 1 - 0)) = 2 ∧
    Circle.degree (seamSixExponentLoop (2 * 0 - 1)) = -1
  /-- `B`- and `C`-node frame absorption of the bundle slit transition. -/
  node_absorption :
    (∀ {f w : ℂ}, w ∈ baseEndAnnulus 0 → w.im ≠ 0 →
      nodeFrame 0 (fun z ↦ Complex.arg z / 2) (f, w) =
        nodeFrame 0 (fun z ↦ oppositeNodeArg z / 2) (pw (-1) w f, w)) ∧
    (∀ {f w : ℂ}, w ∈ baseEndAnnulus 1 → w.im ≠ 0 →
      nodeFrame 2 (fun z ↦ oppositeNodeArg (z - 1)) (f, w) =
        nodeFrame 2 (fun z ↦ Complex.arg (z - 1)) (pw (-1) w f, w))
  /-- Cross-leaf bridge from `B`-node outer coordinate to `seamSixOrbit` and `C`-node inner
  outer coordinate. -/
  node_orbit_bridges :
    (∀ {p : ℂ × ℂ}, p.2 ≠ 0 → ‖p.1‖ ≤ 3 / 2 →
      nodeOuterCoordinate 0 0 2 (nodeFrame 0 (fun w ↦ Complex.arg w / 2) p) =
        (‖p.2‖ : ℂ) / seamSixOrbit (p.1 * Complex.sqrt p.2, p.2)) ∧
    (∀ {p : ℂ × ℂ}, p.2 ≠ 1 → ‖p.1 - 2‖ ≤ 3 / 2 →
      nodeOuterCoordinate 2 1 1 (nodeFrame 2 (fun w ↦ Complex.arg (w - 1)) p) =
        (‖p.2 - 1‖ : ℂ) / (p.1 - 2))

/-- Canonical Section 2 package assembled from `SeamSix`, `SeamSixSections`, and
`NodeSlotCoordinates`. -/
def canonicalSeamSixAndNodesPackage : SeamSixAndNodesPackage where
  seamSix := seamSixChart
  seamSix_smooth := seamSixChart_smooth
  seamSix_target := seamSixChart_target_eq
  seamSix_disjoint :=
    ⟨disjoint_seamSixChart_seamFourChart_source, disjoint_seamSixChart_seamFiveChart_source⟩
  exceptional_stabilizer := seamSixExceptional_stabilizer
  section_ten_and_disk := ⟨seamSix_section_ten_meridian, seamSixMeridianDisk_boundary⟩
  orbit_equivalence := fun hp hq ↦ seamSixRotate_orbit_iff hp hq
  orbit_degrees := seamSix_orbit_degree_table
  node_absorption := ⟨fun hw hi ↦ nodeFrameB_agree hw hi, fun hw hi ↦ nodeFrameC_agree hw hi⟩
  node_orbit_bridges :=
    ⟨fun hw hf ↦ nodeOuterCoordinate_B_innerA_eq_seamSixOrbit hw hf,
      fun hw hf ↦ (nodeFrameC_inner hw hf).1⟩

end SeamSixAndNodes

/-! ## Section 3: Seam 7 Corner Filling, Sections, Weighted Chart & Global Cable Collar -/

section SeamSevenFillingCable

/-! ### Corner Slope Algebra, Sections & Meridian Disk (`SeamSeven`, `SeamSevenSections`) -/

/-- The weighted seam-7 orbit coordinate is definitionally identical to `cornerOrbit`. -/
theorem seamSevenOrbitValue_eq_cornerOrbit : seamSevenOrbitValue = cornerOrbit := rfl

/-- The regular-fiber rotation `seamSevenRotate` is exact torus slope `(1, -2)`. -/
theorem seamSevenRotate_eq_cornerSlope (u : Circle) (q : ℂ × ℂ) :
    seamSevenRotate u q = cornerSlope 1 (-2) u q := by
  simp [seamSevenRotate, cornerSlope, zpow_neg, inv_pow]

/-- On `fillBlock`, `seamSevenFillRotate` is exact torus slope `(1, -2)`. -/
theorem seamSevenFillRotate_eq_cornerSlopePoint (u : Circle) (q : fillBlock) :
    seamSevenFillRotate u q = cornerSlopePoint 1 (-2) u q :=
  Subtype.ext (seamSevenRotate_eq_cornerSlope u q)

/-- Identity circle element fixes every corner coordinate under `cornerSlope`. -/
@[simp]
theorem cornerSlope_one (a b : ℤ) (q : ℂ × ℂ) : cornerSlope a b 1 q = q := by
  simp [cornerSlope]

/-- `cornerSlope` defines a `Circle`-action for every integer slope `(a, b)`. -/
theorem cornerSlope_mul (a b : ℤ) (u v : Circle) (q : ℂ × ℂ) :
    cornerSlope a b (u * v) q = cornerSlope a b u (cornerSlope a b v q) := by
  simp only [cornerSlope, Circle.coe_mul, mul_zpow]
  exact Prod.ext (by ring) (by ring)

/-- Composing two corner slopes at the same circle parameter adds their slope vectors. -/
theorem cornerSlope_add (a₁ b₁ a₂ b₂ : ℤ) (u : Circle) (q : ℂ × ℂ) :
    cornerSlope a₁ b₁ u (cornerSlope a₂ b₂ u q) =
      cornerSlope (a₁ + a₂) (b₁ + b₂) u q := by
  simp only [cornerSlope, zpow_add₀ u.coe_ne_zero]
  exact Prod.ext (by ring) (by ring)

/-- Arbitrary corner slopes commute. -/
theorem cornerSlope_comm (a₁ b₁ a₂ b₂ : ℤ) (u v : Circle) (q : ℂ × ℂ) :
    cornerSlope a₁ b₁ u (cornerSlope a₂ b₂ v q) =
      cornerSlope a₂ b₂ v (cornerSlope a₁ b₁ u q) := by
  simp only [cornerSlope]
  exact Prod.ext (by ring) (by ring)

/-- Inverting the circle angle negates both slope exponents in `cornerSlope`. -/
theorem cornerSlope_inv (a b : ℤ) (u : Circle) (q : ℂ × ℂ) :
    cornerSlope a b u⁻¹ q = cornerSlope (-a) (-b) u q := by
  simp [cornerSlope, zpow_neg]

/-- `cornerSlopePoint` inherits the full `Circle`-action and additive slope algebra on
`fillBlock`. -/
theorem cornerSlopePoint_algebra (a₁ b₁ a₂ b₂ : ℤ) (u v : Circle) (q : fillBlock) :
    cornerSlopePoint a₁ b₁ 1 q = q ∧
    cornerSlopePoint a₁ b₁ (u * v) q =
      cornerSlopePoint a₁ b₁ u (cornerSlopePoint a₁ b₁ v q) ∧
    cornerSlopePoint a₁ b₁ u (cornerSlopePoint a₂ b₂ u q) =
      cornerSlopePoint (a₁ + a₂) (b₁ + b₂) u q :=
  ⟨Subtype.ext (cornerSlope_one a₁ b₁ q),
    Subtype.ext (cornerSlope_mul a₁ b₁ u v q),
    Subtype.ext (cornerSlope_add a₁ b₁ a₂ b₂ u q)⟩

/-- General orbit-projection winding law for `cornerSlope`: slope `(a, b)` winds with
degree `2a + b` around the seam 7 exceptional cone point. -/
theorem cornerOrbit_slope (a b : ℤ) (u : Circle) (q : ℂ × ℂ) :
    cornerOrbit (cornerSlope a b u q) = (u : ℂ) ^ (2 * a + b) * cornerOrbit q := by
  have hsq : ((u : ℂ) ^ a) ^ 2 = (u : ℂ) ^ (2 * a) := by
    rw [mul_comm (2 : ℤ) a, zpow_mul, zpow_ofNat]
  simp only [cornerOrbit, cornerSlope, mul_pow, hsq, zpow_add₀ u.coe_ne_zero]
  ring

/-- Complete seam 7 orbit-degree table: regular fiber `(1, -2)` has degree `0`, section 11
`(1, -1)` has degree `1`, `q`-meridian `(0, 1)` has degree `1`, and filling meridian `(1, 0)`
has degree `2`. -/
theorem seamSeven_orbit_degree_table :
    Circle.degree (cornerExponentLoop (2 * 1 + (-2))) = 0 ∧
    Circle.degree (cornerExponentLoop (2 * 1 + (-1))) = 1 ∧
    Circle.degree (cornerExponentLoop (2 * 0 + 1)) = 1 ∧
    Circle.degree (cornerExponentLoop (2 * 1 + 0)) = 2 :=
  ⟨degree_cornerExponentLoop (2 * 1 + (-2)), degree_cornerExponentLoop (2 * 1 + (-1)),
    degree_cornerExponentLoop (2 * 0 + 1), degree_cornerExponentLoop (2 * 1 + 0)⟩

/-- The half-period `-1 ∈ Circle` acts on `fillBlock` as the deck involution `(α, β) ↦ (-α, β)`,
fixing the exceptional core `α = 0`. -/
theorem seamSevenRotate_neg_one (q : ℂ × ℂ) :
    seamSevenRotate (-1 : Circle) q = (-q.1, q.2) := by
  simp [seamSevenRotate]

/-- Closed corner-slope loop pushed into `OSpace` via `OpenGlue.inr fillGlue`. -/
def cornerSlopeLoopInO (a b : ℤ) (q : fillBlock) :
    Path (OpenGlue.inr fillGlue q) (OpenGlue.inr fillGlue q) :=
  (cornerSlopeLoop a b q).map OpenGlue.isOpenEmbedding_inr.continuous

/-- Along `cornerSlopeLoopInO a b q`, the corner orbit coordinate in `seamSevenWeightedChart`
winds with degree `2a + b`. -/
theorem cornerSlopeLoopInO_orbit (a b : ℤ) (q : fillBlock) (t : I) :
    seamSevenOrbitValue (seamSevenWeightedChart (cornerSlopeLoopInO a b q t)) =
      (cornerExponentLoop (2 * a + b) t : ℂ) * cornerOrbit q := by
  have hr : seamSevenWeightedChart (OpenGlue.inr fillGlue (cornerSlopeLoop a b q t)) =
      (cornerSlopeLoop a b q t : ℂ × ℂ) := by
    rw [← seamSevenWeightedChart_symm_fill (cornerSlopeLoop a b q t)]
    exact seamSevenWeightedChart.right_inv (fillBlock_mem_seamSevenWeightedChart_target _)
  change seamSevenOrbitValue
    (seamSevenWeightedChart (OpenGlue.inr fillGlue (cornerSlopeLoop a b q t))) = _
  rw [hr, seamSevenOrbitValue_eq_cornerOrbit]
  simpa [cornerSlopeLoop, cornerSlopePoint, cornerExponentLoop] using
    cornerOrbit_slope a b (Circle.expLoop t) q

/-- The explicit corner meridian disk pushed into `OSpace`. -/
def cornerMeridianDiskInO (q : fillBlock) :
    C(Metric.closedBall (0 : ℂ) 1, OSpace) :=
  ⟨fun z ↦ OpenGlue.inr fillGlue (cornerMeridianDisk q z),
    OpenGlue.isOpenEmbedding_inr.continuous.comp (cornerMeridianDisk q).continuous⟩

/-- The center `z = 0` of `cornerMeridianDiskInO q` lies on the exceptional core, and its
boundary is the filling meridian `(1, 0)`. -/
theorem cornerMeridianDiskInO_center_and_boundary (q : fillBlock) (u : Circle) :
    cornerMeridianDiskInO q ⟨0, by simp [Metric.mem_closedBall]⟩ =
      OpenGlue.inr fillGlue (seamSevenCorePoint (q : ℂ × ℂ).2 q.property.2) ∧
    cornerMeridianDiskInO q ⟨(u : ℂ), by simp [Metric.mem_closedBall, dist_zero_right]⟩ =
      OpenGlue.inr fillGlue (cornerSlopePoint 1 0 u q) :=
  ⟨congrArg (OpenGlue.inr fillGlue)
      (Subtype.ext (by simp [cornerMeridianDisk, seamSevenCorePoint])),
    congrArg (OpenGlue.inr fillGlue) (cornerMeridianDisk_boundary q u)⟩

/-! ### Weighted Corner Chart & Overlap with Seam 7 and Slot `1|7` (`SeamSevenFilling`) -/

/-- Every point of `seamSevenWeightedChart.source` lies inside `seamSevenFilledRegion`. -/
theorem seamSevenWeightedChart_source_subset_filledRegion :
    seamSevenWeightedChart.source ⊆ (seamSevenFilledRegion : Set OSpace) := by
  intro x hx
  have ht : seamSevenWeightedChart x ∈ seamSevenWeightedChart.target :=
    seamSevenWeightedChart.map_source hx
  have hinv := seamSevenWeightedChart.left_inv hx
  rw [seamSevenWeightedChart_target] at ht
  rcases ht.2.2.2 with ⟨hα, hβ⟩ | hfill
  · left
    have hreg := seamSevenWeightedChart_symm_regular (seamSevenWeightedChart.map_source hx) hα hβ
    rw [hinv] at hreg
    rw [hreg]
    exact seamSevenProductChart.map_target
      (fillInv_mem_seamSevenProductChart_target (seamSevenWeightedChart.map_source hx) hα hβ)
  · right
    let y : fillBlock := ⟨seamSevenWeightedChart x, ⟨ht.1, hfill⟩⟩
    have hf := seamSevenWeightedChart_symm_fill y
    exact ⟨y, hf.symm.trans hinv⟩

/-- `seamSevenRotate` preserves `seamSevenWeightedChart.target`. -/
theorem seamSevenRotate_mem_weighted_target (u : Circle) {q : ℂ × ℂ}
    (hq : q ∈ seamSevenWeightedChart.target) :
    seamSevenRotate u q ∈ seamSevenWeightedChart.target := by
  rw [seamSevenWeightedChart_target] at hq ⊢
  refine ⟨by simpa [seamSevenRotate, norm_mul] using hq.1,
    by rw [seamSevenOrbitValue_rotate]; exact hq.2.1,
    by rw [seamSevenOrbitValue_rotate]; exact hq.2.2.1, ?_⟩
  rcases hq.2.2.2 with ⟨hα, hβ⟩ | hfill
  · left
    exact ⟨mul_ne_zero u.coe_ne_zero hα,
      mul_ne_zero (pow_ne_zero 2 (inv_ne_zero u.coe_ne_zero)) hβ⟩
  · right
    simpa [seamSevenRotate, norm_pow] using hfill

/-- On the regular locus (`q.1 ≠ 0, q.2 ≠ 0`), `seamSevenWeightedChart.symm` intertwines
`seamSevenRotate u` with rotating the `C`-end base coordinate `w - 1` by `u` in
`seamSevenProductChart.symm` while fixing `f = 1 + α²β`. -/
theorem seamSevenWeightedChart_symm_rotate_regular (u : Circle) {q : ℂ × ℂ}
    (hq : q ∈ seamSevenWeightedChart.target) (hα : q.1 ≠ 0) (hβ : q.2 ≠ 0) :
    seamSevenWeightedChart.symm (seamSevenRotate u q) =
      seamSevenProductChart.symm ((fillInv q).1, 1 + (u : ℂ) * q.1) := by
  rw [seamSevenWeightedChart_symm_regular (seamSevenRotate_mem_weighted_target u hq)
      (mul_ne_zero u.coe_ne_zero hα)
      (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero u.coe_ne_zero)) hβ),
    fillInv_seamSevenRotate]

/-- For every point `p` in the standard `1|7` slot `(baseEndAnnulus 0)²`, the corner-attaching
image `fillMap (p.1 + 3, p.2 + 1) = (p.2, (p.1 + 2) / p.2²)` lies in
`seamSevenWeightedChart.target`. -/
theorem fillMap_slotOneSeven_mem_weighted_target {p : ℂ × ℂ}
    (hp : p ∈ (baseEndAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ)) :
    fillMap (p.1 + 3, p.2 + 1) ∈ seamSevenWeightedChart.target := by
  have hp1 : p.1 ≠ 0 := baseEndAnnulus_ne_center hp.1
  have hp2 : p.2 ≠ 0 := baseEndAnnulus_ne_center hp.2
  have hp1_lt : ‖p.1‖ < 1 / 4 := by simpa [baseEndAnnulus] using hp.1.2
  have hp2_lt : ‖p.2‖ < 1 / 4 := by simpa [baseEndAnnulus] using hp.2.2
  have horb : seamSevenOrbitValue (fillMap (p.1 + 3, p.2 + 1)) = p.1 + 2 := by
    simp only [seamSevenOrbitValue, fillMap, add_sub_cancel_right]
    field_simp [hp2]
    ring
  have hp1_add_two_ne : p.1 + 2 ≠ 0 := by
    intro h
    have hn : ‖p.1‖ = 2 := by
      have : p.1 = -2 := by linear_combination h
      rw [this, norm_neg]
      norm_num
    linarith
  rw [seamSevenWeightedChart_target]
  refine ⟨by simpa [fillMap] using hp2_lt, ?_, ?_, .inl ⟨by simpa [fillMap] using hp2, ?_⟩⟩
  · rw [horb, show p.1 + 2 - 1 = p.1 + 1 by ring]
    calc
      ‖p.1 + 1‖ ≤ ‖p.1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ < 3 / 2 := by simp only [norm_one]; linarith
  · rw [horb]
    intro h
    exact hp1 (by linear_combination h)
  · simp only [fillMap, add_sub_cancel_right]
    exact mul_ne_zero (by simpa [show p.1 + 3 - 1 = p.1 + 2 by ring] using hp1_add_two_ne)
      (inv_ne_zero (pow_ne_zero 2 hp2))

/-- **Four-Way Cross-Leaf Compatibility on Slot `1|7`**
(`StationarySeams` ↔ `StationarySlots` ↔ `SeamSeven` ↔ `SeamSevenFilling`):
On `(baseEndAnnulus 0)²`, `slotOneSevenChart.symm`, `seamOneChart.symm`,
`seamSevenProductChart.symm`, and `seamSevenWeightedChart.symm ∘ fillMap` all define the exact
same point of `OSpace`. -/
theorem slotOneSeven_fourWay_eq {p : ℂ × ℂ}
    (hp : p ∈ (baseEndAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ)) :
    slotOneSevenChart.symm p = seamOneChart.symm (p.1 + 3, p.2 + 1) ∧
    slotOneSevenChart.symm p = seamSevenProductChart.symm (p.1 + 3, p.2 + 1) ∧
    slotOneSevenChart.symm p = seamSevenWeightedChart.symm (fillMap (p.1 + 3, p.2 + 1)) := by
  have hp2 : p.2 ≠ 0 := baseEndAnnulus_ne_center hp.2
  have hp1_lt : ‖p.1‖ < 1 / 4 := by simpa [baseEndAnnulus] using hp.1.2
  have hp1_add_two_ne : p.1 + 2 ≠ 0 := by
    intro h
    have hn : ‖p.1‖ = 2 := by
      have : p.1 = -2 := by linear_combination h
      rw [this, norm_neg]
      norm_num
    linarith
  have h1 : slotOneSevenChart.symm p = seamOneChart.symm (p.1 + 3, p.2 + 1) := by
    simpa [slotTranslation] using slotOneSevenChart_symm_eq_seamOne p hp
  have h7 : slotOneSevenChart.symm p = seamSevenProductChart.symm (p.1 + 3, p.2 + 1) := by
    simpa [slotTranslation] using slotOneSevenChart_symm_eq_seamSeven p hp
  have hw : seamSevenWeightedChart.symm (fillMap (p.1 + 3, p.2 + 1)) =
      seamSevenProductChart.symm (p.1 + 3, p.2 + 1) := by
    have hreg := seamSevenWeightedChart_symm_regular
      (fillMap_slotOneSeven_mem_weighted_target hp)
      (by simpa [fillMap] using hp2)
      (by
        simp only [fillMap, add_sub_cancel_right]
        exact mul_ne_zero (by simpa [show p.1 + 3 - 1 = p.1 + 2 by ring] using hp1_add_two_ne)
          (inv_ne_zero (pow_ne_zero 2 hp2)))
    rw [hreg, fillInv_fillMap (show p.2 + 1 ≠ 1 by simpa using hp2)]
  exact ⟨h1, h7, h7.trans hw.symm⟩

/-! ### Global Constant-Thickness Cable Collar & Orbit Quotient (`SeamSevenCable`) -/

/-- `seamSevenCableChart.source` lies inside `seamSevenWeightedChart.source`, hence inside
`seamSevenFilledRegion`. -/
theorem seamSevenCableChart_source_subset :
    seamSevenCableChart.source ⊆ seamSevenWeightedChart.source ∧
    seamSevenCableChart.source ⊆ (seamSevenFilledRegion : Set OSpace) := by
  have hsub : seamSevenCableChart.source ⊆ seamSevenWeightedChart.source := by
    intro x hx
    set q := seamSevenCableChart x
    have hq : q ∈ seamSevenCableBlock := by
      have hm := seamSevenCableChart.map_source hx
      rwa [seamSevenCableChart_target] at hm
    have hinv : seamSevenCableChart.symm q = x := seamSevenCableChart.left_inv hx
    by_cases hα : q.1 = 0
    · let y : fillBlock := ⟨q, ⟨by simp [hα], hq.1, hq.2.1⟩⟩
      have heq : x = seamSevenWeightedChart.symm y.val := by
        rw [← hinv, seamSevenCableChart_symm_axis y hα, seamSevenWeightedChart_symm_fill y]
      rw [heq]
      exact seamSevenWeightedChart.map_target (fillBlock_mem_seamSevenWeightedChart_target y)
    · let k : ℝ := 1 + 400 * Complex.normSq (seamSevenOrbitValue q)
      have hk_pos : 0 < k := by
        dsimp only [k]
        linarith [Complex.normSq_nonneg (seamSevenOrbitValue q)]
      have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_pos.ne'
      have hsrC : (Real.sqrt k : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hk_pos).ne'
      let q' : ℂ × ℂ := (q.1 / (Real.sqrt k : ℂ), (k : ℂ) * q.2)
      have horb : seamSevenOrbitValue q' = seamSevenOrbitValue q := by
        simp only [seamSevenOrbitValue, q', div_pow, ← Complex.ofReal_pow,
          Real.sq_sqrt hk_pos.le]
        field_simp [hkC]
      have hq'1_lt : ‖q'.1‖ < 1 / 4 := by
        let r := ‖seamSevenOrbitValue q‖
        have hk_eq : k = 1 + 400 * r ^ 2 := by
          dsimp only [k, r]
          rw [Complex.normSq_eq_norm_sq]
        have hr : r = ‖q.1‖ ^ 2 * ‖q.2‖ := by simp [r, seamSevenOrbitValue, norm_pow]
        have hqα : ‖q.1‖ ^ 2 ≤ 2 * r := by
          rw [hr]
          nlinarith [mul_nonneg (sq_nonneg ‖q.1‖) (sub_nonneg.mpr hq.1.le)]
        have hc : 40 * r ≤ k := by
          rw [hk_eq]
          nlinarith [sq_nonneg (20 * r - 1)]
        have hh : ‖q'.1‖ ^ 2 = ‖q.1‖ ^ 2 / k := by
          simp only [q', norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            div_pow, Real.sq_sqrt hk_pos.le]
        apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 4)).1
        rw [hh, div_lt_iff₀ hk_pos]
        linarith
      have hq'1_ne : q'.1 ≠ 0 := div_ne_zero hα hsrC
      have hq'2_ne : q'.2 ≠ 0 :=
        mul_ne_zero hkC (norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans hq.1))
      have hq'_mem : q' ∈ seamSevenWeightedChart.target := by
        rw [seamSevenWeightedChart_target]
        exact ⟨hq'1_lt, horb ▸ hq.2.2.1, horb ▸ hq.2.2.2, .inl ⟨hq'1_ne, hq'2_ne⟩⟩
      have heq : x = seamSevenWeightedChart.symm q' := by
        rw [← hinv, seamSevenCableChart_symm_regular hq hα,
          seamSevenWeightedChart_symm_regular hq'_mem hq'1_ne hq'2_ne]
        apply congrArg seamSevenProductChart.symm
        exact Prod.ext (congrArg (1 + ·) horb.symm) rfl
      rw [heq]
      exact seamSevenWeightedChart.map_target hq'_mem
  exact ⟨hsub, hsub.trans seamSevenWeightedChart_source_subset_filledRegion⟩

/-- Exact orbit-equivalence criterion on `seamSevenCableBlock`: two points lie in the same
`seamSevenRotate`-orbit if and only if they have the same radial thickness `‖q.2‖` and the same
orbit value `seamSevenOrbitValue q`. -/
theorem seamSevenCableRotate_orbit_iff {p q : ℂ × ℂ}
    (hp : p ∈ seamSevenCableBlock) (hq : q ∈ seamSevenCableBlock) :
    (∃ u : Circle, seamSevenRotate u q = p) ↔
      ‖p.2‖ = ‖q.2‖ ∧ seamSevenOrbitValue p = seamSevenOrbitValue q := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨by simp [seamSevenRotate, norm_pow], seamSevenOrbitValue_rotate u q⟩
  · rintro ⟨hr, hz⟩
    exact seamSevenCableOrbit_eq p q hp hq hr hz

/-- Every core point `(0, b)` with `1/2 < ‖b‖ < 2` lies in `seamSevenCableBlock`. -/
theorem seamSevenCorePoint_mem_cableBlock (b : ℂ) (hb : 1 / 2 < ‖b‖ ∧ ‖b‖ < 2) :
    ((seamSevenCorePoint b hb : fillBlock) : ℂ × ℂ) ∈ seamSevenCableBlock := by
  change 1 / 2 < ‖b‖ ∧ ‖b‖ < 2 ∧ ‖seamSevenOrbitValue (0, b) - 1‖ < 3 / 2 ∧
    seamSevenOrbitValue (0, b) ≠ 2
  refine ⟨hb.1, hb.2, ?_, ?_⟩
  · simp [seamSevenOrbitValue]
    norm_num
  · simp [seamSevenOrbitValue]

/-- **Three-Way Exceptional Core Agreement in `OSpace`**
(`SeamSeven` ↔ `SeamSevenFilling` ↔ `SeamSevenCable`):
On the exceptional axis `α = 0`, the raw filling inclusion `OpenGlue.inr fillGlue`,
`seamSevenWeightedChart.symm`, and `seamSevenCableChart.symm` all coincide pointwise. -/
theorem seamSeven_core_threeWay_eq (b : ℂ) (hb : 1 / 2 < ‖b‖ ∧ ‖b‖ < 2) :
    seamSevenCableChart.symm (0, b) = OpenGlue.inr fillGlue (seamSevenCorePoint b hb) ∧
    seamSevenWeightedChart.symm (0, b) = OpenGlue.inr fillGlue (seamSevenCorePoint b hb) ∧
    seamSevenCableChart.symm (0, b) = seamSevenWeightedChart.symm (0, b) := by
  have hc := seamSevenCableChart_symm_axis (seamSevenCorePoint b hb) rfl
  have hw := seamSevenWeightedChart_symm_fill (seamSevenCorePoint b hb)
  exact ⟨hc, hw, hc.trans hw.symm⟩

/-- In the normalized cable collar `seamSevenCableChart`, the exceptional core has exact
order-2 stabilizer `{1, -1}` in `OSpace`. -/
theorem seamSevenCableChart_exceptional_stabilizer (u : Circle) (b : ℂ)
    (hb : 1 / 2 < ‖b‖ ∧ ‖b‖ < 2) :
    seamSevenCableChart.symm (seamSevenRotate u (0, b)) =
      seamSevenCableChart.symm (0, b) ↔ (u : ℂ) = 1 ∨ (u : ℂ) = -1 := by
  have h1 : seamSevenCableChart.symm (seamSevenRotate u (0, b)) =
      OpenGlue.inr fillGlue (seamSevenFillRotate u (seamSevenCorePoint b hb)) :=
    seamSevenCableChart_symm_axis (seamSevenFillRotate u (seamSevenCorePoint b hb))
      (by simp [seamSevenFillRotate, seamSevenRotate, seamSevenCorePoint])
  have h2 : seamSevenCableChart.symm (0, b) =
      OpenGlue.inr fillGlue (seamSevenCorePoint b hb) :=
    seamSevenCableChart_symm_axis (seamSevenCorePoint b hb) rfl
  rw [h1, h2]
  exact seamSevenExceptional_stabilizer u b hb

/-- On the regular locus (`q.1 ≠ 0`), `seamSevenCableChart.symm` intertwines `seamSevenRotate u`
with rotating the `C`-end base displacement by `u` while keeping the fiber coordinate
`f = 1 + α²β` fixed in `seamSevenProductChart.symm`. -/
theorem seamSevenCableChart_symm_rotate_regular (u : Circle) {q : ℂ × ℂ}
    (hq : q ∈ seamSevenCableBlock) (hα : q.1 ≠ 0) :
    seamSevenCableChart.symm (seamSevenRotate u q) =
      seamSevenProductChart.symm
        (1 + seamSevenOrbitValue q,
          1 + (u : ℂ) * (q.1 /
            (Real.sqrt (1 + 400 * Complex.normSq (seamSevenOrbitValue q)) : ℂ))) := by
  rw [seamSevenCableChart_symm_regular (seamSevenCableRotate_mem u hq)
      (mul_ne_zero u.coe_ne_zero hα),
    seamSevenOrbitValue_rotate]
  simp only [seamSevenRotate, mul_div_assoc]

/-! ### Bundled Section 3 Package (`SeamSevenFillingCablePackage`) -/

/-- Bundled Section 3 package uniting `SeamSeven`, `SeamSevenSections`, `SeamSevenFilling`,
and `SeamSevenCable`. -/
structure SeamSevenFillingCablePackage where
  /-- Stationary product collar chart of seam 7 before corner filling. -/
  productChart : OpenPartialHomeomorph OSpace (ℂ × ℂ)
  /-- Weighted corner chart uniting the rotating `C`-end disk with `fillBlock`. -/
  weightedChart : OpenPartialHomeomorph OSpace (ℂ × ℂ)
  /-- Normalized constant-thickness global cable collar chart. -/
  cableChart : OpenPartialHomeomorph OSpace (ℂ × ℂ)
  /-- Smoothness of all three seam 7 charts in both directions. -/
  charts_smooth :
    (ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ productChart productChart.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ productChart.symm productChart.target) ∧
    (ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ weightedChart weightedChart.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ weightedChart.symm weightedChart.target) ∧
    (ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ cableChart cableChart.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ cableChart.symm cableChart.target)
  /-- Exact cable target `seamSevenCableBlock` and source inclusion into `seamSevenFilledRegion`. -/
  cable_target_and_region :
    cableChart.target = seamSevenCableBlock ∧
    cableChart.source ⊆ weightedChart.source ∧
    weightedChart.source ⊆ (seamSevenFilledRegion : Set OSpace)
  /-- Order-2 stabilizer of every exceptional core point in `OSpace`, with three-way chart
  agreement on the axis `α = 0`. -/
  exceptional_core :
    (∀ (u : Circle) (b : ℂ), 1 / 2 < ‖b‖ ∧ ‖b‖ < 2 →
      (cableChart.symm (seamSevenRotate u (0, b)) = cableChart.symm (0, b) ↔
        (u : ℂ) = 1 ∨ (u : ℂ) = -1)) ∧
    (∀ (b : ℂ) (hb : 1 / 2 < ‖b‖ ∧ ‖b‖ < 2),
      cableChart.symm (0, b) = OpenGlue.inr fillGlue (seamSevenCorePoint b hb) ∧
      weightedChart.symm (0, b) = OpenGlue.inr fillGlue (seamSevenCorePoint b hb))
  /-- Section 11 identities (`x₁₁ = x₇ + x₀`, `2x₁₁ = x₇ + mer₇`) and meridian disk boundary. -/
  section_eleven_and_disk :
    (∀ (u : Circle) (q : fillBlock),
      cornerSlopePoint 1 (-1) u q = seamSevenFillRotate u (cornerSlopePoint 0 1 u q) ∧
      cornerSlopePoint 1 (-1) u (cornerSlopePoint 1 (-1) u q) =
        cornerSlopePoint 1 0 u (seamSevenFillRotate u q)) ∧
    (∀ (q : fillBlock) (u : Circle),
      cornerMeridianDisk q ⟨(u : ℂ), by simp [Metric.mem_closedBall, dist_zero_right]⟩ =
        cornerSlopePoint 1 0 u q)
  /-- Orbit-projection `Circle.degree` table (`0, 1, 1, 2`). -/
  orbit_degrees :
    Circle.degree (cornerExponentLoop (2 * 1 + (-2))) = 0 ∧
    Circle.degree (cornerExponentLoop (2 * 1 + (-1))) = 1 ∧
    Circle.degree (cornerExponentLoop (2 * 0 + 1)) = 1 ∧
    Circle.degree (cornerExponentLoop (2 * 1 + 0)) = 2
  /-- Complete orbit-quotient classification and surjectivity on `seamSevenCableBlock`. -/
  cable_orbit_quotient :
    (∀ {p q : ℂ × ℂ}, p ∈ seamSevenCableBlock → q ∈ seamSevenCableBlock →
      ((∃ u : Circle, seamSevenRotate u q = p) ↔
        ‖p.2‖ = ‖q.2‖ ∧ seamSevenOrbitValue p = seamSevenOrbitValue q)) ∧
    (∀ (r : ℝ) (z : ℂ), 1 / 2 < r ∧ r < 2 → ‖z - 1‖ < 3 / 2 ∧ z ≠ 2 →
      ∃ q ∈ seamSevenCableBlock, ‖q.2‖ = r ∧ seamSevenOrbitValue q = z)
  /-- Four-way `1|7` slot compatibility across `slotOneSevenChart`, `seamOneChart`,
  `seamSevenProductChart`, and `seamSevenWeightedChart`. -/
  slotOneSeven_compat :
    ∀ {p : ℂ × ℂ}, p ∈ (baseEndAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ) →
      slotOneSevenChart.symm p = productChart.symm (p.1 + 3, p.2 + 1) ∧
      slotOneSevenChart.symm p = weightedChart.symm (fillMap (p.1 + 3, p.2 + 1))

/-- Canonical Section 3 package assembled from `SeamSeven`, `SeamSevenSections`,
`SeamSevenFilling`, and `SeamSevenCable`. -/
def canonicalSeamSevenFillingCablePackage : SeamSevenFillingCablePackage where
  productChart := seamSevenProductChart
  weightedChart := seamSevenWeightedChart
  cableChart := seamSevenCableChart
  charts_smooth :=
    ⟨seamSevenProductChart_smooth, seamSevenWeightedChart_smooth, seamSevenCableChart_smooth⟩
  cable_target_and_region :=
    ⟨seamSevenCableChart_target, seamSevenCableChart_source_subset.1,
      seamSevenWeightedChart_source_subset_filledRegion⟩
  exceptional_core :=
    ⟨seamSevenCableChart_exceptional_stabilizer,
      fun b hb ↦ ⟨(seamSeven_core_threeWay_eq b hb).1, (seamSeven_core_threeWay_eq b hb).2.1⟩⟩
  section_eleven_and_disk :=
    ⟨fun u q ↦ ⟨corner_section_eleven u q, corner_section_eleven_meridian u q⟩,
      cornerMeridianDisk_boundary⟩
  orbit_degrees := seamSeven_orbit_degree_table
  cable_orbit_quotient :=
    ⟨fun hp hq ↦ seamSevenCableRotate_orbit_iff hp hq, seamSevenCableOrbit_surjective⟩
  slotOneSeven_compat :=
    fun hp ↦ ⟨(slotOneSeven_fourWay_eq hp).2.1, (slotOneSeven_fourWay_eq hp).2.2⟩

end SeamSevenFillingCable

/-! ## Section 4: Seam 0 Exchanged-Hole Collar, B/C Slots, Filled Coordinates & Pants Filling -/

section SeamZeroFillingSlots

/-! ### Unfilled Seam 0 Collar & B/C Slot Comparisons (`SeamZero`, `SeamZeroSlots`) -/

/-- The unfilled seam 0 bundle chart projects via the double cover `s ↦ s²` over `ℂ \ {0, 1}`. -/
theorem seamZeroBundleChart_symm_proj {q : ℂ × ℂ} (hq : q ∈ seamZeroBundleChart.target) :
    BundleSpace.proj (seamZeroBundleChart.symm q) = q.2 ^ 2 := by
  rw [seamZeroBundleChart_target] at hq
  have hw : q.2 ^ 2 ≠ 0 ∧ q.2 ^ 2 ≠ 1 := by
    refine ⟨pow_ne_zero 2 hq.2.1, ?_⟩
    intro h
    rcases (sq_eq_sq_iff_eq_or_eq_neg).1 (h.trans (one_pow 2).symm) with hs | hs
    · exact hq.2.2.1 hs
    · exact hq.2.2.2 hs
  rcases (Set.ext_iff.mp baseA_union_baseB (q.2 ^ 2)).2 hw with hA | hB
  · rw [seamZeroBundleChart_symm_baseA q hq.1 hA]
    have hmem : exchangedCoordinatesInv Complex.sqrt q ∈ blockA := by
      refine ⟨exchangedFiber_notMem ?_, hA⟩
      rw [exchangedCoordinatesInv_fiber_sq Complex.sqrt q hw.1 (halfTurnRoot_sq _),
        add_sub_cancel_left]
      exact hq.1
    rw [ptA_of_mem hmem]
    rfl
  · rw [seamZeroBundleChart_symm_baseB q hq.1 hB]
    have hmem : exchangedCoordinatesInv seamZeroRootB q ∈ blockB := by
      refine ⟨exchangedFiber_notMem ?_, hB⟩
      rw [exchangedCoordinatesInv_fiber_sq seamZeroRootB q hw.1 (seamZeroRootB_sq _ hB),
        add_sub_cancel_left]
      exact hq.1
    rw [ptB_of_mem hmem]
    rfl

/-- **Slot `0|6` Equivariance in `OSpace`**: rotating the lifted `B`-leg coordinate `s` by
`u : Circle` in `seamZeroChart.symm` equals applying the seam 6 regular-fiber rotation
`seamSixRotate u` in `seamSixChart.symm`. -/
theorem slotZeroSix_symm_rotate (u : Circle) {q : ℂ × ℂ}
    (ha : q.1 ∈ exchangedDisk) (hw : q.2 ^ 2 ∈ baseEndAnnulus 0) :
    seamSixChart.symm (seamSixRotate u (q.2 * Complex.sqrt (1 + q.1), q.2 ^ 2)) =
      seamZeroChart.symm (q.1, (u : ℂ) * q.2) := by
  have hw' : ((u : ℂ) * q.2) ^ 2 ∈ baseEndAnnulus 0 := by
    rw [mul_pow]
    simpa [baseEndAnnulus, norm_mul, norm_pow] using hw
  rw [slotZeroSix_fiber u q]
  exact slotZeroSix_symm (q.1, (u : ℂ) * q.2) ha hw'

/-- For any normal coordinate `a ∈ exchangedDisk`, `√(1 + a)` lies strictly inside the inner
rotating `C`-end disk `‖f - 2‖ < 3 / 2`. -/
theorem exchanged_sqrt_sub_two_lt {a : ℂ} (ha : a ∈ exchangedDisk) :
    ‖Complex.sqrt (1 + a) - 2‖ < 3 / 2 := by
  have ha_lt : ‖a‖ < 1 / 4 := by simpa [exchangedDisk, baseEndAnnulus] using ha.2
  have hslit : 1 + a ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_of_norm_lt_one (lt_trans ha_lt (by norm_num : (1 / 4 : ℝ) < 1))
  have hre : 0 < (Complex.sqrt (1 + a)).re := (Complex.sqrt_re_pos_iff _).2 hslit
  have hplus_ge : (1 : ℝ) < ‖Complex.sqrt (1 + a) + 1‖ := by
    have hre1 : (1 : ℝ) < (Complex.sqrt (1 + a) + 1).re := by simp [hre]
    exact hre1.trans_le (Complex.re_le_norm _)
  have hfac : (Complex.sqrt (1 + a) - 1) * (Complex.sqrt (1 + a) + 1) = a := by
    have hsq : Complex.sqrt (1 + a) ^ 2 = 1 + a := halfTurnRoot_sq (1 + a)
    linear_combination hsq
  have hsub1 : ‖Complex.sqrt (1 + a) - 1‖ < 1 / 4 := by
    have hmul : ‖Complex.sqrt (1 + a) - 1‖ * ‖Complex.sqrt (1 + a) + 1‖ = ‖a‖ := by
      rw [← norm_mul, hfac]
    have hle : ‖Complex.sqrt (1 + a) - 1‖ * 1 ≤
        ‖Complex.sqrt (1 + a) - 1‖ * ‖Complex.sqrt (1 + a) + 1‖ :=
      mul_le_mul_of_nonneg_left hplus_ge.le (norm_nonneg _)
    linarith
  calc
    ‖Complex.sqrt (1 + a) - 2‖ = ‖(Complex.sqrt (1 + a) - 1) - 1‖ := congrArg norm (by ring)
    _ ≤ ‖Complex.sqrt (1 + a) - 1‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ < 3 / 2 := by simp only [norm_one]; linarith

/-- **Unfilled `q`-Sheet Comparison (`SeamZero` ↔ `SeamSeven`)**:
On the positive `q`-sheet (`0 < s.re`) over the `C`-end annulus `baseEndAnnulus 1`,
`seamZeroChart.symm (a, s)` equals `seamSevenProductChart.symm (√(1 + a), s²)`. -/
theorem slotZeroSeven_qSheet_symm {q : ℂ × ℂ} (ha : q.1 ∈ exchangedDisk)
    (hw : q.2 ^ 2 ∈ baseEndAnnulus 1) (hs : 0 < q.2.re) :
    seamZeroChart.symm q = seamSevenProductChart.symm (Complex.sqrt (1 + q.1), q.2 ^ 2) := by
  have hroot : Complex.sqrt (q.2 ^ 2) = q.2 := slit_sqrt_sq_of_re_pos hs
  have hne : q.2 ≠ 0 := fun h ↦ (baseEndAnnulus_one_avoids hw).1 (by simp [h])
  have hc : exchangedCoordinatesInv Complex.sqrt q = (Complex.sqrt (1 + q.1), q.2 ^ 2) := by
    simp [exchangedCoordinatesInv, hroot, hne]
  have hmem : (Complex.sqrt (1 + q.1), q.2 ^ 2) ∈ seamSevenRegion :=
    ⟨exchanged_sqrt_sub_two_lt ha, hw⟩
  rw [seamZero_symm_stationaryC seamSevenRegion seamSevenRegion_fixed q ha hw (hc.symm ▸ hmem), hc]
  rfl

/-- Forward readout of `slotZeroFive_symm` in `seamFiveChart` on the `p`-sheet. -/
theorem seamFiveChart_comp_seamZeroChart_symm {q : ℂ × ℂ} (ha : q.1 ∈ exchangedDisk)
    (hw : q.2 ^ 2 ∈ baseEndAnnulus 1) (hs : q.2.re < 0) :
    seamFiveChart (seamZeroChart.symm q) = (-Complex.sqrt (1 + q.1), q.2 ^ 2) := by
  rw [slotZeroFive_symm q ha hw hs]
  have ha_lt : ‖q.1‖ < 1 / 4 := by simpa [exchangedDisk, baseEndAnnulus] using ha.2
  have hslit : 1 + q.1 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_of_norm_lt_one (lt_trans ha_lt (by norm_num : (1 / 4 : ℝ) < 1))
  have hre : 0 < (Complex.sqrt (1 + q.1)).re := (Complex.sqrt_re_pos_iff _).2 hslit
  have hgt : 2 < ‖-Complex.sqrt (1 + q.1) - 2‖ := by
    have hh := Complex.abs_re_le_norm (-Complex.sqrt (1 + q.1) - 2)
    have ht : (2 : ℂ).re = 2 := by norm_num
    simp only [Complex.sub_re, Complex.neg_re, ht] at hh
    linarith [neg_le_abs (-(Complex.sqrt (1 + q.1)).re - 2)]
  have hnp : -Complex.sqrt (1 + q.1) ∉ punctures := by
    apply exchangedFiber_notMem
    rw [neg_sq, halfTurnRoot_sq, add_sub_cancel_left]
    exact ha
  exact seamFiveChart.right_inv (by rw [seamFiveChart_target]; exact ⟨⟨hnp, hgt⟩, hw⟩)

/-! ### Analytic Properties & Factorization Identity (`SeamZeroFilledCoordinates`) -/

/-- Exact values of the seam 0 filled-coordinate scaling functions at the filled leg `s = 1`. -/
theorem seamZero_filled_values_at_one (d β : ℂ) :
    seamZeroScale 1 = 1 ∧
    seamZeroRadius 1 = 0 ∧
    seamZeroCornerScale 1 = 4 ∧
    seamZeroFillCoordinates (d, 1) = (0, d / 4) ∧
    seamZeroFillParameters (0, β) = (4 * β, 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [seamZeroScale]
  · simp [seamZeroRadius]
  · norm_num [seamZeroCornerScale, seamZeroScale]
  · norm_num [seamZeroFillCoordinates, seamZeroCornerScale, seamZeroScale]
  · norm_num [seamZeroFillParameters, seamZeroCornerScale, seamZeroScale]
    ring

/-- The shrink factor `seamZeroScale s` has norm at least `1` everywhere. -/
theorem one_le_norm_seamZeroScale (s : ℂ) : 1 ≤ ‖seamZeroScale s‖ := by
  have hpos : 0 ≤ 1 + 100 * Complex.normSq (s - 1) := by
    linarith [Complex.normSq_nonneg (s - 1)]
  rw [seamZeroScale, Complex.norm_real, Real.norm_of_nonneg hpos]
  linarith [Complex.normSq_nonneg (s - 1)]

/-- `seamZeroRadius s` vanishes if and only if `s = 1`. -/
theorem seamZeroRadius_eq_zero_iff (s : ℂ) : seamZeroRadius s = 0 ↔ s = 1 := by
  constructor
  · intro h
    by_contra hs
    exact seamZeroRadius_ne_zero hs h
  · rintro rfl
    simp [seamZeroRadius]

/-- **Fundamental Factorization Identity (`SeamZeroFilledCoordinates` ↔ `SeamSevenFilling`)**:
The product of `seamZeroRadius s` and `seamZeroCornerScale s` is identically `(s² - 1)²`. -/
theorem seamZeroRadius_mul_cornerScale (s : ℂ) :
    seamZeroRadius s * seamZeroCornerScale s = (s ^ 2 - 1) ^ 2 := by
  simp only [seamZeroRadius, seamZeroCornerScale]
  field_simp [seamZeroScale_ne_zero s]
  ring

/-- The lifted seam 7 orbit coordinate evaluated on `seamZeroFillCoordinates (d, s)` equals
`seamZeroRadius s * d` whenever `s ≠ -1` (in particular on all of `seamZeroFillBase`). -/
theorem seamSevenOrbitValue_seamZeroFillCoordinates {d s : ℂ} (hplus : s + 1 ≠ 0) :
    seamSevenOrbitValue (seamZeroFillCoordinates (d, s)) = seamZeroRadius s * d := by
  simp only [seamSevenOrbitValue, seamZeroFillCoordinates, seamZeroRadius, seamZeroCornerScale]
  field_simp [hplus, seamZeroScale_ne_zero s]
  ring

/-- On `seamZeroFillBase`, `fillInv (seamZeroFillCoordinates (d, s))` recovers
`(1 + seamZeroRadius s * d, s²)`. -/
theorem fillInv_seamZeroFillCoordinates_eq {d s : ℂ} (hs : s ∈ seamZeroFillBase) :
    fillInv (seamZeroFillCoordinates (d, s)) = (1 + seamZeroRadius s * d, s ^ 2) := by
  have hplus : s + 1 ≠ 0 := by
    intro h
    have ho := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at ho
    linarith [hs.1]
  refine Prod.ext ?_ (by simp [fillInv, seamZeroFillCoordinates])
  simpa only [fillInv, seamSevenOrbitValue] using
    congrArg (1 + ·) (seamSevenOrbitValue_seamZeroFillCoordinates (d := d) hplus)

/-- Every point of `seamZeroAnnulus ×ˢ seamZeroFillBase` maps into `fillSet` under
`seamZeroFillCoordinates`. -/
theorem seamZeroFillCoordinates_mem_fillSet {d s : ℂ}
    (hd : d ∈ seamZeroAnnulus) (hs : s ∈ seamZeroFillBase) :
    seamZeroFillCoordinates (d, s) ∈ fillSet := by
  have hpos : 0 < ‖seamZeroCornerScale s‖ :=
    norm_pos_iff.mpr (seamZeroCornerScale_ne_zero hs)
  refine ⟨hs.2.1, ?_, ?_⟩
  · change 1 / 2 < ‖d / seamZeroCornerScale s‖
    rw [norm_div, lt_div_iff₀ hpos]
    linarith [hs.2.2.2, hd.1]
  · change ‖d / seamZeroCornerScale s‖ < 2
    rw [norm_div, div_lt_iff₀ hpos]
    linarith [hs.2.2.1, hd.2]

/-- Normal-phase `Circle`-action on the filled seam 0 coordinates `(d, s) ↦ (u * d, s)`. -/
def seamZeroNormalRotate (u : Circle) (q : ℂ × ℂ) : ℂ × ℂ := ((u : ℂ) * q.1, q.2)

/-- `seamZeroNormalRotate` is a `Circle`-action preserving `seamZeroAnnulus` and
`seamZeroNormalDisk`. -/
theorem seamZeroNormalRotate_laws (u v : Circle) (q : ℂ × ℂ) :
    seamZeroNormalRotate 1 q = q ∧
    seamZeroNormalRotate (u * v) q = seamZeroNormalRotate u (seamZeroNormalRotate v q) ∧
    (q.1 ∈ seamZeroAnnulus → (seamZeroNormalRotate u q).1 ∈ seamZeroAnnulus) ∧
    (q.1 ∈ seamZeroNormalDisk → (seamZeroNormalRotate u q).1 ∈ seamZeroNormalDisk) := by
  refine ⟨by simp [seamZeroNormalRotate], by simp [seamZeroNormalRotate, mul_assoc], ?_, ?_⟩
  · intro h
    change 3 < ‖(u : ℂ) * q.1‖ ∧ ‖(u : ℂ) * q.1‖ < 5
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact h
  · intro h
    change 0 < ‖(u : ℂ) * q.1‖ ∧ ‖(u : ℂ) * q.1‖ < 5
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact h

/-- **Normal-Phase Equivariance (`SeamZeroFilledCoordinates` ↔ `SeamSevenSections`)**:
Rotating the seam 0 normal coordinate `d` by `u : Circle` intertwines `seamZeroFillCoordinates`
with the `q`-meridian slope `cornerSlope 0 1 u` (`x₀`) on `fillBlock`. -/
theorem seamZeroFillCoordinates_normalRotate (u : Circle) (q : ℂ × ℂ) :
    seamZeroFillCoordinates (seamZeroNormalRotate u q) =
      cornerSlope 0 1 u (seamZeroFillCoordinates q) := by
  simp only [seamZeroFillCoordinates, seamZeroNormalRotate, cornerSlope, zpow_zero, one_mul,
    zpow_one, mul_div_assoc]

/-- Inverse equivariance: `seamZeroFillParameters` intertwines the `q`-meridian slope
`cornerSlope 0 1 u` with `seamZeroNormalRotate u`. -/
theorem seamZeroFillParameters_qMeridian (u : Circle) (p : ℂ × ℂ) :
    seamZeroFillParameters (cornerSlope 0 1 u p) =
      seamZeroNormalRotate u (seamZeroFillParameters p) := by
  simp only [seamZeroFillParameters, seamZeroNormalRotate, cornerSlope, zpow_zero, one_mul,
    zpow_one, mul_assoc]

/-! ### Global Pants Filling Chart & Cross-Seam Identities in `OSpace` (`SeamZeroFilling`) -/

/-- Nested normal-disk monotonicity: on any common non-filled point (`s ≠ 1`), two
`seamZeroFilledChartIn` charts with `N₁ ≤ N₂ ≤ seamZeroNormalDisk` have identical inverses. -/
theorem seamZeroFilledChartIn_symm_eq_of_le
    {N₁ N₂ : TopologicalSpace.Opens ℂ} (hN₁ : N₁ ≤ seamZeroNormalDisk)
    (hN₂ : N₂ ≤ seamZeroNormalDisk) (hle : N₁ ≤ N₂) {q : ℂ × ℂ}
    (hd : q.1 ∈ N₁) (hs0 : q.2 ≠ 0) (hs1 : q.2 ≠ 1) (hsn : q.2 ≠ -1) :
    (seamZeroFilledChartIn N₁ hN₁).symm q = (seamZeroFilledChartIn N₂ hN₂).symm q := by
  rw [seamZeroFilledChartIn_symm_bundle hN₁ q hd hs0 hs1 hsn,
    seamZeroFilledChartIn_symm_bundle hN₂ q (hle hd) hs0 hs1 hsn]

/-- On the filled core (`s = 1`, `2 < ‖d‖`), nested `seamZeroFilledChartIn` charts also agree
pointwise in `OSpace`. -/
theorem seamZeroFilledChartIn_symm_core_eq_of_le
    {N₁ N₂ : TopologicalSpace.Opens ℂ} (hN₁ : N₁ ≤ seamZeroNormalDisk)
    (hN₂ : N₂ ≤ seamZeroNormalDisk) (hle : N₁ ≤ N₂) {d : ℂ}
    (hd : d ∈ N₁) (hr : 2 < ‖d‖) :
    (seamZeroFilledChartIn N₁ hN₁).symm (d, 1) = (seamZeroFilledChartIn N₂ hN₂).symm (d, 1) := by
  obtain ⟨y₁, hy₁, he₁⟩ := seamZeroFilledChartIn_symm_core hN₁ d hd hr
  obtain ⟨y₂, hy₂, he₂⟩ := seamZeroFilledChartIn_symm_core hN₂ d (hle hd) hr
  have hy : y₁ = y₂ := Subtype.ext (hy₁.trans hy₂.symm)
  rw [he₁, he₂, hy]

/-- **Filled Slot `0|6` Identity in `OSpace`** (`SeamZeroFilling` ↔ `SeamSix`):
Over the `B`-end annulus `s² ∈ baseEndAnnulus 0`, the global pants chart `seamZeroFilledChart`
identifies `(d, s)` with `(s * (1 + seamZeroRadius s * d), s²)` in `seamSixChart`. -/
theorem seamZeroFilledChart_symm_eq_seamSix {d s : ℂ}
    (hd : d ∈ seamZeroAnnulus) (hw : s ^ 2 ∈ baseEndAnnulus 0) :
    seamZeroFilledChart.symm (d, s) =
      seamSixChart.symm (s * (1 + seamZeroRadius s * d), s ^ 2) := by
  have hs0 : s ≠ 0 := fun h ↦ (baseEndAnnulus_zero_avoids hw).1 (by simp [h])
  have hs1 : s ≠ 1 := fun h ↦ (baseEndAnnulus_zero_avoids hw).2 (by simp [h])
  have hsn : s ≠ -1 := fun h ↦ (baseEndAnnulus_zero_avoids hw).2 (by simp [h])
  rw [seamZeroFilledChart_symm_bundle (d, s) hd hs0 hs1 hsn]
  have h6 := slotZeroSix_symm (seamZeroOldCoordinates (d, s))
    (seamZeroOld_mem_disk (q := (d, s)) hd hs1) hw
  rw [seamZeroOld_sqrt (q := (d, s)) hd] at h6
  exact h6.symm

/-- **Filled Slot `0|5` Identity in `OSpace`** (`SeamZeroFilling` ↔ `BaseEndSeams`):
On the negative `p`-sheet (`s.re < 0`, `s² ∈ baseEndAnnulus 1`), the global pants chart
`seamZeroFilledChart` identifies `(d, s)` with `(-(1 + seamZeroRadius s * d), s²)` in
`seamFiveChart`. -/
theorem seamZeroFilledChart_symm_eq_seamFive {d s : ℂ}
    (hd : d ∈ seamZeroAnnulus) (hw : s ^ 2 ∈ baseEndAnnulus 1) (hs : s.re < 0) :
    seamZeroFilledChart.symm (d, s) =
      seamFiveChart.symm (-(1 + seamZeroRadius s * d), s ^ 2) := by
  have hs0 : s ≠ 0 := fun h ↦ (baseEndAnnulus_one_avoids hw).1 (by simp [h])
  have hs1 : s ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hs
    norm_num at hs
  have hsn : s ≠ -1 := fun h ↦ (baseEndAnnulus_one_avoids hw).2 (by simp [h])
  rw [seamZeroFilledChart_symm_bundle (d, s) hd hs0 hs1 hsn]
  have h5 := slotZeroFive_symm (seamZeroOldCoordinates (d, s))
    (seamZeroOld_mem_disk (q := (d, s)) hd hs1) hw hs
  rw [seamZeroOld_sqrt (q := (d, s)) hd] at h5
  exact h5

/-- **Unified Filled `0|7` Transition in `OSpace`**
(`SeamZeroFilling` ↔ `SeamSevenFilling`, holding uniformly across both `s ≠ 1` and `s = 1`):
For every `d ∈ seamZeroAnnulus` and every `s ∈ seamZeroFillBase`, `seamZeroFilledChart.symm (d, s)`
equals `seamSevenWeightedChart.symm (seamZeroFillCoordinates (d, s))`. -/
theorem seamZeroFilledChart_symm_eq_seamSevenWeighted {d s : ℂ}
    (hd : d ∈ seamZeroAnnulus) (hs : s ∈ seamZeroFillBase) :
    seamZeroFilledChart.symm (d, s) =
      seamSevenWeightedChart.symm (seamZeroFillCoordinates (d, s)) := by
  let y : fillBlock := ⟨seamZeroFillCoordinates (d, s),
    seamZeroFillCoordinates_mem_fillSet hd hs⟩
  have hfill : seamSevenWeightedChart.symm (seamZeroFillCoordinates (d, s)) =
      OpenGlue.inr fillGlue y := seamSevenWeightedChart_symm_fill y
  by_cases hs1 : s = 1
  · subst hs1
    obtain ⟨y', hy', he'⟩ := seamZeroFilledChart_symm_core d hd
    have hy_eq : y' = y := by
      apply Subtype.ext
      rw [hy']
      exact (seamZero_filled_values_at_one d 0).2.2.2.1.symm
    rw [he', hy_eq, hfill]
  · have hs0 : s ≠ 0 := by
      intro h
      have hr := hs.1
      rw [h, Complex.zero_re] at hr
      norm_num at hr
    have hsn : s ≠ -1 := by
      intro h
      have hr := hs.1
      rw [h, Complex.neg_re, Complex.one_re] at hr
      norm_num at hr
    have hα : (y : ℂ × ℂ).1 ≠ 0 := by
      change s ^ 2 - 1 ≠ 0
      intro h
      rcases (sq_eq_sq_iff_eq_or_eq_neg).1 (sub_eq_zero.mp h |>.trans (one_pow 2).symm) with
        he | he
      · exact hs1 he
      · exact hsn he
    have hw : s ^ 2 ∈ baseEndAnnulus 1 := by
      refine ⟨norm_pos_iff.mpr hα, hs.2.1⟩
    rw [seamZeroFilledChart_symm_bundle (d, s) hd hs0 hs1 hsn]
    have hq := slotZeroSeven_qSheet_symm
      (seamZeroOld_mem_disk (q := (d, s)) hd hs1) hw hs.1
    rw [seamZeroOld_sqrt (q := (d, s)) hd] at hq
    dsimp only [seamZeroOldCoordinates] at hq ⊢
    rw [hq, ← fillInv_seamZeroFillCoordinates_eq hs,
      seamSevenProductChart_symm_fillInv y hα, hfill]

/-- **Three-Way Core Agreement Across Seam 0 and Seam 7 in `OSpace`**
(`SeamZeroFilling` ↔ `SeamSevenFilling` ↔ `SeamSevenCable`):
At the filled base point `s = 1`, `seamZeroFilledChart.symm (d, 1)`,
`seamSevenWeightedChart.symm (0, d / 4)`, and `seamSevenCableChart.symm (0, d / 4)` all agree
pointwise in `OSpace`. -/
theorem seamZero_seamSeven_core_threeWay_eq {d : ℂ} (hd : d ∈ seamZeroAnnulus) :
    seamZeroFilledChart.symm (d, 1) = seamSevenWeightedChart.symm (0, d / 4) ∧
    seamSevenWeightedChart.symm (0, d / 4) = seamSevenCableChart.symm (0, d / 4) := by
  have hb : 1 / 2 < ‖d / 4‖ ∧ ‖d / 4‖ < 2 := by
    rw [norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num]
    exact ⟨by linarith [hd.1], by linarith [hd.2]⟩
  have h1 := seamZeroFilledChart_symm_eq_seamSevenWeighted hd one_mem_seamZeroFillBase
  rw [(seamZero_filled_values_at_one d 0).2.2.2.1] at h1
  exact ⟨h1, (seamSeven_core_threeWay_eq (d / 4) hb).2.2.symm⟩

/-- **Geometric Core Filling Meridian Relation `x₇ + 2x₀ = 0` in `OSpace`**:
Along the filled core `s = 1`, rotating the seam 7 regular fiber by `u : Circle` in
`seamSevenCableChart.symm` equals rotating the seam 0 normal phase `d` by `(u : ℂ)⁻¹ ^ 2`
in `seamZeroFilledChart.symm`. -/
theorem seamZero_seamSeven_core_meridian_relation (u : Circle) {d : ℂ}
    (hd : d ∈ seamZeroAnnulus) :
    seamZeroFilledChart.symm ((u : ℂ)⁻¹ ^ 2 * d, 1) =
      seamSevenCableChart.symm (seamSevenRotate u (0, d / 4)) := by
  have hd' : (u : ℂ)⁻¹ ^ 2 * d ∈ seamZeroAnnulus := by
    change 3 < ‖(u : ℂ)⁻¹ ^ 2 * d‖ ∧ ‖(u : ℂ)⁻¹ ^ 2 * d‖ < 5
    rw [norm_mul, norm_pow, norm_inv, Circle.norm_coe, inv_one, one_pow, one_mul]
    exact hd
  have h3 := seamZero_seamSeven_core_threeWay_eq hd'
  rw [h3.1, h3.2]
  simp only [seamSevenRotate, mul_zero, mul_div_assoc]

/-! ### Bundled Section 4 Package (`SeamZeroFillingSlotsPackage`) -/

/-- Bundled Section 4 package uniting `SeamZero`, `SeamZeroSlots`, `SeamZeroFilledCoordinates`,
and `SeamZeroFilling`. -/
structure SeamZeroFillingSlotsPackage where
  /-- Unfilled exchanged-hole collar chart over the 4-holed sphere `ℂ \ {0, 1, -1}`. -/
  unfilledChart : OpenPartialHomeomorph OSpace (ℂ × ℂ)
  /-- Globally filled annular collar chart over the pair of pants `ℂ \ {0, -1}`. -/
  filledChart : OpenPartialHomeomorph OSpace (ℂ × ℂ)
  /-- Smoothness of both seam 0 charts in both directions. -/
  charts_smooth :
    (ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ unfilledChart unfilledChart.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ unfilledChart.symm unfilledChart.target) ∧
    (ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ filledChart filledChart.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ filledChart.symm filledChart.target)
  /-- Base topology transition: 4-punctured sphere `ℂ \ {0, 1, -1}` becomes pair of pants
  `ℂ \ {0, -1}` after filling `s = 1`. -/
  target_transition :
    unfilledChart.target = {q | q.1 ∈ exchangedDisk ∧ q.2 ≠ 0 ∧ q.2 ≠ 1 ∧ q.2 ≠ -1} ∧
    filledChart.target = {q | q.1 ∈ seamZeroAnnulus ∧ q.2 ≠ 0 ∧ q.2 ≠ -1}
  /-- Fundamental algebraic factorization and normal-phase equivariance with `q`-meridian `x₀`. -/
  coordinate_algebra :
    (∀ s : ℂ, seamZeroRadius s * seamZeroCornerScale s = (s ^ 2 - 1) ^ 2) ∧
    (∀ (u : Circle) (q : ℂ × ℂ),
      seamZeroFillCoordinates (seamZeroNormalRotate u q) =
        cornerSlope 0 1 u (seamZeroFillCoordinates q))
  /-- Exact filled slot `0|6` and `0|5` identifications in `OSpace`. -/
  filled_slots_BC :
    (∀ {d s : ℂ}, d ∈ seamZeroAnnulus → s ^ 2 ∈ baseEndAnnulus 0 →
      filledChart.symm (d, s) =
        seamSixChart.symm (s * (1 + seamZeroRadius s * d), s ^ 2)) ∧
    (∀ {d s : ℂ}, d ∈ seamZeroAnnulus → s ^ 2 ∈ baseEndAnnulus 1 → s.re < 0 →
      filledChart.symm (d, s) =
        seamFiveChart.symm (-(1 + seamZeroRadius s * d), s ^ 2))
  /-- Unified filled `0|7` transition across both `s ≠ 1` and `s = 1`, three-way core agreement,
  and the geometric core meridian relation `x₇ = -2x₀`. -/
  filled_q_corner :
    (∀ {d s : ℂ}, d ∈ seamZeroAnnulus → s ∈ seamZeroFillBase →
      filledChart.symm (d, s) =
        seamSevenWeightedChart.symm (seamZeroFillCoordinates (d, s))) ∧
    (∀ (u : Circle) {d : ℂ}, d ∈ seamZeroAnnulus →
      filledChart.symm ((u : ℂ)⁻¹ ^ 2 * d, 1) =
        seamSevenCableChart.symm (seamSevenRotate u (0, d / 4)))

/-- Canonical Section 4 package assembled from `SeamZero`, `SeamZeroSlots`,
`SeamZeroFilledCoordinates`, and `SeamZeroFilling`. -/
def canonicalSeamZeroFillingSlotsPackage : SeamZeroFillingSlotsPackage where
  unfilledChart := seamZeroChart
  filledChart := seamZeroFilledChart
  charts_smooth := ⟨seamZeroChart_smooth, seamZeroFilledChart_smooth⟩
  target_transition :=
    ⟨seamZeroChart_target.trans seamZeroBundleChart_target, seamZeroFilledChart_target⟩
  coordinate_algebra :=
    ⟨seamZeroRadius_mul_cornerScale, seamZeroFillCoordinates_normalRotate⟩
  filled_slots_BC :=
    ⟨fun hd hw ↦ seamZeroFilledChart_symm_eq_seamSix hd hw,
      fun hd hw hs ↦ seamZeroFilledChart_symm_eq_seamFive hd hw hs⟩
  filled_q_corner :=
    ⟨fun hd hs ↦ seamZeroFilledChart_symm_eq_seamSevenWeighted hd hs,
      fun u {_} hd ↦ seamZero_seamSeven_core_meridian_relation u hd⟩

end SeamZeroFillingSlots

/-! ## Section 5: Master Route B Seam, Slot & Filling Assembly -/

section MasterAssembly

/-- Unified cross-seam compatibility atlas collecting all 10 smooth collar charts and 2 slot
charts on `OSpace`, both order-2 exceptional fibers, all six cross-seam slot identifications,
and the `B`/`C` node-frame outer-leg winding laws. -/
structure RouteBSeamSlotCompatibilityAtlas where
  /-- Seam 1 (`y`-hole) collar chart. -/
  seamOne : OpenPartialHomeomorph OSpace (ℂ × ℂ)
  /-- Seam 2 (`z`-hole) collar chart. -/
  seamTwo : OpenPartialHomeomorph OSpace (ℂ × ℂ)
  /-- Seam 4 (stationary `B`-end) collar chart. -/
  seamFour : OpenPartialHomeomorph OSpace (ℂ × ℂ)
  /-- Seam 5 (stationary `C`-end) collar chart. -/
  seamFive : OpenPartialHomeomorph OSpace (ℂ × ℂ)
  /-- Seam 6 (half-turn `B`-end) collar chart. -/
  seamSix : OpenPartialHomeomorph OSpace (ℂ × ℂ)
  /-- Seam 7 (normalized global `C`-end cable) collar chart. -/
  seamSevenCable : OpenPartialHomeomorph OSpace (ℂ × ℂ)
  /-- Seam 0 (globally filled pair-of-pants) collar chart. -/
  seamZeroFilled : OpenPartialHomeomorph OSpace (ℂ × ℂ)
  /-- Smoothness of all seven primary seam collars on `OSpace`. -/
  all_primary_smooth :
    (ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamOne seamOne.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamOne.symm seamOne.target) ∧
    (ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamTwo seamTwo.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamTwo.symm seamTwo.target) ∧
    (ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamFour seamFour.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamFour.symm seamFour.target) ∧
    (ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamFive seamFive.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamFive.symm seamFive.target) ∧
    (ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamSix seamSix.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamSix.symm seamSix.target) ∧
    (ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamSevenCable seamSevenCable.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamSevenCable.symm seamSevenCable.target) ∧
    (ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamZeroFilled seamZeroFilled.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamZeroFilled.symm seamZeroFilled.target)
  /-- Simultaneous order-2 stabilizers of both exceptional fibers (seam 6 over `B` and
  seam 7 over `C`). -/
  two_exceptional_fibers :
    (∀ (u : Circle) (w : ℂ) (hw : w ∈ baseEndAnnulus 0),
      seamSixCoreInO (seamSixCoreRotate u (seamSixCorePoint w hw)) =
        seamSixCoreInO (seamSixCorePoint w hw) ↔ (u : ℂ) = 1 ∨ (u : ℂ) = -1) ∧
    (∀ (u : Circle) (b : ℂ), 1 / 2 < ‖b‖ ∧ ‖b‖ < 2 →
      (seamSevenCable.symm (seamSevenRotate u (0, b)) = seamSevenCable.symm (0, b) ↔
        (u : ℂ) = 1 ∨ (u : ℂ) = -1))
  /-- Simultaneous orbit-projection `Circle.degree` laws for seam 6 and seam 7. -/
  combined_orbit_degrees :
    Circle.degree (seamSixExponentLoop (2 * 1 - 2)) = 0 ∧
    Circle.degree (seamSixExponentLoop (2 * 1 - 1)) = 1 ∧
    Circle.degree (seamSixExponentLoop (2 * 1 - 0)) = 2 ∧
    Circle.degree (cornerExponentLoop (2 * 1 + (-2))) = 0 ∧
    Circle.degree (cornerExponentLoop (2 * 1 + (-1))) = 1 ∧
    Circle.degree (cornerExponentLoop (2 * 0 + 1)) = 1 ∧
    Circle.degree (cornerExponentLoop (2 * 1 + 0)) = 2
  /-- `B`- and `C`-node outer-leg regular-fiber kernels (`turns = 2` at `B`, `turns = 1` at `C`). -/
  node_kernels :
    ∀ (u : Circle) (p : ℂ × ℂ),
      nodeOuterCoordinate 0 0 2
          (0 + (u : ℂ) ^ (1 : ℤ) * (p.1 - 0), 0 + (u : ℂ) ^ (2 : ℤ) * (p.2 - 0)) =
        nodeOuterCoordinate 0 0 2 p ∧
      nodeOuterCoordinate 2 1 1
          (2 + (u : ℂ) ^ (1 : ℤ) * (p.1 - 2), 1 + (u : ℂ) ^ (1 : ℤ) * (p.2 - 1)) =
        nodeOuterCoordinate 2 1 1 p

/-- Canonical cross-seam compatibility atlas witness. -/
def canonicalRouteBSeamSlotCompatibilityAtlas : RouteBSeamSlotCompatibilityAtlas where
  seamOne := seamOneChart
  seamTwo := seamTwoChart
  seamFour := seamFourChart
  seamFive := seamFiveChart
  seamSix := seamSixChart
  seamSevenCable := seamSevenCableChart
  seamZeroFilled := seamZeroFilledChart
  all_primary_smooth :=
    ⟨seamOneChart_smooth, seamTwoChart_smooth, seamFourChart_smooth, seamFiveChart_smooth,
      seamSixChart_smooth, seamSevenCableChart_smooth, seamZeroFilledChart_smooth⟩
  two_exceptional_fibers :=
    ⟨seamSixExceptional_stabilizer, seamSevenCableChart_exceptional_stabilizer⟩
  combined_orbit_degrees :=
    ⟨seamSix_orbit_degree_table.1, seamSix_orbit_degree_table.2.1,
      seamSix_orbit_degree_table.2.2.1, seamSeven_orbit_degree_table.1,
      seamSeven_orbit_degree_table.2.1, seamSeven_orbit_degree_table.2.2.1,
      seamSeven_orbit_degree_table.2.2.2⟩
  node_kernels := nodeOuterCoordinate_BC_kernels

/-- Top-level master assembly unifying all 15 `Paper.Manifold` Route B seam, slot, node-frame,
and corner-filling leaf modules into a single coherent interface for Paper X §2.1. -/
structure RouteBSeamSlotFillingMasterAssembly where
  /-- Section 1: stationary fiber/base-end seams, compatibility, and stationary slots. -/
  stationarySeamsSlots : StationarySeamsAndSlotsPackage
  /-- Section 2: seam 6 half-turn collar, exceptional core, sections, and B/C node frames. -/
  seamSixAndNodes : SeamSixAndNodesPackage
  /-- Section 3: seam 7 product/weighted/cable collars, corner sections, and orbit quotient. -/
  seamSevenFillingCable : SeamSevenFillingCablePackage
  /-- Section 4: seam 0 unfilled/filled collars, B/C slots, and `q`-corner filling. -/
  seamZeroFillingSlots : SeamZeroFillingSlotsPackage
  /-- Section 5: cross-seam compatibility atlas across all primary seams. -/
  compatibilityAtlas : RouteBSeamSlotCompatibilityAtlas
  /-- Coherence: Section 1 and Section 5 share the exact same stationary seam charts. -/
  stationary_coherent :
    stationarySeamsSlots.seamOne = compatibilityAtlas.seamOne ∧
    stationarySeamsSlots.seamTwo = compatibilityAtlas.seamTwo ∧
    stationarySeamsSlots.seamFour = compatibilityAtlas.seamFour ∧
    stationarySeamsSlots.seamFive = compatibilityAtlas.seamFive
  /-- Coherence: Section 2 and Section 5 share the exact same seam 6 chart. -/
  seamSix_coherent : seamSixAndNodes.seamSix = compatibilityAtlas.seamSix
  /-- Coherence: Section 3 and Section 5 share the exact same seam 7 cable chart. -/
  seamSevenCable_coherent :
    seamSevenFillingCable.cableChart = compatibilityAtlas.seamSevenCable
  /-- Coherence: Section 4 and Section 5 share the exact same filled seam 0 chart. -/
  seamZeroFilled_coherent :
    seamZeroFillingSlots.filledChart = compatibilityAtlas.seamZeroFilled

/-- Canonical master assembly combining all 15 `Paper.Manifold` Route B seam, slot, and
filling leaf modules. -/
def canonicalRouteBSeamSlotFillingMasterAssembly : RouteBSeamSlotFillingMasterAssembly where
  stationarySeamsSlots := canonicalStationarySeamsAndSlotsPackage
  seamSixAndNodes := canonicalSeamSixAndNodesPackage
  seamSevenFillingCable := canonicalSeamSevenFillingCablePackage
  seamZeroFillingSlots := canonicalSeamZeroFillingSlotsPackage
  compatibilityAtlas := canonicalRouteBSeamSlotCompatibilityAtlas
  stationary_coherent := ⟨rfl, rfl, rfl, rfl⟩
  seamSix_coherent := rfl
  seamSevenCable_coherent := rfl
  seamZeroFilled_coherent := rfl

/-- **Flagship Master Theorem 1 (Complete Route B Smooth Seam Atlas, Range Topology &
Global Source Disjointness)**:
Unifies all smooth collar charts and slot charts in `OSpace` across `StationarySeams`,
`BaseEndSeams`, `StationarySlots`, `SeamSix`, `SeamSeven`, `SeamSevenFilling`, `SeamSevenCable`,
`SeamZero`, and `SeamZeroFilling`:
1. All seven primary seam collars (`seamOne`, `seamTwo`, `seamFour`, `seamFive`, `seamSix`,
   `seamSevenCable`, `seamZeroFilled`) and both stationary slots (`slotOneFour`, `slotOneSeven`)
   are smooth open partial homeomorphisms in both directions.
2. Exact coordinate ranges capture the global topology: seam 0 transitions from the
   4-punctured sphere `ℂ \ {0, 1, -1}` (`seamZeroChart`) to the pair of pants `ℂ \ {0, -1}`
   (`seamZeroFilledChart`), seam 6 covers `seamSixSet`, and seam 7 has constant annular
   thickness `seamSevenCableBlock`.
3. Disjointness holds globally in `OSpace` across `seamOne ⊥ seamTwo`, `seamFour ⊥ seamFive`,
   `slotOneFour ⊥ slotOneSeven`, `seamSix ⊥ seamFour`, and `seamSix ⊥ seamFive`. -/
theorem routeB_complete_seam_collar_atlas_and_disjointness_theorem :
    (ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamOneChart seamOneChart.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamTwoChart seamTwoChart.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamFourChart seamFourChart.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamFiveChart seamFiveChart.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamSixChart seamSixChart.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamSevenCableChart seamSevenCableChart.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamZeroFilledChart seamZeroFilledChart.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotOneFourChart slotOneFourChart.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotOneSevenChart slotOneSevenChart.source) ∧
    (seamZeroChart.target = {q | q.1 ∈ exchangedDisk ∧ q.2 ≠ 0 ∧ q.2 ≠ 1 ∧ q.2 ≠ -1} ∧
      seamZeroFilledChart.target = {q | q.1 ∈ seamZeroAnnulus ∧ q.2 ≠ 0 ∧ q.2 ≠ -1} ∧
      seamSixChart.target = seamSixSet ∧
      seamSevenCableChart.target = seamSevenCableBlock) ∧
    (Disjoint seamOneChart.source seamTwoChart.source ∧
      Disjoint seamFourChart.source seamFiveChart.source ∧
      Disjoint slotOneFourChart.source slotOneSevenChart.source ∧
      Disjoint seamSixChart.source seamFourChart.source ∧
      Disjoint seamSixChart.source seamFiveChart.source) := by
  let M := canonicalRouteBSeamSlotFillingMasterAssembly
  refine ⟨⟨M.stationarySeamsSlots.seams_smooth.1.1,
      M.stationarySeamsSlots.seams_smooth.2.1.1,
      M.stationarySeamsSlots.seams_smooth.2.2.1.1,
      M.stationarySeamsSlots.seams_smooth.2.2.2.1,
      M.seamSixAndNodes.seamSix_smooth.1,
      M.seamSevenFillingCable.charts_smooth.2.2.1,
      M.seamZeroFillingSlots.charts_smooth.2.1,
      M.stationarySeamsSlots.slots_smooth.1.1,
      M.stationarySeamsSlots.slots_smooth.2.1⟩,
    ⟨M.seamZeroFillingSlots.target_transition.1,
      M.seamZeroFillingSlots.target_transition.2,
      M.seamSixAndNodes.seamSix_target,
      M.seamSevenFillingCable.cable_target_and_region.1⟩,
    ⟨M.stationarySeamsSlots.source_disjointness.1,
      M.stationarySeamsSlots.source_disjointness.2.1,
      M.stationarySeamsSlots.source_disjointness.2.2,
      M.seamSixAndNodes.seamSix_disjoint.1,
      M.seamSixAndNodes.seamSix_disjoint.2⟩⟩

/-- **Flagship Master Theorem 2 (Both Order-2 Exceptional Fibers, Geometric Sections,
Orbit Quotients & B/C Node-Frame Bridges)**:
Unifies `SeamSix`, `SeamSixSections`, `SeamSeven`, `SeamSevenSections`, `SeamSevenCable`, and
`NodeSlotCoordinates`:
1. Both seam 6 (over `B`) and seam 7 (over `C`) have exact order-2 exceptional fibers in
   `OSpace` with stabilizer `{1, -1}` and complete orbit-quotient classifications.
2. Their geometric sections satisfy `2x₁₀ = x₆ + mer₆` (seam 6) and `x₁₁ = x₇ + x₀`,
   `2x₁₁ = x₇ + mer₇` (seam 7), with explicit meridian disks bounding `(1, 0)` and exact
   `Circle.degree` winding tables `(0, 1, 2)`.
3. The `B`- and `C`-node frames absorb the bundle slit transitions, connect directly to
   `seamSixOrbit` on the inner `B`-node annulus and `‖w - 1‖ / (f - 2)` on the inner `C`-node
   annulus, and have outer-leg regular-fiber kernels `(2, 1)` at `B` and `(1, 1)` at `C`. -/
theorem routeB_two_exceptional_fibers_sections_and_orbits_theorem :
    (∀ (u : Circle) (w : ℂ) (hw : w ∈ baseEndAnnulus 0),
      seamSixCoreInO (seamSixCoreRotate u (seamSixCorePoint w hw)) =
        seamSixCoreInO (seamSixCorePoint w hw) ↔ (u : ℂ) = 1 ∨ (u : ℂ) = -1) ∧
    (∀ (u : Circle) (b : ℂ), 1 / 2 < ‖b‖ ∧ ‖b‖ < 2 →
      (seamSevenCableChart.symm (seamSevenRotate u (0, b)) =
        seamSevenCableChart.symm (0, b) ↔ (u : ℂ) = 1 ∨ (u : ℂ) = -1)) ∧
    (∀ (u : Circle) (q : seamSixCoreBlock),
      seamSixSlopePoint 1 1 u (seamSixSlopePoint 1 1 u q) =
        seamSixSlopePoint 1 0 u (seamSixCoreRotate u q)) ∧
    (∀ (u : Circle) (q : fillBlock),
      cornerSlopePoint 1 (-1) u q = seamSevenFillRotate u (cornerSlopePoint 0 1 u q) ∧
      cornerSlopePoint 1 (-1) u (cornerSlopePoint 1 (-1) u q) =
        cornerSlopePoint 1 0 u (seamSevenFillRotate u q)) ∧
    (∀ {p q : ℂ × ℂ}, p ∈ seamSixSet → q ∈ seamSixSet →
      ((∃ u : Circle, seamSixRotate u q = p) ↔
        ‖p.2‖ = ‖q.2‖ ∧ seamSixOrbit p = seamSixOrbit q)) ∧
    (∀ {p q : ℂ × ℂ}, p ∈ seamSevenCableBlock → q ∈ seamSevenCableBlock →
      ((∃ u : Circle, seamSevenRotate u q = p) ↔
        ‖p.2‖ = ‖q.2‖ ∧ seamSevenOrbitValue p = seamSevenOrbitValue q)) ∧
    (∀ {p : ℂ × ℂ}, p.2 ≠ 0 → ‖p.1‖ ≤ 3 / 2 →
      nodeOuterCoordinate 0 0 2 (nodeFrame 0 (fun w ↦ Complex.arg w / 2) p) =
        (‖p.2‖ : ℂ) / seamSixOrbit (p.1 * Complex.sqrt p.2, p.2)) ∧
    (∀ {p : ℂ × ℂ}, p.2 ≠ 1 → ‖p.1 - 2‖ ≤ 3 / 2 →
      nodeOuterCoordinate 2 1 1 (nodeFrame 2 (fun w ↦ Complex.arg (w - 1)) p) =
        (‖p.2 - 1‖ : ℂ) / (p.1 - 2)) := by
  let M := canonicalRouteBSeamSlotFillingMasterAssembly
  exact ⟨M.compatibilityAtlas.two_exceptional_fibers.1,
    M.compatibilityAtlas.two_exceptional_fibers.2,
    M.seamSixAndNodes.section_ten_and_disk.1,
    M.seamSevenFillingCable.section_eleven_and_disk.1,
    M.seamSixAndNodes.orbit_equivalence,
    M.seamSevenFillingCable.cable_orbit_quotient.1,
    M.seamSixAndNodes.node_orbit_bridges.1,
    M.seamSixAndNodes.node_orbit_bridges.2⟩

/-- **Flagship Master Theorem 3 (Complete Six-Slot Compatibility & `q`-Corner Filling Coherence
in `OSpace`)**:
Unifies all 15 leaf modules through exact pointwise chart equalities in `OSpace`:
- Stationary slots `1|4`, `1|7`, `2|4`, and `2|5` match `seamOneChart`, `seamTwoChart`,
  `seamFourChart`, `seamFiveChart`, `seamSevenProductChart`, and `seamSevenWeightedChart`
  without inserting any transition isotopy;
- Filled seam 0 slots `0|6` and `0|5` match `seamSixChart` and `seamFiveChart` explicitly;
- Across the filled `q`-corner (`s ∈ seamZeroFillBase`, including the core `s = 1`),
  `seamZeroFilledChart.symm (d, s) = seamSevenWeightedChart.symm (seamZeroFillCoordinates (d, s))`,
  all three core charts (`seamZeroFilledChart`, `seamSevenWeightedChart`, `seamSevenCableChart`)
  agree at `s = 1`, and `seamZeroFilledChart.symm ((u : ℂ)⁻¹ ^ 2 * d, 1) =
  seamSevenCableChart.symm (seamSevenRotate u (0, d / 4))` realizes `x₇ + 2x₀ = 0` directly in
  `OSpace`. -/
theorem routeB_all_slots_and_q_corner_filling_coherence_theorem :
    (∀ p ∈ (baseEndAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ),
      slotOneFourChart.symm p = seamOneChart.symm ((slotTranslation 3 0).symm p) ∧
      slotOneFourChart.symm p = seamFourChart.symm ((slotTranslation 3 0).symm p) ∧
      slotOneSevenChart.symm p = seamOneChart.symm (p.1 + 3, p.2 + 1) ∧
      slotOneSevenChart.symm p = seamSevenProductChart.symm (p.1 + 3, p.2 + 1) ∧
      slotOneSevenChart.symm p = seamSevenWeightedChart.symm (fillMap (p.1 + 3, p.2 + 1))) ∧
    (∀ p : ℂ × ℂ, p.1 ∈ seamTwoFiber → p.2 ∈ baseEndAnnulus 0 →
      seamFourChart.symm p = seamTwoChart.symm p) ∧
    (∀ p : ℂ × ℂ, p.1 ∈ seamTwoFiber → p.2 ∈ baseEndAnnulus 1 →
      seamFiveChart.symm p = seamTwoChart.symm p) ∧
    (∀ {d s : ℂ}, d ∈ seamZeroAnnulus → s ^ 2 ∈ baseEndAnnulus 0 →
      seamZeroFilledChart.symm (d, s) =
        seamSixChart.symm (s * (1 + seamZeroRadius s * d), s ^ 2)) ∧
    (∀ {d s : ℂ}, d ∈ seamZeroAnnulus → s ^ 2 ∈ baseEndAnnulus 1 → s.re < 0 →
      seamZeroFilledChart.symm (d, s) =
        seamFiveChart.symm (-(1 + seamZeroRadius s * d), s ^ 2)) ∧
    (∀ {d s : ℂ}, d ∈ seamZeroAnnulus → s ∈ seamZeroFillBase →
      seamZeroFilledChart.symm (d, s) =
        seamSevenWeightedChart.symm (seamZeroFillCoordinates (d, s))) ∧
    (∀ {d : ℂ}, d ∈ seamZeroAnnulus →
      seamZeroFilledChart.symm (d, 1) = seamSevenWeightedChart.symm (0, d / 4) ∧
      seamSevenWeightedChart.symm (0, d / 4) = seamSevenCableChart.symm (0, d / 4)) ∧
    (∀ (u : Circle) {d : ℂ}, d ∈ seamZeroAnnulus →
      seamZeroFilledChart.symm ((u : ℂ)⁻¹ ^ 2 * d, 1) =
        seamSevenCableChart.symm (seamSevenRotate u (0, d / 4))) := by
  let M := canonicalRouteBSeamSlotFillingMasterAssembly
  refine ⟨fun p hp ↦ ⟨(M.stationarySeamsSlots.slot_compatibilities.1 p hp).1,
      (M.stationarySeamsSlots.slot_compatibilities.1 p hp).2.1,
      (slotOneSeven_fourWay_eq hp).1,
      (M.seamSevenFillingCable.slotOneSeven_compat hp).1,
      (M.seamSevenFillingCable.slotOneSeven_compat hp).2⟩,
    M.stationarySeamsSlots.slot_compatibilities.2.1,
    M.stationarySeamsSlots.slot_compatibilities.2.2,
    M.seamZeroFillingSlots.filled_slots_BC.1,
    M.seamZeroFillingSlots.filled_slots_BC.2,
    M.seamZeroFillingSlots.filled_q_corner.1,
    fun hd ↦ seamZero_seamSeven_core_threeWay_eq hd,
    M.seamZeroFillingSlots.filled_q_corner.2⟩

end MasterAssembly

end ExoticS4.Paper.Manifold.RouteBSeamSlotFillingAssembly
