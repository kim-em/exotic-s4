import ExoticS4.Paper.Manifold.FiberWinding
import ExoticS4.Paper.Manifold.Corner
import Mathlib.Topology.PartitionOfUnity

/-!
# Gluing the fiber winding maps on the monodromic bundle

The real angle lift on each slit overlap permits a partition-of-unity
correction of the two circle-valued maps. It is supported on the overlap
and vanishes near the corner attachment (X l.467–475, 513–518, 569–581).
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff

namespace ExoticS4.OpenGlue

private def localAngle {M : Type} [TopologicalSpace M] (U : Set M) (r : C(M, ℝ))
    (d : C(U, ℝ)) (hU : IsOpen U) (hr : tsupport r ⊆ U) : C(M, ℝ) := by
  classical
  refine ⟨fun x ↦ if hx : x ∈ U then r x * d ⟨x, hx⟩ else 0, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ U
    · apply ContinuousOn.continuousAt _ (hU.mem_nhds hx)
      rw [continuousOn_iff_continuous_domRestrict]
      have he : U.domRestrict (fun x ↦ if hx : x ∈ U then r x * d ⟨x, hx⟩ else 0) =
          (fun y : U ↦ r y * d y) := by
        funext y
        exact dite_eq_left y.property
      rw [he]
      exact (r.continuous.comp continuous_subtypeVal).mul d.continuous
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      have hzero := notMem_tsupport_iff_eventuallyEq.mp (fun hs ↦ hx (hr hs))
      filter_upwards [hzero] with y hy
      change r y = 0 at hy
      by_cases hyU : y ∈ U <;> simp [hyU, hy]

private theorem localAngle_apply {M : Type} [TopologicalSpace M] {U : Set M} (r : C(M, ℝ))
    (d : C(U, ℝ)) (hU : IsOpen U) (hr : tsupport r ⊆ U) {x : M} (hx : x ∈ U) :
    localAngle U r d hU hr x = r x * d ⟨x, hx⟩ := by
  exact dite_eq_left hx

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  (e : OpenPartialHomeomorph M N)

/-- The two open pieces used for a partition of unity on an attachment. -/
def circleCover (i : Fin 2) : Set (OpenGlue e) :=
  if i = 0 then range (inl e) else range (inr e)

private theorem isOpen_circleCover (i : Fin 2) : IsOpen (circleCover e i) := by
  unfold circleCover
  split
  · exact isOpenEmbedding_inl.isOpen_range
  · exact isOpenEmbedding_inr.isOpen_range

private theorem circleCover_covers : (univ : Set (OpenGlue e)) ⊆ ⋃ i, circleCover e i := by
  intro x hx
  have := (range_inl_union_range_inr (e := e)).symm ▸ hx
  rcases this with hx | hx
  · exact mem_iUnion_of_mem 0 (by simpa [circleCover] using hx)
  · exact mem_iUnion_of_mem 1 (by simpa [circleCover] using hx)

variable (ρ : PartitionOfUnity (Fin 2) (OpenGlue e) univ)
  (hρ : ρ.IsSubordinate (circleCover e))

private theorem circleCover_weight_sum (x : OpenGlue e) : ρ 0 x + ρ 1 x = 1 := by
  simpa only [finsum_eq_sum_of_fintype, Fin.sum_univ_two] using ρ.sum_eq_one (mem_univ x)

private def leftWeight : C(M, ℝ) := (ρ 1).comp ⟨inl e, continuous_inl⟩

private def rightWeight : C(N, ℝ) := (ρ 0).comp ⟨inr e, continuous_inr⟩

include hρ in
private theorem leftWeight_support : tsupport (leftWeight e ρ) ⊆ e.source := by
  rw [← inl_preimage_range_inr]
  exact (tsupport_comp_subset_preimage (ρ 1) continuous_inl).trans
    (preimage_mono (by simpa [circleCover] using hρ 1))

include hρ in
private theorem rightWeight_support : tsupport (rightWeight e ρ) ⊆ e.target := by
  rw [← inr_preimage_range_inl]
  exact (tsupport_comp_subset_preimage (ρ 0) continuous_inr).trans
    (preimage_mono (by simpa [circleCover] using hρ 0))

variable (d : C(e.source, ℝ))

/-- The real correction supported on the left chart's overlap. -/
def circleLeftAngle : C(M, ℝ) :=
  localAngle e.source (leftWeight e ρ) d e.open_source (leftWeight_support e ρ hρ)

/-- The real correction supported on the right chart's overlap. -/
def circleRightAngle : C(N, ℝ) :=
  localAngle e.target (rightWeight e ρ)
    (-(d.comp e.toHomeomorphSourceTarget.symm.toContinuousMap)) e.open_target
    (rightWeight_support e ρ hρ)

private theorem circleAngle_difference {x : M} (hx : x ∈ e.source) :
    circleLeftAngle e ρ hρ d x - circleRightAngle e ρ hρ d (e x) = d ⟨x, hx⟩ := by
  rw [circleLeftAngle, localAngle_apply _ _ _ _ hx, circleRightAngle,
    localAngle_apply _ _ _ _ (e.map_source hx)]
  have he : e.toHomeomorphSourceTarget.symm ⟨e x, e.map_source hx⟩ = ⟨x, hx⟩ :=
    e.toHomeomorphSourceTarget.symm_apply_apply ⟨x, hx⟩
  change ρ 1 (inl e x) * d ⟨x, hx⟩ -
    ρ 0 (inr e (e x)) * -(d (e.toHomeomorphSourceTarget.symm ⟨e x, _⟩)) = _
  rw [he, ← inl_eq_inr hx]
  linear_combination (d ⟨x, hx⟩) * circleCover_weight_sum e ρ (inl e x)

variable (p : C(M, Circle)) (q : C(N, Circle))
  (h : ∀ x (hx : x ∈ e.source), Circle.exp (d ⟨x, hx⟩) = q (e x) / p x)

include h in
private theorem circleGlue_agree (x : M) (hx : x ∈ e.source) :
    q (e x) * Circle.exp (circleRightAngle e ρ hρ d (e x)) =
    p x * Circle.exp (circleLeftAngle e ρ hρ d x) := by
  have hq' : q (e x) = p x * Circle.exp (d ⟨x, hx⟩) := by
    rw [h]
    rw [mul_comm (p x), div_mul_cancel]
  rw [hq', mul_assoc, ← Circle.exp_add, ← circleAngle_difference e ρ hρ d hx, sub_add_cancel]

/-- Glue two circle maps whose ratio on the overlap has a continuous real
angle lift. The correction is allocated using the two subordinate weights. -/
def circleGlue : C(OpenGlue e, Circle) :=
  ⟨lift (fun x ↦ p x * Circle.exp (circleLeftAngle e ρ hρ d x))
      (fun y ↦ q y * Circle.exp (circleRightAngle e ρ hρ d y))
      (circleGlue_agree e ρ hρ d p q h),
    continuous_lift (circleGlue_agree e ρ hρ d p q h)
      (p.continuous.mul (Circle.exp.continuous.comp (circleLeftAngle e ρ hρ d).continuous))
      (q.continuous.mul (Circle.exp.continuous.comp (circleRightAngle e ρ hρ d).continuous))⟩

end ExoticS4.OpenGlue

namespace ExoticS4.KnotBar

open ExoticS4.OpenGlue

private instance bundleSecondCountable : SecondCountableTopology (OpenGlue bundleGlue) :=
  IsOpenQuotientMap.secondCountableTopology
    ⟨mk_surjective, isQuotientMap_mk.continuous, isOpenMap_mk⟩

private instance bundleT2 : T2Space (OpenGlue bundleGlue) := inferInstanceAs (T2Space BundleSpace)

private instance bundleLocallyCompact : LocallyCompactSpace (OpenGlue bundleGlue) :=
  (show LocallyCompactSpace BundleSpace from ChartedSpace.locallyCompactSpace (ℂ × ℂ) BundleSpace)

private theorem bundlePartition_exists :
    ∃ ρ : PartitionOfUnity (Fin 2) (OpenGlue bundleGlue) univ,
      ρ.IsSubordinate (circleCover bundleGlue) :=
  PartitionOfUnity.exists_isSubordinate isClosed_univ (circleCover bundleGlue)
    (isOpen_circleCover bundleGlue) (circleCover_covers bundleGlue)

private def bundlePartition : PartitionOfUnity (Fin 2) (OpenGlue bundleGlue) univ :=
  bundlePartition_exists.choose

private theorem bundlePartition_subordinate :
    bundlePartition.IsSubordinate (circleCover bundleGlue) :=
  bundlePartition_exists.choose_spec

private def fiberA : C(blockA, WindingFiber) :=
  ⟨fun p ↦ ⟨p.val.1, p.property.1⟩, (continuous_fst.comp continuous_subtypeVal).subtype_mk _⟩

private def fiberB : C(blockB, WindingFiber) :=
  ⟨fun p ↦ ⟨p.val.1, p.property.1⟩, (continuous_fst.comp continuous_subtypeVal).subtype_mk _⟩

private def overlapCoordinates : C(bundleGlue.source, ↥overlapSet) :=
  ⟨fun x ↦ ⟨x.val.val, x.property⟩,
    (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩

private def fiberAngle (k : FiberWindingPunctures) : C(bundleGlue.source, ℝ) :=
  k.overlapAngle.comp overlapCoordinates

private theorem fiberAngle_exp (k : FiberWindingPunctures) (x : blockA)
    (hx : x ∈ bundleGlue.source) :
    Circle.exp (fiberAngle k ⟨x, hx⟩) =
      (k.phase.comp fiberB) (bundleGlue x) / (k.phase.comp fiberA) x := by
  have hb : fiberB (bundleGlue x) =
      ⟨pw (-1) x.val.2 x.val.1, pw_notMem_punctures (.inr rfl) _ x.property.1⟩ :=
    Subtype.ext (congrArg Prod.fst (bundleGlue_apply hx))
  rw [ContinuousMap.comp_apply, hb]
  exact k.exp_overlapAngle (overlapCoordinates ⟨x, hx⟩)

/-- The two circle-valued fiber windings on the actual monodromic bundle
before corner filling (X l.467–475, 569–574). -/
def bundleFiberWinding (k : FiberWindingPunctures) : C(BundleSpace, Circle) :=
  circleGlue bundleGlue bundlePartition bundlePartition_subordinate (fiberAngle k)
    (k.phase.comp fiberA) (k.phase.comp fiberB) (fiberAngle_exp k)

private def bundleAngleA (k : FiberWindingPunctures) : C(blockA, ℝ) :=
  circleLeftAngle bundleGlue bundlePartition bundlePartition_subordinate (fiberAngle k)

/-- On the A slit chart the glued map differs from the fiber phase by the
exponential of a continuous real angle. -/
theorem bundleFiberWinding_inl (k : FiberWindingPunctures) (x : blockA) :
    bundleFiberWinding k (OpenGlue.inl bundleGlue x) =
      k.phase (fiberA x) * Circle.exp (bundleAngleA k x) := rfl

theorem bundleAngleA_zero_nearCorner (k : FiberWindingPunctures) (x : blockA)
    (hw : 1 / 2 < x.val.2.re) (hf : ‖x.val.1 - 1‖ < 1 / 8) :
    bundleAngleA k x = 0 := by
  by_cases hx : x ∈ bundleGlue.source
  · unfold bundleAngleA circleLeftAngle
    rw [localAngle_apply _ _ _ _ hx, show fiberAngle k ⟨x, hx⟩ = 0 from
      k.overlapAngle_zero_nearCorner (overlapCoordinates ⟨x, hx⟩) hw hf, mul_zero]
  · exact dite_eq_right hx

private theorem nearCorner_bounds {p : ℂ × ℂ} (h₁ : p.2 ≠ 1) (h : fillMap p ∈ fillSet) :
    1 / 2 < p.2.re ∧ ‖p.1 - 1‖ < 1 / 8 := by
  obtain ⟨hf, -, hw⟩ := norm_sub_one_of_fillMap_mem h₁ h
  have hle := Complex.abs_re_le_norm (p.2 - 1)
  rw [Complex.sub_re, Complex.one_re, abs_le] at hle
  exact ⟨by linarith [hle.1], hf⟩

/-- On the left part of the corner overlap the glued winding is exactly
the unmodified fiber phase (X l.513–518). -/
theorem bundleFiberWinding_inl_fillA (k : FiberWindingPunctures) (x : blockA)
    (hx : x ∈ fillA.source) :
    bundleFiberWinding k (OpenGlue.inl bundleGlue x) = k.phase (fiberA x) := by
  obtain ⟨hw, hf⟩ := nearCorner_bounds hx.2.1 hx.2.2
  rw [bundleFiberWinding_inl, bundleAngleA_zero_nearCorner k x hw hf, Circle.exp_zero, mul_one]

private def bundleAngleB (k : FiberWindingPunctures) : C(blockB, ℝ) :=
  circleRightAngle bundleGlue bundlePartition bundlePartition_subordinate (fiberAngle k)

/-- On the right part of the corner overlap the glued winding is exactly
the unmodified fiber phase (X l.513–518). -/
theorem bundleFiberWinding_inr_fillB (k : FiberWindingPunctures) (y : blockB)
    (hy : y ∈ fillB.source) :
    bundleFiberWinding k (OpenGlue.inr bundleGlue y) = k.phase (fiberB y) := by
  change k.phase (fiberB y) * Circle.exp (bundleAngleB k y) = _
  suffices bundleAngleB k y = 0 by rw [this, Circle.exp_zero, mul_one]
  by_cases hs : y ∈ bundleGlue.target
  · let x := bundleGlue.symm y
    have hx : x ∈ bundleGlue.source := bundleGlue.symm.map_source hs
    have hxy : bundleGlue x = y := bundleGlue.right_inv hs
    have hxFill : x ∈ fillA.source := (fill_hsrc x hx).mpr (hxy.symm ▸ hy)
    obtain ⟨hw, hf⟩ := nearCorner_bounds hxFill.2.1 hxFill.2.2
    have hx' : bundleGlue.toHomeomorphSourceTarget.symm ⟨y, hs⟩ = ⟨x, hx⟩ := rfl
    unfold bundleAngleB circleRightAngle
    rw [localAngle_apply _ _ _ _ hs]
    change _ * -(fiberAngle k (bundleGlue.toHomeomorphSourceTarget.symm ⟨y, hs⟩)) = 0
    rw [hx', show fiberAngle k ⟨x, hx⟩ = 0 from
      k.overlapAngle_zero_nearCorner (overlapCoordinates ⟨x, hx⟩) hw hf, neg_zero, mul_zero]
  · exact dite_eq_right hs

private theorem circlePhase_mul (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    PantsShear.circlePhase (a * b) (mul_ne_zero ha hb) =
      PantsShear.circlePhase a ha * PantsShear.circlePhase b hb := by
  apply Circle.ext
  change PantsShear.phase (a * b) = PantsShear.phase a * PantsShear.phase b
  simp [PantsShear.phase, Complex.ofReal_mul, mul_div_mul_comm]

private def fillShift (p : fillBlock) : ℂ := (p.val.1 : ℂ) ^ 2 * p.val.2

private theorem fillShift_norm (p : fillBlock) : ‖fillShift p‖ < 1 / 8 := by
  have ha : ‖p.val.1‖ < 1 / 4 := p.property.1
  have hb : ‖p.val.2‖ < 2 := p.property.2.2
  rw [fillShift, norm_mul, norm_pow]
  calc
    ‖p.val.1‖ ^ 2 * ‖p.val.2‖ ≤ (1 / 4) ^ 2 * ‖p.val.2‖ :=
      mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg p.val.1]) (norm_nonneg _)
    _ < 1 / 8 := by nlinarith

private theorem fillShift_add_ne (p : fillBlock) : 2 + fillShift p ≠ 0 := by
  intro h
  have he : fillShift p = -2 := eq_neg_of_add_eq_zero_right h
  have hn := fillShift_norm p
  norm_num [he] at hn

private theorem fillShift_sub_ne (p : fillBlock) : fillShift p - 2 ≠ 0 := by
  intro h
  have hn := fillShift_norm p
  norm_num [sub_eq_zero.mp h] at hn

private theorem fillBeta_ne_zero (p : fillBlock) : p.val.2 ≠ 0 := by
  intro h
  have hb := p.property.2.1
  norm_num [h] at hb

private def fillWindValue (k : FiberWindingPunctures) (p : fillBlock) : ℂ :=
  match k with
  | .exchanged => (2 + fillShift p) * p.val.2
  | .fixed => fillShift p - 2

private theorem fillWindValue_ne_zero (k : FiberWindingPunctures) (p : fillBlock) :
    fillWindValue k p ≠ 0 := by
  cases k
  · exact mul_ne_zero (fillShift_add_ne p) (fillBeta_ne_zero p)
  · exact fillShift_sub_ne p

private def fillWind (k : FiberWindingPunctures) : C(fillBlock, Circle) :=
  ⟨fun p ↦ PantsShear.circlePhase (fillWindValue k p) (fillWindValue_ne_zero k p),
    (PantsShear.contDiffOn_phase.continuousOn.comp_continuous
      (by cases k <;> unfold fillWindValue fillShift <;> fun_prop)
      (fillWindValue_ne_zero k)).subtype_mk _⟩

private def baseCPhase : C(BundleSpace, Circle) :=
  let hc : ∀ x : BundleSpace, BundleSpace.proj x - 1 ≠ 0 := fun x ↦ sub_ne_zero.mpr
    (show BundleSpace.proj x ∈ {w : ℂ | w ≠ 0 ∧ w ≠ 1} by
      rw [← BundleSpace.range_proj]
      exact mem_range_self x).2
  ⟨fun x ↦ PantsShear.circlePhase (BundleSpace.proj x - 1) (hc x),
    (PantsShear.contDiffOn_phase.continuousOn.comp_continuous
      (BundleSpace.continuous_proj.sub continuous_const) hc).subtype_mk _⟩

private def removeCornerWinding (k : FiberWindingPunctures) (d u : Circle) : Circle :=
  match k with
  | .exchanged => u / d ^ 2
  | .fixed => u

private def bundleWindForFill (k : FiberWindingPunctures) : C(BundleSpace, Circle) :=
  ⟨fun x ↦ removeCornerWinding k (baseCPhase x) (bundleFiberWinding k x),
    by
      cases k <;> unfold removeCornerWinding
      · exact (bundleFiberWinding _).continuous.div' (baseCPhase.continuous.pow 2)
      · exact (bundleFiberWinding _).continuous⟩

private theorem fillWind_agrees_coords (k : FiberWindingPunctures) (p : ℂ × ℂ)
    (hf : p.1 ∉ punctures) (hw : p.2 ≠ 1) (hp : fillMap p ∈ fillSet) :
    fillWind k ⟨fillMap p, hp⟩ =
      removeCornerWinding k (PantsShear.circlePhase (p.2 - 1) (sub_ne_zero.mpr hw))
        (k.phase ⟨p.1, hf⟩) := by
  let q : fillBlock := ⟨fillMap p, hp⟩
  have hq := congrArg Prod.fst (fillInv_fillMap hw)
  change 1 + fillShift q = p.1 at hq
  have hα : q.val.1 = p.2 - 1 := rfl
  have hf₁ : p.1 - 1 = (p.2 - 1) ^ 2 * q.val.2 := by
    rw [← hq, fillShift, hα, add_sub_cancel_left]
  have hα₀ : p.2 - 1 ≠ 0 := sub_ne_zero.mpr hw
  cases k
  · have heq : (p.1 + 1) * (p.1 - 1) = fillWindValue .exchanged q * (p.2 - 1) ^ 2 := by
      rw [hf₁, ← hq, fillWindValue]
      ring
    have hwind : (p.1 + 1) * (p.1 - 1) ≠ 0 := by
      rw [heq]
      exact mul_ne_zero (fillWindValue_ne_zero .exchanged q) (pow_ne_zero 2 hα₀)
    rw [FiberWindingPunctures.phase_exchanged_eq _ hwind]
    have he : PantsShear.circlePhase ((p.1 + 1) * (p.1 - 1)) hwind =
        PantsShear.circlePhase (fillWindValue .exchanged q) (fillWindValue_ne_zero .exchanged q) *
          PantsShear.circlePhase (p.2 - 1) hα₀ ^ 2 := by
      apply Circle.ext
      change PantsShear.phase ((p.1 + 1) * (p.1 - 1)) = _
      rw [heq]
      have hc := circlePhase_mul (fillWindValue .exchanged q) ((p.2 - 1) ^ 2)
        (fillWindValue_ne_zero .exchanged q) (pow_ne_zero 2 hα₀)
      have hc' := circlePhase_mul (p.2 - 1) (p.2 - 1) hα₀ hα₀
      have he' : PantsShear.circlePhase ((p.2 - 1) ^ 2) (pow_ne_zero 2 hα₀) =
          PantsShear.circlePhase (p.2 - 1) hα₀ ^ 2 := by
        simpa only [pow_two] using hc'
      rw [he'] at hc
      exact congrArg (fun u : Circle ↦ (u : ℂ)) hc
    rw [he]
    exact (mul_div_cancel_right _ _).symm
  · have heq : p.1 - 3 = fillWindValue .fixed q := by rw [← hq, fillWindValue]; ring
    have hn : p.1 - 3 ≠ 0 := by rw [heq]; exact fillWindValue_ne_zero .fixed q
    rw [FiberWindingPunctures.phase_fixed_eq _ hn]
    apply Circle.ext
    change PantsShear.phase (fillWindValue .fixed q) = PantsShear.phase (p.1 - 3)
    rw [heq]

private theorem fillWind_agrees (k : FiberWindingPunctures) (x : BundleSpace)
    (hx : x ∈ fillGlue.source) : fillWind k (fillGlue x) = bundleWindForFill k x := by
  rw [fillGlue, OpenGlue.partialHomeomorph_source] at hx
  rcases hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · have h : fillGlue (OpenGlue.inl bundleGlue p) = fillA p :=
      OpenGlue.partialHomeomorph_inl fillA fillB fill_hagree fill_hinj hp
    rw [h]
    change fillWind k (fillA p) = removeCornerWinding k _ (bundleFiberWinding k _)
    rw [bundleFiberWinding_inl_fillA k p hp]
    have hq : fillA p = ⟨fillMap p, hp.2.2⟩ := Subtype.ext (fillA_apply hp)
    rw [hq]
    exact fillWind_agrees_coords k p p.property.1 hp.2.1 hp.2.2
  · have h : fillGlue (OpenGlue.inr bundleGlue p) = fillB p :=
      OpenGlue.partialHomeomorph_inr fillA fillB fill_hagree fill_hinj hp
    rw [h]
    change fillWind k (fillB p) = removeCornerWinding k _ (bundleFiberWinding k _)
    rw [bundleFiberWinding_inr_fillB k p hp]
    have hq : fillB p = ⟨fillMap p, hp.2.2⟩ := Subtype.ext (fillB_apply hp)
    rw [hq]
    exact fillWind_agrees_coords k p p.property.1 hp.2.1 hp.2.2

/-- The two fiber windings on the corner-filled core. The exchanged-puncture
phase is divided by the square of the C-base phase, cancelling the order two
of the meridian of the actual corner disk (X l.513–518, 571–574). -/
def coreFiberWinding (k : FiberWindingPunctures) : C(OSpace, Circle) :=
  ⟨OpenGlue.lift (bundleWindForFill k) (fillWind k) (fillWind_agrees k),
    OpenGlue.continuous_lift (fillWind_agrees k)
      (bundleWindForFill k).continuous (fillWind k).continuous⟩

private def fiberAtMark : C(WindingFiber, blockA) :=
  ⟨fun z ↦ ⟨(z, wUL), z.property, wUL_mem⟩,
    (continuous_subtypeVal.prodMk continuous_const).subtype_mk _⟩

/-- The fiber over the Table 1 mark, included in the actual filled core. -/
def markedFiberInCore : C(WindingFiber, OSpace) :=
  ⟨fun z ↦ OpenGlue.inl fillGlue (OpenGlue.inl bundleGlue (fiberAtMark z)),
    OpenGlue.continuous_inl.comp (OpenGlue.continuous_inl.comp fiberAtMark.continuous)⟩

theorem markedFiberInCore_apply (z : WindingFiber) :
    markedFiberInCore z = OpenGlue.inl fillGlue (ptA ((z : ℂ), wUL)) := by
  rw [ptA_of_mem ⟨z.property, wUL_mem⟩]
  rfl

private def cPhaseAtMark : Circle :=
  PantsShear.circlePhase (wUL - 1) (sub_ne_zero.mpr (fun h ↦ one_notMem_baseA (h ▸ wUL_mem)))

private def windingAngleAtMark (k : FiberWindingPunctures) : C(WindingFiber, ℝ) :=
  (bundleAngleA k).comp fiberAtMark -
    .const _ (match k with | .exchanged => 2 * Complex.arg cPhaseAtMark | .fixed => 0)

private theorem coreFiberWinding_atMark (k : FiberWindingPunctures) (z : WindingFiber) :
    coreFiberWinding k (markedFiberInCore z) =
      k.phase z * Circle.exp (windingAngleAtMark k z) := by
  change removeCornerWinding k cPhaseAtMark
    (bundleFiberWinding k (OpenGlue.inl bundleGlue (fiberAtMark z))) = _
  rw [bundleFiberWinding_inl]
  have hz : fiberA (fiberAtMark z) = z := rfl
  rw [hz]
  cases k
  · change _ * _ / cPhaseAtMark ^ 2 =
      _ * Circle.exp (bundleAngleA .exchanged (fiberAtMark z) - 2 * Complex.arg cPhaseAtMark)
    rw [Circle.exp_sub, two_mul, Circle.exp_add, Circle.exp_arg, ← pow_two, mul_div_assoc]
  · change _ * _ = _ * Circle.exp (bundleAngleA .fixed (fiberAtMark z) - 0)
    rw [sub_zero]

/-- For loops in the marked fiber, the global winding maps compute the
degrees of the original fiber phases. The interpolating change lifts to
a real angle, including the constant phase of the base at the mark. -/
theorem degree_coreFiberWinding (k : FiberWindingPunctures) {z : WindingFiber} (γ : Path z z) :
    Circle.degree ((γ.map markedFiberInCore.continuous).map (coreFiberWinding k).continuous) =
      Circle.degree (γ.map k.phase.continuous) := by
  let θ := (windingAngleAtMark k).comp γ.toContinuousMap
  let η := γ.map (Circle.exp.comp (windingAngleAtMark k)).continuous
  have hη : Circle.degree η = 0 :=
    Circle.degree_eq_of_sub_eq η θ.continuous (fun _ ↦ rfl) (by simp [θ])
  calc
    _ = Circle.degree ((γ.map k.phase.continuous).mul η) :=
      Circle.degree_congr _ _ (fun t ↦ coreFiberWinding_atMark k (γ t))
    _ = _ := by rw [Circle.degree_mul, hη, add_zero]

end ExoticS4.KnotBar
