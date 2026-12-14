import ExoticS4.Lib.HomotopySphere.Finiteness
import ExoticS4.Paper.Manifold.PlanarHandlebodyGapCutIncidence
import ExoticS4.Paper.Manifold.PlanarHandlebodyBoundaryEuler
import ExoticS4.Paper.Manifold.PantsCollarEuler

/-! # Euler characteristic of the cut planar handlebody boundary

The compact cut is a deformation retract of the open complement of the original
cuff circles. The excised annuli and the overlaps have Euler characteristic zero
(X 1489–1496).
-/

open Function Set Topology
open OAI.AlgebraicTopology.AugmentedSingular
open scoped unitInterval ContinuousMap BigOperators

noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

private def gapCuff {n : ℕ} (e : Pants.Edge n) : C(Circle, Boundary (Pants.genus n)) :=
  ⟨drawingGapCuff e, (drawingGapCuff_smooth e).continuous⟩

private def cuffComplement (n : ℕ) : Set (Boundary (Pants.genus n)) :=
  (⋃ e : Pants.Edge n, range (gapCuff e))ᶜ

private theorem isOpen_cuffComplement (n : ℕ) : IsOpen (cuffComplement n) :=
  (isClosed_iUnion_of_finite fun e ↦ isCompact_range (gapCuff (n := n) e).continuous |>.isClosed
    ).isOpen_compl

private def gapCollar {n : ℕ} (e : Pants.Edge n) :
    OpenPartialHomeomorph (Circle × ℝ) (Boundary (Pants.genus n)) :=
  (drawingGapCollar e).toOpenPartialHomeomorph

private theorem gapCollar_source {n : ℕ} (e : Pants.Edge n) : (gapCollar e).source = univ :=
  drawingGapCollar_source e

private theorem gapCollar_zero {n : ℕ} (e : Pants.Edge n) (u : Circle) :
    gapCollar e (u, 0) = gapCuff e u := drawingGapCollar_zero e u

private theorem gapCollar_mem_target {n : ℕ} (e : Pants.Edge n) (p : Circle × ℝ) :
    gapCollar e p ∈ (gapCollar e).target :=
  (gapCollar e).map_source (gapCollar_source e ▸ trivial)

private theorem cut_subset_cuffComplement (n : ℕ) : drawingGapCut n ⊆ cuffComplement n := by
  intro x hx h
  obtain ⟨e, u, he⟩ := mem_iUnion.mp h
  apply hx (mem_iUnion_of_mem e _)
  exact ⟨(u, 0), ⟨trivial, by norm_num⟩, (gapCollar_zero e u).trans he⟩

private theorem gapCollar_mem_cuffComplement_iff {n : ℕ} (e : Pants.Edge n)
    (p : Circle × ℝ) : gapCollar e p ∈ cuffComplement n ↔ p.2 ≠ 0 := by
  constructor
  · intro hx hz
    exact hx (mem_iUnion_of_mem e ⟨p.1, by rw [← gapCollar_zero, ← hz]⟩)
  · intro hp hx
    obtain ⟨f, u, hu⟩ := mem_iUnion.mp hx
    rw [← gapCollar_zero] at hu
    have hef : f = e := by
      by_contra h
      exact (disjoint_left.mp (drawingGapCollars_pairwise_disjoint n h))
        (gapCollar_mem_target f (u, 0)) (hu.symm ▸ gapCollar_mem_target e p)
    subst f
    exact hp (congrArg Prod.snd
      (((gapCollar e).isOpenEmbedding (gapCollar_source e)).injective hu).symm)

private def clippedDepth (t : ℝ) : ℝ := if 0 < t then max t 1 else min t (-1)

private theorem clippedDepth_eq_self {t : ℝ} (h : t ∉ Ioo (-1 : ℝ) 1) : clippedDepth t = t := by
  rcases not_and_or.mp h with hl | hr
  · have hle : t ≤ -1 := le_of_not_gt hl
    simp [clippedDepth, show ¬ 0 < t by linarith, min_eq_left hle]
  · have hge : 1 ≤ t := le_of_not_gt hr
    simp [clippedDepth, show 0 < t by linarith, max_eq_left hge]

private theorem clippedDepth_notMem_Ioo (t : ℝ) : clippedDepth t ∉ Ioo (-1 : ℝ) 1 := by
  by_cases h : 0 < t
  · exact fun ht ↦ (le_max_right t 1).not_gt
      (by simpa only [clippedDepth, ite_eq_left h] using ht.2)
  · exact fun ht ↦ (min_le_right t (-1)).not_gt
      (by simpa only [clippedDepth, ite_eq_right h] using ht.1)

private theorem continuousAt_clippedDepth {t : ℝ} (ht : t ≠ 0) : ContinuousAt clippedDepth t := by
  rcases lt_or_gt_of_ne ht with ht | ht
  · apply ContinuousAt.congr (continuousAt_id.min (continuousAt_const (y := (-1 : ℝ))))
    filter_upwards [isOpen_Iio.mem_nhds (show t ∈ Iio (0 : ℝ) from ht)] with s hs using
      (ite_eq_right (not_lt_of_gt hs) : clippedDepth s = min s (-1)).symm
  · apply ContinuousAt.congr (continuousAt_id.max (continuousAt_const (y := (1 : ℝ))))
    filter_upwards [isOpen_Ioi.mem_nhds (show t ∈ Ioi (0 : ℝ) from ht)] with s hs using
      (ite_eq_left hs : clippedDepth s = max s 1).symm

private def collarDeform (s : I) (p : Circle × ℝ) : Circle × ℝ :=
  (p.1, (1 - (s : ℝ)) * p.2 + (s : ℝ) * clippedDepth p.2)

private theorem collarDeform_depth_ne_zero (s : I) {p : Circle × ℝ} (hp : p.2 ≠ 0) :
    (collarDeform s p).2 ≠ 0 := by
  rcases lt_or_gt_of_ne hp with h | h
  · have hclip : clippedDepth p.2 ≤ p.2 := by
      simpa only [clippedDepth, ite_eq_right (not_lt_of_gt h)] using min_le_left p.2 (-1)
    have hle : (collarDeform s p).2 ≤ p.2 := by
      dsimp [collarDeform]
      nlinarith [mul_nonneg s.property.1 (sub_nonneg.mpr hclip)]
    exact (hle.trans_lt h).ne
  · have hclip : p.2 ≤ clippedDepth p.2 := by
      simpa only [clippedDepth, ite_eq_left h] using le_max_left p.2 1
    have hle : p.2 ≤ (collarDeform s p).2 := by
      dsimp [collarDeform]
      nlinarith [mul_nonneg s.property.1 (sub_nonneg.mpr hclip)]
    exact (h.trans_le hle).ne'

private theorem collarDeform_eq_self (s : I) {p : Circle × ℝ}
    (hp : p.2 ∉ Ioo (-1 : ℝ) 1) : collarDeform s p = p := by
  apply Prod.ext
  · rfl
  · change (1 - (s : ℝ)) * p.2 + (s : ℝ) * clippedDepth p.2 = p.2
    rw [clippedDepth_eq_self hp]
    ring

private def cutDeform {n : ℕ} (s : I) (x : Boundary (Pants.genus n)) :
    Boundary (Pants.genus n) := by
  classical
  exact if h : ∃ e : Pants.Edge n, x ∈ (gapCollar e).target then
    gapCollar h.choose (collarDeform s ((gapCollar h.choose).symm x))
  else x

private theorem cutDeform_in_collar {n : ℕ} (s : I) (e : Pants.Edge n)
    {x : Boundary (Pants.genus n)} (he : x ∈ (gapCollar e).target) :
    cutDeform (n := n) s x = gapCollar e (collarDeform s ((gapCollar e).symm x)) := by
  classical
  have h : ∃ f : Pants.Edge n, x ∈ (gapCollar f).target := ⟨e, he⟩
  have heq : h.choose = e := by
    by_contra hne
    exact (disjoint_left.mp (drawingGapCollars_pairwise_disjoint n hne)) h.choose_spec he
  simp [cutDeform, h, heq]

private theorem cutDeform_fixed {n : ℕ} (s : I) {x : Boundary (Pants.genus n)}
    (hx : x ∈ drawingGapCut n) : cutDeform (n := n) s x = x := by
  classical
  by_cases h : ∃ e : Pants.Edge n, x ∈ (gapCollar e).target
  · obtain ⟨e, he⟩ := h
    have hpre : (gapCollar e).symm x ∈ drawingGapCollar e ⁻¹' drawingGapCut n := by
      change gapCollar e ((gapCollar e).symm x) ∈ drawingGapCut n
      rwa [(gapCollar e).right_inv he]
    rw [drawingGapCollar_preimage_cut] at hpre
    rw [cutDeform_in_collar s e he, collarDeform_eq_self s hpre.2, (gapCollar e).right_inv he]
  · simp [cutDeform, h]

private theorem cutDeform_mem_cuffComplement {n : ℕ} (s : I) (x : cuffComplement n) :
    cutDeform (n := n) s x.val ∈ cuffComplement n := by
  classical
  by_cases h : ∃ e : Pants.Edge n, x.val ∈ (gapCollar e).target
  · obtain ⟨e, he⟩ := h
    have hp : ((gapCollar e).symm x.val).2 ≠ 0 :=
      (gapCollar_mem_cuffComplement_iff e _).mp
        (by rw [(gapCollar e).right_inv he]; exact x.property)
    rw [cutDeform_in_collar s e he, gapCollar_mem_cuffComplement_iff]
    exact collarDeform_depth_ne_zero s hp
  · rw [cutDeform, dite_eq_right h]
    exact x.property

private theorem interior_cut_of_not_mem_collar {n : ℕ} {x : Boundary (Pants.genus n)}
    (h : ¬ ∃ e : Pants.Edge n, x ∈ (gapCollar e).target) : x ∈ interior (drawingGapCut n) := by
  have hn : x ∉ frontier (drawingGapCut n) := by
    rw [drawingGapCut_frontier]
    rintro hx
    obtain ⟨e, p, -, rfl⟩ := mem_iUnion.mp hx
    exact h ⟨e, gapCollar_mem_target e p⟩
  have hx : x ∈ drawingGapCut n := by
    intro hx
    obtain ⟨e, p, -, rfl⟩ := mem_iUnion.mp hx
    exact h ⟨e, gapCollar_mem_target e p⟩
  by_contra hi
  exact hn ⟨subset_closure hx, hi⟩

private theorem cutDeform_one_mem_cut {n : ℕ} (x : cuffComplement n) :
    cutDeform (n := n) 1 x.val ∈ drawingGapCut n := by
  classical
  by_cases h : ∃ e : Pants.Edge n, x.val ∈ (gapCollar e).target
  · obtain ⟨e, he⟩ := h
    rw [cutDeform_in_collar 1 e he]
    change collarDeform 1 ((gapCollar e).symm x.val) ∈ drawingGapCollar e ⁻¹' drawingGapCut n
    rw [drawingGapCollar_preimage_cut]
    exact ⟨trivial, by
      simpa [collarDeform] using clippedDepth_notMem_Ioo ((gapCollar e).symm x.val).2⟩
  · simpa [cutDeform, h] using interior_subset (interior_cut_of_not_mem_collar h)

private theorem cutDeform_zero {n : ℕ} (x : Boundary (Pants.genus n)) :
    cutDeform (n := n) 0 x = x := by
  classical
  by_cases h : ∃ e : Pants.Edge n, x ∈ (gapCollar e).target
  · obtain ⟨e, he⟩ := h
    rw [cutDeform_in_collar 0 e he]
    simpa [collarDeform] using (gapCollar e).right_inv he
  · simp [cutDeform, h]

private theorem continuous_cutDeform (n : ℕ) :
    Continuous (fun z : I × cuffComplement n ↦ cutDeform (n := n) z.1 z.2.val) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro z
  have hv : Continuous (fun y : I × cuffComplement n ↦ y.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  by_cases h : ∃ e : Pants.Edge n, z.2.val ∈ (gapCollar e).target
  · obtain ⟨e, he⟩ := h
    let q : I × cuffComplement n → Circle × ℝ := fun y ↦ (gapCollar e).symm y.2.val
    have hq : ContinuousAt q z :=
      ContinuousAt.comp' (f := fun y : I × cuffComplement n ↦ y.2.val)
        ((gapCollar e).continuousOn_symm.continuousAt
          ((gapCollar e).open_target.mem_nhds he)) hv.continuousAt
    have hn : (q z).2 ≠ 0 := (gapCollar_mem_cuffComplement_iff e _).1
      (by change gapCollar e ((gapCollar e).symm z.2.val) ∈ cuffComplement n
          rw [(gapCollar e).right_inv he]
          exact z.2.property)
    have hs : ContinuousAt (fun y : I × cuffComplement n ↦ (y.1 : ℝ)) z :=
      (continuous_subtypeVal.comp continuous_fst).continuousAt
    have hd : ContinuousAt (fun y : I × cuffComplement n ↦ collarDeform y.1 (q y)) z :=
      hq.fst.prodMk (((continuousAt_const.sub hs).mul hq.snd).add
        (hs.mul (ContinuousAt.comp' (f := fun y ↦ (q y).2)
          (continuousAt_clippedDepth hn) hq.snd)))
    have hc : Continuous (gapCollar e) :=
      continuousOn_univ.mp (gapCollar_source e ▸ (gapCollar e).continuousOn)
    apply ContinuousAt.congr (hc.continuousAt.comp hd)
    filter_upwards [hv.continuousAt.preimage_mem_nhds ((gapCollar e).open_target.mem_nhds he)]
      with y hy using (cutDeform_in_collar y.1 e hy).symm
  · apply ContinuousAt.congr hv.continuousAt
    filter_upwards [hv.continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds (interior_cut_of_not_mem_collar h))] with y hy using
      (cutDeform_fixed y.1 (interior_subset hy)).symm

private def cutHomotopyEquiv (n : ℕ) : drawingGapCut n ≃ₕ cuffComplement n where
  toFun := ⟨fun x ↦ ⟨x.val, cut_subset_cuffComplement n x.property⟩,
    continuous_subtypeVal.subtype_mk _⟩
  invFun := ⟨fun x ↦ ⟨cutDeform (n := n) 1 x.val, cutDeform_one_mem_cut x⟩,
    ((continuous_cutDeform n).comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  left_inv := by
    have h : ∀ x : drawingGapCut n, cutDeform (n := n) 1 x.val = x.val :=
      fun x ↦ cutDeform_fixed 1 x.property
    exact ⟨(ContinuousMap.Homotopy.refl _).cast
      (ContinuousMap.ext fun x ↦ Subtype.ext (h x).symm) rfl⟩
  right_inv := ⟨{
    toFun := fun z ↦ ⟨cutDeform (n := n) (unitInterval.symm z.1) z.2.val,
      cutDeform_mem_cuffComplement _ _⟩
    continuous_toFun :=
      ((continuous_cutDeform n).comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        continuous_snd)).subtype_mk _
    map_zero_left := fun x ↦ Subtype.ext (by rw [unitInterval.symm_zero]; rfl)
    map_one_left := fun x ↦ Subtype.ext (by
      rw [unitInterval.symm_one]
      exact cutDeform_zero x.val) }⟩

/-- Removing the open real-gap annuli leaves the Euler characteristic of the
handlebody boundary unchanged (X 1489–1496). -/
theorem euler_drawingGapCut (n : ℕ) :
    HasEulerCharacteristic ℚ (drawingGapCut n) (2 - 2 * (Pants.genus n : ℤ)) :=
  HasEulerCharacteristic.homotopyEquiv (cutHomotopyEquiv n).symm
    ((StandardMarking.euler_cuff_complement_iff gapCollar gapCollar_source gapCuff gapCollar_zero
      (drawingGapCollars_pairwise_disjoint n) (isOpen_cuffComplement n) rfl).mpr
      (euler_boundary (Pants.genus n)))

/-- The connected component of the compact cut indexed by `v` (X 1489–1496). -/
def drawingGapCutComponent {n : ℕ} (v : ConnectedComponents (drawingGapCut n)) :
    Set (drawingGapCut n) :=
  ConnectedComponents.mk ⁻¹' {v}

private theorem isClopen_drawingGapCutComponent {n : ℕ}
    (v : ConnectedComponents (drawingGapCut n)) : IsClopen (drawingGapCutComponent v) := by
  let _ := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (1 + 1)) (drawingGapCut n)
  exact ⟨isClosed_singleton.preimage ConnectedComponents.continuous_coe,
    (isOpen_discrete _).preimage ConnectedComponents.continuous_coe⟩

private theorem exists_euler_drawingGapCutComponent {n : ℕ}
    (v : ConnectedComponents (drawingGapCut n)) :
    ∃ χ : ℤ, HasEulerCharacteristic ℚ (drawingGapCutComponent v) χ := by
  classical
  obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe v
  let A := drawingGapCutComponent v
  let i : C(A, drawingGapCut n) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hcl : IsClopen A := isClopen_drawingGapCutComponent v
  have hr : Continuous (A.piecewise id (fun _ ↦ x)) :=
    continuous_id.piecewise (by simp [hcl.frontier_eq]) continuous_const
  have hm : ∀ y, A.piecewise id (fun _ ↦ x) y ∈ A := by
    intro y
    by_cases hy : y ∈ A
    · rwa [Set.piecewise_eq_of_mem A _ _ hy]
    · rw [Set.piecewise_eq_of_notMem A _ _ hy]
      exact hx
  let r : C(drawingGapCut n, A) := ⟨fun y ↦ ⟨_, hm y⟩, hr.subtype_mk _⟩
  have hri : r.comp i = ContinuousMap.id A := ContinuousMap.ext fun y ↦ Subtype.ext (by
    change A.piecewise id (fun _ ↦ x) y.val = y.val
    exact Set.piecewise_eq_of_mem A _ _ y.property)
  have hfin := ExoticS4.HomotopySphere.finiteHomology_of_retract i r hri
    ⟨_, euler_drawingGapCut n⟩
  obtain ⟨χ, hχ⟩ :=
    OAI.AlgebraicTopology.AugmentedComplex.HasEulerCharacteristic.exists_characteristic hfin
  exact ⟨1 - χ, by simpa [HasEulerCharacteristic] using hχ⟩

/-- The Euler characteristics of the compact cut components sum to `2-2g`
for the actual genus-`g` boundary (X 1489–1496). -/
theorem euler_drawingGapCut_sum (n : ℕ) :
    let _ := Fintype.ofFinite (ConnectedComponents (drawingGapCut n))
    ∃ χ : ConnectedComponents (drawingGapCut n) → ℤ,
      (∀ v, HasEulerCharacteristic ℚ (drawingGapCutComponent v) (χ v)) ∧
      ∑ v, χ v = 2 - 2 * (Pants.genus n : ℤ) := by
  let _ := Fintype.ofFinite (ConnectedComponents (drawingGapCut n))
  choose χ hχ using @exists_euler_drawingGapCutComponent n
  refine ⟨χ, hχ, ?_⟩
  have hdis : Pairwise fun v w ↦
      Disjoint (drawingGapCutComponent (n := n) v) (drawingGapCutComponent w) :=
    fun _ _ h ↦ Disjoint.preimage _ (disjoint_singleton.mpr h)
  have h := StandardMarking.euler_finite_union drawingGapCutComponent χ
    (fun v ↦ (isClopen_drawingGapCutComponent v).2) hdis hχ
  rw [show (⋃ v, drawingGapCutComponent (n := n) v) = univ from by
    ext x
    exact iff_of_true (mem_iUnion_of_mem (ConnectedComponents.mk x) rfl) trivial] at h
  have he := HasEulerCharacteristic.homeomorph (Homeomorph.Set.univ _) h
  have huniq := OAI.AlgebraicTopology.AugmentedComplex.HasEulerCharacteristic.unique
    he (euler_drawingGapCut n)
  omega

/-- The Euler and boundary counts give the total in the pants-count argument
(X 1489–1496). This is the numerical identity before the per-component estimates. -/
theorem drawingGapCut_pantsCountSum (n : ℕ) :
    let _ := Fintype.ofFinite (ConnectedComponents (drawingGapCut n))
    ∃ χ : ConnectedComponents (drawingGapCut n) → ℤ,
      (∀ v, HasEulerCharacteristic ℚ (drawingGapCutComponent v) (χ v)) ∧
      ∑ v, (3 * (-χ v) - (drawingGapCutSideCount v : ℤ)) = 0 := by
  let _ := Fintype.ofFinite (ConnectedComponents (drawingGapCut n))
  obtain ⟨χ, hχ, hsum⟩ := euler_drawingGapCut_sum n
  have hcount := congrArg (fun k : ℕ ↦ (k : ℤ)) (drawingGapCutSideCount_sum n)
  have hg : 3 ≤ 3 * Pants.genus n := by
    change 3 ≤ 3 * (27 + n)
    omega
  push_cast [Nat.cast_sub hg] at hcount
  refine ⟨χ, hχ, ?_⟩
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib, hsum, hcount]
  simp only [Pants.genus, Nat.cast_add, Nat.cast_ofNat]
  ring

end ExoticS4.KnotBar.PlanarHandlebody
