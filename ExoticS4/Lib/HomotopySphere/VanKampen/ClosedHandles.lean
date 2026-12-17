import ExoticS4.Lib.HomotopySphere.VanKampen.StableLetterBasis
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Convex.Contractible

/-! # A finite family of closed handles

A compact core and disjoint product handles meeting the core exactly in their
end disks give a compact quotient presentation. This is the closed decomposition
underlying the open star cover for the disk system at X 1477–1480 and 1489–1496.
-/

open Set Topology
open scoped unitInterval ContinuousMap
open scoped OAI.AlgebraicTopology.VanKampen

namespace OAI.AlgebraicTopology.VanKampen

/-- Disjoint product handles attached to a compact core along their two ends. -/
structure ClosedHandles (ι D X : Type*) [TopologicalSpace D] [TopologicalSpace X] where
  /-- The subspace left after cutting the handles. -/
  core : Set X
  isCompact_core : IsCompact core
  /-- The actual product embeddings of the closed handles. -/
  handle : ι → C(D × I, X)
  embedding : ∀ i, IsEmbedding (handle i)
  disjoint : Pairwise fun i j => Disjoint (range (handle i)) (range (handle j))
  covers : ∀ x, x ∈ core ∨ ∃ i p, handle i p = x
  attaches : ∀ i p, handle i p ∈ core ↔ p.2 = 0 ∨ p.2 = 1

namespace ClosedHandles

variable {ι D X : Type*} [TopologicalSpace D] [TopologicalSpace X]
  (A : ClosedHandles ι D X)

/-- The disjoint union of the core and the closed handles maps onto the space. -/
def quotientMap : A.core ⊕ (Σ _ : ι, D × I) → X :=
  Sum.elim Subtype.val (fun p => A.handle p.1 p.2)

/-- The closed decomposition covers the ambient space. -/
theorem quotientMap_surjective : Function.Surjective A.quotientMap := by
  exact fun x => (A.covers x).elim (fun hx => ⟨Sum.inl ⟨x, hx⟩, rfl⟩)
    (fun ⟨i, p, hp⟩ => ⟨Sum.inr ⟨i, p⟩, hp⟩)

/-- Handles have unique labels and coordinates. -/
theorem handle_eq_iff {i j : ι} {p q : D × I} :
    A.handle i p = A.handle j q ↔ i = j ∧ p = q := by
  exact ⟨fun h =>
    have hij : i = j := Classical.byContradiction fun hn =>
      Set.disjoint_left.mp (A.disjoint hn) ⟨p, rfl⟩ ⟨q, h.symm⟩
    ⟨hij, (A.embedding i).injective (hij ▸ h)⟩,
    fun ⟨hij, hpq⟩ => hij ▸ hpq ▸ rfl⟩

/-- The quotient presentation is continuous. -/
theorem continuous_quotientMap : Continuous A.quotientMap := by
  exact continuous_sum_dom.mpr ⟨continuous_subtypeVal,
    continuous_sigma fun i => (A.handle i).continuous⟩

/-- Compactness makes the closed decomposition a quotient presentation. -/
theorem isQuotientMap_quotientMap [Finite ι] [CompactSpace D] [T2Space X] :
    IsQuotientMap A.quotientMap := by
  let : CompactSpace A.core := isCompact_iff_compactSpace.mp A.isCompact_core
  exact .of_surjective_continuous A.quotientMap_surjective A.continuous_quotientMap

/-- Images in different handles do not meet, including their attaching disks. -/
theorem mem_handle_image_iff {i j : ι} {p : D × I} {T : Set (D × I)} :
    A.handle i p ∈ A.handle j '' T ↔ i = j ∧ p ∈ T := by
  simp only [mem_image, A.handle_eq_iff]
  aesop

/-- A product-open set avoiding both attaching ends is open in the ambient space. -/
theorem isOpen_handle_image [Finite ι] [CompactSpace D] [T2Space X]
    (i : ι) {T : Set (D × I)} (hT : IsOpen T)
    (hend : ∀ p ∈ T, p.2 ≠ 0 ∧ p.2 ≠ 1) : IsOpen (A.handle i '' T) := by
  apply A.isQuotientMap_quotientMap.isCoinducing.isOpen_preimage.mp
  refine isOpen_sum_iff.mpr ⟨?_, isOpen_sigma_iff.mpr fun j => ?_⟩
  · convert isOpen_empty (X := A.core) using 1
    exact Set.eq_empty_iff_forall_notMem.mpr fun x ⟨p, hp, he⟩ =>
      ((A.attaches i p).mp (he.symm ▸ x.property)).elim (hend p hp).1 (hend p hp).2
  · change IsOpen {p | A.handle j p ∈ A.handle i '' T}
    classical
    exact if h : j = i then h ▸ (by simpa [A.mem_handle_image_iff] using hT)
      else by simp [A.mem_handle_image_iff, h]

/-- Continuous maps glue over the compact core and closed handles. -/
theorem exists_continuousMap [Finite ι] [CompactSpace D] [T2Space X]
    {Y : Type*} [TopologicalSpace Y] (f₀ : C(A.core, Y)) (f : ι → C(D × I, Y))
    (h : ∀ i p (hp : A.handle i p ∈ A.core), f i p = f₀ ⟨A.handle i p, hp⟩) :
    ∃ F : C(X, Y), (∀ x : A.core, F x = f₀ x) ∧ ∀ i p, F (A.handle i p) = f i p := by
  let g : C(A.core ⊕ (Σ _ : ι, D × I), Y) :=
    ⟨Sum.elim f₀ (fun p => f p.1 p.2), continuous_sum_dom.mpr
      ⟨f₀.continuous, continuous_sigma fun i => (f i).continuous⟩⟩
  have hg : Function.FactorsThrough g A.quotientMap := by
    rintro (x | ⟨i, p⟩) (y | ⟨j, q⟩) he
    · exact congrArg f₀ (Subtype.ext he)
    · change x.val = A.handle j q at he
      exact (congrArg f₀ (Subtype.ext he)).trans (h j q (he ▸ x.property)).symm
    · change A.handle i p = y.val at he
      exact (h i p (he.symm ▸ y.property)).trans (congrArg f₀ (Subtype.ext he))
    · change A.handle i p = A.handle j q at he
      rcases A.handle_eq_iff.mp he with ⟨rfl, rfl⟩
      rfl
  let q : C(A.core ⊕ (Σ _ : ι, D × I), X) := ⟨A.quotientMap, A.continuous_quotientMap⟩
  exact ⟨A.isQuotientMap_quotientMap.lift (f := q) g hg,
    fun x => DFunLike.congr_fun (A.isQuotientMap_quotientMap.lift_comp (f := q) g hg) (Sum.inl x),
    fun i p => DFunLike.congr_fun
      (A.isQuotientMap_quotientMap.lift_comp (f := q) g hg) (Sum.inr (⟨i, p⟩ : Σ _ : ι, D × I))⟩

/-- A continuous family of interval maps fixing the ends extends over the
whole closed handle decomposition and fixes the core pointwise. -/
theorem exists_reparametrization [Finite ι] [CompactSpace D] [T2Space X]
    (F : C(I × I, I)) (h₀ : ∀ s, F (s, 0) = 0) (h₁ : ∀ s, F (s, 1) = 1) :
    ∃ M : C(I × X, X), (∀ s (x : A.core), M (s, x) = x) ∧
      ∀ s i p, M (s, A.handle i p) = A.handle i (p.1, F (s, p.2)) := by
  let f₀ : C(A.core, C(I, X)) := ⟨fun x => .const I x.val,
    ContinuousMap.continuous_const'.comp continuous_subtypeVal⟩
  let f (i : ι) : C(D × I, C(I, X)) :=
    ContinuousMap.curry ((A.handle i).comp
      ⟨fun p : (D × I) × I => (p.1.1, F (p.2, p.1.2)), by fun_prop⟩)
  have hf : ∀ i p (hp : A.handle i p ∈ A.core), f i p = f₀ ⟨A.handle i p, hp⟩ := by
    exact fun i p hp => ContinuousMap.ext fun s => ((A.attaches i p).mp hp).elim
      (fun he => congrArg (A.handle i) (Prod.ext rfl
        (show F (s, p.2) = p.2 from by simpa only [he] using h₀ s)))
      (fun he => congrArg (A.handle i) (Prod.ext rfl
        (show F (s, p.2) = p.2 from by simpa only [he] using h₁ s)))
  obtain ⟨G, hG₀, hG⟩ := A.exists_continuousMap f₀ f hf
  exact ⟨G.uncurry.comp ⟨Prod.swap, continuous_swap⟩,
    fun s x => DFunLike.congr_fun (hG₀ x) s,
    fun s i p => DFunLike.congr_fun (hG i p) s⟩

/-- The central region omits the closed middle third of every handle. -/
def center : Set X :=
  (⋃ i, A.handle i '' {p | (p.2 : ℝ) ∈ Icc (1 / 3 : ℝ) (2 / 3 : ℝ)})ᶜ

/-- The central region meets a handle in its two outer thirds. -/
theorem mem_center_handle (i : ι) (p : D × I) :
    A.handle i p ∈ A.center ↔ (p.2 : ℝ) < 1 / 3 ∨ 2 / 3 < (p.2 : ℝ) := by
  simp only [center, mem_compl_iff, mem_iUnion, A.mem_handle_image_iff,
    exists_eq_left', mem_ofPred_eq, mem_Icc, not_and_or, not_le]

/-- The entire cut-open core is in the central region. -/
theorem core_subset_center : A.core ⊆ A.center := by
  exact fun x hx hi => (mem_iUnion.mp hi).elim fun i ⟨p, hp, he⟩ =>
    ((A.attaches i p).mp (he.symm ▸ hx)).elim
      (fun ht => by norm_num [ht] at hp) (fun ht => by norm_num [ht] at hp)

/-- The central region is open because the deleted middle thirds are compact. -/
theorem isOpen_center [Finite ι] [CompactSpace D] [T2Space X] : IsOpen A.center := by
  exact (isCompact_iUnion fun i =>
    ((isClosed_Icc.preimage (continuous_subtypeVal.comp continuous_snd)).isCompact.image
      (A.handle i).continuous)).isClosed.isOpen_compl

/-- Collapse the outer thirds of the interval to its endpoints. -/
noncomputable def collapseOuterThirds : C(I, I) :=
  ⟨fun t => projIcc 0 1 zero_le_one (3 * (t : ℝ) - 1),
    continuous_projIcc.comp (by fun_prop)⟩

/-- The interval deformation from the identity to the collapse map. -/
noncomputable def collapseDeformation : C(I × I, I) :=
  ⟨fun p => Icc.convexComb p.2 (collapseOuterThirds p.2) p.1,
    Icc.continuous_convexComb_prod.comp
      (continuous_snd.prodMk ((collapseOuterThirds.continuous.comp continuous_snd).prodMk
        continuous_fst))⟩

/-- The collapse sends the lower third to zero. -/
theorem collapseOuterThirds_lower {t : I} (ht : (t : ℝ) ≤ 1 / 3) :
    collapseOuterThirds t = 0 := by
  exact projIcc_of_le_left zero_le_one (by linarith)

/-- The collapse sends the upper third to one. -/
theorem collapseOuterThirds_upper {t : I} (ht : 2 / 3 ≤ (t : ℝ)) :
    collapseOuterThirds t = 1 := by
  exact projIcc_of_right_le zero_le_one (by linarith)

/-- The deformation starts at the identity. -/
@[simp] theorem collapseDeformation_start (t : I) : collapseDeformation (0, t) = t := by
  exact Icc.convexComb_zero _ _

/-- The deformation ends at the collapse. -/
@[simp] theorem collapseDeformation_end (t : I) :
    collapseDeformation (1, t) = collapseOuterThirds t := by
  exact Icc.convexComb_one _ _

/-- The deformation fixes the first attaching end. -/
@[simp] theorem collapseDeformation_zero (s : I) : collapseDeformation (s, 0) = 0 := by
  simpa only [collapseDeformation, ContinuousMap.coe_mk,
    collapseOuterThirds_lower (t := 0) (show (0 : ℝ) ≤ 1 / 3 by norm_num)] using
      Icc.convexComb_eq (0 : I) s

/-- The deformation fixes the second attaching end. -/
@[simp] theorem collapseDeformation_one (s : I) : collapseDeformation (s, 1) = 1 := by
  simpa only [collapseDeformation, ContinuousMap.coe_mk,
    collapseOuterThirds_upper (t := 1) (show (2 / 3 : ℝ) ≤ 1 by norm_num)] using
      Icc.convexComb_eq (1 : I) s

/-- A point in the lower outer third stays in that third. -/
theorem collapseDeformation_lower (s : I) {t : I} (ht : (t : ℝ) < 1 / 3) :
    (collapseDeformation (s, t) : ℝ) < 1 / 3 := by
  simp only [collapseDeformation, ContinuousMap.coe_mk, Icc.coe_convexComb,
    collapseOuterThirds_lower ht.le, show ((0 : I) : ℝ) = 0 from rfl, mul_zero, add_zero]
  nlinarith [s.property.1, t.property.1]

/-- A point in the upper outer third stays in that third. -/
theorem collapseDeformation_upper (s : I) {t : I} (ht : 2 / 3 < (t : ℝ)) :
    2 / 3 < (collapseDeformation (s, t) : ℝ) := by
  simp only [collapseDeformation, ContinuousMap.coe_mk, Icc.coe_convexComb,
    collapseOuterThirds_upper ht.le, show ((1 : I) : ℝ) = 1 from rfl, mul_one]
  nlinarith [s.property.1, t.property.2]

/-- Deform the central region into the cut-open core, fixing the core. -/
theorem exists_center_deformation [Finite ι] [CompactSpace D] [T2Space X] :
    ∃ M : C(I × X, X), (∀ x, M (0, x) = x) ∧
      (∀ s (x : A.core), M (s, x) = x) ∧
      (∀ s x, x ∈ A.center → M (s, x) ∈ A.center) ∧
      (∀ x, x ∈ A.center → M (1, x) ∈ A.core) := by
  obtain ⟨M, hcore, hhandle⟩ := A.exists_reparametrization collapseDeformation
    collapseDeformation_zero collapseDeformation_one
  have hstart : ∀ x, M (0, x) = x := fun x => (A.covers x).elim
    (fun hx => hcore 0 ⟨x, hx⟩)
    (fun ⟨i, p, hp⟩ => hp ▸ ((hhandle 0 i p).trans
      (congrArg (A.handle i) (Prod.ext rfl (collapseDeformation_start p.2)))))
  have hmap : ∀ s x, x ∈ A.center → M (s, x) ∈ A.center := by
    intro s x hx
    rcases A.covers x with hc | ⟨i, p, rfl⟩
    · exact hcore s ⟨x, hc⟩ ▸ hx
    · exact hhandle s i p ▸ (A.mem_center_handle i _).mpr
        (((A.mem_center_handle i p).mp hx).elim
          (fun hl => Or.inl (collapseDeformation_lower s hl))
          (fun hu => Or.inr (collapseDeformation_upper s hu)))
  refine ⟨M, hstart, hcore, hmap, fun x hx => ?_⟩
  rcases A.covers x with hc | ⟨i, p, rfl⟩
  · exact hcore 1 ⟨x, hc⟩ ▸ hc
  · exact hhandle 1 i p ▸ (A.attaches i _).mpr
      (((A.mem_center_handle i p).mp hx).elim
        (fun hl => Or.inl ((collapseDeformation_end p.2).trans (collapseOuterThirds_lower hl.le)))
        (fun hu => Or.inr ((collapseDeformation_end p.2).trans (collapseOuterThirds_upper hu.le))))

/-- The central region is homotopy equivalent to the cut-open core. -/
theorem nonempty_center_homotopyEquiv [Finite ι] [CompactSpace D] [T2Space X] :
    Nonempty (A.center ≃ₕ A.core) := by
  obtain ⟨M, hstart, hcore, hmap, hend⟩ := A.exists_center_deformation
  let r : C(A.center, A.core) :=
    ⟨fun x => ⟨M (1, x.val), hend x.val x.property⟩,
      (M.continuous.comp (continuous_const.prodMk continuous_subtypeVal)).subtype_mk _⟩
  let j : C(A.core, A.center) := ContinuousMap.inclusion A.core_subset_center
  let H : (ContinuousMap.id A.center).Homotopy (j.comp r) :=
    { toFun := fun p => ⟨M (p.1, p.2.val), hmap p.1 p.2.val p.2.property⟩
      continuous_toFun := (M.continuous.comp (continuous_fst.prodMk
        (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x => Subtype.ext (hstart x.val)
      map_one_left := fun _ => rfl }
  have hrj : r.comp j = ContinuousMap.id A.core :=
    ContinuousMap.ext fun x => Subtype.ext (hcore 1 x)
  exact ⟨{ toFun := r
           invFun := j
           left_inv := ⟨H.symm⟩
           right_inv := hrj.symm ▸ ContinuousMap.Homotopic.refl (ContinuousMap.id A.core) }⟩

/-- A handle restricted to an open interval in its longitudinal coordinate. -/
def intervalImage (i : ι) (a b : ℝ) : Set X :=
  A.handle i '' {p | (p.2 : ℝ) ∈ Ioo a b}

/-- The open longitudinal intervals are open in the glued space. -/
theorem isOpen_intervalImage [Finite ι] [CompactSpace D] [T2Space X]
    (i : ι) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) : IsOpen (A.intervalImage i a b) := by
  exact A.isOpen_handle_image i
    (isOpen_Ioo.preimage (continuous_subtypeVal.comp continuous_snd))
    (fun p hp => ⟨fun he => (ha.trans_lt hp.1).ne' (congrArg Subtype.val he),
      fun he => (hp.2.trans_le hb).ne (congrArg Subtype.val he)⟩)

/-- The restricted handle has its actual product coordinates. -/
noncomputable def intervalImageHomeomorph (i : ι) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    D × Ioo a b ≃ₜ A.intervalImage i a b :=
  let e : D × Ioo a b ≃ₜ {p : D × I | (p.2 : ℝ) ∈ Ioo a b} :=
    { toFun := fun p => ⟨(p.1, ⟨p.2.val, ha.trans p.2.property.1.le,
        p.2.property.2.le.trans hb⟩), p.2.property⟩
      invFun := fun p => (p.val.1, ⟨p.val.2.val, p.property⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  e.trans ((A.embedding i).homeomorphImage _)

/-- Every open handle interval is contractible when the transverse disk is. -/
theorem contractible_intervalImage [ContractibleSpace D] (i : ι) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ContractibleSpace (A.intervalImage i a b) := by
  let : ContractibleSpace (Ioo a b) := (convex_Ioo a b).contractibleSpace (nonempty_Ioo.mpr hab)
  exact (A.intervalImageHomeomorph i ha hb).symm.contractibleSpace

/-- A contractible cut-open core gives a contractible central region. -/
theorem contractible_center [Finite ι] [CompactSpace D] [T2Space X]
    [ContractibleSpace A.core] : ContractibleSpace A.center := by
  exact (Classical.choice A.nonempty_center_homotopyEquiv).contractibleSpace

/-- The interior of a handle. -/
def side (i : ι) : Set X := A.intervalImage i 0 1

/-- The two components where a handle meets the central region. -/
noncomputable def overlap (i : ι) (b : Bool) : Set X :=
  if b then A.intervalImage i (2 / 3) 1 else A.intervalImage i 0 (1 / 3)

/-- Membership in an interval image is tested in the unique handle coordinates. -/
theorem mem_intervalImage_handle (i j : ι) (p : D × I) (a b : ℝ) :
    A.handle i p ∈ A.intervalImage j a b ↔ i = j ∧ (p.2 : ℝ) ∈ Ioo a b := by
  exact A.mem_handle_image_iff

/-- Every overlap lies in the central region. -/
theorem overlap_subset_center (i : ι) (b : Bool) : A.overlap i b ⊆ A.center := by
  cases b <;> exact fun x ⟨p, hp, he⟩ => he ▸ (A.mem_center_handle i p).mpr (by aesop)

/-- Every overlap lies in its handle interior. -/
theorem overlap_subset_side (i : ι) (b : Bool) : A.overlap i b ⊆ A.side i := by
  cases b <;> exact Set.image_mono (fun p hp => by
    change (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1
    constructor <;> linarith [hp.1, hp.2])

/-- The two outer thirds are exactly the components of the intersection. -/
theorem common {x : X} {i : ι} (hx : x ∈ A.center) (hi : x ∈ A.side i) :
    ∃ b, x ∈ A.overlap i b := by
  rcases hi with ⟨p, hp, rfl⟩
  exact ((A.mem_center_handle i p).mp hx).elim
    (fun hl => ⟨false, ⟨p, ⟨hp.1, hl⟩, rfl⟩⟩)
    (fun hu => ⟨true, ⟨p, ⟨hu, hp.2⟩, rfl⟩⟩)

/-- The central region and handle interiors cover the space. -/
theorem cover (x : X) : x ∈ A.center ∨ ∃ i, x ∈ A.side i := by
  classical
  by_cases hx : x ∈ A.center
  · exact Or.inl hx
  · rcases mem_iUnion.mp (not_not.mp hx) with ⟨i, p, hp, rfl⟩
    exact Or.inr ⟨i, p, ⟨by linarith [hp.1], by linarith [hp.2]⟩, rfl⟩

/-- Distinct handle interiors are disjoint. -/
theorem disjoint_sides : Pairwise fun i j => Disjoint (A.side i) (A.side j) := by
  exact fun i j hij => (A.disjoint hij).mono (image_subset_range _ _) (image_subset_range _ _)

/-- Disjoint coordinate intervals give disjoint parts of one embedded handle. -/
theorem disjoint_intervalImages (i : ι) {a b c d : ℝ} (hbc : b ≤ c) :
    Disjoint (A.intervalImage i a b) (A.intervalImage i c d) := by
  refine disjoint_left.mpr fun x ⟨p, hp, he⟩ ⟨q, hq, hqeq⟩ => ?_
  have hpq : p = q := (A.embedding i).injective (he.trans hqeq.symm)
  exact (hp.2.trans_le hbc).not_ge (hpq ▸ hq.1.le)

/-- The two overlap components of a handle are disjoint. -/
theorem disjoint_overlaps (i : ι) :
    Pairwise fun b c => Disjoint (A.overlap i b) (A.overlap i c) := by
  intro b c hbc
  cases b <;> cases c
  · exact False.elim (hbc rfl)
  · exact A.disjoint_intervalImages i (by norm_num)
  · exact (A.disjoint_intervalImages i (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)).symm
  · exact False.elim (hbc rfl)

/-- The midpoint of a handle at a fixed transverse coordinate. -/
noncomputable def sidePoint (d : D) (i : ι) : A.side i :=
  ⟨A.handle i (d, ⟨1 / 2, by norm_num⟩),
    ⟨(d, ⟨1 / 2, by norm_num⟩), by change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1; norm_num, rfl⟩⟩

/-- Points in the lower and upper overlap components. -/
noncomputable def overlapPoint (d : D) (i : ι) : (b : Bool) → A.overlap i b
  | false => ⟨A.handle i (d, ⟨1 / 6, by norm_num⟩),
      ⟨(d, ⟨1 / 6, by norm_num⟩), by change (0 : ℝ) < 1 / 6 ∧ (1 / 6 : ℝ) < 1 / 3; norm_num, rfl⟩⟩
  | true => ⟨A.handle i (d, ⟨5 / 6, by norm_num⟩),
      ⟨(d, ⟨5 / 6, by norm_num⟩), by change (2 / 3 : ℝ) < 5 / 6 ∧ (5 / 6 : ℝ) < 1; norm_num, rfl⟩⟩

/-- The open star cover induced by the closed handle decomposition. -/
noncomputable def starCover [Finite ι] [CompactSpace D] [T2Space X]
    [ContractibleSpace D] [ContractibleSpace A.core] (x₀ : A.core) (d : D) :
    StarCover ι Bool X := by
  let : ContractibleSpace A.center := A.contractible_center
  have pcSide (i : ι) : PathConnectedSpace (A.side i) := by
    let : ContractibleSpace (A.side i) := A.contractible_intervalImage i le_rfl le_rfl zero_lt_one
    infer_instance
  have pcOverlap (i : ι) (b : Bool) : PathConnectedSpace (A.overlap i b) := by
    cases b
    · let : ContractibleSpace (A.overlap i false) :=
        A.contractible_intervalImage i le_rfl (by norm_num) (by norm_num)
      infer_instance
    · let : ContractibleSpace (A.overlap i true) :=
        A.contractible_intervalImage i (by norm_num) le_rfl (by norm_num)
      infer_instance
  refine
    { U := A.center
      V := A.side
      E := A.overlap
      center := ⟨x₀.val, A.core_subset_center x₀.property⟩
      sideBasepoint := A.sidePoint d
      overlapBasepoint := A.overlapPoint d
      overlap_subset_left := A.overlap_subset_center
      overlap_subset_right := A.overlap_subset_side
      common := A.common
      cover := A.cover
      disjoint_sides := A.disjoint_sides
      disjoint_overlaps := A.disjoint_overlaps
      openU := A.isOpen_center
      openV := fun i => A.isOpen_intervalImage i le_rfl le_rfl
      openE := ?_
      connU := inferInstance
      connV := pcSide
      connE := pcOverlap
      preferred := true
      leftPath := fun i b => .mk (PathConnectedSpace.somePath _ _)
      rightPath := ?_ }
  · intro i b
    cases b
    · exact A.isOpen_intervalImage i le_rfl (by norm_num)
    · exact A.isOpen_intervalImage i (by norm_num) le_rfl
  · intro i b
    let := pcSide i
    exact .mk (PathConnectedSpace.somePath _ _)

/-- A contractible core with contractible transverse disks has free fundamental
group, one generator for each handle. The generators are the stable letters
through the two outer thirds of the specified handles. -/
theorem exists_freeGroup_mulEquiv [Finite ι] [CompactSpace D] [T2Space X]
    [ContractibleSpace D] [ContractibleSpace A.core] (x₀ : A.core) (d : D) :
    ∃ e : FreeGroup ι ≃* Loops X x₀.val,
      ∀ i, e (FreeGroup.of i) = (A.starCover x₀ d).stableLetter i false := by
  let P := A.starCover x₀ d
  have hU : P.fromU = 1 := by
    let : ContractibleSpace P.U := A.contractible_center
    exact MonoidHom.ext fun z => (congrArg P.fromU (Subsingleton.elim z 1)).trans (map_one _)
  have hV : ∀ i, P.fromV i = 1 := by
    intro i
    let : ContractibleSpace (P.V i) := A.contractible_intervalImage i le_rfl le_rfl zero_lt_one
    exact MonoidHom.ext fun z => (congrArg (P.fromV i) (Subsingleton.elim z 1)).trans (map_one _)
  obtain ⟨e, he⟩ := P.exists_mulEquiv_freeGroup hU hV
  let labels : ι ≃ ι × {b : Bool // b ≠ true} :=
    { toFun := fun i => (i, ⟨false, by decide⟩)
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := fun ⟨i, ⟨b, hb⟩⟩ => by cases b <;> simp_all }
  refine ⟨(FreeGroup.freeGroupCongr labels).trans e.symm, fun i => ?_⟩
  change e.symm (FreeGroup.map labels (FreeGroup.of i)) = P.stableLetter i false
  simp only [FreeGroup.map.of]
  exact e.symm_apply_eq.mpr (he i false Bool.false_ne_true).symm

/-- A straight arc through one handle, from its lower overlap to its upper overlap. -/
noncomputable def crossingPath (d : D) (i : ι) :
    Path (Set.inclusion (A.overlap_subset_side i false) (A.overlapPoint d i false))
      (Set.inclusion (A.overlap_subset_side i true) (A.overlapPoint d i true)) where
  toFun s :=
    let t : I := ⟨(1 + 4 * (s : ℝ)) / 6,
      ⟨by linarith [s.property.1], by linarith [s.property.2]⟩⟩
    ⟨A.handle i (d, t), ⟨(d, t),
      ⟨by dsimp [t]; linarith [s.property.1], by dsimp [t]; linarith [s.property.2]⟩, rfl⟩⟩
  continuous_toFun := (A.handle i).continuous.comp (by fun_prop) |>.subtype_mk _
  source' := by apply Subtype.ext; norm_num [overlapPoint]
  target' := by apply Subtype.ext; norm_num [overlapPoint]

/-- The middle disk of any handle is omitted from the central region. -/
theorem middle_not_mem_center (d : D) (i : ι) :
    A.handle i (d, ⟨1 / 2, by norm_num⟩) ∉ A.center := by
  rw [A.mem_center_handle]
  norm_num

/-- The straight arc crosses the middle disk of exactly its own handle,
and does so at the unique parameter `1/2`. -/
theorem crossingPath_middle_iff (d q : D) (i j : ι) (s : I) :
    (A.crossingPath d i s).val = A.handle j (q, ⟨1 / 2, by norm_num⟩) ↔
      i = j ∧ d = q ∧ s = (⟨1 / 2, by norm_num⟩ : I) := by
  change A.handle i (d, _) = A.handle j (q, _) ↔ _
  rw [A.handle_eq_iff, Prod.mk.injEq]
  have ht : (1 + 4 * (s : ℝ)) / 6 = 1 / 2 ↔ (s : ℝ) = 1 / 2 :=
    ⟨fun h => by linarith, fun h => by linarith⟩
  simpa only [Subtype.ext_iff] using
    and_congr_right (fun _ : i = j => and_congr_right (fun _ : d = q => ht))

set_option backward.isDefEq.respectTransparency false in
/-- The stable letter has a representative consisting of central tails and
the straight arc crossing the prescribed handle once. -/
theorem stableLetter_eq_crossing [Finite ι] [CompactSpace D] [T2Space X]
    [ContractibleSpace D] [ContractibleSpace A.core] (x₀ : A.core) (d : D) (i : ι) :
    let P := A.starCover x₀ d
    P.stableLetter i false = toLoop
      ((P.leftPath i false).map (into P.U) ▷
        (Path.Homotopic.Quotient.mk (A.crossingPath d i)).map (into (P.V i)) ▷
        ((P.leftPath i true).map (into P.U)).symm) := by
  let P := A.starCover x₀ d
  let : ContractibleSpace (P.V i) := A.contractible_intervalImage i le_rfl le_rfl zero_lt_one
  have hr : (P.rightPath i false).symm ▷ P.rightPath i true =
      Path.Homotopic.Quotient.mk (A.crossingPath d i) := Subsingleton.elim _ _
  apply toPathClass_injective
  simp only [StarCover.stableLetter, StarCover.connectingPath, toPathClass_toLoop,
    rev_trans, rev_rev, Path.Homotopic.Quotient.trans_assoc]
  rw [← hr, map_trans, map_rev, Path.Homotopic.Quotient.trans_assoc]
  rfl

end ClosedHandles
end OAI.AlgebraicTopology.VanKampen
