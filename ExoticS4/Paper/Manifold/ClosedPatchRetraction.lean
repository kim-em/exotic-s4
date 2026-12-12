import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Homotopy.Equiv

/-!
# Retraction of a closed constituent from its open thickening

A patch around the intersection of two closed covering pieces can be added to
one piece to make an open neighborhood. If the patch retracts to the
intersection, the thickening retracts to the original closed piece.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.ClosedPatches

variable {X : Type*} [TopologicalSpace X] {A B O : Set X}

/-- Thicken the constituent opposite the closed set B by the open patch O. -/
def neighborhood (B O : Set X) : Set X := Bᶜ ∪ O

omit [TopologicalSpace X] in
/-- A closed constituent lies in its thickening when the patch contains its overlap. -/
theorem subset_neighborhood (h : A ∩ B ⊆ O) : A ⊆ neighborhood B O := by
  intro x hx
  by_cases hb : x ∈ B
  · exact Or.inr (h ⟨hx,hb⟩)
  · exact Or.inl hb

omit [TopologicalSpace X] in
theorem neighborhoods_cover (h : A ∩ B ⊆ O) :
    neighborhood B O ∪ neighborhood A O = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  by_cases hx : x ∈ A
  · exact Or.inl (subset_neighborhood h hx)
  · exact Or.inr (Or.inl hx)

omit [TopologicalSpace X] in
theorem neighborhoods_intersection (h : A ∪ B = univ) :
    neighborhood B O ∩ neighborhood A O = O := by
  ext x
  constructor
  · rintro ⟨hx | hx,hy | hy⟩
    · exact (hx (((eq_univ_iff_forall.1 h) x).resolve_left hy)).elim
    · exact hy
    · exact hx
    · exact hx
  · exact fun hx ↦ ⟨Or.inr hx,Or.inr hx⟩

omit [TopologicalSpace X] in
private theorem mem_patch_of_mem_right (x : neighborhood B O) (hx : x.val ∈ B) :
    x.val ∈ O :=
  x.property.resolve_left (fun h ↦ h hx)

private def patchInNeighborhood : C(O, ↥(neighborhood B O)) :=
  ContinuousMap.inclusion subset_union_right

private def extendedTrack (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = univ)
    (F : C(I × ↥O, ↥O))
    (hfix : ∀ (t : I) (x : ↥O), x.val ∈ A ∩ B → F (t,x) = x) :
    C(I × ↥(neighborhood B O), ↥(neighborhood B O)) := by
  classical
  let S : Set (I × ↥(neighborhood B O)) := {q | q.2.val ∈ A}
  let T : Set (I × ↥(neighborhood B O)) := {q | q.2.val ∈ B}
  have hST : S ∪ T = univ := eq_univ_of_forall fun q ↦ by
    change q.2.val ∈ A ∪ B
    rw [hcover]
    exact mem_univ _
  have hT_of_not_S (q : I × ↥(neighborhood B O)) (hq : q ∉ S) : q ∈ T :=
    ((eq_univ_iff_forall.1 hST) q).resolve_left hq
  let f (q : I × ↥(neighborhood B O)) : neighborhood B O :=
    if hq : q ∈ S then q.2 else
      patchInNeighborhood (F (q.1, ⟨q.2.val, mem_patch_of_mem_right q.2 (hT_of_not_S q hq)⟩))
  refine ⟨f, continuousOn_univ.mp ?_⟩
  rw [← hST]
  refine ContinuousOn.union_of_isClosed ?_ ?_
    (hA.preimage (continuous_subtypeVal.comp continuous_snd))
    (hB.preimage (continuous_subtypeVal.comp continuous_snd))
  · exact continuous_snd.continuousOn.congr fun _ hq ↦ dite_eq_left hq
  · rw [continuousOn_iff_continuous_domRestrict]
    let g : C(T, I × ↥O) :=
      ⟨fun q ↦ (q.val.1, ⟨q.val.2.val, mem_patch_of_mem_right q.val.2 q.property⟩),
        (continuous_fst.comp continuous_subtypeVal).prodMk
          ((continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal)).subtype_mk _)⟩
    apply ((patchInNeighborhood.comp F).comp g).continuous.congr
    intro q
    change (patchInNeighborhood (F (g q))) = f q.val
    dsimp only [f]
    by_cases hq : q.val ∈ S
    · rw [dite_eq_left hq]
      have h := hfix q.val.1 (g q).2 ⟨hq,q.property⟩
      change F (g q) = (g q).2 at h
      rw [h]
      rfl
    · rw [dite_eq_right hq]
      rfl

/-- If the patch retracts to the intersection of two closed covering pieces, the
natural inclusion of a piece into its open thickening is a homotopy equivalence. -/
def inclusionHomotopyEquiv (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = univ)
    (hO : A ∩ B ⊆ O) (F : C(I × ↥O, ↥O)) (hzero : ∀ x : ↥O, F (0,x) = x)
    (hone : ∀ x : ↥O, (F (1,x)).val ∈ A ∩ B)
    (hfix : ∀ (t : I) (x : ↥O), x.val ∈ A ∩ B → F (t,x) = x) :
    ContinuousMap.HomotopyEquiv A (neighborhood B O) := by
  classical
  let H := extendedTrack hA hB hcover F hfix
  have ha (x : A) (t : I) : H (t, Set.inclusion (subset_neighborhood hO) x) =
      Set.inclusion (subset_neighborhood hO) x := by
    change (if h : x.val ∈ A then _ else _) = _
    exact dite_eq_left x.property
  have hr (x : ↥(neighborhood B O)) : (H (1,x)).val ∈ A := by
    change ((if h : x.val ∈ A then _ else _) : ↥(neighborhood B O)).val ∈ A
    by_cases hx : x.val ∈ A
    · simp [hx]
    · rw [dite_eq_right hx]
      exact (hone _).1
  let r : C(↥(neighborhood B O), ↥A) :=
    ⟨fun x ↦ ⟨(H (1,x)).val, hr x⟩,
      (continuous_subtypeVal.comp (H.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk hr⟩
  refine
    { toFun := ContinuousMap.inclusion (subset_neighborhood hO)
      invFun := r
      left_inv := ?_
      right_inv := ?_ }
  · have h : r.comp (ContinuousMap.inclusion (subset_neighborhood hO)) = ContinuousMap.id ↥A := by
      ext x : 1
      exact Subtype.ext (congrArg (fun z : ↥(neighborhood B O) ↦ z.val) (ha x 1))
    rw [h]
  · apply ContinuousMap.Homotopic.symm
    refine ⟨{ toContinuousMap := H, map_zero_left := ?_, map_one_left := fun _ ↦ rfl }⟩
    intro x
    by_cases hx : x.val ∈ A
    · change (if h : x.val ∈ A then _ else _) = _
      exact dite_eq_left hx
    · change (if h : x.val ∈ A then _ else _) = _
      rw [dite_eq_right hx, hzero]
      rfl

theorem inclusionHomotopyEquiv_invFun_inclusion (hA : IsClosed A) (hB : IsClosed B)
    (hcover : A ∪ B = univ) (hO : A ∩ B ⊆ O) (F : C(I × ↥O, ↥O))
    (hzero : ∀ x : ↥O, F (0,x) = x) (hone : ∀ x : ↥O, (F (1,x)).val ∈ A ∩ B)
    (hfix : ∀ (t : I) (x : ↥O), x.val ∈ A ∩ B → F (t,x) = x) (x : A) :
    (inclusionHomotopyEquiv hA hB hcover hO F hzero hone hfix).invFun
      (Set.inclusion (subset_neighborhood hO) x) = x := by
  classical
  apply Subtype.ext
  change ((if h : x.val ∈ A then _ else _) : ↥(neighborhood B O)).val = x.val
  rw [dite_eq_left x.property]

end ExoticS4.KnotBar.ClosedPatches
