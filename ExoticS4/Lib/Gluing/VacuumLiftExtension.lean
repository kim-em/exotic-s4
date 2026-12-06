/- Pasting a full Thom lift with a vacuum bank (F l.220–228 and 275–280). -/
module

public import ExoticS4.Lib.Gluing.CutGeometry

/-!
# Extension of a Thom lift by the vacuum

Paste the normal collapse and the entire path along the closed bank and the
closed complement of its interior. Agreement with the constant path at the
boundary suffices for continuity.
-/

@[expose] public noncomputable section

namespace ExoticS4

open Set
open scoped Topology unitInterval

/-- Extend a continuous map on a closed set, fixed at a constant value on its
frontier, by that value on the complement (F l.223–228). -/
def extendByConstant {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y]
    {A : Set W} (hA : IsClosed A) (f : C(A, Y)) (y₀ : Y)
    (hBoundary : ∀ x : A, (x : W) ∉ interior A → f x = y₀) : C(W, Y) := by
  classical
  let g (x : W) := if hx : x ∈ A then f ⟨x, hx⟩ else y₀
  have hOn : ContinuousOn g A := continuousOn_iff_continuous_domRestrict.mpr
    (f.continuous.congr fun x => by simp [g, Set.domRestrict, x.property])
  have hOff : ContinuousOn g (interior A)ᶜ := (continuousOn_const (c := y₀)).congr fun x hx => by
    by_cases h : x ∈ A
    · simpa [g, h] using hBoundary ⟨x, h⟩ hx
    · simp [g, h]
  have hCover : A ∪ (interior A)ᶜ = univ := eq_univ_of_forall fun x =>
    em (x ∈ A) |>.imp_right (fun hx hi => hx (interior_subset hi))
  exact ⟨g, continuousOn_univ.mp
    (hCover ▸ hOn.union_of_isClosed hOff hA isOpen_interior.isClosed_compl)⟩

/-- The extension agrees with the original map at every point of the closed
bank, including the boundary (F l.223–228). -/
theorem extendByConstant_apply_of_mem {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y]
    {A : Set W} (hA : IsClosed A) (f : C(A, Y)) (y₀ : Y) (hBoundary)
    {x : W} (hx : x ∈ A) : extendByConstant hA f y₀ hBoundary x = f ⟨x, hx⟩ := by
  simp [extendByConstant, hx]

/-- The extension is constant off the closed bank (F l.223–228). -/
theorem extendByConstant_apply_of_notMem {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y]
    {A : Set W} (hA : IsClosed A) (f : C(A, Y)) (y₀ : Y) (hBoundary)
    {x : W} (hx : x ∉ A) : extendByConstant hA f y₀ hBoundary x = y₀ := by
  simp [extendByConstant, hx]

namespace FramedLift

/-- The collapse, its tube and all values of the path determine a lift
(F l.220–228). -/
theorem ext_data {T : ThomModel} {W : Type} [TopologicalSpace W] {S : SurfaceData W}
    {L M : FramedLift T S} (hc : ∀ x, L.collapse x = M.collapse x)
    (ht : L.tube = M.tube) (hp : ∀ s x, L.path (s, x) = M.path (s, x)) : L = M := by
  have hc' := ContinuousMap.ext hc
  cases L with
  | mk f tube hf hs hn hz ho path =>
    cases M with
    | mk g tube' hg hs' hn' hz' ho' path' =>
      change f = g at hc'
      subst g
      change tube = tube' at ht
      subst tube'
      congr 1
      exact ContinuousMap.Homotopy.ext fun z => hp z.1 z.2

/-- A relatively open tube lying in the interior of its bank is open in the
ambient space (F l.220–224). -/
theorem isOpen_image_tube {W : Type} [TopologicalSpace W] {A : Set W}
    {tube : Set A} (hOpen : IsOpen tube) (hInterior : ∀ x ∈ tube, (x : W) ∈ interior A) :
    IsOpen (Subtype.val '' tube) := by
  let incl : interior A → A := fun x => ⟨x.val, interior_subset x.property⟩
  have hIncl : Continuous incl := continuous_subtypeVal.subtype_mk _
  have heq : Subtype.val '' tube = (Subtype.val : interior A → W) '' (incl ⁻¹' tube) :=
    Subset.antisymm
      (fun _ ⟨x, hx, he⟩ => ⟨⟨x.val, hInterior x hx⟩, hx, he⟩)
      (fun _ ⟨x, hx, he⟩ => ⟨incl x, hx, he⟩)
  exact heq.symm ▸ isOpen_interior.isOpenMap_subtypeVal _ (hOpen.preimage hIncl)

/-- Extend the actual collapse and its entire Thom nullhomotopy by the vacuum
across the boundary of a closed bank. The tube stays in its interior and the
path at every boundary point stays constant for all times (F l.220–228). -/
def extendVacuum {T : ThomModel} {W : Type} [TopologicalSpace W]
    {A : Set W} {S : SurfaceData W} (hA : IsClosed A) (hS : S.carrier ⊆ A)
    (L : FramedLift T (S.pullback (Subtype.val : A → W)))
    (hTube : ∀ x ∈ L.tube, (x : W) ∈ interior A)
    (hPath : ∀ s (x : A), (x : W) ∉ interior A → L.path (s, x) = T.zero) :
    FramedLift T S := by
  let closedTimes : Set (unitInterval × W) := Prod.snd ⁻¹' A
  let incl : C(closedTimes, unitInterval × A) :=
    ⟨fun z => (z.val.1, ⟨z.val.2, z.property⟩),
      (continuous_fst.comp continuous_subtypeVal).prodMk
        ((continuous_snd.comp continuous_subtypeVal).subtype_mk _)⟩
  have hTimeInterior : interior closedTimes = Prod.snd ⁻¹' interior A :=
    (isOpenMap_snd.preimage_interior_eq_interior_preimage continuous_snd A).symm
  let collapse := extendByConstant hA L.collapse OnePoint.infty fun x hx =>
    L.outside x (fun ht => hx (hTube x ht))
  let path := extendByConstant (hA.preimage continuous_snd) (L.path.toContinuousMap.comp incl)
    T.zero (fun z hz => hPath z.val.1 (incl z).2 fun h => hz (hTimeInterior.symm ▸ h))
  refine {
    collapse := collapse
    tube := Subtype.val '' L.tube
    isOpen_tube := isOpen_image_tube L.isOpen_tube hTube
    carrier_subset := fun x hx => ⟨⟨x, hS hx⟩, L.carrier_subset hx, rfl⟩
    normal := ?_
    zero_fiber := ?_
    outside := ?_
    path := ⟨path, ?_, ?_⟩ }
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, hr, he⟩ := L.normal x hx
    exact ⟨r, hr, (extendByConstant_apply_of_mem _ _ _ _ x.property).trans he⟩
  · ext x
    by_cases hx : x ∈ A
    · have he := Set.ext_iff.mp L.zero_fiber ⟨x, hx⟩
      simpa only [collapse, SurfaceData.pullback, mem_preimage,
        extendByConstant_apply_of_mem _ _ _ _ hx] using he
    · simp only [collapse, mem_preimage, extendByConstant_apply_of_notMem _ _ _ _ hx,
        mem_singleton_iff, OnePoint.infty_ne_coe, false_iff]
      exact fun h => hx (hS h)
  · intro x hx
    by_cases hm : x ∈ A
    · exact (extendByConstant_apply_of_mem _ _ _ _ hm).trans
        (L.outside ⟨x, hm⟩ fun hi => hx ⟨⟨x, hm⟩, hi, rfl⟩)
    · exact extendByConstant_apply_of_notMem _ _ _ _ hm
  · intro x
    change path (0, x) = T.zero
    by_cases hx : x ∈ A
    · have hz : ((0, x) : unitInterval × W) ∈ closedTimes := hx
      exact (extendByConstant_apply_of_mem _ _ _ _ hz).trans (L.path.map_zero_left ⟨x, hx⟩)
    · exact extendByConstant_apply_of_notMem _ _ _ _ (show (0, x) ∉ closedTimes from hx)
  · intro x
    change path (1, x) = T.sphere (collapse x)
    by_cases hx : x ∈ A
    · have hz : ((1, x) : unitInterval × W) ∈ closedTimes := hx
      exact (extendByConstant_apply_of_mem _ _ _ _ hz).trans
        ((L.path.map_one_left ⟨x, hx⟩).trans
          (congrArg T.sphere (extendByConstant_apply_of_mem _ _ _ _ hx).symm))
    · exact (extendByConstant_apply_of_notMem _ _ _ _ (show (1, x) ∉ closedTimes from hx)).trans
        (T.sphere_infty.symm.trans
          (congrArg T.sphere (extendByConstant_apply_of_notMem _ _ _ _ hx).symm))

section Restriction

variable {T : ThomModel} {W : Type} [TopologicalSpace W] {A : Set W} {S : SurfaceData W}
  (hA : IsClosed A) (hS : S.carrier ⊆ A) (L : FramedLift T (S.pullback (Subtype.val : A → W)))
  (hTube : ∀ x ∈ L.tube, (x : W) ∈ interior A)
  (hPath : ∀ s (x : A), (x : W) ∉ interior A → L.path (s, x) = T.zero)

/-- The extension retains exactly the original collapse tube in the ambient
space (F l.220–224). -/
theorem extendVacuum_tube : (extendVacuum hA hS L hTube hPath).tube = Subtype.val '' L.tube := rfl

/-- Restricting the new collapse to the original bank recovers it pointwise
(F l.223–228). -/
theorem extendVacuum_collapse_on {x : W} (hx : x ∈ A) :
    (extendVacuum hA hS L hTube hPath).collapse x = L.collapse ⟨x, hx⟩ := by
  simp [extendVacuum, extendByConstant, hx]

/-- The collapse of the new lift is the vacuum collapse off the original
bank (F l.223–228). -/
theorem extendVacuum_collapse_off {x : W} (hx : x ∉ A) :
    (extendVacuum hA hS L hTube hPath).collapse x = OnePoint.infty := by
  simp [extendVacuum, extendByConstant, hx]

/-- The new path agrees with the original bank's path at every time
(F l.223–228). -/
theorem extendVacuum_path_on (s : unitInterval) {x : W} (hx : x ∈ A) :
    (extendVacuum hA hS L hTube hPath).path (s, x) = L.path (s, ⟨x, hx⟩) := by
  change (extendVacuum hA hS L hTube hPath).path.toFun (s, x) = _
  simp [extendVacuum, extendByConstant, hx]

/-- The new path is constant at all times off the original bank
(F l.223–228). -/
theorem extendVacuum_path_off (s : unitInterval) {x : W} (hx : x ∉ A) :
    (extendVacuum hA hS L hTube hPath).path (s, x) = T.zero := by
  change (extendVacuum hA hS L hTube hPath).path.toFun (s, x) = _
  simp [extendVacuum, extendByConstant, hx]

end Restriction

end FramedLift

namespace Filling

/-- A lift of the actual positive bank which matches the vacuum at the cut
extends across the negative bank. Its entire positive restriction is retained,
and its tube and path have the required vacuum values on the negative bank
(F l.220–228, 275–280 and X l.231–237). -/
theorem exists_lift_extending_positiveBank {X : ClosedSmooth4} {o : X.Orientation}
    {H : FramedLink → Type} {c : SurfaceData X} {cut : Cut X} {T : ThomModel}
    {F : Filling H X o c} (ht : F.TransverseAt cut)
    (hSheet : ∀ x ∈ F.surface.carrier, 0 ≤ cut.f x)
    (lift : (F.restrictBank ht .pos).Lift T)
    (hMatch : (F.restrictBank ht .pos).Matches lift (CutTangle.empty T)) :
    ∃ M : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X)),
      F.restrictBankLift ht T M .pos = lift ∧
      (∀ x : F.Exterior, cut.f x ≤ 0 → x ∉ M.tube) ∧
      ∀ s (x : F.Exterior), cut.f x ≤ 0 → M.path (s, x) = T.zero := by
  let B := F.restrictBank ht .pos
  let A : Set F.Exterior := {x | 0 ≤ cut.f x}
  let includePos : C(A, B.exterior) :=
    ⟨fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩,
      ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk _⟩
  have hCut : Continuous (fun x : F.Exterior => cut.f x) :=
    cut.smooth.continuous.comp continuous_subtypeVal
  have hA : IsClosed A := isClosed_le continuous_const hCut
  have hInterior {x : F.Exterior} (hx : 0 < cut.f x) : x ∈ interior A :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      ((isOpen_lt continuous_const hCut).mem_nhds hx) (fun _ h => h.le))
  have hFrontier (x : A) (hx : (x : F.Exterior) ∉ interior A) : cut.f x.val = 0 :=
    le_antisymm (not_lt.mp (fun hp => hx (hInterior hp))) x.property
  have hTubeFace (x : cut.Face) : B.includeFace x ∉ lift.tube := fun hx =>
    let ⟨_, _, he⟩ := lift.normal _ hx
    OnePoint.infty_ne_coe _ ((hMatch.2.1 x).symm.trans he)
  let bankLift : FramedLift T ((F.surface.pullback (Subtype.val : F.Exterior → X)).pullback
      (Subtype.val : A → F.Exterior)) := lift.pullback includePos
  have hTube (x : A) (hx : x ∈ bankLift.tube) : (x : F.Exterior) ∈ interior A := by
    by_contra h
    exact hTubeFace ⟨x.val.val, hFrontier x h⟩ hx
  have hPath (s) (x : A) (hx : (x : F.Exterior) ∉ interior A) :
      bankLift.path (s, x) = T.zero := hMatch.2.2 s ⟨x.val.val, hFrontier x hx⟩
  have hS : (F.surface.pullback (Subtype.val : F.Exterior → X)).carrier ⊆ A :=
    fun _ hx => hSheet _ hx
  let M := FramedLift.extendVacuum hA hS bankLift hTube hPath
  refine ⟨M, ?_, ?_, ?_⟩
  · apply FramedLift.ext_data
    · intro x
      exact FramedLift.extendVacuum_collapse_on hA hS bankLift hTube hPath
        (show (⟨x.val.val, x.property⟩ : F.Exterior) ∈ A from x.val.property)
    · ext x
      change (⟨x.val.val, x.property⟩ : F.Exterior) ∈ Subtype.val '' bankLift.tube ↔ x ∈ lift.tube
      refine ⟨fun ⟨y, hy, he⟩ => ?_, fun hx => ⟨⟨⟨x.val.val, x.property⟩, x.val.property⟩, hx, rfl⟩⟩
      have he' : includePos y = x :=
        Subtype.ext (Subtype.ext (congrArg (Subtype.val : F.Exterior → X) he))
      exact he' ▸ (show includePos y ∈ lift.tube from hy)
    · intro s x
      exact FramedLift.extendVacuum_path_on hA hS bankLift hTube hPath s
        (show (⟨x.val.val, x.property⟩ : F.Exterior) ∈ A from x.val.property)
  · rintro _ hx ⟨x, hin, rfl⟩
    exact hTubeFace ⟨x.val.val, le_antisymm hx x.property⟩ hin
  · intro s x hx
    by_cases he : x ∈ A
    · exact (FramedLift.extendVacuum_path_on hA hS bankLift hTube hPath s he).trans
        (hMatch.2.2 s ⟨x.val, le_antisymm hx he⟩)
    · exact FramedLift.extendVacuum_path_off hA hS bankLift hTube hPath s he

end Filling

end ExoticS4
