module

public import ExoticS4.Lib.Movie.FoamZipMarking
public import ExoticS4.Lib.Movie.FoamZipOrderedBinding
public import ExoticS4.Lib.Gl2.Blanchet.CornerCycles

/-!
# Cut boundaries of the zip and unzip

The three disk parametrizations preserve the entire cut boundaries.
For each blue disk the cut boundary is the binding followed by the
corresponding part of the saddle boundary. For the red disk the cut
boundary is the binding and the outgoing red edge. These are the
boundary walks of the elementary theta prefoam (BHPW l.458–487, 597–627).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Movie.FoamZipModel

open ExoticS4.Gl2.Blanchet FoamSaddleModel Set Function Topology

/-- Three boundary edges of the rectangle constitute the part of the
blue disk boundary away from its binding side (BHPW l.458–487). -/
def rectangleExterior (q : ℝ × ℝ) : Prop := q.1 = 1 ∨ q.1 = -1 ∨ q.2 = 1

/-- The full boundary of the closed coordinate rectangle. -/
def rectangleBoundary (q : ℝ × ℝ) : Prop := rectangleExterior q ∨ q.2 = 0

theorem diskRectangleHomeomorph_boundary (p : FoamCupModel.Source) :
    rectangleBoundary (diskRectangleHomeomorph p).val ↔ ‖p.val‖ = 1 := by
  rw [← diskDiamondHomeomorph_boundary p]
  let q := (diskDiamondHomeomorph p).val
  have hq : |q.1| + |q.2| ≤ 1 := (diskDiamondHomeomorph p).property
  change rectangleBoundary (q.1 + q.2, (q.1 - q.2 + 1) / 2) ↔ |q.1| + |q.2| = 1
  unfold rectangleBoundary rectangleExterior
  dsimp only
  rcases le_total 0 q.1 with hx | hx <;> rcases le_total 0 q.2 with hy | hy
  · simp only [abs_of_nonneg hx, abs_of_nonneg hy] at hq ⊢
    grind
  · simp only [abs_of_nonneg hx, abs_of_nonpos hy] at hq ⊢
    grind
  · simp only [abs_of_nonpos hx, abs_of_nonneg hy] at hq ⊢
    grind
  · simp only [abs_of_nonpos hx, abs_of_nonpos hy] at hq ⊢
    grind

theorem rectangleToTriangle_axes_iff {q : ℝ × ℝ} (hq : q ∈ patchRectangle) :
    (rectangleToTriangle q).1 = 0 ∨ (rectangleToTriangle q).2 = 0 ↔ q.2 = 0 := by
  constructor
  · intro h
    exact (congrArg Prod.snd (triangleToRectangle_rectangleToTriangle hq)).symm.trans
      (triangleToRectangle_axes (rectangleToTriangle_mem hq) h)
  · intro h
    rw [show q = (q.1, 0) from Prod.ext rfl h, rectangleToTriangle_zero]
    change max q.1 0 = 0 ∨ max (-q.1) 0 = 0
    rcases le_total q.1 0 with hq | hq
    · exact Or.inl (max_eq_right hq)
    · exact Or.inr (max_eq_right (by linarith only [hq]))

theorem halfDiamond_exterior_iff {negative : Bool} {q : ℝ × ℝ}
    (hq : q ∈ halfDiamond negative) :
    rectangleExterior (halfDiamondCoordinates negative q) ↔ |q.1| + |q.2| = 1 := by
  have hq' : |q.1| + |q.2| ≤ 1 := hq.1
  have hd := hq.2
  change q.1 + q.2 = 1 ∨ q.1 + q.2 = -1 ∨ branchSign negative * (q.1 - q.2) = 1 ↔ _
  cases negative <;>
    simp only [branchSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul] at hd ⊢
  all_goals
    rcases le_total 0 q.1 with hx | hx <;> rcases le_total 0 q.2 with hy | hy
    all_goals
      first
      | simp only [abs_of_nonneg hx, abs_of_nonneg hy] at hq' ⊢
      | simp only [abs_of_nonneg hx, abs_of_nonpos hy] at hq' ⊢
      | simp only [abs_of_nonpos hx, abs_of_nonneg hy] at hq' ⊢
      | simp only [abs_of_nonpos hx, abs_of_nonpos hy] at hq' ⊢
    all_goals grind

/-- The binding is the bottom edge of each blue facet rectangle
(BHPW Figure 1, l.458–487). -/
theorem blueFacetRectangleHomeomorph_binding (negative : Bool) (z : ↥(blueFacet negative)) :
    (blueFacetRectangleHomeomorph negative z).val.2 = 0 ↔ z.val ∈ binding := by
  let p : SaddleSource := ⟨z.val, blueFacet_subset_saddle negative z.property⟩
  change branchSign negative * ((saddleFlatten p).1 - (saddleFlatten p).2) = 0 ↔ _
  have hs : branchSign negative ≠ 0 := by cases negative <;> norm_num [branchSign]
  rw [mul_eq_zero, or_iff_right hs, sub_eq_zero, saddleFlatten_binding_iff]

/-- The other three edges are exactly the original saddle boundary
portion of each cut facet (BHPW l.458–487, 597–627). -/
theorem blueFacetRectangleHomeomorph_exterior (negative : Bool) (z : ↥(blueFacet negative)) :
    rectangleExterior (blueFacetRectangleHomeomorph negative z).val ↔ z.val ∈ saddleBoundary := by
  let p : SaddleSource := ⟨z.val, blueFacet_subset_saddle negative z.property⟩
  have h := halfDiamond_exterior_iff (blueFacetCoordinates negative z).property
  change rectangleExterior (halfDiamondCoordinates negative (saddleFlatten p)) ↔
    z.val ∈ saddle ∧ (z.val.2 = 0 ∨ z.val.2 = 1 ∨ ‖z.val.1‖ = 1)
  exact h.trans ((saddleFlatten_boundary_iff p).trans (and_iff_right p.property).symm)

/-- The entire blue cut-disk boundary is its binding together with the
corresponding part of the original saddle boundary (BHPW l.458–487). -/
theorem blueFacetDisk_boundary (negative : Bool) (p : FoamCupModel.Source) :
    blueFacetDisk negative p ∈ saddleBoundary ∨ blueFacetDisk negative p ∈ binding ↔
      ‖p.val‖ = 1 := by
  let e := blueFacetRectangleHomeomorph negative
  let z := e.symm (diskRectangleHomeomorph p)
  change z.val ∈ saddleBoundary ∨ z.val ∈ binding ↔ _
  rw [← blueFacetRectangleHomeomorph_exterior negative z,
    ← blueFacetRectangleHomeomorph_binding negative z]
  change rectangleBoundary (e z).val ↔ _
  rw [show e z = diskRectangleHomeomorph p from e.apply_symm_apply _,
    diskRectangleHomeomorph_boundary]

/-- The entire red cut-disk boundary is its binding and the outgoing
red edge (BHPW l.458–487, 1555–1563). -/
theorem redDisk_boundary (p : FoamCupModel.Source) :
    redDisk p ∈ binding ∨ (redDisk p).2 = 1 ↔ ‖p.val‖ = 1 := by
  let r := (diskRectangleHomeomorph p).val
  have hr : r ∈ patchRectangle := (diskRectangleHomeomorph p).property
  change redTrianglePoint (rectangleToTriangle r) ∈ binding ∨
    (redTrianglePoint (rectangleToTriangle r)).2 = 1 ↔ _
  rw [redTrianglePoint_binding_iff (rectangleToTriangle_mem hr),
    redTrianglePoint_top_iff (rectangleToTriangle_mem hr), rectangleToTriangle_axes_iff hr,
    rectangleToTriangle_boundary hr, or_comm]
  exact diskRectangleHomeomorph_boundary p

/-- The nonbinding side of each rounded blue cut boundary consists of
the incoming arc, both vertical sides, and the two outgoing half edges
(BHPW l.458–487, 597–620). -/
def roundedBlueEdge (side : Bool) (s : unitInterval) : DiskPlane × ℝ :=
  let q : ↥patchTriangle := ⟨((s : ℝ), 1 - s), s.property.1, sub_nonneg.mpr s.property.2,
    by dsimp only; linarith⟩
  ((blueFacetRectangleHomeomorph side).symm (rectangleTriangleHomeomorph.symm q)).val

theorem isClosedEmbedding_roundedBlueEdge (side : Bool) :
    IsClosedEmbedding (roundedBlueEdge side) := by
  let q (s : unitInterval) : ↥patchTriangle :=
    ⟨((s : ℝ), 1 - s), s.property.1, sub_nonneg.mpr s.property.2, by dsimp only; linarith⟩
  have hq : IsClosedEmbedding q := Continuous.isClosedEmbedding
    (((continuous_subtypeVal : Continuous (fun s : unitInterval => (s : ℝ))).prodMk
      (continuous_const.sub continuous_subtypeVal)).subtype_mk _)
    (fun _ _ h => Subtype.ext (congrArg (fun r : ↥patchTriangle => r.val.1) h))
  exact (isCompact_blueFacet side).isClosed.isClosedEmbedding_subtypeVal.comp
    ((blueFacetRectangleHomeomorph side).symm.isClosedEmbedding.comp
      (rectangleTriangleHomeomorph.symm.isClosedEmbedding.comp hq))

theorem range_roundedBlueEdge (side : Bool) :
    range (roundedBlueEdge side) = blueFacet side ∩ saddleBoundary := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro z ⟨s, rfl⟩
    let q : ↥patchTriangle := ⟨((s : ℝ), 1 - s), s.property.1, sub_nonneg.mpr s.property.2,
      by dsimp only; linarith⟩
    let r := rectangleTriangleHomeomorph.symm q
    let p := (blueFacetRectangleHomeomorph side).symm r
    refine ⟨p.property, (blueFacetRectangleHomeomorph_exterior side p).mp ?_⟩
    rw [show blueFacetRectangleHomeomorph side p = r from Homeomorph.apply_symm_apply _ _]
    apply (rectangleToTriangle_boundary r.property).mp
    have he : rectangleToTriangle r.val = q.val :=
      congrArg Subtype.val (rectangleTriangleHomeomorph.apply_symm_apply q)
    rw [he]
    change (s : ℝ) + (1 - s) = 1
    ring
  · rintro z ⟨hz, hb⟩
    let p : ↥(blueFacet side) := ⟨z, hz⟩
    let r := blueFacetRectangleHomeomorph side p
    let q := rectangleTriangleHomeomorph r
    have h := (blueFacetRectangleHomeomorph_exterior side p).mpr hb
    have he : q.val.1 + q.val.2 = 1 := (rectangleToTriangle_boundary r.property).mpr h
    let s : unitInterval := ⟨q.val.1, q.property.1, by linarith only [he, q.property.2.1]⟩
    have hs : (⟨((s : ℝ), 1 - s), s.property.1, sub_nonneg.mpr s.property.2,
      by dsimp only; linarith⟩ : ↥patchTriangle) = q :=
      Subtype.ext (Prod.ext rfl (by dsimp only [s]; linarith only [he]))
    refine ⟨s, ?_⟩
    unfold roundedBlueEdge
    rw [hs]
    dsimp only [q, r]
    rw [rectangleTriangleHomeomorph.symm_apply_apply,
      (blueFacetRectangleHomeomorph side).symm_apply_apply]

/-- The two vertices of the rounded theta web are the original
outgoing blue-arc midpoints (BHPW l.458–487, 1555–1563). -/
def zipVertex (branch : Bool) : DiskPlane × ℝ := (endArc true branch 0, 1)

theorem zipVertex_mem_binding (branch : Bool) : zipVertex branch ∈ binding := by
  have h : endArc true branch 0 ∈ DiskPlacement.sectionAt saddle 1 := by
    rw [sectionAt_upper (by norm_num : (1 : ℝ) ∈ Icc (3 / 4) 1)]
    exact endArc_mem_endSection _ _ (by norm_num)
  have hd := endArc_difference true branch 0
  simp only [endSign, ↓reduceIte, one_mul, mul_zero, sub_eq_zero] at hd
  exact ⟨h, hd⟩

/-- No other point where the binding meets the boundary of the
thickened disk occurs (BHPW l.458–487, 597–620). -/
theorem binding_inter_saddleBoundary : binding ∩ saddleBoundary = range zipVertex := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro z ⟨hz, _, ht | ht | hr⟩
    · have h := binding_height hz
      linarith only [h, ht]
    · have hp : z.1 ∈ DiskPlacement.sectionAt saddle 1 := by
        change (z.1, (1 : ℝ)) ∈ saddle
        exact ht ▸ (show (z.1, z.2) ∈ saddle from hz.1)
      rw [sectionAt_upper (by norm_num : (1 : ℝ) ∈ Icc (3 / 4) 1)] at hp
      obtain ⟨branch, u, _, hu⟩ := exists_endArc_of_mem hp
      have hd := endArc_difference true branch u
      simp only [hu, endSign, ↓reduceIte, one_mul, hz.2, sub_self] at hd
      have hn : branchSign branch ≠ 0 := by cases branch <;> norm_num [branchSign]
      have hu' := (mul_eq_zero.mp hd.symm).resolve_left hn
      rw [hu'] at hu
      exact ⟨branch, Prod.ext hu ht.symm⟩
    · have hred : z ∈ red := (show z ∈ red ∩ saddle from red_inter_saddle.symm ▸ hz).1
      have h := red_radius hred
      rw [hr] at h
      norm_num at h
  · rintro z ⟨branch, rfl⟩
    exact ⟨zipVertex_mem_binding branch, (zipVertex_mem_binding branch).1, Or.inr (Or.inl rfl)⟩

/-- The two rounded blue edges meet exactly at both theta-web
vertices (BHPW l.458–487). -/
theorem roundedBlueEdge_inter :
    range (roundedBlueEdge false) ∩ range (roundedBlueEdge true) = range zipVertex := by
  rw [range_roundedBlueEdge, range_roundedBlueEdge, ← binding_inter_saddleBoundary, ← blue_inter]
  ext z
  change (z ∈ bluePositive ∧ z ∈ saddleBoundary) ∧
    (z ∈ blueNegative ∧ z ∈ saddleBoundary) ↔ (z ∈ bluePositive ∧ z ∈ blueNegative) ∧
      z ∈ saddleBoundary
  grind

/-- The red edge in the rounded web is its original chronological
marking (BHPW l.458–487, 597–620). -/
def roundedRedEdge (s : unitInterval) : DiskPlane × ℝ := (redEdge s, 1)

theorem range_roundedRedEdge : range roundedRedEdge = {z | z ∈ red ∧ z.2 = 1} := by
  have h := sectionAt_red_upper (by norm_num : (1 : ℝ) ∈ Icc (3 / 4) 1)
  rw [← range_redEdge] at h
  refine Set.Subset.antisymm ?_ ?_
  · rintro z ⟨s, rfl⟩
    have hs : redEdge s ∈ DiskPlacement.sectionAt red 1 := h.symm ▸ mem_range_self s
    exact ⟨hs, rfl⟩
  · rintro ⟨p, t⟩ ⟨hz, ht⟩
    change t = 1 at ht
    subst t
    obtain ⟨s, hs⟩ := (show p ∈ range redEdge from h ▸ hz)
    exact ⟨s, Prod.ext hs rfl⟩

/-- Each rounded blue edge attaches to the red edge at precisely the
two prescribed theta-web vertices (BHPW Figure 1, l.458–487). -/
theorem roundedBlueEdge_inter_red (side : Bool) :
    range (roundedBlueEdge side) ∩ range roundedRedEdge = range zipVertex := by
  rw [range_roundedBlueEdge, range_roundedRedEdge, ← binding_inter_saddleBoundary]
  refine Set.Subset.antisymm ?_ ?_
  · rintro z ⟨⟨hz, hb⟩, hr, _⟩
    exact ⟨red_inter_saddle ▸ (show z ∈ red ∩ saddle from
      ⟨hr, blueFacet_subset_saddle side hz⟩), hb⟩
  · rintro z ⟨hz, hb⟩
    have h : z ∈ range zipVertex := binding_inter_saddleBoundary ▸ (show z ∈
      binding ∩ saddleBoundary from ⟨hz, hb⟩)
    obtain ⟨branch, rfl⟩ := h
    have hr : zipVertex branch ∈ red :=
      (show zipVertex branch ∈ red ∩ saddle from red_inter_saddle.symm ▸ hz).1
    have hf : zipVertex branch ∈ blueFacet side := by
      cases side <;> exact ⟨hz.1, by first | exact hz.2.le | exact hz.2.ge⟩
    exact ⟨⟨hf, hb⟩, hr, rfl⟩

/-- A cut-boundary segment of the elementary theta prefoam determines
the positive or negative side by its ordered binding-side label
(BHPW Figure 1, l.478–487). -/
def thetaBlueSegmentSide : BindingIntervals.theta.Segment false → Bool
  | .inl (_, s) => (show Fin 2 from s) == 1
  | .inr e => e.val == 2

theorem thetaBlueSegmentSide_next (a : BindingIntervals.theta.Segment false) :
    thetaBlueSegmentSide (ThetaPrefoam.blueCorners.next a) = thetaBlueSegmentSide a := by
  change thetaBlueSegmentSide (ThetaPrefoam.blueNext a) = thetaBlueSegmentSide a
  rcases a with ⟨⟨⟩, s⟩ | ⟨e, he⟩
  · fin_cases s
    · change thetaBlueSegmentSide (ThetaPrefoam.blueNext (.inl ((), (0 : Fin 2)))) =
        thetaBlueSegmentSide (.inl ((), (0 : Fin 2)))
      rw [ThetaPrefoam.blueNext_side_zero]
      rfl
    · change thetaBlueSegmentSide (ThetaPrefoam.blueNext (.inl ((), (1 : Fin 2)))) =
        thetaBlueSegmentSide (.inl ((), (1 : Fin 2)))
      rw [ThetaPrefoam.blueNext_side_one]
      rfl
  · fin_cases e
    · exact Bool.noConfusion he
    · change thetaBlueSegmentSide (ThetaPrefoam.blueNext (.inr ⟨1, rfl⟩)) =
        thetaBlueSegmentSide (.inr ⟨1, rfl⟩)
      rw [ThetaPrefoam.blueNext_edge_one]
      rfl
    · change thetaBlueSegmentSide (ThetaPrefoam.blueNext (.inr ⟨2, rfl⟩)) =
        thetaBlueSegmentSide (.inr ⟨2, rfl⟩)
      rw [ThetaPrefoam.blueNext_edge_two]
      rfl

/-- The finite cut-boundary labels of the elementary theta prefoam
(BHPW l.458–487). -/
local instance thetaBoundaryFintype (red : Bool) :
    Fintype ((ThetaPrefoam.foam.corners red).Boundary ThetaPrefoam.foam.BindingCircle) :=
  (ThetaPrefoam.foam.corners red).instFintypeBoundaryOfFinite _

/-- The finite cut-boundary labels after chronological reflection
(BHPW (2.20), l.621–627). -/
local instance thetaReverseBoundaryFintype (red : Bool) :
    Fintype ((ThetaPrefoam.foam.reverse.corners red).Boundary
      ThetaPrefoam.foam.reverse.BindingCircle) :=
  (ThetaPrefoam.foam.reverse.corners red).instFintypeBoundaryOfFinite _

/-- The boundary cycles and blue facet components are indexed by the
same ordered sides of the elementary binding (BHPW l.478–487). -/
def thetaBlueComponentSide : (ThetaPrefoam.foam.surface false).Component → Bool
  | .inl ⟨e, _⟩ => e.elim
  | .inr (.inl ⟨e, _⟩) => e.elim
  | .inr (.inr c) => BoundaryCycles.lift _ thetaBlueSegmentSide thetaBlueSegmentSide_next c

/-- The blue component attached to the given ordered binding side
(BHPW Figure 1, l.478–487). -/
def thetaBlueComponentAt (side : Bool) : (ThetaPrefoam.foam.surface false).Component :=
  let s : Fin 2 := if side then 1 else 0
  .inr (.inr ⟦.inl ((), s)⟧)

@[simp]
theorem thetaBlueComponentSide_at (side : Bool) :
    thetaBlueComponentSide (thetaBlueComponentAt side) = side := by
  cases side <;> rfl

/-- Each rounded blue edge closes the cut-boundary cycle of its
preceding binding side (BHPW Figure 1, l.478–487). -/
theorem thetaBlueComponentAt_regular (side : Bool) :
    thetaBlueComponentAt side =
      (.inr (.inr ⟦.inr ⟨if side then (2 : Fin 3) else 1, by cases side <;> rfl⟩⟧) :
        (ThetaPrefoam.foam.surface false).Component) := by
  cases side
  · apply congrArg (fun c : ThetaPrefoam.blueCorners.Circle =>
      (.inr (.inr c) : (ThetaPrefoam.foam.surface false).Component))
    have h := ThetaPrefoam.blueCorners.circle_next (.inl ((), (0 : Fin 2)))
    change (⟦ThetaPrefoam.blueNext (.inl ((), 0))⟧ : ThetaPrefoam.blueCorners.Circle) = _ at h
    rw [ThetaPrefoam.blueNext_side_zero] at h
    exact h.symm
  · apply congrArg (fun c : ThetaPrefoam.blueCorners.Circle =>
      (.inr (.inr c) : (ThetaPrefoam.foam.surface false).Component))
    have h := ThetaPrefoam.blueCorners.circle_next (.inl ((), (1 : Fin 2)))
    change (⟦ThetaPrefoam.blueNext (.inl ((), 1))⟧ : ThetaPrefoam.blueCorners.Circle) = _ at h
    rw [ThetaPrefoam.blueNext_side_one] at h
    exact h.symm

/-- There are exactly two blue facet components, indexed by the
positive and negative sides of the binding (BHPW l.478–487). -/
theorem thetaBlueComponentAt_side (K : (ThetaPrefoam.foam.surface false).Component) :
    thetaBlueComponentAt (thetaBlueComponentSide K) = K := by
  rcases K with ⟨e, _⟩ | (⟨e, _⟩ | c)
  · exact e.elim
  · exact e.elim
  · induction c using Quotient.inductionOn with
    | h a =>
      rcases a with ⟨⟨⟩, side⟩ | ⟨e, he⟩
      · fin_cases side <;> rfl
      · fin_cases e
        · exact Bool.noConfusion he
        · exact thetaBlueComponentAt_regular false
        · exact thetaBlueComponentAt_regular true

/-- The red edge is part of the unique red cut-boundary circle
(BHPW Figure 1, l.478–487). -/
theorem thetaRedComponent_unique (K : (ThetaPrefoam.foam.surface true).Component) :
    K = .inr (.inr ⟦.inr ⟨(0 : Fin 3), rfl⟩⟧) := by
  rcases K with ⟨e, _⟩ | (⟨e, _⟩ | c)
  · exact e.elim
  · exact e.elim
  · induction c using Quotient.inductionOn with
    | h a =>
      rcases a with ⟨⟨⟩, ⟨⟩⟩ | ⟨e, he⟩
      · apply congrArg (fun c : ThetaPrefoam.redCorners.Circle =>
          (.inr (.inr c) : (ThetaPrefoam.foam.surface true).Component))
        have h := ThetaPrefoam.redCorners.circle_next (.inl ((), ()))
        change (⟦ThetaPrefoam.redNext (.inl ((), ()))⟧ : ThetaPrefoam.redCorners.Circle) = _ at h
        rw [ThetaPrefoam.redNext_side] at h
        exact h.symm
      · fin_cases e
        · rfl
        · exact Bool.noConfusion he
        · exact Bool.noConfusion he

/-- The geometric disks realizing the actual blue component labels
of the elementary theta prefoam (BHPW Figure 1, l.458–487). -/
def zipBlueFacet (K : (ThetaPrefoam.foam.surface false).Component)
    (p : FoamCupModel.Source) : DiskPlane × ℝ :=
  blueFacetDisk (thetaBlueComponentSide K) p

theorem range_zipBlueFacet (K : (ThetaPrefoam.foam.surface false).Component) :
    range (zipBlueFacet K) = blueFacet (thetaBlueComponentSide K) :=
  range_blueFacetDisk _

theorem isClosedEmbedding_zipBlueFacet (K : (ThetaPrefoam.foam.surface false).Component) :
    IsClosedEmbedding (zipBlueFacet K) :=
  isClosedEmbedding_blueFacetDisk _

/-- The red disk realizes the red component of the elementary theta
prefoam (BHPW Figure 1, l.458–487). -/
def zipRedFacet (_K : (ThetaPrefoam.foam.surface true).Component)
    (p : FoamCupModel.Source) : DiskPlane × ℝ :=
  redDisk p

/-- The rounded blue edge and its binding cover precisely the
boundary of the disk indexed by that elementary facet label
(BHPW l.458–487, 597–620). -/
theorem zipBlueFacet_boundary (K : (ThetaPrefoam.foam.surface false).Component)
    (p : FoamCupModel.Source) :
    zipBlueFacet K p ∈ range (roundedBlueEdge (thetaBlueComponentSide K)) ∪ binding ↔
      ‖p.val‖ = 1 := by
  have h : zipBlueFacet K p ∈ blueFacet (thetaBlueComponentSide K) :=
    (blueFacetDiskHomeomorph _ p).property
  rw [mem_union, range_roundedBlueEdge, mem_inter_iff, and_iff_right h]
  exact blueFacetDisk_boundary _ _

/-- The outgoing red edge and binding give the boundary of the
elementary red disk (BHPW l.458–487, 597–620). -/
theorem zipRedFacet_boundary (K : (ThetaPrefoam.foam.surface true).Component)
    (p : FoamCupModel.Source) :
    zipRedFacet K p ∈ binding ∪ range roundedRedEdge ↔ ‖p.val‖ = 1 := by
  have h : redDisk p ∈ red := (redDiskHomeomorph p).property
  rw [mem_union, range_roundedRedEdge]
  change redDisk p ∈ binding ∨ (redDisk p ∈ red ∧ (redDisk p).2 = 1) ↔ _
  rw [and_iff_right h]
  exact redDisk_boundary p

/-- The three labeled facet disks recover the entire collared zip
carrier (BHPW Figure 1, l.458–487). -/
theorem zipFacets_cover (K : (ThetaPrefoam.foam.surface true).Component) :
    range (zipBlueFacet (thetaBlueComponentAt false)) ∪
      range (zipBlueFacet (thetaBlueComponentAt true)) ∪ range (zipRedFacet K) = carrier := by
  rw [range_zipBlueFacet, range_zipBlueFacet, thetaBlueComponentSide_at,
    thetaBlueComponentSide_at]
  change bluePositive ∪ blueNegative ∪ range redDisk = carrier
  rw [range_redDisk, blue_red_union]

/-- Reflection retains the three realized facet disks and their
computed component labels (BHPW (2.20), l.621–627). -/
theorem range_unzipBlueFacet (K : (ThetaPrefoam.foam.reverse.surface false).Component) :
    range (DiskPlacement.reflect ∘ zipBlueFacet K) =
      DiskPlacement.reflect '' blueFacet (thetaBlueComponentSide K) := by
  rw [range_comp, range_zipBlueFacet]

theorem range_unzipRedFacet (K : (ThetaPrefoam.foam.reverse.surface true).Component) :
    range (DiskPlacement.reflect ∘ zipRedFacet K) = unzipRed := by
  change range (DiskPlacement.reflect ∘ redDisk) = unzipRed
  rw [range_comp, range_redDisk, unzipRed]

end ExoticS4.Movie.FoamZipModel
