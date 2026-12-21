import ExoticS4.Paper.Manifold.KnotBarExteriorIntersections
import ExoticS4.Paper.Manifold.KnotBarFacePrismBasis

/-!
# The actual rectangular C7 meridian as a based boundary loop

Traverse the first face-disk side and lower cap edge, then return along
the second face-disk side and upper cap edge. These four sides are the
whole previously embedded meridian, with an explicit direction
(X 1493–1496).
-/

open AbstractSimplicialComplex Set Topology TauCeti
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Pants

/-- A corner of the actual meridian rectangle (X 1493–1496). -/
def exteriorMeridianCorner {n : ℕ} (e : Edge n) (b c : Bool) :
    frontier (closedFacePrismUnion n) :=
  ⟨truncatedEdgeBand e (meridianAnnulusEnd b, meridianAnnulusEnd c),
    truncatedEdgeBand_mem_frontier e _ (by cases b <;> simp [meridianAnnulusEnd])⟩

/-- An entire cap side of the actual meridian rectangle (X 1493–1496). -/
def exteriorMeridianHorizontal {n : ℕ} (e : Edge n) (c : Bool) :
    Path (exteriorMeridianCorner e false c) (exteriorMeridianCorner e true c) where
  toFun s := ⟨truncatedEdgeBand e (s, meridianAnnulusEnd c),
    truncatedEdgeBand_mem_frontier e _ (by cases c <;> simp [meridianAnnulusEnd])⟩
  continuous_toFun := ((continuous_truncatedEdgeBand e).comp
    (continuous_id.prodMk continuous_const)).subtype_mk _
  source' := rfl
  target' := rfl

/-- An entire face-disk side of the actual meridian rectangle
(X 1493–1496). -/
def exteriorMeridianVertical {n : ℕ} (e : Edge n) (b : Bool) :
    Path (exteriorMeridianCorner e b false) (exteriorMeridianCorner e b true) where
  toFun t := ⟨truncatedEdgeBand e (meridianAnnulusEnd b, t),
    truncatedEdgeBand_mem_frontier e _ (by cases b <;> simp [meridianAnnulusEnd])⟩
  continuous_toFun := ((continuous_truncatedEdgeBand e).comp
    (continuous_const.prodMk continuous_id)).subtype_mk _
  source' := rfl
  target' := rfl

/-- The half-meridian through the first adjacent face, from the upper
first corner to the lower second corner (X 1493–1496). -/
def exteriorMeridianFirstHalf {n : ℕ} (e : Edge n) :
    Path (exteriorMeridianCorner e false false) (exteriorMeridianCorner e true true) :=
  (exteriorMeridianVertical e false).trans (exteriorMeridianHorizontal e true)

/-- The other half-meridian, between the same two actual corners
(X 1493–1496). -/
def exteriorMeridianSecondHalf {n : ℕ} (e : Edge n) :
    Path (exteriorMeridianCorner e false false) (exteriorMeridianCorner e true true) :=
  (exteriorMeridianHorizontal e false).trans (exteriorMeridianVertical e true)

/-- The actual whole meridian loop, with the first face crossing
directed from the north cap to the south cap (X 1493–1496). -/
def exteriorMeridianLoop {n : ℕ} (e : Edge n) :
    Path (exteriorMeridianCorner e false false) (exteriorMeridianCorner e false false) :=
  (exteriorMeridianFirstHalf e).trans (exteriorMeridianSecondHalf e).symm

/-- The four explicit sides traverse precisely the already embedded
whole meridian, retaining all corners (X 1493–1496). -/
theorem range_exteriorMeridianLoop {n : ℕ} (e : Edge n) :
    range (exteriorMeridianLoop e) = range (exteriorMeridianCuff e) := by
  simp only [exteriorMeridianLoop, exteriorMeridianFirstHalf, exteriorMeridianSecondHalf,
    Path.trans_range, Path.symm_range]
  apply Set.ext
  intro z
  constructor
  · intro hz
    rcases hz with (⟨t, rfl⟩ | ⟨s, rfl⟩) | (⟨s, rfl⟩ | ⟨t, rfl⟩)
    · obtain ⟨a, ha⟩ := RectangularCircle.exists_coord 0 t (Or.inl rfl)
      exact ⟨a, Subtype.ext (congrArg (truncatedEdgeBand e) ha)⟩
    · obtain ⟨a, ha⟩ := RectangularCircle.exists_coord s 1 (Or.inr (Or.inr (Or.inr rfl)))
      exact ⟨a, Subtype.ext (congrArg (truncatedEdgeBand e) ha)⟩
    · obtain ⟨a, ha⟩ := RectangularCircle.exists_coord s 0 (Or.inr (Or.inr (Or.inl rfl)))
      exact ⟨a, Subtype.ext (congrArg (truncatedEdgeBand e) ha)⟩
    · obtain ⟨a, ha⟩ := RectangularCircle.exists_coord 1 t (Or.inr (Or.inl rfl))
      exact ⟨a, Subtype.ext (congrArg (truncatedEdgeBand e) ha)⟩
  · rintro ⟨a, rfl⟩
    rcases RectangularCircle.coord_boundary a with hs | hs | ht | ht
    · exact Or.inl (Or.inl ⟨(RectangularCircle.coord a).2, Subtype.ext
        (congrArg (truncatedEdgeBand e) (Prod.ext hs.symm rfl))⟩)
    · exact Or.inr (Or.inr ⟨(RectangularCircle.coord a).2, Subtype.ext
        (congrArg (truncatedEdgeBand e) (Prod.ext hs.symm rfl))⟩)
    · exact Or.inr (Or.inl ⟨(RectangularCircle.coord a).1, Subtype.ext
        (congrArg (truncatedEdgeBand e) (Prod.ext rfl ht.symm))⟩)
    · exact Or.inl (Or.inr ⟨(RectangularCircle.coord a).1, Subtype.ext
        (congrArg (truncatedEdgeBand e) (Prod.ext rfl ht.symm))⟩)

/-- The actual point inclusion of the exterior frontier into the compact
exterior, used for its based meridians (X 1493–1496). -/
def exteriorBoundaryInclusion (n : ℕ) :
    C(frontier (closedFacePrismUnion n), closedFacePrismUnion n) :=
  ⟨fun x => ⟨x.val, (isCompact_closedFacePrismUnion n).isClosed.frontier_subset x.property⟩,
    continuous_subtypeVal.subtype_mk _⟩

end ExoticS4.KnotBar.Pants
