import ExoticS4.Paper.Manifold.PlanarHandlebodySemicircleIntervals
import Mathlib.Analysis.Convex.PathConnected

/-! # Parametrized labelled semicircles on the C7 caps

For X 1489–1496 the complete restricted semicircle, with both endpoints
retained, is parametrized by its real coordinate. Its cap lifts retain
all the set-level disjointness proved for the labelled drawing.
-/

open Set Function Topology
open scoped unitInterval
noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

/-- A hole centre is removed from the planar region (X 1493–1495). -/
theorem holeCenter_not_memRegion {g : ℕ} (i : Fin g) : holeCenter i ∉ Region g :=
  fun h => (not_le_of_gt (zero_lt_one : (0 : ℝ) < 1)) (by
    simpa only [sub_self, norm_zero] using h.2 i)

/-- Every real vertex position is removed by its own hole or by the
outer circle (X 1489–1496). -/
theorem drawingAbscissa_not_memRegion {g r : ℕ} (hr : r < g + 1) :
    ((drawingAbscissa g r : ℝ) : ℂ) ∉ Region g := by
  by_cases h : r = 0
  case pos =>
    exact fun hz => (by
      have hn := (neg_le_abs ((drawingAbscissa g r : ℂ).re)).trans
        ((Complex.abs_re_le_norm _).trans hz.1)
      simp only [drawingAbscissa, h, ↓reduceIte, Complex.ofReal_re] at hn
      linarith)
  case neg =>
    have he : drawingAbscissa g r = (holeCenter (⟨r - 1, by omega⟩ : Fin g)).re := by
      simp only [drawingAbscissa, h, ↓reduceIte, holeCenter, Complex.ofReal_re]
      exact_mod_cast (show 3 * r = 3 * (r - 1) + 3 by omega)
    simpa only [he, holeCenter, Complex.ofReal_re] using
      holeCenter_not_memRegion (⟨r - 1, by omega⟩ : Fin g)

/-- Each original labelled vertex position is removed (X 1489–1496). -/
theorem drawingVertex_not_memRegion {n : ℕ} (v : Pants.Vertex n) :
    ((drawingVertex n v : ℝ) : ℂ) ∉ Region (Pants.genus n) :=
  drawingAbscissa_not_memRegion (Pants.hamiltonianRank_lt v)

/-- Both diameter centres are absent from the planar region, including
the exterior reference centre (X 1489–1496). -/
theorem drawingDiameter_not_memRegion {n : ℕ} (e : Pants.Edge n) :
    ((drawingDiameter e).1 : ℂ) ∉ Region (Pants.genus n) ∧
      ((drawingDiameter e).2 : ℂ) ∉ Region (Pants.genus n) := by
  rcases le_total (drawingVertex n (Pants.edge e).1)
    (drawingVertex n (Pants.edge e).2) with h | h
  case inl =>
    simpa only [drawingDiameter, min_eq_left h, max_eq_right h] using
      And.intro (drawingVertex_not_memRegion (Pants.edge e).1)
        (drawingVertex_not_memRegion (Pants.edge e).2)
  case inr =>
    simpa only [drawingDiameter, min_eq_right h, max_eq_left h] using
      And.intro (drawingVertex_not_memRegion (Pants.edge e).2)
        (drawingVertex_not_memRegion (Pants.edge e).1)

/-- The exact closed real parameter set of a labelled arc
(X 1489–1496). -/
def drawingParameters {n : ℕ} (e : Pants.Edge n) : Set ℝ :=
  semicircleParameters (Pants.genus n) (drawingDiameter e).1 (drawingDiameter e).2

/-- Every labelled parameter set contains the previously constructed
right wall point (X 1489–1496). -/
theorem drawingParameters_nonempty {n : ℕ} (e : Pants.Edge n) :
    (drawingParameters e).Nonempty := by
  exact ⟨(drawingRightEndpoint e).val.re,
    (mem_semicircleParameters_iff (Pants.edgePage e)
      (Ioo_subset_Icc_self (semicircle_re_mem (drawingRightEndpoint_mem e)))).mpr
        ((semicirclePoint_re (drawingRightEndpoint_mem e)).symm ▸
          (drawingRightEndpoint e).property)⟩

/-- The left real endpoint of the entire labelled arc (X 1489–1496). -/
def drawingLeftParameter {n : ℕ} (e : Pants.Edge n) : ℝ := sInf (drawingParameters e)

/-- The right real endpoint of the entire labelled arc (X 1489–1496). -/
def drawingRightParameter {n : ℕ} (e : Pants.Edge n) : ℝ := sSup (drawingParameters e)

/-- The labelled parameter set is exactly its closed endpoint interval
(X 1489–1496). -/
theorem drawingParameters_eq_Icc {n : ℕ} (e : Pants.Edge n) :
    drawingParameters e = Icc (drawingLeftParameter e) (drawingRightParameter e) :=
  semicircleParameters_eq_Icc (drawingParameters_nonempty e)

/-- Both extremal parameters are retained (X 1489–1496). -/
theorem drawingParameters_end {n : ℕ} (e : Pants.Edge n) :
    drawingLeftParameter e ∈ drawingParameters e ∧
      drawingRightParameter e ∈ drawingParameters e :=
  ⟨(semicircleParameters_isClosed _ _ _).csInf_mem (drawingParameters_nonempty e)
      (semicircleParameters_isCompact _ _ _).bddBelow,
    (semicircleParameters_isClosed _ _ _).csSup_mem (drawingParameters_nonempty e)
      (semicircleParameters_isCompact _ _ _).bddAbove⟩

/-- A surviving real coordinate determines an actual point of the
unchanged planar region (X 1489–1496). -/
def drawingPoint {n : ℕ} (e : Pants.Edge n) (x : drawingParameters e) :
    Region (Pants.genus n) :=
  ⟨semicirclePoint (Pants.edgePage e) (drawingDiameter e).1 (drawingDiameter e).2 x,
    (mem_semicircleParameters_iff (Pants.edgePage e) x.property.1.1).mp x.property⟩

/-- The exact point parametrization is continuous (X 1489–1496). -/
theorem drawingPoint_continuous {n : ℕ} (e : Pants.Edge n) : Continuous (drawingPoint e) :=
  ((semicirclePoint_continuous _ _ _).comp continuous_subtypeVal).subtype_mk _

/-- Every surviving parameter is on its labelled open semicircle,
including the retained wall endpoints (X 1489–1496). -/
theorem drawingPoint_mem {n : ℕ} (e : Pants.Edge n) (x : drawingParameters e) :
    drawingPoint e x ∈ drawingArc e :=
  semicirclePoint_mem _ (semicircleParameters_subset_Ioo
    (drawingDiameter_not_memRegion e).1 (drawingDiameter_not_memRegion e).2 x.property)

/-- The parametrization retains its real coordinate and is injective
(X 1489–1496). -/
theorem drawingPoint_injective {n : ℕ} (e : Pants.Edge n) : Injective (drawingPoint e) :=
  fun _ _ h => Subtype.ext (congrArg (fun z : Region (Pants.genus n) => z.val.re) h)

/-- The complete labelled subset is covered, not only a smaller subarc
(X 1489–1496). -/
theorem drawingPoint_range {n : ℕ} (e : Pants.Edge n) :
    range (drawingPoint e) = drawingArc e := by
  ext z
  constructor
  case mp => exact fun ⟨x, hx⟩ => hx ▸ drawingPoint_mem e x
  case mpr =>
    exact fun hz => ⟨⟨z.val.re,
      (mem_semicircleParameters_iff (Pants.edgePage e)
        (Ioo_subset_Icc_self (semicircle_re_mem hz))).mpr
          ((semicirclePoint_re hz).symm ▸ z.property)⟩,
      Subtype.ext (semicirclePoint_re hz)⟩

private theorem drawingParameterSegment_range {n : ℕ} (e : Pants.Edge n) :
    range (Path.segment (drawingLeftParameter e) (drawingRightParameter e)) =
      drawingParameters e := by
  exact (Path.range_segment _ _).trans ((segment_eq_Icc
    (show drawingLeftParameter e ≤ drawingRightParameter e from
      ((drawingParameters_eq_Icc e) ▸ (drawingParameters_end e).1).2)).trans
        (drawingParameters_eq_Icc e).symm)

/-- The affine interval path in the entire surviving parameter set
(X 1489–1496). -/
def drawingParameterPath {n : ℕ} (e : Pants.Edge n) :
    Path (⟨drawingLeftParameter e, (drawingParameters_end e).1⟩ : drawingParameters e)
      ⟨drawingRightParameter e, (drawingParameters_end e).2⟩ where
  toFun t := ⟨Path.segment (drawingLeftParameter e) (drawingRightParameter e) t,
    (drawingParameterSegment_range e) ▸ mem_range_self t⟩
  continuous_toFun := (Path.segment _ _).continuous.subtype_mk _
  source' := Subtype.ext (Path.segment _ _).source
  target' := Subtype.ext (Path.segment _ _).target

/-- The full labelled planar arc, with its exact two endpoints
(X 1489–1496). -/
def drawingPath {n : ℕ} (e : Pants.Edge n) :=
  (drawingParameterPath e).map (drawingPoint_continuous e)

/-- The affine parameter path covers every surviving real coordinate
(X 1489–1496). -/
theorem drawingParameterPath_surjective {n : ℕ} (e : Pants.Edge n) :
    Surjective (drawingParameterPath e) := by
  intro x
  have hx : x.val ∈ range
      (Path.segment (drawingLeftParameter e) (drawingRightParameter e)) := by
    simpa only [drawingParameterSegment_range] using x.property
  exact hx.elim (fun t ht => ⟨t, Subtype.ext ht⟩)

/-- The exact real coordinate of the explicit right wall intersection
(X 1493–1496). -/
theorem drawingRightEndpoint_re {n : ℕ} (e : Pants.Edge n) :
    (drawingRightEndpoint e).val.re = (drawingDiameter e).2 -
      ((drawingDiameter e).2 - (drawingDiameter e).1)⁻¹ := by
  cases hp : Pants.edgePage e <;> simp [drawingRightEndpoint, semicircleRightEnd, hp]

/-- Every surviving point is on or to the left of the explicit right
unit-wall intersection (X 1493–1496). -/
theorem drawingParameter_le_rightEndpoint {n : ℕ} (e : Pants.Edge n)
    {x : ℝ} (hx : x ∈ drawingParameters e) :
    x ≤ (drawingRightEndpoint e).val.re := by
  have hi := mem_iInter.mp hx.2 (drawingRightHole e)
  simp only [mem_ofPred_eq, ← drawingDiameter_right] at hi
  rw [drawingRightEndpoint_re]
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr (drawingDiameter_lt e))).mp
  nlinarith [mul_inv_cancel₀ (sub_pos.mpr (drawingDiameter_lt e)).ne']

/-- The supremum is the explicit right unit-wall intersection already
constructed for the labelled subset (X 1493–1496). -/
theorem drawingRightParameter_eq {n : ℕ} (e : Pants.Edge n) :
    drawingRightParameter e = (drawingRightEndpoint e).val.re := by
  exact le_antisymm
    (csSup_le (drawingParameters_nonempty e) (fun _ hx =>
      drawingParameter_le_rightEndpoint e hx))
    (le_csSup (semicircleParameters_isCompact _ _ _).bddAbove
      ((mem_semicircleParameters_iff (Pants.edgePage e)
        (Ioo_subset_Icc_self (semicircle_re_mem (drawingRightEndpoint_mem e)))).mpr
          ((semicirclePoint_re (drawingRightEndpoint_mem e)).symm ▸
            (drawingRightEndpoint e).property)))

/-- Every real position lies within the specified enlarged diameter
bounds (X 1489–1496). -/
theorem drawingAbscissa_bounds {g r : ℕ} (hr : r < g + 1) :
    -outerRadius g - 3 ≤ drawingAbscissa g r ∧
      drawingAbscissa g r ≤ outerRadius g - 3 := by
  by_cases h : r = 0
  all_goals simp only [drawingAbscissa, h, ↓reduceIte, outerRadius]
  all_goals constructor <;> linarith [Nat.cast_nonneg (α := ℝ) g,
    Nat.cast_nonneg (α := ℝ) r, (Nat.cast_le (α := ℝ)).mpr (show r ≤ g by omega)]

/-- Bounds on both endpoints of every labelled diameter, including
reference edges (X 1489–1496). -/
theorem drawingDiameter_bounds {n : ℕ} (e : Pants.Edge n) :
    -outerRadius (Pants.genus n) - 3 ≤ (drawingDiameter e).1 ∧
      3 ≤ (drawingDiameter e).2 ∧
        (drawingDiameter e).2 ≤ outerRadius (Pants.genus n) - 3 := by
  refine ⟨le_min (drawingAbscissa_bounds (Pants.hamiltonianRank_lt _)).1
    (drawingAbscissa_bounds (Pants.hamiltonianRank_lt _)).1, ?_⟩
  rw [drawingDiameter_right, outerRadius]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (drawingRightHole e).val,
    (show ((drawingRightHole e).val : ℝ) + 1 ≤ (Pants.genus n : ℝ) from by
      exact_mod_cast Nat.succ_le_of_lt (drawingRightHole e).isLt)]

/-- A second surviving point, one unit left of the right diameter
centre, proves that the full arc is nondegenerate (X 1489–1496). -/
theorem drawingParameter_secondPoint {n : ℕ} (e : Pants.Edge n) :
    (drawingDiameter e).2 - 1 ∈ drawingParameters e := by
  have hgap := drawingDiameter_gap e
  obtain ⟨ha, hb, hbR⟩ := drawingDiameter_bounds e
  refine ⟨⟨⟨by linarith, by linarith⟩, ?_⟩, mem_iInter.mpr fun i => ?_⟩
  all_goals simp only [mem_ofPred_eq]
  case refine_1 =>
    nlinarith [(sq_le_sq₀ (show 0 ≤ (drawingDiameter e).2 by linarith)
      (show 0 ≤ outerRadius (Pants.genus n) - 3 by linarith)).mpr hbR]
  case refine_2 =>
    nlinarith [sq_nonneg ((drawingDiameter e).2 - 1 - (3 * (i.val : ℝ) + 3))]

/-- Each full labelled arc has distinct endpoints (X 1489–1496). -/
theorem drawingParameters_lt {n : ℕ} (e : Pants.Edge n) :
    drawingLeftParameter e < drawingRightParameter e := by
  have hl : drawingLeftParameter e ≤ (drawingDiameter e).2 - 1 :=
    csInf_le (semicircleParameters_isCompact _ _ _).bddBelow (drawingParameter_secondPoint e)
  rw [drawingRightParameter_eq, drawingRightEndpoint_re]
  linarith [(inv_lt_one₀ (sub_pos.mpr (drawingDiameter_lt e))).mpr
    (show 1 < (drawingDiameter e).2 - (drawingDiameter e).1 by
      linarith [drawingDiameter_gap e])]

/-- The interval parameter never identifies two distinct times
(X 1489–1496). -/
theorem drawingParameterPath_injective {n : ℕ} (e : Pants.Edge n) :
    Injective (drawingParameterPath e) := by
  intro s t h
  exact Path.segment_injective_of_ne (drawingParameters_lt e).ne (congrArg Subtype.val h)

/-- Each full labelled planar arc is a closed embedded interval
(X 1489–1496). -/
theorem drawingPath_isClosedEmbedding {n : ℕ} (e : Pants.Edge n) :
    IsClosedEmbedding (drawingPath e) :=
  (drawingPath e).continuous.isClosedEmbedding
    ((drawingPoint_injective e).comp (drawingParameterPath_injective e))

/-- The interval path covers exactly the original labelled subset
(X 1489–1496). -/
theorem drawingPath_range {n : ℕ} (e : Pants.Edge n) :
    range (drawingPath e) = drawingArc e := by
  exact (range_comp (drawingPoint e) (drawingParameterPath e)).trans
    (by simp only [(drawingParameterPath_surjective e).range_eq, image_univ,
      drawingPoint_range])

/-- The complete planar paths are simultaneously disjoint, including
both endpoints (X 1489–1496). -/
theorem drawingPaths_disjoint (n : ℕ) : Pairwise fun e f : Pants.Edge n =>
    Disjoint (range (drawingPath e)) (range (drawingPath f)) := by
  simpa only [drawingPath_range] using drawingArcs_disjoint n

/-- The full labelled interval path on either actual curved cap
(X 1489–1496). -/
def capDrawingPath {n : ℕ} (top : Bool) (e : Pants.Edge n) := capPath top (drawingPath e)

/-- Every full labelled cap arc is closed embedded (X 1489–1496). -/
theorem capDrawingPath_isClosedEmbedding {n : ℕ} (top : Bool) (e : Pants.Edge n) :
    IsClosedEmbedding (capDrawingPath top e) :=
  capPath_isClosedEmbedding top (drawingPath e) (drawingPath_isClosedEmbedding e).injective

/-- The cap path covers the entire previously constructed subset
(X 1489–1496). -/
theorem capDrawingPath_range {n : ℕ} (top : Bool) (e : Pants.Edge n) :
    range (capDrawingPath top e) = capDrawingArc top e := by
  exact (range_comp (capGraph _ top) (drawingPath e)).trans
    (congrArg (fun s => capGraph _ top '' s) (drawingPath_range e))

/-- All full paths on either cap are disjoint, including their endpoints
(X 1489–1496). -/
theorem capDrawingPaths_disjoint (n : ℕ) (top : Bool) : Pairwise fun e f : Pants.Edge n =>
    Disjoint (range (capDrawingPath top e)) (range (capDrawingPath top f)) := by
  simpa only [capDrawingPath_range] using capDrawingArcs_disjoint n top

/-- Full paths on opposite caps are disjoint for all labels, including
equal labels (X 1489–1496). -/
theorem capDrawingPaths_opposite_disjoint {n : ℕ} (e f : Pants.Edge n) :
    Disjoint (range (capDrawingPath true e)) (range (capDrawingPath false f)) := by
  simpa only [capDrawingPath_range] using capDrawingArcs_opposite_disjoint e f

/-- The path ends at the exact previously constructed right wall point
(X 1493–1496). -/
theorem drawingPath_one {n : ℕ} (e : Pants.Edge n) :
    drawingPath e 1 = drawingRightEndpoint e := by
  exact (drawingPath e).target.trans (Subtype.ext
    ((congrArg (semicirclePoint (Pants.edgePage e) (drawingDiameter e).1 (drawingDiameter e).2)
      (drawingRightParameter_eq e)).trans
        (semicirclePoint_re (drawingRightEndpoint_mem e))))

/-- The actual right junction angle is retained by both full cap paths
(X 1493–1496). -/
theorem capDrawingPath_one {n : ℕ} (top : Bool) (e : Pants.Edge n) :
    capDrawingPath top e 1 =
      wallJunction (some (drawingRightHole e)) top (drawingRightAngle e) := by
  exact (congrArg (capGraph _ top) (drawingPath_one e)).trans
    (capDrawingRightEndpoint_junction top e)

end ExoticS4.KnotBar.PlanarHandlebody
