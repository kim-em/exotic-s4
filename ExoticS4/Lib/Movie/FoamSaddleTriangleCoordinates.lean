module

public import ExoticS4.Lib.Movie.FoamSaddlePatchCoordinates

/-!
# Triangular coordinates for gluing the four saddle pieces

A piecewise linear homeomorphism sends the coordinate rectangle to a
triangle, taking the two halves of its bottom edge to the two radial
edges. Four signed copies form a planar disk. These coordinates retain
the whole boundary, rather than computing only a facet count
(BHPW l.458–487, 597–620).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Movie.FoamSaddleModel

open ExoticS4.Gl2.Blanchet Set Function Topology

/-- The closed triangle in one quadrant (BHPW l.597–620). -/
def patchTriangle : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}

/-- Piecewise linear coordinates on the three triangles obtained by
joining the bottom midpoint to the top corners (BHPW l.597–620). -/
def rectangleToTriangle (q : ℝ × ℝ) : ℝ × ℝ :=
  ((3 * q.2 + q.1 + 5 * max (q.1 - q.2) 0 + max (-q.1 - q.2) 0) / 6,
   (3 * q.2 - q.1 + max (q.1 - q.2) 0 + 5 * max (-q.1 - q.2) 0) / 6)

/-- The inverse distinguishes the two corner triangles and the middle
triangle (BHPW l.597–620). -/
def triangleToRectangle (q : ℝ × ℝ) : ℝ × ℝ :=
  if 2 * q.2 ≤ q.1 then (q.1 + q.2, 3 * q.2)
  else if 2 * q.1 ≤ q.2 then (-(q.1 + q.2), 3 * q.1)
  else (3 * (q.1 - q.2), q.1 + q.2)

/-- The continuous formula takes the whole rectangle to the closed
triangle (BHPW l.597–620). -/
theorem rectangleToTriangle_mem {q : ℝ × ℝ} (hq : q ∈ patchRectangle) :
    rectangleToTriangle q ∈ patchTriangle := by
  grind [rectangleToTriangle, patchRectangle, patchTriangle]

/-- The inverse returns the original rectangle coordinates, including
all three common edges (BHPW l.597–620). -/
theorem triangleToRectangle_rectangleToTriangle {q : ℝ × ℝ}
    (hq : q ∈ patchRectangle) :
    triangleToRectangle (rectangleToTriangle q) = q := by
  grind [triangleToRectangle, rectangleToTriangle, patchRectangle, Prod.ext_iff]

/-- Every triangle point has rectangle coordinates (BHPW l.597–620). -/
theorem triangleToRectangle_mem {q : ℝ × ℝ} (hq : q ∈ patchTriangle) :
    triangleToRectangle q ∈ patchRectangle := by
  grind [triangleToRectangle, patchRectangle, patchTriangle]

/-- The reconstructed rectangle maps back to the original triangle
point (BHPW l.597–620). -/
theorem rectangleToTriangle_triangleToRectangle {q : ℝ × ℝ}
    (hq : q ∈ patchTriangle) :
    rectangleToTriangle (triangleToRectangle q) = q := by
  grind [triangleToRectangle, rectangleToTriangle, patchTriangle, Prod.ext_iff]

/-- The piecewise linear map is continuous on the whole coordinate
plane (BHPW l.597–620). -/
theorem continuous_rectangleToTriangle : Continuous rectangleToTriangle := by
  unfold rectangleToTriangle
  fun_prop

/-- The complete rectangle and triangle are homeomorphic, with the
specified boundary subdivision (BHPW l.597–620). -/
def rectangleTriangleHomeomorph : ↥patchRectangle ≃ₜ ↥patchTriangle :=
  letI : CompactSpace ↥patchRectangle :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let e : ↥patchRectangle ≃ ↥patchTriangle :=
    { toFun q := ⟨rectangleToTriangle q, rectangleToTriangle_mem q.property⟩
      invFun q := ⟨triangleToRectangle q, triangleToRectangle_mem q.property⟩
      left_inv q := Subtype.ext (triangleToRectangle_rectangleToTriangle q.property)
      right_inv q := Subtype.ext (rectangleToTriangle_triangleToRectangle q.property) }
  let hc : Continuous e := (continuous_rectangleToTriangle.comp continuous_subtypeVal).subtype_mk _
  e.toHomeomorphOfContinuousClosed hc hc.isClosedMap

/-- The inverse on either radial edge lies on the bottom of the
rectangle (BHPW l.597–620). -/
theorem triangleToRectangle_axes {q : ℝ × ℝ} (hq : q ∈ patchTriangle)
    (ha : q.1 = 0 ∨ q.2 = 0) : (triangleToRectangle q).2 = 0 := by
  grind [triangleToRectangle, patchTriangle]

/-- The bottom edge is exactly the two radial edges meeting at the
origin, with the original signed coordinate (BHPW l.597–620). -/
theorem rectangleToTriangle_zero (u : ℝ) :
    rectangleToTriangle (u, 0) = (max u 0, max (-u) 0) := by
  grind [rectangleToTriangle, Prod.ext_iff]

end ExoticS4.Movie.FoamSaddleModel
