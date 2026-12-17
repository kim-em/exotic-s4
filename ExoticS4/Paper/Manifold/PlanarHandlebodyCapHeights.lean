import ExoticS4.Paper.Manifold.PlanarHandlebodyWalls

/-! # Heights of boundary arcs in the direct C7 construction

The explicit rounded solid used for X 1489–1496 has circular walls
between heights -1 and 1. Above an interior point of the planar region,
the upper and lower boundary points lie strictly beyond those heights.
Thus a horizontal planar arc at height `1-δ` does not lie in its boundary.
-/

open TauCeti Set Topology
open scoped Manifold ContDiff unitInterval
noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

/-- An interior planar point has caps strictly beyond height one
(X 1489–1496). -/
theorem one_lt_height_of_planar_pos {g : ℕ} (z : Region g) (hz : 0 < planar g z.val) :
    1 < height g z := by
  exact lt_of_le_of_ne (one_le_height g z)
    (fun h => hz.ne' ((height_eq_one_iff g z).mp h.symm))

/-- Between the two wall junction heights, only planar boundary points
lie on the intrinsic solid boundary (X 1489–1496). -/
theorem central_mem_boundary_iff {g : ℕ} (x : Solid g)
    (ht : x.val.2 ∈ Icc (-1 : ℝ) 1) :
    x ∈ (𝓡∂ 3).boundary (Solid g) ↔ planar g x.val.1 = 0 := by
  simpa only [equation, expNegInvGlue.zero_of_nonpos
    (show x.val.2 ^ 2 - 1 ≤ 0 from by nlinarith [ht.1, ht.2]),
    zero_sub, neg_eq_zero] using mem_boundary_iff g x

/-- A horizontal segment over an interior planar point at a central
height cannot be used as a boundary arc (X 1489–1496). -/
theorem not_mem_boundary_of_planar_pos {g : ℕ} (x : Solid g)
    (ht : x.val.2 ∈ Icc (-1 : ℝ) 1) (hz : 0 < planar g x.val.1) :
    x ∉ (𝓡∂ 3).boundary (Solid g) := by
  exact fun hx => hz.ne' ((central_mem_boundary_iff x ht).mp hx)

end ExoticS4.KnotBar.PlanarHandlebody
