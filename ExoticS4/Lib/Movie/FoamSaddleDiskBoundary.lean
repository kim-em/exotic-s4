module

public import ExoticS4.Lib.Movie.FoamSaddleDiskIdentification

/-!
# The complete boundary of the saddle disk

The global disk coordinates take precisely the two chronological ends
and the four vertical side intervals to the boundary of the planar disk.
Thus the whole rounded boundary is one cycle, rather than independent
circles assigned to the two ends (BHPW l.458–487, 597–627).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Movie.FoamSaddleModel

open ExoticS4.Gl2.Blanchet Set Function Topology

/-- The three remaining rectangle edges form exactly the outer edge
of the triangle (BHPW l.597–620). -/
theorem rectangleToTriangle_boundary {q : ℝ × ℝ} (hq : q ∈ patchRectangle) :
    (rectangleToTriangle q).1 + (rectangleToTriangle q).2 = 1 ↔
      q.1 = 1 ∨ q.1 = -1 ∨ q.2 = 1 := by
  grind [rectangleToTriangle, patchRectangle]

/-- The vertical sides are exactly the extreme difference parameters,
with no extra side component (BHPW l.597–620). -/
theorem patchDifference_side_iff {u n : Bool} {z : DiskPlane × ℝ}
    (hz : z ∈ patch u n) :
    patchDifference u n z.1 ^ 2 = 1 ↔ ‖z.1‖ = 1 := by
  constructor
  · intro he
    have hr := patchRadiusChange_norm hz.1.1 u n
    have hn : ‖z.1‖ ≤ 1 := by simpa [webDisk] using hz.1.2.1
    have hs := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (patch_coefficient_nonneg u hz.2.1)) (cutoff_nonneg (‖z.1‖ ^ 2))
    dsimp [patchRadiusChange] at hr
    nlinarith [norm_nonneg z.1]
  · intro hn
    exact (patchRadiusChange_norm hz.1.1 u n).symm.trans (by
      simp only [hn, one_pow, patchRadiusChange,
        cutoff_outer (by norm_num : (1 / 2 : ℝ) ≤ 1), mul_zero, sub_zero])

/-- The top rectangle edge is exactly the appropriate chronological
end of the saddle (BHPW l.597–620). -/
theorem patchCoordinates_end_iff {u n : Bool} {z : DiskPlane × ℝ}
    (hz : z ∈ patch u n) :
    (patchCoordinates u n z).2 = 1 ↔ z.2 = 0 ∨ z.2 = 1 := by
  have ht := hz.2.1
  cases u <;> simp only [patchCoordinates, endSign, Bool.false_eq_true, ↓reduceIte] at ht ⊢
  all_goals grind

/-- Signing a triangle retains its radial boundary function
(BHPW l.597–620). -/
theorem signedPoint_abs (u n : Bool) {q : ℝ × ℝ} (hq : q ∈ patchTriangle) :
    |(signedPoint u n q).1| + |(signedPoint u n q).2| = q.1 + q.2 := by
  cases u <;> cases n <;>
    simp [signedPoint, branchSign, endSign, abs_of_nonneg hq.1, abs_of_nonneg hq.2.1]

/-- The disk homeomorphism sends exactly the complete chronological
and vertical boundary to the boundary of the planar disk
(BHPW l.458–487, 597–627). -/
theorem saddleFlatten_boundary_iff (z : SaddleSource) :
    |(saddleFlatten z).1| + |(saddleFlatten z).2| = 1 ↔
      z.val.2 = 0 ∨ z.val.2 = 1 ∨ ‖z.val.1‖ = 1 := by
  obtain ⟨u, n, hz⟩ := exists_patch_of_mem z.property
  rw [saddleFlatten_eq (i := (u, n)) hz]
  change |(signedPoint u n (rectangleToTriangle (patchCoordinates u n z.val))).1| +
    |(signedPoint u n (rectangleToTriangle (patchCoordinates u n z.val))).2| = 1 ↔ _
  rw [signedPoint_abs u n (rectangleToTriangle_mem (patchCoordinates_mem hz)),
    rectangleToTriangle_boundary (patchCoordinates_mem hz)]
  have hs : (patchCoordinates u n z.val).1 = 1 ∨
      (patchCoordinates u n z.val).1 = -1 ↔ ‖z.val.1‖ = 1 :=
    sq_eq_one_iff.symm.trans (patchDifference_side_iff hz)
  grind [patchCoordinates_end_iff hz]

end ExoticS4.Movie.FoamSaddleModel
