/-
Change of basing for the node fiber of paper X, Section 2.3.
-/
module

public import ExoticS4.Paper.Manifold.ArtinLoops
public import TauCeti.Topology.Homotopy.Path

/-!
# Moving the node fiber toward the corner chart

Paper X l.740–743 uses the same based regular fiber `x₇` in the node and corner relations.
The explicit `loopX7` is based at the top of the `y` meridian. We move its inner point to
`1 + i/64`, which lies in the fiber-coordinate range of the corner chart. This is a change
of basing inside the region fixed by the full twist, with both tails above the punctures.
The remaining base-circle and small-meridian comparisons are separate obligations.
-/

@[expose] public section

namespace ExoticS4.KnotBar

open Set Topology
open scoped unitInterval

/-- The inner fiber point used near the corner: at `α = i/8`, `β = -i`, the attaching map
has fiber coordinate `1 + α² β = 1 + i/64` (X l.513–516). -/
noncomputable def cornerFiberPoint : ℂ := 1 + Complex.I / 64

/-- The straight tail from the stationary basepoint to the corner fiber point. -/
noncomputable def cornerFiberTail : Path fiberBase cornerFiberPoint :=
  Path.segment fiberBase cornerFiberPoint

/-- The inner connector from the corner fiber point to the existing `y` marking. -/
noncomputable def cornerToY : Path cornerFiberPoint (meridianTop 3) :=
  Path.segment cornerFiberPoint (meridianTop 3)

theorem cornerFiberPoint_im_pos : 0 < cornerFiberPoint.im := by
  norm_num [cornerFiberPoint]

theorem cornerFiberPoint_notMem : cornerFiberPoint ∉ punctures :=
  notMem_punctures_of_im_pos cornerFiberPoint_im_pos

theorem fullTwist_cornerFiberPoint : fullTwist 1 cornerFiberPoint = cornerFiberPoint := by
  exact fullTwist_of_inner 1 (.inl rfl)
    (by norm_num [cornerFiberPoint, Complex.normSq_apply])

theorem cornerFiberTail_im_pos (t : I) : 0 < (cornerFiberTail t).im := by
  rw [cornerFiberTail, segment_im]
  norm_num [fiberBase, cornerFiberPoint]
  linarith [t.property.2]

theorem cornerToY_im_pos (t : I) : 0 < (cornerToY t).im := by
  rw [cornerToY, segment_im]
  norm_num [cornerFiberPoint, meridianTop]
  nlinarith [t.property.1, t.property.2, mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)]

theorem cornerToY_inner (t : I) :
    Complex.normSq (cornerToY t - 2) ≤ (3 / 2 : ℝ) ^ 2 := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.re_ofNat, Complex.im_ofNat, sub_zero, cornerToY, segment_re, segment_im]
  norm_num [cornerFiberPoint, meridianTop]
  nlinarith [t.property.1, t.property.2, mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)]

/-- Fiber inclusion respects concatenation, including paths with different endpoints. -/
theorem fibA_trans {f g h : ℂ} (u : Path f g) (v : Path g h)
    (hu : ∀ t, u t ∉ punctures) (hv : ∀ t, v t ∉ punctures) {w : ℂ} (hw : w ∈ baseA) :
    fibA (u.trans v) (path_trans_mem (S := puncturesᶜ) u v hu hv) hw =
      (fibA u hu hw).trans (fibA v hv hw) := by
  ext t
  change ptA (u.trans v t, w) = ((fibA u hu hw).trans (fibA v hv hw)) t
  simp only [Path.trans_apply]
  split_ifs <;> rfl

/-- Changing the tail along an intertwining path preserves a based loop. -/
theorem basedLoop_of_transport {X : Type*} [TopologicalSpace X] {a b c : X}
    (u : Path a b) (v : Path a c) (δ : Path b c) (l : Path b b) (m : Path c c)
    (htail : v.Homotopic (u.trans δ))
    (htransport : (δ.trans m).Homotopic (l.trans δ)) :
    (basedLoop v m).Homotopic (basedLoop u l) := by
  rw [← Path.Homotopic.Quotient.eq] at htail htransport ⊢
  simp only [basedLoop, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at *
  apply Path.Homotopic.Quotient.trans_right_cancel (e := .mk v)
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]
  rw [htail, quotient_symm_trans_cancel]
  simpa only [Path.Homotopic.Quotient.trans_assoc] using
    congrArg (fun q ↦ (Path.Homotopic.Quotient.mk u).trans q) htransport

theorem cornerFiberTail_notMem (t : I) : cornerFiberTail t ∉ punctures :=
  notMem_punctures_of_im_pos (cornerFiberTail_im_pos t)

theorem cornerToY_notMem (t : I) : cornerToY t ∉ punctures :=
  notMem_punctures_of_im_pos (cornerToY_im_pos t)

/-- The regular fiber with its new inner point and its explicit straight tail. -/
noncomputable def cornerNodeLoop : Path bundleBase bundleBase :=
  nodeLoop cornerFiberTail cornerFiberTail_notMem cornerFiberPoint_notMem
    fullTwist_cornerFiberPoint

/-- The two basing tails are homotopic through the open upper half-plane. -/
theorem cornerNode_tail_homotopic :
    (fibA (meridianTail 3) (meridianTail_notMem 3) wUL_mem).Homotopic
      ((fibA cornerFiberTail cornerFiberTail_notMem wUL_mem).trans
        (fibA cornerToY cornerToY_notMem wUL_mem)) := by
  rw [← fibA_trans]
  exact fibA_homotopic_of_starConvex
    ((convex_halfSpace_im_gt 0).starConvex (x := Complex.I) (by simp))
    (fun _ hf ↦ notMem_punctures_of_im_pos hf)
    (meridianTail 3) (cornerFiberTail.trans cornerToY) (meridianTail_im_pos 3)
    (path_trans_mem (S := {f : ℂ | 0 < f.im}) _ _ cornerFiberTail_im_pos cornerToY_im_pos)
    wUL_mem

/-- The node fibers intertwine along the connector, which the full twist fixes pointwise. -/
theorem cornerToY_node_transport :
    ((fibA cornerToY cornerToY_notMem wUL_mem).trans
      (loopCAt meridianTopY_notMem fullTwist_meridianTopY)).Homotopic
    ((loopCAt cornerFiberPoint_notMem fullTwist_cornerFiberPoint).trans
      (fibA cornerToY cornerToY_notMem wUL_mem)) := by
  exact loopCAt_comm cornerToY cornerToY_notMem
    (fun t ↦ fullTwist_of_inner 1 (.inl rfl) (cornerToY_inner t))

/-- The marked regular fiber `x₇` may be based at the corner fiber point, with the explicit
straight tail; this step assumes no enclosing-word or corner relation (X l.740–743). -/
theorem loopX7_homotopic_cornerNode : loopX7.Homotopic cornerNodeLoop := by
  simpa only [loopX7, cornerNodeLoop, nodeLoop, bundleBase] using
    basedLoop_of_transport (fibA cornerFiberTail cornerFiberTail_notMem wUL_mem)
      (fibA (meridianTail 3) (meridianTail_notMem 3) wUL_mem)
      (fibA cornerToY cornerToY_notMem wUL_mem)
      (loopCAt cornerFiberPoint_notMem fullTwist_cornerFiberPoint)
      (loopCAt meridianTopY_notMem fullTwist_meridianTopY)
      cornerNode_tail_homotopic cornerToY_node_transport

/-- The chosen inner point is exactly the fiber coordinate of an explicit point of the
corner attaching chart (X l.513–516). -/
theorem fillInv_corner_reference :
    fillInv (Complex.I / 8, -Complex.I) = (cornerFiberPoint, 1 + Complex.I / 8) := by
  norm_num [fillInv, cornerFiberPoint, Complex.ext_iff, pow_two,
    Complex.mul_re, Complex.mul_im]

theorem corner_reference_mem_fillSet : (Complex.I / 8, -Complex.I) ∈ fillSet := by
  norm_num [fillSet, norm_div]

/-- The change of basing remains valid in the filled manifold. -/
theorem loopX7_homotopic_cornerNode_inO :
    (loopX7.map bundleInclusion.continuous).Homotopic
      (cornerNodeLoop.map bundleInclusion.continuous) := by
  exact loopX7_homotopic_cornerNode.map bundleInclusion

/-- Equality of the two globally based regular-fiber classes after filling (X l.740–743).
This does not yet identify the new representative with a coordinate circle of the filling. -/
theorem loopX7_cornerNode_class_inO :
    pathClass (loopX7.map bundleInclusion.continuous) =
      pathClass (cornerNodeLoop.map bundleInclusion.continuous) := by
  exact pathClass_eq loopX7_homotopic_cornerNode_inO

end ExoticS4.KnotBar
