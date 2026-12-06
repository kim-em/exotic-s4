module

public import ExoticS4.Paper.Manifold.ProductBarCore
import all ExoticS4.Paper.Manifold.ProductBarCore
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Cutting the rounded core along the two coordinate meridians

For the positive side of X l.1477–1480, 1619–1620, cut the rounded handlebody
at each of the two strips where a circle coordinate has real part below
`-7/9`. Rotating both half-angle charts to be centered at `1` turns the
remaining solid into a round ball intersected with two coordinate slabs.
-/

public noncomputable section

open Set Metric Topology

namespace ExoticS4.KnotBar.ProductBar

/-- The portion left between the two thickened coordinate disks of the compact
rounded core (X l.1477–1480, 1619–1620). End faces are retained. -/
@[expose] def diskCut : Set Ambient :=
  {p | p ∈ roundedCore ∧ -(7 / 9 : ℝ) ≤ (p.1.1 : ℂ).re ∧ -(7 / 9 : ℝ) ≤ (p.1.2 : ℂ).re}

private abbrev E := EuclideanSpace ℝ (Fin 3)

private def slab (i : Fin 3) : Set E :=
  (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Icc (-(4 / 3 : ℝ)) (4 / 3)

private def clipped : Set E := closedBall 0 (Real.sqrt (7 / 2)) ∩ (slab 0 ∩ slab 1)

private theorem slab_closed (i : Fin 3) : IsClosed (slab i) :=
  isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

private theorem slab_convex (i : Fin 3) : Convex ℝ (slab i) :=
  (convex_Icc _ _).linear_preimage (EuclideanSpace.projₗ (𝕜 := ℝ) i)

private theorem slab_nhds (i : Fin 3) : slab i ∈ 𝓝 (0 : E) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.preimage_mem_nhds
    (Icc_mem_nhds (by norm_num) (by norm_num))

private theorem clipped_ball : Nonempty (clipped ≃ₜ closedBall (0 : E) 1) :=
  have hc : IsClosed clipped := isClosed_closedBall.inter ((slab_closed 0).inter (slab_closed 1))
  have hi : clipped ∈ 𝓝 (0 : E) := Filter.inter_mem (closedBall_mem_nhds _ (by positivity))
    (Filter.inter_mem (slab_nhds 0) (slab_nhds 1))
  have ⟨h, _, hb, _⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    ((convex_closedBall (0 : E) _).inter ((slab_convex 0).inter (slab_convex 1)))
    ⟨0, mem_interior_iff_mem_nhds.mpr hi⟩ (isBounded_closedBall.subset inter_subset_left)
  ⟨(h.image clipped).trans (Homeomorph.setCongr (by
    simpa only [hc.closure_eq] using (show h '' closure clipped = _ from hb)))⟩

private def rotated (u : Circle) (h : -(7 / 9 : ℝ) ≤ (u : ℂ).re) : oppositeCircle :=
  ⟨-u, fun he =>
    have h₁ := congrArg (fun v : Circle => (v : ℂ).re) he
    False.elim (by simp at h₁; linarith)⟩

private theorem cut_coord_sq (u : Circle) (h : -(7 / 9 : ℝ) ≤ (u : ℂ).re) :
    halfAngle (rotated u h) ^ 2 = 1 - (u : ℂ).re := by
  simpa [rotated, sub_eq_add_neg] using halfAngle_sq (rotated u h)

private def coordinates (q : diskCut) : E :=
  !₂[halfAngle (rotated q.val.1.1 q.property.2.1),
    halfAngle (rotated q.val.1.2 q.property.2.2), q.val.2]

private theorem slab_bound {x : ℝ} (h : x ^ 2 ≤ 16 / 9) :
    x ∈ Icc (-(4 / 3 : ℝ)) (4 / 3) :=
  abs_le_of_sq_le_sq' (by linarith : x ^ 2 ≤ (4 / 3 : ℝ) ^ 2) (by norm_num)

private theorem coordinates_mem (q : diskCut) : coordinates q ∈ clipped := by
  have hx := cut_coord_sq q.val.1.1 q.property.2.1
  have hy := cut_coord_sq q.val.1.2 q.property.2.2
  have hc : q.val.2 ^ 2 + 1 / 2 - (2 + (q.val.1.1 : ℂ).re + (q.val.1.2 : ℂ).re) ≤ 0 :=
    q.property.1
  have hn : ‖coordinates q‖ ^ 2 = _ := EuclideanSpace.real_norm_sq_eq (coordinates q)
  simp [Fin.sum_univ_three, coordinates] at hn
  exact ⟨mem_closedBall_zero_iff.mpr (Real.le_sqrt_of_sq_le (by unfold coordinates; linarith)),
    slab_bound (x := halfAngle _) (by rw [hx]; linarith [q.property.2.1]),
    slab_bound (x := halfAngle _) (by rw [hy]; linarith [q.property.2.2])⟩

private def axisPoint {x : ℝ} (h : x ∈ Icc (-(4 / 3 : ℝ)) (4 / 3)) : axis :=
  ⟨x, have hs : (4 / 3 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      ⟨(neg_lt_neg hs).trans_le h.1, h.2.trans_lt hs⟩⟩

private def unrotate (x : axis) : Circle := -(halfAngleHomeomorph.symm x).val

private theorem unrotate_re (x : axis) : ((unrotate x : Circle) : ℂ).re = 1 - x.val ^ 2 := by
  change -(x.val ^ 2 - 1) = _
  ring

private theorem unrotate_half (u : Circle) (h : -(7 / 9 : ℝ) ≤ (u : ℂ).re) :
    unrotate (halfAngleHomeomorph (rotated u h)) = u := by
  simp [unrotate, rotated]

private def inverseCoord (p : clipped) : Ambient :=
  ((unrotate (axisPoint (x := p.val 0) p.property.2.1),
    unrotate (axisPoint (x := p.val 1) p.property.2.2)), p.val 2)

private theorem unrotate_bound {x : ℝ} (h : x ∈ Icc (-(4 / 3 : ℝ)) (4 / 3)) :
    -(7 / 9 : ℝ) ≤ ((unrotate (axisPoint h) : Circle) : ℂ).re := by
  rw [unrotate_re]
  change -(7 / 9 : ℝ) ≤ 1 - x ^ 2
  nlinarith only [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h.1)]

private theorem inverseCoord_mem (p : clipped) : inverseCoord p ∈ diskCut := by
  have hn := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr
    (mem_closedBall_zero_iff.mp p.property.1)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Real.sq_sqrt (by norm_num)] at hn
  refine ⟨?_, unrotate_bound _, unrotate_bound _⟩
  change (p.val 2) ^ 2 + 1 / 2 - (2 + _ + _) ≤ 0
  simp only [inverseCoord, unrotate_re, axisPoint]
  linarith

private theorem half_unrotate (x : axis) (h : -(7 / 9 : ℝ) ≤ ((unrotate x : Circle) : ℂ).re) :
    halfAngle (rotated (unrotate x) h) = x.val :=
  have he : rotated (unrotate x) h = halfAngleHomeomorph.symm x := Subtype.ext (neg_neg _)
  (congrArg (fun u => (halfAngleHomeomorph u).val) he).trans
    (congrArg Subtype.val (halfAngleHomeomorph.apply_symm_apply x))

private def cutEquiv : diskCut ≃ clipped where
  toFun q := ⟨coordinates q, coordinates_mem q⟩
  invFun p := ⟨inverseCoord p, inverseCoord_mem p⟩
  left_inv q := Subtype.ext (Prod.ext (Prod.ext (unrotate_half _ _) (unrotate_half _ _)) rfl)
  right_inv p := by
    apply Subtype.ext
    ext i
    fin_cases i
    · exact half_unrotate _ _
    · exact half_unrotate _ _
    · rfl

private theorem continuous_half_coord (f : diskCut → Circle) (hf : Continuous f)
    (hb : ∀ q, -(7 / 9 : ℝ) ≤ (f q : ℂ).re) :
    Continuous (fun q => halfAngle (rotated (f q) (hb q))) :=
  continuous_subtypeVal.comp (halfAngleHomeomorph.continuous.comp (hf.neg.subtype_mk _))

/-- Removing the open thickenings of the coordinate meridians from the actual
rounded sublevel leaves a closed three-ball (X l.1477–1480, 1619–1620). -/
def diskCutHomeomorphBall : diskCut ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  have h₁ := continuous_half_coord (fun q => q.val.1.1) (by fun_prop) (fun q => q.property.2.1)
  have h₂ := continuous_half_coord (fun q => q.val.1.2) (by fun_prop) (fun q => q.property.2.2)
  have hco : Continuous coordinates := (PiLp.continuous_toLp _ _).comp
    (continuous_pi (fun i => by fin_cases i <;> first | exact h₁ | exact h₂ | exact
      (continuous_snd.comp continuous_subtypeVal)))
  haveI : CompactSpace diskCut := isCompact_iff_compactSpace.mp
    (isCompact_roundedCore.inter_right (IsClosed.inter
      (isClosed_le continuous_const
        (show Continuous (fun p : Ambient => (p.1.1 : ℂ).re) by fun_prop))
      (isClosed_le continuous_const
        (show Continuous (fun p : Ambient => (p.1.2 : ℂ).re) by fun_prop))))
  (Continuous.homeoOfEquivCompactToT2 (f := cutEquiv) (hco.subtype_mk _)).trans clipped_ball.some

end ExoticS4.KnotBar.ProductBar
