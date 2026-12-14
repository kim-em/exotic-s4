/- Oriented normal coordinates at physical attachments (F l.1189–1195, 1272–1275). -/
module

public import ExoticS4.Lib.Movie.SmoothExteriorNormalExtension
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Transverse directions in the actual normal coordinates

The inverse of the actual planar normal displacement distinguishes left from
right by oriented area with the original positive blue tangent.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti Topology Filter
open scoped ContDiff Manifold

variable (L : FramedLink) (p : LinkPole L)

/-- Inverse normal coordinates near the original angular point
(F l.1189–1195, 1272–1275). -/
def planarNormalCoordinates (i : Fin (SphericalLinkCircles.count L)) (t : ℝ) :=
  (isLocalDiffeomorphAt_planarNormalRibbon_zero L p i t).localInverse

/-- The original point has zero normal coordinate and its original
angular parameter (F l.1189–1195, 1272–1275). -/
theorem planarNormalCoordinates_base (i : Fin (SphericalLinkCircles.count L)) (t : ℝ) :
    planarNormalCoordinates L p i t (angularProjection L p i t) = (t, (0 : ℝ)) :=
  (planarNormalRibbon_zero L p i t) ▸
    (isLocalDiffeomorphAt_planarNormalRibbon_zero L p i t).localInverse_left_inv
      (isLocalDiffeomorphAt_planarNormalRibbon_zero L p i t).localInverse_mem_target

/-- The actual local inverse is differentiable at the attachment
(F l.1189–1195, 1272–1275). -/
theorem differentiableAt_planarNormalCoordinates (i : Fin (SphericalLinkCircles.count L))
    (t : ℝ) : DifferentiableAt ℝ (planarNormalCoordinates L p i t)
      (angularProjection L p i t) :=
  (planarNormalRibbon_zero L p i t) ▸
    mdifferentiableAt_iff_differentiableAt.mp
      ((isLocalDiffeomorphAt_planarNormalRibbon_zero L p i t).mdifferentiableAt_localInverse
        (by simp))

/-- The differential of the actual displacement is the inverse of the
normal-coordinate differential (F l.1189–1195, 1272–1275). -/
theorem planarNormalCoordinates_fderiv_right (i : Fin (SphericalLinkCircles.count L))
    (t : ℝ) (w : ℝ × ℝ) :
    crossingTangentMap (deriv (angularProjection L p i) t) (angularNormal L p i t)
      (fderiv ℝ (planarNormalCoordinates L p i t) (angularProjection L p i t) w) = w :=
  have he : fderiv ℝ (planarNormalRibbon L p i ∘ planarNormalCoordinates L p i t)
      (angularProjection L p i t) = fderiv ℝ id (angularProjection L p i t) :=
    (planarNormalRibbon_zero L p i t) ▸
      (isLocalDiffeomorphAt_planarNormalRibbon_zero L p i t).localInverse_eventuallyEq_right
        |>.fderiv_eq
  by simpa only [fderiv_comp _ ((contDiff_planarNormalRibbon L p i).differentiable (by simp) _)
      (differentiableAt_planarNormalCoordinates L p i t),
    planarNormalCoordinates_base, (hasFDerivAt_planarNormalRibbon_zero L p i t).fderiv,
    ContinuousLinearMap.comp_apply, fderiv_id, ContinuousLinearMap.id_apply]
    using congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ × ℝ => A w) he

/-- The signed normal coordinate of a transverse vector is computed
by its area with the actual positive tangent
(F l.1189–1195, 1272–1275). -/
theorem crossingDet_planarNormalCoordinates (i : Fin (SphericalLinkCircles.count L))
    (t : ℝ) (w : ℝ × ℝ) :
    crossingDet (deriv (angularProjection L p i) t) w =
      (fderiv ℝ (planarNormalCoordinates L p i t) (angularProjection L p i t) w).2 *
        crossingDet (deriv (angularProjection L p i) t) (angularNormal L p i t) :=
  (congrArg (crossingDet (deriv (angularProjection L p i) t))
    (planarNormalCoordinates_fderiv_right L p i t w)).symm.trans
      (crossingDet_tangentMap_right _ _ _)

/-- Positive oriented transversality gives a strictly positive derivative
of the actual normal coordinate (F l.1189–1195, 1272–1275). -/
theorem planarNormalCoordinates_snd_pos (i : Fin (SphericalLinkCircles.count L))
    (t : ℝ) {w : ℝ × ℝ} (hw : 0 < crossingDet (deriv (angularProjection L p i) t) w) :
    0 < (fderiv ℝ (planarNormalCoordinates L p i t) (angularProjection L p i t) w).2 :=
  pos_of_mul_pos_left ((crossingDet_planarNormalCoordinates L p i t w) ▸ hw)
    (crossingDet_angularNormal_pos L p i t).le

/-- A positive transverse derivative enters the positive side for all
sufficiently small positive times (F l.1189–1195, 1272–1275). -/
theorem exists_positive_of_hasDerivAt_zero {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d 0) (hz : f 0 = 0) (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h ∈ Ioo 0 ε, 0 < f h :=
  (Metric.mem_nhdsWithin_iff.mp (hf.tendsto_slope (Ioi_mem_nhds hd))).elim fun ε hε =>
    ⟨ε, hε.1, fun h hh =>
      have hs : 0 < h⁻¹ * f h := by
        simpa only [mem_preimage, mem_Ioi, slope_def_module, sub_zero, hz, smul_eq_mul] using
          hε.2 ⟨by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh.1]
            using hh.2, hh.1.ne'⟩
      pos_of_mul_pos_right hs (inv_nonneg.mpr hh.1.le)⟩

/-- Identifying a source point identifies its positive angular motion,
independently of the angular lift used to write it
(F l.1189–1195, 1272–1275). -/
theorem hasDerivAt_projected_source_motion (x : Parameter L)
    {i : Fin (SphericalLinkCircles.count L)} {t : ℝ} (hx : x = ⟨i, Circle.exp t⟩) :
    HasDerivAt (fun s => projectedPoint L p ⟨x.1, x.2 * Circle.exp s⟩)
      (deriv (angularProjection L p i) t) 0 :=
  have heq : (fun s => projectedPoint L p ⟨x.1, x.2 * Circle.exp s⟩) =
      (fun s => angularProjection L p i (t + s)) :=
    funext fun s => by simp only [hx, angularProjection, Circle.exp_add]
  heq.symm ▸ HasDerivAt.comp_const_add t 0 (by simpa only [add_zero] using
    ((contDiff_angularProjection L p i).differentiable (by simp) t).hasDerivAt)

end ExoticS4.Movie.SmoothSphericalCrossings
