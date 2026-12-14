/- Planar area and smooth coordinate orientation (F l.1189–1195, 1272–1275). -/
module

public import ExoticS4.Lib.Movie.SmoothCrossingCoordinates

/-!
# Oriented area under a planar differential

These formulas compare clockwise boundary tangents before and after the actual
smooth crossing coordinates. Area is taken in the fixed oriented pole plane.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti
open scoped ContDiff Manifold Topology

/-- The Jacobian determinant in the fixed oriented projection plane
(F l.1189–1195, 1272–1275). -/
def planarJacobian (f : (ℝ × ℝ) → ℝ × ℝ) (u : ℝ × ℝ) : ℝ :=
  crossingDet (fderiv ℝ f u (1, 0)) (fderiv ℝ f u (0, 1))

/-- A linear map is the sum of its two columns (F l.1189–1195). -/
theorem planar_linear_columns (A : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) (v : ℝ × ℝ) :
    A v = v.1 • A (1, 0) + v.2 • A (0, 1) := by
  simpa only [map_add, map_smul] using
    congrArg A (show v = v.1 • (1, 0) + v.2 • (0, 1) by ext <;> simp)

/-- A linear map multiplies oriented area by its column determinant
(F l.1189–1195, 1272–1275). -/
theorem crossingDet_map (A : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) (v w : ℝ × ℝ) :
    crossingDet (A v) (A w) =
      crossingDet (A (1, 0)) (A (0, 1)) * crossingDet v w :=
  (congrArg₂ crossingDet (planar_linear_columns A v) (planar_linear_columns A w)).trans
    (by dsimp [crossingDet]; ring)

/-- An invertible planar linear map has nonzero oriented determinant
(F l.1189–1195, 1272–1275). -/
theorem crossingDet_columns_ne_zero (A : (ℝ × ℝ) →L[ℝ] ℝ × ℝ)
    (hA : Surjective A) : crossingDet (A (1, 0)) (A (0, 1)) ≠ 0 :=
  fun hz =>
    (hA (1, 0)).elim fun v hv => (hA (0, 1)).elim fun w hw =>
      one_ne_zero (show (1 : ℝ) = 0 from
        (by simpa only [hv, hw, crossingDet, mul_one, zero_mul, sub_zero]
          using (crossingDet_map A v w).trans (mul_eq_zero_of_left hz _)))

/-- A smooth local diffeomorphism has nonzero planar Jacobian
(F l.1189–1195, 1272–1275). -/
theorem planarJacobian_ne_zero_of_localDiffeomorph
    {f : (ℝ × ℝ) → ℝ × ℝ} {u : ℝ × ℝ}
    (h : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f u) :
    planarJacobian f u ≠ 0 :=
  crossingDet_columns_ne_zero _ (fun y =>
    ((h.mfderivToContinuousLinearEquiv (by simp)).surjective
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f u)).symm y)).elim fun v hv =>
        ⟨NormedSpace.fromTangentSpace u v, by
          simpa only [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
            ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using
            congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f u))
              (show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f u v =
                (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f u)).symm y from hv)⟩)

/-- The Jacobian of a smooth planar map varies continuously
(F l.1189–1195, 1272–1275). -/
theorem continuous_planarJacobian {f : (ℝ × ℝ) → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (planarJacobian f) :=
  let h := hf.continuous_fderiv (by simp)
  ((h.clm_apply continuous_const).fst.mul (h.clm_apply continuous_const).snd).sub
    ((h.clm_apply continuous_const).snd.mul (h.clm_apply continuous_const).fst)

/-- The orientation of a smooth coordinate map is constant on a square
on which it is a local diffeomorphism, including its boundary. The
product of the Jacobians at any two such points is positive
(F l.1189–1195, 1272–1275). -/
theorem planarJacobian_mul_pos_on_square {f : (ℝ × ℝ) → ℝ × ℝ}
    (hf : ContDiff ℝ ∞ f) (a : ℝ × ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hl : ∀ u ∈ Metric.closedBall a δ,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f u)
    {u : ℝ × ℝ} (hu : u ∈ Metric.closedBall a δ) :
    0 < planarJacobian f u * planarJacobian f a :=
  have ha := Metric.mem_closedBall_self hδ
  (convex_closedBall a δ).isPreconnected.lt_of_ne
    ((continuous_planarJacobian hf).mul continuous_const).continuousOn
    (fun v hv => mul_ne_zero (planarJacobian_ne_zero_of_localDiffeomorph (hl v hv))
      (planarJacobian_ne_zero_of_localDiffeomorph (hl a ha)))
    ⟨a, ha, mul_self_pos.mpr (planarJacobian_ne_zero_of_localDiffeomorph (hl a ha))⟩ hu

end ExoticS4.Movie.SmoothSphericalCrossings
