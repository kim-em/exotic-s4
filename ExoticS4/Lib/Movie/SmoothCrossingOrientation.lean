/- Orientation of the actual crossing coordinates (F l.1189–1195, 1272–1275). -/
module

public import ExoticS4.Lib.Movie.PlanarJacobian
public import ExoticS4.Lib.Movie.SmoothProjectionSquares

/-!
# Physical orientation of a crossing square

The two positive blue sheet parameters need not give positive planar coordinates.
The physical crossing determinant determines their orientation on the entire
selected square. Reflection of the second coordinate corrects a negative sign.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti
open scoped ContDiff Manifold Topology

variable {L : FramedLink} {p : LinkPole L}

/-- The crossing parametrization remains a local diffeomorphism everywhere
in the selected inverse-coordinate range (F l.1189–1195, 1272–1275). -/
theorem isLocalDiffeomorphAt_crossingParametrization_of_mem (c : Crossing L p)
    {u : ℝ × ℝ} (hu : u ∈ (crossingCoordinates c).target) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (crossingParametrization c) u :=
  isLocalDiffeomorphAt_of_eqOn (Φ := (crossingCoordinates c).symm) hu
    (fun _v hv => Eq.symm (
      ((isLocalDiffeomorphAt_crossingParametrization c).localInverse_right_inv
        ((crossingCoordinates c).symm.map_source hv)).symm.trans
          (congrArg (crossingParametrization c) ((crossingCoordinates c).right_inv hv))))

/-- The coordinate Jacobian at the crossing is its physical oriented
crossing determinant, with the positive over tangent first
(F l.1189–1195, 1272–1275). -/
theorem planarJacobian_crossing_base (c : Crossing L p) :
    planarJacobian (crossingParametrization c) (crossingParameter c) =
      physicalCrossingDet c := by
  simp [planarJacobian, (hasFDerivAt_crossingParametrization c).fderiv,
    crossingTangentMap, physicalCrossingDet]

/-- Every point of the actual square has the same orientation sign as
the actual crossing, including on its boundary (F l.1189–1195, 1272–1275). -/
theorem planarJacobian_crossing_mul_pos (c : Crossing L p) {δ : ℝ} (hδ : 0 ≤ δ)
    (ht : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target)
    {u : ℝ × ℝ} (hu : u ∈ Metric.closedBall (crossingParameter c) δ) :
    0 < planarJacobian (crossingParametrization c) u * physicalCrossingDet c := by
  simpa only [planarJacobian_crossing_base] using
    planarJacobian_mul_pos_on_square (contDiff_crossingParametrization c) _ hδ
      (fun _ hv => isLocalDiffeomorphAt_crossingParametrization_of_mem c (ht hv)) hu

/-- Reflection of the parameter plane across its horizontal line through
`a`; this fixes the over branch (F l.1189–1195, 1272–1275). -/
def horizontalReflection (a u : ℝ × ℝ) : ℝ × ℝ := (u.1, 2 * a.2 - u.2)

/-- Horizontal reflection preserves the selected coordinate square
(F l.1189–1195, 1272–1275). -/
theorem horizontalReflection_mem_closedBall (a : ℝ × ℝ) {δ : ℝ} {u : ℝ × ℝ}
    (hu : u ∈ Metric.closedBall a δ) :
    horizontalReflection a u ∈ Metric.closedBall a δ := by
  simpa only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq,
    horizontalReflection, show 2 * a.2 - u.2 - a.2 = -(u.2 - a.2) by ring,
    abs_neg] using hu

/-- The derivative of horizontal reflection reverses the second coordinate
(F l.1189–1195, 1272–1275). -/
def horizontalReflectionLinear : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The reflection is smooth with the indicated constant derivative
(F l.1189–1195, 1272–1275). -/
theorem hasFDerivAt_horizontalReflection (a u : ℝ × ℝ) :
    HasFDerivAt (horizontalReflection a) horizontalReflectionLinear u :=
  (hasFDerivAt_fst).prodMk ((hasFDerivAt_snd).const_sub (2 * a.2))

/-- Precomposing with horizontal reflection negates the actual Jacobian
at the reflected parameter (F l.1189–1195, 1272–1275). -/
theorem planarJacobian_comp_horizontalReflection {f : (ℝ × ℝ) → ℝ × ℝ}
    (hf : ContDiff ℝ ∞ f) (a u : ℝ × ℝ) :
    planarJacobian (f ∘ horizontalReflection a) u =
      -planarJacobian f (horizontalReflection a u) := by
  simp only [planarJacobian, crossingDet,
    fderiv_comp u (hf.differentiable (by simp) _)
      (hasFDerivAt_horizontalReflection a u).differentiableAt,
    (hasFDerivAt_horizontalReflection a u).fderiv, horizontalReflectionLinear,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', neg_apply, ContinuousLinearMap.coe_snd', neg_zero, neg_sub]
  rw [show ((0, -1) : ℝ × ℝ) = -(0, 1) by simp, map_neg]
  simp [sub_eq_add_neg, add_comm]

/-- Reflect the second coordinate exactly when the physical crossing
coordinates reverse the oriented plane. Physical points and both sheets
are retained (F l.1189–1195, 1272–1275). -/
def orientedCrossingParametrization (c : Crossing L p) (u : ℝ × ℝ) : ℝ × ℝ :=
  if 0 < physicalCrossingDet c then crossingParametrization c u
  else crossingParametrization c (horizontalReflection (crossingParameter c) u)

/-- The corrected physical coordinates have strictly positive Jacobian
on the entire existing crossing square. No shrinking or orientation
hypothesis is added (F l.1189–1195, 1272–1275). -/
theorem planarJacobian_orientedCrossing_pos (c : Crossing L p) {δ : ℝ} (hδ : 0 ≤ δ)
    (ht : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target)
    {u : ℝ × ℝ} (hu : u ∈ Metric.closedBall (crossingParameter c) δ) :
    0 < planarJacobian (orientedCrossingParametrization c) u :=
  Classical.byCases
    (fun h : 0 < physicalCrossingDet c =>
      have he : orientedCrossingParametrization c = crossingParametrization c :=
        funext fun _ => by simp [orientedCrossingParametrization, h]
      he.symm ▸ pos_of_mul_pos_left (planarJacobian_crossing_mul_pos c hδ ht hu) h.le)
    (fun h : ¬0 < physicalCrossingDet c =>
      have he : orientedCrossingParametrization c =
          crossingParametrization c ∘ horizontalReflection (crossingParameter c) :=
        funext fun _ => by simp [orientedCrossingParametrization, h]
      he.symm ▸ (planarJacobian_comp_horizontalReflection
        (contDiff_crossingParametrization c) _ u).symm ▸
          neg_pos.mpr (neg_of_mul_pos_left
            (planarJacobian_crossing_mul_pos c hδ ht (horizontalReflection_mem_closedBall _ hu))
            (le_of_not_gt h)))

/-- The corrected coordinates are smooth on the whole parameter plane
(F l.1189–1195, 1272–1275). -/
theorem contDiff_orientedCrossingParametrization (c : Crossing L p) :
    ContDiff ℝ ∞ (orientedCrossingParametrization c) :=
  Classical.byCases
    (fun h : 0 < physicalCrossingDet c =>
      (show orientedCrossingParametrization c = crossingParametrization c from
        funext fun _ => by simp [orientedCrossingParametrization, h]).symm ▸
          contDiff_crossingParametrization c)
    (fun h : ¬0 < physicalCrossingDet c =>
      (show orientedCrossingParametrization c =
          crossingParametrization c ∘ horizontalReflection (crossingParameter c) from
        funext fun _ => by simp [orientedCrossingParametrization, h]).symm ▸
          (contDiff_crossingParametrization c).comp
            (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)))

/-- Horizontal reflection is an involution, retaining the same physical
parameter square (F l.1189–1195, 1272–1275). -/
theorem horizontalReflection_involutive (a : ℝ × ℝ) :
    Involutive (horizontalReflection a) :=
  fun u => Prod.ext rfl (show 2 * a.2 - (2 * a.2 - u.2) = u.2 by ring)

/-- The orientation correction permutes the whole existing square
(F l.1189–1195, 1272–1275). -/
theorem horizontalReflection_image_closedBall (a : ℝ × ℝ) (δ : ℝ) :
    horizontalReflection a '' Metric.closedBall a δ = Metric.closedBall a δ :=
  Subset.antisymm
    (fun _ ⟨_u, hu, he⟩ => he ▸ horizontalReflection_mem_closedBall a hu)
    (fun _u hu => ⟨horizontalReflection a _u, horizontalReflection_mem_closedBall a hu,
      horizontalReflection_involutive a _u⟩)

/-- Correcting the orientation leaves the entire actual crossing square
unchanged (F l.1189–1195, 1272–1275). -/
theorem orientedCrossingParametrization_image_closedBall (c : Crossing L p) (δ : ℝ) :
    orientedCrossingParametrization c '' Metric.closedBall (crossingParameter c) δ =
      crossingParametrization c '' Metric.closedBall (crossingParameter c) δ :=
  Classical.byCases
    (fun h : 0 < physicalCrossingDet c =>
      congrArg (fun f : (ℝ × ℝ) → ℝ × ℝ => f '' Metric.closedBall (crossingParameter c) δ)
        (show orientedCrossingParametrization c = crossingParametrization c from
          funext fun _ => by simp [orientedCrossingParametrization, h]))
    (fun h : ¬0 < physicalCrossingDet c =>
      (congrArg (fun f : (ℝ × ℝ) → ℝ × ℝ => f '' Metric.closedBall (crossingParameter c) δ)
        (show orientedCrossingParametrization c =
            crossingParametrization c ∘ horizontalReflection (crossingParameter c) from
          funext fun _ => by simp [orientedCrossingParametrization, h])).trans
            ((image_comp _ _ _).trans (congrArg (image (crossingParametrization c))
              (horizontalReflection_image_closedBall (crossingParameter c) δ))))

/-- Horizontal reflection also preserves the square boundary
(F l.1189–1195, 1272–1275). -/
theorem horizontalReflection_mem_sphere (a : ℝ × ℝ) {δ : ℝ} {u : ℝ × ℝ}
    (hu : u ∈ Metric.sphere a δ) :
    horizontalReflection a u ∈ Metric.sphere a δ := by
  simpa only [Metric.mem_sphere, Prod.dist_eq, Real.dist_eq,
    horizontalReflection, show 2 * a.2 - u.2 - a.2 = -(u.2 - a.2) by ring,
    abs_neg] using hu

/-- The reflection permutes the whole square boundary
(F l.1189–1195, 1272–1275). -/
theorem horizontalReflection_image_sphere (a : ℝ × ℝ) (δ : ℝ) :
    horizontalReflection a '' Metric.sphere a δ = Metric.sphere a δ :=
  Subset.antisymm
    (fun _ ⟨_u, hu, he⟩ => he ▸ horizontalReflection_mem_sphere a hu)
    (fun _u hu => ⟨horizontalReflection a _u, horizontalReflection_mem_sphere a hu,
      horizontalReflection_involutive a _u⟩)

/-- The corrected boundary is the boundary of the same actual square
(F l.1189–1195, 1272–1275). -/
theorem orientedCrossingParametrization_image_sphere (c : Crossing L p) (δ : ℝ) :
    orientedCrossingParametrization c '' Metric.sphere (crossingParameter c) δ =
      crossingParametrization c '' Metric.sphere (crossingParameter c) δ :=
  Classical.byCases
    (fun h : 0 < physicalCrossingDet c =>
      congrArg (fun f : (ℝ × ℝ) → ℝ × ℝ => f '' Metric.sphere (crossingParameter c) δ)
        (show orientedCrossingParametrization c = crossingParametrization c from
          funext fun _ => by simp [orientedCrossingParametrization, h]))
    (fun h : ¬0 < physicalCrossingDet c =>
      (congrArg (fun f : (ℝ × ℝ) → ℝ × ℝ => f '' Metric.sphere (crossingParameter c) δ)
        (show orientedCrossingParametrization c =
            crossingParametrization c ∘ horizontalReflection (crossingParameter c) from
          funext fun _ => by simp [orientedCrossingParametrization, h])).trans
            ((image_comp _ _ _).trans (congrArg (image (crossingParametrization c))
              (horizontalReflection_image_sphere (crossingParameter c) δ))))

end ExoticS4.Movie.SmoothSphericalCrossings
