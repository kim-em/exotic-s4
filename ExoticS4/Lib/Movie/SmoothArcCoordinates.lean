/- Smooth neighborhoods of actual regular arcs (F l.1189–1195). -/
module

public import ExoticS4.Lib.Movie.SmoothLinkCheckerboard
public import ExoticS4.Lib.Movie.SmoothCrossingCoordinates

/-!
# Coordinates on the regular arcs of the actual projection

The angular tangent and its positive quarter-turn give local planar coordinates.
At a regular arc point, compactness of the full original source excludes every
other strand from a sufficiently small neighborhood. The entire projected link
in this neighborhood is exactly the horizontal coordinate axis.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function Filter TauCeti SmoothLinkProjectionGenericity
open scoped ContDiff Manifold Topology

variable (L : FramedLink) (p : LinkPole L)

/-- The positive quarter-turn of the original blue tangent in the actual
oriented projection plane (F l.1189–1195). -/
def arcNormal (x : Parameter L) : ℝ × ℝ :=
  (-(blueVelocity L p x).2, (blueVelocity L p x).1)

/-- The left normal used in the smooth arc coordinates is the same
complex normal used in the checkerboard jump (F l.1189–1195). -/
theorem complex_arcNormal (x : Parameter L) :
    Complex.equivRealProdCLM.symm (arcNormal L p x) = Complex.I * complexVelocity L p x := by
  apply Complex.ext <;> simp [arcNormal, complexVelocity, Complex.equivRealProdCLM_symm_apply]

/-- The oriented area of the blue tangent and its left normal is its
strictly positive squared Euclidean length (F l.1189–1195). -/
theorem crossingDet_arcNormal_pos (x : Parameter L) :
    0 < crossingDet (blueVelocity L p x) (arcNormal L p x) := by
  have hv := blueVelocity_ne_zero L p x
  change 0 < (blueVelocity L p x).1 * (blueVelocity L p x).1 -
    (blueVelocity L p x).2 * (-(blueVelocity L p x).2)
  by_contra h
  apply hv
  apply Prod.ext <;> dsimp <;> nlinarith [sq_nonneg (blueVelocity L p x).1,
    sq_nonneg (blueVelocity L p x).2]

/-- Angular parameter and signed normal distance at the actual arc point
(F l.1189–1195). -/
def arcParameter (x : Parameter L) : ℝ × ℝ := (Complex.arg x.2, 0)

/-- A planar map whose horizontal axis is the actual positively parametrized
arc. Positive normal distance is to its left (F l.1189–1195). -/
def arcParametrization (x : Parameter L) (u : ℝ × ℝ) : ℝ × ℝ :=
  projectedPoint L p ⟨x.1, Circle.exp u.1⟩ + u.2 • arcNormal L p x

/-- The actual arc parametrization is smooth before any algebraic diagram
has been selected (F l.1189–1195). -/
theorem contDiff_arcParametrization (x : Parameter L) :
    ContDiff ℝ ∞ (arcParametrization L p x) :=
  ((contMDiff_iff_contDiff.mp ((contMDiff_projectedPoint L p x.1).comp
    contMDiff_circleExp)).comp contDiff_fst).add (contDiff_snd.smul contDiff_const)

/-- The actual positive tangent and its left normal are the two derivative
columns of the arc parametrization (F l.1189–1195). -/
theorem hasFDerivAt_arcParametrization (x : Parameter L) :
    HasFDerivAt (arcParametrization L p x)
      (crossingTangentMap (blueVelocity L p x) (arcNormal L p x)) (arcParameter L x) := by
  have ho := ((contMDiff_iff_contDiff.mp
    ((contMDiff_projectedPoint L p x.1).comp contMDiff_circleExp)).differentiable
      (by simp) (arcParameter L x).1).hasDerivAt.hasFDerivAt.comp (arcParameter L x)
        (hasFDerivAt_fst (𝕜 := ℝ) (p := arcParameter L x))
  exact ho.add ((hasFDerivAt_snd (𝕜 := ℝ) (p := arcParameter L x)).smul_const (arcNormal L p x))

/-- The actual tangent and normal define a smooth planar coordinate system
by the inverse function theorem, without a supplied arc model
(F l.1189–1195). -/
theorem isLocalDiffeomorphAt_arcParametrization (x : Parameter L) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (arcParametrization L p x) (arcParameter L x) := by
  apply isLocalDiffeomorphAt_of_fderiv_eq
    (contDiff_arcParametrization L p x).contDiffOn isOpen_univ (mem_univ _) (by simp)
    (e := (LinearMap.linearEquivOfInjective
      (crossingTangentMap (blueVelocity L p x) (arcNormal L p x)).toLinearMap
      (injective_crossingTangentMap _ _ (crossingDet_arcNormal_pos L p x).ne')
      rfl).toContinuousLinearEquiv)
  exact (hasFDerivAt_arcParametrization L p x).fderiv.symm

/-- The inverse coordinates constructed from the actual tangent and normal
(F l.1189–1195). -/
def arcCoordinates (x : Parameter L) :
    PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) ∞ :=
  (isLocalDiffeomorphAt_arcParametrization L p x).localInverse

/-- The original angular lift and zero normal distance belong to the
inverse coordinate range (F l.1189–1195). -/
theorem arcParameter_mem_target (x : Parameter L) :
    arcParameter L x ∈ (arcCoordinates L p x).target :=
  (isLocalDiffeomorphAt_arcParametrization L p x).localInverse_mem_target

/-- The horizontal axis is the original arc, with its original positive
angular parameter (F l.1189–1195). -/
theorem arcParametrization_axis (x : Parameter L) (s : ℝ) :
    arcParametrization L p x (s, 0) = projectedPoint L p ⟨x.1, Circle.exp s⟩ := by
  simp only [arcParametrization, zero_smul, add_zero]

/-- The vertical coordinate line through the chosen source parameter is
exactly the normal line used in the checkerboard calculation
(F l.1189–1195). -/
theorem complex_arcParametrization_normal (x : Parameter L) (h : ℝ) :
    Complex.equivRealProdCLM.symm (arcParametrization L p x (Complex.arg x.2, h)) =
      complexPoint L p x + h • (Complex.I * complexVelocity L p x) := by
  simp only [arcParametrization, Circle.exp_arg, Sigma.eta, map_add, map_smul,
    complex_arcNormal, complexPoint]

/-- The coordinate center is the actual projected point
(F l.1189–1195). -/
theorem arcParametrization_base (x : Parameter L) :
    arcParametrization L p x (arcParameter L x) = projectedPoint L p x := by
  simp only [arcParameter, arcParametrization_axis, Circle.exp_arg, Sigma.eta]

/-- The smooth coordinate domain contains the actual arc point
(F l.1189–1195). -/
theorem arcPoint_mem_source (x : Parameter L) :
    projectedPoint L p x ∈ (arcCoordinates L p x).source := by
  simpa only [arcCoordinates, arcParametrization_base] using
    (isLocalDiffeomorphAt_arcParametrization L p x).localInverse_mem_source

/-- On the actual arc the inverse coordinates recover its original angular
parameter and zero normal distance (F l.1189–1195). -/
theorem arcCoordinates_axis (x : Parameter L) {s : ℝ}
    (hs : (s, 0) ∈ (arcCoordinates L p x).target) :
    arcCoordinates L p x (projectedPoint L p ⟨x.1, Circle.exp s⟩) = (s, 0) :=
  (congrArg (arcCoordinates L p x) (arcParametrization_axis L p x s).symm).trans
    ((isLocalDiffeomorphAt_arcParametrization L p x).localInverse_left_inv hs)

/-- Every horizontal-axis point in the smooth coordinate domain belongs
to the whole actual projected link (F l.1189–1195). -/
theorem mem_projected_range_of_arc_axis (x : Parameter L) {y : ℝ × ℝ}
    (hy : y ∈ (arcCoordinates L p x).source) (haxis : (arcCoordinates L p x y).2 = 0) :
    y ∈ range (projectedPoint L p) := by
  have he : arcParametrization L p x (arcCoordinates L p x y) = y :=
    (isLocalDiffeomorphAt_arcParametrization L p x).localInverse_right_inv hy
  exact ⟨⟨x.1, Circle.exp (arcCoordinates L p x y).1⟩,
    (arcParametrization_axis L p x _).symm.trans
      ((congrArg (arcParametrization L p x)
        (show ((arcCoordinates L p x y).1, 0) = arcCoordinates L p x y from
          Prod.ext rfl haxis.symm)).trans he)⟩

/-- At a regular arc point, any open neighborhood of its original source
contains the full preimage of a sufficiently small planar ball. Compactness
excludes every other strand and every other component (F l.1189–1195). -/
theorem exists_regular_ball_preimage_subset {x : Parameter L} (hx : IsRegularArcPoint L p x)
    {U : Set (Parameter L)} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ r : ℝ, 0 < r ∧
      (projectedPoint L p) ⁻¹' Metric.ball (projectedPoint L p x) r ⊆ U := by
  have he := (continuous_projectedPoint L p).isClosedMap.eventually_nhds_fiber
    (p := fun y => y ∈ U) (projectedPoint L p x)
  have hnear := he fun y hy => hU.mem_nhds
    ((hx y (congrArg Complex.equivRealProdCLM.symm hy)).symm ▸ hxU)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  exact ⟨r, hr, fun y hy => hball hy y rfl⟩

/-- Every regular arc point has a positive planar ball on which the entire
actual projected link is precisely the horizontal coordinate axis. The
inverse chart retains the original angular parameter and orientation
(F l.1189–1195). -/
theorem exists_ball_arc_axis {x : Parameter L} (hx : IsRegularArcPoint L p x) :
    ∃ r : ℝ, 0 < r ∧
      Metric.ball (projectedPoint L p x) r ⊆ (arcCoordinates L p x).source ∧
      ∀ y ∈ Metric.ball (projectedPoint L p x) r,
        y ∈ range (projectedPoint L p) ↔ (arcCoordinates L p x y).2 = 0 := by
  let A : Set ℝ := {s | (s, 0) ∈ (arcCoordinates L p x).target}
  have hA : IsOpen A := (arcCoordinates L p x).open_target.preimage
    (continuous_id.prodMk continuous_const)
  obtain ⟨r, hr, hcover⟩ := exists_regular_ball_preimage_subset L p hx
    ((isOpenMap_componentParameter x.1) A hA)
    ⟨Complex.arg x.2, arcParameter_mem_target L p x,
      by simp only [componentParameter, Circle.exp_arg, Sigma.eta]⟩
  have haxis (z : Parameter L)
      (hz : projectedPoint L p z ∈ Metric.ball (projectedPoint L p x) r) :
      (arcCoordinates L p x (projectedPoint L p z)).2 = 0 :=
    (hcover hz).elim fun s hs => hs.2 ▸
      congrArg Prod.snd (arcCoordinates_axis L p x hs.1)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp
    ((arcCoordinates L p x).open_source.mem_nhds (arcPoint_mem_source L p x))
  exact ⟨min r ε, lt_min hr hε,
    (Metric.ball_subset_ball (min_le_right _ _)).trans hεsub, fun y hy =>
      ⟨fun ⟨z, hz⟩ => hz ▸ haxis z
        (hz.symm ▸ Metric.ball_subset_ball (min_le_left _ _) hy),
        mem_projected_range_of_arc_axis L p x
          (hεsub (Metric.ball_subset_ball (min_le_right _ _) hy))⟩⟩

/-- A positive ball in an actual one-arc or two-branch coordinate
neighborhood. This predicate records the full projected trace and the
original physical crossing, without a supplied diagram
(F l.1189–1195). -/
def IsProjectionNeighborhood (x : Parameter L) (r : ℝ) : Prop :=
  0 < r ∧
    ((IsRegularArcPoint L p x ∧
      Metric.ball (projectedPoint L p x) r ⊆ (arcCoordinates L p x).source ∧
      ∀ y ∈ Metric.ball (projectedPoint L p x) r,
        y ∈ range (projectedPoint L p) ↔ (arcCoordinates L p x y).2 = 0) ∨
    ∃ c : Crossing L p, projectedPoint L p x = projectedPoint L p (overSheet c) ∧
      Metric.ball (projectedPoint L p x) r ⊆ (crossingCoordinates c).source ∧
      ∀ y ∈ Metric.ball (projectedPoint L p x) r,
        y ∈ range (projectedPoint L p) ↔
          (crossingCoordinates c y).1 = (crossingParameter c).1 ∨
            (crossingCoordinates c y).2 = (crossingParameter c).2)

/-- Every point of the original projected link has an actual smooth
coordinate neighborhood, with exactly one regular arc or the two branches
of its physical crossing (F l.1189–1195). -/
theorem exists_projectionNeighborhood (x : Parameter L) :
    ∃ r : ℝ, IsProjectionNeighborhood L p x r := by
  rcases regular_or_crossing L p x with hx | ⟨c, hc⟩
  · obtain ⟨r, hr, hsrc, haxis⟩ := exists_ball_arc_axis L p hx
    exact ⟨r, hr, Or.inl ⟨hx, hsrc, haxis⟩⟩
  · have hcenter : projectedPoint L p x = projectedPoint L p (overSheet c) :=
      hc.elim (fun he => congrArg (projectedPoint L p) he)
        (fun he => (congrArg (projectedPoint L p) he).trans (projected_over_eq_under c).symm)
    obtain ⟨r, hr, hsrc, haxes⟩ := exists_ball_crossing_axes c
    exact ⟨r, hr, Or.inr ⟨c, hcenter, hcenter.symm ▸ hsrc, hcenter.symm ▸ haxes⟩⟩

/-- The full actual regular projection has a finite cover by the proved
one-arc and physical-crossing coordinate neighborhoods. The source labels,
blue parameters and full projected trace are retained in every selected
neighborhood (F l.1189–1195). This is a cover, not yet a planar decomposition
with cyclic endpoint orders. -/
theorem exists_finite_projection_cover :
    ∃ (s : Finset (Parameter L)) (r : Parameter L → ℝ),
      (∀ x ∈ s, IsProjectionNeighborhood L p x (r x)) ∧
      ∀ x : Parameter L, ∃ y ∈ s,
        projectedPoint L p x ∈ Metric.ball (projectedPoint L p y) (r y) := by
  choose r hr using exists_projectionNeighborhood L p
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun y : Parameter L => (projectedPoint L p) ⁻¹'
      Metric.ball (projectedPoint L p y) (r y))
    (fun _ => Metric.isOpen_ball.preimage (continuous_projectedPoint L p))
    (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr x).1⟩)
  exact ⟨s, r, fun x _ => hr x, fun x =>
    let ⟨y, hy⟩ := mem_iUnion.mp (hs (mem_univ x))
    let ⟨hys, hxy⟩ := mem_iUnion.mp hy
    ⟨y, hys, hxy⟩⟩

end ExoticS4.Movie.SmoothSphericalCrossings
