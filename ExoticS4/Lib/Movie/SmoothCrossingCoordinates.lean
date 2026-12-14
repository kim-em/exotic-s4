/- Smooth coordinates on actual transverse crossing branches (F l.582–586). -/
module

public import ExoticS4.Lib.Movie.SmoothCrossingBranches

/-!
# Smooth crossing coordinates

Adding the two parametrized branches and subtracting their common crossing point
maps the two coordinate axes through `crossingParameter` to the actual branches.
Transversality makes this map a local diffeomorphism. This is a geometric local
normal form, independently
of any chosen algebraic crossing leaf or movie map.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti SmoothLinkProjectionGenericity
open scoped ContDiff Manifold Topology

/-- The two projected blue tangents give the derivative of the local
crossing parametrization (F l.582–586, 1272–1283). -/
def crossingTangentMap (v w : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w

/-- Recover the first tangent coefficient by taking area against the
second tangent (F l.582–586). -/
theorem crossingDet_tangentMap_left (v w a : ℝ × ℝ) :
    crossingDet (crossingTangentMap v w a) w = a.1 * crossingDet v w := by
  simp [crossingDet, crossingTangentMap]
  ring

/-- Recover the second tangent coefficient by taking area against the
first tangent (F l.582–586). -/
theorem crossingDet_tangentMap_right (v w a : ℝ × ℝ) :
    crossingDet v (crossingTangentMap v w a) = a.2 * crossingDet v w := by
  simp [crossingDet, crossingTangentMap]
  ring

/-- Independent physical crossing tangents give an injective derivative
(F l.582–586). -/
theorem injective_crossingTangentMap (v w : ℝ × ℝ) (hdet : crossingDet v w ≠ 0) :
    Injective (crossingTangentMap v w) :=
  fun a b h => Prod.ext
    (mul_right_cancel₀ hdet ((crossingDet_tangentMap_left v w a).symm.trans
      ((congrArg (fun q => crossingDet q w) h).trans (crossingDet_tangentMap_left v w b))))
    (mul_right_cancel₀ hdet ((crossingDet_tangentMap_right v w a).symm.trans
      ((congrArg (crossingDet v) h).trans (crossingDet_tangentMap_right v w b))))

/-- The absolute positive angular parameters of the two physical sheets
(F l.582–586, 1272–1283). -/
def crossingParameter {L : FramedLink} {p : LinkPole L} (c : Crossing L p) : ℝ × ℝ :=
  (Complex.arg (overSheet c).2, Complex.arg (underSheet c).2)

/-- A planar map taking the two coordinate lines through the crossing
parameter to the actual two branches (F l.582–586). -/
def crossingParametrization {L : FramedLink} {p : LinkPole L} (c : Crossing L p)
    (u : ℝ × ℝ) : ℝ × ℝ :=
  projectedPoint L p ⟨(overSheet c).1, Circle.exp u.1⟩ +
    projectedPoint L p ⟨(underSheet c).1, Circle.exp u.2⟩ -
      projectedPoint L p (overSheet c)

/-- The crossing parametrization is jointly smooth, independently of any
algebraic diagram (F l.582–586). -/
theorem contDiff_crossingParametrization {L : FramedLink} {p : LinkPole L}
    (c : Crossing L p) : ContDiff ℝ ∞ (crossingParametrization c) :=
  (((contMDiff_iff_contDiff.mp ((contMDiff_projectedPoint L p (overSheet c).1).comp
    contMDiff_circleExp)).comp contDiff_fst).add
    ((contMDiff_iff_contDiff.mp ((contMDiff_projectedPoint L p (underSheet c).1).comp
      contMDiff_circleExp)).comp contDiff_snd)).sub contDiff_const

/-- The two original positive angular velocities are the columns of the
actual crossing derivative (F l.582–586, 1272–1283). -/
theorem hasFDerivAt_crossingParametrization {L : FramedLink} {p : LinkPole L}
    (c : Crossing L p) : HasFDerivAt (crossingParametrization c)
      (crossingTangentMap (blueVelocity L p (overSheet c))
        (blueVelocity L p (underSheet c))) (crossingParameter c) := by
  have ho := ((contMDiff_iff_contDiff.mp
    ((contMDiff_projectedPoint L p (overSheet c).1).comp contMDiff_circleExp)).differentiable
      (by simp) (crossingParameter c).1).hasDerivAt.hasFDerivAt.comp (crossingParameter c)
        (hasFDerivAt_fst (𝕜 := ℝ) (p := crossingParameter c))
  have hu := ((contMDiff_iff_contDiff.mp
    ((contMDiff_projectedPoint L p (underSheet c).1).comp contMDiff_circleExp)).differentiable
      (by simp) (crossingParameter c).2).hasDerivAt.hasFDerivAt.comp (crossingParameter c)
        (hasFDerivAt_snd (𝕜 := ℝ) (p := crossingParameter c))
  exact (ho.add hu).sub_const (projectedPoint L p (overSheet c))

/-- Each actual crossing has a smooth planar coordinate neighborhood, with
its two branch tangents as the derivative columns. This is proved by the
inverse function theorem, not supplied as a new geometric input
(F l.582–586, 1272–1283). -/
theorem isLocalDiffeomorphAt_crossingParametrization {L : FramedLink} {p : LinkPole L}
    (c : Crossing L p) : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (crossingParametrization c) (crossingParameter c) := by
  apply isLocalDiffeomorphAt_of_fderiv_eq
    (contDiff_crossingParametrization c).contDiffOn isOpen_univ (mem_univ _) (by simp)
    (e := (LinearMap.linearEquivOfInjective
      (crossingTangentMap (blueVelocity L p (overSheet c))
        (blueVelocity L p (underSheet c))).toLinearMap
      (injective_crossingTangentMap _ _ (physicalCrossingDet_ne_zero c))
      rfl).toContinuousLinearEquiv)
  exact (hasFDerivAt_crossingParametrization c).fderiv.symm

/-- The horizontal coordinate line is the actual over branch with its
original positive angular parameter (F l.582–586, 1272–1283). -/
theorem crossingParametrization_over {L : FramedLink} {p : LinkPole L}
    (c : Crossing L p) (s : ℝ) :
    crossingParametrization c (s, (crossingParameter c).2) =
      projectedPoint L p ⟨(overSheet c).1, Circle.exp s⟩ := by
  simp [crossingParametrization, crossingParameter, Circle.exp_arg,
    ← projected_over_eq_under c]

/-- The vertical coordinate line is the actual under branch with its
original positive angular parameter (F l.582–586, 1272–1283). -/
theorem crossingParametrization_under {L : FramedLink} {p : LinkPole L}
    (c : Crossing L p) (t : ℝ) :
    crossingParametrization c ((crossingParameter c).1, t) =
      projectedPoint L p ⟨(underSheet c).1, Circle.exp t⟩ := by
  simp [crossingParametrization, crossingParameter, Circle.exp_arg]

/-- A smooth inverse coordinate map at this actual physical crossing,
obtained from its proved local diffeomorphism (F l.582–586). -/
def crossingCoordinates {L : FramedLink} {p : LinkPole L} (c : Crossing L p) :
    PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) ∞ :=
  (isLocalDiffeomorphAt_crossingParametrization c).localInverse

/-- The inverse coordinate range contains the two actual crossing
parameters (F l.582–586). -/
theorem crossingParameter_mem_target {L : FramedLink} {p : LinkPole L}
    (c : Crossing L p) : crossingParameter c ∈ (crossingCoordinates c).target :=
  (isLocalDiffeomorphAt_crossingParametrization c).localInverse_mem_target

/-- The inverse coordinate map puts the actual over branch on the
horizontal axis, retaining its positive parameter (F l.582–586, 1272–1283). -/
theorem crossingCoordinates_over {L : FramedLink} {p : LinkPole L}
    (c : Crossing L p) {s : ℝ}
    (hs : (s, (crossingParameter c).2) ∈ (crossingCoordinates c).target) :
    crossingCoordinates c (projectedPoint L p ⟨(overSheet c).1, Circle.exp s⟩) =
      (s, (crossingParameter c).2) :=
  (congrArg (crossingCoordinates c) (crossingParametrization_over c s).symm).trans
    ((isLocalDiffeomorphAt_crossingParametrization c).localInverse_left_inv hs)

/-- The inverse coordinate map puts the actual under branch on the
vertical axis, retaining its positive parameter (F l.582–586, 1272–1283). -/
theorem crossingCoordinates_under {L : FramedLink} {p : LinkPole L}
    (c : Crossing L p) {t : ℝ}
    (ht : ((crossingParameter c).1, t) ∈ (crossingCoordinates c).target) :
    crossingCoordinates c (projectedPoint L p ⟨(underSheet c).1, Circle.exp t⟩) =
      ((crossingParameter c).1, t) :=
  (congrArg (crossingCoordinates c) (crossingParametrization_under c t).symm).trans
    ((isLocalDiffeomorphAt_crossingParametrization c).localInverse_left_inv ht)

/-- The two-branch formula takes the crossing parameters to the actual
physical crossing point (F l.582–586). -/
theorem crossingParametrization_base {L : FramedLink} {p : LinkPole L}
    (c : Crossing L p) : crossingParametrization c (crossingParameter c) =
      projectedPoint L p (overSheet c) := by
  simp [crossingParametrization, crossingParameter, Circle.exp_arg,
    ← projected_over_eq_under c]

/-- The smooth coordinate domain contains the actual physical crossing
point (F l.582–586). -/
theorem crossingPoint_mem_source {L : FramedLink} {p : LinkPole L}
    (c : Crossing L p) : projectedPoint L p (overSheet c) ∈ (crossingCoordinates c).source := by
  simpa only [crossingCoordinates, crossingParametrization_base] using
    (isLocalDiffeomorphAt_crossingParametrization c).localInverse_mem_source

/-- In the smooth coordinate domain, every point on either coordinate
axis belongs to the actual projected link (F l.582–586). -/
theorem mem_projected_range_of_crossing_axis {L : FramedLink} {p : LinkPole L}
    (c : Crossing L p) {y : ℝ × ℝ} (hy : y ∈ (crossingCoordinates c).source)
    (haxis : (crossingCoordinates c y).1 = (crossingParameter c).1 ∨
      (crossingCoordinates c y).2 = (crossingParameter c).2) :
    y ∈ range (projectedPoint L p) := by
  have he : crossingParametrization c (crossingCoordinates c y) = y :=
    (isLocalDiffeomorphAt_crossingParametrization c).localInverse_right_inv hy
  rcases haxis with h | h
  · exact ⟨⟨(underSheet c).1, Circle.exp (crossingCoordinates c y).2⟩,
      (crossingParametrization_under c (crossingCoordinates c y).2).symm.trans
        ((congrArg (crossingParametrization c)
          (show ((crossingParameter c).1, (crossingCoordinates c y).2) =
            crossingCoordinates c y from Prod.ext h.symm rfl)).trans he)⟩
  · exact ⟨⟨(overSheet c).1, Circle.exp (crossingCoordinates c y).1⟩,
      (crossingParametrization_over c (crossingCoordinates c y).1).symm.trans
        ((congrArg (crossingParametrization c)
          (show ((crossingCoordinates c y).1, (crossingParameter c).2) =
            crossingCoordinates c y from Prod.ext rfl h.symm)).trans he)⟩

/-- A positive ball about the actual crossing lies in the smooth coordinate
domain, and its entire projected link is exactly the two coordinate axes
through `crossingParameter`.
In particular no unselected strand enters the local crossing model
(F l.582–586, 1272–1283). -/
theorem exists_ball_crossing_axes {L : FramedLink} {p : LinkPole L}
    (c : Crossing L p) : ∃ r : ℝ, 0 < r ∧
      Metric.ball (projectedPoint L p (overSheet c)) r ⊆ (crossingCoordinates c).source ∧
      ∀ y ∈ Metric.ball (projectedPoint L p (overSheet c)) r,
        y ∈ range (projectedPoint L p) ↔
          (crossingCoordinates c y).1 = (crossingParameter c).1 ∨
            (crossingCoordinates c y).2 = (crossingParameter c).2 := by
  let A : Set ℝ := {s | (s, (crossingParameter c).2) ∈ (crossingCoordinates c).target}
  let B : Set ℝ := {t | ((crossingParameter c).1, t) ∈ (crossingCoordinates c).target}
  have hA : IsOpen A := (crossingCoordinates c).open_target.preimage
    (continuous_id.prodMk continuous_const)
  have hB : IsOpen B := (crossingCoordinates c).open_target.preimage
    (continuous_const.prodMk continuous_id)
  obtain ⟨r, hr, hcover⟩ := exists_ball_preimage_subset c
    ((isOpenMap_componentParameter (overSheet c).1) A hA)
    ((isOpenMap_componentParameter (underSheet c).1) B hB)
    ⟨(crossingParameter c).1, crossingParameter_mem_target c,
      by simp [componentParameter, crossingParameter, Circle.exp_arg]⟩
    ⟨(crossingParameter c).2, crossingParameter_mem_target c,
      by simp [componentParameter, crossingParameter, Circle.exp_arg]⟩
  have haxes (x : Parameter L)
      (hx : projectedPoint L p x ∈ Metric.ball (projectedPoint L p (overSheet c)) r) :
      (crossingCoordinates c (projectedPoint L p x)).1 = (crossingParameter c).1 ∨
        (crossingCoordinates c (projectedPoint L p x)).2 = (crossingParameter c).2 :=
    (hcover hx).elim
      (fun ⟨s, hs, heq⟩ => heq ▸ Or.inr
        (congrArg (a₂ := (s, (crossingParameter c).2)) Prod.snd (crossingCoordinates_over c hs)))
      (fun ⟨t, ht, heq⟩ => heq ▸ Or.inl
        (congrArg (a₂ := ((crossingParameter c).1, t)) Prod.fst (crossingCoordinates_under c ht)))
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp
    ((crossingCoordinates c).open_source.mem_nhds (crossingPoint_mem_source c))
  exact ⟨min r ε, lt_min hr hε,
    (Metric.ball_subset_ball (min_le_right _ _)).trans hεsub, fun y hy =>
      ⟨fun ⟨x, hx⟩ => hx ▸ haxes x
        (hx.symm ▸ Metric.ball_subset_ball (min_le_left _ _) hy),
        mem_projected_range_of_crossing_axis c
          (hεsub (Metric.ball_subset_ball (min_le_right _ _) hy))⟩⟩

/-- All physical crossings simultaneously admit pairwise disjoint closed
neighborhoods with smooth coordinates in which the entire actual projected
link is exactly the two axes. The two branch equations above retain the
original blue orientation and physical over/under assignment
(F l.582–586, 1272–1283). -/
theorem exists_disjoint_crossing_models (L : FramedLink) (p : LinkPole L) :
    ∃ r : Crossing L p → ℝ,
      (∀ c, 0 < r c ∧
        Metric.closedBall (projectedPoint L p (overSheet c)) (r c) ⊆
          (crossingCoordinates c).source ∧
        ∀ y ∈ Metric.closedBall (projectedPoint L p (overSheet c)) (r c),
          y ∈ range (projectedPoint L p) ↔
            (crossingCoordinates c y).1 = (crossingParameter c).1 ∨
              (crossingCoordinates c y).2 = (crossingParameter c).2) ∧
      Pairwise (fun c d => Disjoint
        (Metric.closedBall (projectedPoint L p (overSheet c)) (r c))
        (Metric.closedBall (projectedPoint L p (overSheet d)) (r d))) := by
  obtain ⟨a, ha, hd⟩ := exists_disjoint_closed_crossing_neighborhoods L p
  choose b hb hsrc haxes using (fun c : Crossing L p => exists_ball_crossing_axes c)
  have hlt (c : Crossing L p) : min (a c) (b c) / 2 < min (a c) (b c) :=
    half_lt_self (lt_min (ha c).1 (hb c))
  exact ⟨fun c => min (a c) (b c) / 2, fun c =>
    ⟨half_pos (lt_min (ha c).1 (hb c)),
      (Metric.closedBall_subset_ball ((hlt c).trans_le (min_le_right _ _))).trans (hsrc c),
      fun y hy => haxes c y
        (Metric.closedBall_subset_ball ((hlt c).trans_le (min_le_right _ _)) hy)⟩,
    fun c d hcd => (hd hcd).mono
      (Metric.closedBall_subset_closedBall ((hlt c).le.trans (min_le_left _ _)))
      (Metric.closedBall_subset_closedBall ((hlt d).le.trans (min_le_left _ _)))⟩

end ExoticS4.Movie.SmoothSphericalCrossings
