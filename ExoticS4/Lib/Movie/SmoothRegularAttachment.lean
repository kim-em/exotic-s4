/- Regular-square colours at actual exterior attachments (F l.1189–1195, 1272–1275). -/
module

public import ExoticS4.Lib.Movie.SmoothArcSectorColors
public import ExoticS4.Lib.Movie.SmoothExteriorAttachment

/-!
# Attachment compatibility at the regular two-port squares

The regular coordinate square retains the original positive blue angular
parameter. Its upper sector is the left side at both physical ports.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti Topology
open scoped ContDiff Manifold

variable {L : FramedLink} {p : LinkPole L}

/-- The two original coordinate ports of a regular square
(F l.1189–1195, 1272–1275). -/
def arcSquarePort (x : Parameter L) (δ : ℝ) (right : Bool) : ℝ × ℝ :=
  (Complex.arg x.2 + if right then δ else -δ, 0)

/-- These are precisely the right and left ports of the original
coordinate square (F l.1189–1195, 1272–1275). -/
theorem arcSquarePort_eq_squarePort (x : Parameter L) (δ : ℝ) (right : Bool) :
    arcSquarePort x δ right = squarePort (arcParameter L x) δ (if right then 0 else 2) := by
  cases right <;> simp [arcSquarePort, squarePort, arcParameter, sub_eq_add_neg]

/-- An explicit curve from either regular port into the upper sector
(F l.1189–1195, 1272–1275). -/
def arcSquareLeftCurve (x : Parameter L) (δ : ℝ) (right : Bool) (h : ℝ) : ℝ × ℝ :=
  ((arcSquarePort x δ right).1 + if right then -h else h, h)

/-- The curve starts at the same original physical port
(F l.1189–1195, 1272–1275). -/
theorem arcSquareLeftCurve_zero (x : Parameter L) (δ : ℝ) (right : Bool) :
    arcSquareLeftCurve x δ right 0 = arcSquarePort x δ right := by
  simp [arcSquareLeftCurve, arcSquarePort]

/-- The upper-sector curve has the indicated transverse derivative
(F l.1189–1195, 1272–1275). -/
theorem hasDerivAt_arcSquareLeftCurve (x : Parameter L) (δ : ℝ) (right : Bool) :
    HasDerivAt (arcSquareLeftCurve x δ right) ((if right then (-1 : ℝ) else 1), 1) 0 :=
  Bool.rec
    (show HasDerivAt (fun h : ℝ => ((arcSquarePort x δ false).1 + h, h)) (1, 1) 0 from
      ((hasDerivAt_id (0 : ℝ)).const_add (arcSquarePort x δ false).1).prodMk (hasDerivAt_id 0))
    (show HasDerivAt (fun h : ℝ => ((arcSquarePort x δ true).1 + -h, h)) (-1, 1) 0 from
      by simpa only [Pi.neg_def, id_eq] using
        ((hasDerivAt_id (0 : ℝ)).neg.const_add (arcSquarePort x δ true).1).prodMk
          (hasDerivAt_id 0)) right

/-- All positive sufficiently small parameters lie in the same actual
upper sector (F l.1189–1195, 1272–1275). -/
theorem arcSquareLeftCurve_mem (x : Parameter L) {δ h : ℝ} (right : Bool)
    (hh : h ∈ Ioo 0 δ) : arcSquareLeftCurve x δ right h ∈ arcSquareSector x δ true := by
  cases right <;> simp [arcSquareLeftCurve, arcSquarePort, arcSquareSector] <;> grind

/-- The original positive velocity at a regular port is the first
column of the actual square differential, independently of angular lift
(F l.1189–1195, 1272–1275). -/
theorem angularVelocity_arcSquarePort (x : Parameter L) (δ : ℝ) (right : Bool)
    {i : Fin (SphericalLinkCircles.count L)} {t : ℝ}
    (hx : (⟨x.1, Circle.exp (arcSquarePort x δ right).1⟩ : Parameter L) = ⟨i, Circle.exp t⟩) :
    deriv (angularProjection L p i) t =
      fderiv ℝ (arcParametrization L p x) (arcSquarePort x δ right) (1, 0) :=
  let u := arcSquarePort x δ right
  have heq : (fun s => arcParametrization L p x (u.1 + s, 0)) =
      (fun s => projectedPoint L p ⟨x.1, Circle.exp u.1 * Circle.exp s⟩) :=
    funext fun s => by simp only [arcParametrization_axis, Circle.exp_add]
  have hblue : HasDerivAt (fun s => arcParametrization L p x (u.1 + s, 0))
      (deriv (angularProjection L p i) t) 0 :=
    heq.symm ▸ hasDerivAt_projected_source_motion L p ⟨x.1, Circle.exp u.1⟩ hx
  have hcoord : HasDerivAt (fun s => arcParametrization L p x (u.1 + s, 0))
      (fderiv ℝ (arcParametrization L p x) u (1, 0)) 0 := by
    simpa only [Function.comp_def, add_zero, u, arcSquarePort] using
      (((contDiff_arcParametrization L p x).differentiable (by simp) (u.1 + 0, 0)).hasFDerivAt
        |>.comp_hasDerivAt (f := fun s : ℝ => (u.1 + s, 0)) 0
          (((hasDerivAt_id (0 : ℝ)).const_add u.1).prodMk (hasDerivAt_const 0 (0 : ℝ))))
  hblue.unique hcoord

variable {K : projectionVertices L p → Set (ℝ × ℝ)}
    {hK : ∀ v, IsVertexSquare L p v (K v)}
    {hdisj : Pairwise (fun v w => Disjoint (K v) (K w))}

namespace ExteriorArc

variable (a : ExteriorArc (K := K) (hK := hK) (hdisj := hdisj))

/-- The regular port retains the same actual source as the exterior
attachment (F l.1189–1195, 1272–1275). -/
theorem arcSquareSource_eq_of_attachment {t : ℝ}
    (ht : t ∈ Icc a.interval.lower a.interval.upper) (x : Parameter L) (δ : ℝ) (right : Bool)
    (hport : angularProjection L p a.component t =
      arcParametrization L p x (arcSquarePort x δ right)) :
    (⟨x.1, Circle.exp (arcSquarePort x δ right).1⟩ : Parameter L) =
      ⟨a.component, Circle.exp t⟩ :=
  isRegularArcPoint_of_projected_notMem_vertices L p (a.notMem_vertices ht) _
    (congrArg Complex.equivRealProdCLM.symm
      ((arcParametrization_axis L p x (arcSquarePort x δ right).1).symm.trans hport.symm))

/-- At either actual regular-square attachment, the whole-exterior left
colour is the actual upper-sector colour in the original blue
coordinates (F l.1189–1195, 1272–1275). -/
theorem leftParity_eq_arcSquareSectorParity {t : ℝ}
    (ht : t ∈ Icc a.interval.lower a.interval.upper) (x : Parameter L)
    {δ : ℝ} (hδ : 0 < δ)
    (htarget : Metric.closedBall (arcParameter L x) δ ⊆ (arcCoordinates L p x).target)
    (htrace : ∀ u ∈ Metric.closedBall (arcParameter L x) δ,
      arcParametrization L p x u ∈ range (projectedPoint L p) ↔ u.2 = 0)
    (right : Bool)
    (hport : angularProjection L p a.component t =
      arcParametrization L p x (arcSquarePort x δ right)) :
    a.leftParity = arcSquareSectorParity x hδ htrace true :=
  let u₀ := arcSquarePort x δ right
  let γ := fun h => arcParametrization L p x (arcSquareLeftCurve x δ right h)
  let w := fderiv ℝ (arcParametrization L p x) u₀ ((if right then (-1 : ℝ) else 1), 1)
  have hγ : HasDerivAt γ w 0 := by
    simpa only [Function.comp_def, arcSquareLeftCurve_zero] using
      (((contDiff_arcParametrization L p x).differentiable (by simp)
        (arcSquareLeftCurve x δ right 0)).hasFDerivAt.comp_hasDerivAt 0
          (hasDerivAt_arcSquareLeftCurve x δ right))
  have hγzero : γ 0 = angularProjection L p a.component t :=
    (congrArg (arcParametrization L p x) (arcSquareLeftCurve_zero x δ right)).trans hport.symm
  have hv := angularVelocity_arcSquarePort x δ right
    (a.arcSquareSource_eq_of_attachment ht x δ right hport)
  have hw : 0 < crossingDet (deriv (angularProjection L p a.component) t) w :=
    have heq : crossingDet (deriv (angularProjection L p a.component) t) w =
        planarJacobian (arcParametrization L p x) u₀ :=
      (congrArg₂ crossingDet hv rfl).trans
        ((crossingDet_map (fderiv ℝ (arcParametrization L p x) u₀)
          (1, 0) ((if right then (-1 : ℝ) else 1), 1)).trans (by
            simp only [crossingDet, zero_mul, sub_zero, mul_one, planarJacobian]))
    heq.symm ▸ planarJacobian_arc_pos x hδ.le htarget
      (Metric.sphere_subset_closedBall
        (((square_boundary_axes (arcParameter L x) hδ u₀).mpr
          ⟨if right then 0 else 2, (arcSquarePort_eq_squarePort x δ right).symm⟩).1))
  (a.exists_leftParity_of_transverse_curve ht hγ hγzero hw).elim fun ε hε =>
    let h := min ε δ / 2
    have hh : 0 < h ∧ h < ε ∧ h < δ :=
      ⟨half_pos (lt_min hε.1 hδ),
        (half_lt_self (lt_min hε.1 hδ)).trans_le (min_le_left _ _),
        (half_lt_self (lt_min hε.1 hδ)).trans_le (min_le_right _ _)⟩
    (hε.2 h ⟨hh.1, hh.2.1⟩).elim fun y hy =>
      let v : arcSquareSector x δ true :=
        ⟨arcSquareLeftCurve x δ right h, arcSquareLeftCurve_mem x right ⟨hh.1, hh.2.2⟩⟩
      have hpoint : arcSquareSectorMap x δ htrace true v = y :=
        Subtype.ext ((congrArg Complex.equivRealProdCLM.symm hy.1).symm.trans
          (Complex.equivRealProdCLM.symm_apply_apply y.val))
      hy.2.symm.trans ((congrArg (regionParity L p) hpoint).symm.trans
        (regionParity_arcSquareSectorMap x hδ htrace true v))

/-- At either regular port, the exterior right colour agrees with the
actual lower-sector colour. Both jumps use the same original blue
orientation (F l.1189–1195, 1272–1275). -/
theorem rightParity_eq_arcSquareSectorParity {t : ℝ}
    (ht : t ∈ Icc a.interval.lower a.interval.upper) (x : Parameter L)
    (hx : IsRegularArcPoint L p x) {δ : ℝ} (hδ : 0 < δ)
    (htarget : Metric.closedBall (arcParameter L x) δ ⊆ (arcCoordinates L p x).target)
    (htrace : ∀ u ∈ Metric.closedBall (arcParameter L x) δ,
      arcParametrization L p x u ∈ range (projectedPoint L p) ↔ u.2 = 0)
    (right : Bool)
    (hport : angularProjection L p a.component t =
      arcParametrization L p x (arcSquarePort x δ right)) :
    a.rightParity = arcSquareSectorParity x hδ htrace false :=
  add_right_cancel (a.leftParity_eq_rightParity_add_one.symm.trans
    ((a.leftParity_eq_arcSquareSectorParity ht x hδ htarget htrace right hport).trans
      (arcSquareSectorParity_upper_eq_lower_add_one x hx hδ htrace)))

end ExteriorArc

end ExoticS4.Movie.SmoothSphericalCrossings
