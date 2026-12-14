/- Crossing-sector colours at actual exterior attachments (F l.1189–1195, 1272–1275). -/
module

public import ExoticS4.Lib.Movie.SquareSectorCurves
public import ExoticS4.Lib.Movie.SmoothExteriorAttachment

/-!
# Attachment compatibility at the physical crossing squares

The original positive blue velocity determines which adjacent clockwise sector
is on the left at each physical port. Its actual winding colour agrees with the
whole-exterior colour, through the same point of the full-link complement.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti Topology
open scoped ContDiff Manifold

variable {L : FramedLink} {p : LinkPole L}

/-- Positive source motion at a crossing port is multiplication by the
same angular increment, on its original component
(F l.1189–1195, 1272–1275). -/
theorem crossingPortSource_shift (c : Crossing L p) (δ : ℝ) (j : Fin 4) (s : ℝ) :
    crossingPortSource c δ j s =
      ⟨(crossingPortSource c δ j 0).1, (crossingPortSource c δ j 0).2 * Circle.exp s⟩ := by
  fin_cases j <;> simp [crossingPortSource, Circle.exp_add]

/-- Identifying the original source at an attachment identifies its
whole positive source motion, without a principal-argument convention
(F l.1189–1195, 1272–1275). -/
theorem projected_crossingPortSource_eq_angular (c : Crossing L p) (δ : ℝ) (j : Fin 4)
    {i : Fin (SphericalLinkCircles.count L)} {t : ℝ}
    (hx : crossingPortSource c δ j 0 = ⟨i, Circle.exp t⟩) :
    (fun s => projectedPoint L p (crossingPortSource c δ j s)) =
      (fun s => angularProjection L p i (t + s)) :=
  funext fun s => by
    simpa only [hx, angularProjection, Circle.exp_add] using
      congrArg (projectedPoint L p) (crossingPortSource_shift c δ j s)

/-- The corresponding physical port motion has the original positive
angular velocity (F l.1189–1195, 1272–1275). -/
theorem hasDerivAt_projected_crossingPortSource (c : Crossing L p) (δ : ℝ) (j : Fin 4)
    {i : Fin (SphericalLinkCircles.count L)} {t : ℝ}
    (hx : crossingPortSource c δ j 0 = ⟨i, Circle.exp t⟩) :
    HasDerivAt (fun s => projectedPoint L p (crossingPortSource c δ j s))
      (deriv (angularProjection L p i) t) 0 :=
  (projected_crossingPortSource_eq_angular c δ j hx).symm ▸
    HasDerivAt.comp_const_add t 0 (by simpa only [add_zero] using
      ((contDiff_angularProjection L p i).differentiable (by simp) t).hasDerivAt)

/-- The original blue arrow at a physical clockwise port
(F l.1189–1195, 1272–1275). -/
def clockwisePortIncoming (c : Crossing L p) (j : Fin 4) : Bool :=
  coordinatePortBlueIn (clockwiseCrossingPortOrder c j)

/-- Positive blue motion has inward radial sign at an incoming port
and outward radial sign at an outgoing port (F l.1189–1195, 1272–1275). -/
def clockwisePortSourceSign (c : Crossing L p) (j : Fin 4) : ℝ :=
  if clockwisePortIncoming c j then -1 else 1

/-- The same physical port in the corrected coordinates
(F l.1189–1195, 1272–1275). -/
theorem orientedCrossingParametrization_squarePort (c : Crossing L p) (δ : ℝ) (j : Fin 4) :
    orientedCrossingParametrization c (squarePort (crossingParameter c) δ j) =
      crossingParametrization c
        (squarePort (crossingParameter c) δ (clockwiseCrossingPortOrder c j)) := by
  simpa only [clockwiseCrossingSide, squareSide_zero] using clockwiseCrossingSide_zero c δ j

/-- The signed radial curve is exactly the original positive blue
source motion on the same sheet (F l.1189–1195, 1272–1275). -/
theorem clockwisePort_radial_eq_source (c : Crossing L p) (δ : ℝ) (j : Fin 4) :
    (fun s => orientedCrossingParametrization c
      (squarePort (crossingParameter c) (δ + clockwisePortSourceSign c j * s) j)) =
      (fun s => projectedPoint L p
        (crossingPortSource c δ (clockwiseCrossingPortOrder c j) s)) :=
  funext fun s => by
    cases hb : coordinatePortBlueIn (clockwiseCrossingPortOrder c j) <;>
      simp only [orientedCrossingParametrization_squarePort, projected_crossingPortSource,
        clockwisePortSourceSign, clockwisePortIncoming, hb, Bool.false_eq_true, ↓reduceIte,
        neg_one_mul, one_mul, sub_eq_add_neg]

/-- The actual positive blue velocity at a clockwise physical port is
the transported outward vector with its incoming/outgoing sign
(F l.1189–1195, 1272–1275). -/
theorem angularVelocity_crossingPort (c : Crossing L p) (δ : ℝ) (j : Fin 4)
    {i : Fin (SphericalLinkCircles.count L)} {t : ℝ}
    (hx : crossingPortSource c δ (clockwiseCrossingPortOrder c j) 0 = ⟨i, Circle.exp t⟩) :
    deriv (angularProjection L p i) t =
      fderiv ℝ (orientedCrossingParametrization c) (squarePort (crossingParameter c) δ j)
        (clockwisePortSourceSign c j • squareOutward j) :=
  have hrad : HasDerivAt (fun s => orientedCrossingParametrization c
      (squarePort (crossingParameter c) (δ + clockwisePortSourceSign c j * s) j))
      (fderiv ℝ (orientedCrossingParametrization c) (squarePort (crossingParameter c) δ j)
        (clockwisePortSourceSign c j • squareOutward j)) 0 := by
    simpa only [mul_zero, add_zero, Function.comp_def] using
      (((contDiff_orientedCrossingParametrization c).differentiable (by simp)
        (squarePort (crossingParameter c) (δ + clockwisePortSourceSign c j * 0) j)).hasFDerivAt
          |>.comp_hasDerivAt 0
            (hasDerivAt_squarePort_radial (crossingParameter c) δ (clockwisePortSourceSign c j) j))
  ((clockwisePort_radial_eq_source c δ j).symm ▸
    hasDerivAt_projected_crossingPortSource c δ (clockwiseCrossingPortOrder c j) hx).unique hrad

variable {K : projectionVertices L p → Set (ℝ × ℝ)}
    {hK : ∀ v, IsVertexSquare L p v (K v)}
    {hdisj : Pairwise (fun v w => Disjoint (K v) (K w))}

namespace ExteriorArc

variable (a : ExteriorArc (K := K) (hK := hK) (hdisj := hdisj))

/-- A physical exterior attachment identifies the actual source on the
same over/under sheet, by regularity of that physical port
(F l.1189–1195, 1272–1275). -/
theorem crossingPortSource_eq_of_attachment {t : ℝ}
    (ht : t ∈ Icc a.interval.lower a.interval.upper) (c : Crossing L p) (δ : ℝ) (j : Fin 4)
    (hport : angularProjection L p a.component t = clockwiseCrossingSide c δ j 0) :
    crossingPortSource c δ (clockwiseCrossingPortOrder c j) 0 =
      ⟨a.component, Circle.exp t⟩ :=
  isRegularArcPoint_of_projected_notMem_vertices L p (a.notMem_vertices ht) _
    (congrArg Complex.equivRealProdCLM.symm
      ((projected_crossingPortSource_zero c δ (clockwiseCrossingPortOrder c j)).trans
        ((clockwiseCrossingSide_zero c δ j).symm.trans hport.symm)))

/-- At every physical crossing attachment, the whole-exterior left
colour is the actual adjacent clockwise sector colour selected by the
same original blue arrow (F l.1189–1195, 1272–1275). -/
theorem leftParity_eq_clockwiseCrossingSectorParity {t : ℝ}
    (ht : t ∈ Icc a.interval.lower a.interval.upper) (c : Crossing L p)
    {δ : ℝ} (hδ : 0 < δ)
    (htarget : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target)
    (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
      crossingParametrization c u ∈ range (projectedPoint L p) ↔
        u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2)
    (j : Fin 4)
    (hport : angularProjection L p a.component t = clockwiseCrossingSide c δ j 0) :
    a.leftParity = clockwiseCrossingSectorParity c hδ htrace
      (if clockwisePortIncoming c j then j else j + 3) :=
  let u₀ := squarePort (crossingParameter c) δ j
  let incoming := clockwisePortIncoming c j
  let γ := fun h => orientedCrossingParametrization c
    (squareLeftSectorCurve (crossingParameter c) δ j incoming h)
  let w := fderiv ℝ (orientedCrossingParametrization c) u₀
    (squareLeftSectorVelocity j incoming)
  have hγ : HasDerivAt γ w 0 := by
    simpa only [Function.comp_def, squareLeftSectorCurve_zero] using
      (((contDiff_orientedCrossingParametrization c).differentiable (by simp)
        (squareLeftSectorCurve (crossingParameter c) δ j incoming 0)).hasFDerivAt.comp_hasDerivAt 0
          (hasDerivAt_squareLeftSectorCurve (crossingParameter c) δ j incoming))
  have hγzero : γ 0 = angularProjection L p a.component t :=
    (congrArg (orientedCrossingParametrization c)
      (squareLeftSectorCurve_zero (crossingParameter c) δ j incoming)).trans
        ((show orientedCrossingParametrization c u₀ = clockwiseCrossingSide c δ j 0 from
          congrArg (orientedCrossingParametrization c)
            (squareSide_zero (crossingParameter c) δ j).symm).trans hport.symm)
  have hv := angularVelocity_crossingPort c δ j
    (a.crossingPortSource_eq_of_attachment ht c δ j hport)
  have hw : 0 < crossingDet (deriv (angularProjection L p a.component) t) w :=
    have heq : crossingDet (deriv (angularProjection L p a.component) t) w =
        planarJacobian (orientedCrossingParametrization c) u₀ :=
      (congrArg₂ crossingDet hv rfl).trans
        ((crossingDet_map (fderiv ℝ (orientedCrossingParametrization c) u₀)
          (clockwisePortSourceSign c j • squareOutward j)
          (squareLeftSectorVelocity j incoming)).trans (by
            simp only [clockwisePortSourceSign, incoming,
              crossingDet_squareLeftSectorVelocity, mul_one, planarJacobian]))
    heq.symm ▸ planarJacobian_orientedCrossing_pos c hδ.le htarget
      (Metric.sphere_subset_closedBall
        (((square_boundary_axes (crossingParameter c) hδ u₀).mpr ⟨j, rfl⟩).1))
  (a.exists_leftParity_of_transverse_curve ht hγ hγzero hw).elim fun ε hε =>
    let h := min ε δ / 2
    have hh : 0 < h ∧ h < ε ∧ h < δ :=
      ⟨half_pos (lt_min hε.1 hδ),
        (half_lt_self (lt_min hε.1 hδ)).trans_le (min_le_left _ _),
        (half_lt_self (lt_min hε.1 hδ)).trans_le (min_le_right _ _)⟩
    (hε.2 h ⟨hh.1, hh.2.1⟩).elim fun y hy =>
      let sector := if incoming then j else j + 3
      let v : squareSector (crossingParameter c) δ sector :=
        ⟨squareLeftSectorCurve (crossingParameter c) δ j incoming h,
          squareLeftSectorCurve_mem _ j incoming ⟨hh.1, hh.2.2⟩⟩
      have hpoint : clockwiseCrossingSectorMap c htrace sector v = y :=
        Subtype.ext ((clockwiseCrossingSectorMap_val c htrace sector v).trans
          ((congrArg Complex.equivRealProdCLM.symm hy.1).symm.trans
            (Complex.equivRealProdCLM.symm_apply_apply y.val)))
      hy.2.symm.trans ((congrArg (regionParity L p) hpoint).symm.trans
        (regionParity_clockwiseCrossingSectorMap c hδ htrace sector v))

/-- At a selected actual crossing square, the right exterior colour is
the other adjacent sector colour. Alternation is supplied by the same
disjoint physical vertex squares (F l.1189–1195, 1272–1275). -/
theorem rightParity_eq_clockwiseCrossingSectorParity {t : ℝ}
    (ht : t ∈ Icc a.interval.lower a.interval.upper) (c : Crossing L p)
    {v : projectionVertices L p} (hc : projectedPoint L p (overSheet c) = v.val)
    {δ : ℝ} (hδ : 0 < δ)
    (htarget : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target)
    (hKv : K v = crossingParametrization c '' Metric.closedBall (crossingParameter c) δ)
    (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
      crossingParametrization c u ∈ range (projectedPoint L p) ↔
        u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2)
    (j : Fin 4)
    (hport : angularProjection L p a.component t = clockwiseCrossingSide c δ j 0) :
    a.rightParity = clockwiseCrossingSectorParity c hδ htrace
      (if clockwisePortIncoming c j then j + 3 else j) :=
  have hleft := a.leftParity_eq_clockwiseCrossingSectorParity ht c hδ htarget htrace j hport
  have hne := clockwiseCrossingSectorParity_ne c hδ htrace
    (crossingSectorParity_ne hK hdisj c hc hδ htarget hKv htrace) j
  have hfinite : ∀ l r x y : ZMod 2, l = r + 1 → x ≠ y → l = x → r = y := by decide
  have hordered :
      clockwiseCrossingSectorParity c hδ htrace (if clockwisePortIncoming c j then j else j + 3) ≠
      clockwiseCrossingSectorParity c hδ htrace (if clockwisePortIncoming c j then j + 3 else j) :=
    Bool.rec hne.symm hne (clockwisePortIncoming c j)
  hfinite _ _ _ _ a.leftParity_eq_rightParity_add_one hordered hleft

/-- At an outgoing end of the marked crossing word, the exterior
checkerboard orientation agrees with the positive blue parameter exactly
when that blue arrow points out of the square
(F l.1189–1195, 1272–1275). -/
theorem checkerboardForward_at_crossing_out {t : ℝ}
    (ht : t ∈ Icc a.interval.lower a.interval.upper) (c : Crossing L p)
    {δ : ℝ} (hδ : 0 < δ)
    (htarget : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target)
    (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
      crossingParametrization c u ∈ range (projectedPoint L p) ↔
        u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2)
    (hcolors : ∀ j, crossingSectorParity c hδ htrace j ≠
      crossingSectorParity c hδ htrace (j + 3)) (i : Fin 2)
    (hport : angularProjection L p a.component t =
      crossingMarkedPort c (clockwiseCrossingSectorParity c hδ htrace) δ (Sum.inl i)) :
    a.checkerboardForward = !((actualCrossingBoundary c hδ htrace).blueIn (Sum.inl i)) :=
  let color := clockwiseCrossingSectorParity c hδ htrace
  let j := markedSquareOrder color (fourBoundaryOrder (Sum.inl i))
  let b := (actualCrossingBoundary c hδ htrace).blueIn (Sum.inl i)
  have hleft := a.leftParity_eq_clockwiseCrossingSectorParity ht c hδ htarget htrace j hport
  have hcol := actualCrossingBoundary_out_colors c hδ htrace hcolors i
  have he : color (if b then j else j + 3) = (if b then 0 else 1) :=
    Bool.rec hcol.2 hcol.1 b
  have hfinite : ∀ (b : Bool) (l : ZMod 2),
      l = (if b then 0 else 1) → decide (l = 1) = !b := by decide
  hfinite b a.leftParity (hleft.trans he)

/-- At an incoming end of the same marked word, the exterior
checkerboard orientation agrees with the original blue parameter exactly
when that blue arrow points into the square
(F l.1189–1195, 1272–1275). -/
theorem checkerboardForward_at_crossing_in {t : ℝ}
    (ht : t ∈ Icc a.interval.lower a.interval.upper) (c : Crossing L p)
    {δ : ℝ} (hδ : 0 < δ)
    (htarget : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target)
    (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
      crossingParametrization c u ∈ range (projectedPoint L p) ↔
        u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2)
    (hcolors : ∀ j, crossingSectorParity c hδ htrace j ≠
      crossingSectorParity c hδ htrace (j + 3)) (i : Fin 2)
    (hport : angularProjection L p a.component t =
      crossingMarkedPort c (clockwiseCrossingSectorParity c hδ htrace) δ (Sum.inr i)) :
    a.checkerboardForward = (actualCrossingBoundary c hδ htrace).blueIn (Sum.inr i) :=
  let color := clockwiseCrossingSectorParity c hδ htrace
  let j := markedSquareOrder color (fourBoundaryOrder (Sum.inr i))
  let b := (actualCrossingBoundary c hδ htrace).blueIn (Sum.inr i)
  have hleft := a.leftParity_eq_clockwiseCrossingSectorParity ht c hδ htarget htrace j hport
  have hcol := actualCrossingBoundary_in_colors c hδ htrace hcolors i
  have he : color (if b then j else j + 3) = (if b then 1 else 0) :=
    Bool.rec hcol.2 hcol.1 b
  have hfinite : ∀ (b : Bool) (l : ZMod 2),
      l = (if b then 1 else 0) → decide (l = 1) = b := by decide
  hfinite b a.leftParity (hleft.trans he)

/-- An exterior arc begins at a blue outgoing crossing port: positive
source time cannot immediately enter a vertex-square interior
(F l.1189–1195, 1272–1275). -/
theorem clockwisePortIncoming_initial (c : Crossing L p) {v : projectionVertices L p}
    {δ : ℝ} (hδ : 0 < δ)
    (htarget : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target)
    (hKv : K v = crossingParametrization c '' Metric.closedBall (crossingParameter c) δ)
    (j : Fin 4)
    (hport : angularProjection L p a.component a.interval.lower = clockwiseCrossingSide c δ j 0) :
    clockwisePortIncoming c j = false :=
  Bool.eq_false_iff.mpr fun hb =>
    have hb' : coordinatePortBlueIn (clockwiseCrossingPortOrder c j) = true := hb
    have hlo : a.interval.lower ∈ Icc a.interval.lower a.interval.upper :=
      left_mem_Icc.mpr a.interval.lower_lt_upper.le
    have hsource := a.crossingPortSource_eq_of_attachment hlo c δ j hport
    have heq := projected_crossingPortSource_eq_angular c δ (clockwiseCrossingPortOrder c j) hsource
    (exists_crossingPortSource_sides c hδ htarget (clockwiseCrossingPortOrder c j)).elim
      fun ε hε =>
        let s := min ε (a.interval.upper - a.interval.lower) / 2
        have hs : 0 < s ∧ s < ε ∧ s < a.interval.upper - a.interval.lower :=
          ⟨half_pos (lt_min hε.1 (sub_pos.mpr a.interval.lower_lt_upper)),
            (half_lt_self (lt_min hε.1 (sub_pos.mpr a.interval.lower_lt_upper))).trans_le
              (min_le_left _ _),
            (half_lt_self (lt_min hε.1 (sub_pos.mpr a.interval.lower_lt_upper))).trans_le
              (min_le_right _ _)⟩
        have hi := hε.2 s ⟨hs.1, hs.2.1⟩
        have hinside : projectedPoint L p
            (crossingPortSource c δ (clockwiseCrossingPortOrder c j) s) ∈ interior (K v) :=
          (show projectedPoint L p (crossingPortSource c δ (clockwiseCrossingPortOrder c j) s) ∈
              interior (K v) ∧ projectedPoint L p
                (crossingPortSource c δ (clockwiseCrossingPortOrder c j) (-s)) ∉ K v from by
            simpa only [hb', ↓reduceIte, ← hKv] using hi).1
        have ht : a.interval.lower + s ∈ Icc a.interval.lower a.interval.upper :=
          ⟨le_add_of_nonneg_right hs.1.le, (lt_sub_iff_add_lt'.mp hs.2.2).le⟩
        a.closed_outside_interior v _ ht
          (show angularProjection L p a.component (a.interval.lower + s) ∈ interior (K v) from
            (congrFun heq s) ▸ hinside)

/-- An exterior arc ends at a blue incoming crossing port: negative
source time cannot lie inside a vertex square
(F l.1189–1195, 1272–1275). -/
theorem clockwisePortIncoming_final (c : Crossing L p) {v : projectionVertices L p}
    {δ : ℝ} (hδ : 0 < δ)
    (htarget : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target)
    (hKv : K v = crossingParametrization c '' Metric.closedBall (crossingParameter c) δ)
    (j : Fin 4)
    (hport : angularProjection L p a.component a.interval.upper = clockwiseCrossingSide c δ j 0) :
    clockwisePortIncoming c j = true :=
  Bool.eq_true_of_not_eq_false fun hb =>
    have hb' : coordinatePortBlueIn (clockwiseCrossingPortOrder c j) = false := hb
    have hhi : a.interval.upper ∈ Icc a.interval.lower a.interval.upper :=
      right_mem_Icc.mpr a.interval.lower_lt_upper.le
    have hsource := a.crossingPortSource_eq_of_attachment hhi c δ j hport
    have heq := projected_crossingPortSource_eq_angular c δ (clockwiseCrossingPortOrder c j) hsource
    (exists_crossingPortSource_sides c hδ htarget (clockwiseCrossingPortOrder c j)).elim
      fun ε hε =>
        let s := min ε (a.interval.upper - a.interval.lower) / 2
        have hs : 0 < s ∧ s < ε ∧ s < a.interval.upper - a.interval.lower :=
          ⟨half_pos (lt_min hε.1 (sub_pos.mpr a.interval.lower_lt_upper)),
            (half_lt_self (lt_min hε.1 (sub_pos.mpr a.interval.lower_lt_upper))).trans_le
              (min_le_left _ _),
            (half_lt_self (lt_min hε.1 (sub_pos.mpr a.interval.lower_lt_upper))).trans_le
              (min_le_right _ _)⟩
        have hi := hε.2 s ⟨hs.1, hs.2.1⟩
        have hinside : projectedPoint L p
            (crossingPortSource c δ (clockwiseCrossingPortOrder c j) (-s)) ∈ interior (K v) :=
          (show projectedPoint L p (crossingPortSource c δ (clockwiseCrossingPortOrder c j) (-s)) ∈
              interior (K v) ∧ projectedPoint L p
                (crossingPortSource c δ (clockwiseCrossingPortOrder c j) s) ∉ K v from by
            simpa only [hb', Bool.false_eq_true, ↓reduceIte, ← hKv] using hi).1
        have ht : a.interval.upper - s ∈ Icc a.interval.lower a.interval.upper := by
          constructor <;> linarith [hs.1, hs.2.2]
        have hpoint : projectedPoint L p
            (crossingPortSource c δ (clockwiseCrossingPortOrder c j) (-s)) =
              angularProjection L p a.component (a.interval.upper - s) := by
          simpa only [← sub_eq_add_neg] using congrFun heq (-s)
        a.closed_outside_interior v _ ht
          (show angularProjection L p a.component (a.interval.upper - s) ∈ interior (K v) from
            hpoint ▸ hinside)

/-- At either exterior end, the original blue incoming indicator is
exactly the original final-end indicator
(F l.1189–1195, 1272–1275). -/
theorem clockwisePortIncoming_eq_end (c : Crossing L p) {v : projectionVertices L p}
    {δ : ℝ} (hδ : 0 < δ)
    (htarget : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target)
    (hKv : K v = crossingParametrization c '' Metric.closedBall (crossingParameter c) δ)
    (j : Fin 4) (endPoint : Bool)
    (hport : (exteriorPort (a, endPoint)).val = clockwiseCrossingSide c δ j 0) :
    clockwisePortIncoming c j = endPoint :=
  Bool.rec (motive := fun e =>
      (exteriorPort (a, e)).val = clockwiseCrossingSide c δ j 0 → clockwisePortIncoming c j = e)
    (fun hp => a.clockwisePortIncoming_initial c hδ htarget hKv j hp)
    (fun hp => a.clockwisePortIncoming_final c hδ htarget hKv j hp) endPoint hport

/-- A checkerboard outgoing end of the actual marked crossing word
attaches to the checkerboard incoming end of the same exterior arc.
The original physical port is retained exactly
(F l.1189–1195, 1272–1275). -/
theorem checkerboardExteriorPortEquiv_crossing_out (c : Crossing L p)
    {v : projectionVertices L p} {δ : ℝ} (hδ : 0 < δ)
    (htarget : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target)
    (hKv : K v = crossingParametrization c '' Metric.closedBall (crossingParameter c) δ)
    (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
      crossingParametrization c u ∈ range (projectedPoint L p) ↔
        u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2)
    (hcolors : ∀ j, crossingSectorParity c hδ htrace j ≠
      crossingSectorParity c hδ htrace (j + 3)) (i : Fin 2) (endPoint : Bool)
    (hport : (exteriorPort (a, endPoint)).val =
      crossingMarkedPort c (clockwiseCrossingSectorParity c hδ htrace) δ (Sum.inl i)) :
    checkerboardExteriorPortEquiv (a, false) = exteriorPort (a, endPoint) :=
  let t := if endPoint then a.interval.upper else a.interval.lower
  let j := markedSquareOrder (clockwiseCrossingSectorParity c hδ htrace)
    (fourBoundaryOrder (Sum.inl i))
  have ht : t ∈ Icc a.interval.lower a.interval.upper :=
    Bool.rec (motive := fun e => (if e then a.interval.upper else a.interval.lower) ∈
        Icc a.interval.lower a.interval.upper)
      (left_mem_Icc.mpr a.interval.lower_lt_upper.le)
      (right_mem_Icc.mpr a.interval.lower_lt_upper.le) endPoint
  have hext : (exteriorPort (a, endPoint)).val = angularProjection L p a.component t :=
    Bool.rec (motive := fun e => (exteriorPort (a, e)).val = angularProjection L p a.component
        (if e then a.interval.upper else a.interval.lower)) rfl rfl endPoint
  have hb : (actualCrossingBoundary c hδ htrace).blueIn (Sum.inl i) = endPoint :=
    a.clockwisePortIncoming_eq_end c hδ htarget hKv j endPoint hport
  have hf := a.checkerboardForward_at_crossing_out ht c hδ htarget htrace hcolors i
    (hext.symm.trans hport)
  have hfinite : ∀ f e : Bool,
      f = !e → (if f then Equiv.refl Bool else Equiv.boolNot) false = e := by decide
  congrArg (fun e : Bool => exteriorPort (a, e))
    (hfinite _ _ (hf.trans (congrArg Bool.not hb)))

/-- A checkerboard incoming marked crossing end attaches to the
checkerboard outgoing end of the original exterior arc, at the same
physical port (F l.1189–1195, 1272–1275). -/
theorem checkerboardExteriorPortEquiv_crossing_in (c : Crossing L p)
    {v : projectionVertices L p} {δ : ℝ} (hδ : 0 < δ)
    (htarget : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target)
    (hKv : K v = crossingParametrization c '' Metric.closedBall (crossingParameter c) δ)
    (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
      crossingParametrization c u ∈ range (projectedPoint L p) ↔
        u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2)
    (hcolors : ∀ j, crossingSectorParity c hδ htrace j ≠
      crossingSectorParity c hδ htrace (j + 3)) (i : Fin 2) (endPoint : Bool)
    (hport : (exteriorPort (a, endPoint)).val =
      crossingMarkedPort c (clockwiseCrossingSectorParity c hδ htrace) δ (Sum.inr i)) :
    checkerboardExteriorPortEquiv (a, true) = exteriorPort (a, endPoint) :=
  let t := if endPoint then a.interval.upper else a.interval.lower
  let j := markedSquareOrder (clockwiseCrossingSectorParity c hδ htrace)
    (fourBoundaryOrder (Sum.inr i))
  have ht : t ∈ Icc a.interval.lower a.interval.upper :=
    Bool.rec (motive := fun e => (if e then a.interval.upper else a.interval.lower) ∈
        Icc a.interval.lower a.interval.upper)
      (left_mem_Icc.mpr a.interval.lower_lt_upper.le)
      (right_mem_Icc.mpr a.interval.lower_lt_upper.le) endPoint
  have hext : (exteriorPort (a, endPoint)).val = angularProjection L p a.component t :=
    Bool.rec (motive := fun e => (exteriorPort (a, e)).val = angularProjection L p a.component
        (if e then a.interval.upper else a.interval.lower)) rfl rfl endPoint
  have hb : (actualCrossingBoundary c hδ htrace).blueIn (Sum.inr i) = endPoint :=
    a.clockwisePortIncoming_eq_end c hδ htarget hKv j endPoint hport
  have hf := a.checkerboardForward_at_crossing_in ht c hδ htarget htrace hcolors i
    (hext.symm.trans hport)
  have hfinite : ∀ f e : Bool,
      f = e → (if f then Equiv.refl Bool else Equiv.boolNot) true = e := by decide
  congrArg (fun e : Bool => exteriorPort (a, e)) (hfinite _ _ (hf.trans hb))

end ExteriorArc

end ExoticS4.Movie.SmoothSphericalCrossings
