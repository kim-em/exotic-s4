module

public import ExoticS4.Spikes.R10CrossingSign
public import ExoticS4.Spikes.T1
public import ExoticS4.Lib.Gl2.Tangle.Movie.R10LeftEvents

/-!
# Both overpasses in the MM13 chart

ETW Figure 12 (lines 1821–1823) puts the upward-right branch over in
both final stills. We distinguish that drawing from the diagram obtained
by applying the mirror of F 1272–1283 to it. The one depth change acts on the
whole family, including the ordered normal coordinates and the common exterior.
-/

@[expose] public noncomputable section

namespace ExoticS4.Spikes.MM13Overpass

open Movie Movie.ExceptionalModel Movie.ExceptionalQuadruple
open Filter
open scoped ContDiff Topology

/-- Negate depth throughout the GM.1 drawing to get the crossing-changed
placement. The first three coordinates are the still and its movie time. -/
def reflectDepth (z : FlagAmbientSpace) : FlagAmbientSpace := (z.1, -z.2)

/-- A compact perturbation of the central saddle, stationary outside radius
√2 and equal to T1 on the open unit disk in the source. -/
def cutoff (p : Plane) : ℝ := Real.smoothTransition (2 - (p.1 ^ 2 + p.2 ^ 2))

/-- Both diagrams use this projection, before and after the depth change. -/
def height (s : ℝ) (p : Plane) : ℝ := p.2 ^ 2 - p.1 ^ 2 + s * p.1 * cutoff p

/-- The original T1 graph, using larger source depth as the overpass. -/
def literal (s : ℝ) (p : Plane) : FlagAmbientSpace :=
  ((p.1, p.1 * p.2, height s p), p.2)

/-- The mirrored ETW still in the evaluation plane. -/
def corrected (s : ℝ) (p : Plane) : FlagAmbientSpace := reflectDepth (literal s p)

/-- Full normal tube on the corrected sheet. Its source coordinates are x
and the original depth w. The two ordered normal fibers are vertical
displacements in the second drawing coordinate and in movie time. -/
def tube (s : ℝ) (p n : Plane) : FlagAmbientSpace :=
  ((p.1, p.1 * p.2 + n.1, height s p + n.2), -p.2)

/-- Ordered defining equations throughout the ambient chart, including off
the surface. The negative depth is essential in both equations. -/
def normal (s : ℝ) (z : FlagAmbientSpace) : Plane :=
  (z.1.2.1 - z.1.1 * (-z.2), z.1.2.2 - height s (z.1.1, -z.2))

theorem normal_tube (s : ℝ) (p n : Plane) : normal s (tube s p n) = n := by
  simp [normal, tube]

theorem tube_normal (s : ℝ) (z : FlagAmbientSpace) :
    tube s (z.1.1, -z.2) (normal s z) = z := by
  simp [normal, tube]

theorem tube_center (s : ℝ) (p : Plane) : tube s p 0 = corrected s p := by
  simp [tube, corrected, literal, reflectDepth]

theorem smooth_tube (s : ℝ) :
    ContDiff ℝ ∞ (fun q : Plane × Plane => tube s q.1 q.2) := by
  fun_prop [tube, height, cutoff]

theorem smooth_normal (s : ℝ) : ContDiff ℝ ∞ (normal s) := by
  fun_prop [normal, height, cutoff]

/-- Both arcs, with the entire ordered frame, have the same fixed exterior. -/
theorem exterior (s : ℝ) (p n : Plane) (hp : 2 ≤ p.1 ^ 2 + p.2 ^ 2) :
    tube s p n = tube 0 p n := by
  simp [tube, height, cutoff, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hp)]

/-- Inside the chart these are the actual stored GM sheet coordinates,
with the GM.1 planar exchange and the single depth reversal. -/
theorem on_core (s : ℝ) (p : Plane) (hp : p.1 ^ 2 + p.2 ^ 2 ≤ 1) :
    let z := (charts .branchAtHeightSaddle ()).sheet s (0 : Fin 1) p
    corrected s p = ((z.1.2.1, z.1.1, z.1.2.2), -z.2) := by
  have hc : cutoff p = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  simp [corrected, reflectDepth, literal, height, hc, charts, branchAtMorse, sub_eq_add_neg]

/-- The oriented level tangent (H_w,-H_x) at (0,w) in the core.
This test curve has the level tangent at zero, without choosing separate
orientations of the over- and underpassing branches. -/
def tangentLine (s w v : ℝ) : Plane := (v * (2 * w), w - v * s)

/-- The derivative of the full polynomial sheet along the test curve:
the movie time is stationary, and both projected tangents point up.
The parameter s disappears from the projected tangent. -/
theorem tangent_at_crossing (s w : ℝ) :
    HasDerivAt (fun v : ℝ => let p := tangentLine s w v
      (((p.1, p.1 * p.2, p.2 ^ 2 - p.1 ^ 2 + s * p.1), -p.2) : FlagAmbientSpace))
      ((2 * w, 2 * w ^ 2, 0), s) 0 :=
  let dx := (hasDerivAt_id (0 : ℝ)).mul_const (2 * w)
  let dw := ((hasDerivAt_id (0 : ℝ)).mul_const s).const_sub w
  let dt := (((dw.pow 2).sub (dx.pow 2)).add (dx.const_mul s))
  by
    convert (dx.prodMk ((dx.mul dw).prodMk dt)).prodMk dw.neg using 1 <;> simp [tangentLine]
    ring_nf
    simp

/-- At every paired double point the literal and mirrored orderings are
opposite. This is independent of s, on either side of the movie move and
also after the saddle. -/
theorem crossing_pair (s w : ℝ) :
    corrected s (0, -w) = ((0, 0, w ^ 2), w) ∧
    corrected s (0, w) = ((0, 0, w ^ 2), -w) := by
  simp [corrected, literal, reflectDepth, height]

/-- Overpass-first determinants in the common level orientation. -/
theorem determinants (w : ℝ) :
    planarDet (2 * w, 2 * w ^ 2) (-2 * w, 2 * w ^ 2) = 8 * w ^ 3 ∧
      planarDet (-2 * w, 2 * w ^ 2) (2 * w, 2 * w ^ 2) = -8 * w ^ 3 := by
  constructor <;> unfold planarDet <;> ring

/-- The same derivative on the cut-off, framed family itself. -/
theorem tangent_corrected (s w : ℝ) (hw : w ^ 2 < 1) :
    HasDerivAt (fun v => corrected s (tangentLine s w v)) ((2 * w, 2 * w ^ 2, 0), s) 0 :=
  (tangent_at_crossing s w).congr_of_eventuallyEq (by
    have hc : Continuous (fun v => (tangentLine s w v).1 ^ 2 + (tangentLine s w v).2 ^ 2) := by
      fun_prop [tangentLine]
    filter_upwards [hc.continuousAt.eventually_lt (g := fun _ => (1 : ℝ)) continuousAt_const
      (by simpa [tangentLine] using hw)] with v hv
    simp [corrected, literal, reflectDepth, height, cutoff,
      Real.smoothTransition.one_of_one_le (show 1 ≤ 2 -
        ((tangentLine s w v).1 ^ 2 + (tangentLine s w v).2 ^ 2) by linarith)])

/-- Project the actual level tangent to the two evaluation-plane coordinates. -/
def planarTangent (s w : ℝ) : Plane :=
  let v := deriv (fun z => corrected s (tangentLine s w z)) 0
  (v.1.1, v.1.2.1)

/-- Select the R1 leaf from the depth order on the two actual lifted points.
The test uses the full framed model for either value of the movie parameter. -/
def overpassDet (s w : ℝ) : ℝ :=
  if (corrected s (0, w)).2 < (corrected s (0, -w)).2 then
    planarDet (planarTangent s (-w)) (planarTangent s w)
  else planarDet (planarTangent s w) (planarTangent s (-w))

theorem corrected_det (s w : ℝ) (hw : 0 < w) (hcore : w ^ 2 < 1) :
    overpassDet s w = -8 * w ^ 3 := by
  simp only [overpassDet, (crossing_pair s w).1, (crossing_pair s w).2,
    neg_lt_self hw, ite_true, planarTangent, (tangent_corrected s w hcore).deriv,
    (tangent_corrected s (-w) (by simpa using hcore)).deriv, planarDet]
  ring

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Gl2.Tangle FoamCat Web MovieMove.R10

variable {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- On the two T1 scales, select the insertion from the overpass first,
then use the circle and through-dot readings of the indicated doubled disk.
The entry comparison forgets the different source shifts of the two R1 maps. -/
def insertionEntry (s w : ℝ) (b c : Bool) : R :=
  let X := curlCore (P := P) (k := k)
  if 0 < overpassDet s w then
    (RI.positiveInsertion (P := P) (k := k)).val (RI.strandState b) (RI.circleState b c)
  else if 0 < s then (LeftEvents.cup X ()).val (RI.strandState b) (RI.circleState b c)
  else (RightEvents.decoratedCup X ()).val (RI.strandState b) (RI.circleState b c)

/-- The corrected geometry chooses decorated cups in both placements.
The left minus is already the computed circle-dot comparison. -/
theorem insertion_entries (r : ℝ) (hr : 0 < r) (hc : (2 * r) ^ 2 < 1) (b c : Bool) :
    insertionEntry (P := P) (k := k) (5 * r) (2 * r) b c =
      -(RI.negativeInsertion (P := P) (k := k)).val (RI.strandState b) (RI.circleState b c) ∧
    insertionEntry (P := P) (k := k) (-5 * r) (2 * r) b c =
      (RI.negativeInsertion (P := P) (k := k)).val (RI.strandState b) (RI.circleState b c) := by
  have hd : ¬ (0 < -8 * (2 * r) ^ 3) := by nlinarith [pow_pos (show 0 < 2 * r by positivity) 3]
  simp only [insertionEntry, corrected_det _ _ (show 0 < 2 * r by positivity) hc,
    hd, ite_false, show 0 < 5 * r by positivity, ite_true, show ¬ 0 < -5 * r by linarith,
    LeftEvents.cup_eq (curlCore (P := P) (k := k)) (),
    RightEvents.decoratedCup_eq (curlCore (P := P) (k := k)) (),
    insert_core (P := P) (k := k), neg_val, Matrix.neg_apply, and_self]

/-- Subdivide the right output, transport the left marking and read the
right marking on the new arc. Removing the subdivision returns the whole dot
difference in the compared movie, before taking a closure. -/
theorem recut_difference {C E : Type} [Fintype E] [DecidableEq E] (W : Web C E) (a b : E) :
    W.insertMat b ⬝ (((W.subdivide b).conventionDotMat P .ordinary (some a) -
      (W.subdivide b).conventionDotMat P .ordinary none) ⬝ (W.insertMat b).transpose) =
        W.dotMat P a - W.dotMat P b := by
  rw [Matrix.sub_mul, Matrix.mul_sub, recut_markedCylinder,
    ← Matrix.mul_assoc, ← Web.conventionDotMat_subdivide, Matrix.mul_assoc,
    Web.insertMat_mul_transpose]
  exact congrArg (fun M => M - W.dotMat P b) (Web.supported_dotMat P W a).mul_proj

end ExoticS4.Spikes.MM13Overpass
