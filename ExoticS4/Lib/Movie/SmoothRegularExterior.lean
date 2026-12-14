/- Actual regular-square endpoint incidence (F l.1189–1195, 1272–1275). -/
module

public import ExoticS4.Lib.Movie.SmoothRegularPiece

/-!
# The regular ports and the original exterior ends

The original angular parameter enters the square at its left port and
leaves at its right port. The exterior has the opposite incoming/outgoing
incidence. Both pieces use the same checkerboard direction.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti Topology

variable {L : FramedLink} {p : LinkPole L}

/-- Radial change at a regular port is the original angular motion,
with reversed parameter at the left port (F l.1189–1195, 1272–1275). -/
theorem arcSquarePort_motion (x : Parameter L) (δ s : ℝ) (right : Bool) :
    arcParametrization L p x (arcSquarePort x (δ + s) right) =
      angularProjection L p x.1
        ((arcSquarePort x δ right).1 + if right then s else -s) :=
  (arcParametrization_axis L p x (arcSquarePort x (δ + s) right).1).trans
    (congrArg (angularProjection L p x.1) (by
      cases right <;> simp [arcSquarePort, add_assoc, add_left_comm, add_comm]))

/-- Equality of source parameters at a physical port identifies the
whole angular motion there (F l.1189–1195, 1272–1275). -/
theorem angularProjection_regularPort (x : Parameter L) (δ : ℝ) (right : Bool)
    {i : Fin (SphericalLinkCircles.count L)} {t : ℝ}
    (hx : (⟨x.1, Circle.exp (arcSquarePort x δ right).1⟩ : Parameter L) = ⟨i, Circle.exp t⟩)
    (s : ℝ) :
    angularProjection L p x.1 ((arcSquarePort x δ right).1 + s) =
      angularProjection L p i (t + s) := by
  simpa only [angularProjection, Circle.exp_add] using
    congrArg (fun z : Parameter L => projectedPoint L p ⟨z.1, z.2 * Circle.exp s⟩) hx

variable {K : projectionVertices L p → Set (ℝ × ℝ)}
    {hK : ∀ v, IsVertexSquare L p v (K v)}
    {hdisj : Pairwise (fun v w => Disjoint (K v) (K w))}

namespace ExteriorArc

variable (a : ExteriorArc (K := K) (hK := hK) (hdisj := hdisj))

/-- A positive exterior interval starts at the right regular port.
The left port would immediately enter the same square
(F l.1189–1195, 1272–1275). -/
theorem regularPort_initial (x : Parameter L) {v : projectionVertices L p} {δ : ℝ}
    (hδ : 0 < δ)
    (htarget : Metric.closedBall (arcParameter L x) δ ⊆ (arcCoordinates L p x).target)
    (hKv : K v = arcParametrization L p x '' Metric.closedBall (arcParameter L x) δ)
    (right : Bool)
    (hport : angularProjection L p a.component a.interval.lower =
      arcParametrization L p x (arcSquarePort x δ right)) : right = true :=
  Bool.eq_true_of_not_eq_false fun hr =>
    have hp : angularProjection L p a.component a.interval.lower =
        arcParametrization L p x (arcSquarePort x δ false) := by simpa only [hr] using hport
    have hlo : a.interval.lower ∈ Icc a.interval.lower a.interval.upper :=
      left_mem_Icc.mpr a.interval.lower_lt_upper.le
    have hsource := a.arcSquareSource_eq_of_attachment hlo x δ false hp
    (exists_arc_squarePort_sides L p x hδ htarget 2).elim fun ε hε =>
      let s := min ε (a.interval.upper - a.interval.lower) / 2
      have hs : 0 < s ∧ s < ε ∧ s < a.interval.upper - a.interval.lower :=
        ⟨half_pos (lt_min hε.1 (sub_pos.mpr a.interval.lower_lt_upper)),
          (half_lt_self (lt_min hε.1 (sub_pos.mpr a.interval.lower_lt_upper))).trans_le
            (min_le_left _ _),
          (half_lt_self (lt_min hε.1 (sub_pos.mpr a.interval.lower_lt_upper))).trans_le
            (min_le_right _ _)⟩
      have hinside : arcParametrization L p x (arcSquarePort x (δ - s) false) ∈
          interior (K v) := by
        simpa only [arcSquarePort_eq_squarePort, Bool.false_eq_true, ↓reduceIte, ← hKv]
          using (hε.2 s ⟨hs.1, hs.2.1⟩).1
      have hmove : arcParametrization L p x (arcSquarePort x (δ - s) false) =
          angularProjection L p x.1 ((arcSquarePort x δ false).1 + s) := by
        simpa only [Bool.false_eq_true, ↓reduceIte, neg_neg, ← sub_eq_add_neg] using
          arcSquarePort_motion (p := p) x δ (-s) false
      have heq : arcParametrization L p x (arcSquarePort x (δ - s) false) =
          angularProjection L p a.component (a.interval.lower + s) :=
        hmove.trans (angularProjection_regularPort (p := p) x δ false
          (i := a.component) (t := a.interval.lower) hsource s)
      have ht : a.interval.lower + s ∈ Icc a.interval.lower a.interval.upper :=
        by constructor <;> linarith [hs.1, hs.2.2]
      a.closed_outside_interior v _ ht
        (show angularProjection L p a.component (a.interval.lower + s) ∈ interior (K v) from
          heq ▸ hinside)

/-- A positive exterior interval ends at the left regular port.
The right port would immediately enter the same square
(F l.1189–1195, 1272–1275). -/
theorem regularPort_final (x : Parameter L) {v : projectionVertices L p} {δ : ℝ}
    (hδ : 0 < δ)
    (htarget : Metric.closedBall (arcParameter L x) δ ⊆ (arcCoordinates L p x).target)
    (hKv : K v = arcParametrization L p x '' Metric.closedBall (arcParameter L x) δ)
    (right : Bool)
    (hport : angularProjection L p a.component a.interval.upper =
      arcParametrization L p x (arcSquarePort x δ right)) : right = false :=
  Bool.eq_false_iff.mpr fun hr =>
    have hp : angularProjection L p a.component a.interval.upper =
        arcParametrization L p x (arcSquarePort x δ true) := by simpa only [hr] using hport
    have hhi : a.interval.upper ∈ Icc a.interval.lower a.interval.upper :=
      right_mem_Icc.mpr a.interval.lower_lt_upper.le
    have hsource := a.arcSquareSource_eq_of_attachment hhi x δ true hp
    (exists_arc_squarePort_sides L p x hδ htarget 0).elim fun ε hε =>
      let s := min ε (a.interval.upper - a.interval.lower) / 2
      have hs : 0 < s ∧ s < ε ∧ s < a.interval.upper - a.interval.lower :=
        ⟨half_pos (lt_min hε.1 (sub_pos.mpr a.interval.lower_lt_upper)),
          (half_lt_self (lt_min hε.1 (sub_pos.mpr a.interval.lower_lt_upper))).trans_le
            (min_le_left _ _),
          (half_lt_self (lt_min hε.1 (sub_pos.mpr a.interval.lower_lt_upper))).trans_le
            (min_le_right _ _)⟩
      have hinside : arcParametrization L p x (arcSquarePort x (δ - s) true) ∈
          interior (K v) := by
        simpa only [arcSquarePort_eq_squarePort, ↓reduceIte, ← hKv]
          using (hε.2 s ⟨hs.1, hs.2.1⟩).1
      have hmove : arcParametrization L p x (arcSquarePort x (δ - s) true) =
          angularProjection L p x.1 ((arcSquarePort x δ true).1 + -s) := by
        simpa only [↓reduceIte, ← sub_eq_add_neg] using
          arcSquarePort_motion (p := p) x δ (-s) true
      have heq : arcParametrization L p x (arcSquarePort x (δ - s) true) =
          angularProjection L p a.component (a.interval.upper - s) := by
        simpa only [← sub_eq_add_neg] using hmove.trans
          (angularProjection_regularPort (p := p) x δ true
            (i := a.component) (t := a.interval.upper) hsource (-s))
      have ht : a.interval.upper - s ∈ Icc a.interval.lower a.interval.upper :=
        by constructor <;> linarith [hs.1, hs.2.2]
      a.closed_outside_interior v _ ht
        (show angularProjection L p a.component (a.interval.upper - s) ∈ interior (K v) from
          heq ▸ hinside)

/-- At an exterior endpoint the regular right-port indicator is exactly
the opposite of its original final-end indicator
(F l.1189–1195, 1272–1275). -/
theorem regularPort_eq_end (x : Parameter L) {v : projectionVertices L p} {δ : ℝ}
    (hδ : 0 < δ)
    (htarget : Metric.closedBall (arcParameter L x) δ ⊆ (arcCoordinates L p x).target)
    (hKv : K v = arcParametrization L p x '' Metric.closedBall (arcParameter L x) δ)
    (right endPoint : Bool)
    (hport : (exteriorPort (a, endPoint)).val =
      arcParametrization L p x (arcSquarePort x δ right)) : right = !endPoint :=
  Bool.rec (motive := fun e => (exteriorPort (a, e)).val =
      arcParametrization L p x (arcSquarePort x δ right) → right = !e)
    (fun hp => a.regularPort_initial x hδ htarget hKv right hp)
    (fun hp => a.regularPort_final x hδ htarget hKv right hp) endPoint hport

/-- The exact common physical port determines the opposite checkerboard
incidence of the regular piece and its original exterior interval.
An outgoing regular end has exterior indicator false
(F l.1189–1195, 1272–1275). -/
theorem checkerboardExteriorPortEquiv_regular (x : Parameter L)
    {v : projectionVertices L p} {δ : ℝ} (hδ : 0 < δ)
    (htarget : Metric.closedBall (arcParameter L x) δ ⊆ (arcCoordinates L p x).target)
    (hKv : K v = arcParametrization L p x '' Metric.closedBall (arcParameter L x) δ)
    (htrace : ∀ u ∈ Metric.closedBall (arcParameter L x) δ,
      arcParametrization L p x u ∈ range (projectedPoint L p) ↔ u.2 = 0)
    (right endPoint : Bool)
    (hport : (exteriorPort (a, endPoint)).val =
      arcParametrization L p x (arcSquarePort x δ right)) :
    checkerboardExteriorPortEquiv
        (a, xor right (regularCheckerboardForward x hδ htrace)) =
      exteriorPort (a, endPoint) :=
  let t := if endPoint then a.interval.upper else a.interval.lower
  have ht : t ∈ Icc a.interval.lower a.interval.upper :=
    Bool.rec (motive := fun e => (if e then a.interval.upper else a.interval.lower) ∈
        Icc a.interval.lower a.interval.upper)
      (left_mem_Icc.mpr a.interval.lower_lt_upper.le)
      (right_mem_Icc.mpr a.interval.lower_lt_upper.le) endPoint
  have hext : (exteriorPort (a, endPoint)).val = angularProjection L p a.component t :=
    Bool.rec (motive := fun e => (exteriorPort (a, e)).val = angularProjection L p a.component
      (if e then a.interval.upper else a.interval.lower)) rfl rfl endPoint
  have hf := a.checkerboardForward_at_regular ht x hδ htarget htrace right
    (hext.symm.trans hport)
  have hb := a.regularPort_eq_end x hδ htarget hKv right endPoint hport
  have hfinite : ∀ f r e : Bool, r = !e →
      (if f then Equiv.refl Bool else Equiv.boolNot) (xor r f) = e := by decide
  have horder : a.checkerboardEndOrder (xor right (regularCheckerboardForward x hδ htrace)) =
      endPoint := by
    simpa only [checkerboardEndOrder, hf] using
      hfinite (regularCheckerboardForward x hδ htrace) right endPoint hb
  congrArg (fun e : Bool => exteriorPort (a, e)) horder

end ExteriorArc

variable (x : Parameter L) {v : projectionVertices L p} {δ : ℝ}
    (hδ : 0 < δ)
    (htarget : Metric.closedBall (arcParameter L x) δ ⊆ (arcCoordinates L p x).target)
    (hKv : K v = arcParametrization L p x '' Metric.closedBall (arcParameter L x) δ)

/-- Either original physical regular port, as an element of the actual
whole-square port set (F l.1189–1195, 1272–1275). -/
def regularSquarePort (right : Bool) : squarePorts L p K :=
  ⟨arcParametrization L p x (arcSquarePort x δ right), mem_iUnion.mpr ⟨v,
    hKv.symm ▸ ((frontier_arc_square L p x hδ htarget).symm ▸
      ⟨_, ((square_boundary_axes (arcParameter L x) hδ _).mpr
        ⟨if right then 0 else 2, (arcSquarePort_eq_squarePort x δ right).symm⟩).1, rfl⟩),
    ⟨_, (arcParametrization_axis L p x (arcSquarePort x δ right).1).symm⟩⟩⟩

/-- Select the original exterior interval at each physical regular port
using the already proved blue endpoint bijection
(F l.1189–1195, 1272–1275). -/
def regularExteriorEnd (right : Bool) :
    ExteriorArc (K := K) (hK := hK) (hdisj := hdisj) × Bool :=
  exteriorPortEquiv.symm (regularSquarePort x hδ htarget hKv right)

/-- Selection retains the original regular port exactly
(F l.1189–1195, 1272–1275). -/
theorem exteriorPort_regularExteriorEnd (right : Bool) :
    exteriorPort (regularExteriorEnd (hK := hK) (hdisj := hdisj) x hδ htarget hKv right) =
      regularSquarePort x hδ htarget hKv right :=
  exteriorPortEquiv.apply_symm_apply _

/-- Both physical regular ports have exactly the opposite checkerboard
incidence in their selected exterior intervals. The outgoing regular
port is right = regularCheckerboardForward
(F l.1189–1195, 1272–1275). -/
theorem exteriorWebPort_regular
    (htrace : ∀ u ∈ Metric.closedBall (arcParameter L x) δ,
      arcParametrization L p x u ∈ range (projectedPoint L p) ↔ u.2 = 0)
    (right : Bool) :
    let a := (regularExteriorEnd (hK := hK) (hdisj := hdisj) x hδ htarget hKv right).1
    exteriorWebPort (a, xor right (regularCheckerboardForward x hδ htrace)) =
      regularSquarePort x hδ htarget hKv right :=
  let e := regularExteriorEnd (hK := hK) (hdisj := hdisj) x hδ htarget hKv right
  let he := exteriorPort_regularExteriorEnd (hK := hK) (hdisj := hdisj)
    x hδ htarget hKv right
  (e.1.checkerboardExteriorPortEquiv_regular x hδ htarget hKv htrace right e.2
    (congrArg Subtype.val he)).trans he

/-- The entire regular piece retains the exact selected physical
exterior attachments (F l.1189–1195, 1272–1275). -/
theorem regularPieceArc_exterior
    (htrace : ∀ u ∈ Metric.closedBall (arcParameter L x) δ,
      arcParametrization L p x u ∈ range (projectedPoint L p) ↔ u.2 = 0)
    (right : Bool) :
    let a := (regularExteriorEnd (hK := hK) (hdisj := hdisj) x hδ htarget hKv right).1
    regularPieceArc (p := p) x δ (if right then 1 else 0) =
      (exteriorWebPort (a, xor right (regularCheckerboardForward x hδ htrace))).val :=
  (regularPieceArc_endpoint x δ right).trans
    (congrArg Subtype.val (exteriorWebPort_regular (hK := hK) (hdisj := hdisj)
      x hδ htarget hKv htrace right)).symm

end ExoticS4.Movie.SmoothSphericalCrossings
