/- The actual T1 crossing in the mirrored GM.1 convention. -/
module

public import ExoticS4.Lib.Movie.FramedExceptionalCatalogue
public import ExoticS4.Lib.Gl2.Tangle.Movie.R10RightEvents

/-!
# Crossing sign at the framed MM13 endpoint

Use the framed branch-at-height-saddle sheet and exchange its two planar
coordinates, as for the GM.1 recuts. The scale can be arbitrarily small.
This tests the literal projection, depth order and crossing used in T1
against the signed curl templates of F 1272–1283, before choosing phases.
-/

@[expose] public noncomputable section

namespace ExoticS4.Spikes.R10CrossingSign

set_option backward.isDefEq.respectTransparency false

open Movie Movie.ExceptionalModel Movie.ExceptionalQuadruple

/-- The right branch of the height 4r² still at movie parameter −5r.
The hyperbola has (2x+5r+2w)(2x+5r−2w) = 9r². -/
def source (r z : ℝ) : Plane :=
  (r / 4 * (z + 9 / z - 10), r / 4 * (z - 9 / z))

/-- The lifted still on the catalogued framed sheet. Its depth is the
second source coordinate. -/
def lift (r z : ℝ) : FlagAmbientSpace :=
  (charts .branchAtHeightSaddle ()).sheet (-5 * r) (0 : Fin 1) (source r z)

/-- The parametrized branch lies on the zero section of the actual GM
normal tube, at the specified point of its original source. -/
theorem framed_center (r z : ℝ) :
    let M := Charts.framed .branchAtHeightSaddle () (0 : Fin 1)
    M.tube (-5 * r) (M.source (source r z), 0) = lift r z :=
  (Charts.framed .branchAtHeightSaddle () (0 : Fin 1)).center _ _

/-- The GM.1 mirrored plane, the same coordinate exchange as
`MM7Endpoints.Scene.mirror`. The depth coordinate is retained. -/
def drawing (r z : ℝ) : Plane := ((lift r z).1.2.1, (lift r z).1.1)

/-- All points in this parametrization are on one time level, strictly
between the branch and saddle levels when r is positive. -/
theorem time_level (r z : ℝ) (hz : z ≠ 0) : (lift r z).1.2.2 = 4 * r ^ 2 := by
  change (source r z).2 ^ 2 + (-1) * (source r z).1 ^ 2 + (-5 * r) * (source r z).1 = _
  dsimp only [source]
  field_simp
  ring

/-- The two crossing preimages have opposite depths; the tip between them
lies to the west of the crossing, exactly as in the right T1 placement. -/
theorem crossing_and_tip (r : ℝ) :
    drawing r 9 = (0, 0) ∧ drawing r 1 = (0, 0) ∧
    (lift r 9).2 = 2 * r ∧ (lift r 1).2 = -2 * r ∧ drawing r 3 = (-r, 0) := by
  have p (z : ℝ) : drawing r z = ((source r z).1, (source r z).1 * (source r z).2) := rfl
  have w (z : ℝ) : (lift r z).2 = (source r z).2 := rfl
  norm_num [p, w, source]
  ring_nf

/-- The loop segment stays to the west between the two crossing preimages. -/
theorem lobe_west (r z : ℝ) (hr : 0 < r) (h1 : 1 < z) (h9 : z < 9) :
    (drawing r z).1 < 0 := by
  change r / 4 * (z + 9 / z - 10) < 0
  apply mul_neg_of_pos_of_neg (by positivity)
  have hz : 0 < z := by linarith
  field_simp
  nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr h1) (sub_neg.mpr h9)]

private theorem source_deriv (r z : ℝ) (hz : z ≠ 0) :
    HasDerivAt (fun v => (source r v).1) (r / 4 * (1 - 9 / z ^ 2)) z ∧
    HasDerivAt (fun v => (source r v).2) (r / 4 * (1 + 9 / z ^ 2)) z := by
  have h := (hasDerivAt_const z (9 : ℝ)).div (hasDerivAt_id z) hz
  constructor
  · convert (((hasDerivAt_id z).add h).sub_const 10).const_mul (r / 4) using 1 <;>
      simp [source]; ring_nf; simp
  · convert ((hasDerivAt_id z).sub h).const_mul (r / 4) using 1 <;>
      simp [source]; ring_nf; simp

/-- The parameter runs in increasing blue depth on the entire positive branch. -/
theorem depth_increases (r z : ℝ) (hr : 0 < r) (hz : 0 < z) :
    0 < deriv (fun v => (lift r v).2) z := by
  change 0 < deriv (fun v => (source r v).2) z
  rw [(source_deriv r z hz.ne').2.deriv]
  positivity

private theorem drawing_deriv (r z : ℝ) (hz : z ≠ 0) :
    let p := source r z
    let dx := r / 4 * (1 - 9 / z ^ 2)
    let dw := r / 4 * (1 + 9 / z ^ 2)
    HasDerivAt (drawing r) (dx, dx * p.2 + p.1 * dw) z :=
  (source_deriv r z hz).1.prodMk ((source_deriv r z hz).1.mul (source_deriv r z hz).2)

/-- The overpass-first determinant of the actual mirrored curve. -/
theorem mirrored_det (r : ℝ) :
    planarDet (deriv (drawing r) 9) (deriv (drawing r) 1) = 16 * r ^ 3 / 9 := by
  rw [(drawing_deriv r 9 (by norm_num)).deriv, (drawing_deriv r 1 (by norm_num)).deriv]
  norm_num [source, planarDet]
  ring

/-- Both parameter tangents follow increasing depth for r positive.
The overpass comes first in GM.1's determinant. The depth-reversed
placement exchanges the arguments and has the opposite sign. -/
theorem mirrored_sign (r : ℝ) (hr : 0 < r) :
    0 < planarDet (deriv (drawing r) 9) (deriv (drawing r) 1) ∧
      planarDet (deriv (drawing r) 1) (deriv (drawing r) 9) < 0 := by
  rw [(drawing_deriv r 9 (by norm_num)).deriv, (drawing_deriv r 1 (by norm_num)).deriv]
  constructor <;> norm_num [source, planarDet] <;> nlinarith [pow_pos hr 3]

open Gl2.Tangle Gl2.Tangle.FoamCat Gl2.Tangle.MovieMove

variable {R : Type} [CommRing R] [Nontrivial R] {P : Gl2.Pigments R}
  {k : Type} [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Even on the raw coefficient matrices, no global scalar changes the
right chart's decorated cup into the undotted positive R1 insertion. -/
theorem no_scalar_cup (c : R) :
    ¬ ∀ s t : Bool,
      (RI.positiveInsertion (P := P) (k := k)).val (RI.strandState s) (RI.circleState s t) =
        c * (R10.RightEvents.decoratedCup (curlCore (P := P) (k := k)) ()).val
          (RI.strandState s) (RI.circleState s t) := by
  intro h
  have eq := h false false
  rw [R10.RightEvents.decoratedCup_eq, R10.insert_core, RI.negativeInsertion_equal_zero,
    RI.positiveInsertion_entry, mul_zero] at eq
  exact Units.ne_zero _ eq

/-- On the surviving opposite-pigment entries, the ratio would have to
be r_true² at one state and r_false² at the other. These are opposite
units, so even an arbitrary common rescaling fails in the fixed collar. -/
theorem no_scalar_survivors (c : R) :
    ¬ ∀ s : Bool,
      c * (RI.positiveInsertion (P := P) (k := k)).val
        (RI.strandState s) (RI.circleState s (!s)) =
      (R10.RightEvents.decoratedCup (curlCore (P := P) (k := k)) ()).val
        (RI.strandState s) (RI.circleState s (!s)) := by
  intro h
  have hc (s : Bool) : c = (P.r (!s) : R) ^ 2 := by
    have hs := h s
    rw [RI.positiveInsertion_entry, R10.RightEvents.decoratedCup_eq, R10.insert_core,
      RI.negativeInsertion_entry] at hs
    simpa only [mul_assoc, Units.inv_mul, mul_one, pow_two] using
      congrArg (fun v : R => v * (P.r (!s) : R)) hs
  have he : (P.r true : R) ^ 2 = (P.r false : R) ^ 2 := (hc false).symm.trans (hc true)
  have hz := P.sq_add_sq
  rw [he, ← two_mul] at hz
  exact Invertible.ne_zero (2 : R) (((P.r false).isUnit.pow 2).mul_left_eq_zero.mp hz)

open Classical in
/-- Select the existing shaded R1 insertion entry by the overpass-first
sign of the placed crossing, retaining each map's own quantum source. -/
def placedCupEntry (r : {r : ℝ // 0 < r}) (b t : Bool) : R :=
  if 0 < planarDet (deriv (drawing r) 9) (deriv (drawing r) 1) then
    (RI.positiveInsertion (P := P) (k := k)).val (RI.strandState b) (RI.circleState b t)
  else
    (RI.negativeInsertion (P := P) (k := k)).val (RI.strandState b) (RI.circleState b t)

/-- At the literal framed right curl no common phase on the GM.1 sign-selected cup
gives the proposed right bordered cup on both opposite pigments. -/
theorem placed_obstruction (r : ℝ) (hr : 0 < r) (c : R) :
    ¬ ∀ b : Bool, c * placedCupEntry (P := P) (k := k) ⟨r, hr⟩ b (!b) =
      (R10.RightEvents.decoratedCup (curlCore (P := P) (k := k)) ()).val
        (RI.strandState b) (RI.circleState b (!b)) := by
  simpa only [placedCupEntry, (mirrored_sign r hr).1, ite_true] using
    (no_scalar_survivors (P := P) (k := k) c)

end ExoticS4.Spikes.R10CrossingSign
