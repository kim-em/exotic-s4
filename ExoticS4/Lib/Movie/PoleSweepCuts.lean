/-
Assemble signed readings at the intermediate closure (F l.590–598,
MWW Lemma 4.11 and §3.2, (3.1)).
-/
module

public import ExoticS4.Lib.Movie.CollarTurn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Signed identification of the two parts of a collar turn

Both halves of the actual movie are compared with their corresponding K.7
transfers in the same evaluator. The identification at the intermediate
closure occurs once forward and once backward.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

namespace PolePlacement

/-- The punctured coordinates for the straight strand in the positive
meridian model of MWW Lemma 4.11. The coordinates are horizontal position,
vertical position and depth toward the viewer. The pole has normal
coordinates `r (cos (2πt), sin (2πt))`. -/
def meridianArc (r u t : ℝ) : ℝ × ℝ × ℝ :=
  let angle := 2 * Real.pi * t
  let d := u ^ 2 + r ^ 2
  (r * Real.cos angle / d, u / d, r * Real.sin angle / d)

/-- Subtract the pole before inversion. In these coordinates the fixed
change of axes after inversion is `(x,y,z) ↦ (-y,x,-z)`, with determinant
`-1`, so the composite with inversion preserves orientation. -/
theorem meridianArc_eq_inversion (r u t : ℝ) :
    let angle := 2 * Real.pi * t
    let y := (u, -r * Real.cos angle, -r * Real.sin angle)
    let d := y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2
    meridianArc r u t = (-y.2.1 / d, y.1 / d, -y.2.2 / d) := by
  have hd : u ^ 2 + (r * Real.cos (2 * Real.pi * t)) ^ 2 +
      (r * Real.sin (2 * Real.pi * t)) ^ 2 = u ^ 2 + r ^ 2 := by
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  simp [meridianArc, hd]

/-- On the common boundary plane the three cuts are right, left, right, in
that order. The endpoint at the join is shared by the two parts. -/
theorem meridianArc_cuts (r u : ℝ) :
    meridianArc r u 0 = (r / (u ^ 2 + r ^ 2), u / (u ^ 2 + r ^ 2), 0) ∧
      meridianArc r u (1 / 2) = (-r / (u ^ 2 + r ^ 2), u / (u ^ 2 + r ^ 2), 0) ∧
      meridianArc r u 1 = meridianArc r u 0 := by
  simp [meridianArc, show 2 * Real.pi * (2 : ℝ)⁻¹ = Real.pi by ring,
    Real.cos_two_pi, Real.sin_two_pi]

/-- The first open half of the meridian carries the active arc in front. -/
theorem meridianArc_front {r u t : ℝ} (hr : 0 < r) (ht : t ∈ Set.Ioo 0 (1 / 2)) :
    0 < (meridianArc r u t).2.2 := by
  have hp : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hsin := Real.sin_pos_of_pos_of_lt_pi (mul_pos hp ht.1)
    (by linarith [mul_lt_mul_of_pos_left ht.2 hp])
  exact div_pos (mul_pos hr hsin) (by positivity)

/-- The second open half carries the arc behind. Its endpoint order is the
reverse of the back transfer in MWW (3.1). -/
theorem meridianArc_behind {r u t : ℝ} (hr : 0 < r) (ht : t ∈ Set.Ioo (1 / 2) 1) :
    (meridianArc r u t).2.2 < 0 := by
  have hp : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hsin : Real.sin (2 * Real.pi * t) < 0 := by
    rw [show 2 * Real.pi * t = (2 * Real.pi * t - Real.pi) + Real.pi by ring,
      Real.sin_add_pi, neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [mul_lt_mul_of_pos_left ht.1 hp])
      (by linarith [mul_lt_mul_of_pos_left ht.2 hp])
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hr hsin) (by positivity)

end PolePlacement

open CategoryTheory ExoticS4.Gl2.Tangle

variable {R : Type*} [CommRing R] {P : ExoticS4.Gl2.Pigments R}
  {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}
  (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))

/-- F l.590–598 and MWW (3.1). Two signed geometric comparisons at the cut
give the comparison with front followed by reversed back. The common
middle identification, including its framing normalization, cancels. -/
theorem collarTurn_realizes_sweep_of_cut {D E : Diagram P k Empty}
    (turn : Gl2.Tangle.Movie Event D D) (front : Gl2.Tangle.Movie Event D E)
    (undoBack : Gl2.Tangle.Movie Event E D)
    (sweep : SweepAround.TransferPair Event)
    (outer : Cx.HEquiv D.complex sweep.right.complex)
    (middle : Cx.HEquiv E.complex sweep.left.complex)
    (cut : Cx.Homotopic (turn.map eventMap) ((front.then undoBack).map eventMap))
    (front_read : Cx.Homotopic (front.map eventMap)
      (outer.hom ≫ sweep.front.map eventMap ≫ middle.inv))
    (undoBack_read : Cx.Homotopic (undoBack.map eventMap)
      (middle.hom ≫ sweep.undoBack.map eventMap ≫ outer.inv)) :
    Cx.Homotopic (turn.map eventMap) (outer.hom ≫ sweep.loop.map eventMap ≫ outer.inv) := by
  have hRead := (front_read.comp_left (undoBack.map eventMap)).trans
    (undoBack_read.comp_right (outer.hom ≫ sweep.front.map eventMap ≫ middle.inv))
  have hMiddle := (middle.inv_hom.comp_left (sweep.undoBack.map eventMap ≫ outer.inv)).comp_right
    (outer.hom ≫ sweep.front.map eventMap)
  have hJoined : Cx.Homotopic ((front.then undoBack).map eventMap)
      (outer.hom ≫ sweep.front.map eventMap ≫ (middle.inv ≫ middle.hom) ≫
        sweep.undoBack.map eventMap ≫ outer.inv) := by
    simpa only [Gl2.Tangle.Movie.map_then, Category.assoc] using hRead
  exact cut.trans (hJoined.trans (by
    simpa only [SweepAround.TransferPair.loop, Gl2.Tangle.Movie.map_then,
      Category.assoc, Category.id_comp] using hMiddle))

end ExoticS4.Movie
