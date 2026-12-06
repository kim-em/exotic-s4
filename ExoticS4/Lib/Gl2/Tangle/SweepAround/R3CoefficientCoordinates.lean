/- Interpret MWW (3.3)–(3.4), lines 624–694, in the actual shaded coordinates. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3CoefficientData
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreePivots

/-!
# Actual web coordinates for the coefficient calculation

The computed colour extensions use the same cuts and admissibility as the
resolved webs. At the circle vertex the extension is the one used by the
actual subdivision cylinder.
-/

public section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree.SweepCoefficients

/-- The boundary labels in the computation are exactly the outgoing cuts of
the actual resolution, with their inherited order. -/
theorem cut_eq_out (w : Bool) (x : SweepResolution) (c : Fin 3) :
    cut c = (resolution w x.1.1 x.1.2 x.2).out c :=
  (resolution_out w x.1.1 x.1.2 x.2 c).symm

theorem cutLabel_cut (c : Fin 3) : cutLabel (cut c) = some c := by
  decide +revert

/-- The extension in the coefficient computation restricts to the specified
boundary colouring, including on the circle resolution. -/
theorem colour_cut (w : Bool) (x b : SweepResolution) (t : Bool) (c : Fin 3) :
    colour w x b t (cut c) = bit b c := by
  simp [colour, traceCut, cutLabel_cut]

private theorem colour_next_eq (w : Bool) (x b : SweepResolution) (t : Bool) (p : Arcs)
    (hp : cutLabel p = none) : colour w x b t (next w x p) = colour w x b t p := by
  obtain ⟨⟨a, b₁⟩, c⟩ := x
  obtain ⟨⟨d, e⟩, f⟩ := b
  decide +revert

/-- Every colouring in the finite check is an admissible state on the actual
nine-arc web. -/
theorem colour_adm (w : Bool) (x b : SweepResolution) (t : Bool) :
    (resolution w x.1.1 x.1.2 x.2).Adm (colour w x b t) := by
  intro p hp
  rw [resolution_next]
  apply colour_next_eq
  cases h : cutLabel p with
  | none => rfl
  | some c =>
    have hcut (p : Arcs) (c : Fin 3) : cutLabel p = some c → cut c = p := by
      decide +revert
    exact (hp ⟨c, (cut_eq_out w x c).symm.trans (hcut p c h)⟩).elim

/-- The two colourings used to sum a split-circle term are the colour
extensions of the actual subdivision cylinder of the `101` vertex. -/
theorem colour_circle (w : Bool) (b : SweepResolution) (t : Bool) :
    colour w circleResolution b t = circleExpand w (Web.extend t (bit b)) := by
  funext p
  obtain ⟨⟨a, b⟩, c⟩ := b
  decide +revert

variable {R : Type*} [CommRing R]

/-- Interpret the Gaussian-integer coefficients in the pigment ring by sending
`i` to the ratio of the two actual pigment units. -/
def pigmentHom (P : Pigments R) : Coeff →+* R :=
  Zsqrtd.lift ⟨(P.r true : R) * (↑((P.r false)⁻¹) : R), by
    have h : (P.r false : R) * (↑((P.r false)⁻¹) : R) = 1 := Units.mul_inv _
    calc
      _ = (P.r true : R) ^ 2 * (↑((P.r false)⁻¹) : R) ^ 2 := by ring
      _ = -((P.r false : R) * (↑((P.r false)⁻¹) : R)) ^ 2 := by
        have hs : (P.r true : R) ^ 2 = -((P.r false : R) ^ 2) := by
          linear_combination P.sq_add_sq
        rw [hs, mul_pow, neg_mul]
      _ = _ := by simp [h]⟩

/-- The phase certified in the computation is the phase in the comparison of
actual resolution matrices. -/
theorem pigmentHom_phase (P : Pigments R) (x y : State) :
    pigmentHom P (phase x y) = sweepExternalPhase (R := R) x.resolution y.resolution := by
  simp [phase, sweepExternalPhase, SweepAround.riiSign]

end ExoticS4.Gl2.Tangle.ReidemeisterThree.SweepCoefficients
