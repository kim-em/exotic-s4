/- Transverse curves into adjacent square sectors (F l.1189–1195, 1272–1275). -/
module

public import ExoticS4.Lib.Movie.SmoothCrossingBoundary

/-!
# Curves from each port into its adjacent sectors

The incoming blue arrow selects the following clockwise sector for the left
side; the outgoing blue arrow selects the preceding sector. These explicit
curves enter those sectors while retaining positive transverse orientation.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti Topology
open scoped ContDiff Manifold

/-- A curve from the physical coordinate port into its left sector for
the prescribed original blue arrow. The parameter is positive inward
(F l.1189–1195, 1272–1275). -/
def squareLeftSectorCurve (a : ℝ × ℝ) (δ : ℝ) (j : Fin 4)
    (incoming : Bool) (h : ℝ) : ℝ × ℝ :=
  a + (δ - h) • squareOutward j +
    (if incoming then h else -h) • squareClockwiseTangent j

/-- The transverse velocity of this curve (F l.1189–1195, 1272–1275). -/
def squareLeftSectorVelocity (j : Fin 4) (incoming : Bool) : ℝ × ℝ :=
  -squareOutward j + (if incoming then (1 : ℝ) else -1) • squareClockwiseTangent j

/-- Each sector curve starts at the same original port
(F l.1189–1195, 1272–1275). -/
theorem squareLeftSectorCurve_zero (a : ℝ × ℝ) (δ : ℝ) (j : Fin 4) (incoming : Bool) :
    squareLeftSectorCurve a δ j incoming 0 = squarePort a δ j := by
  simpa only [squareLeftSectorCurve, squareSide, sub_zero, neg_zero, ite_self, zero_smul, add_zero]
    using squareSide_zero a δ j

/-- The explicit sector curves are differentiable with the indicated
transverse velocity (F l.1189–1195, 1272–1275). -/
theorem hasDerivAt_squareLeftSectorCurve (a : ℝ × ℝ) (δ : ℝ) (j : Fin 4)
    (incoming : Bool) :
    HasDerivAt (squareLeftSectorCurve a δ j incoming)
      (squareLeftSectorVelocity j incoming) 0 :=
  Bool.rec
    (show HasDerivAt (fun h : ℝ => a + (δ - h) • squareOutward j +
        (-h) • squareClockwiseTangent j)
        (-squareOutward j + (-1 : ℝ) • squareClockwiseTangent j) 0 from
      by simpa [Pi.add_def, Pi.neg_def] using
      ((hasDerivAt_const 0 a).add (((hasDerivAt_id (0 : ℝ)).const_sub δ).smul_const
        (squareOutward j))).add ((hasDerivAt_id (0 : ℝ)).neg.smul_const (squareClockwiseTangent j)))
    (show HasDerivAt (fun h : ℝ => a + (δ - h) • squareOutward j +
        h • squareClockwiseTangent j)
        (-squareOutward j + (1 : ℝ) • squareClockwiseTangent j) 0 from
      by simpa [Pi.add_def, Pi.neg_def] using
      ((hasDerivAt_const 0 a).add (((hasDerivAt_id (0 : ℝ)).const_sub δ).smul_const
        (squareOutward j))).add
          ((hasDerivAt_id (0 : ℝ)).smul_const (squareClockwiseTangent j))) incoming

/-- A blue incoming arrow selects the following sector; a blue outgoing
arrow selects the preceding sector (F l.1189–1195, 1272–1275). -/
theorem squareLeftSectorCurve_mem (a : ℝ × ℝ) {δ h : ℝ} (j : Fin 4)
    (incoming : Bool) (hh : h ∈ Ioo 0 δ) :
    squareLeftSectorCurve a δ j incoming h ∈
      squareSector a δ (if incoming then j else j + 3) := by
  cases incoming <;> fin_cases j <;>
    simp [squareLeftSectorCurve, squareSector, squareOutward, squareClockwiseTangent] <;> grind

/-- The positive blue tangent and the sector-curve velocity have positive
area in the oriented coordinate plane (F l.1189–1195, 1272–1275). -/
theorem crossingDet_squareLeftSectorVelocity (j : Fin 4) (incoming : Bool) :
    crossingDet ((if incoming then (-1 : ℝ) else 1) • squareOutward j)
      (squareLeftSectorVelocity j incoming) = 1 := by
  cases incoming <;> fin_cases j <;>
    norm_num [crossingDet, squareOutward, squareClockwiseTangent, squareLeftSectorVelocity]

/-- The radial position of the same coordinate port
(F l.1189–1195, 1272–1275). -/
theorem squarePort_eq_add_smul (a : ℝ × ℝ) (δ : ℝ) (j : Fin 4) :
    squarePort a δ j = a + δ • squareOutward j := by
  simpa only [squareSide, zero_smul, add_zero] using (squareSide_zero a δ j).symm

/-- The original angular port motion is radial, with its indicated sign
(F l.1189–1195, 1272–1275). -/
theorem hasDerivAt_squarePort_radial (a : ℝ × ℝ) (δ σ : ℝ) (j : Fin 4) :
    HasDerivAt (fun s => squarePort a (δ + σ * s) j) (σ • squareOutward j) 0 :=
  (funext (fun s => squarePort_eq_add_smul a (δ + σ * s) j)).symm ▸
    (show HasDerivAt (fun s : ℝ => a + (δ + σ * s) • squareOutward j)
      (σ • squareOutward j) 0 from by
        simpa [Pi.add_def] using (hasDerivAt_const (0 : ℝ) a).add
          ((((hasDerivAt_id (0 : ℝ)).const_mul σ).const_add δ).smul_const (squareOutward j)))

end ExoticS4.Movie.SmoothSphericalCrossings
