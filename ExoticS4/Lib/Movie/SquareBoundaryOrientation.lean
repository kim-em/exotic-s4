/- Clockwise sides of a square in the projection plane (F l.1189–1195, 1272–1275). -/
module

public import ExoticS4.Lib.Movie.PlanarJacobian
public import ExoticS4.Lib.Movie.SmoothProjectionSquares

/-!
# Clockwise square boundary

Each side is parametrized through its axis port. Its tangent and outward vector
have negative oriented area. This convention is clockwise, as required by the
existing `DiagramBoundary`, rather than induced boundary orientation.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti
open scoped ContDiff Manifold Topology

/-- The outward coordinate vectors of the right, bottom, left and top
sides (F l.1189–1195, 1272–1275). -/
def squareOutward : Fin 4 → ℝ × ℝ := ![(1, 0), (0, -1), (-1, 0), (0, 1)]

/-- Clockwise tangent vectors on those same four sides
(F l.1189–1195, 1272–1275). -/
def squareClockwiseTangent : Fin 4 → ℝ × ℝ := ![(0, -1), (-1, 0), (0, 1), (1, 0)]

/-- A full side, with its port at parameter zero and corners at `±δ`
(F l.1189–1195, 1272–1275). -/
def squareSide (a : ℝ × ℝ) (δ : ℝ) (j : Fin 4) (s : ℝ) : ℝ × ℝ :=
  a + δ • squareOutward j + s • squareClockwiseTangent j

/-- The middle of every side is exactly its labelled physical coordinate
port (F l.1189–1195, 1272–1275). -/
theorem squareSide_zero (a : ℝ × ℝ) (δ : ℝ) (j : Fin 4) :
    squareSide a δ j 0 = squarePort a δ j := by
  fin_cases j <;> ext <;> simp [squareSide, squareOutward, squarePort, sub_eq_add_neg]

/-- Each side has its prescribed clockwise derivative
(F l.1189–1195, 1272–1275). -/
theorem hasDerivAt_squareSide (a : ℝ × ℝ) (δ : ℝ) (j : Fin 4) (s : ℝ) :
    HasDerivAt (squareSide a δ j) (squareClockwiseTangent j) s := by
  change HasDerivAt (fun t : ℝ => a + δ • squareOutward j + t • squareClockwiseTangent j) _ s
  simpa only [Pi.add_def, id_eq, zero_add, one_smul] using
    (hasDerivAt_const s (a + δ • squareOutward j)).add
      ((hasDerivAt_id s).smul_const (squareClockwiseTangent j))

/-- The outward vector followed by the clockwise tangent has negative
area on all four sides (F l.1189–1195, 1272–1275). -/
theorem crossingDet_square_outward_tangent (j : Fin 4) :
    crossingDet (squareOutward j) (squareClockwiseTangent j) = -1 := by
  fin_cases j <;> norm_num [squareOutward, squareClockwiseTangent, crossingDet]

/-- Successive sides meet at their common corner, in the same clockwise
order as the ports (F l.1189–1195, 1272–1275). -/
theorem squareSide_corner (a : ℝ × ℝ) (δ : ℝ) (j : Fin 4) :
    squareSide a δ j δ = squareSide a δ (j + 1) (-δ) := by
  fin_cases j <;> ext <;> simp [squareSide, squareOutward, squareClockwiseTangent]

/-- Every point between the two corners lies on the actual square
boundary (F l.1189–1195, 1272–1275). -/
theorem squareSide_mem_sphere (a : ℝ × ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (j : Fin 4) {s : ℝ} (hs : |s| ≤ δ) :
    squareSide a δ j s ∈ Metric.sphere a δ := by
  simp only [Metric.mem_sphere, Prod.dist_eq, Real.dist_eq]
  fin_cases j <;> simp [squareSide, squareOutward, squareClockwiseTangent,
    sub_eq_add_neg, add_assoc, abs_of_nonneg hδ, max_eq_left hs, max_eq_right hs]

/-- Reversing clockwise port order fixes the right and left ports and
exchanges the top and bottom ones (F l.1189–1195, 1272–1275). -/
def reverseSquarePorts : Equiv.Perm (Fin 4) where
  toFun := ![0, 3, 2, 1]
  invFun := ![0, 3, 2, 1]
  left_inv := by decide
  right_inv := by decide

/-- Reflection also reverses which of the four sectors follows a port
(F l.1189–1195, 1272–1275). -/
def reverseSquareSectors : Equiv.Perm (Fin 4) where
  toFun := ![3, 2, 1, 0]
  invFun := ![3, 2, 1, 0]
  left_inv := by decide
  right_inv := by decide

/-- Every boundary point belongs to one of the four closed sides
(F l.1189–1195, 1272–1275). -/
theorem exists_squareSide_of_mem_sphere (a : ℝ × ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    {u : ℝ × ℝ} (hu : u ∈ Metric.sphere a δ) :
    ∃ (j : Fin 4) (s : ℝ), |s| ≤ δ ∧ squareSide a δ j s = u := by
  simp only [Metric.mem_sphere, Prod.dist_eq, Real.dist_eq] at hu
  have hx : |u.1 - a.1| ≤ δ := (le_max_left _ _).trans_eq hu
  have hy : |u.2 - a.2| ≤ δ := (le_max_right _ _).trans_eq hu
  exact (max_choice |u.1 - a.1| |u.2 - a.2|).elim
    (fun hxδ => ((abs_eq hδ).mp (hxδ.symm.trans hu)).elim
      (fun he => ⟨0, a.2 - u.2, by simpa only [abs_sub_comm] using hy,
        by apply Prod.ext <;>
          dsimp [squareSide, squareOutward, squareClockwiseTangent] <;> linarith⟩)
      (fun he => ⟨2, u.2 - a.2, hy,
        by apply Prod.ext <;>
          dsimp [squareSide, squareOutward, squareClockwiseTangent] <;> linarith⟩))
    (fun hyδ => ((abs_eq hδ).mp (hyδ.symm.trans hu)).elim
      (fun he => ⟨3, u.1 - a.1, hx,
        by apply Prod.ext <;>
          dsimp [squareSide, squareOutward, squareClockwiseTangent] <;> linarith⟩)
      (fun he => ⟨1, a.1 - u.1, by simpa only [abs_sub_comm] using hx,
        by apply Prod.ext <;>
          dsimp [squareSide, squareOutward, squareClockwiseTangent] <;> linarith⟩))

end ExoticS4.Movie.SmoothSphericalCrossings
