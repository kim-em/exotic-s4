import Mathlib.Basic.Sign.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Normal determinant factorizations for the four-plat

Use coordinate order `(x,y,h)` and place the ordered normal pair before the
oriented tangent in the ambient determinant (X, lines 947–961 and 1034–1039).
-/

namespace ExoticS4.KnotBar.Satellite.FourPlat

/-- The ordered normal coordinates to the crossing-circle tangent `(0,1,0)` in
coordinates `(x,y,h)` (X, lines 947–961). -/
def crossingCircleNormal (u : Fin 3 → ℝ) : Fin 2 → ℝ := ![-u 0, u 2]

/-- The ordered normal coordinates to the surviving-strand tangent `(dx,dy,1)` in
coordinates `(x,y,h)` (X, lines 947–961 and 1034–1039). -/
def survivingStrandNormal (dx dy : ℝ) (u : Fin 3 → ℝ) : Fin 2 → ℝ :=
  ![u 0 - dx * u 2, u 1 - dy * u 2]

/-- Factoring out the crossing-circle tangent speed gives the determinant of the
two ordered normal projections (X, lines 947–961). -/
theorem crossingCircleNormal_det (u v : Fin 3 → ℝ) (t : ℝ) :
    (Matrix.of ![u, v, t • ![0, 1, 0]]).transpose.det =
      t * (Matrix.of ![crossingCircleNormal u, crossingCircleNormal v]).transpose.det := by
  simp [Matrix.det_fin_three, Matrix.det_fin_two, crossingCircleNormal, smul_eq_mul]
  ring

/-- Factoring out the surviving-strand tangent speed gives the determinant of the
two ordered normal projections (X, lines 947–961 and 1034–1039). -/
theorem survivingStrandNormal_det (dx dy : ℝ) (u v : Fin 3 → ℝ) (t : ℝ) :
    (Matrix.of ![u, v, t • ![dx, dy, 1]]).transpose.det =
      t * (Matrix.of ![survivingStrandNormal dx dy u,
        survivingStrandNormal dx dy v]).transpose.det := by
  simp [Matrix.det_fin_three, Matrix.det_fin_two, survivingStrandNormal, smul_eq_mul]
  ring

/-- A positive crossing-circle tangent speed preserves the determinant sign
(X, lines 947–961). -/
theorem crossingCircleNormal_det_sign (u v : Fin 3 → ℝ) {t : ℝ} (ht : 0 < t) :
    SignType.sign (Matrix.of ![u, v, t • ![0, 1, 0]]).transpose.det =
      SignType.sign
        (Matrix.of ![crossingCircleNormal u, crossingCircleNormal v]).transpose.det := by
  rw [crossingCircleNormal_det, sign_mul, sign_pos ht, one_mul]

/-- A positive surviving-strand tangent speed preserves the determinant sign
(X, lines 947–961 and 1034–1039). -/
theorem survivingStrandNormal_det_sign (dx dy : ℝ) (u v : Fin 3 → ℝ) {t : ℝ} (ht : 0 < t) :
    SignType.sign (Matrix.of ![u, v, t • ![dx, dy, 1]]).transpose.det =
      SignType.sign (Matrix.of ![survivingStrandNormal dx dy u,
        survivingStrandNormal dx dy v]).transpose.det := by
  rw [survivingStrandNormal_det, sign_mul, sign_pos ht, one_mul]

end ExoticS4.KnotBar.Satellite.FourPlat
