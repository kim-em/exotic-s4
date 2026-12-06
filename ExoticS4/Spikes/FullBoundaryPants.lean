module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# The three cuffs on the exceptional pants layer

X 5587–5614, 5638–5644. Use one vertex and two oriented edges. In the third
cuff edge coordinate, transport around the inverse loop has already been applied.
Consequently the reversed edge contributes minus the first vector and minus its
transport on the second edge. All formulas apply to the module *after* testing.
-/

@[expose] public section

namespace ExoticS4.Spikes.FullBoundaryPants

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- With holonomies read in path order, the positive two-edge loop acts by
`B.comp A`. Its inverse is the third oriented cuff (X 5591–5595). -/
def cuffBoundary (A B : V →ₗ[R] V) (x y z : V) : V × V × V :=
  (A x - x, B y - y, z - B (A z))

/-- The two edge coordinates of the image of the three cuff edges (X 5593–5595). -/
def cuffToPants (A : V →ₗ[R] V) (x y z : V) : V × V :=
  (x - z, y - A z)

/-- Compatibility of both endpoint faces with folding the three vertices (X 5591–5595). -/
theorem cuffToPants_boundary (A B : V →ₗ[R] V) (x y z : V) :
    let e := cuffToPants A x y z
    let d := cuffBoundary A B x y z
    (A e.1 - e.1) + (B e.2 - e.2) = d.1 + d.2.1 + d.2.2 := by
  simp only [cuffToPants, cuffBoundary, map_sub]
  abel

/-- Read the third coefficient from the two pants edges and the cuff boundaries,
using a local left inverse of the simultaneous difference map (X 5638–5642). -/
def readThird (A B : V →ₗ[R] V) (leftInv : V × V →ₗ[R] V) (e : V × V)
    (d : V × V × V) : V :=
  let a := A - LinearMap.id
  let b := B - LinearMap.id
  let az := d.1 - a e.1
  leftInv (az, d.2.1 - b e.2 - b az)

/-- On the finite stage a splitting of the difference map recovers the entire
third cuff edge. The first two are then read from the pants coordinates
(X 5606–5614, 5638–5643). No flatness condition enters this identity. -/
theorem readThird_cuffToPants (A B : V →ₗ[R] V) (leftInv : V × V →ₗ[R] V)
    (h : ∀ v, leftInv (A v - v, B v - v) = v) (x y z : V) :
    readThird A B leftInv (cuffToPants A x y z) (cuffBoundary A B x y z) = z := by
  simp only [readThird, cuffToPants, cuffBoundary, LinearMap.sub_apply, LinearMap.id_apply,
    map_sub, sub_sub_cancel, h]

/-- The full-boundary relation is the diagonal copy of the common invariants.
This formula also applies to a module over a residue ring (X 5606–5614). -/
theorem cuffKernel (A B : V →ₗ[R] V) (x y z : V) :
    (cuffBoundary A B x y z = 0 ∧ cuffToPants A x y z = 0) ↔
      x = z ∧ y = z ∧ A z = z ∧ B z = z := by
  simp only [cuffBoundary, cuffToPants, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, sub_eq_zero]
  grind

/-- The last column in the adjoint test (X 5638–5642): `(BH-HB) adj(B)`
is `Ad(B)H-H` when `ad-bc=1`. The two off-diagonal entries retain the framing. -/
theorem adjointColumn (a b c d : R) :
    let B := !![a, b; c, d]
    let H := !![(1 : R), 0; 0, -1]
    (B * H - H * B) * !![d, -b; -c, a] = !![2 * b * c, -2 * a * b; 2 * c * d, -2 * b * c] := by
  simp only [sub_mul, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp <;> ring

end ExoticS4.Spikes.FullBoundaryPants
