module

public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring

/-!
# The bead detector for the one-core comparison

In the conventions of X, Lemma 7.4, lines 4406–4435, the curvature is `η X`.
Here `DualNumber R` supplies the disk dot `X`. The identities in bar lengths
zero, one and two hold over any commutative coefficient ring `R` containing `η`.
See `blueprint/spikes/S7.md` for the connecting map and its geometric inputs.
-/

@[expose] public section

namespace ExoticS4.Spikes.AnnularFirstJet

open DualNumber TrivSqZeroExt

variable {R : Type*} [CommRing R]

/-- A matrix on a free module of rank 1|1, with the even basis element first. -/
abbrev Mat (S : Type*) := Matrix (Fin 2) (Fin 2) S

/-- The two homogeneous shapes, with `true` for odd matrices. -/
def homogeneous (odd : Bool) (a b : R) : Mat R :=
  if odd then !![0, a; b, 0] else !![a, 0; 0, b]

/-- Multiplication by the Koszul sign of a parity. -/
def signed {S : Type*} [Neg S] (odd : Bool) (x : S) : S :=
  if odd then -x else x

/-- The two-port bead of X 4413–4416 with the disk dot in its lower left entry. -/
def bead (η : R) : Mat (DualNumber R) := !![0, inl η; ε, 0]

/-- The internal differential `[B,f]` on homogeneous bead endomorphisms. -/
def beadDiff (η : R) (odd : Bool) (f : Mat (DualNumber R)) : Mat (DualNumber R) :=
  bead η * f - signed odd (f * bead η)

/-- Supertrace after setting the disk dot to zero (X 4422–4425). -/
def residueTrace (f : Mat (DualNumber R)) : R := (f 0 0).fst - (f 1 1).fst

/-- The length-zero functional `str(B' f)` at the residue of the disk dot. -/
def hZero (f : Mat (DualNumber R)) : R := -(f 0 1).fst

/-- The length-one functional `-str(f g')` at the residue of the disk dot. -/
def hOne (f g : Mat (DualNumber R)) : R :=
  let product := (f.map fst) * (g.map snd)
  product 1 1 - product 0 0

/-- In length zero the homotopy gives the parameter times the trace (X 4425–4427). -/
theorem length_zero (η : R) (p : Bool) (a b : DualNumber R) :
    hZero (beadDiff η p (homogeneous p a b)) = η * residueTrace (homogeneous p a b) := by
  cases p <;> simp [hZero, beadDiff, bead, homogeneous, signed, residueTrace]
  ring

/-- The internal sign in length one cancels the two exterior faces (X 4427–4428). -/
theorem length_one (η : R) (p q : Bool) (a b c d : DualNumber R) :
    let f := homogeneous p a b
    let g := homogeneous q c d
    hZero (f * g - signed (p && q) (g * f)) -
      hOne (beadDiff η p f) g - signed p (hOne f (beadDiff η q g)) = 0 := by
  cases p <;> cases q <;> simp [hZero, hOne, beadDiff, bead, homogeneous, signed,
    Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The three Hochschild faces of a length-two tensor cancel under the detector (X 4428–4429). -/
theorem length_two (p q r : Bool) (a b c d e t : DualNumber R) :
    let f := homogeneous p a b
    let g := homogeneous q c d
    let h := homogeneous r e t
    hOne (f * g) h - hOne f (g * h) + signed (r && (p ^^ q)) (hOne (h * f) g) = 0 := by
  cases p <;> cases q <;> cases r <;> simp [hOne, homogeneous, signed,
    Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- On the straight even summand, the identity and the barred dot pair with opposite units
(X 4430–4435). The bottom row and right column are zero for this rank-one summand. -/
theorem straight_pairings :
    let e := homogeneous false (1 : DualNumber R) 0
    residueTrace e = 1 ∧ hOne e (homogeneous false ε 0) = -1 := by
  simp [homogeneous, residueTrace, hOne, Matrix.mul_apply, Fin.sum_univ_two]

end ExoticS4.Spikes.AnnularFirstJet
