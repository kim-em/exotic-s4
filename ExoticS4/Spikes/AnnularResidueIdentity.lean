module

public import ExoticS4.Spikes.AnnularFirstJet
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The straight identity in the two-port bead bar at residue

For X l.4406–4435, write the residue bead as `Q = Cone(X)`, with `X^2=0`.
Use three matrix indices for the two bead summands followed by the straight
strand `S`. Matrix corners give the actual maps between `Q` and `S`.
The three terms of the bar primitive preserve the individual objects in
each cyclic word.
-/

@[expose] public section

namespace ExoticS4.Spikes.AnnularResidueIdentity

open DualNumber TrivSqZeroExt TensorProduct
open AnnularFirstJet

variable (k : Type) [CommRing k]

/-- Matrix entries on the direct sum of the residue bead and the straight strand
(X l.4409–4416, 4430–4433). -/
abbrev CornerMatrix := Matrix (Fin 3) (Fin 3) (DualNumber k)

local notation "E" => (Matrix.single : Fin 3 → Fin 3 → DualNumber k → CornerMatrix k)

/-- The residue differential on matrix entries. The bead has differential
`X E_{10}` and the straight strand has differential zero (X l.4409–4416). -/
def entryDifferential (odd : Bool) (f : CornerMatrix k) : CornerMatrix k :=
  E 1 0 ε * f - signed odd (f * E 1 0 ε)

/-- The two length-one faces when the bar letter is even (X l.4420–4425). -/
def oneFace (f g : CornerMatrix k) : CornerMatrix k := f * g - g * f

/-- The length-one internal differential for an even bar letter, including its
totalization sign (X l.4421–4425). -/
def oneInternal (odd : Bool) (f g : CornerMatrix k) :
    CornerMatrix k ⊗[k] CornerMatrix k :=
  -(entryDifferential k odd f ⊗ₜ[k] g +
    signed odd (f ⊗ₜ[k] entryDifferential k false g))

/-- The three length-two faces when both bar letters are even (X l.4420–4429). -/
def twoFaces (f g h : CornerMatrix k) : CornerMatrix k ⊗[k] CornerMatrix k :=
  (f * g) ⊗ₜ[k] h - f ⊗ₜ[k] (g * h) + (h * f) ⊗ₜ[k] g

/-- The cycle `E_{00}[]-E_{10}[X E_{00}]` in the residue bead bar
(X l.4409–4418, 4430–4433). Its only possible differential terms are in
lengths zero and one. -/
theorem beadCycle :
    entryDifferential k false (E 0 0 1) - oneFace k (E 1 0 1) (E 0 0 ε) = 0 ∧
    oneInternal k true (E 1 0 1) (E 0 0 ε) = 0 := by
  simp (disch := decide) [entryDifferential, oneFace, oneInternal, signed]

/-- In the common disk, `i=E_{02}` and `p=E_{20}` are the inclusion and
projection for the first bead summand. The length-one primitive `i[p]`
has the difference of the projector and the straight identity as its
length-zero face (X l.4430–4433). -/
theorem straightIdentity_lengthZero :
    oneFace k (E 0 2 1) (E 2 0 1) = E 0 0 1 - E 2 2 1 := by
  simp [oneFace]

/-- For `j=E_{12}`, add the length-two terms `j[X E_{22}|p]` and
`-j[p|X E_{00}]` to the primitive `i[p]`. The resulting length-one
component is the negative bead letter of the residue cycle (X l.4430–4433). -/
theorem straightIdentity_lengthOne :
    oneInternal k false (E 0 2 1) (E 2 0 1) +
      twoFaces k (E 1 2 1) (E 2 2 ε) (E 2 0 1) -
      twoFaces k (E 1 2 1) (E 2 0 1) (E 0 0 ε) =
        -(E 1 0 1 ⊗ₜ[k] E 0 0 ε) := by
  simp (disch := decide) [oneInternal, entryDifferential, twoFaces, signed]
  abel

/-- All entries of the length-two primitive are cycles, so the primitive has
no length-two internal contribution (X l.4421, 4430–4433). -/
theorem straightIdentity_lengthTwo :
    entryDifferential k true (E 1 2 1) = 0 ∧
    entryDifferential k false (E 2 0 1) = 0 ∧
    entryDifferential k false (E 2 2 ε) = 0 ∧
    entryDifferential k false (E 0 0 ε) = 0 := by
  simp (disch := decide) [entryDifferential, signed, eps_mul_eps]

/-- The length-zero coefficient of the bead cycle has trace one at `X=0`
(X l.4430–4435). Index zero is the even bead summand. -/
theorem beadCycle_trace :
    ((E 0 0 1) 0 0).fst - ((E 0 0 1) 1 1).fst = 1 := by
  simp (disch := decide) [Matrix.single]

/-- The residue straight identity and the identity of the whole bead have different
supertraces at the disk dot (X=0) (X l.4430–4433). -/
theorem identityTraces :
    ((E 2 2 1) 2 2).fst = 1 ∧
      (((E 0 0 1 + E 1 1 1) 0 0).fst - ((E 0 0 1 + E 1 1 1) 1 1).fst) = 0 := by
  simp (disch := decide) [Matrix.single]

/-- Both faces of the lift of the bead word, and its length-zero total differential
(X l.4413–4425). Take (R=k[η]/η²) and the color generator for `η`. In `DualNumber R`,
`ε` is the disk dot. The length-zero remainder is killed by color reduction. -/
theorem firstJet_beadFace {R : Type} [CommRing R] (η : R) :
    let e : Mat (DualNumber R) := homogeneous false 1 0
    let l : Mat (DualNumber R) := !![0, 0; 1, 0]
    let g : Mat (DualNumber R) := homogeneous false ε 0
    l * g = !![0, 0; ε, 0] ∧ g * l = 0 ∧
      beadDiff η false e - (l * g - g * l) = !![0, -inl η; 0, 0] := by
  simp [homogeneous, beadDiff, bead, signed]
  simp [← Matrix.of_zero, funext_iff, Fin.forall_fin_two]

end ExoticS4.Spikes.AnnularResidueIdentity
