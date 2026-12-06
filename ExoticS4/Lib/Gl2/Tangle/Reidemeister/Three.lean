/- Explicit uniform-sign braid Reidemeister III (paper F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreePositiveMaps
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNegativeMaps

/-!
# The uniform-sign R3 equivalence

Both signs use the actual Gaussian reductions and the cylinder comparison of their five-term
Schur complexes. No map is selected from an existence theorem. Mixed signs, geometric
realization and direct oriented coefficient normalization are separate obligations.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.ReidemeisterThree
open CategoryTheory
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The actual braid R3 maps and both inverse homotopies, for either uniform sign. -/
def uniformEquiv (positive : Bool) :
    Cx.HEquiv (left (P := P) (k := k) positive).complex (right positive).complex :=
  match positive with
  | false => negativeEquiv
  | true => positiveEquiv

/-- The unshifted braid R3 relation, proved by the two explicit equivalences (F l.1272–1283). -/
theorem reidemeisterThree (positive : Bool) :
    Nonempty (Cx.HEquiv (left (P := P) (k := k) positive).complex (right positive).complex) :=
  ⟨uniformEquiv positive⟩

end ExoticS4.Gl2.Tangle.ReidemeisterThree
