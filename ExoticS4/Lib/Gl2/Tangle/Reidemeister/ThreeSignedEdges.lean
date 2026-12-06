/- Matrix entries of the signed R3 braid cubes (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeSignedDelooping
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNegativePivots

/-!
# Signed R3 cube matrices

The chosen coordinates use the actual cube differential. For a mixed braid
the two outer turnbacks have odd degree, just as in the uniform word with the
same middle sign. This gives the exact uniform middle-edge matrix.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree

open CategoryTheory
open scoped Web

set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The matrix of the actual signed cube differential on the common nine-arc colourings. -/
def signedCubeMatrix (w p q r : Bool) (a b : (Bool × Bool) × Bool) :
    Matrix (Arcs → Bool) (Arcs → Bool) R :=
  let arcEquiv (s : (Bool × Bool) × Bool) :=
    Equiv.cast (congrArg FoamCat.E
      (signedIndex_obj (P := P) (k := k) w p q r s.1.1 s.1.2 s.2))
  fun σ τ =>
    ((signedWord (P := P) (k := k) w p q r).complex.d
      (signedIndex w p q r a) (signedIndex w p q r b)).val
      (σ ∘ arcEquiv a) (τ ∘ arcEquiv b)

set_option maxHeartbeats 3200000 in
-- The eight signed cubes require reducing the dependent vertex and arc types in each case.
/-- The actual middle edge with two outer turnbacks in a mixed braid. Its matrix is
the uniform matrix with the same middle sign (F l.1283). -/
theorem mixedMiddleEdge_eq_uniform (w p q : Bool) :
    signedCubeMatrix (P := P) (k := k) w p q (!p) ((!p, false), p) ((!p, true), p) =
      bif q then positiveFirstEdgeMatrix (P := P) (k := k) w
      else negativeSecondEdgeMatrix (P := P) (k := k) w := by
  cases w <;> cases p <;> cases q
  all_goals dsimp only [signedCubeMatrix, Bool.not, signedIndex, Equiv.ofBijective,
    Equiv.coe_fn_mk, signedVertex, signedWord, MovieTool.R3Input.leftSigned,
    MovieTool.R3Input.rightSigned, cond, Equiv.cast_refl, Equiv.refl, Function.comp_def, id,
    positiveFirstEdgeMatrix, negativeSecondEdgeMatrix, word, vertex, left, right]
  all_goals simp only [stack_d_apply, tensor_d_apply]
  all_goals simp only [first_d_self, second_d_self, Pairing.map_zero_left,
    Pairing.map_zero_right, zero_add, add_zero, Mat_.id_apply_self,
    first_positive_sgn, second_positive_sgn, first_negative_sgn, second_negative_sgn,
    Pairing.map_neg_left, Functor.map_neg, FoamCat.neg_val]
  all_goals simp only [FoamCat.reindex, FoamCat.reglue, FoamCat.tensor, FoamCat.tensorHom,
    FoamCat.id_val]
  all_goals rfl

end ExoticS4.Gl2.Tangle.ReidemeisterThree
