/- The inclusion-side MM15 cone in dual coordinates (BN l.922–975, 1940–1945). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM15Coordinates
public import ExoticS4.Lib.Gl2.Tangle.Movie.SignedEvaluator

/-!
# The dual of the reduced MM15 cone comparison

The inclusion-side cone uses the reversed saddle and the dual of the R2
projection. The circle summands use the basis dual to the cup and dotted cup
basis. The signed geometric identification with the drawings of Figure 7
requires a comparison with the oriented event maps.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.MovieMove.MM15

open CategoryTheory
open ExoticS4.Spikes

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- In the dual coordinates the left inclusion-side map has two possibly
nonzero entries, in the two middle smoothing states of Figure 7. -/
theorem inclusionBefore_entries (x y z : Bool) (e : R) :
    (T2.beforeSaddle P x y z).transpose * (T2.projectBefore P y z e).transpose =
      !![0; -e * T2.saddle P x z; T2.saddle P y z; 0] := by
  ext i j
  fin_cases j
  fin_cases i <;>
    simp [T2.beforeSaddle, T2.projectBefore, Matrix.mul_apply, Fin.sum_univ_succ, mul_comm]

/-- The after-braid inclusion-side map has the same two signed coefficients. -/
theorem inclusionAfter_entries (x y z : Bool) (e : R) :
    (T2.afterSaddle P x y z).transpose * (projectAfter P x z e).transpose =
      !![0; -e * T2.saddle P x z; T2.saddle P y z; 0] := by
  ext i j
  fin_cases j
  fin_cases i <;>
    simp [T2.afterSaddle, projectAfter, Matrix.mul_apply, Fin.sum_univ_succ, mul_comm]

/-- The first Figure 7 reading in the dual matching coordinates, obtained
by inserting its R2 bigon and applying its own saddle (BN l.969–973). -/
def figure7Before (negativeFirst : Bool) :
    Cx.dual FoamCat.dualFunctor (survivorCube (P := P) (k := k)) ⟶
      Cx.dual FoamCat.dualFunctor (braidCube negativeFirst) :=
  Cx.dualHom FoamCat.dualFunctor (beforeProjection negativeFirst) ≫
    Cx.dualHom FoamCat.dualFunctor (beforeSaddleMap negativeFirst)

/-- The other Figure 7 reading, using the R2 insertion and saddle on the
opposite side of the braid (BN l.973–975). -/
def figure7After (negativeFirst : Bool) :
    Cx.dual FoamCat.dualFunctor (survivorCube (P := P) (k := k)) ⟶
      Cx.dual FoamCat.dualFunctor (braidCube negativeFirst) :=
  Cx.dualHom FoamCat.dualFunctor (afterProjection negativeFirst) ≫
    Cx.dualHom FoamCat.dualFunctor (afterSaddleMap negativeFirst)

/-- The first reading has the two signed outgoing saddle coefficients,
computed with its own insertion. -/
theorem figure7Before_apply (negativeFirst : Bool) (σ : Fin 3 → Bool) (i : Fin 4) :
    ((figure7Before (P := P) (k := k) negativeFirst).f (0 : Fin 1) i).val σ σ =
      (!![0; -epsilon negativeFirst * T2.saddle P (σ 0) (σ 2);
        T2.saddle P (σ 1) (σ 2); 0] : Matrix (Fin 4) (Fin 1) R) i 0 := by
  rw [figure7Before, ← Cx.dualHom_comp]
  change (read (beforeSaddleBlocks (P := P) (k := k) ≫ beforeProjectionBlocks negativeFirst)
    σ).transpose i 0 = _
  rw [read_comp, beforeSaddleBlocks, beforeProjectionBlocks, read_lift, read_lift,
    Matrix.transpose_mul]
  exact congrFun (congrFun (inclusionBefore_entries (P := P) (σ 0) (σ 1) (σ 2)
    (epsilon negativeFirst)) i) 0

/-- The second reading computes its signed coefficients from its own insertion
and saddle. -/
theorem figure7After_apply (negativeFirst : Bool) (σ : Fin 3 → Bool) (i : Fin 4) :
    ((figure7After (P := P) (k := k) negativeFirst).f (0 : Fin 1) i).val σ σ =
      (!![0; -epsilon negativeFirst * T2.saddle P (σ 0) (σ 2);
        T2.saddle P (σ 1) (σ 2); 0] : Matrix (Fin 4) (Fin 1) R) i 0 := by
  rw [figure7After, ← Cx.dualHom_comp]
  change (read (afterSaddleBlocks (P := P) (k := k) ≫ afterProjectionBlocks negativeFirst)
    σ).transpose i 0 = _
  rw [read_comp, afterSaddleBlocks, afterProjectionBlocks, read_lift, read_lift,
    Matrix.transpose_mul]
  exact congrFun (congrFun (inclusionAfter_entries (P := P) (σ 0) (σ 1) (σ 2)
    (epsilon negativeFirst)) i) 0

/-- The two inclusion readings agree as chain maps in the dual matching
coordinates, for both orders of the retained crossings (BN l.1940–1942). -/
theorem figure7_eq (negativeFirst : Bool) :
    figure7Before (P := P) (k := k) negativeFirst = figure7After negativeFirst :=
  (reducedDualConeMap_eq negativeFirst).symm

/-- An oriented evaluator can use the two separately signed Figure 7
calculations in a shared pair of endpoint charts. -/
theorem figure7_eval_eq (negativeFirst : Bool) {K L : Cx (FoamCat P k (Fin 3))}
    (source : K ≅ Cx.dual FoamCat.dualFunctor survivorCube)
    (target : L ≅ Cx.dual FoamCat.dualFunctor (braidCube negativeFirst))
    (left right : K ⟶ L)
    (h : Movie.SignedEvaluatorComparison source target left right
      (figure7Before negativeFirst) (figure7After negativeFirst) Eq) :
    left = right :=
  h.eq_of_eq (figure7_eq negativeFirst)

end ExoticS4.Gl2.Tangle.MovieMove.MM15
