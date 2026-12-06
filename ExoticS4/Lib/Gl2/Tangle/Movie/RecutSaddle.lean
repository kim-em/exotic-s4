/- Subdivision cylinders commute with saddle edges (F l.1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Recut

/-!
# The elementary recut square at a crossing

A cut inserted before a surgery tail moves that tail to the newly inserted arc.
The cylinder is the explicit `insertMat`, not a chosen isomorphism. The matrix
square below applies before tensoring and hence before inserting Koszul signs.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.Web

open Equiv

variable {C E : Type} [Fintype E] [DecidableEq E]
  {R : Type} [CommRing R]

/-- The surgery tail after inserting an arc before `c`. -/
def recutTail (c a : E) : Option E := swap (some c) none (some a)

omit [Fintype E] in
/-- Subdivision copies the old tail colour even when the tail moves to the new arc. -/
theorem extend_recutTail (σ : E → Bool) (c a : E) :
    extend (σ c) σ (recutTail c a) = σ a := by
  by_cases h : a = c <;> simp_all [recutTail, extend, swap_apply_def]

omit [Fintype E] in
/-- An old tail is never moved to the arc following the new subdivision. -/
theorem recutTail_ne (c a : E) : recutTail c a ≠ some c := by
  simpa [recutTail] using
    (swap (some c) none).injective.ne (Option.some_ne_none a)

omit [Fintype E] in
/-- The actual successor tables commute with surgery after moving the marked tails. -/
theorem subdivide_surgery (W : Web C E) (c a b : E) :
    (W.surgery a b).subdivide c =
      (W.subdivide c).surgery (recutTail c a) (recutTail c b) := by
  apply Web.ext
  · apply Equiv.ext
    intro p
    cases p with
    | none =>
      change some c = swap (recutTail c a) (recutTail c b) (some c)
      exact (swap_apply_of_ne_of_ne (recutTail_ne c a).symm
        (recutTail_ne c b).symm).symm
    | some x =>
      exact ((swap (some c) none).injective.comp (Option.some_injective E)).swap_apply
        a b (W.next x) |>.symm
  · rfl

/-- The forward subdivision cylinder commutes with the actual saddle matrix.
This is the elementary local square needed for recutting a signed resolution cube. -/
theorem insertMat_saddleMat (P : Pigments R) (W : Web C E) (c a b : E) :
    W.insertMat c ⬝ (W.subdivide c).saddleMat P (recutTail c a) (recutTail c b) =
      W.saddleMat P a b ⬝ (W.surgery a b).insertMat c := by
  ext σ τ
  rw [insertMat_mul_apply]
  by_cases hcol : σ a = σ b
  · simp only [saddleMat, Matrix.diagonal_mul, Matrix.diagonal_apply,
      extend_recutTail, hcol, and_true]
    by_cases hA : W.Adm σ <;> by_cases ht : extend (σ c) σ = τ <;>
      simp_all [insertMat, subdivide_adm, extend, Function.comp_def,
        surgery_adm_iff hcol, chi, eq_comm]
  · simp [saddleMat, Matrix.diagonal_mul, Matrix.diagonal_apply, extend_recutTail,
      hcol, chi]

/-- Reversing the same finite cylinder commutes with the reversed edge square. -/
theorem saddleMat_transpose_insertMat (P : Pigments R) (W : Web C E) (c a b : E) :
    (W.subdivide c).saddleMat P (recutTail c a) (recutTail c b) ⬝
        (W.insertMat c).transpose =
      ((W.surgery a b).insertMat c).transpose ⬝ W.saddleMat P a b := by
  simpa only [Matrix.transpose_mul, saddleMat, Matrix.diagonal_transpose] using
    congrArg Matrix.transpose (insertMat_saddleMat P W c a b)

/-- In particular an existing signed cube edge retains its sign under recutting. -/
theorem insertMat_signed_saddleMat (P : Pigments R) (W : Web C E) (c a b : E) (z : R) :
    W.insertMat c ⬝ (z • (W.subdivide c).saddleMat P (recutTail c a) (recutTail c b)) =
      (z • W.saddleMat P a b) ⬝ (W.surgery a b).insertMat c := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, insertMat_saddleMat]

end ExoticS4.Gl2.Tangle.Web
