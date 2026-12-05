/-
The degree-four parameter represented by a three-dotted sphere (F l.1196-1197, 1221-1227).
-/
module

public import ExoticS4.Lib.Gl2.Free
public import ExoticS4.Lib.Gl2.Tangle.Relations

/-! # The parameter as a local foam

Two dots square to T. A three-dotted sphere therefore evaluates to T,
including in an empty exterior.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

variable {C E E' : Type} {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] (P : Pigments R)
  [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']

namespace Web

/-- Two dots equal T times the identity, in degree 4. -/
theorem dotMat_mul_dotMat (W : Web C E) (p : E) :
    W.dotMat P p ⬝ W.dotMat P p = P.teeVal • W.proj := by
  ext σ τ
  simp only [dotMat, proj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.smul_apply, smul_eq_mul]
  by_cases hστ : σ = τ
  · simp only [ite_eq_left hστ]
    by_cases hA : W.Adm σ
    · simpa only [chi_pos hA, one_mul, mul_one, Pi.mul_apply, Pigments.tee,
        Pigments.teeVal] using congrFun (P.dot_mul_dot p) σ
    · simp [chi_neg hA]
  · simp [hστ]

/-- A three-dotted sphere is T times the identity in any exterior. -/
theorem birthMat_threeDots_deathMat (W : Web C E) :
    ((((W.birthMat P ⬝ W.addCircle.dotMat P none) ⬝ W.addCircle.dotMat P none) ⬝
      W.addCircle.dotMat P none) ⬝ W.deathMat P) = P.teeVal • W.proj := by
  rw [Matrix.mul_assoc (W.birthMat P), dotMat_mul_dotMat, Matrix.mul_smul,
    (supported_birthMat P W).mul_proj, Matrix.smul_mul, Matrix.smul_mul,
    birthMat_mul_dotMat_mul_deathMat]

end Web

/-- T is represented by a local degree-four foam, also when there are no arcs. -/
theorem IsFoam.parameter (W : Web C E) : IsFoam P k W W 4 (P.teeVal • W.proj) := by
  convert (((((IsFoam.birth (P := P) (k := k) W).comp
    (IsFoam.dot W.addCircle none)).comp (IsFoam.dot W.addCircle none)).comp
      (IsFoam.dot W.addCircle none)).comp (IsFoam.death W)) using 1
  · norm_num
  · exact (Web.birthMat_threeDots_deathMat P W).symm

/-- Multiplication by T raises the quantum degree by four. -/
theorem IsFoam.tee_mul {W : Web C E} {W' : Web C E'} {d : ℤ}
    {M : Matrix (E → Bool) (E' → Bool) R} (h : IsFoam P k W W' d M) :
    IsFoam P k W W' (d + 4) (P.teeVal • M) := by
  simpa only [Matrix.smul_mul, h.supported.proj_mul] using
    ((IsFoam.parameter P W).comp h).of_eq (add_comm 4 d)

end ExoticS4.Gl2.Tangle
