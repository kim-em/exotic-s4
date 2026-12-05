/-
Reidemeister II for the gl₂ tangle complexes (paper F, l.1272-1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.Resolution
public import ExoticS4.Lib.Gl2.Tangle.Local
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.Contraction
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.TwoRelations
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.FourTerm
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.TwoParallel

/-!
# Reidemeister II

Two crossings of opposite signs bounding a bigon are homotopy equivalent to `swapArcs`, with no
shift. There are two cases, according to the orientation of the two strands: the resolution
`(twoArcs, swapArcs)`, which is the diagram after the move, is the oriented resolution when the
strands are parallel, and the resolution with the circle is the oriented one when they are
antiparallel.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.Web

variable {C E : Type} [Fintype E] [DecidableEq E] {R : Type*} [CommRing R]
  [Invertible (2 : R)] (P : Pigments R)

/-- The two successive saddle maps give the sum of dots on the two strands.
This is the local Frobenius relation used in the RII cancellation (F l.1272-1283). -/
private theorem rii_double_saddle (W : Web C E) (a b : E) :
    W.saddleMat P a b ⬝ (W.surgery a b).saddleMat P a b =
      W.dotMat P a + W.dotMat P b := by
  rw [surgery_saddleMat]
  simp only [saddleMat, dotMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add]
  apply congrArg Matrix.diagonal
  funext σ
  by_cases hA : W.Adm σ
  · by_cases h : σ a = σ b
    · simpa [chi, hA, h, pow_two] using
        (P.dot_add_dot_apply_of_eq h).symm
    · simpa only [chi_pos hA, chi_neg (p := W.Adm σ ∧ σ a = σ b) (fun hc => h hc.2),
        zero_mul, one_mul] using (P.dot_add_dot_apply_of_ne h).symm
  · simp [chi, hA]

end ExoticS4.Gl2.Tangle.Web

namespace ExoticS4.Gl2.Tangle.FoamCat

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Reidemeister II for antiparallel strands: the oriented resolution is `(swapArcs, twoArcs)`,
with the circle. -/
def antiparallelEquiv :
    Cx.HEquiv (bigon (posCrossing₀ (P := P) (k := k)) negCrossing₀)
      (Cx.single swapArcs 0) := by
  let K := RII.antiCx (P := P) (k := k)
  have hd : ∀ p, K.deg p = Cx.RIIDiamond.degree p := by
    rintro ⟨(_ | _), (_ | _)⟩ <;> rfl
  let e := Cx.FourCube.extractIso K.X.X K.deg K.d K.d_deg K.d_comp_d hd
  have es : K ≅ Cx.FourCube.target K.d_deg K.d_comp_d hd := e
  let r := Cx.RIIDiamond.equiv RII.edgeA RII.edgeB RII.edgeC RII.edgeD
    (Cx.FourCube.square K.d_deg K.d_comp_d hd) RII.beta RII.gamma
    RII.edgeA_beta RII.gamma_edgeC RII.gamma_beta
    (by simpa only [RII.neck, CategoryTheory.Category.assoc] using
      (RII.neck_id (P := P) (k := k)))
  exact ((Cx.HEquiv.ofIso es).trans r).trans
    (Cx.HEquiv.ofIso (Cx.singleIso RII.isoC.symm 0))

/-- Reidemeister II for antiparallel strands (F l.1272-1283), witnessed by the explicit
cap/cup contraction `antiparallelEquiv`. -/
theorem reidemeisterTwo_antiparallel :
    Nonempty (Cx.HEquiv (bigon (posCrossing₀ (P := P) (k := k)) negCrossing₀)
      (Cx.single swapArcs 0)) := ⟨antiparallelEquiv⟩

/-- The explicit parallel RII equivalence, with the reversed cap/cup contraction
of F l.1272-1283. -/
def parallelEquiv : Cx.HEquiv
    (bigon ((swapArcs (P := P) (k := k)).posCrossing Bool.false_ne_true)
      (swapArcs.negCrossing Bool.false_ne_true))
    (Cx.single swapArcs 0) := RII.parallelEquiv

/-- Reidemeister II for parallel strands: the oriented resolution is `(twoArcs, swapArcs)`, the
diagram after the move (F l.1272-1283). -/
theorem reidemeisterTwo_parallel :
    Nonempty (Cx.HEquiv
      (bigon ((swapArcs (P := P) (k := k)).posCrossing Bool.false_ne_true)
        (swapArcs.negCrossing Bool.false_ne_true))
      (Cx.single swapArcs 0)) := ⟨parallelEquiv⟩

end ExoticS4.Gl2.Tangle.FoamCat
