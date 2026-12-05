/-
Shaded dot transport and a sign-sensitive check for the sweep R1 components.
-/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.ZeroCrossing

/-!
# Dot transport for sweep components

MWW arXiv:1907.12194, Section 3.3, lines 505–509 of `k7-mww.txt`, writes `X+Y`
using oriented-foam dots. These are not yet identified with the shaded dots of this model.
Unlike the sphere check, a saddle retains the old-strand dot contribution: its support
identifies the two pigments, so a difference of shaded dots vanishes there.

The boundary transport statement below applies to every supported matrix, hence to every
actual foam matrix. Using it for MWW Lemma 3.9 (lines 524–533) still requires identifying
the geometric marked strands with these boundary labels.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.Web

variable {C E E' : Type} {R : Type*} [CommRing R]
  [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
  [Invertible (2 : R)] (P : Pigments R)

/-- A dot transports when its pigment is preserved on the support of the matrix. -/
theorem Supported.dotMat_of_eq {W : Web C E} {W' : Web C E'}
    {M : Matrix (E → Bool) (E' → Bool) R} (hM : Supported W W' M) (a : E) (b : E')
    (hcolour : ∀ σ τ, M σ τ ≠ 0 → σ a = τ b) :
    W.dotMat P a ⬝ M = M ⬝ W'.dotMat P b := by
  ext σ τ
  rw [dotMat, dotMat, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : M σ τ = 0
  · simp [h]
  · simp only [chi_pos (hM σ τ h).1, chi_pos (hM σ τ h).2.1, one_mul,
      Pigments.dot, hcolour σ τ h,
      mul_comm]

/-- Dots at the same marked outgoing boundary slide through every supported matrix,
as required by the boundary version of MWW Lemma 3.9 (lines 524–533). -/
theorem Supported.dotMat_bdOut {W : Web C E} {W' : Web C E'}
    {M : Matrix (E → Bool) (E' → Bool) R} (hM : Supported W W' M) (c : C) :
    W.dotMat P (W.out c) ⬝ M = M ⬝ W'.dotMat P (W'.out c) :=
  hM.dotMat_of_eq P _ _ fun σ τ h => congrFun (hM σ τ h).2.2.1 c

/-- The analogous dot transport at a marked incoming boundary. -/
theorem Supported.dotMat_bdIn {W : Web C E} {W' : Web C E'}
    {M : Matrix (E → Bool) (E' → Bool) R} (hM : Supported W W' M) (c : C) :
    W.dotMat P (W.next (W.out c)) ⬝ M = M ⬝ W'.dotMat P (W'.next (W'.out c)) :=
  hM.dotMat_of_eq P _ _ fun σ τ h => congrFun (hM σ τ h).2.2.2 c

/-- The shaded dot difference is killed by a saddle. MWW Section 3.3 uses oriented dots;
this equation tests the relative sign after choosing shaded dots. -/
theorem dotMat_sub_mul_saddleMat (W V : Web C E) (a b : E) :
    (V.dotMat P b - V.dotMat P a) ⬝ W.saddleMat P a b = 0 := by
  simp only [dotMat, saddleMat, Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_eq_zero, funext_iff, Pi.zero_apply]
  intro σ
  by_cases h : σ a = σ b
  all_goals simp [Pigments.dot, h, chi]

/-- The same relative-sign check when the saddle precedes the decoration. -/
theorem saddleMat_mul_dotMat_sub (W V : Web C E) (a b : E) :
    W.saddleMat P a b ⬝ (V.dotMat P b - V.dotMat P a) = 0 := by
  simpa only [Matrix.transpose_mul, Matrix.transpose_sub, dotMat, saddleMat,
    Matrix.diagonal_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose (dotMat_sub_mul_saddleMat P W V a b)

/-- The actual shaded decorated-cup matrix satisfies the curl saddle kernel equation,
before any reindexing or specialization. This checks the relative sign, not the global sign. -/
theorem decoratedCup_saddleMat (W : Web C E) (a : E) :
    (W.birthMat P ⬝ (W.addCircle.dotMat P none - W.addCircle.dotMat P (some a))) ⬝
      W.addCircle.saddleMat P (some a) none = 0 := by
  rw [Matrix.mul_assoc, dotMat_sub_mul_saddleMat, Matrix.mul_zero]

/-- The analogous shaded decorated-cap kernel equation. -/
theorem saddleMat_decoratedCap (W : Web C E) (a : E) :
    W.addCircle.saddleMat P (some a) none ⬝
      ((W.addCircle.dotMat P none - W.addCircle.dotMat P (some a)) ⬝ W.deathMat P) = 0 := by
  rw [← Matrix.mul_assoc, saddleMat_mul_dotMat_sub, Matrix.zero_mul]

/-- The surviving cup/decorated-cap coefficient with the shaded difference is +identity.
Together with the kernel equation, this checks both relative and overall component signs. -/
theorem cup_shadedDecoratedCap (W : Web C E) (a : E) :
    W.birthMat P ⬝ ((W.addCircle.dotMat P none - W.addCircle.dotMat P (some a)) ⬝
      W.deathMat P) = W.proj := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc,
    birthMat_dotMat_some_deathMat, birthMat_mul_dotMat_mul_deathMat, sub_zero]

/-- The matching decorated-cup/cap normalization. -/
theorem shadedDecoratedCup_cap (W : Web C E) (a : E) :
    (W.birthMat P ⬝ (W.addCircle.dotMat P none - W.addCircle.dotMat P (some a))) ⬝
      W.deathMat P = W.proj := by
  simpa only [Matrix.mul_assoc] using cup_shadedDecoratedCap P W a

/-- A sign-sensitive coefficient: the sum of shaded dots survives the saddle.
The constant-colour entry is a unit cube, hence nonzero over every nontrivial ring. -/
theorem dotMat_add_mul_saddleMat_entry (W : Web C E) (a b : E) (s : Bool) :
    ((W.dotMat P a + W.dotMat P b) ⬝ W.saddleMat P a b)
      (fun _ => s) (fun _ => s) = (P.r s : R) ^ 3 := by
  simp only [dotMat, saddleMat, Matrix.diagonal_add, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply_eq]
  simp only [and_true, chi_pos (show W.Adm (fun _ => s) from fun _ _ => rfl),
    one_mul, P.dot_add_dot_apply_of_eq (p := a) (q := b) (σ := fun _ => s) rfl, pow_succ]

/-- The shaded sum genuinely fails the saddle kernel equation; this is not only a
comparison of two sphere evaluations. No characteristic-zero or field assumption is needed. -/
theorem dotMat_add_mul_saddleMat_ne_zero [Nontrivial R] (W : Web C E) (a b : E) :
    (W.dotMat P a + W.dotMat P b) ⬝ W.saddleMat P a b ≠ 0 :=
  fun h => ((P.r false).isUnit.pow 3).ne_zero
    ((dotMat_add_mul_saddleMat_entry P W a b false).symm.trans
      (congrFun (congrFun h (fun _ => false)) (fun _ => false)))

/-- Even after adding the cup, the incorrect shaded sum has a nonzero saddle coefficient.
This retains both pigments instead of summing out the circle in the sphere test. -/
theorem birthMat_dotMat_add_saddleMat_entry (W : Web C E) (a : E) (s : Bool) :
    (W.birthMat P ⬝ ((W.addCircle.dotMat P (some a) + W.addCircle.dotMat P none) ⬝
      W.addCircle.saddleMat P (some a) none)) (fun _ => s) (fun _ => s) =
        (P.r s : R) ^ 2 := by
  simp only [dotMat, saddleMat, Matrix.diagonal_add, Matrix.diagonal_mul_diagonal,
    Matrix.mul_diagonal, birthMat]
  simp only [Function.comp_def, eq_self, and_true,
    chi_pos (show W.Adm (fun _ => s) from fun _ _ => rfl),
    chi_pos (show W.addCircle.Adm (fun _ => s) from fun _ _ => rfl), one_mul,
    P.dot_add_dot_apply_of_eq (p := some a) (q := none) (σ := fun _ => s) rfl]
  rw [mul_left_comm, Units.inv_mul, mul_one]

/-- The erroneous shaded sum fails the decorated-cup chain-map condition. -/
theorem birthMat_dotMat_add_saddleMat_ne_zero [Nontrivial R] (W : Web C E) (a : E) :
    W.birthMat P ⬝ ((W.addCircle.dotMat P (some a) + W.addCircle.dotMat P none) ⬝
      W.addCircle.saddleMat P (some a) none) ≠ 0 :=
  fun h => ((P.r false).isUnit.pow 2).ne_zero
    ((birthMat_dotMat_add_saddleMat_entry P W a false).symm.trans
      (congrFun (congrFun h (fun _ => false)) (fun _ => false)))

end ExoticS4.Gl2.Tangle.Web

namespace ExoticS4.Gl2.Tangle.FoamCat

open CategoryTheory Web

variable {C : Type} {R : Type*} [CommRing R] {P : Pigments R}
  {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Boundary dot transport for an actual generated foam, with no extra support hypothesis. -/
theorem dotMat_bdOut (X Y : FoamCat P k C) (f : X ⟶ Y) (c : C) :
    X.web.dotMat P (X.web.out c) ⬝ f.val = f.val ⬝ Y.web.dotMat P (Y.web.out c) :=
  f.property.supported.dotMat_bdOut P c

/-- The incoming-boundary version for an actual generated foam. -/
theorem dotMat_bdIn (X Y : FoamCat P k C) (f : X ⟶ Y) (c : C) :
    X.web.dotMat P (X.web.next (X.web.out c)) ⬝ f.val =
      f.val ⬝ Y.web.dotMat P (Y.web.next (Y.web.out c)) :=
  f.property.supported.dotMat_bdIn P c

end ExoticS4.Gl2.Tangle.FoamCat
