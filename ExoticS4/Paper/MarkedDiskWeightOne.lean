module

public import ExoticS4.Paper.MeridionalBendCalibration
public import ExoticS4.Lib.Annular.SignedFillingAction
public import Mathlib.CategoryTheory.Preadditive.Schur
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The rounded signed disk and the marked two-strand test

Evaluate a rounded movie using the actual chain action of its exterior.
On the rational side, extract the adjoint component of the two-strand dot
using the splitting of the balanced two-strand power (X 4721–4745).
-/

@[expose] public noncomputable section

namespace ExoticS4.MarkedMeridionalCut

open scoped TensorProduct

variable {k : Type} [Field k] {G : DerivedGluingTheory k} {n : ℕ} {a b : Matching n}
  (M : RoundedMovies G a b)
local notation "D" => G.marking.evaluator.signed

/-- Reading the signed chain action of the actual rounded exterior computes
the open class, after the marked bend, for every representing cycle of the
ordered labels (F 1294–1302, X 4454–4459). -/
theorem RoundedMovies.read_exterior (reads : M.Reads (G.marking.evaluator.bend a b).toLinearMap)
    (m : M.Movie) (x : ((D).linkComplex (G.marking.evaluator.inputs (M.ball m).link)).V)
    (hx : ((D).linkComplex (G.marking.evaluator.inputs (M.ball m).link)).d x = 0)
    (labels : ((D).linkComplex (G.marking.evaluator.inputs (M.ball m).link)).cls x hx =
      G.marking.evaluator.states (M.ball m).link
        (⨂ₜ[k] i, G.marking.label _ ((M.ball m).label i))) :
    let c := G.marking.evaluator.exterior (M.ball m).geometry
    (G.marking.evaluator.bend a b).symm
      (((D).linkComplex _).cls ((G.marking.cylinderAction c).f x)
        ((G.marking.cylinderAction c).map_closed hx)) = M.disk m := by
  apply (G.marking.evaluator.bend a b).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (G.marking.exteriorAction_agrees (M.ball m) x hx labels).trans
    ((G.marking.ball_eq _).trans (reads m).symm)

end ExoticS4.MarkedMeridionalCut

namespace ExoticS4.Annular

open CategoryTheory Limits

variable {A : Type*} [Category* A] [Abelian A] {unit adj power coeff : A}

/-- The rational reading of the specified nonzero two-foot dot restricts to a
monic map from the simple adjoint. The empty test kills its scalar summand
(X 4721–4737). The equality fixes which inclusion was constructed. -/
theorem adjoint_of_marked_dot [Simple adj] (split : power ≅ unit ⊞ adj)
    (empty : Subsingleton (unit ⟶ coeff)) (dot : power ⟶ coeff) (hd : dot ≠ 0) :
    let inclusion := biprod.inr ≫ split.inv ≫ dot
    Mono inclusion ∧ split.hom ≫ biprod.snd ≫ inclusion = dot := by
  let f := split.inv ≫ dot
  let i : adj ⟶ coeff := biprod.inr ≫ f
  have recover : biprod.snd ≫ i = f := by
    apply biprod.hom_ext'
    · simpa [i] using (empty.elim 0 (biprod.inl ≫ f))
    · simp [i]
  have read : split.hom ≫ biprod.snd ≫ i = dot := by rw [recover]; simp [f]
  have nz : i ≠ 0 := fun hz => hd (by simpa [hz] using read.symm)
  exact ⟨mono_of_ne_zero_from_simple nz, read⟩

end ExoticS4.Annular
