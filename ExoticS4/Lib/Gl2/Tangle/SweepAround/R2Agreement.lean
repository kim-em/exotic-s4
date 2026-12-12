/- The RII moves of the sweep as maps which agree in equal external degree. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.ClosedSweep

/-!
# The RII moves and the external degree

Front and back maps agree in equal external degree if their entries differ by the signs of the
weights and their nonzero entries keep the external degrees. This is how the RII moves of the sweep
are compared (MWW Lemmas 3.10 and 3.11, lines 579–601).
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv MovieTool Vertical Diagram
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C : Type}

/-- Front and back maps agree if their entries differ by the signs of the weights and the nonzero
entries keep the external degrees. -/
theorem SweepAgreement.ofSign {X X' Y Y' : Diagram P k C} {m : X.Match X'} {l : Y.Match Y'}
    {φ : X.complex ⟶ Y.complex} {ψ : X'.complex ⟶ Y'.complex} {g : X.complex.X.ι → SweepWeight}
    {g' : Y.complex.X.ι → SweepWeight}
    (h : ∀ i j σ τ, (ψ.f (m.index i) (l.index j)).val σ τ = (((g i).sign * (g' j).sign : ℤ) : R) *
      (φ.f i j).val (σ ∘ (m.web i).arc) (τ ∘ (l.web j).arc))
    (hp : Preserves (fun i => ((g i).1, (g i).2.1)) (fun j => ((g' j).1, (g' j).2.1)) φ.f) :
    SweepAgreement m l φ ψ g g' := by
  have key : m.pullback l ψ.f = fun i j => ((g i).sign * (g' j).sign) •
      (FoamCat.forgetDegree.mapMat_.map φ.f : webs X ⟶ webs Y) i j := by
    funext i j
    refine Subtype.ext (funext fun σ => funext fun τ => ?_)
    have e₁ : (σ ∘ (m.web i).arc.symm) ∘ (m.web i).arc = σ :=
      funext fun x => congrArg σ ((m.web i).arc.symm_apply_apply x)
    have e₂ : (τ ∘ (l.web j).arc.symm) ∘ (l.web j).arc = τ :=
      funext fun x => congrArg τ ((l.web j).arc.symm_apply_apply x)
    refine (h i j _ _).trans ?_
    rw [e₁, e₂]
    exact (zsmul_eq_mul ((φ.f i j).val σ τ) ((g i).sign * (g' j).sign)).symm
  have hf := hp.forget
  refine ⟨fun i j hn => (congrArg (fun p : ℤ × ℤ => p.1) (hf i j hn)).le, ?_, ?_⟩
  · rw [key]
    exact fun i j hn => (congrArg (fun p : ℤ × ℤ => p.2) (hf i j fun hz => hn (by
      simp only [hz, smul_zero]))).le
  · rw [key]
    funext i j
    by_cases hz : (FoamCat.forgetDegree.mapMat_.map φ.f : webs X ⟶ webs Y) i j = 0
    · simp only [gradePart, hz, ite_self, smul_zero]
    · have e₁ : (g i).1 = (g' j).1 := congrArg (fun p : ℤ × ℤ => p.1) (hf i j hz)
      have e₂ : (g i).2.1 = (g' j).2.1 := congrArg (fun p : ℤ × ℤ => p.2) (hf i j hz)
      have e₃ : (g i).sign * (g' j).sign * ((g i).sign * (g' j).sign) = 1 := by
        rw [mul_mul_mul_comm, SweepWeight.sign_sq, SweepWeight.sign_sq, one_mul]
      simp only [gradePart, e₁, e₂, ite_true, smul_smul, e₃, one_smul]

/-- Replace the weights by equal ones. -/
theorem SweepAgreement.congr_weight {X X' Y Y' : Diagram P k C} {m : X.Match X'} {l : Y.Match Y'}
    {φ : X.complex ⟶ Y.complex} {ψ : X'.complex ⟶ Y'.complex} {g a : X.complex.X.ι → SweepWeight}
    {g' b : Y.complex.X.ι → SweepWeight} (h : SweepAgreement m l φ ψ g g') (e : ∀ i, g i = a i)
    (e' : ∀ j, g' j = b j) : SweepAgreement m l φ ψ a b := by
  rw [← funext e, ← funext e']
  exact h

end ExoticS4.Gl2.Tangle.SweepAround
