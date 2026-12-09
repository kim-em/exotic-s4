/- The sign between the front and back RII maps of the sweep (MWW Lemmas 3.10 and 3.11). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ParallelMaps

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.FoamCat.RII
open CategoryTheory
open scoped Web
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The saddle and cup into the two turnbacks are minus the transposed cap and saddle out of them
(MWW Lemma 3.11, lines 586–601). -/
theorem edgeD_gamma_val : (edgeD (P := P) (k := k)).val ⬝ gamma.val =
    -((beta (P := P) (k := k)).val ⬝ edgeB.val).transpose := by
  ext σ τ
  rw [edgeD_val, edgeB_val, Matrix.diagonal_mul, Matrix.neg_apply, Matrix.transpose_apply,
    Matrix.mul_neg, Matrix.neg_apply, neg_neg, Matrix.mul_diagonal, gamma_apply, beta_apply]
  by_cases h : (∀ x, σ x = σ (.inl false)) ∧ boundary τ = fun _ => σ (.inl false)
  · obtain ⟨hs, ht⟩ := h
    have h₁ : (Web.bigonResolution false true).Adm σ ∧ σ (.inl false) = σ (.inl true) :=
      ⟨(Web.bigonResolution_adm _ _ _).mpr ⟨hs _, (hs _).trans (hs _).symm⟩, (hs _).symm⟩
    have h₂ : (Web.bigonResolution true true).Adm σ :=
      (Web.bigonResolution_adm _ _ _).mpr ⟨hs _, (hs _).symm⟩
    have h₃ : (Web.bigonResolution false false).Adm σ ∧ σ (.inr false) = σ (.inr true) :=
      ⟨(Web.bigonResolution_adm _ _ _).mpr ⟨hs _, (hs _).trans (hs _).symm⟩,
        (hs _).trans (hs _).symm⟩
    have h₄ : boundary τ = boundary σ := ht.trans (funext fun b => by cases b <;> exact (hs _).symm)
    have h₅ : σ = expandA (boundary τ) := by
      rw [ht]
      funext x
      rcases x with (_ | _) | (_ | _) <;> exact hs _
    rw [Web.chi_pos h₁, Web.chi_pos h₂, Web.chi_pos h₃, Web.chi_pos h₄, Web.chi_pos h₅,
      hs (.inr false)]
    ring
  · have hl : Web.chi ((Web.bigonResolution false true).Adm σ ∧ σ (.inl false) = σ (.inl true)) *
        Web.chi (boundary τ = boundary σ) = (0 : R) := by
      by_cases h₁ : (Web.bigonResolution false true).Adm σ ∧ σ (.inl false) = σ (.inl true)
      · refine mul_eq_zero_of_right _ (Web.chi_neg fun h₂ => h ?_)
        obtain ⟨h₁, h₃⟩ := h₁
        obtain ⟨h₄, h₅⟩ := (Web.bigonResolution_adm _ _ _).mp h₁
        refine ⟨?_, h₂.trans (funext fun b => ?_)⟩
        · rintro ((_ | _) | (_ | _))
          exacts [rfl, h₃.symm, h₅.symm.trans h₃.symm, h₄]
        · cases b
          exacts [h₃.symm, h₄]
      · rw [Web.chi_neg h₁, zero_mul]
    have hr : Web.chi (σ = expandA (boundary τ)) *
        Web.chi ((Web.bigonResolution false false).Adm σ ∧ σ (.inr false) = σ (.inr true)) =
          (0 : R) := by
      by_cases h₁ : σ = expandA (boundary τ)
      · refine mul_eq_zero_of_right _ (Web.chi_neg fun h₂ => h ?_)
        have e₀ : σ (.inl false) = boundary τ false := congrFun h₁ _
        have e₁ : σ (.inl true) = boundary τ false := congrFun h₁ _
        have e₂ : σ (.inr false) = boundary τ false := congrFun h₁ _
        have e₃ : σ (.inr true) = boundary τ true := congrFun h₁ _
        refine ⟨?_, funext fun b => ?_⟩
        · rintro ((_ | _) | (_ | _))
          exacts [rfl, e₁.trans e₀.symm, e₂.trans e₀.symm, h₂.2.symm.trans (e₂.trans e₀.symm)]
        · cases b
          exacts [e₀.symm, e₃.symm.trans (h₂.2.symm.trans (e₂.trans e₀.symm))]
      · rw [Web.chi_neg h₁, zero_mul]
    linear_combination (P.r (σ (.inl false)) * Web.chi ((Web.bigonResolution true true).Adm σ) *
      Web.chi ((Web.bigonResolution true false).Adm τ) * (((P.r (τ (.inl false)))⁻¹ : Rˣ) : R)) *
        hl - (Web.chi ((Web.bigonResolution true false).Adm τ) *
      (((P.r (τ (.inl false)))⁻¹ : Rˣ) : R) * P.r (σ (.inr false))) * hr

end ExoticS4.Gl2.Tangle.FoamCat.RII
