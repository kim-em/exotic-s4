/- The action of a finite recut on states (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.CutStrand

/-!
# Recuts are bijections of states

The matrix of a finite recut has one entry equal to one in the row of each admissible state, and
all its other entries vanish. The same holds for the inverse.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.Gl2.Tangle.FoamCat
open CategoryTheory

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)] {C : Type} {X Y Z : FoamCat P k C}

/-- An isomorphism of webs whose matrix and inverse matrix are given by a bijection of states. -/
def IsStateBijection (e : X ≅ Y) : Prop :=
  ∃ b : {σ // X.web.Adm σ} ≃ {τ // Y.web.Adm τ},
    (∀ σ τ, e.hom.val σ.val τ = Web.chi (τ = (b σ).val)) ∧
      ∀ τ σ, e.inv.val τ.val σ = Web.chi (σ = (b.symm τ).val)

theorem IsStateBijection.symm {e : X ≅ Y} (h : IsStateBijection e) : IsStateBijection e.symm := by
  obtain ⟨b, h₁, h₂⟩ := h
  exact ⟨b.symm, h₂, h₁⟩

private theorem comp_row {f : X ⟶ Y} {g : Y ⟶ Z} {σ : X.E → Bool} {τ : Y.E → Bool}
    {ρ : Z.E → Bool} (hf : ∀ υ, f.val σ υ = Web.chi (υ = τ))
    (hg : ∀ υ, g.val τ υ = Web.chi (υ = ρ)) (υ : Z.E → Bool) :
    (f ≫ g).val σ υ = Web.chi (υ = ρ) := by
  rw [FoamCat.comp_val, Matrix.mul_apply, Finset.sum_eq_single τ]
  · rw [hf, Web.chi_pos rfl, one_mul, hg]
  · intro μ _ hμ
    rw [hf, Web.chi_neg hμ, zero_mul]
  · simp

theorem IsStateBijection.trans {e : X ≅ Y} {e' : Y ≅ Z} (h : IsStateBijection e)
    (h' : IsStateBijection e') : IsStateBijection (e ≪≫ e') := by
  obtain ⟨b, h₁, h₂⟩ := h
  obtain ⟨c, h₃, h₄⟩ := h'
  exact ⟨b.trans c, fun σ τ => comp_row (h₁ σ) (h₃ (b σ)) τ,
    fun τ σ => comp_row (h₄ τ) (h₂ (c.symm τ)) σ⟩

/-- A matrix and its transpose supported on the graph of a map of states. -/
theorem isStateBijection_of_graph {e : X ≅ Y} (F : (X.E → Bool) → Y.E → Bool)
    (G : (Y.E → Bool) → X.E → Bool)
    (hF : ∀ σ, X.web.Adm σ → Y.web.Adm (F σ)) (hG : ∀ τ, Y.web.Adm τ → X.web.Adm (G τ))
    (hGF : ∀ σ, G (F σ) = σ) (hFG : ∀ τ, Y.web.Adm τ → F (G τ) = τ)
    (h₁ : ∀ σ τ, e.hom.val σ τ = Web.chi (X.web.Adm σ ∧ τ = F σ))
    (h₂ : ∀ τ σ, e.inv.val τ σ = Web.chi (X.web.Adm σ ∧ τ = F σ)) : IsStateBijection e := by
  refine ⟨⟨fun σ => ⟨F σ.val, hF _ σ.property⟩, fun τ => ⟨G τ.val, hG _ τ.property⟩,
    fun σ => Subtype.ext (hGF _), fun τ => Subtype.ext (hFG _ τ.property)⟩, ?_, ?_⟩
  · intro σ τ
    exact (h₁ _ _).trans (Web.chi_congr (and_iff_right σ.property))
  · intro τ σ
    refine (h₂ _ _).trans (Web.chi_congr ⟨fun h => ?_, fun h => ?_⟩)
    · change σ = G τ.val
      rw [h.2, hGF]
    · change σ = G τ.val at h
      subst h
      exact ⟨hG _ τ.property, (hFG _ τ.property).symm⟩

/-- Every finite recut is a bijection of states. -/
theorem WebRecut.isStateBijection {X Y : FoamCat P k C} (r : WebRecut X Y) :
    IsStateBijection r.iso := by
  have refl (X : FoamCat P k C) : IsStateBijection (Iso.refl X) := by
    have h (σ τ : X.E → Bool) : (𝟙 X : X ⟶ X).val σ τ = Web.chi (X.web.Adm σ ∧ τ = σ) := by
      change X.web.proj σ τ = _
      rw [Web.proj, Matrix.diagonal_apply]
      by_cases h : σ = τ
      · subst h
        rw [ite_eq_left rfl]
        exact Web.chi_congr (and_iff_left rfl).symm
      · rw [ite_eq_right h, Web.chi_neg fun h' => h h'.2.symm]
    refine isStateBijection_of_graph id id (fun _ h => h) (fun _ h => h) (fun _ => rfl)
      (fun _ _ => rfl) h fun τ σ => (h τ σ).trans (Web.chi_congr ?_)
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨h, rfl⟩
    · rintro ⟨h, rfl⟩
      exact ⟨h, rfl⟩
  induction r with
  | identity X => exact refl X
  | identify h =>
    subst h
    exact refl _
  | relabel X e =>
    have h (σ : X.E → Bool) (τ) : τ ∘ e = σ ↔ τ = σ ∘ e.symm := by
      constructor
      · rintro rfl
        rw [Function.comp_assoc, e.self_comp_symm, Function.comp_id]
      · rintro rfl
        rw [Function.comp_assoc, e.symm_comp_self, Function.comp_id]
    refine isStateBijection_of_graph (fun σ => σ ∘ e.symm) (fun τ => τ ∘ e) (fun σ hσ => ?_)
      (fun τ hτ => (Web.relabel_adm e).mp hτ) (fun σ => ((h σ _).mpr rfl))
      (fun τ _ => ((h _ τ).mp rfl).symm) (fun σ τ => ?_) fun τ σ => ?_
    · refine (Web.relabel_adm e).mpr ?_
      rw [(h σ _).mpr rfl]
      exact hσ
    · exact Web.chi_congr (and_congr_right fun _ => h σ τ)
    · exact Web.chi_congr (and_congr_right fun _ => h σ τ)
  | subdivide X a =>
    refine isStateBijection_of_graph (fun σ => Web.extend (σ a) σ) (fun τ => τ ∘ some)
      (fun σ hσ => (Web.subdivide_adm _ _ _).mpr ⟨hσ, rfl⟩)
      (fun τ hτ => ((Web.subdivide_adm _ _ _).mp hτ).1) (fun _ => rfl) (fun τ hτ => ?_)
      (fun _ _ => rfl) fun _ _ => rfl
    funext x
    cases x
    · exact ((Web.subdivide_adm _ _ _).mp hτ).2.symm
    · rfl
  | offset n r ih => exact ih
  | reverse r ih => exact ih.symm
  | «then» r s ih ih' => exact ih.trans ih'

end ExoticS4.Gl2.Tangle.FoamCat
