/- Paths of canonical states under chain maps (F l.1194–1198, 1281–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.CanonicalStates
public import ExoticS4.Lib.Gl2.Tangle.DiagramReorderStates

/-!
# Paths of canonical states

A chain map carries a canonical state to another with a coefficient if this is its only nonzero
entry into canonical states. The coefficients multiply under composition, and are unchanged when
the map is placed in a larger diagram.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.Diagram
open Equiv CategoryTheory
open scoped Web

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C C' : Type} {D E F : Diagram P k C}

/-- The entries from `(i, σ)` into canonical states are `a` at `(j, τ)` and zero elsewhere. -/
def Carries (φ : D.complex ⟶ E.complex) (i : D.complex.X.ι) (σ : D.smoothing.E → Bool)
    (j : E.complex.X.ι) (τ : E.smoothing.E → Bool) (a : R) : Prop :=
  ∀ j' τ', E.Canonical τ' → entry φ.f i σ j' τ' = Web.chi (j' = j ∧ τ' = τ) * a

namespace Carries

theorem entry_eq {φ : D.complex ⟶ E.complex} {i σ j τ} {a : R} (h : Carries φ i σ j τ a)
    (hτ : E.Canonical τ) : entry φ.f i σ j τ = a := by
  rw [h j τ hτ, Web.chi_pos ⟨rfl, rfl⟩, one_mul]

theorem of_homotopic {φ ψ : D.complex ⟶ E.complex} (hφ : Cx.Homotopic φ ψ) {i σ j τ} {a : R}
    (hσ : D.Canonical σ) (h : Carries φ i σ j τ a) : Carries ψ i σ j τ a :=
  fun j' τ' hτ' => (entry_eq_of_homotopic hφ hσ hτ' i j').symm.trans (h j' τ' hτ')

/-- Compose with any map after `φ`. -/
theorem entry_comp {φ : D.complex ⟶ E.complex} {i σ j τ} {a : R} (hσ : D.Canonical σ)
    (hτ : E.Canonical τ) (h : Carries φ i σ j τ a) (ψ : E.complex ⟶ F.complex)
    (l : F.complex.X.ι) {υ : F.smoothing.E → Bool} (hυ : F.Canonical υ) :
    entry (φ ≫ ψ).f i σ l υ = a * entry ψ.f j τ l υ := by
  classical
  rw [entry_comp_canonical φ ψ hσ hυ, Finset.sum_eq_single τ, Finset.sum_eq_single j]
  · rw [h.entry_eq hτ]
  · intro j' _ hj
    rw [h j' τ hτ, Web.chi_neg fun g => hj g.1, zero_mul, zero_mul]
  · simp
  · intro τ' hτ' hne
    refine Finset.sum_eq_zero fun j' _ => ?_
    rw [h j' τ' (Finset.mem_filter.mp hτ').2, Web.chi_neg fun g => hne g.2, zero_mul, zero_mul]
  · intro hn
    exact (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ⟩)).elim

theorem comp {φ : D.complex ⟶ E.complex} {ψ : E.complex ⟶ F.complex} {i σ j τ l υ} {a b : R}
    (hσ : D.Canonical σ) (hτ : E.Canonical τ) (h : Carries φ i σ j τ a)
    (h' : Carries ψ j τ l υ b) : Carries (φ ≫ ψ) i σ l υ (a * b) := fun l' υ' hυ' => by
  rw [h.entry_comp hσ hτ ψ l' hυ', h' l' υ' hυ', mul_left_comm]

/-- The identity fixes each state. -/
theorem entry_id {i : D.complex.X.ι} {σ : D.smoothing.E → Bool} (h : D.IsState i σ)
    (j : D.complex.X.ι) (τ : D.smoothing.E → Bool) :
    entry (𝟙 D.complex.X) i σ j τ = Web.chi (j = i ∧ τ = σ) := by
  by_cases hij : i = j
  · subst hij
    rw [entry, Mat_.id_apply_self]
    change (D.complex.X.X i).web.proj _ _ = _
    rw [Web.proj, Matrix.diagonal_apply]
    by_cases hs : σ = τ
    · subst hs
      rw [ite_eq_left rfl]
      exact (Web.chi_pos h).trans (Web.chi_pos ⟨rfl, rfl⟩).symm
    · rw [ite_eq_right fun g => hs ((D.arcs i).surjective.injective_comp_right g),
        Web.chi_neg fun g => hs g.2.symm]
  · rw [entry, Mat_.id_apply_of_ne _ _ _ hij, Web.chi_neg fun g => hij g.1.symm]
    rfl

/-- Place a map beside a diagram. -/
theorem tensor {φ : D.complex ⟶ E.complex} {i σ j τ} {a : R} (h : Carries φ i σ j τ a)
    (G : Diagram P k C') {o : G.complex.X.ι} {ρ : G.smoothing.E → Bool} (ho : G.IsState o ρ) :
    Carries (D := D.tensor G) (E := E.tensor G) (FoamCat.tensor.tensorMap φ (𝟙 G.complex))
      (i, o) (Sum.elim σ ρ) (j, o) (Sum.elim τ ρ) a := by
  rintro ⟨j', o'⟩ τ' hτ'
  have hE : E.Canonical (τ' ∘ Sum.inl) := fun c => hτ' (.inl c)
  change entry φ.f i σ j' (τ' ∘ Sum.inl) *
    entry (𝟙 G.complex.X) o ρ o' (τ' ∘ Sum.inr) = _
  rw [h j' _ hE, entry_id ho, mul_right_comm, Web.chi_mul_chi]
  refine congrArg (· * a) (Web.chi_congr ⟨?_, ?_⟩)
  · rintro ⟨⟨rfl, h₁⟩, rfl, h₂⟩
    exact ⟨rfl, (Sum.elim_comp_inl_inr τ').symm.trans (congrArg₂ Sum.elim h₁ h₂)⟩
  · rintro ⟨h₁, rfl⟩
    exact ⟨⟨congrArg Prod.fst h₁, rfl⟩, congrArg Prod.snd h₁, rfl⟩

/-- Place a map in a diagram with other gluing of the ends. -/
theorem reglue (θ : Perm C) {φ : D.complex ⟶ E.complex} {i σ j τ} {a : R}
    (h : Carries φ i σ j τ a) : Carries (D := .reglue θ D) (E := .reglue θ E)
      ((Cx.map (FoamCat.reglue θ)).map φ) i σ j τ a := h

/-- Close a map at a state which is compatible with the gluing. -/
theorem close (f : C' ↪ C) {φ : D.complex ⟶ E.complex} {i σ j τ} {a : R}
    (h : Carries φ i σ j τ a) (hσ : (Diagram.close f D).IsState i σ) :
    Carries (D := .close f D) (E := .close f E) ((Cx.map (FoamCat.reindex f)).map φ)
      i σ j τ a := by
  intro j' τ' hτ'
  change (((D.complex.X.X i).web.reindex f).proj ⬝ (φ.f i j').val) (σ ∘ D.arcs i)
    (τ' ∘ E.arcs j') = _
  rw [Web.proj, Matrix.diagonal_mul]
  exact (congrArg (· * _) (Web.chi_pos hσ)).trans ((one_mul _).trans (h j' τ' hτ'))

/-- Reordering the crossings, at a resolution with all crossings in degree zero. -/
theorem reordering (ρ : D.Reordering E) {i : D.complex.X.ι} (hi : ∀ c, D.degrees i c = 0)
    {σ : D.smoothing.E → Bool} {τ : E.smoothing.E → Bool} (hσ : D.IsState i σ)
    (h : σ ∘ (ρ.left.source ∘ ρ.arc.symm) = τ ∘ ρ.right.source) :
    Carries ρ.iso.hom i σ (ρ.vertex i) τ 1 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact fun _ _ _ => Subsingleton.elim _ _
  have hs (A : Type) (e : A ≃ D.smoothing.E) (σ : D.smoothing.E → Bool) :
      (σ ∘ e) ∘ e.symm = σ := by
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  have hs' (A : Type) (e : A ≃ E.smoothing.E) (σ : E.smoothing.E → Bool) :
      (σ ∘ e) ∘ e.symm = σ := by
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  have hf : ρ.iso.hom.f i (ρ.vertex i) = (ρ.term i).iso.hom := by
    refine (Cx.comp_signs (Y := E.complex.X) ρ.sign ρ.recut.matrix i (ρ.vertex i)).trans ?_
    rw [ρ.sign_eq_one hi, one_smul]
    exact ρ.recut.matrix_vertex i
  -- an entry at an admissible state compares the colours
  have hv (τ' : E.smoothing.E → Bool) (hτ' : E.IsState (ρ.vertex i) τ') :
      entry ρ.iso.hom.f i σ (ρ.vertex i) τ' = Web.chi (τ' = τ) := by
    rw [entry, hf, ρ.term_val i _ _ hτ', hs, hs']
    refine Web.chi_congr ⟨fun g => ?_, ?_⟩
    · exact (ρ.right.source_surjective.injective_comp_right (h.symm.trans g.2)).symm
    · rintro rfl
      exact ⟨hσ, h⟩
  obtain ⟨hz, hm⟩ := (ρ.matches_iso hi).1
  obtain ⟨τ₀, h₀⟩ := hm _ hσ
  have hτ : E.IsState (ρ.vertex i) τ := by
    have h₁ : entry ρ.iso.hom.f i σ (ρ.vertex i) (τ₀ ∘ (E.arcs (ρ.vertex i)).symm) = 1 := by
      rw [entry, h₀, Web.chi_pos]
      rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    have hn := isState_right (h₁.trans_ne one_ne_zero)
    have he := (hv _ hn).symm.trans h₁
    by_cases g : τ₀ ∘ (E.arcs (ρ.vertex i)).symm = τ
    · exact g ▸ hn
    · exact (one_ne_zero (he.symm.trans (Web.chi_neg g))).elim
  intro j' τ' _
  rw [mul_one]
  by_cases hj : j' = ρ.vertex i
  · subst hj
    by_cases hs : E.IsState (ρ.vertex i) τ'
    · rw [hv τ' hs]
      exact Web.chi_congr (and_iff_right rfl).symm
    · have hne : ¬(ρ.vertex i = ρ.vertex i ∧ τ' = τ) := fun g => hs (g.2.symm ▸ hτ)
      rw [Web.chi_neg hne]
      exact by_contra fun g => hs (isState_right g)
  · rw [Web.chi_neg fun g => hj g.1, entry, hz j' hj]
    rfl

end Carries
end ExoticS4.Gl2.Tangle.Diagram
