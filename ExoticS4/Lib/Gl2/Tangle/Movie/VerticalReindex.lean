/- Renumbering the cuts of a vertical composite (F l.1195–1196, 1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.VerticalStack
import all ExoticS4.Lib.Gl2.Tangle.Movie.VerticalStack

/-!
# Vertical composition and renumbering of cuts

Renumbering the cuts of two diagrams and composing them vertically is the same as composing
them and renumbering the cuts of the composite.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.Vertical
open CategoryTheory MovieTool Equiv
open scoped Web

variable {C B : Type} (s : C → Bool) (e : B ≃ C)

/-- Renumbering the cuts commutes with vertical composition of webs. -/
theorem web_reindex {E F : Type} (W : Web C E) (V : Web C F) :
    web (s ∘ e) (W.reindex e.toEmbedding) (V.reindex e.toEmbedding) =
      (web s W V).reindex e.toEmbedding := by
  have hr {G : Type} (U : Web C G) {p : G} (hp : p ∉ Set.range (U.reindex e.toEmbedding).out) :
      p ∉ Set.range U.out := by
    rintro ⟨c, rfl⟩
    exact hp ⟨e.symm c, congrArg U.out (e.apply_symm_apply c)⟩
  refine Web.ext (Equiv.ext fun x => ?_) (Function.Embedding.ext fun c => ?_)
  · rcases x with p | p
    · by_cases hp : p ∈ Set.range (W.reindex e.toEmbedding).out
      · obtain ⟨c, rfl⟩ := hp
        exact (web_next_upper _ _ _ c).trans (web_next_upper s W V (e c)).symm
      · exact (web_next_inl _ _ _ p hp).trans (web_next_inl s W V p (hr W hp)).symm
    · by_cases hp : p ∈ Set.range (V.reindex e.toEmbedding).out
      · obtain ⟨c, rfl⟩ := hp
        exact (web_next_lower _ _ _ c).trans (web_next_lower s W V (e c)).symm
      · exact (web_next_inr _ _ _ p hp).trans (web_next_inr s W V p (hr V hp)).symm
  · by_cases h : s (e c) = true
    · exact (web_out_top (s ∘ e) _ _ (c := c) h).trans (web_out_top s W V h).symm
    · exact (web_out_bottom (s ∘ e) _ _ (c := c) h).trans (web_out_bottom s W V h).symm

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}

/-- Renumbering the cuts of a web object. -/
def renumber (X : FoamCat P k C) : FoamCat P k B := ⟨X.E, X.web.reindex e.toEmbedding, X.shift⟩

theorem object_reindex (X Y : FoamCat P k C) :
    (object (s ∘ e) (renumber e X) (renumber e Y)).relabel (Equiv.refl _) =
      renumber e (object s X Y) := by
  simp only [object, renumber, FoamCat.relabel, web_reindex]
  rfl

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The finite recut of one resolution keeps every arc. -/
def reindexTerm (X Y : FoamCat P k C) : FoamCat.WebRecut
    (object (s ∘ e) (renumber e X) (renumber e Y)) (renumber e (object s X Y)) :=
  (FoamCat.WebRecut.relabel _ (Equiv.refl _)).then (.identify (object_reindex s e X Y))

private theorem reindex_entry (D : Diagram P k C) (f : D.complex.X ⟶ D.complex.X)
    (g : (Diagram.close e.toEmbedding D).complex.X ⟶ (Diagram.close e.toEmbedding D).complex.X)
    (i j : D.complex.X.ι) (h : g i j = (FoamCat.reindex e.toEmbedding).map (f i j))
    (σ : (D.complex.X.X i).E → Bool) (τ : (D.complex.X.X j).E → Bool)
    (hσ : (D.complex.X.X i).web.Adm σ) :
    entry (Diagram.close e.toEmbedding D) g i j σ τ = entry D f i j σ τ := by
  have ha : ((D.complex.X.X i).web.reindex e.toEmbedding).Adm σ :=
    (Web.reindex_adm _).mpr ⟨hσ, fun c hc => (hc ⟨e.symm c, e.apply_symm_apply c⟩).elim⟩
  unfold entry
  rw [h]
  change (((D.complex.X.X i).web.reindex e.toEmbedding).proj ⬝ (f i j).val) σ τ = _
  rw [Web.proj, Matrix.diagonal_mul, Web.chi_pos ha, one_mul]

private theorem reindex_id (D : Diagram P k C) (i j : D.complex.X.ι) :
    (𝟙 (Diagram.close e.toEmbedding D).complex.X : (Diagram.close e.toEmbedding D).complex.X ⟶ _)
      i j = (FoamCat.reindex e.toEmbedding).map ((𝟙 D.complex.X : D.complex.X ⟶ _) i j) := by
  by_cases h : i = j
  · subst h
    rw [Mat_.id_apply_self, Mat_.id_apply_self, CategoryTheory.Functor.map_id]
    rfl
  · refine (Mat_.id_apply_of_ne (Diagram.close e.toEmbedding D).complex.X i j h).trans ?_
    rw [Mat_.id_apply_of_ne D.complex.X i j h, Functor.map_zero]

/-- Renumbering the cuts leaves the differential unchanged on every state. -/
private theorem reindex_d (D E : Diagram P k C) (p q : D.complex.X.ι × E.complex.X.ι)
    (σ : (D.complex.X.X p.1).E ⊕ (E.complex.X.X p.2).E → Bool)
    (τ : (D.complex.X.X q.1).E ⊕ (E.complex.X.X q.2).E → Bool)
    (h : (web (s ∘ e) ((D.complex.X.X p.1).web.reindex e.toEmbedding)
      ((E.complex.X.X p.2).web.reindex e.toEmbedding)).Adm σ) :
    entry (stack (s ∘ e) (.close e.toEmbedding D) (.close e.toEmbedding E)) (Cx.d _) p q σ τ =
      entry (.close e.toEmbedding (stack s D E)) (Cx.d _) p q σ τ := by
  have h' : (web s (D.complex.X.X p.1).web (E.complex.X.X p.2).web).Adm σ := by
    rw [web_reindex] at h
    exact ((Web.reindex_adm _).mp h).1
  have hl := adm_upper s h'
  have hr := adm_lower s h'
  refine (stack_d_entry (s ∘ e) (.close e.toEmbedding D) (.close e.toEmbedding E) p q σ τ
    h).trans ?_
  refine Eq.trans ?_ (reindex_entry e (stack s D E) (stack s D E).complex.d _ p q rfl σ τ
    h').symm
  have d₁ := reindex_entry e D D.complex.d (Diagram.close e.toEmbedding D).complex.d p.1 q.1 rfl
    (σ ∘ Sum.inl) (τ ∘ Sum.inl) hl
  have d₂ := reindex_entry e E E.complex.d (Diagram.close e.toEmbedding E).complex.d p.2 q.2 rfl
    (σ ∘ Sum.inr) (τ ∘ Sum.inr) hr
  have i₁ := reindex_entry e D (𝟙 _) (𝟙 _) p.1 q.1 (reindex_id e D _ _)
    (σ ∘ Sum.inl) (τ ∘ Sum.inl) hl
  have i₂ := reindex_entry e E (𝟙 _) (𝟙 _) p.2 q.2 (reindex_id e E _ _)
    (σ ∘ Sum.inr) (τ ∘ Sum.inr) hr
  have s₁ : entry (.close e.toEmbedding D) (Cx.sgn _) p.1 q.1 (σ ∘ Sum.inl) (τ ∘ Sum.inl) =
      entry D D.complex.sgn p.1 q.1 (σ ∘ Sum.inl) (τ ∘ Sum.inl) :=
    (sgn_entry (.close e.toEmbedding D) _ _ _ _).trans
      ((congrArg _ i₁).trans (sgn_entry D _ _ _ _).symm)
  exact (congrArg₂ (· + ·) (congrArg₂ (· * ·) d₁ i₂) (congrArg₂ (· * ·) s₁ d₂)).trans
    (stack_d_entry s D E p q σ τ h').symm

/-- Renumbering the cuts commutes with every signed edge (F l.1272–1283). -/
theorem reindex_edge (D E : Diagram P k C) (a a' : D.complex.X.ι) (b b' : E.complex.X.ι) :
    (stack (s ∘ e) (.close e.toEmbedding D) (.close e.toEmbedding E)).complex.d (a, b) (a', b') ≫
        (reindexTerm s e (D.complex.X.X a') (E.complex.X.X b')).iso.hom =
      (reindexTerm s e (D.complex.X.X a) (E.complex.X.X b)).iso.hom ≫
        (Diagram.close e.toEmbedding (stack s D E)).complex.d (a, b) (a', b') :=
  relabel_comm
    (X := object (s ∘ e) (renumber e (D.complex.X.X a)) (renumber e (E.complex.X.X b)))
    (X' := object (s ∘ e) (renumber e (D.complex.X.X a')) (renumber e (E.complex.X.X b')))
    (Y := renumber e (object s (D.complex.X.X a) (E.complex.X.X b)))
    (Y' := renumber e (object s (D.complex.X.X a') (E.complex.X.X b')))
    (Equiv.refl ((D.complex.X.X a).E ⊕ (E.complex.X.X b).E))
    (Equiv.refl ((D.complex.X.X a').E ⊕ (E.complex.X.X b').E)) _ _ _ _
    (relabel_val (X := object (s ∘ e) (renumber e (D.complex.X.X a))
      (renumber e (E.complex.X.X b))) _ (object_reindex s e _ _))
    (relabel_val (X := object (s ∘ e) (renumber e (D.complex.X.X a'))
      (renumber e (E.complex.X.X b'))) _ (object_reindex s e _ _))
    fun σ τ h => reindex_d s e D E (a, b) (a', b') σ τ h

/-- Renumbering the cuts commutes with vertical composition. -/
def reindexRecut (D E : Diagram P k C) :
    CubeRecut (stack (s ∘ e) (.close e.toEmbedding D) (.close e.toEmbedding E)).complex
      (Diagram.close e.toEmbedding (stack s D E)).complex where
  vertex := Equiv.refl _
  term := fun (a, b) => reindexTerm s e (D.complex.X.X a) (E.complex.X.X b)
  degree _ := rfl
  edge := fun (a, b) (a', b') => reindex_edge s e D E a a' b b'

end ExoticS4.Gl2.Tangle.Vertical
