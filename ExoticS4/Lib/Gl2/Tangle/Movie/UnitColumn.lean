/- Columns with one nonzero entry (F l.1212–1232, 1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.StackScalar

/-!
# Chain maps with a unit column

A matrix entry of a composite is a sum over all intermediate resolutions and states. If the
column of the second map at the chosen state has a single nonzero entry, equal to one, only one
term contributes. This property is preserved by composition, inverses of isomorphisms and
stacking with a fixed diagram.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle
open CategoryTheory MovieTool

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)] {C : Type}

/-- The colouring `τ` is constant along the arcs of `W`, also across the boundary cuts, where it
restricts to `σ`. -/
structure Through {E : Type} (W : Web (Fin 3) E) (τ : E → Bool) (σ : Fin 3 → Bool) : Prop where
  next : ∀ p, τ (W.next p) = τ p
  out : ∀ c, τ (W.out c) = σ c

namespace Through

variable {E F : Type} {W : Web (Fin 3) E} {V : Web (Fin 3) F} {τ : E → Bool} {υ : F → Bool}
  {σ : Fin 3 → Bool}

/-- Such a colouring is admissible. -/
theorem adm (h : Through W τ σ) : W.Adm τ := fun p _ => h.next p

/-- Colourings with the same boundary stack. -/
theorem stack (h : Through W τ σ) (h' : Through V υ σ) :
    Through (ReidemeisterThree.stackWeb W V) (Sum.elim τ υ) σ where
  next p := by
    have hn (q : E ⊕ F) : Sum.elim τ υ ((W.tensor V).next q) = Sum.elim τ υ q := by
      rcases q with q | q
      · exact h.next q
      · exact h'.next q
    have ho (c : Fin 3 ⊕ Fin 3) : Sum.elim τ υ ((W.tensor V).out c) = Sum.elim σ σ c := by
      rcases c with c | c
      · exact h.out c
      · exact h'.out c
    by_cases hp : p ∈ Set.range (W.tensor V).out
    · obtain ⟨c, rfl⟩ := hp
      refine (congrArg (Sum.elim τ υ) (Web.reglue_next_out (W.tensor V)
        (Equiv.sumComm (Fin 3) (Fin 3)) c)).trans ((hn _).trans ((ho _).trans ?_))
      rw [ho]
      rcases c with c | c <;> rfl
    · exact (congrArg (Sum.elim τ υ) (Web.reglue_next_of_notMem (W.tensor V)
        (Equiv.sumComm (Fin 3) (Fin 3)) hp)).trans (hn p)
  out c := by
    fin_cases c
    · exact h.out 0
    · exact h.out 1
    · exact h'.out 2

end Through

/-- The column of `φ` at the state `τ` of the resolution `j` has one nonzero entry. It lies at
the state `σ` of the resolution `i`, and is equal to one. -/
structure UnitColumn {K L : Cx (FoamCat P k C)} (φ : K ⟶ L) (i : K.X.ι)
    (σ : (K.X.X i).E → Bool) (j : L.X.ι) (τ : (L.X.X j).E → Bool) : Prop where
  one : (φ.f i j).val σ τ = 1
  unique : ∀ t υ, (φ.f t j).val υ τ ≠ 0 →
    (⟨t, υ⟩ : Σ t, (K.X.X t).E → Bool) = ⟨i, σ⟩

namespace UnitColumn

variable {K L N : Cx (FoamCat P k C)}

/-- A matrix entry of a composite, as a sum over intermediate states. -/
theorem comp_apply (φ : K ⟶ L) (ψ : L ⟶ N) (i : K.X.ι) (l : N.X.ι)
    (σ : (K.X.X i).E → Bool) (ρ : (N.X.X l).E → Bool) :
    ((φ ≫ ψ).f i l).val σ ρ = ∑ t, ∑ υ, (φ.f i t).val σ υ * (ψ.f t l).val υ ρ := by
  let e : (K.X.X i ⟶ N.X.X l) →+ R :=
    { toFun := fun f => f.val σ ρ, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change e (∑ t, φ.f i t ≫ ψ.f t l) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun t _ => by
    change (φ.f i t ≫ ψ.f t l).val σ ρ = _
    rw [FoamCat.comp_val, Matrix.mul_apply]

/-- Composition with a unit column selects one entry of the first map. -/
theorem comp_entry {φ : K ⟶ L} {ψ : L ⟶ N} {j : L.X.ι} {τ : (L.X.X j).E → Bool} {l : N.X.ι}
    {ρ : (N.X.X l).E → Bool} (h : UnitColumn ψ j τ l ρ) (i : K.X.ι)
    (σ : (K.X.X i).E → Bool) : ((φ ≫ ψ).f i l).val σ ρ = (φ.f i j).val σ τ := by
  rw [comp_apply, Finset.sum_eq_single j, Finset.sum_eq_single τ, h.one, mul_one]
  · intro υ _ hυ
    rw [not_not.mp fun hn => hυ (eq_of_heq (Sigma.mk.inj (h.unique j υ hn)).2), mul_zero]
  · simp
  · intro t _ ht
    refine Finset.sum_eq_zero fun υ _ => ?_
    rw [not_not.mp fun hn => ht (Sigma.mk.inj (h.unique t υ hn)).1, mul_zero]
  · simp

/-- Unit columns compose. -/
theorem comp {φ : K ⟶ L} {ψ : L ⟶ N} {i : K.X.ι} {σ : (K.X.X i).E → Bool} {j : L.X.ι}
    {τ : (L.X.X j).E → Bool} {l : N.X.ι} {ρ : (N.X.X l).E → Bool}
    (h : UnitColumn φ i σ j τ) (h' : UnitColumn ψ j τ l ρ) : UnitColumn (φ ≫ ψ) i σ l ρ where
  one := (h'.comp_entry i σ).trans h.one
  unique t υ hn := h.unique t υ (h'.comp_entry (φ := φ) t υ ▸ hn)

/-- The identity has a unit column at every admissible state. -/
theorem id (K : Cx (FoamCat P k C)) (i : K.X.ι) (σ : (K.X.X i).E → Bool)
    (hσ : (K.X.X i).web.Adm σ) : UnitColumn (𝟙 K) i σ i σ where
  one := by
    rw [Cx.id_f, Mat_.id_apply_self, FoamCat.id_val, Web.proj_apply_self, Web.chi_pos hσ]
  unique t υ hn := by
    rw [Cx.id_f] at hn
    by_cases ht : t = i
    · subst ht
      rw [Mat_.id_apply_self, FoamCat.id_val] at hn
      by_cases hs : υ = σ
      · rw [hs]
      · exact (hn (Web.proj_apply_ne _ hs)).elim
    · rw [Mat_.id_apply_of_ne _ _ _ ht] at hn
      exact (hn rfl).elim

/-- The inverse of an isomorphism with a unit column at an admissible state has a unit column
in the other direction. -/
theorem inv (e : K ≅ L) {i : K.X.ι} {σ : (K.X.X i).E → Bool} {j : L.X.ι}
    {τ : (L.X.X j).E → Bool} (h : UnitColumn e.hom i σ j τ) (hτ : (L.X.X j).web.Adm τ) :
    UnitColumn e.inv j τ i σ := by
  have key (t : L.X.ι) (υ : (L.X.X t).E → Bool) :
      (e.inv.f t i).val υ σ = ((𝟙 L : L ⟶ L).f t j).val υ τ := by
    rw [← h.comp_entry (φ := e.inv) t υ, e.inv_hom_id]
  exact ⟨(key j τ).trans (id L j τ hτ).one, fun t υ hn => (id L j τ hτ).unique t υ (key t υ ▸ hn)⟩

/-- A unit column whose entries all lie in one block. -/
theorem of_block {φ : K ⟶ L} {i : K.X.ι} {j : L.X.ι} (f : K.X.X i ⟶ L.X.X j)
    (hf : φ.f i j = f) (h₀ : ∀ t, t ≠ i → φ.f t j = 0) {σ : (K.X.X i).E → Bool}
    {τ : (L.X.X j).E → Bool} (h : f.val σ τ = 1 ∧ ∀ υ, f.val υ τ ≠ 0 → υ = σ) :
    UnitColumn φ i σ j τ where
  one := hf ▸ h.1
  unique t υ hn := by
    by_cases ht : t = i
    · subst ht
      rw [h.2 υ (hf ▸ hn)]
    · rw [h₀ t ht] at hn
      exact (hn rfl).elim

/-- A recut has a unit column if the recut of the chosen resolution does. -/
theorem recut (r : CubeRecut K L) (i : K.X.ι) {σ : (K.X.X i).E → Bool}
    {τ : (L.X.X (r.vertex i)).E → Bool} (h₁ : (r.term i).iso.hom.val σ τ = 1)
    (h : ∀ υ, (r.term i).iso.hom.val υ τ ≠ 0 → υ = σ) :
    UnitColumn r.iso.hom i σ (r.vertex i) τ where
  one := (congrArg (fun f : K.X.X i ⟶ L.X.X (r.vertex i) => f.val σ τ) (r.matrix_vertex i)).trans h₁
  unique t υ hn := by
    by_cases ht : t = i
    · subst ht
      rw [h υ fun h₀ => hn ((congrArg (fun f : K.X.X t ⟶ L.X.X (r.vertex t) => f.val υ τ)
        (r.matrix_vertex t)).trans h₀)]
    · refine (hn ?_).elim
      have hm : r.matrix t (r.vertex i) = 0 := dite_eq_right fun he => ht (r.vertex.injective he)
      exact congrArg (fun f : K.X.X t ⟶ L.X.X (r.vertex i) => f.val υ τ) hm

/-- A map whose row at `σ` is the indicator of one state selects one entry of the next map. -/
theorem row_entry {φ : K ⟶ L} (ψ : L ⟶ N) {i : K.X.ι} {j : L.X.ι} (f : K.X.X i ⟶ L.X.X j)
    (hf : φ.f i j = f) (h₀ : ∀ t, t ≠ j → φ.f i t = 0) {σ : (K.X.X i).E → Bool}
    {τ : (L.X.X j).E → Bool} (h : ∀ υ, f.val σ υ = Web.chi (υ = τ)) (l : N.X.ι)
    (ρ : (N.X.X l).E → Bool) : ((φ ≫ ψ).f i l).val σ ρ = (ψ.f j l).val τ ρ := by
  rw [comp_apply, Finset.sum_eq_single j, Finset.sum_eq_single τ, hf, h, Web.chi_pos rfl, one_mul]
  · intro υ _ hυ
    rw [hf, h, Web.chi_neg hυ, zero_mul]
  · simp
  · intro t _ ht
    refine Finset.sum_eq_zero fun υ _ => ?_
    rw [h₀ t ht]
    exact zero_mul _
  · simp

open ReidemeisterThree

/-- Unit columns are preserved by stacking a fixed diagram below. -/
theorem above {A A' : Diagram P k (Fin 3)} (E : Diagram P k (Fin 3)) {φ : A.complex ⟶ A'.complex}
    {i : A.complex.X.ι} {j : A'.complex.X.ι} {σ : (A.complex.X.X i).E → Bool}
    {τ : (A'.complex.X.X j).E → Bool} (h : UnitColumn φ i σ j τ) (e : E.complex.X.ι)
    (ε : (E.complex.X.X e).E → Bool)
    (ha : (stackWeb (A.complex.X.X i).web (E.complex.X.X e).web).Adm (Sum.elim σ ε))
    (he : (E.complex.X.X e).web.Adm ε) :
    UnitColumn ((ReidemeisterThree.above E).map φ) (i, e) (Sum.elim σ ε) (j, e) (Sum.elim τ ε) := by
  have hi := id E.complex e ε he
  refine ⟨(stackHom_apply (φ.f i j) ((𝟙 E.complex : E.complex ⟶ _).f e e) _ _ ha).trans
    ((congrArg₂ (· * ·) h.one hi.one).trans (one_mul 1)), ?_⟩
  rintro ⟨t, e'⟩ υ hn
  have hs := ((((ReidemeisterThree.above E).map φ).f (t, e') (j, e)).property.supported _ _ hn).1
  have hm := mt ((stackHom_apply (φ.f t j) ((𝟙 E.complex : E.complex ⟶ _).f e' e) υ
    (Sum.elim τ ε) hs).trans ·) hn
  obtain ⟨rfl, h₁⟩ := Sigma.mk.inj (h.unique t (υ ∘ Sum.inl) fun h₀ =>
    hm ((congrArg (· * _) h₀).trans (zero_mul _)))
  obtain ⟨rfl, h₂⟩ := Sigma.mk.inj (hi.unique e' (υ ∘ Sum.inr) fun h₀ =>
    hm ((congrArg (_ * ·) h₀).trans (mul_zero _)))
  rw [← eq_of_heq h₁, ← eq_of_heq h₂]
  exact congrArg _ (Sum.elim_comp_inl_inr υ).symm

/-- Unit columns are preserved by stacking a fixed diagram above. -/
theorem below (D : Diagram P k (Fin 3)) {B B' : Diagram P k (Fin 3)} {φ : B.complex ⟶ B'.complex}
    {i : B.complex.X.ι} {j : B'.complex.X.ι} {σ : (B.complex.X.X i).E → Bool}
    {τ : (B'.complex.X.X j).E → Bool} (h : UnitColumn φ i σ j τ) (d : D.complex.X.ι)
    (δ : (D.complex.X.X d).E → Bool)
    (ha : (stackWeb (D.complex.X.X d).web (B.complex.X.X i).web).Adm (Sum.elim δ σ))
    (hd : (D.complex.X.X d).web.Adm δ) :
    UnitColumn ((ReidemeisterThree.below D).map φ) (d, i) (Sum.elim δ σ) (d, j) (Sum.elim δ τ) := by
  have hi := id D.complex d δ hd
  refine ⟨(stackHom_apply ((𝟙 D.complex : D.complex ⟶ _).f d d) (φ.f i j) _ _ ha).trans
    ((congrArg₂ (· * ·) hi.one h.one).trans (one_mul 1)), ?_⟩
  rintro ⟨d', t⟩ υ hn
  have hs := ((((ReidemeisterThree.below D).map φ).f (d', t) (d, j)).property.supported _ _ hn).1
  have hm := mt ((stackHom_apply ((𝟙 D.complex : D.complex ⟶ _).f d' d) (φ.f t j) υ
    (Sum.elim δ τ) hs).trans ·) hn
  obtain ⟨rfl, h₁⟩ := Sigma.mk.inj (hi.unique d' (υ ∘ Sum.inl) fun h₀ =>
    hm ((congrArg (· * _) h₀).trans (zero_mul _)))
  obtain ⟨rfl, h₂⟩ := Sigma.mk.inj (h.unique t (υ ∘ Sum.inr) fun h₀ =>
    hm ((congrArg (_ * ·) h₀).trans (mul_zero _)))
  rw [← eq_of_heq h₁, ← eq_of_heq h₂]
  exact congrArg _ (Sum.elim_comp_inl_inr υ).symm

end UnitColumn

end ExoticS4.Gl2.Tangle
