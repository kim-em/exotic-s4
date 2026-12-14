/- Interchanging two tensor factors with the same retained cuts (F l.1274–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.DiagramReorder

/-! # The Koszul interchange of two factors with fixed retained ends -/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.Diagram

open Equiv

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)] {B C D : Type}

/-- Swap two tensor factors, transporting the permutation of cut labels and the embedding
of the retained boundary through the same sum equivalence (F l.1195–1196, 1274–1283). -/
def swapTensorFactors (θ : Perm (C ⊕ D)) (f : B ↪ C ⊕ D)
    (X : Diagram P k C) (Y : Diagram P k D) :
    (compose θ f X Y).Reordering
      (compose ((sumComm C D).permCongr θ) (f.trans (sumComm C D).toEmbedding) Y X) where
  left := .refl _
  right := .refl _
  arc := sumComm X.smoothing.E Y.smoothing.E
  smoothing := by
    let e := sumComm C D
    let g := sumComm X.smoothing.E Y.smoothing.E
    let W := X.smoothing.web.tensor Y.smoothing.web
    let T := Y.smoothing.web.tensor X.smoothing.web
    have hout (c : C ⊕ D) : T.out (e c) = g (W.out c) := by cases c <;> rfl
    have hnext (a : X.smoothing.E ⊕ Y.smoothing.E) : T.next (g a) = g (W.next a) := by
      cases a <;> rfl
    refine (relabel_eq_iff _).mpr ⟨?_, fun b => hout (f b), add_comm _ _⟩
    intro a
    change (T.reglue (e.permCongr θ)).next (g a) = g ((W.reglue θ).next a)
    by_cases ha : a ∈ Set.range W.out
    · obtain ⟨c, rfl⟩ := ha
      rw [← hout, T.reglue_next_out, W.reglue_next_out, permCongr_apply, e.symm_apply_apply,
        hout, hnext]
    · have ht : g a ∉ Set.range T.out := by
        rintro ⟨c, hc⟩
        obtain ⟨d, rfl⟩ := e.surjective c
        exact ha ⟨d, g.injective ((hout d).symm.trans hc)⟩
      rw [T.reglue_next_of_notMem _ ht, W.reglue_next_of_notMem _ ha]
      exact hnext a
  crossing := sumComm X.Crossing Y.Crossing
  pair := by rintro (c | c) <;> rfl
  base := by rintro (c | c) <;> rfl

/-- Swapping tensor factors leaves the choice of smoothing at each physical crossing
unchanged (F l.1274–1283). -/
theorem swapTensorFactors_vertex (θ : Perm (C ⊕ D)) (f : B ↪ C ⊕ D)
    (X : Diagram P k C) (Y : Diagram P k D) (i : (compose θ f X Y).complex.X.ι) :
    (swapTensorFactors θ f X Y).vertex i = (i.2, i.1) := by
  apply (compose ((sumComm C D).permCongr θ)
    (f.trans (sumComm C D).toEmbedding) Y X).bits.injective
  funext c
  rcases c with c | c
  · exact (swapTensorFactors θ f X Y).bits_vertex i (.inr c)
  · exact (swapTensorFactors θ f X Y).bits_vertex i (.inl c)

private theorem negOnePow_sum {A : Type} [Fintype A] (d : A → ℤ) :
    (∑ a, d a).negOnePow = ∏ a, (d a).negOnePow := by
  classical
  have hs (s : Finset A) : (∑ a ∈ s, d a).negOnePow = ∏ a ∈ s, (d a).negOnePow := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha hs => rw [Finset.sum_insert ha, Finset.prod_insert ha, Int.negOnePow_add, hs]
  exact hs Finset.univ

/-- Only pairs of crossings from different factors are inverted. Their product is
`(-1)^(h₁ h₂)` at a resolution of factor degrees `h₁` and `h₂` (F l.1283). -/
theorem swapTensorFactors_sign (θ : Perm (C ⊕ D)) (f : B ↪ C ⊕ D)
    (X : Diagram P k C) (Y : Diagram P k D) (i : (compose θ f X Y).complex.X.ι) :
    (swapTensorFactors θ f X Y).sign ((swapTensorFactors θ f X Y).vertex i) =
      (X.complex.deg i.1 * Y.complex.deg i.2).negOnePow := by
  let ρ := swapTensorFactors θ f X Y
  let Z := compose ((sumComm C D).permCongr θ) (f.trans (sumComm C D).toEmbedding) Y X
  have hdeg : (fun c => Z.degrees (ρ.vertex i) (ρ.crossing c)) =
      (compose θ f X Y).degrees i := funext (ρ.degrees_vertex i)
  change ρ.sign (ρ.vertex i) = _
  unfold Reordering.sign
  rw [hdeg]
  have hleft (x y : X.Crossing) : ¬ (X.Before x y ∧ X.Before y x) :=
    fun h => asymm_of X.Before h.1 h.2
  have hright (x y : Y.Crossing) : ¬ (Y.Before x y ∧ Y.Before y x) :=
    fun h => asymm_of Y.Before h.1 h.2
  have he : Koszul.reorderSign (Sum.Lex X.Before Y.Before)
      (fun x y => Sum.Lex Y.Before X.Before ((sumComm _ _) x) ((sumComm _ _) y))
      (Sum.elim (X.degrees i.1) (Y.degrees i.2)) =
      (X.complex.deg i.1 * Y.complex.deg i.2).negOnePow := by
    classical
    unfold Koszul.reorderSign
    simp only [sumComm_apply, Fintype.prod_sum_type, Sum.swap_inl, Sum.elim_inl, Sum.swap_inr,
      Sum.elim_inr, Sum.lex_inl_inl, Sum.lex_inr_inr, hleft, hright, Sum.Lex.sep, and_self,
      ↓reduceIte, Sum.lex_inr_inl, Finset.prod_const_one, one_mul, mul_one]
    simp_rw [← negOnePow_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← X.deg_eq_sum, ← Y.deg_eq_sum]
  have hd (c : (compose θ f X Y).Crossing) :
      (compose θ f X Y).degrees i c = Sum.elim (X.degrees i.1) (Y.degrees i.2) c := by
    cases c <;> rfl
  rw [funext hd]
  exact he

end ExoticS4.Gl2.Tangle.Diagram
