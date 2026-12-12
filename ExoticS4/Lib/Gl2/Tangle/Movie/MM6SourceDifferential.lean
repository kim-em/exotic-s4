/- The differentials of the common MM6 source (F l.599–601, 1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM6SourceRecut

/-!
# The source recut of MM6 is a chain isomorphism

On a state of the stacked web, the differential of a stack of two diagrams is
`d ⊗ 1 + sgn ⊗ d`, and its identity and sign operator are tensor products. Both
parenthesizations of the word `1+ 2- 1- 2-` therefore have the same four signed terms,
and the finite recuts of `MM6SourceRecut` commute with the differentials.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.Movie.MM6

open CategoryTheory ReidemeisterThree MovieTool
open scoped Web

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- A matrix entry of an endomorphism of the family underlying a diagram. -/
private abbrev entry (D : Diagram P k (Fin 3)) (f : D.complex.X ⟶ D.complex.X)
    (i j : D.complex.X.ι) : Matrix ((D.complex.X.X i).E → Bool) ((D.complex.X.X j).E → Bool) R :=
  (f i j).val

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem stackWeb_adm_right {E F : Type} {W : Web (Fin 3) E} {V : Web (Fin 3) F}
    {σ : E ⊕ F → Bool} (h : (stackWeb W V).Adm σ) : V.Adm (σ ∘ Sum.inr) :=
  (Web.tensor_adm.mp ((Web.reglue_adm _).mp ((Web.reindex_adm _).mp h).1)).2

private theorem stack_map_apply (D E : Diagram P k (Fin 3)) (f : D.complex.X ⟶ D.complex.X)
    (g : E.complex.X ⟶ E.complex.X) (p q : D.complex.X.ι × E.complex.X.ι)
    (σ : (D.complex.X.X p.1).E ⊕ (E.complex.X.X p.2).E → Bool)
    (τ : (D.complex.X.X q.1).E ⊕ (E.complex.X.X q.2).E → Bool)
    (h : (stackWeb (D.complex.X.X p.1).web (E.complex.X.X p.2).web).Adm σ) :
    ((FoamCat.reindex stackingBoundary).map ((FoamCat.reglue (Equiv.sumComm (Fin 3) (Fin 3))).map
      (FoamCat.tensor.map (f p.1 q.1) (g p.2 q.2)))).val σ τ =
      entry D f p.1 q.1 (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
        entry E g p.2 q.2 (σ ∘ Sum.inr) (τ ∘ Sum.inr) := by
  change ((stackWeb (D.complex.X.X p.1).web (E.complex.X.X p.2).web).proj ⬝
    Web.tmul (f p.1 q.1).val (g p.2 q.2).val) σ τ = _
  rw [Web.proj, Matrix.diagonal_mul, Web.chi_pos h, one_mul]
  rfl

private theorem stack_d_entry (D E : Diagram P k (Fin 3)) (p q : D.complex.X.ι × E.complex.X.ι)
    (σ : (D.complex.X.X p.1).E ⊕ (E.complex.X.X p.2).E → Bool)
    (τ : (D.complex.X.X q.1).E ⊕ (E.complex.X.X q.2).E → Bool)
    (h : (stackWeb (D.complex.X.X p.1).web (E.complex.X.X p.2).web).Adm σ) :
    entry (stack D E) (stack D E).complex.d p q σ τ =
      entry D D.complex.d p.1 q.1 (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
          entry E (𝟙 _) p.2 q.2 (σ ∘ Sum.inr) (τ ∘ Sum.inr) +
        entry D D.complex.sgn p.1 q.1 (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
          entry E E.complex.d p.2 q.2 (σ ∘ Sum.inr) (τ ∘ Sum.inr) := by
  rw [← stack_map_apply D E _ _ p q σ τ h, ← stack_map_apply D E _ _ p q σ τ h]
  unfold entry
  rw [stack_d_apply, tensor_d_apply, Functor.map_add, Functor.map_add]
  rfl

private theorem stack_id_entry (D E : Diagram P k (Fin 3)) (p q : D.complex.X.ι × E.complex.X.ι)
    (σ : (D.complex.X.X p.1).E ⊕ (E.complex.X.X p.2).E → Bool)
    (τ : (D.complex.X.X q.1).E ⊕ (E.complex.X.X q.2).E → Bool)
    (h : (stackWeb (D.complex.X.X p.1).web (E.complex.X.X p.2).web).Adm σ) :
    entry (stack D E) (𝟙 _) p q σ τ =
      entry D (𝟙 _) p.1 q.1 (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
        entry E (𝟙 _) p.2 q.2 (σ ∘ Sum.inr) (τ ∘ Sum.inr) := by
  rw [← stack_map_apply D E _ _ p q σ τ h]
  have ht := congrFun (congrFun (FoamCat.tensor.matMap_id D.complex.X E.complex.X) p) q
  have hs : (𝟙 (stack D E).complex.X : (stack D E).complex.X ⟶ _) p q =
      (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue (Equiv.sumComm (Fin 3) (Fin 3))).map
        ((𝟙 (FoamCat.tensor.matObj D.complex.X E.complex.X) :
          FoamCat.tensor.matObj D.complex.X E.complex.X ⟶ _) p q)) := by
    by_cases hpq : p = q
    · subst hpq
      rw [Mat_.id_apply_self, Mat_.id_apply_self, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id]
      rfl
    · rw [Mat_.id_apply_of_ne _ _ _ hpq, Mat_.id_apply_of_ne _ _ _ hpq, Functor.map_zero,
        Functor.map_zero]
  unfold entry
  rw [hs, ← ht]
  rfl

private theorem sgn_entry (D : Diagram P k (Fin 3)) (i j : D.complex.X.ι)
    (σ : (D.complex.X.X i).E → Bool) (τ : (D.complex.X.X j).E → Bool) :
    entry D D.complex.sgn i j σ τ =
      (((D.complex.deg i).negOnePow : ℤ) : R) * entry D (𝟙 _) i j σ τ := by
  rcases Int.even_or_odd (D.complex.deg i) with h | h
  · simp [entry, Cx.sgn, Int.negOnePow_even _ h]
  · simp [entry, Cx.sgn, Int.negOnePow_odd _ h]

private theorem stack_sgn_entry (D E : Diagram P k (Fin 3)) (p q : D.complex.X.ι × E.complex.X.ι)
    (σ : (D.complex.X.X p.1).E ⊕ (E.complex.X.X p.2).E → Bool)
    (τ : (D.complex.X.X q.1).E ⊕ (E.complex.X.X q.2).E → Bool)
    (h : (stackWeb (D.complex.X.X p.1).web (E.complex.X.X p.2).web).Adm σ) :
    entry (stack D E) (stack D E).complex.sgn p q σ τ =
      entry D D.complex.sgn p.1 q.1 (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
        entry E E.complex.sgn p.2 q.2 (σ ∘ Sum.inr) (τ ∘ Sum.inr) := by
  rw [sgn_entry, sgn_entry, sgn_entry, stack_id_entry D E p q σ τ h]
  have hd : (stack D E).complex.deg p = D.complex.deg p.1 + E.complex.deg p.2 := rfl
  rw [hd, Int.negOnePow_add]
  push_cast
  ring

/-- Reassociate four families of arcs in their crossing order. -/
private def reassociate (E₁ E₂ E₃ E₄ : Type) : ((E₁ ⊕ E₂) ⊕ E₃) ⊕ E₄ ≃ E₁ ⊕ ((E₂ ⊕ E₃) ⊕ E₄) where
  toFun
    | .inl (.inl (.inl a)) => .inl a
    | .inl (.inl (.inr b)) => .inr (.inl (.inl b))
    | .inl (.inr c) => .inr (.inl (.inr c))
    | .inr d => .inr (.inr d)
  invFun
    | .inl a => .inl (.inl (.inl a))
    | .inr (.inl (.inl b)) => .inl (.inl (.inr b))
    | .inr (.inl (.inr c)) => .inl (.inr c)
    | .inr (.inr d) => .inr d
  left_inv := by rintro (((_ | _) | _) | _) <;> rfl
  right_inv := by rintro (_ | ((_ | _) | _)) <;> rfl

/-- The two parenthesizations of a stack of four diagrams have the same differential. -/
private theorem reassociate_d (D₁ D₂ D₃ D₄ : Diagram P k (Fin 3))
    (a a' : D₁.complex.X.ι) (b b' : D₂.complex.X.ι) (c c' : D₃.complex.X.ι) (d d' : D₄.complex.X.ι)
    (σ : (((D₁.complex.X.X a).E ⊕ (D₂.complex.X.X b).E) ⊕ (D₃.complex.X.X c).E) ⊕
      (D₄.complex.X.X d).E → Bool)
    (τ : (((D₁.complex.X.X a').E ⊕ (D₂.complex.X.X b').E) ⊕ (D₃.complex.X.X c').E) ⊕
      (D₄.complex.X.X d').E → Bool)
    (h : (stackWeb (stackWeb (stackWeb (D₁.complex.X.X a).web (D₂.complex.X.X b).web)
      (D₃.complex.X.X c).web) (D₄.complex.X.X d).web).Adm σ)
    (h' : (stackWeb (D₁.complex.X.X a).web (stackWeb (stackWeb (D₂.complex.X.X b).web
      (D₃.complex.X.X c).web) (D₄.complex.X.X d).web)).Adm (σ ∘ (reassociate _ _ _ _).symm)) :
    entry (stack (stack (stack D₁ D₂) D₃) D₄) (Cx.d _) (((a, b), c), d) (((a', b'), c'), d') σ τ =
      entry (stack D₁ (stack (stack D₂ D₃) D₄)) (Cx.d _) (a, ((b, c), d)) (a', ((b', c'), d'))
        (σ ∘ (reassociate _ _ _ _).symm) (τ ∘ (reassociate _ _ _ _).symm) := by
  have h₁ := stackWeb_adm_left h
  have h₂ := stackWeb_adm_left h₁
  have h₃ := stackWeb_adm_right h'
  have h₄ := stackWeb_adm_left h₃
  refine (stack_d_entry (stack (stack D₁ D₂) D₃) D₄ ((((a, b), c), d)) (((a', b'), c'), d')
    σ τ h).trans ?_
  refine Eq.trans ?_ (stack_d_entry D₁ (stack (stack D₂ D₃) D₄) (a, ((b, c), d))
    (a', ((b', c'), d')) _ _ h').symm
  dsimp only
  rw [stack_d_entry (stack D₁ D₂) D₃ ((a, b), c) ((a', b'), c') _ _ h₁,
    stack_sgn_entry (stack D₁ D₂) D₃ ((a, b), c) ((a', b'), c') _ _ h₁,
    stack_d_entry D₁ D₂ (a, b) (a', b') _ _ h₂, stack_sgn_entry D₁ D₂ (a, b) (a', b') _ _ h₂,
    stack_d_entry (stack D₂ D₃) D₄ ((b, c), d) ((b', c'), d') _ _ h₃,
    stack_id_entry (stack D₂ D₃) D₄ ((b, c), d) ((b', c'), d') _ _ h₃,
    stack_d_entry D₂ D₃ (b, c) (b', c') _ _ h₄, stack_id_entry D₂ D₃ (b, c) (b', c') _ _ h₄,
    stack_sgn_entry D₂ D₃ (b, c) (b', c') _ _ h₄]
  ring!

private abbrev sourceArcs (a b c d : Bool) :=
  reassociate (((first (P := P) (k := k) true).complex.X.X a).E)
    (((second (P := P) (k := k) false).complex.X.X b).E)
    (((first (P := P) (k := k) false).complex.X.X c).E)
    (((second (P := P) (k := k) false).complex.X.X d).E)

private theorem relabel_val {E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    {W V : Web (Fin 3) E} {V' U : Web (Fin 3) F} {n m m' l : ℤ} (e : E ≃ F)
    (h₁ : (⟨E, W, n⟩ : FoamCat P k (Fin 3)) = ⟨E, V, m⟩)
    (h₂ : (⟨F, V.relabel e, m⟩ : FoamCat P k (Fin 3)) = ⟨F, V', m'⟩)
    (h₃ : (⟨F, V', m'⟩ : FoamCat P k (Fin 3)) = ⟨F, U, l⟩) (σ : E → Bool) (τ : F → Bool) :
    (eqToHom h₁ ≫ ((⟨E, V, m⟩ : FoamCat P k (Fin 3)).relabelIso e).hom ≫
      eqToHom h₂ ≫ eqToHom h₃).val σ τ = Web.chi (W.Adm σ ∧ τ ∘ e = σ) := by
  cases h₁
  cases h₂
  cases h₃
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem reassociate_eq :
    reassociate (Fin 3) (Fin 3) (Fin 3) (Fin 3) = sourceLabels :=
  Equiv.ext (by rintro (((_ | _) | _) | _) <;> rfl)

/-- The four-crossing stacks of objects in the two parenthesizations. -/
private abbrev mixedStack (X₁ X₂ X₃ X₄ : FoamCat P k (Fin 3)) : FoamCat P k (Fin 3) :=
  stackObject (stackObject (stackObject X₁ X₂) X₃) X₄

private abbrev uniformStack (X₁ X₂ X₃ X₄ : FoamCat P k (Fin 3)) : FoamCat P k (Fin 3) :=
  stackObject X₁ (stackObject (stackObject X₂ X₃) X₄)

private theorem recut_val {a b c d : Bool} {X₁ X₂ X₃ X₄ : FoamCat P k (Fin 3)} {n₁ n₂ n₃ n₄ : ℤ}
    (e₁ : X₁ = ⟨Fin 3, smoothing true (!a), n₁⟩) (e₂ : X₂ = ⟨Fin 3, smoothing false b, n₂⟩)
    (e₃ : X₃ = ⟨Fin 3, smoothing true c, n₃⟩) (e₄ : X₄ = ⟨Fin 3, smoothing false d, n₄⟩)
    (h₁ : mixedStack X₁ X₂ X₃ X₄ = mixedSourceObject a b c d)
    (h₂ : (mixedSourceObject (P := P) (k := k) a b c d).relabel sourceLabels =
      uniformSourceObject a b c d)
    (h₃ : uniformSourceObject a b c d = uniformStack X₁ X₂ X₃ X₄)
    (σ : (mixedStack X₁ X₂ X₃ X₄).E → Bool) (τ : (uniformStack X₁ X₂ X₃ X₄).E → Bool) :
    (eqToHom h₁ ≫ ((mixedSourceObject (P := P) (k := k) a b c d).relabelIso sourceLabels).hom ≫
      eqToHom h₂ ≫ eqToHom h₃).val σ τ =
      Web.chi ((mixedStack X₁ X₂ X₃ X₄).web.Adm σ ∧ τ ∘ reassociate _ _ _ _ = σ) := by
  subst e₁ e₂ e₃ e₄
  have h := relabel_val (P := P) (k := k) sourceLabels h₁ h₂ h₃ σ τ
  refine h.trans (congrArg (fun e : MixedSourceArcs ≃ UniformSourceArcs =>
    Web.chi ((mixedSourceWeb a b c d).Adm σ ∧ τ ∘ e = σ)) reassociate_eq.symm)

private theorem mixed_obj (a b c d : Bool) :
    (sourceDiagram (P := P) (k := k) true).complex.X.X (((a, b), c), d) =
      mixedStack ((first (P := P) (k := k) true).complex.X.X a)
        ((second (P := P) (k := k) false).complex.X.X b)
        ((first (P := P) (k := k) false).complex.X.X c)
        ((second (P := P) (k := k) false).complex.X.X d) := by
  simp only [sourceDiagram_true]
  erw [stack_obj, stack_obj, stack_obj]

private theorem uniform_obj (a b c d : Bool) :
    (sourceDiagram (P := P) (k := k) false).complex.X.X (a, ((b, c), d)) =
      uniformStack ((first (P := P) (k := k) true).complex.X.X a)
        ((second (P := P) (k := k) false).complex.X.X b)
        ((first (P := P) (k := k) false).complex.X.X c)
        ((second (P := P) (k := k) false).complex.X.X d) := by
  simp only [sourceDiagram_false]
  erw [stack_obj, stack_obj, stack_obj]

/-- The recut of a source resolution relabels its states. -/
private theorem sourceTerm_val (a b c d : Bool)
    (σ : ((sourceDiagram (P := P) (k := k) true).complex.X.X (((a, b), c), d)).E → Bool)
    (τ : ((sourceDiagram (P := P) (k := k) false).complex.X.X (a, ((b, c), d))).E → Bool) :
    (sourceTerm (P := P) (k := k) (((a, b), c), d)).iso.hom.val σ τ =
      Web.chi (((sourceDiagram (P := P) (k := k) true).complex.X.X (((a, b), c), d)).web.Adm σ ∧
        τ ∘ sourceArcs (P := P) (k := k) a b c d = σ) :=
  recut_val (first_positive_obj a) (second_negative_obj b) (first_negative_obj c)
    (second_negative_obj d) ((mixed_obj a b c d).symm.trans (mixed_source_obj a b c d))
    (source_object a b c d) ((uniform_source_obj a b c d).symm.trans (uniform_obj a b c d)) σ τ

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem stack_adm {a b c d : Bool} {X₁ X₂ X₃ X₄ : FoamCat P k (Fin 3)} {n₁ n₂ n₃ n₄ : ℤ}
    (e₁ : X₁ = ⟨Fin 3, smoothing true (!a), n₁⟩) (e₂ : X₂ = ⟨Fin 3, smoothing false b, n₂⟩)
    (e₃ : X₃ = ⟨Fin 3, smoothing true c, n₃⟩) (e₄ : X₄ = ⟨Fin 3, smoothing false d, n₄⟩)
    (σ : (mixedStack X₁ X₂ X₃ X₄).E → Bool) :
    (uniformStack X₁ X₂ X₃ X₄).web.Adm (σ ∘ (reassociate _ _ _ _).symm) ↔
      (mixedStack X₁ X₂ X₃ X₄).web.Adm σ := by
  subst e₁ e₂ e₃ e₄
  change (uniformSourceWeb a b c d).Adm
    (σ ∘ (reassociate (Fin 3) (Fin 3) (Fin 3) (Fin 3)).symm) ↔ (mixedSourceWeb a b c d).Adm σ
  rw [reassociate_eq, ← source_web, Web.relabel_adm, Function.comp_assoc,
    Equiv.symm_comp_self, Function.comp_id]

/-- Relabelling matrices intertwine two foams with the same entries on admissible states. -/
private theorem relabel_comm {X X' Y Y' : FoamCat P k (Fin 3)} (e : X.E ≃ Y.E) (e' : X'.E ≃ Y'.E)
    (f : X ⟶ X') (g : Y ⟶ Y') (t : X ⟶ Y) (t' : X' ⟶ Y')
    (ht : ∀ σ τ, t.val σ τ = Web.chi (X.web.Adm σ ∧ τ ∘ e = σ))
    (ht' : ∀ σ τ, t'.val σ τ = Web.chi (X'.web.Adm σ ∧ τ ∘ e' = σ))
    (h : ∀ σ τ, X.web.Adm σ → f.val σ τ = g.val (σ ∘ e.symm) (τ ∘ e'.symm)) :
    f ≫ t' = t ≫ g := by
  apply FoamCat.hom_ext
  ext σ τ
  have hl : (f ≫ t').val σ τ = f.val σ (τ ∘ e') := by
    rw [FoamCat.comp_val, Matrix.mul_apply, Finset.sum_eq_single (τ ∘ e')]
    · rw [ht']
      by_cases hf : f.val σ (τ ∘ e') = 0
      · rw [hf, zero_mul]
      · rw [Web.chi_pos ⟨(f.property.supported _ _ hf).2.1, rfl⟩, mul_one]
    · intro ρ _ hρ
      rw [ht', Web.chi_neg fun h => hρ h.2.symm, mul_zero]
    · simp
  have hr : (t ≫ g).val σ τ = Web.chi (X.web.Adm σ) * g.val (σ ∘ e.symm) τ := by
    rw [FoamCat.comp_val, Matrix.mul_apply, Finset.sum_eq_single (σ ∘ e.symm)]
    · rw [ht]
      congr 2
      exact propext (and_iff_left (funext fun x => congrArg σ (e.symm_apply_apply x)))
    · intro ρ _ hρ
      have hn : ¬ (X.web.Adm σ ∧ ρ ∘ e = σ) := fun h => hρ (by
        rw [← h.2, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id])
      rw [ht, Web.chi_neg hn, zero_mul]
    · simp
  rw [hl, hr]
  by_cases hσ : X.web.Adm σ
  · rw [Web.chi_pos hσ, one_mul, h σ _ hσ, Function.comp_assoc, Equiv.self_comp_symm,
      Function.comp_id]
  · rw [Web.chi_neg hσ, zero_mul]
    by_contra hn
    exact hσ (f.property.supported _ _ hn).1

/-- The finite source recut commutes with every signed edge of the two cubes
(F l.1272–1283). -/
theorem source_edge (i j : (sourceDiagram (P := P) (k := k) true).complex.X.ι) :
    (sourceDiagram (P := P) (k := k) true).complex.d i j ≫ (sourceTerm j).iso.hom =
      (sourceTerm i).iso.hom ≫
        (sourceDiagram (P := P) (k := k) false).complex.d (sourceIndex i) (sourceIndex j) := by
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := i
  obtain ⟨⟨⟨a', b'⟩, c'⟩, d'⟩ := j
  refine relabel_comm (sourceArcs (P := P) (k := k) a b c d)
    (sourceArcs (P := P) (k := k) a' b' c' d') _ _ _ _
    (sourceTerm_val a b c d) (sourceTerm_val a' b' c' d') fun σ τ h => ?_
  exact reassociate_d (first true) (second false) (first false) (second false)
    a a' b b' c c' d d' σ τ h
    ((stack_adm (first_positive_obj (P := P) (k := k) a) (second_negative_obj b)
      (first_negative_obj c) (second_negative_obj d) σ).mpr h)

/-- The two presentations of the common MM6 source `1+ 2- 1- 2-` are related by finite recuts
compatible with the signed differentials (ETW Lemma 4.12, l.1900–1924). -/
@[expose] def sourceRecut : CubeRecut (sourceDiagram (P := P) (k := k) true).complex
    (sourceDiagram (P := P) (k := k) false).complex where
  vertex := sourceIndex
  term := sourceTerm
  degree := source_degree
  edge := source_edge

/-- The chain isomorphism between the sources of the mixed and uniform R3 steps of MM6. -/
@[expose] def sourceIso : (sourceDiagram (P := P) (k := k) true).complex ≅
    (sourceDiagram (P := P) (k := k) false).complex :=
  sourceRecut.iso

end ExoticS4.Gl2.Tangle.Movie.MM6
