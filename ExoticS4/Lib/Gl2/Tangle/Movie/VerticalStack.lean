/- Vertical composition of diagrams with any number of strands (F l.1195–1196, 1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Recut

/-!
# Vertical composition on an arbitrary set of cuts

In a checkerboard rectangle each cut has its outgoing end either at the top or at the bottom.
Given this choice, two diagrams with the same cuts are composed vertically. The composition is
associative up to a relabelling of arcs which commutes with the signed differentials. The
three-strand and four-strand stacks are the cases used for the movie moves.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.Vertical
open CategoryTheory MovieTool Equiv
open scoped Web

variable {C : Type} (s : C → Bool)

/-- Keep the outgoing end of the upper diagram at the cuts where it lies at the top, and that of
the lower diagram at the other cuts. -/
def boundary : C ↪ C ⊕ C where
  toFun c := if s c then .inl c else .inr c
  inj' c d h := by
    by_cases hc : s c <;> by_cases hd : s d <;> simp_all

section Web
variable {E F G : Type} (W : Web C E) (V : Web C F) (U : Web C G)

/-- The vertical composite of two webs. -/
def web : Web C (E ⊕ F) := ((W.tensor V).reglue (sumComm C C)).reindex (boundary s)

theorem web_out_top {c : C} (h : s c = true) : (web s W V).out c = .inl (W.out c) := by
  change (W.tensor V).out (if s c then .inl c else .inr c) = _
  rw [ite_eq_left h]
  rfl

theorem web_out_bottom {c : C} (h : ¬ s c = true) : (web s W V).out c = .inr (V.out c) := by
  change (W.tensor V).out (if s c then .inl c else .inr c) = _
  rw [ite_eq_right h]
  rfl

/-- Crossing the seam downwards. -/
theorem web_next_upper (c : C) : (web s W V).next (.inl (W.out c)) = .inr (V.next (V.out c)) :=
  Web.reglue_next_out (W.tensor V) (sumComm C C) (.inl c)

/-- Crossing the seam upwards. -/
theorem web_next_lower (c : C) : (web s W V).next (.inr (V.out c)) = .inl (W.next (W.out c)) :=
  Web.reglue_next_out (W.tensor V) (sumComm C C) (.inr c)

theorem web_next_inl (p : E) (hp : p ∉ Set.range W.out) :
    (web s W V).next (.inl p) = .inl (W.next p) :=
  Web.reglue_next_of_notMem (W.tensor V) (sumComm C C)
    (by simpa [Web.tensor, Set.mem_range] using hp)

theorem web_next_inr (p : F) (hp : p ∉ Set.range V.out) :
    (web s W V).next (.inr p) = .inr (V.next p) :=
  Web.reglue_next_of_notMem (W.tensor V) (sumComm C C)
    (by simpa [Web.tensor, Set.mem_range] using hp)

private theorem inl_mem (p : E) :
    (Sum.inl p : E ⊕ F) ∈ Set.range (web s W V).out ↔ ∃ c, s c = true ∧ W.out c = p := by
  constructor
  · rintro ⟨c, hc⟩
    by_cases h : s c = true
    · exact ⟨c, h, Sum.inl_injective ((web_out_top s W V h).symm.trans hc)⟩
    · exact (Sum.inr_ne_inl ((web_out_bottom s W V h).symm.trans hc)).elim
  · rintro ⟨c, h, rfl⟩
    exact ⟨c, web_out_top s W V h⟩

private theorem inr_mem (p : F) :
    (Sum.inr p : E ⊕ F) ∈ Set.range (web s W V).out ↔ ∃ c, ¬ s c = true ∧ V.out c = p := by
  constructor
  · rintro ⟨c, hc⟩
    by_cases h : s c = true
    · exact (Sum.inl_ne_inr ((web_out_top s W V h).symm.trans hc)).elim
    · exact ⟨c, h, Sum.inr_injective ((web_out_bottom s W V h).symm.trans hc)⟩
  · rintro ⟨c, h, rfl⟩
    exact ⟨c, web_out_bottom s W V h⟩

private theorem top_notMem {c : C} (h : ¬ s c = true) : ¬ ∃ d, s d = true ∧ W.out d = W.out c :=
  fun ⟨_, hd, he⟩ => h (W.out.injective he ▸ hd)

private theorem bottom_notMem {c : C} (h : s c = true) :
    ¬ ∃ d, ¬ s d = true ∧ W.out d = W.out c :=
  fun ⟨_, hd, he⟩ => hd (W.out.injective he ▸ h)

/-- The two parenthesizations have the same successor permutation. -/
theorem web_assoc_next (p : (E ⊕ F) ⊕ G) :
    sumAssoc E F G ((web s (web s W V) U).next p) =
      (web s W (web s V U)).next (sumAssoc E F G p) := by
  rcases p with (p | p) | p
  · change _ = (web s W (web s V U)).next (.inl p)
    by_cases hp : p ∈ Set.range W.out
    · obtain ⟨c, rfl⟩ := hp
      rw [web_next_upper]
      by_cases hc : s c = true
      · rw [← web_out_top s W V hc, web_next_upper, web_out_top s V U hc, web_next_upper]
        rfl
      · rw [web_next_inl _ _ _ _ ((inl_mem s W V _).not.mpr (top_notMem s W hc)),
          web_next_upper, web_out_bottom s V U hc, web_next_lower]
        rfl
    · have h : ¬ ∃ c, s c = true ∧ W.out c = p := fun ⟨c, _, hc⟩ => hp ⟨c, hc⟩
      rw [web_next_inl _ _ _ _ ((inl_mem s W V _).not.mpr h), web_next_inl _ _ _ _ hp,
        web_next_inl _ _ _ _ hp]
      rfl
  · change _ = (web s W (web s V U)).next (.inr (.inl p))
    by_cases hp : p ∈ Set.range V.out
    · obtain ⟨c, rfl⟩ := hp
      by_cases hc : s c = true
      · rw [web_next_inl _ _ _ _ ((inr_mem s W V _).not.mpr (bottom_notMem s V hc)),
          web_next_lower, ← web_out_top s V U hc, web_next_lower]
        rfl
      · rw [← web_out_bottom s W V hc, web_next_upper, web_next_inr _ _ _ _
          ((inl_mem s V U _).not.mpr (top_notMem s V hc)), web_next_upper]
        rfl
    · have h : ¬ ∃ c, ¬ s c = true ∧ V.out c = p := fun ⟨c, _, hc⟩ => hp ⟨c, hc⟩
      have h' : ¬ ∃ c, s c = true ∧ V.out c = p := fun ⟨c, _, hc⟩ => hp ⟨c, hc⟩
      rw [web_next_inl _ _ _ _ ((inr_mem s W V _).not.mpr h), web_next_inr _ _ _ _ hp,
        web_next_inr _ _ _ _ ((inl_mem s V U _).not.mpr h'), web_next_inl _ _ _ _ hp]
      rfl
  · change _ = (web s W (web s V U)).next (.inr (.inr p))
    by_cases hp : p ∈ Set.range U.out
    · obtain ⟨c, rfl⟩ := hp
      rw [web_next_lower]
      by_cases hc : s c = true
      · rw [web_out_top s W V hc, web_next_upper, web_next_inr _ _ _ _
          ((inr_mem s V U _).not.mpr (bottom_notMem s U hc)), web_next_lower]
        rfl
      · rw [web_out_bottom s W V hc, web_next_lower, ← web_out_bottom s V U hc, web_next_lower]
        rfl
    · have h : ¬ ∃ c, ¬ s c = true ∧ U.out c = p := fun ⟨c, _, hc⟩ => hp ⟨c, hc⟩
      rw [web_next_inr _ _ _ _ hp, web_next_inr _ _ _ _ ((inr_mem s V U _).not.mpr h),
        web_next_inr _ _ _ _ hp]
      rfl

/-- Vertical composition of webs is associative up to relabelling. -/
theorem web_assoc : (web s (web s W V) U).relabel (sumAssoc E F G) = web s W (web s V U) := by
  refine Web.ext (Equiv.ext fun x => ?_) (Function.Embedding.ext fun c => ?_)
  · obtain ⟨p, rfl⟩ := (sumAssoc E F G).surjective x
    refine Eq.trans ?_ (web_assoc_next s W V U p)
    exact congrArg (fun q => sumAssoc E F G ((web s (web s W V) U).next q))
      ((sumAssoc E F G).symm_apply_apply p)
  · change sumAssoc E F G ((web s (web s W V) U).out c) = _
    by_cases hc : s c = true
    · rw [web_out_top _ _ _ hc, web_out_top _ _ _ hc, web_out_top _ _ _ hc]
      rfl
    · rw [web_out_bottom _ _ _ hc, web_out_bottom _ _ _ hc, web_out_bottom _ _ _ hc]
      rfl

end Web

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}

/-- Vertical composition of diagrams. -/
def stack (D E : Diagram P k C) : Diagram P k C := Diagram.compose (sumComm C C) (boundary s) D E

/-- Vertical composition of web objects adds the quantum shifts. -/
def object (X Y : FoamCat P k C) : FoamCat P k C :=
  ⟨X.E ⊕ Y.E, web s X.web Y.web, X.shift + Y.shift⟩

/-- Reassociation preserves the stored quantum shift. -/
theorem object_assoc (X Y Z : FoamCat P k C) :
    (object s (object s X Y) Z).relabel (sumAssoc X.E Y.E Z.E) =
      object s X (object s Y Z) := by
  simp only [object, FoamCat.relabel, web_assoc, add_assoc]

theorem adm_upper {E F : Type} {W : Web C E} {V : Web C F} {σ : E ⊕ F → Bool}
    (h : (web s W V).Adm σ) : W.Adm (σ ∘ Sum.inl) :=
  (Web.tensor_adm.mp ((Web.reglue_adm _).mp ((Web.reindex_adm _).mp h).1)).1

theorem adm_lower {E F : Type} {W : Web C E} {V : Web C F} {σ : E ⊕ F → Bool}
    (h : (web s W V).Adm σ) : V.Adm (σ ∘ Sum.inr) :=
  (Web.tensor_adm.mp ((Web.reglue_adm _).mp ((Web.reindex_adm _).mp h).1)).2

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Relabelling matrices intertwine two foams with the same entries on admissible states. -/
theorem relabel_comm {X X' Y Y' : FoamCat P k C} (e : X.E ≃ Y.E) (e' : X'.E ≃ Y'.E)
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

/-- A matrix entry of an endomorphism of the family underlying a diagram. -/
private abbrev entry (D : Diagram P k C) (f : D.complex.X ⟶ D.complex.X)
    (i j : D.complex.X.ι) : Matrix ((D.complex.X.X i).E → Bool) ((D.complex.X.X j).E → Bool) R :=
  (f i j).val

private theorem stack_map_apply (D E : Diagram P k C) (f : D.complex.X ⟶ D.complex.X)
    (g : E.complex.X ⟶ E.complex.X) (p q : D.complex.X.ι × E.complex.X.ι)
    (σ : (D.complex.X.X p.1).E ⊕ (E.complex.X.X p.2).E → Bool)
    (τ : (D.complex.X.X q.1).E ⊕ (E.complex.X.X q.2).E → Bool)
    (h : (web s (D.complex.X.X p.1).web (E.complex.X.X p.2).web).Adm σ) :
    ((FoamCat.reindex (boundary s)).map ((FoamCat.reglue (sumComm C C)).map
      (FoamCat.tensor.map (f p.1 q.1) (g p.2 q.2)))).val σ τ =
      entry D f p.1 q.1 (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
        entry E g p.2 q.2 (σ ∘ Sum.inr) (τ ∘ Sum.inr) := by
  change ((web s (D.complex.X.X p.1).web (E.complex.X.X p.2).web).proj ⬝
    Web.tmul (f p.1 q.1).val (g p.2 q.2).val) σ τ = _
  rw [Web.proj, Matrix.diagonal_mul, Web.chi_pos h, one_mul]
  rfl

private theorem stack_d_entry (D E : Diagram P k C) (p q : D.complex.X.ι × E.complex.X.ι)
    (σ : (D.complex.X.X p.1).E ⊕ (E.complex.X.X p.2).E → Bool)
    (τ : (D.complex.X.X q.1).E ⊕ (E.complex.X.X q.2).E → Bool)
    (h : (web s (D.complex.X.X p.1).web (E.complex.X.X p.2).web).Adm σ) :
    entry (stack s D E) (stack s D E).complex.d p q σ τ =
      entry D D.complex.d p.1 q.1 (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
          entry E (𝟙 _) p.2 q.2 (σ ∘ Sum.inr) (τ ∘ Sum.inr) +
        entry D D.complex.sgn p.1 q.1 (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
          entry E E.complex.d p.2 q.2 (σ ∘ Sum.inr) (τ ∘ Sum.inr) := by
  rw [← stack_map_apply s D E _ _ p q σ τ h, ← stack_map_apply s D E _ _ p q σ τ h]
  unfold entry
  have hd : (stack s D E).complex.d p q = (FoamCat.reindex (boundary s)).map
      ((FoamCat.reglue (sumComm C C)).map
        (FoamCat.tensor.map (D.complex.d p.1 q.1)
            ((𝟙 E.complex.X : E.complex.X ⟶ E.complex.X) p.2 q.2) +
          FoamCat.tensor.map (D.complex.sgn p.1 q.1) (E.complex.d p.2 q.2))) := rfl
  rw [hd, Functor.map_add, Functor.map_add]
  rfl

private theorem stack_id_entry (D E : Diagram P k C) (p q : D.complex.X.ι × E.complex.X.ι)
    (σ : (D.complex.X.X p.1).E ⊕ (E.complex.X.X p.2).E → Bool)
    (τ : (D.complex.X.X q.1).E ⊕ (E.complex.X.X q.2).E → Bool)
    (h : (web s (D.complex.X.X p.1).web (E.complex.X.X p.2).web).Adm σ) :
    entry (stack s D E) (𝟙 _) p q σ τ =
      entry D (𝟙 _) p.1 q.1 (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
        entry E (𝟙 _) p.2 q.2 (σ ∘ Sum.inr) (τ ∘ Sum.inr) := by
  rw [← stack_map_apply s D E _ _ p q σ τ h]
  have ht := congrFun (congrFun (FoamCat.tensor.matMap_id D.complex.X E.complex.X) p) q
  have hs : (𝟙 (stack s D E).complex.X : (stack s D E).complex.X ⟶ _) p q =
      (FoamCat.reindex (boundary s)).map ((FoamCat.reglue (sumComm C C)).map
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

private theorem sgn_entry (D : Diagram P k C) (i j : D.complex.X.ι)
    (σ : (D.complex.X.X i).E → Bool) (τ : (D.complex.X.X j).E → Bool) :
    entry D D.complex.sgn i j σ τ =
      (((D.complex.deg i).negOnePow : ℤ) : R) * entry D (𝟙 _) i j σ τ := by
  rcases Int.even_or_odd (D.complex.deg i) with h | h
  · simp [entry, Cx.sgn, Int.negOnePow_even _ h]
  · simp [entry, Cx.sgn, Int.negOnePow_odd _ h]

private theorem stack_sgn_entry (D E : Diagram P k C) (p q : D.complex.X.ι × E.complex.X.ι)
    (σ : (D.complex.X.X p.1).E ⊕ (E.complex.X.X p.2).E → Bool)
    (τ : (D.complex.X.X q.1).E ⊕ (E.complex.X.X q.2).E → Bool)
    (h : (web s (D.complex.X.X p.1).web (E.complex.X.X p.2).web).Adm σ) :
    entry (stack s D E) (stack s D E).complex.sgn p q σ τ =
      entry D D.complex.sgn p.1 q.1 (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
        entry E E.complex.sgn p.2 q.2 (σ ∘ Sum.inr) (τ ∘ Sum.inr) := by
  rw [sgn_entry, sgn_entry, sgn_entry, stack_id_entry s D E p q σ τ h]
  have hd : (stack s D E).complex.deg p = D.complex.deg p.1 + E.complex.deg p.2 := rfl
  rw [hd, Int.negOnePow_add]
  push_cast
  ring

/-- A relabelling followed by an equality of web objects has the matrix of the relabelling. -/
theorem relabel_val {X : FoamCat P k C} {F : Type} [Fintype F] [DecidableEq F] {V : Web C F}
    {n : ℤ} (e : X.E ≃ F) (h : X.relabel e = ⟨F, V, n⟩) (σ : X.E → Bool) (τ : F → Bool) :
    ((X.relabelIso e).hom ≫ eqToHom h).val σ τ = Web.chi (X.web.Adm σ ∧ τ ∘ e = σ) := by
  obtain ⟨rfl, rfl⟩ : X.web.relabel e = V ∧ X.shift = n := by
    simpa [FoamCat.relabel] using h
  simp only [eqToHom_refl, Category.comp_id]
  rfl

/-- The finite recut of one resolution relabels the arcs. -/
def assocTerm (X Y Z : FoamCat P k C) :
    FoamCat.WebRecut (object s (object s X Y) Z) (object s X (object s Y Z)) :=
  (FoamCat.WebRecut.relabel _ (sumAssoc X.E Y.E Z.E)).then (.identify (object_assoc s X Y Z))

private theorem assocTerm_val (X Y Z : FoamCat P k C)
    (σ : (X.E ⊕ Y.E) ⊕ Z.E → Bool) (τ : X.E ⊕ (Y.E ⊕ Z.E) → Bool) :
    (assocTerm s X Y Z).iso.hom.val σ τ =
      Web.chi ((web s (web s X.web Y.web) Z.web).Adm σ ∧
        τ ∘ sumAssoc X.E Y.E Z.E = σ) :=
  relabel_val (X := object s (object s X Y) Z) (sumAssoc X.E Y.E Z.E) (object_assoc s X Y Z) σ τ

/-- The two parenthesizations have the same signed differential on every state. -/
private theorem assoc_d (D E F : Diagram P k C)
    (a a' : D.complex.X.ι) (b b' : E.complex.X.ι) (c c' : F.complex.X.ι)
    (σ : ((D.complex.X.X a).E ⊕ (E.complex.X.X b).E) ⊕ (F.complex.X.X c).E → Bool)
    (τ : ((D.complex.X.X a').E ⊕ (E.complex.X.X b').E) ⊕ (F.complex.X.X c').E → Bool)
    (h : (web s (web s (D.complex.X.X a).web (E.complex.X.X b).web)
      (F.complex.X.X c).web).Adm σ) :
    ((stack s (stack s D E) F).complex.d ((a, b), c) ((a', b'), c')).val σ τ =
      ((stack s D (stack s E F)).complex.d (a, (b, c)) (a', (b', c'))).val
        (σ ∘ (sumAssoc _ _ _).symm) (τ ∘ (sumAssoc _ _ _).symm) := by
  have h' : (web s (D.complex.X.X a).web (web s (E.complex.X.X b).web
      (F.complex.X.X c).web)).Adm (σ ∘ (sumAssoc _ _ _).symm) := by
    rw [← web_assoc, Web.relabel_adm, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id]
    exact h
  refine (stack_d_entry s (stack s D E) F ((a, b), c) ((a', b'), c') σ τ h).trans ?_
  refine Eq.trans ?_ (stack_d_entry s D (stack s E F) (a, (b, c)) (a', (b', c'))
    _ _ h').symm
  dsimp only
  rw [stack_d_entry s D E (a, b) (a', b') _ _ (adm_upper s h),
    stack_sgn_entry s D E (a, b) (a', b') _ _ (adm_upper s h),
    stack_d_entry s E F (b, c) (b', c') _ _ (adm_lower s h'),
    stack_id_entry s E F (b, c) (b', c') _ _ (adm_lower s h')]
  ring!

/-- The relabelling commutes with every signed edge of the two cubes (F l.1272–1283). -/
theorem assoc_edge (D E F : Diagram P k C)
    (a a' : D.complex.X.ι) (b b' : E.complex.X.ι) (c c' : F.complex.X.ι) :
    (stack s (stack s D E) F).complex.d ((a, b), c) ((a', b'), c') ≫
        (assocTerm s (D.complex.X.X a') (E.complex.X.X b') (F.complex.X.X c')).iso.hom =
      (assocTerm s (D.complex.X.X a) (E.complex.X.X b) (F.complex.X.X c)).iso.hom ≫
        (stack s D (stack s E F)).complex.d (a, (b, c)) (a', (b', c')) :=
  relabel_comm
    (X := object s (object s (D.complex.X.X a) (E.complex.X.X b)) (F.complex.X.X c))
    (X' := object s (object s (D.complex.X.X a') (E.complex.X.X b')) (F.complex.X.X c'))
    (Y := object s (D.complex.X.X a) (object s (E.complex.X.X b) (F.complex.X.X c)))
    (Y' := object s (D.complex.X.X a') (object s (E.complex.X.X b') (F.complex.X.X c')))
    (sumAssoc (D.complex.X.X a).E (E.complex.X.X b).E (F.complex.X.X c).E)
    (sumAssoc (D.complex.X.X a').E (E.complex.X.X b').E (F.complex.X.X c').E) _ _ _ _
    (assocTerm_val s _ _ _) (assocTerm_val s _ _ _) (assoc_d s D E F a a' b b' c c')

/-- Vertical composition of three diagrams is associative up to a finite recut which
commutes with the signed differentials. -/
def assoc (D E F : Diagram P k C) :
    CubeRecut (stack s (stack s D E) F).complex (stack s D (stack s E F)).complex where
  vertex := Equiv.prodAssoc D.complex.X.ι E.complex.X.ι F.complex.X.ι
  term := fun ((a, b), c) => assocTerm s (D.complex.X.X a) (E.complex.X.X b) (F.complex.X.X c)
  degree := fun ((a, b), c) =>
    (add_assoc (D.complex.deg a) (E.complex.deg b) (F.complex.deg c)).symm
  edge := fun ((a, b), c) ((a', b'), c') => assoc_edge s D E F a a' b b' c c'

end ExoticS4.Gl2.Tangle.Vertical
