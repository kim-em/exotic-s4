/- Associativity of vertical composition of three-strand diagrams (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM6SourceDifferential
import all ExoticS4.Lib.Gl2.Tangle.Movie.MM6SourceDifferential

/-!
# Associativity of stacking

The two parenthesizations of a stack of three diagrams on three strands have the same arcs,
successors and boundary cuts, and the same three signed terms in the differential. This gives
a finite recut between their complexes.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.ReidemeisterThree
open CategoryTheory MovieTool Equiv

section Web
variable {E F G : Type} (W : Web (Fin 3) E) (V : Web (Fin 3) F) (U : Web (Fin 3) G)

private theorem stackWeb_next_internal_lower (p : F) (hp : p ∉ Set.range V.out) :
    (stackWeb W V).next (.inr p) = .inr (V.next p) :=
  Web.reglue_next_of_notMem (W.tensor V) (sumComm (Fin 3) (Fin 3))
    (by simpa [Web.tensor, Set.mem_range] using hp)

private theorem stackWeb_out (c : Fin 3) :
    (stackWeb W V).out c = if c = 2 then .inr (V.out c) else .inl (W.out c) := by
  fin_cases c <;> rfl

private theorem inl_mem_out (p : E) :
    (Sum.inl p : E ⊕ F) ∈ Set.range (stackWeb W V).out ↔ ∃ c, c ≠ 2 ∧ W.out c = p := by
  constructor
  · rintro ⟨c, hc⟩
    rw [stackWeb_out] at hc
    split at hc
    · exact (Sum.inr_ne_inl hc).elim
    · exact ⟨c, ‹_›, Sum.inl_injective hc⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, by rw [stackWeb_out, ite_eq_right hc]⟩

private theorem inr_mem_out (p : F) :
    (Sum.inr p : E ⊕ F) ∈ Set.range (stackWeb W V).out ↔ V.out 2 = p := by
  constructor
  · rintro ⟨c, hc⟩
    rw [stackWeb_out] at hc
    split at hc
    · subst c
      exact Sum.inr_injective hc
    · exact (Sum.inl_ne_inr hc).elim
  · rintro rfl
    exact ⟨2, rfl⟩

private theorem out_two_notMem : ¬ ∃ c, c ≠ 2 ∧ W.out c = W.out 2 :=
  fun ⟨_, hc, h⟩ => hc (W.out.injective h)

/-- The two parenthesizations have the same successor permutation. -/
theorem stackWeb_assoc_next (p : (E ⊕ F) ⊕ G) :
    sumAssoc E F G ((stackWeb (stackWeb W V) U).next p) =
      (stackWeb W (stackWeb V U)).next (sumAssoc E F G p) := by
  have out_ne {H H' : Type} (X : Web (Fin 3) H) (Y : Web (Fin 3) H') {c : Fin 3} (hc : c ≠ 2) :
      (stackWeb X Y).out c = .inl (X.out c) := by rw [stackWeb_out, ite_eq_right hc]
  have out_two {H H' : Type} (X : Web (Fin 3) H) (Y : Web (Fin 3) H') :
      (stackWeb X Y).out 2 = .inr (Y.out 2) := rfl
  rcases p with (p | p) | p
  · change _ = (stackWeb W (stackWeb V U)).next (.inl p)
    by_cases hp : p ∈ Set.range W.out
    · obtain ⟨c, rfl⟩ := hp
      rw [stackWeb_next_upper]
      by_cases hc : c = 2
      · subst hc
        rw [stackWeb_next_internal _ _ _ ((inl_mem_out W V _).not.mpr (out_two_notMem W)),
          stackWeb_next_upper, out_two, stackWeb_next_lower]
        rfl
      · rw [← out_ne W V hc, stackWeb_next_upper, out_ne V U hc, stackWeb_next_upper]
        rfl
    · have h : ¬ ∃ c, c ≠ 2 ∧ W.out c = p := fun ⟨c, _, hc⟩ => hp ⟨c, hc⟩
      rw [stackWeb_next_internal _ _ _ ((inl_mem_out W V _).not.mpr h),
        stackWeb_next_internal _ _ _ hp, stackWeb_next_internal _ _ _ hp]
      rfl
  · change _ = (stackWeb W (stackWeb V U)).next (.inr (.inl p))
    by_cases hp : p ∈ Set.range V.out
    · obtain ⟨c, rfl⟩ := hp
      by_cases hc : c = 2
      · subst hc
        rw [← out_two W V, stackWeb_next_upper, stackWeb_next_internal_lower _ _ _
          ((inl_mem_out V U _).not.mpr (out_two_notMem V)), stackWeb_next_upper]
        rfl
      · have h : V.out 2 ≠ V.out c := fun h => hc (V.out.injective h).symm
        rw [stackWeb_next_internal _ _ _ ((inr_mem_out W V _).not.mpr h), stackWeb_next_lower,
          ← out_ne V U hc, stackWeb_next_lower]
        rfl
    · have h : V.out 2 ≠ p := fun h => hp ⟨2, h⟩
      have h' : ¬ ∃ c, c ≠ 2 ∧ V.out c = p := fun ⟨c, _, hc⟩ => hp ⟨c, hc⟩
      rw [stackWeb_next_internal _ _ _ ((inr_mem_out W V _).not.mpr h),
        stackWeb_next_internal_lower _ _ _ hp,
        stackWeb_next_internal_lower _ _ _ ((inl_mem_out V U _).not.mpr h'),
        stackWeb_next_internal _ _ _ hp]
      rfl
  · change _ = (stackWeb W (stackWeb V U)).next (.inr (.inr p))
    by_cases hp : p ∈ Set.range U.out
    · obtain ⟨c, rfl⟩ := hp
      rw [stackWeb_next_lower]
      by_cases hc : c = 2
      · subst hc
        rw [out_two, stackWeb_next_lower, ← out_two V U, stackWeb_next_lower]
        rfl
      · have h : U.out 2 ≠ U.out c := fun h => hc (U.out.injective h).symm
        rw [out_ne W V hc, stackWeb_next_upper, stackWeb_next_internal_lower _ _ _
          ((inr_mem_out V U _).not.mpr h), stackWeb_next_lower]
        rfl
    · have h : U.out 2 ≠ p := fun h => hp ⟨2, h⟩
      rw [stackWeb_next_internal_lower _ _ _ hp,
        stackWeb_next_internal_lower _ _ _ ((inr_mem_out V U _).not.mpr h),
        stackWeb_next_internal_lower _ _ _ hp]
      rfl

/-- Stacking of webs is associative up to the associativity of the arc labels. -/
theorem stackWeb_assoc : (stackWeb (stackWeb W V) U).relabel (sumAssoc E F G) =
    stackWeb W (stackWeb V U) := by
  refine Web.ext (Equiv.ext fun x => ?_) (Function.Embedding.ext fun c => ?_)
  · obtain ⟨p, rfl⟩ := (sumAssoc E F G).surjective x
    refine Eq.trans ?_ (stackWeb_assoc_next W V U p)
    exact congrArg (fun q => sumAssoc E F G ((stackWeb (stackWeb W V) U).next q))
      ((sumAssoc E F G).symm_apply_apply p)
  · fin_cases c <;> rfl

end Web

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}

/-- Reassociation preserves the stored quantum shift. -/
theorem stackObject_assoc (X Y Z : FoamCat P k (Fin 3)) :
    (stackObject (stackObject X Y) Z).relabel (sumAssoc X.E Y.E Z.E) =
      stackObject X (stackObject Y Z) := by
  simp only [stackObject, FoamCat.relabel, stackWeb_assoc, add_assoc]

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The finite recut of one resolution relabels the arcs. -/
def stackAssocTerm (X Y Z : FoamCat P k (Fin 3)) :
    FoamCat.WebRecut (stackObject (stackObject X Y) Z) (stackObject X (stackObject Y Z)) :=
  (FoamCat.WebRecut.relabel _ (sumAssoc X.E Y.E Z.E)).then (.identify (stackObject_assoc X Y Z))

private theorem stackAssocTerm_val (X Y Z : FoamCat P k (Fin 3))
    (σ : (X.E ⊕ Y.E) ⊕ Z.E → Bool) (τ : X.E ⊕ (Y.E ⊕ Z.E) → Bool) :
    (stackAssocTerm X Y Z).iso.hom.val σ τ =
      Web.chi ((stackWeb (stackWeb X.web Y.web) Z.web).Adm σ ∧
        τ ∘ sumAssoc X.E Y.E Z.E = σ) := by
  have h := Movie.MM6.relabel_val (P := P) (k := k) (sumAssoc X.E Y.E Z.E)
    (W := stackWeb (stackWeb X.web Y.web) Z.web) rfl (stackObject_assoc X Y Z) rfl σ τ
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  exact h

/-- The two parenthesizations have the same signed differential on every state. -/
private theorem stackAssoc_d (A B C : Diagram P k (Fin 3))
    (a a' : A.complex.X.ι) (b b' : B.complex.X.ι) (c c' : C.complex.X.ι)
    (σ : ((A.complex.X.X a).E ⊕ (B.complex.X.X b).E) ⊕ (C.complex.X.X c).E → Bool)
    (τ : ((A.complex.X.X a').E ⊕ (B.complex.X.X b').E) ⊕ (C.complex.X.X c').E → Bool)
    (h : (stackWeb (stackWeb (A.complex.X.X a).web (B.complex.X.X b).web)
      (C.complex.X.X c).web).Adm σ) :
    ((stack (stack A B) C).complex.d ((a, b), c) ((a', b'), c')).val σ τ =
      ((stack A (stack B C)).complex.d (a, (b, c)) (a', (b', c'))).val
        (σ ∘ (sumAssoc _ _ _).symm) (τ ∘ (sumAssoc _ _ _).symm) := by
  have h' : (stackWeb (A.complex.X.X a).web (stackWeb (B.complex.X.X b).web
      (C.complex.X.X c).web)).Adm (σ ∘ (sumAssoc _ _ _).symm) := by
    rw [← stackWeb_assoc, Web.relabel_adm, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id]
    exact h
  refine (Movie.MM6.stack_d_entry (stack A B) C ((a, b), c) ((a', b'), c') σ τ h).trans ?_
  refine Eq.trans ?_ (Movie.MM6.stack_d_entry A (stack B C) (a, (b, c)) (a', (b', c'))
    _ _ h').symm
  dsimp only
  rw [Movie.MM6.stack_d_entry A B (a, b) (a', b') _ _ (stackWeb_adm_left h),
    Movie.MM6.stack_sgn_entry A B (a, b) (a', b') _ _ (stackWeb_adm_left h),
    Movie.MM6.stack_d_entry B C (b, c) (b', c') _ _ (Movie.MM6.stackWeb_adm_right h'),
    Movie.MM6.stack_id_entry B C (b, c) (b', c') _ _ (Movie.MM6.stackWeb_adm_right h')]
  ring!

/-- The relabelling commutes with every signed edge of the two cubes (F l.1272–1283). -/
theorem stackAssoc_edge (A B C : Diagram P k (Fin 3))
    (a a' : A.complex.X.ι) (b b' : B.complex.X.ι) (c c' : C.complex.X.ι) :
    (stack (stack A B) C).complex.d ((a, b), c) ((a', b'), c') ≫
        (stackAssocTerm (A.complex.X.X a') (B.complex.X.X b') (C.complex.X.X c')).iso.hom =
      (stackAssocTerm (A.complex.X.X a) (B.complex.X.X b) (C.complex.X.X c)).iso.hom ≫
        (stack A (stack B C)).complex.d (a, (b, c)) (a', (b', c')) :=
  Movie.MM6.relabel_comm
    (X := stackObject (stackObject (A.complex.X.X a) (B.complex.X.X b)) (C.complex.X.X c))
    (X' := stackObject (stackObject (A.complex.X.X a') (B.complex.X.X b')) (C.complex.X.X c'))
    (Y := stackObject (A.complex.X.X a) (stackObject (B.complex.X.X b) (C.complex.X.X c)))
    (Y' := stackObject (A.complex.X.X a') (stackObject (B.complex.X.X b') (C.complex.X.X c')))
    (sumAssoc (A.complex.X.X a).E (B.complex.X.X b).E (C.complex.X.X c).E)
    (sumAssoc (A.complex.X.X a').E (B.complex.X.X b').E (C.complex.X.X c').E) _ _ _ _
    (stackAssocTerm_val _ _ _) (stackAssocTerm_val _ _ _) (stackAssoc_d A B C a a' b b' c c')

/-- Stacking three diagrams on three strands is associative up to a finite recut which
commutes with the signed differentials. -/
def stackAssoc (A B C : Diagram P k (Fin 3)) :
    CubeRecut (stack (stack A B) C).complex (stack A (stack B C)).complex where
  vertex := Equiv.prodAssoc A.complex.X.ι B.complex.X.ι C.complex.X.ι
  term := fun ((a, b), c) => stackAssocTerm (A.complex.X.X a) (B.complex.X.X b) (C.complex.X.X c)
  degree := fun ((a, b), c) =>
    (add_assoc (A.complex.deg a) (B.complex.deg b) (C.complex.deg c)).symm
  edge := fun ((a, b), c) ((a', b'), c') => stackAssoc_edge A B C a a' b b' c c'

end ExoticS4.Gl2.Tangle.ReidemeisterThree
