/- Cutting any set of strands at the boundary (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.CutStrand

/-!
# Subdivision at a finite set of boundary cuts

Inserting one arc at each cut of a finite set is a finite recut. Its matrix pulls colourings back
along the map sending each inserted arc to the old arc it extends.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.Gl2.Tangle
open CategoryTheory Equiv
open scoped Web

namespace Web
variable {C E : Type} (V : Web C E) (S : Finset C) (outer : C → Bool)

open scoped Classical in
/-- Exchange each inserted arc with the arc at its cut. -/
def cutSwap : Perm (S ⊕ E) :=
  Function.Involutive.toPerm
    (fun
      | .inl c => .inr (V.out c)
      | .inr p => if h : ∃ c : S, V.out c = p then .inl h.choose else .inr p) <| by
    rintro (c | p)
    · have h : ∃ d : S, V.out d = V.out c := ⟨c, rfl⟩
      dsimp only
      rw [dite_eq_left h]
      exact congrArg Sum.inl (Subtype.ext (V.out.injective h.choose_spec))
    · by_cases h : ∃ c : S, V.out c = p
      · dsimp only
        rw [dite_eq_left h]
        exact congrArg Sum.inr h.choose_spec
      · dsimp only
        rw [dite_eq_right h]
        dsimp only
        rw [dite_eq_right h]

theorem cutSwap_inl (c : S) : V.cutSwap S (.inl c) = .inr (V.out c) := rfl

theorem cutSwap_out (c : S) : V.cutSwap S (.inr (V.out c)) = .inl c :=
  (V.cutSwap S).injective ((Function.Involutive.toPerm_involutive _ _).trans rfl)

theorem cutSwap_of_notMem {p : E} (h : ¬ ∃ c : S, V.out c = p) :
    V.cutSwap S (.inr p) = .inr p := dite_eq_right h

open scoped Classical in
/-- Insert one arc at each cut of `S`. The new arc carries the outgoing end at the cuts where
`outer` holds. -/
def cutStrands : Web C (S ⊕ E) where
  next := sumCongr 1 V.next * V.cutSwap S
  out := ⟨fun c => if h : c ∈ S ∧ outer c = true then .inl ⟨c, h.1⟩ else .inr (V.out c), by
    intro c d h
    dsimp only at h
    split at h <;> split at h
    · exact congrArg Subtype.val (Sum.inl_injective h)
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact V.out.injective (Sum.inr_injective h)⟩

theorem cutStrands_next_inl (c : S) :
    (V.cutStrands S outer).next (.inl c) = .inr (V.next (V.out c)) := rfl

theorem cutStrands_next_out (c : S) :
    (V.cutStrands S outer).next (.inr (V.out c)) = .inl c :=
  congrArg (sumCongr 1 V.next) (V.cutSwap_out S c)

theorem cutStrands_next_of_notMem {p : E} (h : ¬ ∃ c : S, V.out c = p) :
    (V.cutStrands S outer).next (.inr p) = .inr (V.next p) :=
  congrArg (sumCongr 1 V.next) (V.cutSwap_of_notMem S h)

theorem cutStrands_out_inl {c : C} (h : c ∈ S) (ho : outer c = true) :
    (V.cutStrands S outer).out c = .inl ⟨c, h⟩ := dite_eq_left ⟨h, ho⟩

theorem cutStrands_out_inr {c : C} (h : ¬ (c ∈ S ∧ outer c = true)) :
    (V.cutStrands S outer).out c = .inr (V.out c) := dite_eq_right h

/-- The old arc whose colour each arc carries. -/
def cutStrandsSource : S ⊕ E → E
  | .inl c => if outer c then V.out c else V.next (V.out c)
  | .inr x => x

variable [DecidableEq C] {S}

/-- The arcs after one more strand is cut. -/
def insertLabels {c : C} (hc : c ∉ S) : Option (S ⊕ E) ≃ (insert c S : Finset C) ⊕ E where
  toFun
    | none => .inl ⟨c, Finset.mem_insert_self c S⟩
    | some (.inl d) => .inl ⟨d, Finset.mem_insert_of_mem d.property⟩
    | some (.inr x) => .inr x
  invFun
    | .inl d => if h : d.val = c then none
        else some (.inl ⟨d, (Finset.mem_insert.mp d.property).resolve_left h⟩)
    | .inr x => some (.inr x)
  left_inv := by
    rintro (_ | d | x)
    · simp
    · have h : d.val ≠ c := fun h => hc (h ▸ d.property)
      simp [h]
    · rfl
  right_inv := by
    rintro (d | x)
    · obtain ⟨d, hd⟩ := d
      by_cases h : d = c
      · subst h
        simp
      · simp [h]
    · rfl

omit [DecidableEq C] in
private theorem notMem_out {c : C} (hc : c ∉ S) : ¬ ∃ d : S, V.out d = V.out c :=
  fun ⟨d, hd⟩ => hc (V.out.injective hd ▸ d.property)

variable [DecidableEq E]

/-- Cutting one more strand. -/
theorem cutStrands_insert {c : C} (hc : c ∉ S) :
    ((V.cutStrands S outer).cutStrand c (outer c)).relabel (insertLabels hc) =
      V.cutStrands (insert c S) outer := by
  have ho : (V.cutStrands S outer).out c = .inr (V.out c) :=
    V.cutStrands_out_inr S outer fun h => hc h.1
  refine Web.ext (Equiv.ext fun x => ?_) (Function.Embedding.ext fun d => ?_)
  · obtain ⟨x, rfl⟩ := (insertLabels hc).surjective x
    change insertLabels hc (((V.cutStrands S outer).cutStrand c (outer c)).next
      ((insertLabels hc).symm (insertLabels hc x))) = _
    rw [symm_apply_apply]
    rcases x with _ | d | p
    · rw [cutStrand_next_none, ho, cutStrands_next_of_notMem _ _ _ (notMem_out V hc)]
      rfl
    · rw [cutStrand_next_of_ne _ _ _ (by rw [ho]; exact Sum.inl_ne_inr)]
      rfl
    · by_cases hp : p = V.out c
      · subst hp
        rw [← ho, cutStrand_next_out, ho]
        exact (V.cutStrands_next_out (insert c S) outer ⟨c, Finset.mem_insert_self c S⟩).symm
      · rw [cutStrand_next_of_ne _ _ _ (by rw [ho]; exact fun h => hp (Sum.inr_injective h))]
        by_cases h : ∃ d : S, V.out d = p
        · obtain ⟨d, rfl⟩ := h
          rw [cutStrands_next_out]
          exact (V.cutStrands_next_out (insert c S) outer
            ⟨d, Finset.mem_insert_of_mem d.property⟩).symm
        · rw [cutStrands_next_of_notMem _ _ _ h]
          refine (V.cutStrands_next_of_notMem (insert c S) outer ?_).symm
          rintro ⟨⟨d, hd⟩, rfl⟩
          rcases Finset.mem_insert.mp hd with rfl | hd
          · exact hp rfl
          · exact h ⟨⟨d, hd⟩, rfl⟩
  · change insertLabels hc (((V.cutStrands S outer).cutStrand c (outer c)).out d) = _
    by_cases hd : d = c
    · subst hd
      rw [cutStrand_out_self, ho]
      by_cases h : outer d = true
      · rw [ite_eq_left h, cutStrands_out_inl _ _ _ (Finset.mem_insert_self d S) h]
        rfl
      · rw [ite_eq_right h, cutStrands_out_inr _ _ _ fun h' => h h'.2]
        rfl
    · rw [cutStrand_out_of_ne _ _ hd]
      by_cases h : d ∈ S ∧ outer d = true
      · rw [cutStrands_out_inl _ _ _ h.1 h.2,
          cutStrands_out_inl _ _ _ (Finset.mem_insert_of_mem h.1) h.2]
        rfl
      · rw [cutStrands_out_inr _ _ _ h, cutStrands_out_inr _ _ _ fun h' =>
          h ⟨(Finset.mem_insert.mp h'.1).resolve_left hd, h'.2⟩]
        rfl

omit [DecidableEq E] in
/-- The sources of the arcs after one more strand is cut. -/
theorem cutStrandsSource_insert {c : C} (hc : c ∉ S) :
    V.cutStrandsSource S outer ∘ (V.cutStrands S outer).cutSource c (outer c) =
      V.cutStrandsSource (insert c S) outer ∘ insertLabels hc := by
  have ho : (V.cutStrands S outer).out c = .inr (V.out c) :=
    V.cutStrands_out_inr S outer fun h => hc h.1
  funext x
  rcases x with _ | d | p
  · simp only [Function.comp_apply, cutSource, Option.elim, ho,
      cutStrands_next_of_notMem _ _ _ (notMem_out V hc)]
    by_cases h : outer c = true <;> simp [h, cutStrandsSource, insertLabels]
  · rfl
  · rfl

/-- The arcs when no strand is cut. -/
def emptyLabels (C E : Type) : E ≃ (∅ : Finset C) ⊕ E := (emptySum _ E).symm

omit [DecidableEq C] [DecidableEq E] in
/-- Cutting no strand relabels the arcs. -/
theorem cutStrands_empty : V.relabel (emptyLabels C E) = V.cutStrands ∅ outer := by
  have h (p : E) : ¬ ∃ c : (∅ : Finset C), V.out c = p :=
    fun ⟨c, _⟩ => (Finset.notMem_empty _ c.property).elim
  refine Web.ext (Equiv.ext fun x => ?_) (Function.Embedding.ext fun c => ?_)
  · rcases x with c | p
    · exact (Finset.notMem_empty _ c.property).elim
    · exact (V.cutStrands_next_of_notMem ∅ outer (h p)).symm
  · exact (V.cutStrands_out_inr ∅ outer fun h => Finset.notMem_empty _ h.1).symm

end Web

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)] {C : Type}

namespace FoamCat

/-- Relabelling after a pullback matrix, with the target web given up to equality. -/
theorem IsPullback.relabel {X : FoamCat P k C} {E F : Type} [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F] {W : Web C E} {V : Web C F} {n l : ℤ} (e : E ≃ F)
    (h : (⟨F, W.relabel e, n⟩ : FoamCat P k C) = ⟨F, V, l⟩)
    {t : X ⟶ (⟨E, W, n⟩ : FoamCat P k C)} {m : F → X.E} (ht : IsPullback t (m ∘ e))
    (ha : ∀ σ, X.web.Adm σ → W.Adm (σ ∘ m ∘ e)) :
    IsPullback (Y := ⟨F, V, l⟩)
      (t ≫ ((⟨E, W, n⟩ : FoamCat P k C).relabelIso e).hom ≫ eqToHom h) m := by
  cases h
  rw [eqToHom_refl, Category.comp_id]
  have hc := ht.comp (isPullback_relabel (⟨E, W, n⟩ : FoamCat P k C) e) ha
  have hm : (m ∘ e) ∘ e.symm = m := by
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  exact (congrArg (IsPullback _) hm).mp hc

variable [DecidableEq C]

/-- Insert one arc at each cut of `S`, with the quantum shift unchanged. -/
def cutStrands (X : FoamCat P k C) (S : Finset C) (outer : C → Bool) : FoamCat P k C :=
  ⟨S ⊕ X.E, X.web.cutStrands S outer, X.shift⟩

/-- Inserting arcs at a finite set of cuts is a finite recut, and its matrix pulls colourings
back along `cutStrandsSource`. -/
theorem exists_cutStrands (X : FoamCat P k C) (S : Finset C) (outer : C → Bool) :
    ∃ r : WebRecut X (X.cutStrands S outer),
      IsPullback r.iso.hom (X.web.cutStrandsSource S outer) ∧
      ∀ σ, X.web.Adm σ →
        (X.web.cutStrands S outer).Adm (σ ∘ X.web.cutStrandsSource S outer) := by
  induction S using Finset.induction_on with
  | empty =>
    have he : (⟨_, X.web.relabel (Web.emptyLabels C X.E), X.shift⟩ : FoamCat P k C) =
        X.cutStrands ∅ outer :=
      congrArg (fun W => (⟨_, W, X.shift⟩ : FoamCat P k C)) (X.web.cutStrands_empty outer)
    have hm : X.web.cutStrandsSource ∅ outer = (Web.emptyLabels C X.E).symm := by
      funext x
      rcases x with c | x
      · exact (Finset.notMem_empty _ c.property).elim
      · rfl
    refine ⟨(WebRecut.relabel X (Web.emptyLabels C X.E)).then (.identify he), ?_, ?_⟩
    · have hi : IsPullback (𝟙 X) (X.web.cutStrandsSource ∅ outer ∘ Web.emptyLabels C X.E) := by
        rw [hm, Equiv.symm_comp_self]
        intro σ τ
        change X.web.proj σ τ = _
        rw [Web.proj, Matrix.diagonal_apply]
        by_cases h : σ = τ
        · subst h
          rw [ite_eq_left rfl]
          exact Web.chi_congr (and_iff_left rfl).symm
        · rw [ite_eq_right h, Web.chi_neg fun h' => h h'.2.symm]
      have h := hi.relabel (Web.emptyLabels C X.E) he fun σ hσ => by
        rw [hm, Equiv.symm_comp_self]
        exact hσ
      rw [Category.id_comp] at h
      exact h
    · intro σ hσ
      rw [hm, ← Web.cutStrands_empty, Web.relabel_adm, Function.comp_assoc,
        Equiv.symm_comp_self]
      exact hσ
  | insert c S hc ih =>
    obtain ⟨r, hr, ha⟩ := ih
    have hs := X.web.cutStrandsSource_insert outer hc
    have he : (⟨_, ((X.web.cutStrands S outer).cutStrand c (outer c)).relabel
        (Web.insertLabels hc), X.shift⟩ : FoamCat P k C) = X.cutStrands (insert c S) outer :=
      congrArg (fun W => (⟨_, W, X.shift⟩ : FoamCat P k C)) (X.web.cutStrands_insert outer hc)
    have hb (σ : X.E → Bool) (hσ : X.web.Adm σ) :
        ((X.web.cutStrands S outer).cutStrand c (outer c)).Adm
          (σ ∘ X.web.cutStrandsSource (insert c S) outer ∘ Web.insertLabels hc) := by
      rw [← hs]
      exact Web.cutStrand_adm _ c (outer c) (ha σ hσ)
    refine ⟨r.then (((X.cutStrands S outer).cutRecut c (outer c)).then
      ((WebRecut.relabel ((X.cutStrands S outer).cutStrand c (outer c))
        (Web.insertLabels (E := X.E) hc)).then (.identify he))), ?_, ?_⟩
    · have h := (congrArg (IsPullback _) hs).mp
        (hr.comp (isPullback_cutRecut (X.cutStrands S outer) c (outer c)) ha)
      have h' := h.relabel (Web.insertLabels hc) he hb
      rw [Category.assoc] at h'
      exact h'
    · intro σ hσ
      rw [← Web.cutStrands_insert _ _ hc, Web.relabel_adm]
      exact hb σ hσ

end FoamCat
end ExoticS4.Gl2.Tangle
