/- Reordering the crossings of a diagram (F l.1194–1198, 1281–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.DiagramCrossings
public import ExoticS4.Lib.Gl2.Tangle.WebRefinement
public import ExoticS4.Lib.Gl2.Tangle.Movie.VerticalInterchange
import all ExoticS4.Lib.Gl2.Tangle.Movie.VerticalInterchange

/-!
# Reordering the crossings of a diagram

Two diagrams whose first smoothings have a common subdivision, with the same crossings in any two
orders, have isomorphic complexes. Different crossings have disjoint arcs, so their surgeries
commute. The isomorphism subdivides and relabels the arcs, with the Koszul sign of the reordering
on each resolution.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.Diagram
open Equiv CategoryTheory

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}

/-- A relabelling is determined by the successors, the outgoing ends and the shift. -/
theorem relabel_eq_iff {C : Type} {X Y : FoamCat P k C} (e : X.E ≃ Y.E) :
    X.relabel e = Y ↔ (∀ x, Y.web.next (e x) = e (X.web.next x)) ∧
      (∀ c, Y.web.out c = e (X.web.out c)) ∧ X.shift = Y.shift := by
  obtain ⟨F, W, n⟩ := Y
  constructor
  · intro h
    obtain ⟨hw, hn⟩ : X.web.relabel e = W ∧ X.shift = n := by simpa [FoamCat.relabel] using h
    refine ⟨fun x => ?_, fun c => ?_, hn⟩
    · exact (congrArg (fun V : Web C F => V.next (e x)) hw).symm.trans
        (congrArg (fun y => e (X.web.next y)) (e.symm_apply_apply x))
    · exact (congrArg (fun V : Web C F => V.out c) hw).symm
  · rintro ⟨h₁, h₂, h₃⟩
    have hw : X.web.relabel e = W := Web.ext
      (Equiv.ext fun x => (h₁ (e.symm x)).symm.trans (congrArg W.next (e.apply_symm_apply x)))
      (Function.Embedding.ext fun c => (h₂ c).symm)
    exact congrArg₂ (fun w n => (⟨F, w, n⟩ : FoamCat P k C)) hw h₃

private theorem prod_map {E F : Type} [DecidableEq E] [DecidableEq F] (e : E ≃ F)
    (l : List (E × E)) (x : E) :
    ((l.map (Prod.map e e)).map fun p => swap p.1 p.2).prod (e x) =
      e ((l.map fun p => swap p.1 p.2).prod x) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, Perm.mul_apply, ih, Prod.map]
    exact (e.injective.map_swap _ _ _).symm

/-- Surgeries at corresponding commuting pairs, in any order, agree after relabelling. -/
theorem surgeries_relabel {C : Type} {X Y : FoamCat P k C} {e : X.E ≃ Y.E}
    (h : X.relabel e = Y) {l : List (X.E × X.E)} {m : List (Y.E × Y.E)}
    (hm : ((l.map (Prod.map e e)).map fun p => swap p.1 p.2).Perm (m.map fun p => swap p.1 p.2))
    (hc : (m.map fun p => swap p.1 p.2).Pairwise Commute) :
    (X.surgeries l).relabel (E' := (Y.surgeries m).E) e = Y.surgeries m := by
  have hp : ((l.map (Prod.map e e)).map fun p => swap p.1 p.2).prod =
      (m.map fun p => swap p.1 p.2).prod := (hm.symm.prod_eq' hc).symm
  have hl : l.length = m.length := by simpa using hm.length_eq
  rw [relabel_eq_iff] at h
  refine (relabel_eq_iff (X := X.surgeries l) (Y := Y.surgeries m) e).mpr ⟨fun x => ?_, h.2.1, ?_⟩
  · change (m.map fun p => swap p.1 p.2).prod (Y.web.next (e x)) =
      e ((l.map fun p => swap p.1 p.2).prod (X.web.next x))
    rw [← hp, h.1, prod_map]
  · change X.shift + l.length = Y.shift + m.length
    rw [h.2.2, hl]

/-- The crossings in the order of the tensor factors. -/
def crossingList {C : Type} : (D : Diagram P k C) → List D.Crossing
  | .flat _ => []
  | .positive _ _ _ _ => [()]
  | .negative _ _ _ _ => [()]
  | .tensor D E => D.crossingList.map Sum.inl ++ E.crossingList.map Sum.inr
  | .reglue _ D => D.crossingList
  | .close _ D => D.crossingList

theorem mem_crossingList {C : Type} : (D : Diagram P k C) → (c : D.Crossing) → c ∈ D.crossingList
  | .flat _, c => Empty.elim c
  | .positive _ _ _ _, _ => List.mem_singleton.mpr rfl
  | .negative _ _ _ _, _ => List.mem_singleton.mpr rfl
  | .tensor D E, c => match c with
    | .inl c => List.mem_append_left _ (List.mem_map_of_mem (D.mem_crossingList c))
    | .inr c => List.mem_append_right _ (List.mem_map_of_mem (E.mem_crossingList c))
  | .reglue _ D, c => D.mem_crossingList c
  | .close _ D, c => D.mem_crossingList c

theorem nodup_crossingList {C : Type} : (D : Diagram P k C) → D.crossingList.Nodup
  | .flat _ => List.nodup_nil
  | .positive _ _ _ _ => List.nodup_singleton _
  | .negative _ _ _ _ => List.nodup_singleton _
  | .tensor D E => List.Nodup.append (D.nodup_crossingList.map Sum.inl_injective)
      (E.nodup_crossingList.map Sum.inr_injective) (by
        intro x hx hy
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
        obtain ⟨b, -, h⟩ := List.mem_map.mp hy
        exact Sum.inr_ne_inl h)
  | .reglue _ D => D.nodup_crossingList
  | .close _ D => D.nodup_crossingList

/-- Surgeries at different crossings commute, because the crossings have disjoint arcs. -/
theorem swap_commute {C : Type} : (D : Diagram P k C) → (c c' : D.Crossing) →
    Commute (swap (D.pair c).1 (D.pair c).2) (swap (D.pair c').1 (D.pair c').2)
  | .flat _, c, _ => Empty.elim c
  | .positive _ _ _ _, _, _ => Commute.refl _
  | .negative _ _ _ _, _, _ => Commute.refl _
  | .tensor D E, c, c' => by
    have hl (a b : D.smoothing.E) : swap (Sum.inl a : D.smoothing.E ⊕ E.smoothing.E) (Sum.inl b) =
        sumCongr (swap a b) (1 : Perm E.smoothing.E) := (Perm.sumCongr_swap_refl a b).symm
    have hr (a b : E.smoothing.E) : swap (Sum.inr a : D.smoothing.E ⊕ E.smoothing.E) (Sum.inr b) =
        sumCongr (1 : Perm D.smoothing.E) (swap a b) := (Perm.sumCongr_refl_swap a b).symm
    have hm (a b : Perm D.smoothing.E) (a' b' : Perm E.smoothing.E) (h : Commute a b)
        (h' : Commute a' b') : Commute (sumCongr a a') (sumCongr b b') :=
      (Perm.sumCongr_mul a a' b b').trans ((congrArg₂ sumCongr h.eq h'.eq).trans
        (Perm.sumCongr_mul b b' a a').symm)
    rcases c with c | c <;> rcases c' with c' | c'
    · change Commute (swap (Sum.inl _) (Sum.inl _)) (swap (Sum.inl _) (Sum.inl _))
      rw [hl, hl]
      exact hm _ _ _ _ (D.swap_commute c c') (Commute.refl _)
    · change Commute (swap (Sum.inl _) (Sum.inl _)) (swap (Sum.inr _) (Sum.inr _))
      rw [hl, hr]
      exact hm _ _ _ _ (Commute.one_right _) (Commute.one_left _)
    · change Commute (swap (Sum.inr _) (Sum.inr _)) (swap (Sum.inl _) (Sum.inl _))
      rw [hl, hr]
      exact hm _ _ _ _ (Commute.one_left _) (Commute.one_right _)
    · change Commute (swap (Sum.inr _) (Sum.inr _)) (swap (Sum.inr _) (Sum.inr _))
      rw [hr, hr]
      exact hm _ _ _ _ (Commute.refl _) (E.swap_commute c c')
  | .reglue _ D, c, c' => D.swap_commute c c'
  | .close _ D, c, c' => D.swap_commute c c'

private theorem commute_map {E F : Type} [DecidableEq E] [DecidableEq F] {f : E → F}
    (hf : Function.Injective f) {a b c d : E} (h : Commute (swap a b) (swap c d)) :
    Commute (swap (f a) (f b)) (swap (f c) (f d)) := by
  have key (a b : E) : swap (f a) (f b) = Perm.viaEmbeddingHom ⟨f, hf⟩ (swap a b) := by
    ext x
    by_cases hx : x ∈ Set.range f
    · obtain ⟨x, rfl⟩ := hx
      exact (hf.map_swap a b x).symm.trans (Perm.viaEmbedding_apply (swap a b) ⟨f, hf⟩ x).symm
    · refine (swap_apply_of_ne_of_ne (fun h => hx ⟨a, h.symm⟩) fun h => hx ⟨b, h.symm⟩).trans
        (Perm.viaEmbedding_apply_of_notMem (swap a b) ⟨f, hf⟩ x hx).symm
  rw [key, key]
  exact h.map _

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Two diagrams with the same crossings, in any two orders, whose first smoothings have a common
subdivision. -/
structure Reordering {C : Type} (D E : Diagram P k C) where
  /-- The subdivision of the first smoothing of `D`. -/
  left : D.smoothing.Refinement
  /-- The subdivision of the first smoothing of `E`. -/
  right : E.smoothing.Refinement
  /-- The bijection of the subdivided arcs. -/
  arc : left.obj.E ≃ right.obj.E
  /-- The subdivided webs agree. -/
  smoothing : left.obj.relabel arc = right.obj
  /-- The bijection of the crossings. -/
  crossing : D.Crossing ≃ E.Crossing
  /-- Corresponding crossings have the same two arcs, in either order. -/
  pair : ∀ c, s(right.tail (E.pair (crossing c)).1, right.tail (E.pair (crossing c)).2) =
    s(arc (left.tail (D.pair c).1), arc (left.tail (D.pair c).2))
  /-- Corresponding crossings have the same degrees. -/
  base : ∀ c, E.base (crossing c) = D.base c

/-- The sites of a resolution are the arcs of the crossings with the second smoothing. -/
theorem sites_eq {C : Type} : (D : Diagram P k C) → (i : D.complex.X.ι) →
    D.sites i = (D.crossingList.filter (D.bits i)).map D.pair
  | .flat _, _ => rfl
  | .positive _ _ _ _, i => by cases i <;> rfl
  | .negative _ _ _ _, i => by cases i <;> rfl
  | .tensor D E, i => by
    change (D.sites i.1).map _ ++ (E.sites i.2).map _ =
      ((D.crossingList.map Sum.inl ++ E.crossingList.map Sum.inr).filter
        ((D.tensor E).bits i)).map _
    rw [D.sites_eq, E.sites_eq, List.filter_append, List.map_append, List.filter_map,
      List.filter_map, List.map_map, List.map_map, List.map_map, List.map_map]
    rfl
  | .reglue _ D, i => D.sites_eq i
  | .close _ D, i => D.sites_eq i

private theorem sumCongr_cast {A B A' B' : Type} (h : A = A') (h' : B = B') :
    sumCongr (Equiv.cast h) (Equiv.cast h') = Equiv.cast (congrArg₂ Sum h h') := by
  subst h h'
  exact sumCongr_refl

/-- The identification of the arcs is the one given by `resolution_eq`. -/
theorem arcs_eq {C : Type} : (D : Diagram P k C) → (i : D.complex.X.ι) →
    D.arcs i = Equiv.cast (congrArg FoamCat.E (D.resolution_eq i))
  | .flat _, _ => rfl
  | .positive _ _ _ _, i => by cases i <;> rfl
  | .negative _ _ _ _, i => by cases i <;> rfl
  | .tensor D E, i => (congrArg₂ sumCongr (D.arcs_eq i.1) (E.arcs_eq i.2)).trans
      (sumCongr_cast _ _)
  | .reglue _ D, i => D.arcs_eq i
  | .close _ D, i => D.arcs_eq i

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem relabel_cast {C : Type} {X Y : FoamCat P k C} (h : X = Y) :
    X.relabel (Equiv.cast (congrArg FoamCat.E h)) = Y := by
  subst h
  exact (relabel_eq_iff _).mpr ⟨fun _ => rfl, fun _ => rfl, rfl⟩

theorem relabel_arcs {C : Type} (D : Diagram P k C) (i : D.complex.X.ι) :
    (D.complex.X.X i).relabel (E' := (D.smoothing.surgeries (D.sites i)).E) (D.arcs i) =
      D.smoothing.surgeries (D.sites i) := by
  rw [arcs_eq]
  exact relabel_cast (D.resolution_eq i)

private theorem isPullback_cast {C : Type} {X Y : FoamCat P k C} (h : X = Y) :
    FoamCat.IsPullback (eqToHom h) (Equiv.cast (congrArg FoamCat.E h)).symm ∧
      ∀ σ, X.web.Adm σ → Y.web.Adm (σ ∘ (Equiv.cast (congrArg FoamCat.E h)).symm) := by
  subst h
  exact ⟨FoamCat.isPullback_id X, fun _ h => h⟩

theorem isPullback_arcs {C : Type} (D : Diagram P k C) (i : D.complex.X.ι) :
    FoamCat.IsPullback (Y := D.smoothing.surgeries (D.sites i)) (eqToHom (D.resolution_eq i))
      (D.arcs i).symm ∧ ∀ σ, (D.complex.X.X i).web.Adm σ →
        (D.smoothing.surgeries (D.sites i)).web.Adm (σ ∘ (D.arcs i).symm) := by
  rw [arcs_eq]
  exact isPullback_cast (D.resolution_eq i)

/-- The inverse of a pullback isomorphism compares the two pullbacks. -/
private theorem comp_inv_val {C : Type} {X Y Z : FoamCat P k C} {a : X ⟶ Z} {b : Y ≅ Z}
    {m : Z.E → X.E} {n : Z.E → Y.E} (ha : FoamCat.IsPullback a m) (hb : FoamCat.IsPullback b.hom n)
    (hn : Function.Surjective n) (σ : X.E → Bool) (τ : Y.E → Bool) (hτ : Y.web.Adm τ) :
    (a ≫ b.inv).val σ τ = Web.chi (X.web.Adm σ ∧ σ ∘ m = τ ∘ n) := by
  have h : ((a ≫ b.inv) ≫ b.hom).val σ (τ ∘ n) = (a ≫ b.inv).val σ τ := by
    rw [FoamCat.comp_val, Matrix.mul_apply, Finset.sum_eq_single τ]
    · rw [hb, Web.chi_pos ⟨hτ, rfl⟩, mul_one]
    · intro υ _ hυ
      rw [hb, Web.chi_neg fun h => hυ (hn.injective_comp_right h.2).symm, mul_zero]
    · simp
  rw [← h, Category.assoc, b.inv_hom_id, Category.comp_id, ha]
  exact Web.chi_congr (and_congr_right fun _ => eq_comm)

/-- Two foams which are diagonal in fixed coordinates commute with the comparison of states when
their weights agree on corresponding states. -/
private theorem diagonal_comm {C : Type} {X X' Y Y' : FoamCat P k C} {A B M : Type}
    {f : X ⟶ X'} {g : Y ⟶ Y'} (t : X ≅ Y) {t' : X' ⟶ Y'} (α : X.E ≃ A) (α' : X'.E ≃ A)
    (β : Y.E ≃ B) (β' : Y'.E ≃ B) (m : M → A) (n : M → B)
    (hn : Function.Surjective n) (w : (A → Bool) → R) (v : (B → Bool) → R)
    (hf : ∀ σ τ, X.web.Adm σ →
      f.val σ τ = Web.chi (σ ∘ α.symm = τ ∘ α'.symm) * w (σ ∘ α.symm))
    (hg : ∀ σ τ, Y.web.Adm σ →
      g.val σ τ = Web.chi (σ ∘ β.symm = τ ∘ β'.symm) * v (σ ∘ β.symm))
    (ht : ∀ σ τ, Y.web.Adm τ →
      t.hom.val σ τ = Web.chi (X.web.Adm σ ∧ (σ ∘ α.symm) ∘ m = (τ ∘ β.symm) ∘ n))
    (ht' : ∀ σ τ, Y'.web.Adm τ →
      t'.val σ τ = Web.chi (X'.web.Adm σ ∧ (σ ∘ α'.symm) ∘ m = (τ ∘ β'.symm) ∘ n))
    (hw : ∀ σ τ, σ ∘ m = τ ∘ n → w σ = v τ) :
    f ≫ t' = t.hom ≫ g := by
  apply FoamCat.hom_ext
  ext σ υ
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  by_cases hσ : X.web.Adm σ
  swap
  · have h₁ : (f ≫ t').val σ υ = 0 := by
      by_contra h
      exact hσ ((f ≫ t').property.supported _ _ h).1
    have h₂ : (t.hom ≫ g).val σ υ = 0 := by
      by_contra h
      exact hσ ((t.hom ≫ g).property.supported _ _ h).1
    exact h₁.trans h₂.symm
  by_cases hυ : Y'.web.Adm υ
  swap
  · have h₁ : (f ≫ t').val σ υ = 0 := by
      by_contra h
      exact hυ ((f ≫ t').property.supported _ _ h).2.1
    have h₂ : (t.hom ≫ g).val σ υ = 0 := by
      by_contra h
      exact hυ ((t.hom ≫ g).property.supported _ _ h).2.1
    exact h₁.trans h₂.symm
  -- the only contributing states
  let τ : X'.E → Bool := (σ ∘ α.symm) ∘ α'
  let ρ : Y.E → Bool := (υ ∘ β'.symm) ∘ β
  have hτ : τ ∘ α'.symm = σ ∘ α.symm := by
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  have hρ : ρ ∘ β.symm = υ ∘ β'.symm := by
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  have hl : (f ≫ t').val σ υ = f.val σ τ * t'.val τ υ := by
    rw [FoamCat.comp_val, Matrix.mul_apply, Finset.sum_eq_single τ]
    · intro τ' _ h
      rw [hf σ τ' hσ, Web.chi_neg fun h' => h
        (α'.symm.surjective.injective_comp_right (h'.symm.trans hτ.symm)), zero_mul, zero_mul]
    · simp
  have hr : (t.hom ≫ g).val σ υ = t.hom.val σ ρ * g.val ρ υ := by
    rw [FoamCat.comp_val, Matrix.mul_apply, Finset.sum_eq_single ρ]
    · intro ρ' _ h
      by_cases ha : Y.web.Adm ρ'
      · rw [hg ρ' υ ha, Web.chi_neg fun h' => h
          (β.symm.surjective.injective_comp_right (h'.trans hρ.symm)), zero_mul, mul_zero]
      · have h0 : g.val ρ' υ = 0 := by
          by_contra h
          exact ha (g.property.supported _ _ h).1
        rw [h0, mul_zero]
    · simp
  rw [hl, hr, ht' τ υ hυ, hτ, hf σ τ hσ, hτ, Web.chi_pos rfl, one_mul]
  by_cases hq : (σ ∘ α.symm) ∘ m = (υ ∘ β'.symm) ∘ n
  · have ha : Y.web.Adm ρ := by
      have h1 : (t.hom ≫ t.inv).val σ σ = 1 := by
        rw [t.hom_inv_id]
        exact (X.web.proj_apply_self σ).trans (Web.chi_pos hσ)
      rw [FoamCat.comp_val, Matrix.mul_apply] at h1
      obtain ⟨ρ', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
      have h' := left_ne_zero_of_mul h
      have ha' := (t.hom.property.supported _ _ h').2.1
      rw [ht σ ρ' ha'] at h'
      have hq' : (σ ∘ α.symm) ∘ m = (ρ' ∘ β.symm) ∘ n := by
        by_contra hne
        exact h' (Web.chi_neg fun h => hne h.2)
      have he : ρ' ∘ β.symm = ρ ∘ β.symm :=
        (hn.injective_comp_right (hq'.symm.trans hq)).trans hρ.symm
      rwa [β.symm.surjective.injective_comp_right he] at ha'
    have hr' : t.hom.val σ ρ * g.val ρ υ = w (σ ∘ α.symm) := by
      rw [ht σ ρ ha, hg ρ υ ha, hρ, Web.chi_pos ⟨hσ, hq⟩, Web.chi_pos rfl, one_mul, one_mul,
        ← hw _ _ hq]
    rw [hr']
    by_cases h0 : w (σ ∘ α.symm) = 0
    · rw [h0, zero_mul]
    · have hf' : f.val σ τ ≠ 0 := by
        rw [hf σ τ hσ, hτ, Web.chi_pos rfl, one_mul]
        exact h0
      rw [Web.chi_pos ⟨(f.property.supported _ _ hf').2.1, hq⟩, mul_one]
  · have h₂ : t.hom.val σ ρ * g.val ρ υ = 0 := by
      by_cases ha : Y.web.Adm ρ
      · rw [ht σ ρ ha, hρ, Web.chi_neg fun h => hq h.2, zero_mul]
      · have h0 : g.val ρ υ = 0 := by
          by_contra h
          exact ha (g.property.supported _ _ h).1
        rw [h0, mul_zero]
    rw [h₂, Web.chi_neg fun h => hq h.2, mul_zero]

namespace Reordering

variable {C : Type} {D E : Diagram P k C} (ρ : Reordering D E)

/-- The resolution with the same smoothing at every crossing. -/
def vertex : D.complex.X.ι ≃ E.complex.X.ι :=
  D.bits.trans ((ρ.crossing.arrowCongr (Equiv.refl Bool)).trans E.bits.symm)

theorem bits_vertex (i : D.complex.X.ι) (c : D.Crossing) :
    E.bits (ρ.vertex i) (ρ.crossing c) = D.bits i c := by
  simp [vertex]

theorem degrees_vertex (i : D.complex.X.ι) (c : D.Crossing) :
    E.degrees (ρ.vertex i) (ρ.crossing c) = D.degrees i c := by
  rw [degrees, degrees, ρ.bits_vertex, ρ.base]

theorem deg_vertex (i : D.complex.X.ι) : E.complex.deg (ρ.vertex i) = D.complex.deg i := by
  rw [deg_eq_sum, deg_eq_sum, ← ρ.crossing.sum_comp]
  exact Finset.sum_congr rfl fun c _ => ρ.degrees_vertex i c

/-- The sites of a resolution in the subdivision of `D`. -/
abbrev leftSites (i : D.complex.X.ι) : List (ρ.left.obj.E × ρ.left.obj.E) :=
  (D.sites i).map (Prod.map ρ.left.tail ρ.left.tail)

/-- The sites of a resolution in the subdivision of `E`. -/
abbrev rightSites (j : E.complex.X.ι) : List (ρ.right.obj.E × ρ.right.obj.E) :=
  (E.sites j).map (Prod.map ρ.right.tail ρ.right.tail)

/-- The surgery at a crossing of `E`, in the common subdivision. -/
def siteSwap (c : E.Crossing) : Perm ρ.right.obj.E :=
  swap (ρ.right.tail (E.pair c).1) (ρ.right.tail (E.pair c).2)

private theorem right_swaps (j : E.complex.X.ι) : ((ρ.rightSites j).map fun p => swap p.1 p.2) =
    (E.crossingList.filter (E.bits j)).map ρ.siteSwap := by
  rw [rightSites, sites_eq, List.map_map, List.map_map]
  rfl

private theorem left_swaps (i : D.complex.X.ι) :
    (((ρ.leftSites i).map (Prod.map ρ.arc ρ.arc)).map fun p => swap p.1 p.2) =
      ((D.crossingList.filter (D.bits i)).map ρ.crossing).map ρ.siteSwap := by
  rw [leftSites, sites_eq, List.map_map, List.map_map, List.map_map, List.map_map]
  refine List.map_congr_left fun c _ => ?_
  change swap (ρ.arc (ρ.left.tail (D.pair c).1)) (ρ.arc (ρ.left.tail (D.pair c).2)) =
    swap (ρ.right.tail (E.pair (ρ.crossing c)).1) (ρ.right.tail (E.pair (ρ.crossing c)).2)
  rcases Sym2.eq_iff.mp (ρ.pair c) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact (congrArg₂ swap h₁ h₂).symm
  · exact (swap_comm _ _).trans (congrArg₂ swap h₁ h₂).symm

theorem swaps_perm (i : D.complex.X.ι) :
    (((ρ.leftSites i).map (Prod.map ρ.arc ρ.arc)).map fun p => swap p.1 p.2).Perm
      ((ρ.rightSites (ρ.vertex i)).map fun p => swap p.1 p.2) := by
  rw [left_swaps, right_swaps]
  refine List.Perm.map _ ((List.perm_ext_iff_of_nodup
    ((D.nodup_crossingList.filter _).map ρ.crossing.injective)
    (E.nodup_crossingList.filter _)).mpr fun c => ?_)
  obtain ⟨c, rfl⟩ := ρ.crossing.surjective c
  rw [List.mem_map_of_injective ρ.crossing.injective, List.mem_filter, List.mem_filter,
    ρ.bits_vertex]
  exact and_congr_left fun _ => iff_of_true (D.mem_crossingList _) (E.mem_crossingList _)

/-- Corresponding subdivided resolutions agree after relabelling the arcs. -/
theorem relabel_resolution (i : D.complex.X.ι) :
    (ρ.left.obj.surgeries (ρ.leftSites i)).relabel
      (E' := (ρ.right.obj.surgeries (ρ.rightSites (ρ.vertex i))).E) ρ.arc =
      ρ.right.obj.surgeries (ρ.rightSites (ρ.vertex i)) := by
  refine surgeries_relabel ρ.smoothing (ρ.swaps_perm i) ?_
  rw [right_swaps]
  exact List.pairwise_map.mpr (List.pairwise_of_forall fun c c' =>
    commute_map ρ.right.tail_injective (E.swap_commute c c'))

/-- The order of the crossings of `E`, on the crossings of `D`. -/
def order (x y : D.Crossing) : Prop := E.Before (ρ.crossing x) (ρ.crossing y)

instance : IsStrictTotalOrder D.Crossing ρ.order :=
  (RelEmbedding.preimage ρ.crossing.toEmbedding E.Before).isStrictTotalOrder

/-- The Koszul sign of the reordering at a resolution. -/
def sign (j : E.complex.X.ι) : ℤˣ :=
  Koszul.reorderSign D.Before ρ.order fun c => E.degrees j (ρ.crossing c)

private theorem edgeSign_crossing (i : D.complex.X.ι) (c : D.Crossing) :
    Koszul.edgeSign E.Before (E.degrees (ρ.vertex i)) (ρ.crossing c) =
      Koszul.edgeSign ρ.order (D.degrees i) c := by
  unfold Koszul.edgeSign
  rw [← ρ.crossing.prod_comp]
  exact Finset.prod_congr rfl fun x _ => by rw [ρ.degrees_vertex]; rfl

private theorem raises_vertex (i j : D.complex.X.ι) (c : D.Crossing) :
    E.Raises (ρ.vertex i) (ρ.vertex j) (ρ.crossing c) ↔ D.Raises i j c := by
  unfold Raises
  rw [ρ.bits_vertex, ρ.bits_vertex]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · have := h (ρ.crossing x) (ρ.crossing.injective.ne hx)
    rwa [ρ.bits_vertex, ρ.bits_vertex] at this
  · obtain ⟨x, rfl⟩ := ρ.crossing.surjective x
    rw [ρ.bits_vertex, ρ.bits_vertex]
    exact h x fun h' => hx (congrArg _ h')

private theorem sign_edge {i j : D.complex.X.ι} {c : D.Crossing} (h : D.Raises i j c) :
    Koszul.edgeSign D.Before (D.degrees i) c = ρ.sign (ρ.vertex i) * ρ.sign (ρ.vertex j) *
      Koszul.edgeSign ρ.order (D.degrees i) c := by
  have hd (i : D.complex.X.ι) : (fun c => E.degrees (ρ.vertex i) (ρ.crossing c)) = D.degrees i :=
    funext (ρ.degrees_vertex i)
  rw [sign, sign, hd, hd, Koszul.reorderSign_mul D.Before ρ.order (c := c), mul_assoc,
    Int.units_mul_self, mul_one]
  · simp [degrees, h.1, h.2.1]
  · intro x hx
    rw [degrees, degrees, h.2.2 x hx]

/-- Reordering multiplies each entry of the differential by the signs of its two ends. -/
theorem weight_vertex (i j : D.complex.X.ι) {σ : D.smoothing.E → Bool} {τ : E.smoothing.E → Bool}
    (h : (σ ∘ ρ.left.source) ∘ ρ.arc.symm = τ ∘ ρ.right.source) :
    D.weight i j σ = (((ρ.sign (ρ.vertex i) * ρ.sign (ρ.vertex j) : ℤˣ) : ℤ) : R) *
      E.weight (ρ.vertex i) (ρ.vertex j) τ := by
  rw [weight_eq_sum, weight_eq_sum, ← ρ.crossing.sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hc {a : D.smoothing.E} {b : E.smoothing.E} (g : ρ.right.tail b = ρ.arc (ρ.left.tail a)) :
      τ b = σ a := by
    have h' := congrFun h (ρ.right.tail b)
    simp only [Function.comp_apply, ρ.right.source_tail] at h'
    rw [← h', g, Equiv.symm_apply_apply, ρ.left.source_tail]
  have hw : saddleWeight P (E.pair (ρ.crossing c)).1 (E.pair (ρ.crossing c)).2 τ =
      saddleWeight P (D.pair c).1 (D.pair c).2 σ := by
    rcases Sym2.eq_iff.mp (ρ.pair c) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [saddleWeight, saddleWeight, hc h₁, hc h₂]
    · rw [saddleWeight, saddleWeight, hc h₁, hc h₂]
      by_cases hs : σ (D.pair c).1 = σ (D.pair c).2
      · rw [hs]
      · rw [Web.chi_neg hs, Web.chi_neg (Ne.symm hs), zero_mul, zero_mul]
  unfold term
  rw [hw, Web.chi_congr (ρ.raises_vertex i j c), ρ.edgeSign_crossing]
  by_cases h : D.Raises i j c
  · rw [ρ.sign_edge h]
    push_cast
    ring
  · simp [Web.chi_neg h]

/-- The recut from a resolution of `D` to the common subdivision. -/
def leftRecut (i : D.complex.X.ι) : FoamCat.WebRecut (D.complex.X.X i)
    (ρ.right.obj.surgeries (ρ.rightSites (ρ.vertex i))) :=
  (FoamCat.WebRecut.identify (D.resolution_eq i)).then ((ρ.left.recut (D.sites i)).then
    ((FoamCat.WebRecut.relabel (ρ.left.obj.surgeries (ρ.leftSites i)) ρ.arc).then
      (.identify (ρ.relabel_resolution i))))

/-- The recut from a resolution of `E` to the common subdivision. -/
def rightRecut (j : E.complex.X.ι) : FoamCat.WebRecut (E.complex.X.X j)
    (ρ.right.obj.surgeries (ρ.rightSites j)) :=
  (FoamCat.WebRecut.identify (E.resolution_eq j)).then (ρ.right.recut (E.sites j))

theorem isPullback_left (i : D.complex.X.ι) : FoamCat.IsPullback (ρ.leftRecut i).iso.hom
    ((D.arcs i).symm ∘ ρ.left.source ∘ ρ.arc.symm) := by
  obtain ⟨h₁, a₁⟩ := D.isPullback_arcs i
  have h₂ := h₁.comp (ρ.left.isPullback (D.sites i)) a₁
  have h₃ := (h₂.comp (FoamCat.isPullback_relabel (ρ.left.obj.surgeries (ρ.leftSites i)) ρ.arc)
    fun σ h => ρ.left.adm _ _ (a₁ σ h)).identify (ρ.relabel_resolution i)
  rw [Category.assoc, Category.assoc] at h₃
  exact h₃

theorem isPullback_right (j : E.complex.X.ι) : FoamCat.IsPullback (ρ.rightRecut j).iso.hom
    ((E.arcs j).symm ∘ ρ.right.source) :=
  (E.isPullback_arcs j).1.comp (ρ.right.isPullback (E.sites j)) (E.isPullback_arcs j).2

/-- The recut between corresponding resolutions. -/
def term (i : D.complex.X.ι) : FoamCat.WebRecut (D.complex.X.X i) (E.complex.X.X (ρ.vertex i)) :=
  (ρ.leftRecut i).then (.reverse (ρ.rightRecut (ρ.vertex i)))

/-- The recut compares the colours of the subdivided arcs. -/
theorem term_val (i : D.complex.X.ι) (σ : (D.complex.X.X i).E → Bool)
    (τ : (E.complex.X.X (ρ.vertex i)).E → Bool) (h : (E.complex.X.X (ρ.vertex i)).web.Adm τ) :
    (ρ.term i).iso.hom.val σ τ = Web.chi ((D.complex.X.X i).web.Adm σ ∧
      (σ ∘ (D.arcs i).symm) ∘ (ρ.left.source ∘ ρ.arc.symm) =
        (τ ∘ (E.arcs (ρ.vertex i)).symm) ∘ ρ.right.source) :=
  comp_inv_val (ρ.isPullback_left i) (ρ.isPullback_right (ρ.vertex i))
    ((E.arcs _).symm.surjective.comp ρ.right.source_surjective) σ τ h

/-- Reordering the crossings commutes with the differentials, up to the Koszul signs. -/
theorem edge (i j : D.complex.X.ι) : D.complex.d i j ≫ (ρ.term j).iso.hom =
    (ρ.term i).iso.hom ≫ (E.complex.changeSigns ρ.sign).d (ρ.vertex i) (ρ.vertex j) := by
  refine diagonal_comm (ρ.term i).iso (D.arcs i) (D.arcs j) (E.arcs (ρ.vertex i))
    (E.arcs (ρ.vertex j))
    (ρ.left.source ∘ ρ.arc.symm) ρ.right.source ρ.right.source_surjective (D.weight i j)
    (fun τ => (((ρ.sign (ρ.vertex i) * ρ.sign (ρ.vertex j) : ℤˣ) : ℤ) : R) *
      E.weight (ρ.vertex i) (ρ.vertex j) τ) (D.d_entry i j) (fun σ τ h => ?_) (ρ.term_val i)
    (ρ.term_val j) fun σ τ h => ρ.weight_vertex i j h
  rw [Cx.changeSigns_d]
  refine (Vertical.units_smul_val _ _ _ _).trans ?_
  rw [E.d_entry _ _ _ _ h]
  ring

/-- Reordering the crossings, as a recut of the cubes. -/
def recut : MovieTool.CubeRecut D.complex (E.complex.changeSigns ρ.sign) where
  vertex := ρ.vertex
  term := ρ.term
  degree := ρ.deg_vertex
  edge := ρ.edge

/-- Diagrams which differ by subdivision and the order of their crossings have isomorphic
complexes. -/
def iso : D.complex ≅ E.complex := ρ.recut.iso ≪≫ Cx.changeSignsIso _ _

end Reordering
end ExoticS4.Gl2.Tangle.Diagram
