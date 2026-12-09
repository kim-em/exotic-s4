/- Reordering the crossings of a diagram (F l.1194–1198, 1281–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.DiagramCrossings
public import ExoticS4.Lib.Gl2.Tangle.Movie.VerticalInterchange
import all ExoticS4.Lib.Gl2.Tangle.Movie.VerticalInterchange

/-!
# Reordering the crossings of a diagram

Two diagrams with the same first smoothing and the same crossings, in any two orders, have
isomorphic complexes. Different crossings have disjoint arcs, so their surgeries commute. The
isomorphism relabels the arcs, with the Koszul sign of the reordering on each resolution.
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

private theorem relabel_chain {C : Type} {X Z S S' : FoamCat P k C} {a : X.E ≃ S.E}
    (ha : X.relabel a = S) {e : S.E ≃ S'.E} (he : S.relabel e = S') {b : Z.E ≃ S'.E}
    (hb : Z.relabel b = S') : X.relabel ((a.trans e).trans b.symm) = Z := by
  rw [relabel_eq_iff] at ha he hb ⊢
  refine ⟨fun x => b.injective ?_, fun c => b.injective ?_, ?_⟩
  · rw [← hb.1]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, he.1, ha.1]
  · rw [← hb.2.1]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, he.2.1, ha.2.1]
  · rw [ha.2.2, he.2.2, hb.2.2]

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
    (hm : (l.map (Prod.map e e)).Perm m)
    (hc : (l.map (Prod.map e e)).Pairwise
      fun p q => Commute (swap p.1 p.2) (swap q.1 q.2)) :
    (X.surgeries l).relabel (E' := (Y.surgeries m).E) e = Y.surgeries m := by
  have hp : ((l.map (Prod.map e e)).map fun p => swap p.1 p.2).prod =
      (m.map fun p => swap p.1 p.2).prod :=
    (hm.map _).prod_eq' (List.pairwise_map.mpr hc)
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

/-- Two diagrams with the same first smoothing and the same crossings, in any two orders. -/
structure Reordering {C : Type} (D E : Diagram P k C) where
  /-- The bijection of the arcs. -/
  arc : D.smoothing.E ≃ E.smoothing.E
  /-- The first smoothings agree. -/
  smoothing : D.smoothing.relabel arc = E.smoothing
  /-- The bijection of the crossings. -/
  crossing : D.Crossing ≃ E.Crossing
  /-- Corresponding crossings have the same arcs. -/
  pair : ∀ c, E.pair (crossing c) = Prod.map arc arc (D.pair c)
  /-- Corresponding crossings have the same degrees. -/
  base : ∀ c, E.base (crossing c) = D.base c

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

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

private theorem sites_map (i : D.complex.X.ι) : (D.sites i).map (Prod.map ρ.arc ρ.arc) =
    ((D.crossingList.filter (D.bits i)).map ρ.crossing).map E.pair := by
  rw [sites_eq, List.map_map, List.map_map]
  exact List.map_congr_left fun c _ => (ρ.pair c).symm

theorem sites_perm (i : D.complex.X.ι) :
    ((D.sites i).map (Prod.map ρ.arc ρ.arc)).Perm (E.sites (ρ.vertex i)) := by
  rw [sites_map, sites_eq]
  refine List.Perm.map _ ((List.perm_ext_iff_of_nodup
    ((D.nodup_crossingList.filter _).map ρ.crossing.injective)
    (E.nodup_crossingList.filter _)).mpr ?_)
  intro c
  obtain ⟨c, rfl⟩ := ρ.crossing.surjective c
  rw [List.mem_map_of_injective ρ.crossing.injective, List.mem_filter, List.mem_filter,
    ρ.bits_vertex]
  exact and_congr_left fun _ => iff_of_true (D.mem_crossingList _) (E.mem_crossingList _)

/-- The bijection between the arcs of corresponding resolutions. -/
def arcAt (i : D.complex.X.ι) : (D.complex.X.X i).E ≃ (E.complex.X.X (ρ.vertex i)).E :=
  ((D.arcs i).trans ρ.arc).trans (E.arcs (ρ.vertex i)).symm

/-- Corresponding resolutions agree after relabelling the arcs. -/
theorem relabel_resolution (i : D.complex.X.ι) :
    (D.complex.X.X i).relabel (ρ.arcAt i) = E.complex.X.X (ρ.vertex i) := by
  refine relabel_chain (S := D.smoothing.surgeries (D.sites i))
    (S' := E.smoothing.surgeries (E.sites (ρ.vertex i))) (D.relabel_arcs i)
    (surgeries_relabel ρ.smoothing (ρ.sites_perm i) ?_) (E.relabel_arcs _)
  rw [sites_map]
  exact List.pairwise_map.mpr (List.pairwise_of_forall fun c c' => E.swap_commute c c')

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
theorem weight_vertex (i j : D.complex.X.ι) (σ : D.smoothing.E → Bool) :
    D.weight i j σ = (((ρ.sign (ρ.vertex i) * ρ.sign (ρ.vertex j) : ℤˣ) : ℤ) : R) *
      E.weight (ρ.vertex i) (ρ.vertex j) (σ ∘ ρ.arc.symm) := by
  rw [weight_eq_sum, weight_eq_sum, ← ρ.crossing.sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hw : saddleWeight P (E.pair (ρ.crossing c)).1 (E.pair (ρ.crossing c)).2 (σ ∘ ρ.arc.symm) =
      saddleWeight P (D.pair c).1 (D.pair c).2 σ := by
    rw [ρ.pair]
    simp [saddleWeight]
  unfold term
  rw [hw, Web.chi_congr (ρ.raises_vertex i j c), ρ.edgeSign_crossing]
  by_cases h : D.Raises i j c
  · rw [ρ.sign_edge h]
    push_cast
    ring
  · simp [Web.chi_neg h]

/-- The recut of one resolution relabels the arcs. -/
def term (i : D.complex.X.ι) : FoamCat.WebRecut (D.complex.X.X i) (E.complex.X.X (ρ.vertex i)) :=
  (FoamCat.WebRecut.relabel _ (ρ.arcAt i)).then (.identify (ρ.relabel_resolution i))

private theorem adm_arcAt {i : D.complex.X.ι} {σ : (D.complex.X.X i).E → Bool}
    (h : (D.complex.X.X i).web.Adm σ) :
    (E.complex.X.X (ρ.vertex i)).web.Adm (σ ∘ (ρ.arcAt i).symm) := by
  have key {X Y : FoamCat P k C} {e : X.E ≃ Y.E} (he : X.relabel e = Y) {σ : X.E → Bool}
      (h : X.web.Adm σ) : Y.web.Adm (σ ∘ e.symm) := by
    obtain ⟨F, W, n⟩ := Y
    obtain ⟨hw, -⟩ : X.web.relabel e = W ∧ X.shift = n := by simpa [FoamCat.relabel] using he
    have h' : (X.web.relabel e).Adm (σ ∘ e.symm) := by
      rw [Web.relabel_adm, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
      exact h
    exact hw ▸ h'
  exact key (ρ.relabel_resolution i) h

/-- Reordering the crossings commutes with the differentials, up to the Koszul signs. -/
theorem edge (i j : D.complex.X.ι) : D.complex.d i j ≫ (ρ.term j).iso.hom =
    (ρ.term i).iso.hom ≫ (E.complex.changeSigns ρ.sign).d (ρ.vertex i) (ρ.vertex j) := by
  refine Vertical.relabel_comm (ρ.arcAt i) (ρ.arcAt j) _ _ _ _
    (Vertical.relabel_val _ (ρ.relabel_resolution i))
    (Vertical.relabel_val _ (ρ.relabel_resolution j)) fun σ τ h => ?_
  have hc (i : D.complex.X.ι) (σ : (D.complex.X.X i).E → Bool) :
      (σ ∘ (ρ.arcAt i).symm) ∘ (E.arcs (ρ.vertex i)).symm =
        (σ ∘ (D.arcs i).symm) ∘ ρ.arc.symm :=
    funext fun x => congrArg (fun y => σ ((D.arcs i).symm (ρ.arc.symm y)))
      ((E.arcs (ρ.vertex i)).apply_symm_apply x)
  rw [Cx.changeSigns_d]
  refine Eq.trans ?_ (Vertical.units_smul_val _ _ _ _).symm
  rw [D.d_entry i j σ τ h, E.d_entry _ _ _ _ (ρ.adm_arcAt h), hc, hc, ρ.weight_vertex,
    Web.chi_congr ρ.arc.symm.surjective.injective_comp_right.eq_iff]
  ring

/-- Reordering the crossings, as a recut of the cubes. -/
def recut : MovieTool.CubeRecut D.complex (E.complex.changeSigns ρ.sign) where
  vertex := ρ.vertex
  term := ρ.term
  degree := ρ.deg_vertex
  edge := ρ.edge

/-- Diagrams which differ by the order of their crossings have isomorphic complexes. -/
def iso : D.complex ≅ E.complex := ρ.recut.iso ≪≫ Cx.changeSignsIso _ _

end Reordering
end ExoticS4.Gl2.Tangle.Diagram
