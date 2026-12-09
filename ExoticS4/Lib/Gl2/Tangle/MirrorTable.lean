/- Tables of mirror images (F l.1194–1198, 1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.MirrorStates
public import ExoticS4.Lib.Gl2.Tangle.TableStates

/-!
# Tables of mirror images

The mirror image has the same arcs and crossings. Its first smoothing exchanges the two arcs at
every crossing, so its table is computed from the table of the diagram.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle
open Equiv FoamCat

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} {C C' : Type}

namespace Diagram

/-- Exchange the two arcs at every crossing. -/
def exchange {C : Type} : (D : Diagram P k C) → Perm D.smoothing.E
  | .flat _ => Equiv.refl _
  | .positive _ a b _ => swap a b
  | .negative _ a b _ => swap a b
  | .tensor D E => D.exchange.sumCongr E.exchange
  | .reglue _ D => D.exchange
  | .close _ D => D.exchange

/-- The crossings of the mirror image. -/
def mirrorCrossing {C : Type} : (D : Diagram P k C) → D.Crossing ≃ D.mirror.Crossing
  | .flat _ => Equiv.refl _
  | .positive _ _ _ _ => Equiv.refl _
  | .negative _ _ _ _ => Equiv.refl _
  | .tensor D E => D.mirrorCrossing.sumCongr E.mirrorCrossing
  | .reglue _ D => D.mirrorCrossing
  | .close _ D => D.mirrorCrossing

theorem exchange_fst {C : Type} : (D : Diagram P k C) → (c : D.Crossing) →
    D.exchange (D.pair c).1 = (D.pair c).2
  | .positive _ a b _, _ => swap_apply_left a b
  | .negative _ a b _, _ => swap_apply_left a b
  | .tensor D E, c => by
    rcases c with c | c
    · exact congrArg Sum.inl (D.exchange_fst c)
    · exact congrArg Sum.inr (E.exchange_fst c)
  | .reglue _ D, c => D.exchange_fst c
  | .close _ D, c => D.exchange_fst c

theorem exchange_snd {C : Type} : (D : Diagram P k C) → (c : D.Crossing) →
    D.exchange (D.pair c).2 = (D.pair c).1
  | .positive _ a b _, _ => swap_apply_right a b
  | .negative _ a b _, _ => swap_apply_right a b
  | .tensor D E, c => by
    rcases c with c | c
    · exact congrArg Sum.inl (D.exchange_snd c)
    · exact congrArg Sum.inr (E.exchange_snd c)
  | .reglue _ D, c => D.exchange_snd c
  | .close _ D, c => D.exchange_snd c

theorem exchange_of_ne {C : Type} : (D : Diagram P k C) → (x : D.smoothing.E) →
    (∀ c, x ≠ (D.pair c).1 ∧ x ≠ (D.pair c).2) → D.exchange x = x
  | .flat _, _, _ => rfl
  | .positive _ _ _ _, _, h => swap_apply_of_ne_of_ne (h ()).1 (h ()).2
  | .negative _ _ _ _, _, h => swap_apply_of_ne_of_ne (h ()).1 (h ()).2
  | .tensor D E, x, h => by
    rcases x with x | x
    · exact congrArg Sum.inl (D.exchange_of_ne x fun c =>
      ⟨fun g => (h (.inl c)).1 (congrArg Sum.inl g), fun g => (h (.inl c)).2 (congrArg Sum.inl g)⟩)
    · exact congrArg Sum.inr (E.exchange_of_ne x fun c =>
      ⟨fun g => (h (.inr c)).1 (congrArg Sum.inr g), fun g => (h (.inr c)).2 (congrArg Sum.inr g)⟩)
  | .reglue _ D, x, h => D.exchange_of_ne x h
  | .close _ D, x, h => D.exchange_of_ne x h

theorem mirror_out {C : Type} : (D : Diagram P k C) → (c : C) →
    D.mirror.smoothing.web.out c = D.mirrorArc (D.smoothing.web.out c)
  | .flat _, _ => rfl
  | .positive _ _ _ _, _ => rfl
  | .negative _ _ _ _, _ => rfl
  | .tensor D _, .inl c => congrArg Sum.inl (D.mirror_out c)
  | .tensor _ E, .inr c => congrArg Sum.inr (E.mirror_out c)
  | .reglue _ D, c => D.mirror_out c
  | .close f D, c => D.mirror_out (f c)

theorem mirror_next {C : Type} : (D : Diagram P k C) → (x : D.smoothing.E) →
    D.mirror.smoothing.web.next (D.mirrorArc x) = D.mirrorArc (D.exchange (D.smoothing.web.next x))
  | .flat _, _ => rfl
  | .positive _ _ _ _, _ => rfl
  | .negative _ _ _ _, _ => rfl
  | .tensor D E, x => by
    rcases x with x | x
    · exact congrArg Sum.inl (D.mirror_next x)
    · exact congrArg Sum.inr (E.mirror_next x)
  | .reglue θ D, x => by
    change (D.mirror.smoothing.web.reglue θ).next (D.mirrorArc x) =
      D.mirrorArc (D.exchange ((D.smoothing.web.reglue θ).next x))
    change D.smoothing.E at x
    by_cases hc : x ∈ Set.range D.smoothing.web.out
    · obtain ⟨c, rfl⟩ := hc
      rw [← D.mirror_out, Web.reglue_next_out, Web.reglue_next_out, D.mirror_out, D.mirror_next]
    · rw [Web.reglue_next_of_notMem _ _ hc, Web.reglue_next_of_notMem, D.mirror_next]
      rintro ⟨c, h⟩
      exact hc ⟨c, D.mirrorArc.injective ((D.mirror_out c).symm.trans h)⟩
  | .close _ D, x => D.mirror_next x

theorem mirror_pair {C : Type} : (D : Diagram P k C) → (c : D.Crossing) →
    D.mirror.pair (D.mirrorCrossing c) = (D.pair c).map D.mirrorArc D.mirrorArc
  | .positive _ _ _ _, _ => rfl
  | .negative _ _ _ _, _ => rfl
  | .tensor D E, c => by
    rcases c with c | c
    · exact congrArg (Prod.map Sum.inl Sum.inl) (D.mirror_pair c)
    · exact congrArg (Prod.map Sum.inr Sum.inr) (E.mirror_pair c)
  | .reglue _ D, c => D.mirror_pair c
  | .close _ D, c => D.mirror_pair c

theorem mirror_base {C : Type} : (D : Diagram P k C) → (c : D.Crossing) →
    D.mirror.base (D.mirrorCrossing c) = -1 - D.base c
  | .positive _ _ _ _, _ => rfl
  | .negative _ _ _ _, _ => rfl
  | .tensor D E, c => by
    rcases c with c | c
    · exact D.mirror_base c
    · exact E.mirror_base c
  | .reglue _ D, c => D.mirror_base c
  | .close _ D, c => D.mirror_base c

theorem mirror_shift {C : Type} : (D : Diagram P k C) →
    D.mirror.smoothing.shift = -D.smoothing.shift - Fintype.card D.Crossing
  | .flat X => by
    change -X.shift = -X.shift - ((Fintype.card Empty : ℕ) : ℤ)
    simp
  | .positive X _ _ _ => by
    change -X.shift = -(X.shift + -1) - ((Fintype.card Unit : ℕ) : ℤ)
    simp
  | .negative X _ _ _ => by
    change -X.shift + -1 = -X.shift - ((Fintype.card Unit : ℕ) : ℤ)
    simp [sub_eq_add_neg]
  | .tensor D E => by
    have h : Fintype.card (D.tensor E).Crossing =
        Fintype.card D.Crossing + Fintype.card E.Crossing := Fintype.card_sum
    change D.mirror.smoothing.shift + E.mirror.smoothing.shift =
      -(D.smoothing.shift + E.smoothing.shift) - _
    rw [h, D.mirror_shift, E.mirror_shift]
    push_cast
    ring
  | .reglue _ D => D.mirror_shift
  | .close _ D => D.mirror_shift

end Diagram

namespace TableData

/-- Exchange the two arcs at every crossing. -/
def exchange (d : TableData) (y : ℕ) : ℕ :=
  if y ∈ d.fst then d.snd.getD (d.fst.idxOf y) 0
  else if y ∈ d.snd then d.fst.getD (d.snd.idxOf y) 0 else y

/-- The data of the mirror image. -/
def mirror (d : TableData) : TableData where
  next := d.next.map d.exchange
  out := d.out
  fst := d.fst
  snd := d.snd
  base := d.base.map (-1 - ·)
  shift := -d.shift - d.fst.length

end TableData

theorem Numbering.card_eq {A : Type} [Fintype A] {n : ℕ} (a : Numbering A n) :
    Fintype.card A = n := by
  have h : Function.Bijective fun x => (⟨a.code x, a.lt x⟩ : Fin n) :=
    ⟨fun x y h => a.injective (congrArg Fin.val h), fun i =>
      (a.surjective i i.isLt).imp fun _ h => Fin.ext h⟩
  rw [Fintype.card_of_bijective h, Fintype.card_fin]

/-- Transport a numbering along a bijection. -/
def Numbering.map {A B : Type} {n : ℕ} (a : Numbering A n) (e : A ≃ B) : Numbering B n where
  code x := a.code (e.symm x)
  lt _ := a.lt _
  injective := a.injective.comp e.symm.injective
  surjective i hi := (a.surjective i hi).elim fun x h =>
    ⟨e x, (congrArg a.code (e.symm_apply_apply x)).trans h⟩

namespace Diagram.Table

variable {D : Diagram P k C} {d : TableData}

theorem code_exchange (T : D.Table d) (x : D.smoothing.E) :
    T.arc.code (D.exchange x) = d.exchange (T.arc.code x) := by
  unfold TableData.exchange
  split_ifs with h h'
  · have hi := List.idxOf_lt_length_iff.mpr h
    obtain ⟨c, hc⟩ := T.crossing.surjective _ hi
    have hx : (D.pair c).1 = x := T.arc.injective (by
      rw [T.fst_eq, hc, List.getD_eq_getElem _ _ hi, List.getElem_idxOf])
    rw [← hc, ← T.snd_eq, ← D.exchange_fst, hx]
  · have hi := List.idxOf_lt_length_iff.mpr h'
    obtain ⟨c, hc⟩ := T.crossing.surjective _ (hi.trans_eq T.snd_length)
    have hx : (D.pair c).2 = x := T.arc.injective (by
      rw [T.snd_eq, hc, List.getD_eq_getElem _ _ hi, List.getElem_idxOf])
    rw [← hc, ← T.fst_eq, ← D.exchange_snd, hx]
  · refine congrArg _ (D.exchange_of_ne x fun c => ⟨?_, ?_⟩)
    · rintro rfl
      rw [T.fst_eq, List.getD_eq_getElem _ _ (T.crossing.lt c)] at h
      exact h (List.getElem_mem _)
    · rintro rfl
      rw [T.snd_eq, List.getD_eq_getElem _ _ ((T.crossing.lt c).trans_eq T.snd_length.symm)] at h'
      exact h' (List.getElem_mem _)

/-- The table of the mirror image. -/
def mirror (T : D.Table d) : D.mirror.Table d.mirror where
  arc := (T.arc.map D.mirrorArc).cast (by simp [TableData.mirror])
  port := T.port
  crossing := T.crossing.map D.mirrorCrossing
  snd_length := T.snd_length
  base_length := (List.length_map _).trans T.base_length
  next_eq x := by
    obtain ⟨x, rfl⟩ := D.mirrorArc.surjective x
    change T.arc.code (D.mirrorArc.symm _) =
      (d.next.map d.exchange).getD (T.arc.code (D.mirrorArc.symm (D.mirrorArc x))) 0
    rw [D.mirror_next, symm_apply_apply, symm_apply_apply, T.code_exchange, T.next_eq]
    exact (Numbering.getD_map _ 0 0 (T.arc.lt x)).symm
  out_eq c := by
    change T.arc.code (D.mirrorArc.symm _) = _
    rw [D.mirror_out, symm_apply_apply]
    exact T.out_eq c
  fst_eq c := by
    obtain ⟨c, rfl⟩ := D.mirrorCrossing.surjective c
    change T.arc.code (D.mirrorArc.symm _) =
      d.fst.getD (T.crossing.code (D.mirrorCrossing.symm _)) 0
    rw [D.mirror_pair, symm_apply_apply, ← T.fst_eq]
    exact congrArg _ (D.mirrorArc.symm_apply_apply _)
  snd_eq c := by
    obtain ⟨c, rfl⟩ := D.mirrorCrossing.surjective c
    change T.arc.code (D.mirrorArc.symm _) =
      d.snd.getD (T.crossing.code (D.mirrorCrossing.symm _)) 0
    rw [D.mirror_pair, symm_apply_apply, ← T.snd_eq]
    exact congrArg _ (D.mirrorArc.symm_apply_apply _)
  base_eq c := by
    obtain ⟨c, rfl⟩ := D.mirrorCrossing.surjective c
    change _ = (d.base.map (-1 - ·)).getD (T.crossing.code (D.mirrorCrossing.symm _)) 0
    rw [D.mirror_base, symm_apply_apply, T.base_eq]
    exact (Numbering.getD_map _ 0 0 ((T.crossing.lt c).trans_eq T.base_length.symm)).symm
  shift_eq := by
    rw [D.mirror_shift, T.shift_eq, T.crossing.card_eq]
    rfl

end Diagram.Table

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

namespace Diagram

/-- The resolution of the mirror image with the same web has the other smoothings. -/
theorem bits_mirror {C : Type} : (D : Diagram P k C) → (i : D.complex.X.ι) → (c : D.Crossing) →
    D.mirror.bits (D.mirrorVertex i) (D.mirrorCrossing c) = !D.bits i c
  | .positive _ _ _ _, _, _ => rfl
  | .negative _ _ _ _, _, _ => rfl
  | .tensor D E, i, c => by
    rcases c with c | c
    · exact D.bits_mirror i.1 c
    · exact E.bits_mirror i.2 c
  | .reglue _ D, i, c => D.bits_mirror i c
  | .close _ D, i, c => D.bits_mirror i c

namespace Table

variable {D E : Diagram P k C} {E' : Diagram P k C'} {d d' e : TableData}

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
theorem mirror_colour (T : D.Table d) (M : ℕ) :
    T.mirror.colour M = T.colour M ∘ D.mirrorArc.symm := rfl

theorem mirror_resolution (T : D.Table d) {A B : ℕ}
    (h : ∀ c < d.fst.length, B.testBit c = !A.testBit c) :
    T.mirror.resolution B = D.mirrorVertex (T.resolution A) := by
  refine (Equiv.symm_apply_eq _).mpr (funext fun c => ?_)
  obtain ⟨c, rfl⟩ := D.mirrorCrossing.surjective c
  rw [D.bits_mirror, resolution, Equiv.apply_symm_apply]
  exact (congrArg (fun c => B.testBit (T.crossing.code c))
    (D.mirrorCrossing.symm_apply_apply c)).trans (h _ (T.crossing.lt c))

/-- Follow a state through a map beside spectators, after gluing. -/
theorem carries_placed (T : D.Table d) (U : E.Table d') (V : E'.Table e) (θ : Perm (C ⊕ C'))
    {C'' : Type} (f : C'' ↪ C ⊕ C') {φ : D.complex ⟶ E.complex} {A M B N : ℕ} {a : R}
    (h : Carries φ (T.resolution A) (T.colour M) (U.resolution B) (U.colour N) a)
    (hA : A >>> d.fst.length = B >>> d'.fst.length)
    (hM : M >>> d.next.length = N >>> d'.next.length)
    (hs : (Diagram.close f (.reglue θ (D.tensor E'))).IsState ((T.tensor V).resolution A)
      ((T.tensor V).colour M)) :
    Carries (D := .close f (.reglue θ (D.tensor E'))) (E := .close f (.reglue θ (E.tensor E')))
      ((Cx.map (FoamCat.reindex f)).map ((Cx.map (FoamCat.reglue θ)).map
        (FoamCat.tensor.tensorMap φ (CategoryTheory.CategoryStruct.id E'.complex))))
      ((T.tensor V).resolution A) ((T.tensor V).colour M)
      ((U.tensor V).resolution B) ((U.tensor V).colour N) a := by
  rw [T.resolution_tensor V, T.colour_tensor V] at hs ⊢
  rw [U.resolution_tensor V, U.colour_tensor V, ← hA, ← hM]
  refine Carries.close _ (Carries.reglue _ (h.tensor E' ?_)) hs
  exact (Web.tensor_adm.mp ((Web.reglue_adm _).mp ((Web.reindex_adm _).mp hs).1)).2

end Table
end Diagram
end ExoticS4.Gl2.Tangle
