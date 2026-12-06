/- Alternating the blue endpoint word (F l.1257–1262, 1346–1350). -/
module

public import ExoticS4.Lib.Gl2.Tangle.OutsideBraidWord
public import ExoticS4.Lib.Movie.FramedDiagram
public import Mathlib.GroupTheory.Perm.Sign

/-!
# The endpoint permutation of a blue braid word

The blue labels are carried by the underlying transpositions in temporal
order. A balanced cyclic boundary admits a word that puts the incoming blue
ends in the even slots and the outgoing ends in the odd slots. The prefix
permutation also determines which oriented RII comparison is required at each
adjacent inverse pair.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.BraidLetter

open Equiv

variable {n : ℕ}

/-- The endpoints of the crossing are exchanged for either crossing sign. -/
def endpointPermutation (w : List (BraidLetter (Fin n))) : Perm (Fin (n + 1)) :=
  (w.reverse.map (fun a => swap a.1.castSucc a.1.succ)).prod

/-- Read the endpoints through the first word and then the second. -/
theorem endpointPermutation_append (u v : List (BraidLetter (Fin n))) :
    endpointPermutation (u ++ v) = endpointPermutation v * endpointPermutation u := by
  simp only [endpointPermutation, List.reverse_append, List.map_append, List.prod_append]

/-- The inverse braid word returns each endpoint through the reverse sequence
of transpositions (F l.1346–1350). -/
theorem endpointPermutation_inverseWord (w : List (BraidLetter (Fin n))) :
    endpointPermutation (inverseWord w) = (endpointPermutation w)⁻¹ := by
  simp only [endpointPermutation, inverseWord, inverse, List.prod_inv_reverse,
    ← List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def, swap_inv]

/-- Blue orientation at a slot after reading a braid prefix. -/
def orientationAfter (blueIn : Fin (n + 1) → Bool) (w : List (BraidLetter (Fin n)))
    (j : Fin (n + 1)) : Bool :=
  blueIn ((endpointPermutation w).symm j)

/-- After cancellation of the doubled word each endpoint has its original
orientation (F l.1346–1350). -/
theorem orientationAfter_double (blueIn : Fin (n + 1) → Bool) (w : List (BraidLetter (Fin n))) :
    orientationAfter blueIn (w ++ inverseWord w) = blueIn := by
  funext j
  change blueIn ((endpointPermutation (w ++ inverseWord w)).symm j) = blueIn j
  rw [endpointPermutation_append, endpointPermutation_inverseWord, inv_mul_cancel]
  rfl

/-- The two sheets require the parallel RII clip exactly when their transported
blue orientations agree (F l.1346–1350). -/
def parallelAt (blueIn : Fin (n + 1) → Bool) (w : List (BraidLetter (Fin n)))
    (i : Fin n) : Bool :=
  orientationAfter blueIn w i.castSucc == orientationAfter blueIn w i.succ

/-- Swapping the two sheets exchanges their orientations and preserves the
RII type. This covers both orders of the signed inverse pair. -/
theorem parallelAt_crossing (blueIn : Fin (n + 1) → Bool) (w : List (BraidLetter (Fin n)))
    (a : BraidLetter (Fin n)) : parallelAt blueIn (w ++ [a]) a.1 = parallelAt blueIn w a.1 := by
  rw [parallelAt, orientationAfter, orientationAfter, endpointPermutation_append]
  change (blueIn ((endpointPermutation w).symm ((swap a.1.castSucc a.1.succ).symm a.1.castSucc)) ==
      blueIn ((endpointPermutation w).symm ((swap a.1.castSucc a.1.succ).symm a.1.succ))) =
    parallelAt blueIn w a.1
  rw [symm_swap, swap_apply_left, swap_apply_right, Bool.beq_comm]
  rfl

/-- Every endpoint permutation has a word of adjacent crossings. The chosen
lift may use positive crossings throughout (F l.1257–1262). -/
theorem exists_endpointWord (e : Perm (Fin (n + 1))) :
    ∃ w : List (BraidLetter (Fin n)), endpointPermutation w = e := by
  have h : e ∈ Submonoid.closure (Set.range (fun i : Fin n => swap i.castSucc i.succ)) :=
    (Perm.mclosure_swap_castSucc_succ n).symm ▸ Submonoid.mem_top e
  obtain ⟨p, hp, rfl⟩ := Submonoid.exists_list_of_mem_closure h
  obtain ⟨u, rfl⟩ : p ∈ Set.range (List.map (fun i : Fin n => swap i.castSucc i.succ)) := by
    rw [Set.range_list_map]
    exact hp
  exact ⟨u.reverse.map (fun i => (i, true)), by simp [endpointPermutation, List.map_reverse,
    List.map_map, Function.comp_def]⟩

end ExoticS4.Gl2.Tangle.BraidLetter

namespace ExoticS4.Movie.DiagramBoundary

open Equiv Gl2.Tangle

/-- Interleave the two lists of slots, giving even positions to the first list. -/
def interleaveSlots (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) where
  toFun := Sum.elim (fun i => ⟨2 * i.val, by omega⟩) (fun i => ⟨2 * i.val + 1, by omega⟩)
  invFun j := if j.val % 2 = 0 then .inl ⟨j.val / 2, by omega⟩
    else .inr ⟨j.val / 2, by omega⟩
  left_inv := by
    rintro (i | i)
    · change (if (2 * i.val) % 2 = 0 then Sum.inl _ else Sum.inr _) = Sum.inl i
      rw [ite_eq_left (by omega)]
      exact congrArg Sum.inl (Fin.ext (by change (2 * i.val) / 2 = i.val; omega))
    · change (if (2 * i.val + 1) % 2 = 0 then Sum.inl _ else Sum.inr _) = Sum.inr i
      rw [ite_eq_right (by omega)]
      exact congrArg Sum.inr (Fin.ext (by change (2 * i.val + 1) / 2 = i.val; omega))
  right_inv := by
    intro j
    apply Fin.ext
    change (Sum.elim _ _ (if j.val % 2 = 0 then Sum.inl _ else Sum.inr _) : Fin (2 * n)).val = _
    split <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega

variable {C : Type} (B : DiagramBoundary C)

/-- The blue orientation transported to the linearized cyclic slots. -/
def incoming (i : Fin (2 * B.count)) : Prop := B.blueIn (B.order.symm i) = true

instance (i : Fin (2 * B.count)) : Decidable (B.incoming i) :=
  inferInstanceAs (Decidable (B.blueIn (B.order.symm i) = true))

/-- A balanced cyclic word can put every incoming end at an even position. -/
def alternatingPermutation : Perm (Fin (2 * B.count)) :=
  let hIn : Fintype.card {i // B.incoming i} = B.count :=
    (Fintype.card_subtype B.incoming).trans B.blue_balanced
  let hOut : Fintype.card {i // ¬B.incoming i} = B.count := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hIn]
    omega
  (Equiv.sumCompl B.incoming).symm.trans
    ((Equiv.sumCongr (Fintype.equivFinOfCardEq hIn) (Fintype.equivFinOfCardEq hOut)).trans
      (interleaveSlots B.count))

/-- At the transported endpoints the blue orientation alternates, with the
incoming ends in the even slots (F l.1257–1262). -/
theorem incoming_iff_even (i : Fin (2 * B.count)) :
    B.incoming i ↔ (B.alternatingPermutation i).val % 2 = 0 := by
  by_cases h : B.incoming i
  · simp only [alternatingPermutation, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos h,
      Equiv.sumCongr, interleaveSlots, Equiv.coe_fn_mk, Sum.elim_inl, Sum.map_inl]
    exact iff_of_true h (by omega)
  · simp only [alternatingPermutation, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg h,
      Equiv.sumCongr, interleaveSlots, Equiv.coe_fn_mk, Sum.elim_inr, Sum.map_inr]
    exact iff_of_false h (by omega)

/-- Pulling a crossingless matching back from the alternating word pairs an
incoming blue end with an outgoing blue end (F l.1257–1262). -/
theorem incoming_pullback_matching_iff (a : Matching B.count) (i : Fin (2 * B.count)) :
    B.incoming (B.alternatingPermutation.symm (a.σ (B.alternatingPermutation i))) ↔
      ¬ B.incoming i := by
  rw [B.incoming_iff_even, B.incoming_iff_even i, Equiv.apply_symm_apply,
    ← Nat.even_iff, ← Nat.even_iff]
  exact a.even_apply_iff _

/-- A finite word of crossings realizing the alternating endpoint bijection
for a nonempty balanced blue boundary (F l.1257–1262). -/
theorem exists_alternatingWord {n : ℕ} (hn : 2 * B.count = n + 1) :
    ∃ w : List (BraidLetter (Fin n)), ∀ i : Fin (2 * B.count),
      B.incoming i ↔ (BraidLetter.endpointPermutation w ((finCongr hn) i)).val % 2 = 0 := by
  obtain ⟨w, hw⟩ :=
    BraidLetter.exists_endpointWord ((finCongr hn).permCongr B.alternatingPermutation)
  refine ⟨w, fun i => ?_⟩
  rw [hw, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  exact B.incoming_iff_even i

end ExoticS4.Movie.DiagramBoundary
