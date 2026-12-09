module

public import ExoticS4.Lib.Annular.CocenterFlip
public import ExoticS4.Lib.Annular.OuterMarkCount

/-!
# Outer-mark bound for the weight-two matching cocenter

X 4447–4464 takes cyclic classes of the actual reduced arc algebra. The
argument works for any linear map which identifies the two orders
of the degree-one saddles. In particular, extra cyclic relations can
only decrease the bound.
-/

@[expose] public noncomputable section

open CategoryTheory Equiv

namespace ExoticS4.Gl2.Annular

variable {R k M : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  [AddCommGroup M] [Module k M] {P : Pigments R} (hT : Transcendental k P.teeVal)
  {m : ℕ} (r : Matching m)

/-- The reduced diagonal quantum-two space has precisely the single-sheet dots
as spanning vectors, at every matching (X 4447–4449). -/
theorem homDeg_two (a : Arc P k (Matching.Evens m)) :
    Arc₀.homDeg hT a a 2 = Submodule.span k (Set.range (Arc₀.dot₀ a)) := by
  classical
  have single (p : Matching.Evens m) : Arc₀.dot₀ a p =
      Arc₀.dotted₀ hT a a {Quotient.mk _ p} := by
    simpa only [dotted_empty_id, Category.id_comp, Finset.notMem_empty, ite_false,
      Finset.insert_empty] using Arc₀.dotted₀_comp_dot₀ hT a a ∅ p
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨⟨s, hs⟩, rfl⟩
    have hc : s.card = 1 := by simpa [Arc₀.degree, Arc₀.circles_self] using hs
    obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hc
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective c
    exact Submodule.subset_span ⟨p, single p⟩
  · rintro _ ⟨p, rfl⟩
    exact Submodule.subset_span ⟨⟨{Quotient.mk _ p}, by simp [Arc₀.degree, Arc₀.circles_self]⟩,
      (single p).symm⟩

variable (read : (a : Matching m) →
    ((Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a) ⟶
     (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a)) →ₗ[k] M)

/-- The weight-two part obtained from unbarred matching endomorphisms. -/
def markedImage : Submodule k M :=
  ⨆ a : Matching m, (Arc₀.homDeg hT (Matching.toArc P k r a) (Matching.toArc P k r a) 2).map
    (read a)

/-- The balance equation on the two actual degree-one generators. Only the
parent flips are needed in the cocenter (X 4454–4457). -/
def RestorativeBalance : Prop :=
  ∀ (a : Matching m) (p : Matching.ParentPair a),
    let A := Matching.toArc P k r a
    let B := Matching.toArc P k r p.flip
    read a (Arc₀.dotted₀ hT A B ∅ ≫ Arc₀.dotted₀ hT B A ∅) =
      read p.flip (Arc₀.dotted₀ hT B A ∅ ≫ Arc₀.dotted₀ hT A B ∅)

/-- The sheet at the even end of an oriented arc. -/
def sheetClass (a : Matching m) (i : Fin (2 * m)) : M :=
  read a (Arc₀.dot₀ (Matching.toArc P k r a) (a.evenFoot i))

/-- Evaluate the class with the alternating left-endpoint convention (X 4455–4457). -/
def orientedClass (a : Matching m) (i : Fin (2 * m)) : M :=
  if Even i.val then sheetClass r read a i else -sheetClass r read a i

private theorem neck (balance : RestorativeBalance hT r read) (a : Matching m)
    (p : Matching.ParentPair a) :
    sheetClass r read a p.inner =
      -sheetClass r read a p.outer + sheetClass r read p.flip p.outer +
        sheetClass r read p.flip (a.σ p.inner) := by
  let A := Matching.toArc P k r a
  let B := Matching.toArc P k r p.flip
  have h : B.perm⁻¹ * A.perm = swap (a.evenFoot p.outer) (a.evenFoot p.inner) :=
    (Matching.toArc_perm a p.flip P k r).trans p.evenPerm_flip
  have h' : A.perm⁻¹ * B.perm = swap (a.evenFoot p.outer) (a.evenFoot p.inner) := by
    simpa using congrArg Inv.inv h
  have e := balance a p
  change read a (Arc₀.dotted₀ hT A B ∅ ≫ _) = read p.flip (Arc₀.dotted₀ hT B A ∅ ≫ _) at e
  rw [Arc₀.opposite_saddles hT p.evenFoot_ne h, Arc₀.opposite_saddles hT p.evenFoot_ne h',
    map_add, map_add] at e
  unfold sheetClass
  rcases p.flip_evenFeet with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
  all_goals
    apply add_left_cancel (a := read a (Arc₀.dot₀ A (a.evenFoot p.outer)))
    convert e using 1
    dsimp only [A, B]
    abel

/-- With the alternating orientation, the two marks before surgery equal the
two after surgery with the signs displayed here (X 4454–4457). -/
theorem oriented_neck (balance : RestorativeBalance hT r read) (a : Matching m)
    (p : Matching.ParentPair a) :
    orientedClass r read a p.inner = orientedClass r read a p.outer -
      orientedClass r read p.flip p.outer - orientedClass r read p.flip (a.σ p.inner) := by
  have he := p.flip.even_apply_iff p.outer
  rw [p.lefts.1] at he
  have hi := a.even_apply_iff p.inner
  unfold orientedClass
  by_cases h : Even p.outer.val
  · have hn := he.not.mpr (not_not.mpr h)
    simp only [ite_eq_right hn, ite_eq_left h, ite_eq_left (hi.mpr hn), neck hT r read balance a p]
    abel
  · have hy := he.mpr h
    have hn := hi.not.mpr (not_not.mpr hy)
    simp only [ite_eq_right h, ite_eq_left hy, ite_eq_right hn, neck hT r read balance a p]
    abel

/-- The image of *all* weight-two diagonal words is spanned by the signed outer
marks. The odd left endpoints are negated in both the original and flipped
matching. No choice of signs changes the span (X 4454–4459). -/
theorem markedImage_le_outer (balance : RestorativeBalance hT r read) :
    markedImage hT r read ≤ Submodule.span k
      (Set.range fun x : Matching.OuterMark m => orientedClass r read x.val.1 x.val.2) := by
  let S := Submodule.span k
    (Set.range fun x : Matching.OuterMark m => orientedClass r read x.val.1 x.val.2)
  have outer : Submodule.span k (Set.range fun x : Matching.OuterMark m =>
      sheetClass r read x.val.1 x.val.2) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    have hx : orientedClass r read x.val.1 x.val.2 ∈ S := Submodule.subset_span ⟨x, rfl⟩
    unfold orientedClass at hx
    split_ifs at hx with h
    · exact hx
    · exact (Submodule.neg_mem_iff _).mp hx
  have allMarks (a : Matching m) (i : Fin (2 * m)) (hi : i < a.σ i) :
      sheetClass r read a i ∈ S :=
    outer (Matching.span_outer_of_neck (sheetClass r read) (fun b p =>
      ⟨-1, 1, 1, by simpa using neck hT r read balance b p⟩) a i hi)
  refine iSup_le fun a => Submodule.map_le_iff_le_comap.mpr ?_
  rw [homDeg_two]
  apply Submodule.span_le.mpr
  rintro _ ⟨p, rfl⟩
  change read a (Arc₀.dot₀ _ p) ∈ S
  rcases lt_or_gt_of_ne (a.noFix p.val) with h | h
  · have hn := (a.even_apply_iff p.val).not.mpr (not_not.mpr p.property)
    simpa only [sheetClass, Matching.evenFoot, dite_eq_right hn, a.invol] using
      allMarks a (a.σ p.val) (by simpa only [a.invol] using h)
  · simpa only [sheetClass, Matching.evenFoot, dite_eq_left p.property] using allMarks a p.val h

/-- The two-ray ballot number bounds the weight-two cocenter in every arity,
including the empty matching (X 4454–4464). -/
theorem finrank_markedImage_le (balance : RestorativeBalance hT r read) :
    Module.finrank k (markedImage hT r read) ≤ TauCeti.halfCount (2 * m) 2 := by
  let := Fintype.ofFinite (Matching.OuterMark m)
  let v := fun x : Matching.OuterMark m => orientedClass r read x.val.1 x.val.2
  have : Module.Finite k (Submodule.span k (Set.range v)) :=
    Module.Finite.span_of_finite k (Set.finite_range _)
  exact (Submodule.finrank_mono (markedImage_le_outer hT r read balance)).trans
    ((finrank_range_le_card v).trans (by
      simpa only [Nat.card_eq_fintype_card] using Matching.card_outerMark_le m))

end ExoticS4.Gl2.Annular
