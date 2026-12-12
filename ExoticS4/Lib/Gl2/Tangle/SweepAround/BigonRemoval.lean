/- The closure left by an RII move at the bottom of the sweep (MWW Theorem 3.3, lines 709–739). -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.BottomBigon

/-!
# The strands left by the bigon

Splicing the two parallel strands of an RII move into the strand `b` of a diagram `X` closes the
strand `b` of `X` and leaves a strand on its own beside it (`removalReordering`). This is the
diagram left by each RII removal at the bottom of the sweep, once the bigon has been made local by
`bigonReordering` (MWW Theorem 3.3, lines 709–739).
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv Diagram Vertical ReidemeisterDiagram

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} {B B' : Type} {F : Type}
  [DecidableEq F]

section Arcs

variable [DecidableEq B]

variable (e : B ≃ B' ⊕ Unit) (g : Bool) (V : Web B F)

/-- The arcs of the two strands spliced into `V`, as arcs of `V` beside a strand with one more
arc. -/
def removalMap : Bool ⊕ F → Option (F ⊕ Unit)
  | .inl t => if t = g then some (.inr ()) else some (.inl (V.out (closedStrand e)))
  | .inr x => if x = V.out (closedStrand e) then none else some (.inl x)

/-- The inverse of `removalMap`. -/
def removalInv : Option (F ⊕ Unit) → Bool ⊕ F
  | none => .inr (V.out (closedStrand e))
  | some (.inr ()) => .inl g
  | some (.inl x) => if x = V.out (closedStrand e) then .inl !g else .inr x

omit [DecidableEq B] in
theorem removalInv_removalMap (x : Bool ⊕ F) : removalInv e g V (removalMap e g V x) = x := by
  rcases x with t | x
  · by_cases ht : t = g
    · simp [removalMap, removalInv, ht]
    · cases t <;> cases g <;> simp_all [removalMap, removalInv]
  · by_cases hx : x = V.out (closedStrand e)
    · simp [removalMap, removalInv, hx]
    · simp [removalMap, removalInv, hx]

omit [DecidableEq B] in
theorem removalMap_removalInv (y : Option (F ⊕ Unit)) :
    removalMap e g V (removalInv e g V y) = y := by
  rcases y with _ | x | ⟨⟨⟩⟩
  · simp [removalMap, removalInv]
  · by_cases hx : x = V.out (closedStrand e)
    · simp [removalMap, removalInv, hx]
    · simp [removalMap, removalInv, hx]
  · simp [removalMap, removalInv]

/-- The arcs of the two strands spliced into `V`, as arcs of `V` beside a strand with one more
arc. -/
def removalEquiv : Bool ⊕ F ≃ Option (F ⊕ Unit) :=
  ⟨removalMap e g V, removalInv e g V, removalInv_removalMap e g V, removalMap_removalInv e g V⟩

/-- The web of two parallel strands. -/
abbrev strandsTable : Web Bool Bool := ⟨swap false true, .refl Bool⟩

/-- The first smoothing of the two strands spliced into `V`. -/
abbrev removedWeb : Web (Bool ⊕ B) (Bool ⊕ F) :=
  (strandsTable.tensor V).reglue (bigonGlue (closedStrand e) g)

/-- The first smoothing of `V` closed at the strand `b` beside a strand, with one more arc. -/
abbrev closedBeside : Web B (Option (F ⊕ Unit)) :=
  ((V.reindex (closedCuts e)).tensor (strandsWeb Unit)).reindex e.toEmbedding |>.subdivide
    (.inl (V.out (closedStrand e)))

end Arcs

section Lemmas

variable [DecidableEq B]

variable {e : B ≃ B' ⊕ Unit} {g : Bool} {V : Web B F}

omit [DecidableEq F] in
theorem removedWeb_next_cut (t : Bool) :
    (removedWeb e g V).next (.inl t) =
      if t = g then .inl t else .inr (V.next (V.out (closedStrand e))) := by
  have h := Web.reglue_next_out (strandsTable.tensor V) (bigonGlue (closedStrand e) g) (.inl t)
  refine h.trans ?_
  cases t <;> cases g <;> simp

omit [DecidableEq F] in
theorem removedWeb_next_strand :
    (removedWeb e g V).next (.inr (V.out (closedStrand e))) = .inl !g := by
  have h := Web.reglue_next_out (strandsTable.tensor V) (bigonGlue (closedStrand e) g)
    (.inr (closedStrand e))
  refine h.trans ?_
  cases g <;> simp

omit [DecidableEq F] in
theorem removedWeb_next_other {x : F} (hx : x ≠ V.out (closedStrand e)) :
    (removedWeb e g V).next (.inr x) = .inr (V.next x) := by
  by_cases hr : ∃ d, V.out d = x
  · obtain ⟨d, rfl⟩ := hr
    have hd : d ≠ closedStrand e := fun h => hx (h ▸ rfl)
    have h := Web.reglue_next_out (strandsTable.tensor V) (bigonGlue (closedStrand e) g) (.inr d)
    refine h.trans ?_
    rw [bigonGlue_other hd]
    rfl
  · rw [Web.reglue_next_of_notMem]
    · rfl
    · rintro ⟨(t | d), h⟩
      · cases h
      · exact hr ⟨d, Sum.inr_injective h⟩

omit [DecidableEq B] in
theorem closedBeside_next_none :
    (closedBeside e V).next none = some (.inl (V.out (closedStrand e))) :=
  subdivide_next_none _ _

omit [DecidableEq B] in
theorem closedBeside_next_some (y : F ⊕ Unit) :
    (closedBeside e V).next (some y) =
      if (y.elim (fun x => Sum.inl (V.next x)) fun _ => .inr ()) = .inl (V.out (closedStrand e))
      then none else some (y.elim (fun x => .inl (V.next x)) fun _ => .inr ()) := by
  rw [subdivide_next_some]
  rcases y with x | ⟨⟩ <;> rfl

theorem removalMap_next (x : Bool ⊕ F) :
    removalMap e g V ((removedWeb e g V).next x) =
      (closedBeside e V).next (removalMap e g V x) := by
  rcases x with t | x
  · rw [removedWeb_next_cut]
    by_cases ht : t = g
    · subst ht
      simp [removalMap, closedBeside_next_some]
    · simp only [ht, ite_false, removalMap, closedBeside_next_some, Sum.elim_inl, Sum.inl.injEq]
  · by_cases hx : x = V.out (closedStrand e)
    · subst hx
      rw [removedWeb_next_strand]
      cases g <;> simp [removalMap, closedBeside_next_none]
    · rw [removedWeb_next_other hx]
      simp [removalMap, hx, closedBeside_next_some]

omit [DecidableEq F] in
theorem bigonCuts_apply (b x : B) : bigonCuts b g x = if x = b then .inl g else .inr x := rfl

theorem removalMap_out (d : B) :
    removalMap e g V (((removedWeb e g V).reindex (bigonCuts (closedStrand e) g)).out d) =
      (closedBeside e V).out d := by
  rcases strand_cases (e := e) d with rfl | ⟨d, rfl⟩
  · simp [removalMap, bigonCuts_apply, subdivide_out, Web.reindex_out, apply_closedStrand,
      strandsWeb]
  · simp [removalMap, bigonCuts_apply, subdivide_out, Web.reindex_out, apply_openStrand, closedCuts]
    rfl

omit [DecidableEq B] in
theorem removalMap_tail (x : F) :
    removalMap e g V (.inr x) = Web.recutTail (Sum.inl (V.out (closedStrand e)) : F ⊕ Unit)
      (.inl x) := by
  by_cases hx : x = V.out (closedStrand e)
  · subst hx
    simp [removalMap, Web.recutTail]
  · simp [removalMap, Web.recutTail, swap_apply_of_ne_of_ne, hx]

end Lemmas

section Reordering

variable [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']

variable [CommRing k] [Algebra k R] [Invertible (2 : R)] (e : B ≃ B' ⊕ Unit) (g : Bool)
  (X : Diagram P k B)

/-- The two parallel strands of an RII move spliced into the strand `b` of `X` are `X`, closed at
`b`, beside a strand on its own. -/
def removalReordering :
    ((bigonContext (closedStrand e) g X).plug r2Strands).Reordering
      (beside e (.close (closedCuts e) X)) where
  left := .refl _
  right := (FoamCat.Refinement.refl _).insert (.inl (X.smoothing.web.out (closedStrand e)))
  arc := removalEquiv e g X.smoothing.web
  smoothing := (relabel_eq_iff _).mpr ⟨fun x => (removalMap_next x).symm,
    fun d => (removalMap_out d).symm, show 0 + X.smoothing.shift = X.smoothing.shift + 0 by
      rw [zero_add, add_zero]⟩
  crossing := (emptySum Empty X.Crossing).trans (sumEmpty X.Crossing Empty).symm
  pair := by
    rintro (c | c)
    · exact c.elim
    · exact congrArg₂ (fun x y => s(x, y)) (removalMap_tail (g := g) _).symm
        (removalMap_tail (g := g) _).symm
  base := by
    rintro (c | c)
    · exact c.elim
    · rfl

end Reordering

end ExoticS4.Gl2.Tangle.SweepAround
