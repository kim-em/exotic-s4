/- Closing one strand of a stack of diagrams (MWW (3.1), lines 493–534). -/
module

public import ExoticS4.Lib.Gl2.Tangle.DiagramReorder
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.NestedSign

/-!
# Closing one strand of a stack

If the lower diagram of a stack is parallel to a strand at one cut, closing that cut closes the
upper diagram there, with one more arc on the closed strand. This is a change of cuts, so the two
complexes are isomorphic. In the sweep it turns the first external crossing into a curl, the
diagram of the RI moves (MWW (3.1), lines 493–534).
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv Diagram Vertical

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} {C : Type}

/-- A stack whose lower diagram is parallel to the strand at the cut `inr ()`, with that cut
closed. -/
def traceStack (s : C ⊕ Unit → Bool) (A : Diagram P k (C ⊕ Unit)) (W : Diagram P k C) :
    Diagram P k C :=
  .close .inl (stack s A (W.tensor strandsDiagram))

/-- The upper diagram closed at the cut `inr ()`, above the lower diagram. -/
def closedStack (s : C ⊕ Unit → Bool) (A : Diagram P k (C ⊕ Unit)) (W : Diagram P k C) :
    Diagram P k C :=
  stack (s ∘ Sum.inl) (.close .inl A) W

variable (s : C ⊕ Unit → Bool) (A : Diagram P k (C ⊕ Unit)) (W : Diagram P k C)

/-- The arc of the upper diagram at the closed cut. -/
def traceArc : A.smoothing.E := A.smoothing.web.out (.inr ())

/-- The first smoothing of the stack, before the cut is closed. -/
abbrev openWeb : Web (C ⊕ Unit) (A.smoothing.E ⊕ (W.smoothing.E ⊕ Unit)) :=
  Vertical.web s A.smoothing.web (W.smoothing.web.tensor (strandsWeb Unit))

/-- The first smoothing of the closed stack. -/
abbrev closedWeb : Web C (A.smoothing.E ⊕ W.smoothing.E) :=
  Vertical.web (s ∘ Sum.inl) (A.smoothing.web.reindex .inl) W.smoothing.web

/-- The arc at the closed cut, in the closed stack. -/
abbrev tracePoint : A.smoothing.E ⊕ W.smoothing.E := .inl (traceArc A)

/-- The first smoothing of the closed stack, with one more arc before the arc at the closed cut. -/
abbrev subdividedWeb : Web C (Option (A.smoothing.E ⊕ W.smoothing.E)) :=
  (closedWeb s A W).subdivide (tracePoint A W)

/-- The swap of the new arc and the old name of the arc at the closed cut. -/
abbrev traceSwap : Perm (Option (A.smoothing.E ⊕ W.smoothing.E)) :=
  swap none (some (tracePoint A W))

/-- The arcs: the strand beside the lower diagram becomes the arc at the closed cut, whose old
name becomes the new arc. -/
def traceArcs : A.smoothing.E ⊕ (W.smoothing.E ⊕ Unit) ≃ Option (A.smoothing.E ⊕ W.smoothing.E) :=
  ((sumAssoc A.smoothing.E W.smoothing.E Unit).symm.trans
    ((optionEquivSumPUnit (A.smoothing.E ⊕ W.smoothing.E)).symm)).trans (traceSwap A W)

theorem traceArcs_inl (x : A.smoothing.E) :
    traceArcs A W (.inl x) = traceSwap A W (some (.inl x)) := rfl

theorem traceArcs_lower (w : W.smoothing.E) :
    traceArcs A W (.inr (.inl w)) = traceSwap A W (some (.inr w)) := rfl

theorem traceArcs_strand : traceArcs A W (.inr (.inr ())) = some (tracePoint A W) := by
  change traceSwap A W none = _
  exact swap_apply_left _ _

theorem traceSwap_some {r : A.smoothing.E ⊕ W.smoothing.E} (h : r ≠ tracePoint A W) :
    traceSwap A W (some r) = some r :=
  swap_apply_of_ne_of_ne (Option.some_ne_none _) fun e => h (Option.some_injective _ e)

theorem traceSwap_point : traceSwap A W (some (tracePoint A W)) = none := swap_apply_right _ _

theorem subdividedWeb_next (x : A.smoothing.E ⊕ W.smoothing.E) :
    (subdividedWeb s A W).next (some x) = traceSwap A W (some ((closedWeb s A W).next x)) := by
  change (swap (some (tracePoint A W)) none) (some _) = _
  rw [swap_comm]

theorem subdividedWeb_next_none : (subdividedWeb s A W).next none = some (tracePoint A W) :=
  swap_apply_right (some (tracePoint A W)) none

theorem traceArc_ne (c : C) : A.smoothing.web.out (.inl c) ≠ traceArc A := fun e =>
  Sum.inl_ne_inr (A.smoothing.web.out.injective e)

theorem traceArc_notMem : traceArc A ∉ Set.range (A.smoothing.web.reindex .inl).out := by
  rintro ⟨c, e⟩
  exact traceArc_ne A c e

/-- The arcs of the stack with the closed cut and of the subdivided closed stack have the same
successors. -/
theorem traceArcs_next (x : A.smoothing.E ⊕ (W.smoothing.E ⊕ Unit)) :
    (subdividedWeb s A W).next (traceArcs A W x) = traceArcs A W ((openWeb s A W).next x) := by
  let a := A.smoothing.web
  let b := W.smoothing.web
  let v := b.tensor (strandsWeb Unit)
  rcases x with y | (w | u)
  · by_cases hy : ∃ c, a.out c = y
    · obtain ⟨c | u, rfl⟩ := hy
      · have h₁ : (closedWeb s A W).next (Sum.inl (a.out (Sum.inl c))) =
            Sum.inr (b.next (b.out c)) :=
          Vertical.web_next_upper (s ∘ Sum.inl) (a.reindex .inl) b c
        have h₂ : (openWeb s A W).next (Sum.inl (a.out (Sum.inl c))) =
            Sum.inr (Sum.inl (b.next (b.out c))) := Vertical.web_next_upper s a v (.inl c)
        rw [traceArcs_inl, traceSwap_some A W (by simpa using traceArc_ne A c),
          subdividedWeb_next, h₁, h₂]
        rfl
      · obtain rfl : u = () := rfl
        have h₂ : (openWeb s A W).next (Sum.inl (a.out (Sum.inr ()))) =
            Sum.inr (Sum.inr ()) := Vertical.web_next_upper s a v (.inr ())
        rw [traceArcs_inl]
        change (subdividedWeb s A W).next (traceSwap A W (some (tracePoint A W))) = _
        rw [traceSwap_point, subdividedWeb_next_none, h₂]
        exact (traceArcs_strand A W).symm
    · push Not at hy
      have hne : Sum.inl y ≠ tracePoint A W := fun e => hy (.inr ()) (Sum.inl_injective e).symm
      have h₁ : (closedWeb s A W).next (Sum.inl y) = Sum.inl (a.next y) :=
        Vertical.web_next_inl (s ∘ Sum.inl) (a.reindex .inl) b y (by
          rintro ⟨c, e⟩
          exact hy (.inl c) e)
      have h₂ : (openWeb s A W).next (Sum.inl y) = Sum.inl (a.next y) :=
        Vertical.web_next_inl s a v y (by
          rintro ⟨c, e⟩
          exact hy c e)
      rw [traceArcs_inl, traceSwap_some A W hne, subdividedWeb_next, h₁, h₂]
      rfl
  · rw [traceArcs_lower, traceSwap_some A W (by simp)]
    by_cases hw : ∃ c, b.out c = w
    · obtain ⟨c, rfl⟩ := hw
      have h₁ : (closedWeb s A W).next (Sum.inr (b.out c)) = Sum.inl (a.next (a.out (.inl c))) :=
        Vertical.web_next_lower (s ∘ Sum.inl) (a.reindex .inl) b c
      have h₂ : (openWeb s A W).next (Sum.inr (Sum.inl (b.out c))) =
          Sum.inl (a.next (a.out (.inl c))) := Vertical.web_next_lower s a v (.inl c)
      rw [subdividedWeb_next, h₁, h₂]
      rfl
    · push Not at hw
      have h₁ : (closedWeb s A W).next (Sum.inr w) = Sum.inr (b.next w) :=
        Vertical.web_next_inr (s ∘ Sum.inl) (a.reindex .inl) b w (by
          rintro ⟨c, e⟩
          exact hw c e)
      have h₂ : (openWeb s A W).next (Sum.inr (Sum.inl w)) = Sum.inr (Sum.inl (b.next w)) :=
        Vertical.web_next_inr s a v (.inl w) (by
          rintro ⟨c | c, e⟩
          · exact hw c (Sum.inl_injective e)
          · cases e)
      rw [subdividedWeb_next, h₁, h₂]
      rfl
  · obtain rfl : u = () := rfl
    have h₁ : (closedWeb s A W).next (tracePoint A W) = Sum.inl (a.next (traceArc A)) :=
      Vertical.web_next_inl (s ∘ Sum.inl) (a.reindex .inl) b _ (traceArc_notMem A)
    have h₂ : (openWeb s A W).next (Sum.inr (Sum.inr ())) = Sum.inl (a.next (traceArc A)) :=
      Vertical.web_next_lower s a v (.inr ())
    rw [traceArcs_strand, subdividedWeb_next, h₁, h₂]
    rfl

theorem traceArcs_out (c : C) :
    some ((closedWeb s A W).out c) = traceArcs A W ((openWeb s A W).out (.inl c)) := by
  by_cases h : s (.inl c) = true
  · have h₁ : (closedWeb s A W).out c = Sum.inl (A.smoothing.web.out (.inl c)) :=
      Vertical.web_out_top (s ∘ Sum.inl) _ W.smoothing.web h
    have h₂ : (openWeb s A W).out (.inl c) = Sum.inl (A.smoothing.web.out (.inl c)) :=
      Vertical.web_out_top s _ _ h
    rw [h₁, h₂, traceArcs_inl, traceSwap_some A W (by simpa using traceArc_ne A c)]
  · have h₁ : (closedWeb s A W).out c = Sum.inr (W.smoothing.web.out c) :=
      Vertical.web_out_bottom (s ∘ Sum.inl) _ W.smoothing.web h
    have h₂ : (openWeb s A W).out (.inl c) = Sum.inr (Sum.inl (W.smoothing.web.out c)) :=
      Vertical.web_out_bottom s _ _ h
    rw [h₁, h₂, traceArcs_lower, traceSwap_some A W (by simp)]

/-- The arcs of the stack, as arcs of the stack with the closed cut. -/
def traceInclusion : A.smoothing.E ⊕ W.smoothing.E → A.smoothing.E ⊕ (W.smoothing.E ⊕ Unit) :=
  Sum.map id Sum.inl

/-- The tails of the arcs move as the arcs of `traceArcs`. -/
theorem recutTail_eq (x : A.smoothing.E ⊕ W.smoothing.E) :
    Web.recutTail (tracePoint A W) x = traceArcs A W (traceInclusion A W x) := by
  change swap (some (tracePoint A W)) none (some x) = _
  rw [swap_comm]
  rcases x with x | x <;> rfl

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Closing the cut of a strand beside the lower diagram of a stack is a change of cuts. -/
def traceReordering : (traceStack s A W).Reordering (closedStack s A W) where
  left := .refl _
  right := (FoamCat.Refinement.refl _).insert (tracePoint A W)
  arc := traceArcs A W
  smoothing := (relabel_eq_iff _).mpr ⟨traceArcs_next s A W, traceArcs_out s A W,
    show A.smoothing.shift + (W.smoothing.shift + 0) = A.smoothing.shift + W.smoothing.shift by
      rw [add_zero]⟩
  crossing := (sumCongr (Equiv.refl A.Crossing) (sumEmpty W.Crossing Empty) :
    A.Crossing ⊕ (W.Crossing ⊕ Empty) ≃ A.Crossing ⊕ W.Crossing)
  pair := by
    rintro (c | c | c)
    · exact congrArg₂ (fun x y => s(x, y)) (recutTail_eq A W _) (recutTail_eq A W _)
    · exact congrArg₂ (fun x y => s(x, y)) (recutTail_eq A W _) (recutTail_eq A W _)
    · exact c.elim
  base := by
    rintro (c | c | c)
    · rfl
    · rfl
    · exact c.elim

end ExoticS4.Gl2.Tangle.SweepAround
