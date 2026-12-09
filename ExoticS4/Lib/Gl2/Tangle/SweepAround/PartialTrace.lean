/- Closing a strand beside a diagram (MWW (3.1), lines 493–534). -/
module

public import ExoticS4.Lib.Gl2.Tangle.DiagramReorder
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.Beside

/-!
# Closing a strand beside a diagram

In the closure of a stack whose lower diagram lies beside one strand, that strand only joins the
two ends of the upper diagram at its cut. Closing the upper diagram there gives the same closed
diagram, with one more arc on the closed strand. This is a change of cuts, so the two complexes are
isomorphic. In the sweep it turns the first external crossing into a curl, the diagram of the RI
moves (MWW (3.1), lines 493–534).
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv Diagram Vertical

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} {C B : Type}

/-- The cuts other than the closed one. -/
def closedCuts (e : C ≃ B ⊕ Unit) : B ↪ C := Function.Embedding.inl.trans e.symm.toEmbedding

/-- The closure of a stack whose lower diagram lies beside the strand at `e.symm (inr ())`. -/
def traceStack (s : C → Bool) (e : C ≃ B ⊕ Unit) (A : Diagram P k C) (W : Diagram P k B) :
    Diagram P k Empty :=
  .close .ofIsEmpty (stack s A (beside e W))

/-- The closure of the upper diagram, closed at `e.symm (inr ())`, above the lower diagram. -/
def closedStack (s : C → Bool) (e : C ≃ B ⊕ Unit) (A : Diagram P k C) (W : Diagram P k B) :
    Diagram P k Empty :=
  .close .ofIsEmpty (stack (s ∘ e.symm ∘ Sum.inl) (.close (closedCuts e) A) W)

variable (s : C → Bool) (e : C ≃ B ⊕ Unit) (A : Diagram P k C) (W : Diagram P k B)

/-- The arc of the upper diagram at the closed cut. -/
def traceArc : A.smoothing.E := A.smoothing.web.out (e.symm (.inr ()))

/-- The strands beside the lower diagram. -/
abbrev besideWeb : Web C (W.smoothing.E ⊕ Unit) :=
  (W.smoothing.web.tensor (strandsWeb Unit)).reindex e.toEmbedding

/-- The first smoothing of the stack, before its cuts are closed. -/
abbrev openWeb : Web C (A.smoothing.E ⊕ (W.smoothing.E ⊕ Unit)) :=
  Vertical.web s A.smoothing.web (besideWeb e W)

/-- The first smoothing of the closed stack, before its cuts are closed. -/
abbrev closedWeb : Web B (A.smoothing.E ⊕ W.smoothing.E) :=
  Vertical.web (s ∘ e.symm ∘ Sum.inl) (A.smoothing.web.reindex (closedCuts e)) W.smoothing.web

/-- The arc at the closed cut, in the closed stack. -/
abbrev tracePoint : A.smoothing.E ⊕ W.smoothing.E := .inl (traceArc e A)

/-- The first smoothing of the closed stack, with one more arc before the arc at the closed cut. -/
abbrev subdividedWeb : Web B (Option (A.smoothing.E ⊕ W.smoothing.E)) :=
  (closedWeb s e A W).subdivide (tracePoint e A W)

/-- The swap of the new arc and the old name of the arc at the closed cut. -/
abbrev traceSwap : Perm (Option (A.smoothing.E ⊕ W.smoothing.E)) :=
  swap none (some (tracePoint e A W))

/-- The arcs: the strand beside the lower diagram becomes the arc at the closed cut, whose old
name becomes the new arc. -/
def traceArcs :
    A.smoothing.E ⊕ (W.smoothing.E ⊕ Unit) ≃ Option (A.smoothing.E ⊕ W.smoothing.E) :=
  ((sumAssoc A.smoothing.E W.smoothing.E Unit).symm.trans
    ((optionEquivSumPUnit (A.smoothing.E ⊕ W.smoothing.E)).symm)).trans (traceSwap e A W)

theorem traceArcs_inl (x : A.smoothing.E) :
    traceArcs e A W (.inl x) = traceSwap e A W (some (.inl x)) := rfl

theorem traceArcs_lower (w : W.smoothing.E) :
    traceArcs e A W (.inr (.inl w)) = traceSwap e A W (some (.inr w)) := rfl

theorem traceArcs_strand : traceArcs e A W (.inr (.inr ())) = some (tracePoint e A W) := by
  change traceSwap e A W none = _
  exact swap_apply_left _ _

theorem traceSwap_some {r : A.smoothing.E ⊕ W.smoothing.E} (h : r ≠ tracePoint e A W) :
    traceSwap e A W (some r) = some r :=
  swap_apply_of_ne_of_ne (Option.some_ne_none _) fun h' => h (Option.some_injective _ h')

theorem traceSwap_point : traceSwap e A W (some (tracePoint e A W)) = none :=
  swap_apply_right _ _

theorem subdividedWeb_next (x : A.smoothing.E ⊕ W.smoothing.E) :
    (subdividedWeb s e A W).next (some x) =
      traceSwap e A W (some ((closedWeb s e A W).next x)) := by
  change (swap (some (tracePoint e A W)) none) (some _) = _
  rw [swap_comm]

theorem subdividedWeb_next_none :
    (subdividedWeb s e A W).next none = some (tracePoint e A W) :=
  swap_apply_right (some (tracePoint e A W)) none

theorem traceArc_ne (b : B) : A.smoothing.web.out (e.symm (.inl b)) ≠ traceArc e A := fun h =>
  Sum.inl_ne_inr (e.symm.injective (A.smoothing.web.out.injective h))

theorem traceArc_notMem :
    traceArc e A ∉ Set.range (A.smoothing.web.reindex (closedCuts e)).out := by
  rintro ⟨b, h⟩
  exact traceArc_ne e A b h

theorem besideWeb_out_inl (b : B) :
    (besideWeb e W).out (e.symm (.inl b)) = .inl (W.smoothing.web.out b) := by
  change (W.smoothing.web.tensor (strandsWeb Unit)).out (e (e.symm (.inl b))) = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem besideWeb_out_inr : (besideWeb e W).out (e.symm (.inr ())) = .inr () := by
  change (W.smoothing.web.tensor (strandsWeb Unit)).out (e (e.symm (.inr ()))) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- The arcs of the stack and of the subdivided closed stack have the same successors. -/
theorem traceArcs_next (x : A.smoothing.E ⊕ (W.smoothing.E ⊕ Unit)) :
    (subdividedWeb s e A W).next (traceArcs e A W x) =
      traceArcs e A W ((openWeb s e A W).next x) := by
  let a := A.smoothing.web
  let b := W.smoothing.web
  let v := besideWeb e W
  rcases x with y | (w | u)
  · by_cases hy : ∃ c, a.out c = y
    · obtain ⟨c, rfl⟩ := hy
      rw [← e.symm_apply_apply c]
      rcases e c with d | u
      · have h₁ : (closedWeb s e A W).next (Sum.inl (a.out (e.symm (.inl d)))) =
            Sum.inr (b.next (b.out d)) :=
          Vertical.web_next_upper (s ∘ e.symm ∘ Sum.inl) (a.reindex (closedCuts e)) b d
        have h₂ : (openWeb s e A W).next (Sum.inl (a.out (e.symm (.inl d)))) =
            Sum.inr (Sum.inl (b.next (b.out d))) := by
          refine (Vertical.web_next_upper s a v (e.symm (.inl d))).trans ?_
          rw [besideWeb_out_inl]
          rfl
        rw [traceArcs_inl, traceSwap_some e A W (by simpa using traceArc_ne e A d),
          subdividedWeb_next, h₁, h₂]
        rfl
      · obtain rfl : u = () := rfl
        have h₂ : (openWeb s e A W).next (Sum.inl (a.out (e.symm (.inr ())))) =
            Sum.inr (Sum.inr ()) := by
          refine (Vertical.web_next_upper s a v (e.symm (.inr ()))).trans ?_
          rw [besideWeb_out_inr]
          rfl
        rw [traceArcs_inl]
        change (subdividedWeb s e A W).next (traceSwap e A W (some (tracePoint e A W))) = _
        rw [traceSwap_point, subdividedWeb_next_none, h₂]
        exact (traceArcs_strand e A W).symm
    · push Not at hy
      have hne : Sum.inl y ≠ tracePoint e A W := fun h =>
        hy (e.symm (.inr ())) (Sum.inl_injective h).symm
      have h₁ : (closedWeb s e A W).next (Sum.inl y) = Sum.inl (a.next y) :=
        Vertical.web_next_inl (s ∘ e.symm ∘ Sum.inl) (a.reindex (closedCuts e)) b y (by
          rintro ⟨c, h⟩
          exact hy _ h)
      have h₂ : (openWeb s e A W).next (Sum.inl y) = Sum.inl (a.next y) :=
        Vertical.web_next_inl s a v y (by
          rintro ⟨c, h⟩
          exact hy c h)
      rw [traceArcs_inl, traceSwap_some e A W hne, subdividedWeb_next, h₁, h₂]
      rfl
  · rw [traceArcs_lower, traceSwap_some e A W (by simp)]
    by_cases hw : ∃ d, b.out d = w
    · obtain ⟨d, rfl⟩ := hw
      have h₁ : (closedWeb s e A W).next (Sum.inr (b.out d)) =
          Sum.inl (a.next (a.out (e.symm (.inl d)))) :=
        Vertical.web_next_lower (s ∘ e.symm ∘ Sum.inl) (a.reindex (closedCuts e)) b d
      have h₂ : (openWeb s e A W).next (Sum.inr (Sum.inl (b.out d))) =
          Sum.inl (a.next (a.out (e.symm (.inl d)))) := by
        rw [← besideWeb_out_inl e W d]
        exact Vertical.web_next_lower s a v (e.symm (.inl d))
      rw [subdividedWeb_next, h₁, h₂]
      rfl
    · push Not at hw
      have h₁ : (closedWeb s e A W).next (Sum.inr w) = Sum.inr (b.next w) :=
        Vertical.web_next_inr (s ∘ e.symm ∘ Sum.inl) (a.reindex (closedCuts e)) b w (by
          rintro ⟨d, h⟩
          exact hw d h)
      have h₂ : (openWeb s e A W).next (Sum.inr (Sum.inl w)) = Sum.inr (Sum.inl (b.next w)) :=
        Vertical.web_next_inr s a v (.inl w) (by
          rintro ⟨c, h⟩
          rw [← e.symm_apply_apply c] at h
          rcases hc : e c with d | u
          · rw [hc, besideWeb_out_inl] at h
            exact hw d (Sum.inl_injective h)
          · rw [hc, besideWeb_out_inr] at h
            cases h)
      rw [subdividedWeb_next, h₁, h₂]
      rfl
  · obtain rfl : u = () := rfl
    have h₁ : (closedWeb s e A W).next (tracePoint e A W) = Sum.inl (a.next (traceArc e A)) :=
      Vertical.web_next_inl (s ∘ e.symm ∘ Sum.inl) (a.reindex (closedCuts e)) b _
        (traceArc_notMem e A)
    have h₂ : (openWeb s e A W).next (Sum.inr (Sum.inr ())) =
        Sum.inl (a.next (traceArc e A)) := by
      rw [← besideWeb_out_inr e W]
      exact Vertical.web_next_lower s a v (e.symm (.inr ()))
    rw [traceArcs_strand, subdividedWeb_next, h₁, h₂]
    rfl

/-- The arcs of the closed stack, as arcs of the stack. -/
def traceInclusion : A.smoothing.E ⊕ W.smoothing.E → A.smoothing.E ⊕ (W.smoothing.E ⊕ Unit) :=
  Sum.map id Sum.inl

/-- The tails of the arcs move as the arcs of `traceArcs`. -/
theorem recutTail_eq (x : A.smoothing.E ⊕ W.smoothing.E) :
    Web.recutTail (tracePoint e A W) x = traceArcs e A W (traceInclusion A W x) := by
  change swap (some (tracePoint e A W)) none (some x) = _
  rw [swap_comm]
  rcases x with x | x <;> rfl

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Closing the strand beside the lower diagram of a stack at the upper diagram is a change of
cuts. -/
def traceReordering : (traceStack s e A W).Reordering (closedStack s e A W) where
  left := .refl _
  right := (FoamCat.Refinement.refl _).insert (tracePoint e A W)
  arc := traceArcs e A W
  smoothing := (relabel_eq_iff _).mpr ⟨traceArcs_next s e A W, fun c => c.elim,
    show A.smoothing.shift + (W.smoothing.shift + 0) = A.smoothing.shift + W.smoothing.shift by
      rw [add_zero]⟩
  crossing := (sumCongr (Equiv.refl A.Crossing) (sumEmpty W.Crossing Empty) :
    A.Crossing ⊕ (W.Crossing ⊕ Empty) ≃ A.Crossing ⊕ W.Crossing)
  pair := by
    rintro (c | c | c)
    · exact congrArg₂ (fun x y => s(x, y)) (recutTail_eq e A W _) (recutTail_eq e A W _)
    · exact congrArg₂ (fun x y => s(x, y)) (recutTail_eq e A W _) (recutTail_eq e A W _)
    · exact c.elim
  base := by
    rintro (c | c | c)
    · rfl
    · rfl
    · exact c.elim

end ExoticS4.Gl2.Tangle.SweepAround
