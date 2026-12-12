/- Closing a strand beside matched diagrams (MWW (3.1), lines 493–534). -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.PartialTrace
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.ReorderMatch
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.UniformMatch

/-!
# Closing a strand beside matched diagrams

Closing the strand beside the lower diagram of a stack has the same entries in matched front and
back diagrams.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv Diagram Vertical
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C B : Type}

/-- A reordering which keeps the order of the crossings has sign one. -/
theorem Reordering.sign_eq_one_of_order {D E : Diagram P k C} (ρ : D.Reordering E)
    (h : ∀ x y, D.Before x y → ρ.order x y) (j : E.complex.X.ι) : ρ.sign j = 1 :=
  Finset.prod_eq_one fun x _ => Finset.prod_eq_one fun y _ =>
    ite_eq_right fun hxy => asymm (h x y hxy.1) hxy.2

variable (s : C → Bool) (e : C ≃ B ⊕ Unit) (A : Diagram P k C) (W : Diagram P k B)

/-- Closing the strand keeps the smoothing at every crossing. -/
theorem traceReordering_vertex (i : (traceStack s e A W).complex.X.ι) :
    (traceReordering s e A W).vertex i = (i.1, i.2.1) := by
  apply (closedStack s e A W).bits.injective
  funext c
  rcases c with c | c
  · exact ((traceReordering s e A W).bits_vertex i (.inl c)).trans rfl
  · exact ((traceReordering s e A W).bits_vertex i (.inr (.inl c))).trans rfl

/-- Closing the strand keeps the order of the crossings. -/
theorem traceReordering_sign (j : (closedStack s e A W).complex.X.ι) :
    (traceReordering s e A W).sign j = 1 := by
  refine Reordering.sign_eq_one_of_order (traceReordering s e A W) (fun x y h => ?_) j
  change Sum.Lex A.Before (Sum.Lex W.Before fun _ _ => False) x y at h
  rcases x with x | x | x <;> rcases y with y | y | y
  · cases h with | inl h => exact Sum.Lex.inl h
  · exact Sum.Lex.sep _ _
  · exact y.elim
  · cases h
  · cases h with | inr h => cases h with | inl h => exact Sum.Lex.inr h
  · exact y.elim
  · exact x.elim
  · exact x.elim
  · exact x.elim

section Match
variable {s e} {A A' : Diagram P k C}
  {W W' : Diagram P k B} (a : A.Match A') (w : W.Match W')

/-- The matched closures of stacks beside the strand. -/
def traceStackMatch : (traceStack s e A W).Match (traceStack s e A' W') :=
  (stackMatch s a (besideMatch e w)).close _

/-- The matched closures of the closed stacks. -/
def closedStackMatch : (closedStack s e A W).Match (closedStack s e A' W') :=
  (stackMatch _ (a.close (closedCuts e)) w).close _

private theorem map_swap {X Y : Type} [DecidableEq X] [DecidableEq Y] (f : X ≃ Y) (u v x : X) :
    f (swap u v x) = swap (f u) (f v) (f x) := by
  simp only [swap_apply_def, apply_ite f, f.injective.eq_iff]

variable {a w} {α : A.smoothing.E ≃ A'.smoothing.E} {β : W.smoothing.E ≃ W'.smoothing.E}

/-- Closing the strand has the same entries in matched front and back diagrams. -/
theorem traceReordering_sameEntries (ha : a.Uniform α) (hw : w.Uniform β)
    (hp : α (traceArc e A) = traceArc e A') :
    SameEntries (traceStackMatch (s := s) (e := e) a w) (closedStackMatch a w)
      (traceReordering s e A W).iso.hom.f (traceReordering s e A' W').iso.hom.f := by
  have hD : (traceStackMatch (s := s) (e := e) a w).Uniform
      (sumCongr α (sumCongr β (Equiv.refl _))) :=
    (uniform_stackMatch s ha ((hw.tensor (Match.uniform_refl _)).close _)).close _
  have hE : (closedStackMatch (s := s) (e := e) a w).Uniform (sumCongr α β) :=
    (uniform_stackMatch _ (ha.close _) hw).close _
  have hν : ∀ y, traceArcs e A' W' (sumCongr α (sumCongr β (Equiv.refl _)) y) =
      optionCongr (sumCongr α β) (traceArcs e A W y) := by
    intro y
    have hq : optionCongr (sumCongr α β) (some (tracePoint e A W)) = some (tracePoint e A' W') :=
      congrArg (fun z => some (Sum.inl z)) hp
    have hsw : ∀ z, optionCongr (sumCongr α β) (traceSwap e A W z) =
        traceSwap e A' W' (optionCongr (sumCongr α β) z) := fun z => by
      rw [map_swap, hq]
      rfl
    rcases y with x | x | u
    · exact (hsw (some (.inl x))).symm
    · exact (hsw (some (.inr x))).symm
    · obtain ⟨⟩ := u
      exact (traceArcs_strand e A' W').trans
        (hq.symm.trans (congrArg _ (traceArcs_strand e A W).symm))
  refine Reordering.sameEntries _ _ _ _ (fun i => ?_) (fun j => ?_)
    (optionCongr (sumCongr α β)) (fun i x => ?_) (fun j x => ?_)
  · rw [traceReordering_vertex, traceReordering_vertex]
    rfl
  · rw [traceReordering_sign, traceReordering_sign]
  · rw [hD.arc_symm]
    congr 1
    apply (traceArcs e A' W').injective
    change _ = traceArcs e A' W' (sumCongr α (sumCongr β (Equiv.refl _))
      ((traceArcs e A W).symm x))
    rw [hν]
    exact (apply_symm_apply (traceArcs e A' W') _).trans
      (congrArg _ (apply_symm_apply (traceArcs e A W) x).symm)
  · rw [hE.arc_symm]
    congr 1
    rcases x with _ | z
    · exact (congrArg Sum.inl hp).symm
    · rfl

end Match

end ExoticS4.Gl2.Tangle.SweepAround
