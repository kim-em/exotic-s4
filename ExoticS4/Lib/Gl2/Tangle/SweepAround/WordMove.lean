/- Moves of neighbouring crossings in a word of the sweep. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.SweepSlide

/-!
# Moves of neighbouring crossings in a word

Front and back maps of two or three neighbouring crossings extend to every word which contains them.
In particular two crossings on disjoint strands can be exchanged in a word.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv MovieTool Vertical
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C : Type} [Fintype C] [DecidableEq C] (s : C → Bool)

/-- Two crossings at the top of a word. -/
def twoIso (x y : SweepLetter C) (w : List (SweepLetter C)) :
    SweepIso (P := P) (k := k) (stackMatch s (stackMatch s x.change y.change) (wordMatch s w))
      (wordMatch s (x :: y :: w)) (stackWeight s (stackWeight s x.weight y.weight) (wordWeight s w))
      (wordWeight s (x :: y :: w)) :=
  .assoc s x.change y.change (wordMatch s w) x.weight y.weight (wordWeight s w)

/-- Three crossings at the top of a word. -/
def threeIso (x y z : SweepLetter C) (w : List (SweepLetter C)) :
    SweepIso (P := P) (k := k)
      (stackMatch s (stackMatch s (stackMatch s x.change y.change) z.change) (wordMatch s w))
      (wordMatch s (x :: y :: z :: w))
      (stackWeight s (stackWeight s (stackWeight s x.weight y.weight) z.weight) (wordWeight s w))
      (wordWeight s (x :: y :: z :: w)) :=
  (SweepIso.assoc s (stackMatch s x.change y.change) z.change (wordMatch s w)
    (stackWeight s x.weight y.weight) z.weight (wordWeight s w)).trans (twoIso s x y (z :: w))

variable {s}

/-- A move of two crossings at the top of a word. -/
def SweepMap.two {x y x' y' : SweepLetter C}
    {φ : (stack s x.front y.front).complex ⟶ (stack s x'.front y'.front).complex}
    {ψ : (stack s x.back y.back).complex ⟶ (stack s x'.back y'.back).complex}
    (h : SweepAgreement (P := P) (k := k) (stackMatch s x.change y.change)
      (stackMatch s x'.change y'.change) φ ψ (stackWeight s x.weight y.weight)
      (stackWeight s x'.weight y'.weight)) (w : List (SweepLetter C)) :
    SweepMap s P k (x :: y :: w) (x' :: y' :: w) :=
  ⟨_, _, (twoIso s x y w).symm.conj (twoIso s x' y' w).symm (h.above s (wordMatch s w) _)⟩

/-- A move of three crossings at the top of a word. -/
def SweepMap.three {x y z x' y' z' : SweepLetter C}
    {φ : (stack s (stack s x.front y.front) z.front).complex ⟶
      (stack s (stack s x'.front y'.front) z'.front).complex}
    {ψ : (stack s (stack s x.back y.back) z.back).complex ⟶
      (stack s (stack s x'.back y'.back) z'.back).complex}
    (h : SweepAgreement (P := P) (k := k) (stackMatch s (stackMatch s x.change y.change) z.change)
      (stackMatch s (stackMatch s x'.change y'.change) z'.change) φ ψ
      (stackWeight s (stackWeight s x.weight y.weight) z.weight)
      (stackWeight s (stackWeight s x'.weight y'.weight) z'.weight)) (w : List (SweepLetter C)) :
    SweepMap s P k (x :: y :: z :: w) (x' :: y' :: z' :: w) :=
  ⟨_, _, (threeIso s x y z w).symm.conj (threeIso s x' y' z' w).symm
    (h.above s (wordMatch s w) _)⟩

/-- The strands of two crossings are disjoint. -/
structure SweepLetter.Disjoint (x y : SweepLetter C) : Prop where
  fst_fst : x.fst ≠ y.fst
  fst_snd : x.fst ≠ y.snd
  snd_fst : x.snd ≠ y.fst
  snd_snd : x.snd ≠ y.snd

omit [Fintype C] [DecidableEq C] in
theorem SweepLetter.Disjoint.symm {x y : SweepLetter C} (h : x.Disjoint y) : y.Disjoint x :=
  ⟨h.fst_fst.symm, h.snd_fst.symm, h.fst_snd.symm, h.snd_snd.symm⟩

/-- The two strands of a crossing, and the remaining strands. -/
def SweepLetter.split (x : SweepLetter C) :
    C ≃ {c // c = x.fst ∨ c = x.snd} ⊕ {c // ¬(c = x.fst ∨ c = x.snd)} :=
  (Equiv.sumCompl _).symm

/-- Two crossings on disjoint strands can be exchanged. -/
def exchangeIso (s : C → Bool) {x y : SweepLetter C} (h : x.Disjoint y) :
    SweepIso (P := P) (k := k) (stackMatch s x.change y.change) (stackMatch s y.change x.change)
      (stackWeight s x.weight y.weight) (stackWeight s y.weight x.weight) :=
  have hs : Sum.elim (s ∘ x.split.symm ∘ Sum.inl) (s ∘ x.split.symm ∘ Sum.inr) ∘ x.split = s :=
    funext fun c => by
      obtain ⟨c, rfl⟩ := x.split.symm.surjective c
      rw [Function.comp_apply, Equiv.apply_symm_apply]
      rcases c with c | c <;> rfl
  hs ▸ exchangeBeside (P := P) (k := k) x.split _ _ x.ne
    (c := ⟨x.fst, .inl rfl⟩) (d := ⟨x.snd, .inr rfl⟩) (fun e => x.ne (congrArg Subtype.val e)) y.ne
    (c' := ⟨y.fst, not_or.mpr ⟨h.fst_fst.symm, h.snd_fst.symm⟩⟩)
    (d' := ⟨y.snd, not_or.mpr ⟨h.fst_snd.symm, h.snd_snd.symm⟩⟩)
    (fun e => y.ne (congrArg Subtype.val e)) (Equiv.sumCompl_symm_apply_of_pos (.inl rfl))
    (Equiv.sumCompl_symm_apply_of_pos (.inr rfl)) (Equiv.sumCompl_symm_apply_of_neg _)
    (Equiv.sumCompl_symm_apply_of_neg _) x.kind y.kind

/-- Two crossings on disjoint strands can be exchanged at the top of a word. -/
def SweepMap.exchange {x y : SweepLetter C} (h : x.Disjoint y) (w : List (SweepLetter C)) :
    SweepMap s P k (x :: y :: w) (y :: x :: w) := .two (exchangeIso s h).agreement w

/-- A crossing can be moved down past crossings on other strands. -/
def SweepMap.slide (x : SweepLetter C) : (u : List (SweepLetter C)) → (∀ y ∈ u, x.Disjoint y) →
    (w : List (SweepLetter C)) → SweepMap s P k (x :: (u ++ w)) (u ++ x :: w)
  | [], _, _ => .id _
  | y :: u, h, w => (SweepMap.exchange (h y (by simp)) (u ++ w)).comp
      ((slide x u (fun z hz => h z (by simp [hz])) w).cons y)

/-- A crossing can be moved up past crossings on other strands. -/
def SweepMap.slideUp (x : SweepLetter C) : (u : List (SweepLetter C)) → (∀ y ∈ u, x.Disjoint y) →
    (w : List (SweepLetter C)) → SweepMap s P k (u ++ x :: w) (x :: (u ++ w))
  | [], _, _ => .id _
  | y :: u, h, w => ((slideUp x u (fun z hz => h z (by simp [hz])) w).cons y).comp
      (SweepMap.exchange (h y (by simp)).symm (u ++ w))

end ExoticS4.Gl2.Tangle.SweepAround
