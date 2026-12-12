/- The nested RII moves of the sweep (MWW Lemma 3.11). -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.PairCancel

/-!
# Nested RII moves

The word of nested crossings is `σ₁ ⋯ σₙ σₙ⁻¹ ⋯ σ₁⁻¹`. Its crossings are cancelled in pairs, from
the innermost pair outwards. Only palindromic resolutions contribute. The back diagram is the mirror
image. At matched resolutions, in any two matched exteriors, the front and back maps differ by the
sign `(-1) ^ k`, where `k` is the number of pairs of turnbacks.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory MovieTool Equiv Diagram Vertical

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C : Type} [Fintype C] [DecidableEq C]

/-- Two of the strands, with the sides on which the outer ends of the cuts are kept. -/
structure Site (s : C → Bool) where
  /-- The other strands. -/
  Rest : Type
  [fintype : Fintype Rest]
  [decEq : DecidableEq Rest]
  /-- The two strands and the other ones. -/
  strands : C ≃ Bool ⊕ Rest
  /-- The sides of the other strands. -/
  side : Rest → Bool
  side_eq : s = Sum.elim pairSide side ∘ strands

attribute [instance] Site.fintype Site.decEq

variable {s : C → Bool}

/-- The crossing at a site. -/
def Site.crossing (a : Site s) (positive : Bool) : Diagram P k C := siteCrossing a.strands positive

/-- The resolutions of two crossings at a site. -/
def Site.state (a : Site s) (i : (a.crossing (P := P) (k := k) true).complex.X.ι)
    (j : (a.crossing (P := P) (k := k) false).complex.X.ι) : Bool × Bool := (i.1, j.1)

/-- Opposite crossings at a site cancel. -/
def Site.cancel (a : Site s) :
    Cx.HEquiv (stack s (a.crossing (P := P) (k := k) true) (a.crossing false)).complex
      (strandsDiagram (C := C)).complex :=
  Eq.rec (motive := fun q _ => Cx.HEquiv
      (stack q (a.crossing (P := P) (k := k) true) (a.crossing false)).complex
      (strandsDiagram (C := C)).complex)
    (besideCancel a.strands a.side pairSide pairCancel) a.side_eq.symm

theorem Site.cancel_sign (a : Site s) : TransposeSign (a.cancel (P := P) (k := k)).hom.f
    a.cancel.inv.f (fun i : (a.crossing (P := P) (k := k) true).complex.X.ι ×
      (a.crossing (P := P) (k := k) false).complex.X.ι =>
        FoamCat.RII.Parallel.turnbackSign (a.state i.1 i.2)) := by
  obtain ⟨T, e, t, h⟩ := a
  subst h
  refine (besideCancel_sign e t pairSide (pairCancel_sign (P := P) (k := k))).congr ?_
  rintro ⟨⟨i, _⟩, ⟨j, _⟩⟩
  exact congrArg _ (pairState_eq i j)

/-- The positive crossings `σ₁ ⋯ σₙ`. -/
def outward : List (Site s) → Diagram P k C
  | [] => strandsDiagram
  | a :: w => stack s (a.crossing true) (outward w)

/-- The negative crossings `σₙ⁻¹ ⋯ σ₁⁻¹`. -/
def inward : List (Site s) → Diagram P k C
  | [] => strandsDiagram
  | a :: w => stack s (inward w) (a.crossing false)

/-- The nested crossings `σ₁ ⋯ σₙ σₙ⁻¹ ⋯ σ₁⁻¹`. -/
def nested (w : List (Site s)) : Diagram P k C := stack s (outward w) (inward w)

/-- The nested RII removals, from the innermost pair outwards. -/
def nestedCancel : (w : List (Site s)) →
    Cx.HEquiv (nested (P := P) (k := k) w).complex (strandsDiagram (C := C)).complex
  | [] => Cx.HEquiv.ofIso (unitBelow s strandsDiagram).iso.symm
  | a :: w => StackInverse.cancel s a.cancel (nestedCancel w)

/-- The number of pairs of crossings which are both turnbacks. -/
def turnbackPairs : (w : List (Site s)) → (outward (P := P) (k := k) w).complex.X.ι →
    (inward (P := P) (k := k) w).complex.X.ι → ℕ
  | [], _, _ => 0
  | a :: w, i, j => turnbackPairs w i.2 j.1 + if a.state i.1 j.2 = (false, true) then 1 else 0

/-- The nested RII insertion is the transposed removal, with the sign `(-1) ^ k`. -/
theorem nestedCancel_sign : (w : List (Site s)) →
    TransposeSign (nestedCancel (P := P) (k := k) w).hom.f (nestedCancel w).inv.f
      (fun i : (outward (P := P) (k := k) w).complex.X.ι ×
        (inward (P := P) (k := k) w).complex.X.ι => (-1) ^ turnbackPairs w i.1 i.2)
  | [] => (TransposeSign.recut_inverse (unitBelow s strandsDiagram)).congr
      fun _ => (pow_zero _).symm
  | a :: w => (TransposeSign.cancel s a.cancel_sign (nestedCancel_sign w)).congr fun i => by
      change _ = (-1) ^ (turnbackPairs w i.1.2 i.2.1 +
        if a.state i.1.1 i.2.2 = (false, true) then 1 else 0)
      rw [pow_add]
      refine congrArg (_ * ·) ?_
      unfold FoamCat.RII.Parallel.turnbackSign
      split_ifs
      · exact (pow_one _).symm
      · exact (pow_zero _).symm

/-- Both crossings of each pair are turnbacks, or neither is. -/
def IsPalindromic : (w : List (Site s)) → (outward (P := P) (k := k) w).complex.X.ι →
    (inward (P := P) (k := k) w).complex.X.ι → Prop
  | [], _, _ => True
  | a :: w, i, j => IsPalindromic w i.2 j.1 ∧ (a.state i.1 j.2).1 ≠ (a.state i.1 j.2).2

theorem Site.cancel_support (a : Site s) :
    Preserves (fun i : (a.crossing (P := P) (k := k) true).complex.X.ι ×
      (a.crossing (P := P) (k := k) false).complex.X.ι => (a.state i.1 i.2).1 ≠ (a.state i.1 i.2).2)
      (fun _ => True) (a.cancel (P := P) (k := k)).hom.f := by
  obtain ⟨T, e, t, h⟩ := a
  subst h
  rintro ⟨⟨i, _⟩, ⟨j, _⟩⟩ l hl
  have h := besideCancel_support e t pairSide (pairCancel_support (P := P) (k := k)) _ l hl
  exact (congrArg (fun p : Bool × Bool => p.1 ≠ p.2) (pairState_eq i j)).symm.trans h

private theorem nested_support : (w : List (Site s)) →
    Preserves (fun i : (outward (P := P) (k := k) w).complex.X.ι ×
      (inward (P := P) (k := k) w).complex.X.ι => IsPalindromic w i.1 i.2) (fun _ => True)
      (nestedCancel (P := P) (k := k) w).hom.f
  | [] => fun _ _ _ => rfl
  | a :: w => preserves_cancel s a.cancel_support (nested_support w)

/-- **MWW Lemma 3.10** (lines 579–585). The nonzero components of the nested RII moves have
palindromic resolutions. -/
theorem nested_palindromic (w : List (Site s)) (i : (nested (P := P) (k := k) w).complex.X.ι)
    (j : (strandsDiagram (P := P) (k := k) (C := C)).complex.X.ι)
    (h : (nestedCancel w).hom.f i j ≠ 0 ∨ (nestedCancel w).inv.f j i ≠ 0) :
    IsPalindromic w i.1 i.2 := by
  refine of_eq_true (nested_support w i j (h.elim id fun h h₀ => h ?_))
  refine FoamCat.hom_ext (funext fun τ => funext fun σ => ?_)
  rw [nestedCancel_sign w i j σ τ, h₀]
  exact mul_zero _

/-- **MWW Lemma 3.11** (lines 586–601) for the removals. At matched resolutions the back map is
`(-1) ^ k` times the front map, where `k` is the number of pairs of turnbacks. -/
theorem nested_removal (w : List (Site s)) (i : (nested (P := P) (k := k) w).complex.X.ι)
    (j : (strandsDiagram (P := P) (k := k) (C := C)).complex.X.ι) (σ τ) :
    ((mirrorEquiv (nestedCancel w)).hom.f ((nested w).mirrorMatch.index i)
        (strandsDiagram.mirrorMatch.index j)).val σ τ =
      (-1) ^ turnbackPairs w i.1 i.2 * ((nestedCancel w).hom.f i j).val
        (σ ∘ ((nested w).mirrorMatch.web i).arc) (τ ∘ (strandsDiagram.mirrorMatch.web j).arc) :=
  (nestedCancel_sign w).mirror i j σ τ

/-- **MWW Lemma 3.11** (lines 586–601) for the insertions. -/
theorem nested_insertion (w : List (Site s)) (i : (nested (P := P) (k := k) w).complex.X.ι)
    (j : (strandsDiagram (P := P) (k := k) (C := C)).complex.X.ι) (σ τ) :
    ((mirrorEquiv (nestedCancel w)).inv.f (strandsDiagram.mirrorMatch.index j)
        ((nested w).mirrorMatch.index i)).val τ σ =
      (-1) ^ turnbackPairs w i.1 i.2 * ((nestedCancel w).inv.f j i).val
        (τ ∘ (strandsDiagram.mirrorMatch.web j).arc) (σ ∘ ((nested w).mirrorMatch.web i).arc) := by
  have hs : (mirrorEquiv (nestedCancel (P := P) (k := k) w).symm).hom =
      (mirrorEquiv (nestedCancel w)).inv := (Category.assoc _ _ _).symm
  have h := mirrorEquiv_match (nestedCancel (P := P) (k := k) w).symm j i τ σ
  rw [hs] at h
  refine h.trans ?_
  rw [nestedCancel_sign w i j, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_mul]
  rfl

section Placed
variable {B : Type} {H H' : DiagramContext P k C B} (h : H.Match H') (w : List (Site s))

/-- The number of pairs of turnbacks in the hole of an exterior. -/
def placedPairs (H : DiagramContext P k C B) (w : List (Site s))
    (i : (H.plug (nested w)).complex.X.ι) : ℕ :=
  turnbackPairs w (H.localState (nested w) i).1 (H.localState (nested w) i).2

omit [Invertible (2 : R)] in
private theorem sign_mul (n : ℕ) {x y : R} (h : x = (-1) ^ n * y) : y = (-1) ^ n * x := by
  rw [h, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- **MWW Lemma 3.11** (lines 586–601) for the removals in two matched exteriors. -/
theorem placed_nested_removal (i : (H.plug (nested w)).complex.X.ι)
    (j : (H.plug strandsDiagram).complex.X.ι) (σ τ) :
    ((H.map (nestedCancel w).hom).f i j).val (σ ∘ ((h.plug (nested w).mirrorMatch).web i).arc)
        (τ ∘ ((h.plug strandsDiagram.mirrorMatch).web j).arc) =
      (-1) ^ placedPairs H w i * ((H'.map (mirrorEquiv (nestedCancel w)).hom).f
        ((h.plug (nested w).mirrorMatch).index i)
        ((h.plug strandsDiagram.mirrorMatch).index j)).val σ τ :=
  h.map_entry _ _ _ _ _ i j (fun σ τ => sign_mul _ (nested_removal w _ _ σ τ)) σ τ

/-- **MWW Lemma 3.11** (lines 586–601) for the insertions in two matched exteriors. -/
theorem placed_nested_insertion (i : (H.plug (nested w)).complex.X.ι)
    (j : (H.plug strandsDiagram).complex.X.ι) (σ τ) :
    ((H.map (nestedCancel w).inv).f j i).val (τ ∘ ((h.plug strandsDiagram.mirrorMatch).web j).arc)
        (σ ∘ ((h.plug (nested w).mirrorMatch).web i).arc) =
      (-1) ^ placedPairs H w i * ((H'.map (mirrorEquiv (nestedCancel w)).inv).f
        ((h.plug strandsDiagram.mirrorMatch).index j)
        ((h.plug (nested w).mirrorMatch).index i)).val τ σ :=
  h.map_entry _ _ _ _ _ j i (fun τ σ => sign_mul _ (nested_insertion w _ _ σ τ)) τ σ

end Placed

end ExoticS4.Gl2.Tangle.SweepAround
