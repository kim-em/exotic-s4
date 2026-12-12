/- The first crossing of the sweep, closed, is a curl beside strands (MWW lines 493–534). -/
module

public import ExoticS4.Lib.Gl2.Tangle.DiagramReorder
public import ExoticS4.Lib.Gl2.Tangle.Movie.Reidemeister
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.PartialTrace
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.StrandCrossing
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.TraceMatch

/-!
# A closed crossing of two strands is a curl

A crossing of two strands with one of its strands closed is a curl beside the other strands, up to
a change of cuts. In the sweep this is the first external crossing after the closing strand has
been moved to it, the diagram of the RI moves (MWW lines 493–534).
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv Diagram Vertical ReidemeisterDiagram
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C B S : Type}

/-- The positive curl for `true` and the negative curl for `false`. -/
def curl : Bool → Diagram P k Unit
  | true => positiveCurl
  | false => negativeCurl

/-- The arcs of the curl and of the other strands. -/
def curlSplit (S : Type) : (Unit ⊕ S) ⊕ Unit ≃ Bool ⊕ S where
  toFun
    | .inl (.inl ()) => .inl false
    | .inl (.inr x) => .inr x
    | .inr () => .inl true
  invFun
    | .inl false => .inl (.inl ())
    | .inl true => .inr ()
    | .inr x => .inl (.inr x)
  left_inv := by rintro ((⟨⟩ | x) | ⟨⟩) <;> rfl
  right_inv := by rintro ((_ | _) | x) <;> rfl

variable (e : C ≃ B ⊕ Unit) (f : B ≃ Unit ⊕ S)

/-- The arcs of a crossing of two strands, one of them closed: the first strand and the closed
strand become the arcs of the curl. -/
def curlArcs : C ≃ Bool ⊕ S := (e.trans (sumCongr f (Equiv.refl Unit))).trans (curlSplit S)

variable {e f} {a b : C}

theorem curlArcs_first (ha : e a = .inl (f.symm (.inl ()))) : curlArcs e f a = .inl false := by
  simp [curlArcs, ha, curlSplit]

theorem curlArcs_closed (hb : e b = .inr ()) : curlArcs e f b = .inl true := by
  simp [curlArcs, hb, curlSplit]

theorem curlArcs_other (ha : e a = .inl (f.symm (.inl ()))) (hb : e b = .inr ())
    {x : C} (hxa : x ≠ a) (hxb : x ≠ b) : ∃ y, curlArcs e f x = .inr y := by
  rcases hx : e x with y | ⟨⟩
  · rcases hy : f y with ⟨⟩ | z
    · exact (hxa (e.injective (hx.trans (by rw [ha, ← hy, symm_apply_apply])))).elim
    · exact ⟨z, by simp [curlArcs, hx, hy, curlSplit]⟩
  · exact (hxb (e.injective (hx.trans hb.symm))).elim

variable [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S] (h : a ≠ b)
  (ha : e a = .inl (f.symm (.inl ()))) (hb : e b = .inr ())

omit [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S] in
theorem curlArcs_out (c : B) :
    curlArcs e f (e.symm (.inl c)) = Sum.elim (fun _ => .inl false) .inr (f c) := by
  rcases hc : f c with ⟨⟩ | z <;> simp [curlArcs, hc, curlSplit]

omit [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S] in
include ha hb in
theorem curlArcs_pair :
    s((Sum.inl false : Bool ⊕ S), Sum.inl true) = s(curlArcs e f a, curlArcs e f b) := by
  rw [curlArcs_first ha, curlArcs_closed hb]

/-- A crossing of two strands, with the second strand closed, is a curl beside the other
strands. -/
def curlReordering : (p : Bool) →
    (Diagram.close (closedCuts e) (strandCrossing (P := P) (k := k) h p)).Reordering
      (beside f (curl p))
  | true => {
      left := .refl _
      right := .refl _
      arc := curlArcs e f
      smoothing := (relabel_eq_iff _).mpr ⟨fun x => by
          change Sum.map (swap false true) id (curlArcs e f x) = curlArcs e f (swap a b x)
          by_cases hxa : x = a
          · rw [hxa, swap_apply_left, curlArcs_first ha, curlArcs_closed hb]
            rfl
          by_cases hxb : x = b
          · rw [hxb, swap_apply_right, curlArcs_first ha, curlArcs_closed hb]
            rfl
          obtain ⟨y, hy⟩ := curlArcs_other ha hb hxa hxb
          erw [swap_apply_of_ne_of_ne hxa hxb]
          rw [hy]
          rfl,
        fun c => by
          change ((positiveCurl (P := P) (k := k)).smoothing.web.tensor (strandsWeb S)).out (f c) =
            curlArcs e f (e.symm (.inl c))
          rw [curlArcs_out]
          rcases f c with ⟨⟩ | z <;> rfl,
        by
          change (0 : ℤ) + -1 = (0 + -1) + 0
          rfl⟩
      crossing := (sumEmpty Unit Empty).symm
      pair := fun _ => curlArcs_pair ha hb
      base := fun _ => rfl }
  | false => {
      left := .refl _
      right := .refl _
      arc := curlArcs e f
      smoothing := (relabel_eq_iff _).mpr ⟨fun x => by
          change Sum.map id id (curlArcs e f x) = curlArcs e f x
          rcases curlArcs e f x with y | y <;> rfl,
        fun c => by
          change ((negativeCurl (P := P) (k := k)).smoothing.web.tensor (strandsWeb S)).out (f c) =
            curlArcs e f (e.symm (.inl c))
          rw [curlArcs_out]
          rcases f c with ⟨⟩ | z <;> rfl,
        rfl⟩
      crossing := (sumEmpty Unit Empty).symm
      pair := fun _ => curlArcs_pair ha hb
      base := fun _ => rfl }

/-- The positive and negative curls are matched by the crossing change. -/
def curlChange : (curl (P := P) (k := k) true).Match (curl false) :=
  (strandChange (P := P) (k := k) Bool.false_ne_true).close FoamCat.curlEmb

/-- The curl of the first crossing has the same entries in the front and back diagrams. -/
theorem curlReordering_sameEntries :
    SameEntries ((strandChange (P := P) (k := k) h).close (closedCuts e))
      (besideMatch f curlChange) (curlReordering h ha hb true).iso.hom.f
      (curlReordering h ha hb false).iso.hom.f := by
  refine Reordering.sameEntries _ _ _ _ (fun i => ?_) (fun j => ?_) (Equiv.refl _)
    (fun i x => ?_) (fun j x => ?_)
  · cases i <;> rfl
  · rw [Reordering.sign_eq_one_of_order _ (fun _ _ h => (h : False).elim),
      Reordering.sign_eq_one_of_order _ (fun _ _ h => (h : False).elim)]
  · cases i <;> rfl
  · obtain ⟨j₁, j₂⟩ := j
    cases j₁ <;> rcases x with x | x <;> rfl

end ExoticS4.Gl2.Tangle.SweepAround
