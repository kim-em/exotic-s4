/- The bottom of the sweep, level by level (MWW proof of Theorem 3.3, lines 709–739). -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.BottomLevel
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.BottomWords
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.WordPeel
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.LastStrand

/-!
# The bottom of the sweep

Below the braid the moving strand crosses the first strand and, through the closure, crosses it
again in the opposite sign. Below these two crossings the rest of the bottom lies beside the first
strand and has the same form (`bottomRest`). Each level carries the lower crossing around the
closure (`levelEntry`) and removes the pair (`bottomLevel`); `bottomSweep` composes the levels.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv Diagram MovieTool

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}

/-- The crossing of the first two strands. -/
abbrev firstCrossing (m : ℕ) (p : Bool) : Diagram P k (Fin (m + 2)) :=
  strandCrossing (closedStrand_ne (firstSplit (m + 1)) (closedStrand (firstSplit m))) p

/-- The rest of the bottom below a level: the crossing of the first two strands with the sign of the
front diagram, above the rest of the next level beside the first strand, above the crossing of the
first two strands with the other sign. At the last level only the first crossing is left. -/
def bottomRest : (m : ℕ) → (s : Fin (m + 2) → Bool) → Diagram P k (Fin (m + 2))
  | 0, _ => firstCrossing 0 true
  | m + 1, s => Vertical.stack s (firstCrossing (m + 1) true)
      (Vertical.stack s (beside (firstSplit (m + 2)) (bottomRest m (s ∘ Fin.succ)))
        (firstCrossing (m + 1) false))

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The diagram left at the end of the bottom: `Y` closed at its first strands, beside the first
strand, above the last crossing. -/
def bottomEnd : (m : ℕ) → (s : Fin (m + 3) → Bool) → Diagram P k (Fin (m + 2)) → Diagram P k Empty
  | 0, s, Y => .close (Function.Embedding.ofIsEmpty (α := Empty))
      (Vertical.stack (s ∘ Fin.succ) (beside (firstSplit 1) (.close (closedCuts (firstSplit 1)) Y))
        (bottomRest 0 (s ∘ Fin.succ)))
  | m + 1, s, Y => bottomEnd m (s ∘ Fin.succ) (.close (closedCuts (firstSplit (m + 2))) Y)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
theorem first_side {m : ℕ} (s : Fin (m + 3) → Bool)
    (hs : ∀ i : Fin (m + 2), s i.succ = !s i.castSucc) :
    s (closedStrand (firstSplit (m + 2))) = !s (Fin.succ 0) := by
  have h := hs 0
  rw [Fin.castSucc_zero] at h
  change s 0 = !s (Fin.succ 0)
  rw [h, Bool.not_not]

/-- The bottom of the sweep: the levels, from `Y` beside the first strand above the rest of the
bottom, for alternating sides. -/
def bottomSweep : (m : ℕ) → (s : Fin (m + 3) → Bool) →
    (∀ i : Fin (m + 2), s i.succ = !s i.castSucc) →
    (Y : Diagram P k (Fin (m + 2))) →
    Cx.HEquiv (Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
      (Vertical.stack s (beside (firstSplit (m + 2)) Y) (bottomRest (m + 1) s))).complex
      (bottomEnd m s Y).complex
  | 0, s, hs, Y => (Cx.HEquiv.ofIso (levelEntry (firstSplit 2) s _ _ Y _)).trans
      (bottomLevel s (firstSplit 2) (firstSplit 1) (s (Fin.succ 0)) false Y _
        (first_side s hs) rfl)
  | m + 1, s, hs, Y => ((Cx.HEquiv.ofIso (levelEntry (firstSplit (m + 3)) s _ _ Y _)).trans
      (bottomLevel s (firstSplit (m + 3)) (firstSplit (m + 2)) (s (Fin.succ 0)) false Y _
        (first_side s hs) rfl)).trans
      (bottomSweep m (s ∘ Fin.succ) (fun i => hs i.succ) _)

/-- The word of the bottom below the braid: the external crossings, then the crossings with the
closing strands. -/
def bottomWord (m : ℕ) (c : Bool) : List (SweepLetter (Fin (m + 2))) :=
  externalRow m c ++ closingLetters m

theorem bottomWord_succ (m : ℕ) (c : Bool) : bottomWord (m + 1) c =
    externalCrossing c 0 :: ((bottomWord m (!c)).map (SweepLetter.lift (firstSplit (m + 2))) ++
      [⟨0, Fin.succ 0, by simp, .internal false⟩]) := by
  rw [bottomWord, externalRow_succ, closingLetters_succ, bottomWord, List.map_append,
    List.cons_append, List.append_assoc]

/-- Crossings of equal strands. -/
def crossingCongr {C : Type} [Fintype C] [DecidableEq C] {a b a' b' : C} (h : a ≠ b)
    (h' : a' ≠ b') (ha : a = a') (hb : b = b') (p : Bool) :
    (strandCrossing (P := P) (k := k) h p).complex ≅ (strandCrossing h' p).complex := by
  subst ha hb
  exact Iso.refl _

theorem sides_split {m : ℕ} (s : Fin (m + 2) → Bool) :
    s = Sum.elim (s ∘ Fin.succ) (fun _ => s 0) ∘ firstSplit (m + 1) := by
  funext i
  cases i using Fin.cases <;> rfl

/-- The front diagram of the word of the bottom is the rest of the bottom. -/
def restIso : (m : ℕ) → (c : Bool) → (s : Fin (m + 2) → Bool) →
    Cx.HEquiv (frontWord (P := P) (k := k) s (bottomWord m c)).complex (bottomRest m s).complex
  | 0, c, s => (Cx.HEquiv.ofIso (Vertical.unitBelow s _).iso.symm).trans
      (Cx.HEquiv.ofIso (crossingCongr _ _ rfl rfl true))
  | m + 1, c, s => by
    rw [bottomWord_succ]
    let x := externalCrossing c (0 : Fin (m + 2))
    let y : SweepLetter (Fin (m + 3)) := ⟨0, Fin.succ 0, by simp, .internal false⟩
    let L := (bottomWord m (!c)).map (SweepLetter.lift (firstSplit (m + 2)))
    let e := firstSplit (m + 2)
    have h₁ := (Vertical.below s x.front).mapHEquiv (frontPeel (P := P) (k := k) s y L)
    have h₂ := (Vertical.below s x.front).mapIso ((Vertical.above s y.front).mapIso
      (wordBesideOf (P := P) (k := k) e (s ∘ Fin.succ) (fun _ => s 0) (bottomWord m (!c))
        (sides_split s) rfl).front)
    have h₃ := (Vertical.below s x.front).mapHEquiv ((Vertical.above s y.front).mapHEquiv
      ((DiagramContext.close e.toEmbedding (.left .hole strandsDiagram)).mapHEquiv
        (restIso m (!c) (s ∘ Fin.succ))))
    have h₄ := (Vertical.above s (Vertical.stack s (beside e (bottomRest m (s ∘ Fin.succ)))
      (y.front (P := P) (k := k)))).mapIso (crossingCongr (P := P) (k := k) x.ne
        (closedStrand_ne e (closedStrand (firstSplit (m + 1))))
        (by simp [x, externalCrossing, neighbours]; rfl) rfl true)
    exact h₁.trans ((Cx.HEquiv.ofIso h₂).trans (h₃.trans (Cx.HEquiv.ofIso h₄)))

/-- The front diagram of a concatenation is the stack of the front diagrams. -/
def frontAppend {C : Type} [Fintype C] [DecidableEq C] (s : C → Bool) :
    (A B : List (SweepLetter C)) → Cx.HEquiv (frontWord (P := P) (k := k) s (A ++ B)).complex
      (Vertical.stack s (frontWord s A) (frontWord s B)).complex
  | [], B => Cx.HEquiv.ofIso (Vertical.unitAbove s (frontWord s B)).iso
  | x :: A, B => ((Vertical.below s x.front).mapHEquiv (frontAppend s A B)).trans
      (Cx.HEquiv.ofIso (Vertical.assoc s x.front (frontWord s A) (frontWord s B)).iso.symm)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
theorem closingRow_plug {n : ℕ} (o : Bool) :
    (l : List (Fin n)) → (w : List (SweepLetter (Fin (n + 2)))) →
    (closingRow (P := P) (k := k) o true l).plug (frontWord (alternatingSides o) w) =
      frontWord (alternatingSides o) (l.map closingLetter ++ w)
  | [], _ => rfl
  | _ :: l, w =>
    congrArg (fun D => Diagram.close _ (.reglue _ (.tensor _ D))) (closingRow_plug o l w)

theorem alternatingSides_succ {n : ℕ} (o : Bool) (i : Fin (n + 1)) :
    alternatingSides o i.succ = !alternatingSides o i.castSucc := by
  simp [alternatingSides, Nat.bodd_succ]

/-- The closed diagram after the RIII moves is the braid beside the first strand above the rest
of the bottom: the crossings with the closing strands are carried around the closure to the
bottom. -/
def bottomStart {m : ℕ} (o : Bool) (β : List (Fin (m + 1) × Bool)) :
    Cx.HEquiv (closedFront (P := P) (k := k) o (wordBelow β)).complex
      (Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
        (Vertical.stack (alternatingSides o) (beside (firstSplit (m + 2))
          (frontWord (alternatingSides o ∘ Fin.succ) (braidLetters β)))
          (bottomRest (m + 1) (alternatingSides o)))).complex := by
  let s := alternatingSides (n := m + 1) o
  let c : DiagramContext P k (Fin (m + 3)) (Fin (m + 3)) → DiagramContext P k (Fin (m + 3)) Empty :=
    .close (Function.Embedding.ofIsEmpty (α := Empty))
  let A := closingLetters (m + 1)
  let B := wordBelow β
  have h₀ : closedFront (P := P) (k := k) o (wordBelow β) = (c .hole).plug (frontWord s (A ++ B)) :=
    congrArg (Diagram.close _) (closingRow_plug o _ _)
  rw [h₀]
  have h₁ := (c .hole).mapHEquiv (frontAppend (P := P) (k := k) s A B)
  have h₂ := (rotateReordering s s (Function.Embedding.ofIsEmpty (α := Empty)) (frontWord s A)
    (frontWord (P := P) (k := k) s B) fun b : Empty => b.elim).iso
  have h₃ := ((c .hole).mapHEquiv (frontAppend (P := P) (k := k) s B A)).symm
  have hB : B ++ A = braidAfter β ++ bottomWord (m + 1) (m + 1).bodd := by
    simp only [B, A, wordBelow, bottomWord, List.append_assoc]
  rw [hB] at h₃
  have h₄ := (c .hole).mapHEquiv (frontAppend (P := P) (k := k) s (braidAfter β)
    (bottomWord (m + 1) (m + 1).bodd))
  have h₅ := (c (Vertical.above s (frontWord s (bottomWord (m + 1) (m + 1).bodd)))).mapIso
    (wordBesideOf (P := P) (k := k) (firstSplit (m + 2)) (s ∘ Fin.succ) (fun _ => s 0)
      (braidLetters β) (sides_split s) (braidAfter_eq_lift β)).front
  have h₆ := (c (Vertical.below s (beside (firstSplit (m + 2))
    (frontWord (s ∘ Fin.succ) (braidLetters β))))).mapHEquiv
    (restIso (P := P) (k := k) (m + 1) (m + 1).bodd s)
  exact h₁.trans ((Cx.HEquiv.ofIso h₂).trans (h₃.trans (h₄.trans
    ((Cx.HEquiv.ofIso h₅).trans h₆))))

/-- The RII removals at the bottom of the sweep (MWW (3.1), lines 709–739): from the closed diagram
after the RIII moves, carrying the crossings with the closing strands around the closure, then
removing the pairs of crossings level by level. -/
def bottomRemovals {m : ℕ} (o : Bool) (β : List (Fin (m + 1) × Bool)) :
    Cx.HEquiv (closedFront (P := P) (k := k) o (wordBelow β)).complex
      (bottomEnd m (alternatingSides o)
        (frontWord (alternatingSides o ∘ Fin.succ) (braidLetters β))).complex :=
  (bottomStart o β).trans (bottomSweep m _ (alternatingSides_succ o) _)

end ExoticS4.Gl2.Tangle.SweepAround
