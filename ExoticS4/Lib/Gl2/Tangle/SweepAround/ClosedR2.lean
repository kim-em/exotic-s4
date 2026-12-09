/- The RII moves at the top of the sweep around a braid closure. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.StrandCancel

/-!
# The RII moves at the top of the sweep

At the top of the braid the moving strand is pushed across the closing strands by RII moves
(MWW (3.1), lines 410–441). The closing crossing at position `p` and the external crossing with the
braid at the same position form a pair, the innermost pair first. Exactly one crossing of each pair
is counted in the sign of the sweep, so the front and back RII insertions agree in equal external
degree (MWW Lemmas 3.10 and 3.11, lines 579–601).
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv MovieTool Vertical
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {n : ℕ} (o : Bool)

/-- The crossing of the moving strand with the braid strands at the position of the `i`th closing
crossing. -/
def pairLetter (i : Fin n) : SweepLetter (Fin (n + 2)) :=
  externalCrossing n.bodd (closingPosition i)

/-- The word with the crossings paired with the given closing crossings in front, innermost
first. -/
def pairedWord : List (Fin n) → List (SweepLetter (Fin (n + 2))) →
    List (SweepLetter (Fin (n + 2)))
  | [], w => w
  | i :: l, w => pairedWord l (pairLetter i :: w)

/-- The given closing crossings above a diagram, negative in the front diagram for `true`. -/
def closedStack (p : Bool) : List (Fin n) → Diagram P k (Fin (n + 2)) → Diagram P k (Fin (n + 2))
  | [], X => X
  | i :: l, X => stack (alternatingSides o) (strandCrossing (closingPosition_ne i) !p)
      (closedStack p l X)

/-- The matched resolutions of the front and back stacks. -/
def closedStackMatch {X X' : Diagram P k (Fin (n + 2))} (m : X.Match X') : (l : List (Fin n)) →
    (closedStack (P := P) (k := k) o true l X).Match (closedStack o false l X')
  | [] => m
  | i :: l => stackMatch _ (strandChangeBack (closingPosition_ne i)) (closedStackMatch m l)

/-- The weights of the resolutions of the stack, as in `closingWeight`. -/
def closedStackWeight {X : Diagram P k (Fin (n + 2))} (g : X.complex.X.ι → SweepWeight) :
    (l : List (Fin n)) → (closedStack (P := P) (k := k) o true l X).complex.X.ι → SweepWeight
  | [], i => g i
  | i :: l, v => (if turnback (closingPosition_ne i) false v.1 then
      (-1, 1, .ofMul (if i.val.bodd then -1 else 1)) else 0) + closedStackWeight g l v.2

theorem pairLetter_counted (i : Fin n) :
    (n.bodd ^^ (closingPosition i).val.bodd) = !i.val.bodd := by
  have h : (closingPosition i).val + i.val + 1 = n := by
    simp only [closingPosition, Fin.val_castSucc, Fin.val_rev]
    omega
  have e : n.bodd = ((closingPosition i).val.bodd ^^ i.val.bodd ^^ true) := by
    rw [← Nat.bodd_one, ← Nat.bodd_add, ← Nat.bodd_add, h]
  rw [e]
  cases (closingPosition i).val.bodd <;> cases i.val.bodd <;> rfl

theorem alternatingSides_succ (i : Fin (n + 1)) :
    alternatingSides o i.succ = !alternatingSides o i.castSucc := by
  simp only [alternatingSides, Fin.val_succ, Fin.val_castSucc, Nat.bodd_succ]
  cases o <;> cases i.val.bodd <;> rfl

section Maps
variable (i : Fin n) (w : List (SweepLetter (Fin (n + 2))))

theorem closing_sides (i : Fin n) : alternatingSides o (closingPosition i).succ =
    !alternatingSides o (closingPosition i).castSucc := alternatingSides_succ o _

/-- The RII cancellation of the `i`th closing crossing and its paired crossing. -/
def pairCancel' : StrandCancel P k (alternatingSides o) (closingPosition_ne i) :=
  StrandCancel.ofNeighbours _ (closing_sides o i)

/-- The weight of the closing crossing. -/
def closingCrossingWeight
    (v : (strandCrossing (P := P) (k := k) (closingPosition_ne i) false).complex.X.ι) :
    SweepWeight :=
  if turnback (closingPosition_ne i) false v then (-1, 1, .ofMul (if i.val.bodd then -1 else 1))
  else 0

/-- The unit of vertical composition, as maps which keep the weights. -/
def unitIso {X X' : Diagram P k (Fin (n + 2))} (m : X.Match X') (g : X.complex.X.ι → SweepWeight) :
    SweepIso m (stackMatch (alternatingSides o) (.refl (.flat strands)) m) g
      (stackWeight (alternatingSides o) (fun _ => 0) g) where
  front := (unitAbove (alternatingSides o) X).iso
  back := (unitAbove (alternatingSides o) X').iso
  same := pullback_unitAbove (alternatingSides o) m
  keeps := preserves_recut (unitAbove (alternatingSides o) X) fun _ => (zero_add _).symm

/-- The front RII insertion of one pair. -/
def pairInsertFront : (frontWord (P := P) (k := k) (alternatingSides o) w).complex ⟶
    (stack (alternatingSides o) (strandCrossing (closingPosition_ne i) false)
      (frontWord (alternatingSides o) (pairLetter i :: w))).complex :=
  (unitIso o (wordMatch _ w) (wordWeight _ w)).front.hom ≫
    (Vertical.above (alternatingSides o) (frontWord (alternatingSides o) w)).map
      (StrandCancel.front (closingPosition_ne i) (closing_sides o i)).inv ≫
    (SweepIso.assoc (alternatingSides o) (strandChangeBack (closingPosition_ne i))
      (strandChange (closingPosition_ne i)) (wordMatch _ w) (closingCrossingWeight i)
      (pairLetter i).weight (wordWeight _ w)).front.hom

/-- The back RII insertion of one pair. -/
def pairInsertBack : (backWord (P := P) (k := k) (alternatingSides o) w).complex ⟶
    (stack (alternatingSides o) (strandCrossing (closingPosition_ne i) true)
      (backWord (alternatingSides o) (pairLetter i :: w))).complex :=
  (unitIso o (wordMatch _ w) (wordWeight _ w)).back.hom ≫
    (Vertical.above (alternatingSides o) (backWord (alternatingSides o) w)).map
      (pairCancel' o i).equiv.inv ≫
    (SweepIso.assoc (alternatingSides o) (strandChangeBack (closingPosition_ne i))
      (strandChange (closingPosition_ne i)) (wordMatch _ w) (closingCrossingWeight i)
      (pairLetter i).weight (wordWeight _ w)).back.hom

theorem pairInsert_agreement : SweepAgreement (wordMatch (alternatingSides o) w)
    (stackMatch _ (strandChangeBack (closingPosition_ne i)) (wordMatch _ (pairLetter i :: w)))
    (pairInsertFront (P := P) (k := k) o i w) (pairInsertBack o i w) (wordWeight _ w)
    (stackWeight _ (closingCrossingWeight i) (wordWeight _ (pairLetter i :: w))) :=
  (unitIso o (wordMatch _ w) (wordWeight _ w)).agreement.comp
    (((StrandCancel.agreement (closingPosition_ne i) (closing_sides o i) i.val.bodd
      (n.bodd ^^ (closingPosition i).val.bodd) (pairLetter_counted i)).2.above _ (wordMatch _ w)
        (wordWeight _ w)).comp (SweepIso.assoc _ _ _ _ _ _ _).agreement)

/-- The front RII insertions of the given closing crossings and their paired crossings, innermost
first. -/
def insertFront : (l : List (Fin n)) → (w : List (SweepLetter (Fin (n + 2)))) →
    ((frontWord (P := P) (k := k) (alternatingSides o) w).complex ⟶
      (closedStack o true l (frontWord (alternatingSides o) (pairedWord l w))).complex)
  | [], _ => 𝟙 _
  | i :: l, w => pairInsertFront o i w ≫
      (Vertical.below (alternatingSides o) (strandCrossing (closingPosition_ne i) false)).map
        (insertFront l (pairLetter i :: w))

/-- The back RII insertions. -/
def insertBack : (l : List (Fin n)) → (w : List (SweepLetter (Fin (n + 2)))) →
    ((backWord (P := P) (k := k) (alternatingSides o) w).complex ⟶
      (closedStack o false l (backWord (alternatingSides o) (pairedWord l w))).complex)
  | [], _ => 𝟙 _
  | i :: l, w => pairInsertBack o i w ≫
      (Vertical.below (alternatingSides o) (strandCrossing (closingPosition_ne i) true)).map
        (insertBack l (pairLetter i :: w))

/-- **MWW Lemmas 3.10 and 3.11** (lines 579–601) for the RII insertions at the top of the sweep:
the front and back insertions agree in equal external degree. -/
theorem insert_agreement : (l : List (Fin n)) → (w : List (SweepLetter (Fin (n + 2)))) →
    SweepAgreement (wordMatch (alternatingSides o) w)
      (closedStackMatch o (wordMatch _ (pairedWord l w)) l)
      (insertFront (P := P) (k := k) o l w) (insertBack o l w) (wordWeight _ w)
      (closedStackWeight o (wordWeight _ (pairedWord l w)) l)
  | [], _ => .ofSameEntries (SameEntries.id _) (Preserves.id _)
  | i :: l, w => (pairInsert_agreement o i w).comp
      ((insert_agreement l (pairLetter i :: w)).place
        (K := Vertical.below (alternatingSides o) (strandCrossing (closingPosition_ne i) false))
        (.close (boundary _) (.reglue (sumComm _ _) (.right (strandChangeBack _) .hole)))
        fun v => closingCrossingWeight (P := P) (k := k) i v.1)

end Maps

end ExoticS4.Gl2.Tangle.SweepAround
