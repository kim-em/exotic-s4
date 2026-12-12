/- The diagrams of the sweep around a braid closure. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.SweepMaps

/-!
# The sweep around a braid closure

Between the RII moves the moving strand crosses the `n` closing strands and then the `n + 1` strands
of the braid (MWW (3.1), lines 410–441). Along the braid, the moving strand first runs back across
the closing strands, so the diagram before the RIII moves is the closure of the word
`σₙ₋₁⁻¹ ⋯ σ₀⁻¹ σ₀ ⋯ σₙ β`. The RIII moves carry `β` through `σ₀ ⋯ σₙ`. The first `n` external
crossings are away from these moves, so their resolutions are preserved (MWW lines 723–726).
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv MovieTool Vertical
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- The resolutions of a negative and of a positive crossing, in the opposite order. -/
def strandChangeBack {C : Type} [Fintype C] [DecidableEq C] {a b : C} (h : a ≠ b) :
    (strandCrossing (P := P) (k := k) h false).Match (strandCrossing h true) where
  index := Equiv.boolNot
  web
    | false => ⟨Equiv.refl C, fun x => (swap_apply_self a b x).symm, fun _ => rfl⟩
    | true => ⟨Equiv.refl C, fun x => (mul_one (swap a b) ▸ rfl :
        (swap a b * 1) x = swap a b x), fun _ => rfl⟩

variable {n : ℕ} (o : Bool)

/-- The positions of the moving strand at its `i`th external crossing, which is with a closing
strand. The outermost closing strand comes first. -/
def closingPosition (i : Fin n) : Fin (n + 1) := i.rev.castSucc

theorem closingPosition_ne (i : Fin n) :
    (closingPosition i).castSucc ≠ (closingPosition i).succ := Fin.castSucc_lt_succ.ne

/-- The exterior with the given crossings of the moving strand and the closing strands, above the
hole. They are negative in the front diagram, for `true`, and positive in the back diagram, for
`false`. -/
def closingRow (p : Bool) : List (Fin n) → DiagramContext P k (Fin (n + 2)) (Fin (n + 2))
  | [] => .hole
  | i :: l => .close (boundary (alternatingSides o)) (.reglue (sumComm _ _)
      (.right (strandCrossing (closingPosition_ne i) !p) (closingRow p l)))

/-- The exterior of the RIII moves. It contains the first `n` external crossings, and the ends of
the braid are joined. -/
def closing (n : ℕ) (p : Bool) : DiagramContext P k (Fin (n + 2)) Empty :=
  .close .ofIsEmpty (closingRow o p (List.finRange n))

/-- The front and back crossings with the closing strands. -/
def closingRowMatch : (l : List (Fin n)) →
    (closingRow (P := P) (k := k) o true l).Match (closingRow o false l)
  | [] => .hole
  | i :: l => .close _ (.reglue _
      (.right (strandChangeBack (closingPosition_ne i)) (closingRowMatch l)))

/-- The front and back exteriors. -/
def closingMatch (n : ℕ) : (closing (P := P) (k := k) o n true).Match (closing o n false) :=
  .close _ (closingRowMatch o _)

/-- The turnbacks at the crossings with the closing strands. -/
def closingState (p : Bool) : (l : List (Fin n)) →
    (closingRow (P := P) (k := k) o p l).SpectatorState → List Bool
  | [], _ => []
  | i :: l, v => turnback (closingPosition_ne i) (!p) v.1 :: closingState p l v.2

/-- The weight of the resolutions of the crossings with the closing strands. A turnback has external
degree `-1` in the front diagram and `1` in the back diagram. The sign counts the turnbacks at every
second crossing. -/
def closingWeight : (l : List (Fin n)) →
    (closingRow (P := P) (k := k) o true l).SpectatorState → SweepWeight
  | [], _ => 0
  | i :: l, v => (if turnback (closingPosition_ne i) false v.1 then
      (-1, 1, .ofMul (if i.val.bodd then -1 else 1)) else 0) + closingWeight l v.2

/-- The turnbacks at the first `n` external crossings. -/
def exteriorState (n : ℕ) (p : Bool) (v : (closing (P := P) (k := k) o n p).SpectatorState) :
    List Bool := closingState o p (List.finRange n) v

/-- The weight of the first `n` external crossings. -/
def exteriorWeight (n : ℕ) (v : (closing (P := P) (k := k) o n true).SpectatorState) :
    SweepWeight := closingWeight o (List.finRange n) v

/-- The crossings with the strands of the braid, above the braid. The signs continue those of the
first `n` external crossings. -/
def wordAbove (β : List (Fin n × Bool)) : List (SweepLetter (Fin (n + 2))) :=
  externalRow n n.bodd ++ braidBefore β

/-- The crossings with the strands of the braid, below the braid. -/
def wordBelow (β : List (Fin n × Bool)) : List (SweepLetter (Fin (n + 2))) :=
  braidAfter β ++ externalRow n n.bodd

/-- The front diagram of a word, with the closing strands. -/
def closedFront (w : List (SweepLetter (Fin (n + 2)))) : Diagram P k Empty :=
  (closing o n true).plug (frontWord (alternatingSides o) w)

/-- The back diagram of a word, with the closing strands. -/
def closedBack (w : List (SweepLetter (Fin (n + 2)))) : Diagram P k Empty :=
  (closing o n false).plug (backWord (alternatingSides o) w)

/-- The corresponding resolutions of the front and back diagrams (MWW Definition 3.7). -/
def closedMatch (w : List (SweepLetter (Fin (n + 2)))) :
    (closedFront (P := P) (k := k) o w).Match (closedBack o w) :=
  (closingMatch o n).plug (wordMatch (alternatingSides o) w)

/-- The weight of a resolution, from all `2 n + 1` external crossings. -/
def closedWeight (w : List (SweepLetter (Fin (n + 2)))) :
    (closedFront (P := P) (k := k) o w).complex.X.ι → SweepWeight :=
  SweepAgreement.placedWeight (closing o n true) (frontWord (alternatingSides o) w)
    (exteriorWeight o n) (wordWeight (alternatingSides o) w)

/-- The composite of the front RIII maps in (3.1). -/
def frontSweep (β : List (Fin n × Bool)) :
    (closedFront (P := P) (k := k) o (wordAbove β)).complex ⟶
      (closedFront o (wordBelow β)).complex :=
  (closing o n true).map (braidSweep o n.bodd β).front

/-- The composite of the back RIII maps in (3.1). -/
def backSweep (β : List (Fin n × Bool)) :
    (closedBack (P := P) (k := k) o (wordAbove β)).complex ⟶
      (closedBack o (wordBelow β)).complex :=
  (closing o n false).map (braidSweep o n.bodd β).back

/-- **MWW Corollary 3.14** (lines 695–701). The composite RIII maps of the front and back sweeps are
filtered, and agree in equal external degree up to the turnbacks at every second external
crossing. -/
theorem sweep_agreement (β : List (Fin n × Bool)) :
    SweepAgreement (closedMatch o (wordAbove β)) (closedMatch o (wordBelow β))
      (frontSweep (P := P) (k := k) o β) (backSweep o β) (closedWeight o (wordAbove β))
      (closedWeight o (wordBelow β)) :=
  (braidSweep o n.bodd β).agree.place (closingMatch o n) (exteriorWeight o n)

/-- The front RIII maps preserve the resolutions of the first `n` external crossings
(MWW lines 723–726). -/
theorem frontSweep_preserves (β : List (Fin n × Bool)) :
    Preserves (fun i => exteriorState (P := P) (k := k) o n true
        ((closing o n true).spectatorState _ i))
      (fun i => exteriorState o n true ((closing o n true).spectatorState _ i))
      (frontSweep o β).f :=
  ((closing o n true).map_preserves_spectator (braidSweep o n.bodd β).front).postcomp
    (exteriorState o n true)

/-- The back RIII maps preserve the resolutions of the first `n` external crossings
(MWW lines 723–726). -/
theorem backSweep_preserves (β : List (Fin n × Bool)) :
    Preserves (fun i => exteriorState (P := P) (k := k) o n false
        ((closing o n false).spectatorState _ i))
      (fun i => exteriorState o n false ((closing o n false).spectatorState _ i))
      (backSweep o β).f :=
  ((closing o n false).map_preserves_spectator (braidSweep o n.bodd β).back).postcomp
    (exteriorState o n false)

end ExoticS4.Gl2.Tangle.SweepAround
