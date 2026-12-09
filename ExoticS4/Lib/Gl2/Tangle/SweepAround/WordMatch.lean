/- The match of the front and back RIII words at each crossing. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.ThreeCrossings

/-!
# The front and back RIII words, matched at each crossing

The front and back words of an RIII move differ by the signs of the two external crossings. The
match of their resolutions at each crossing (MWW Definition 3.7) is the one used in the comparison
of the RIII maps.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv MovieTool Vertical ReidemeisterThree
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- Stacks of matched three-strand diagrams are matched. -/
def threeMatch {D D' E E' : Diagram P k (Fin 3)} (m : D.Match D') (l : E.Match E') :
    (ReidemeisterThree.stack D E).Match (ReidemeisterThree.stack D' E') :=
  ((m.tensor l).reglue _).close _

/-- The front and back words before the move, matched at each crossing. -/
def sourceMatch (r : Bool) : (signedWord (P := P) (k := k) false true true r).Match
    (signedWord false false false r) :=
  threeMatch (threeMatch (crossingChange false true) (crossingChange true true))
    (.refl (Movie.MM6.braidCrossing false r))

/-- The front and back words after the move, matched at each crossing. -/
def targetMatch (r : Bool) : (signedWord (P := P) (k := k) true r true true).Match
    (signedWord true r false false) :=
  threeMatch (threeMatch (.refl (Movie.MM6.braidCrossing true r)) (crossingChange false true))
    (crossingChange true true)

private theorem source_label (r : Bool) (x : SweepResolution) :
    (sourceMatch (P := P) (k := k) r).index (sweepResolutionIndex false true true r x) =
      sweepResolutionIndex false false false r x := by
  obtain ⟨⟨a, b⟩, c⟩ := x
  cases r <;> cases a <;> cases b <;> cases c <;> rfl

private theorem target_label (r : Bool) (x : SweepResolution) :
    (targetMatch (P := P) (k := k) r).index (sweepResolutionIndex true r true true x) =
      sweepResolutionIndex true r false false x := by
  obtain ⟨⟨a, b⟩, c⟩ := x
  cases r <;> cases a <;> cases b <;> cases c <;> rfl

theorem sourceMatch_index (r : Bool) : (sourceMatch (P := P) (k := k) r).index =
    (signedWordMatch false true true r false false r).index := by
  refine Equiv.ext fun i => ?_
  obtain ⟨x, rfl⟩ := (sweepResolutionEquiv false true true r).surjective i
  exact (source_label r x).trans (congrArg (sweepResolutionEquiv false false false r)
    ((sweepResolutionEquiv false true true r).symm_apply_apply x)).symm

theorem targetMatch_index (r : Bool) : (targetMatch (P := P) (k := k) r).index =
    (signedWordMatch true r true true r false false).index := by
  refine Equiv.ext fun i => ?_
  obtain ⟨x, rfl⟩ := (sweepResolutionEquiv true r true true).surjective i
  exact (target_label r x).trans (congrArg (sweepResolutionEquiv true r false false)
    ((sweepResolutionEquiv true r true true).symm_apply_apply x)).symm

/-- The match keeps the labels of the arcs. -/
private def KeepsArcs {C : Type} {X Y : Diagram P k C} (m : X.Match Y) : Prop :=
  ∀ i, ∃ h : (X.complex.X.X i).E = (Y.complex.X.X (m.index i)).E, (m.web i).arc = Equiv.cast h

private theorem sumCongr_cast {A A' B B' : Type} (h : A = A') (h' : B = B') :
    sumCongr (Equiv.cast h) (Equiv.cast h') = Equiv.cast (congrArg₂ Sum h h') := by
  subst h h'
  exact Equiv.ext fun x => by rcases x with x | x <;> rfl

private theorem KeepsArcs.three {D D' E E' : Diagram P k (Fin 3)} {m : D.Match D'} {l : E.Match E'}
    (hm : KeepsArcs m) (hl : KeepsArcs l) : KeepsArcs (threeMatch m l) := fun i => by
  obtain ⟨h, e⟩ := hm i.1
  obtain ⟨h', e'⟩ := hl i.2
  exact ⟨congrArg₂ Sum h h', (congrArg₂ sumCongr e e').trans (sumCongr_cast h h')⟩

private theorem keepsArcs_refl {C : Type} (X : Diagram P k C) : KeepsArcs (.refl X) :=
  fun _ => ⟨rfl, rfl⟩

private theorem keepsArcs_crossingChange (w p : Bool) :
    KeepsArcs (crossingChange (P := P) (k := k) w p) := by
  cases w <;> cases p <;> intro i <;> cases i <;> exact ⟨rfl, rfl⟩

private theorem keepsArcs_signedWordMatch (w p q r p' q' r' : Bool) :
    KeepsArcs (signedWordMatch (P := P) (k := k) w p q r p' q' r') := fun i =>
  ⟨(congrArg FoamCat.E (sweepResolutionEquiv_obj w p q r i)).trans
    (congrArg FoamCat.E (sweepResolutionIndex_obj w p' q' r' _)).symm,
    Equiv.ext fun _ => cast_cast _ _ _⟩

/-- Matches with the same bijection of resolutions are equal if both keep the arcs. -/
private theorem KeepsArcs.ext {C : Type} {X Y : Diagram P k C} {m l : X.Match Y}
    (hm : KeepsArcs m) (hl : KeepsArcs l) (h : m.index = l.index) : m = l := by
  obtain ⟨f, u⟩ := m
  obtain ⟨g, v⟩ := l
  obtain rfl : f = g := h
  refine congrArg (Diagram.Match.mk f) (funext fun i => ?_)
  obtain ⟨_, e⟩ := hm i
  obtain ⟨_, e'⟩ := hl i
  have a : (u i).arc = (v i).arc := e.trans e'.symm
  revert a
  generalize u i = x
  generalize v i = y
  intro a
  cases x
  cases y
  cases a
  rfl

/-- Before the move, the match at each crossing is the match of the signed words. -/
theorem sourceMatch_eq (r : Bool) : sourceMatch (P := P) (k := k) r =
    signedWordMatch false true true r false false r :=
  KeepsArcs.ext (((keepsArcs_crossingChange false true).three
    (keepsArcs_crossingChange true true)).three (keepsArcs_refl _))
    (keepsArcs_signedWordMatch _ _ _ _ _ _ _) (sourceMatch_index r)

/-- After the move, the match at each crossing is the match of the signed words. -/
theorem targetMatch_eq (r : Bool) : targetMatch (P := P) (k := k) r =
    signedWordMatch true r true true r false false :=
  KeepsArcs.ext (((keepsArcs_refl _).three (keepsArcs_crossingChange false true)).three
    (keepsArcs_crossingChange true true)) (keepsArcs_signedWordMatch _ _ _ _ _ _ _)
    (targetMatch_index r)

end ExoticS4.Gl2.Tangle.SweepAround
