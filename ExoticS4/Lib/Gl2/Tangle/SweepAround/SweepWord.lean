/- Words of external and internal crossings in the sweep. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.StrandCrossing
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.SweepAgreement

/-!
# Words of external and internal crossings

In the sweep the moving strand passes in front of or behind a braid (MWW (3.1)). The external
crossings are positive in the front diagram and negative in the back diagram. The internal crossings
are the same in both (MWW Definitions 3.5–3.7, lines 446–495). A word of such crossings gives a
front and a back diagram with matched resolutions, and a weight for each resolution.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv MovieTool Vertical

/-- The crossings of the sweep. The signs of the sweep count the turnbacks at every second external
crossing. -/
inductive CrossingKind
  | external (counted : Bool)
  | internal (positive : Bool)

/-- A crossing of two strands in the sweep. -/
structure SweepLetter (C : Type) where
  /-- The first strand. -/
  fst : C
  /-- The second strand. -/
  snd : C
  ne : fst ≠ snd
  /-- Whether the crossing is external or internal. -/
  kind : CrossingKind

namespace CrossingKind

/-- The sign of the crossing in the front diagram. -/
def front : CrossingKind → Bool
  | external _ => true
  | internal r => r

/-- The sign of the crossing in the back diagram. -/
def back : CrossingKind → Bool
  | external _ => false
  | internal r => r

/-- The weight of a resolution. A turnback at an external crossing has external degree `1` in the
front diagram and `-1` in the back diagram. -/
def weight : CrossingKind → Bool → SweepWeight
  | external counted, true => (1, -1, .ofMul (if counted then -1 else 1))
  | external _, false => 0
  | internal _, _ => 0

end CrossingKind

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} {C : Type} [Fintype C] [DecidableEq C]

/-- The crossing in the front diagram. -/
def SweepLetter.front (x : SweepLetter C) : Diagram P k C := strandCrossing x.ne x.kind.front

/-- The crossing in the back diagram. -/
def SweepLetter.back (x : SweepLetter C) : Diagram P k C := strandCrossing x.ne x.kind.back

variable (s : C → Bool)

/-- The front diagram of a word, from top to bottom. -/
def frontWord : List (SweepLetter C) → Diagram P k C
  | [] => strandsDiagram
  | x :: w => stack s x.front (frontWord w)

/-- The back diagram of a word. -/
def backWord : List (SweepLetter C) → Diagram P k C
  | [] => strandsDiagram
  | x :: w => stack s x.back (backWord w)

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The resolutions of the front and back crossing. -/
def SweepLetter.change (x : SweepLetter C) : (x.front (P := P) (k := k)).Match x.back :=
  match x with
  | ⟨_, _, h, .external _⟩ => strandChange h
  | ⟨_, _, _, .internal _⟩ => .refl _

theorem SweepLetter.change_sameParity (x : SweepLetter C) :
    (x.change (P := P) (k := k)).SameParity := by
  obtain ⟨_, _, h, _ | _⟩ := x
  · exact strandChange_sameParity h
  · exact .refl _

/-- The weight of a resolution of a crossing. -/
def SweepLetter.weight (x : SweepLetter C) (i : (x.front (P := P) (k := k)).complex.X.ι) :
    SweepWeight := x.kind.weight (turnback x.ne x.kind.front i)

/-- The resolutions of the front and back diagrams of a word (MWW Definition 3.7). -/
def wordMatch : (w : List (SweepLetter C)) → (frontWord (P := P) (k := k) s w).Match (backWord s w)
  | [] => .refl _
  | x :: w => stackMatch s x.change (wordMatch w)

theorem wordMatch_sameParity : (w : List (SweepLetter C)) →
    (wordMatch (P := P) (k := k) s w).SameParity
  | [] => .refl _
  | x :: w => x.change_sameParity.stack s (wordMatch_sameParity w)

/-- The weight of a resolution of a word. -/
def wordWeight : (w : List (SweepLetter C)) →
    (frontWord (P := P) (k := k) s w).complex.X.ι → SweepWeight
  | [], _ => 0
  | x :: w, i => x.weight (P := P) (k := k) i.1 + wordWeight w i.2

/-- Front and back maps between words which agree in equal external degree. -/
structure SweepMap (P : Pigments R) (k : Type) [CommRing k] [Algebra k R]
    (w w' : List (SweepLetter C)) where
  /-- The map between the front diagrams. -/
  front : (frontWord (P := P) (k := k) s w).complex ⟶ (frontWord s w').complex
  /-- The map between the back diagrams. -/
  back : (backWord (P := P) (k := k) s w).complex ⟶ (backWord s w').complex
  agree : SweepAgreement (wordMatch s w) (wordMatch s w') front back (wordWeight s w)
    (wordWeight s w')

namespace SweepMap
variable {s}

/-- The identity of a word. -/
def id (w : List (SweepLetter C)) : SweepMap s P k w w :=
  ⟨𝟙 _, 𝟙 _, .ofSameEntries (SameEntries.id _) (Preserves.id _)⟩

/-- Maps between words compose. -/
def comp {w w' w'' : List (SweepLetter C)} (f : SweepMap s P k w w') (g : SweepMap s P k w' w'') :
    SweepMap s P k w w'' := ⟨f.front ≫ g.front, f.back ≫ g.back, f.agree.comp g.agree⟩

/-- A map between words, below another crossing. -/
def cons (x : SweepLetter C) {w w' : List (SweepLetter C)} (f : SweepMap s P k w w') :
    SweepMap s P k (x :: w) (x :: w') where
  front := (DiagramContext.close (boundary s) (.reglue (sumComm C C) (.right x.front .hole))).map
    f.front
  back := (DiagramContext.close (boundary s) (.reglue (sumComm C C) (.right x.back .hole))).map
    f.back
  agree := f.agree.place (.close (boundary s) (.reglue (sumComm C C) (.right x.change .hole)))
    fun i => x.weight (P := P) (k := k) i.1

/-- A map between words, below a word. -/
def append : (u : List (SweepLetter C)) → {w w' : List (SweepLetter C)} → SweepMap s P k w w' →
    SweepMap s P k (u ++ w) (u ++ w')
  | [], _, _, f => f
  | x :: u, _, _, f => (append u f).cons x

end SweepMap

end ExoticS4.Gl2.Tangle.SweepAround
