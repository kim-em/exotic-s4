/- Time reversal of the actual invertible movie events (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Placement
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM4

/-!
# Time reversal of Reidemeister clips

R1/R2 and all six compatible braid-sign R3 clips, including placements and
concatenations, have a computed reversed movie whose map is the specified homotopy
inverse. Morse events are excluded:
a birth/death is not a homotopy equivalence. Adjoint formulas for Morse events
require the contravariant degree conventions, not this inverse theorem.
Bent/rotated R3 variants and arbitrary geometric isotopies remain separate.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.Gl2.Tangle
open CategoryTheory
variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

namespace Cx.HEquiv
variable {A : Type*} [Category A] [Preadditive A] {K L : Cx A}

/-- The inverse of an equivalence is determined up to honest homotopy. -/
theorem inverse_unique (e : Cx.HEquiv K L) (g : L ⟶ K)
    (h : Cx.Homotopic (e.hom ≫ g) (𝟙 K)) : Cx.Homotopic e.inv g := by
  simpa only [Category.id_comp, Category.comp_id] using
    (h.comp_right e.inv).symm.trans
      (show Cx.Homotopic (e.inv ≫ e.hom ≫ g) (𝟙 L ≫ g) from by
        simpa only [Category.assoc] using e.inv_hom.comp_left g)

/-- Equal forward maps up to homotopy give equal inverse maps, with scalar +1. -/
theorem inv_homotopic (e f : Cx.HEquiv K L) (h : Cx.Homotopic e.hom f.hom) :
    Cx.Homotopic e.inv f.inv :=
  e.inverse_unique f.inv ((h.comp_left f.inv).trans f.hom_inv)

end Cx.HEquiv

namespace ReidemeisterEvent

/-- Reverse the actual local Reidemeister event, keeping its exact raw endpoints. -/
def reverse {C : Type} {D E : Diagram P k C} : ReidemeisterEvent D E → ReidemeisterEvent E D
  | .r1PositiveRemove => .r1PositiveInsert
  | .r1PositiveInsert => .r1PositiveRemove
  | .r1NegativeRemove => .r1NegativeInsert
  | .r1NegativeInsert => .r1NegativeRemove
  | .r2AntiparallelRemove => .r2AntiparallelInsert
  | .r2AntiparallelInsert => .r2AntiparallelRemove
  | .r2ParallelRemove => .r2ParallelInsert
  | .r2ParallelInsert => .r2ParallelRemove
  | .r3NegativeForward => .r3NegativeBackward
  | .r3NegativeBackward => .r3NegativeForward
  | .r3PositiveForward => .r3PositiveBackward
  | .r3PositiveBackward => .r3PositiveForward
  | .r3MixedForward p q => .r3MixedBackward p q
  | .r3MixedBackward p q => .r3MixedForward p q

/-- The event reversal is involutive at the syntactic level. -/
@[simp] theorem reverse_reverse {C : Type} {D E : Diagram P k C}
    (e : ReidemeisterEvent D E) : e.reverse.reverse = e := by cases e <;> rfl

/-- Every named event and its named reverse compose to positive identity. -/
theorem map_reverse_comp {C : Type} {D E : Diagram P k C} :
    (e : ReidemeisterEvent D E) → Cx.Homotopic (e.map ≫ e.reverse.map) (𝟙 D.complex)
  | .r1PositiveRemove => map_positiveCurlRoundTrip
  | .r1PositiveInsert => .of_eq map_positiveRoundTrip
  | .r1NegativeRemove => map_negativeCurlRoundTrip
  | .r1NegativeInsert => .of_eq map_negativeRoundTrip
  | .r2AntiparallelRemove => Movie.MM4.antiparallel_comparison
  | .r2AntiparallelInsert => .of_eq map_antiparallelRoundTrip
  | .r2ParallelRemove => map_parallelBigonRoundTrip
  | .r2ParallelInsert => .of_eq map_parallelRoundTrip
  | .r3NegativeForward => map_negativeR3LeftRoundTrip
  | .r3NegativeBackward => map_negativeR3RightRoundTrip
  | .r3PositiveForward => map_positiveR3LeftRoundTrip
  | .r3PositiveBackward => map_positiveR3RightRoundTrip
  | .r3MixedForward p q => map_mixedR3LeftRoundTrip p q
  | .r3MixedBackward p q => map_mixedR3RightRoundTrip p q

/-- An explicit equivalence containing exactly the event and reversed-event maps. -/
def timeEquiv {C : Type} {D E : Diagram P k C} (e : ReidemeisterEvent D E) :
    Cx.HEquiv D.complex E.complex where
  hom := e.map
  inv := e.reverse.map
  hom_inv := map_reverse_comp e
  inv_hom := by simpa only [reverse_reverse] using map_reverse_comp e.reverse

end ReidemeisterEvent

/-- The invertible Reidemeister fragment of movies, retaining all contexts. The fragment is
explicit so no invertibility premise is smuggled in for Morse events. -/
inductive ReversibleClip : {C : Type} → Diagram P k C → Diagram P k C → Type _
  | identity {C : Type} (D : Diagram P k C) : ReversibleClip D D
  | event {C : Type} {D E : Diagram P k C} : ReidemeisterEvent D E → ReversibleClip D E
  | then {C : Type} {D E F : Diagram P k C} :
      ReversibleClip D E → ReversibleClip E F → ReversibleClip D F
  | inContext {C C' : Type} (H : DiagramContext P k C C') {D E : Diagram P k C} :
      ReversibleClip D E → ReversibleClip (H.plug D) (H.plug E)

namespace ReversibleClip

/-- Forget only the fragment witness; retain the actual movie events. -/
def toMovie {C : Type} {D E : Diagram P k C} :
    ReversibleClip D E → Movie (ReidemeisterEvent (P := P) (k := k)) D E
  | .identity D => .identity D
  | .event e => .event e
  | .then m n => .then m.toMovie n.toMovie
  | .inContext H m => .inContext H m.toMovie

/-- Reverse time, including the order of concatenated clips. -/
def reverse {C : Type} {D E : Diagram P k C} : ReversibleClip D E → ReversibleClip E D
  | .identity D => .identity D
  | .event e => .event e.reverse
  | .then m n => .then n.reverse m.reverse
  | .inContext H m => .inContext H m.reverse

/-- The explicit composite equivalence, using PR #222 for each placement. -/
def equiv {C : Type} {D E : Diagram P k C} :
    ReversibleClip D E → Cx.HEquiv D.complex E.complex
  | .identity D => .refl D.complex
  | .event e => e.timeEquiv
  | .then m n => m.equiv.trans n.equiv
  | .inContext H m => H.mapHEquiv m.equiv

/-- Evaluation is the forward map of this computed equivalence. -/
theorem map_eq_hom {C : Type} {D E : Diagram P k C} (m : ReversibleClip D E) :
    m.toMovie.map ReidemeisterEvent.map = m.equiv.hom := by
  induction m with
  | identity D => rfl
  | event e => rfl
  | «then» m n hm hn => simp only [toMovie, Movie.map, hm, hn, equiv, Cx.HEquiv.trans]
  | inContext H m hm => simp only [toMovie, Movie.map, hm, equiv, DiagramContext.mapHEquiv]

/-- The reversed *movie* evaluates to the specified inverse, on the original complexes. -/
theorem reverse_map_eq_inv {C : Type} {D E : Diagram P k C} (m : ReversibleClip D E) :
    m.reverse.toMovie.map ReidemeisterEvent.map = m.equiv.inv := by
  induction m with
  | identity D => rfl
  | event e => rfl
  | «then» m n hm hn => simp only [reverse, toMovie, Movie.map, hm, hn, equiv, Cx.HEquiv.trans]
  | inContext H m hm => simp only [reverse, toMovie, Movie.map, hm, equiv, DiagramContext.mapHEquiv]

/-- Time reversal is a homotopy inverse, with scalar +1 in both orders. -/
theorem map_reverse_homotopic {C : Type} {D E : Diagram P k C} (m : ReversibleClip D E) :
    Cx.Homotopic (m.toMovie.map ReidemeisterEvent.map ≫
      m.reverse.toMovie.map ReidemeisterEvent.map) (𝟙 D.complex) := by
  simpa only [reverse_map_eq_inv m, map_eq_hom m] using m.equiv.hom_inv

/-- The reverse order gives the positive target identity as well. -/
theorem reverse_map_homotopic {C : Type} {D E : Diagram P k C} (m : ReversibleClip D E) :
    Cx.Homotopic (m.reverse.toMovie.map ReidemeisterEvent.map ≫
      m.toMovie.map ReidemeisterEvent.map) (𝟙 E.complex) := by
  simpa only [reverse_map_eq_inv m, map_eq_hom m] using m.equiv.inv_hom

/-- A proved comparison between invertible clips remains true after reversing
both clips. This uses their computed inverses, not matrix transposition. -/
theorem reverse_comparison {C : Type} {D E : Diagram P k C} (m n : ReversibleClip D E)
    (h : Cx.Homotopic (m.toMovie.map ReidemeisterEvent.map)
      (n.toMovie.map ReidemeisterEvent.map)) :
    Cx.Homotopic (m.reverse.toMovie.map ReidemeisterEvent.map)
      (n.reverse.toMovie.map ReidemeisterEvent.map) := by
  simpa only [reverse_map_eq_inv] using m.equiv.inv_homotopic n.equiv
    (show Cx.Homotopic m.equiv.hom n.equiv.hom from by
      simpa only [map_eq_hom] using h)

end ReversibleClip
end ExoticS4.Gl2.Tangle
