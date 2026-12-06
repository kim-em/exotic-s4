/- GM planar-isotopy witnesses for finite recuts (F l.582–601, 1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Recut
public import ExoticS4.Lib.Movie.FramedVocabulary

/-!
# Keep geometric paths with the computed recut cylinder

`PlanarRecut` pairs a finite algebraic program with a witness of the frozen GM
`AdditionalKind.planarIsotopy`. Its evaluator uses only the finite program, never
a caller-supplied chain isomorphism. The witness remains in the actual event and
therefore in the movie, rather than being erased to an assertion of existence.

This is an adapter to `LocalTemplates`, whose actual geometric implementation is
still open. It constructs neither that implementation nor a planar path from
finite successor tables. In a geometric implementation the witness must contain
the actual path, embeddings, protected ends, blue arrows and full framing data of
blueprint-movies.md §6.1. Numerical `BlackboardTransport` alone is insufficient.
See astra-gm3.md, discussion of planar paths and Carter–Rieger–Saito §§3.3–3.4.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open CategoryTheory Gl2.Tangle

variable {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)] {Label : Type}

/-- A finite recut with its independent geometric witness, using exactly the GM
planar-isotopy kind of PR #179. No arbitrary algebraic iso is a field. -/
structure PlanarRecut (T : LocalTemplates P k Label) {C : Type}
    (B : DiagramBoundary C) (D E : FramedDiagram P k B) where
  /-- Explicit arc/subdivision and cut data, with proved signed-edge compatibility. -/
  algebra : MovieTool.Recut D.diagram E.diagram
  /-- The actual framed, boundary-fixed geometric template; retain its chosen path. -/
  geometry : AdditionalTemplate T B .planarIsotopy D E

/-- Extend the existing algebraic Reidemeister family by *witnessed* presentation
changes. The old Reidemeister-only fragment, including #299, is unchanged. -/
inductive RecutEvent (T : LocalTemplates P k Label) :
    {C : Type} → Gl2.Tangle.Diagram P k C → Gl2.Tangle.Diagram P k C → Type _
  | reidemeister {C : Type} {D E : Gl2.Tangle.Diagram P k C}
      (e : ReidemeisterEvent D E) : RecutEvent T D E
  | planarIsotopy {C : Type} {B : DiagramBoundary C} {D E : FramedDiagram P k B}
      (r : PlanarRecut T B D E) : RecutEvent T D.diagram E.diagram

namespace RecutEvent

variable {T : LocalTemplates P k Label}

/-- R events use the original matrices. A recut uses its computed finite cylinder,
while the event retains the original geometric path witness. -/
def map {C : Type} {D E : Gl2.Tangle.Diagram P k C} :
    RecutEvent T D E → (D.complex ⟶ E.complex)
  | .reidemeister e => e.map
  | .planarIsotopy r => r.algebra.iso.hom

end RecutEvent

namespace PlanarRecut

variable {T : LocalTemplates P k Label} {C : Type} {B : DiagramBoundary C}
  {D E : FramedDiagram P k B}

/-- Insert the full witnessed recut, not just its endpoint chain map, into Movie. -/
def toMovie (r : PlanarRecut T B D E) :
    Gl2.Tangle.Movie (RecutEvent T) D.diagram E.diagram := .event (.planarIsotopy r)

/-- The witnessed movie evaluates to the cylinder computed from the finite recut. -/
theorem map_toMovie (r : PlanarRecut T B D E) :
    r.toMovie.map RecutEvent.map = r.algebra.iso.hom := rfl

/-- The same stored geometric template uses precisely the frozen framed vocabulary. -/
def toFramedMovie (r : PlanarRecut T B D E) : FramedMovie T D E :=
  .additional .planarIsotopy r.geometry

/-- Concatenation computes the composition and keeps both chosen path witnesses. -/
theorem map_then {F : FramedDiagram P k B}
    (r : PlanarRecut T B D E) (s : PlanarRecut T B E F) :
    (r.toMovie.then s.toMovie).map RecutEvent.map =
      (r.algebra.then s.algebra).iso.hom := rfl

/-- A witnessed recut's cylinder can be placed in every existing algebraic exterior.
A geometric exterior still requires the independent GM collar/support witness. -/
theorem map_inContext {C' : Type} (H : DiagramContext P k C C')
    (r : PlanarRecut T B D E) :
    (Gl2.Tangle.Movie.inContext H r.toMovie).map RecutEvent.map =
      (MovieTool.Recut.inContext H r.algebra).iso.hom := rfl

end PlanarRecut
end ExoticS4.Movie
