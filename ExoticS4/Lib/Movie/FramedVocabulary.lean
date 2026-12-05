/-
Framed movie vocabulary on the existing gl₂ endpoints (F l.582–601, 1272–1283).
-/
module

public import ExoticS4.Lib.Movie.FramedDiagram

/-!
# Frozen interface for framed, oriented local movie templates

The additional event families are planar isotopy, Reidemeister I–III and charted
labelled coupons. Birth, death and saddle use the existing `Morse` constructors.
Both directions of R1 and R2 are explicit. R3 reversal and every blue orientation,
over/under and support-disc variant belong to the supplied template family; a bare
tag does not construct such a template. A full twist is a change of framing, not an
additional framed-isotopy generator. Pole changes and movie moves compare presentations;
they are not elementary events of an ordinary movie.

`LocalTemplates` is an interface to be implemented by geometric constructions. Its
inhabitants must carry charts, orientation/normal-frame transport, unchanged exterior
and fixed collar data as specified in blueprint-movies.md. This file does not supply
that implementation or assert its existence. In particular, it does not instantiate
`Syntax.Presents`, `Syntax.Complete`, or a normalized Reidemeister map.

`FramedMovie.toAlgebra` translates the syntax to the **existing** parameterized
`Gl2.Tangle.Movie`, retaining exact algebraic endpoints and contexts. The resulting
map is the raw diagram map. Corrections to quantum shifts must be supplied when
constructing an evaluator for fixed geometric framings; erasure is not that theorem.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Gl2.Tangle CategoryTheory

/-- Direction of a Reidemeister I/II event. R3 templates have ordered endpoints,
so their time reversals are distinct instances of the same family. -/
inductive CreationDirection
  | create
  | remove
  deriving DecidableEq

namespace CreationDirection

/-- Change of self-writhe on creating or removing a curl of the given sign. -/
def writheChange (direction : CreationDirection) (sign : CrossingSign) : ℤ :=
  match direction with
  | .create => sign.value
  | .remove => -sign.value

end CreationDirection

/-- Both oriented R2 smoothing conventions in `Reidemeister/Two.lean` are required. -/
inductive StrandAlignment
  | parallel
  | antiparallel
  deriving DecidableEq

/-- Families of additional local templates; orientation and support data live in
the template, with its actual decorated endpoints. A coupon is never a Morse event. -/
inductive AdditionalKind (Label : Type*)
  | planarIsotopy
  | reidemeisterOne (sign : CrossingSign) (direction : CreationDirection)
  | reidemeisterTwo (alignment : StrandAlignment) (direction : CreationDirection)
  | reidemeisterThree
  | coupon (label : Label)

variable {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k : Type*}

/-- A component identification that respects every fixed physical boundary point. -/
structure ComponentTransport {C : Type} {B : DiagramBoundary C}
    (D E : FramedDiagram P k B) where
  /-- Actual component labels are transported, not silently identified. -/
  component : Fin D.decoration.components ≃ Fin E.decoration.components
  /-- Endpoint germs stay on the same transported component. -/
  boundary : ∀ p, component (D.decoration.boundaryComponent p) =
    E.decoration.boundaryComponent p

/-- Numerical rule for planar isotopy and R2/R3: both the self-writhe and the
normal correction are unchanged on each transported component. -/
structure BlackboardTransport {C : Type} {B : DiagramBoundary C}
    (D E : FramedDiagram P k B) extends ComponentTransport D E where
  /-- Mixed crossings cancel in R2 and never enter a component's self-writhe. -/
  writhe : ∀ i, E.ledger.writhe (component i) = D.ledger.writhe i
  /-- No normal framing change is hidden in these moves. -/
  correction : ∀ i, E.ledger.correction (component i) = D.ledger.correction i

/-- Numerical rule for a fixed-framing R1 event, in either time direction.
Its geometric template must also realize this compensating normal twist. -/
structure CurlTransport {C : Type} {B : DiagramBoundary C}
    (D E : FramedDiagram P k B) (sign : CrossingSign) (direction : CreationDirection)
    extends ComponentTransport D E where
  /-- The unique component on which the curl is changed. -/
  active : Fin D.decoration.components
  /-- A curl changes only the active component's blackboard self-writhe. -/
  writhe : ∀ i, E.ledger.writhe (component i) = D.ledger.writhe i +
    if i = active then direction.writheChange sign else 0
  /-- The correction changes by the opposite amount. -/
  correction : ∀ i, E.ledger.correction (component i) = D.ledger.correction i -
    if i = active then direction.writheChange sign else 0

namespace CurlTransport

/-- The enforced R1 rule preserves the recorded normal framing componentwise. -/
theorem total_preserved {C : Type} {B : DiagramBoundary C}
    {D E : FramedDiagram P k B} {sign : CrossingSign} {direction : CreationDirection}
    (h : CurlTransport D E sign direction) (i : Fin D.decoration.components) :
    E.ledger.total (h.component i) = D.ledger.total i := by
  simp [FrameLedger.total, h.writhe, h.correction, sub_eq_add_neg,
    add_comm, add_left_comm, add_assoc]

end CurlTransport

namespace BlackboardTransport

/-- Planar isotopy and the R2/R3 rule also preserve each recorded normal framing. -/
theorem total_preserved {C : Type} {B : DiagramBoundary C}
    {D E : FramedDiagram P k B} (h : BlackboardTransport D E)
    (i : Fin D.decoration.components) :
    E.ledger.total (h.component i) = D.ledger.total i := by
  simp [FrameLedger.total, h.writhe, h.correction]

end BlackboardTransport

/-- Mandatory component-framing bookkeeping for each additional event family.
Coupons can change topology and instead require framing extension in their actual
labelled geometric model; they are not given an isotopy component bijection. -/
def AdditionalFraming {C : Type} {B : DiagramBoundary C} {Label : Type*}
    (kind : AdditionalKind Label) (D E : FramedDiagram P k B) : Type :=
  match kind with
  | .planarIsotopy => BlackboardTransport D E
  | .reidemeisterOne sign direction => CurlTransport D E sign direction
  | .reidemeisterTwo _ _ => BlackboardTransport D E
  | .reidemeisterThree => BlackboardTransport D E
  | .coupon _ => Unit

/-- A presented exterior together with a specified rule for extending decoration.
No planarity, fixed-collar or normal-frame certificate is implicit in this record. -/
structure FramedContext {C C' : Type} (P : Gl2.Pigments R) (k : Type*)
    (B : DiagramBoundary C) (B' : DiagramBoundary C') where
  /-- The actual one-hole algebraic context. -/
  algebra : Gl2.Tangle.DiagramContext P k C C'
  /-- Component/crossing/framing bookkeeping after insertion into the exterior. -/
  decorate : ∀ D : FramedDiagram P k B, DiagramDecoration B' (algebra.plug D.diagram)

namespace FramedContext

/-- Insertion preserves the algebraic context definitionally. -/
def plug {C C' : Type} {B : DiagramBoundary C} {B' : DiagramBoundary C'}
    (H : FramedContext P k B B') (D : FramedDiagram P k B) : FramedDiagram P k B' :=
  ⟨H.algebra.plug D.diagram, H.decorate D⟩

end FramedContext

/-- Required template interface, with no asserted instance. In a geometric instance:
`additional` supplies the entire oriented/framed local model, `morse` identifies
the supplied Morse matrix with its oriented/framed local chart, and `exterior`
certifies insertion in a genuinely unchanged exterior with protected collars. -/
structure LocalTemplates (P : Gl2.Pigments R) (k : Type*) (Label : Type*) where
  /-- All blue orientations, chart variants and time reversals of the named families. -/
  additional : {C : Type} → (B : DiagramBoundary C) → AdditionalKind Label →
    FramedDiagram P k B → FramedDiagram P k B → Type*
  /-- A geometric certificate on an actual `Morse` endpoint pair. -/
  morse : {C : Type} → (B : DiagramBoundary C) →
    (D E : FramedDiagram P k B) → Morse D.diagram E.diagram → Type*
  /-- The boundary word, all collars and the exterior framing are respected. -/
  exterior : {C C' : Type} → {B : DiagramBoundary C} → {B' : DiagramBoundary C'} →
    FramedContext P k B B' → Type*

variable {Label : Type*}

/-- A local template includes its required numerical rule as well as the independent
geometric model. Neither field is filled by a choice of a chain equivalence. -/
structure AdditionalTemplate (T : LocalTemplates P k Label) {C : Type}
    (B : DiagramBoundary C) (kind : AdditionalKind Label) (D E : FramedDiagram P k B) where
  /-- Enforced component and framing convention for this family. -/
  framing : AdditionalFraming kind D E
  /-- Oriented framed geometric chart, fixed exterior and collar certificate. -/
  model : T.additional B kind D E

/-- Additional algebraic events retain the original template and its exact decorated
endpoints. R-map workers can evaluate each template using its chosen chart variant;
no map is selected from an admitted existence theorem. -/
inductive TemplateEvent (T : LocalTemplates P k Label) :
    {C : Type} → Gl2.Tangle.Diagram P k C → Gl2.Tangle.Diagram P k C → Type _
  | additional {C : Type} {B : DiagramBoundary C} {D E : FramedDiagram P k B}
      (kind : AdditionalKind Label) (model : AdditionalTemplate T B kind D E) :
      TemplateEvent T D.diagram E.diagram

/-- Finite decorated movies. The local template data are supplied explicitly; this
syntax makes no claim that every geometric filling admits such a movie. -/
inductive FramedMovie (T : LocalTemplates P k Label) :
    {C : Type} → {B : DiagramBoundary C} → FramedDiagram P k B →
      FramedDiagram P k B → Type _
  | identity {C : Type} {B : DiagramBoundary C} (D : FramedDiagram P k B) :
      FramedMovie T D D
  | morse {C : Type} {B : DiagramBoundary C} {D E : FramedDiagram P k B}
      (m : Morse D.diagram E.diagram) (model : T.morse B D E m) : FramedMovie T D E
  | additional {C : Type} {B : DiagramBoundary C} {D E : FramedDiagram P k B}
      (kind : AdditionalKind Label) (model : AdditionalTemplate T B kind D E) : FramedMovie T D E
  | then {C : Type} {B : DiagramBoundary C} {D E F : FramedDiagram P k B} :
      FramedMovie T D E → FramedMovie T E F → FramedMovie T D F
  | inContext {C C' : Type} {B : DiagramBoundary C} {B' : DiagramBoundary C'}
      (H : FramedContext P k B B') (exterior : T.exterior H)
      {D E : FramedDiagram P k B} :
      FramedMovie T D E → FramedMovie T (H.plug D) (H.plug E)

namespace FramedMovie

variable {T : LocalTemplates P k Label}

/-- Forget geometric certificates using the original movie constructors. This is a
recursive definition, without a new algebraic diagram language or a choice of maps. -/
def toAlgebra {C : Type} {B : DiagramBoundary C} {D E : FramedDiagram P k B} :
    FramedMovie T D E → Gl2.Tangle.Movie (TemplateEvent T) D.diagram E.diagram
  | .identity D => .identity D.diagram
  | .morse m _ => .morse m
  | .additional kind model => .event (.additional kind model)
  | .then m n => .then m.toAlgebra n.toAlgebra
  | .inContext H _ m => .inContext H.algebra m.toAlgebra

/-- Concatenation keeps the exact shared endpoint. -/
theorem toAlgebra_then {C : Type} {B : DiagramBoundary C} {D E F : FramedDiagram P k B}
    (m : FramedMovie T D E) (n : FramedMovie T E F) :
    (m.then n).toAlgebra = m.toAlgebra.then n.toAlgebra := rfl

/-- The decorated exterior translates to the actual existing one-hole context. -/
theorem toAlgebra_inContext {C C' : Type} {B : DiagramBoundary C} {B' : DiagramBoundary C'}
    (H : FramedContext P k B B') (hH : T.exterior H)
    {D E : FramedDiagram P k B} (m : FramedMovie T D E) :
    (FramedMovie.inContext H hH m).toAlgebra = .inContext H.algebra m.toAlgebra := rfl

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Evaluate the erased movie with supplied explicit additional maps. This evaluates
the stored raw algebraic shifts; it does not infer their geometric normalization. -/
def rawMap (eventMap : ∀ {C : Type} {D E : Gl2.Tangle.Diagram P k C},
    TemplateEvent T D E → (D.complex ⟶ E.complex))
    {C : Type} {B : DiagramBoundary C} {D E : FramedDiagram P k B}
    (m : FramedMovie T D E) : D.diagram.complex ⟶ E.diagram.complex :=
  m.toAlgebra.map eventMap

/-- The adapter preserves recursive evaluation of concatenation on the nose. -/
theorem rawMap_then (eventMap : ∀ {C : Type} {D E : Gl2.Tangle.Diagram P k C},
    TemplateEvent T D E → (D.complex ⟶ E.complex))
    {C : Type} {B : DiagramBoundary C} {D E F : FramedDiagram P k B}
    (m : FramedMovie T D E) (n : FramedMovie T E F) :
    (m.then n).rawMap eventMap = m.rawMap eventMap ≫ n.rawMap eventMap := rfl

end FramedMovie

namespace CurlEndpoints

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The actual positive/negative raw curl diagrams used by the R-map worker.
The circle smoothing is oriented for either curl, as in F l.1281–1282. -/
def source (sign : CrossingSign) : Gl2.Tangle.Diagram P k Unit :=
  match sign with
  | .positive => .close FoamCat.curlEmb
      (.positive FoamCat.swapArcs false true Bool.false_ne_true)
  | .negative => .close FoamCat.curlEmb
      (.negative FoamCat.twoArcs false true Bool.false_ne_true)

/-- Removal lands in the shifted strand, not the unshifted raw diagram. Shift `n`
is F's `q^(-n)`; a normal correction has not yet been applied to either endpoint. -/
def target (sign : CrossingSign) : Gl2.Tangle.Diagram P k Unit :=
  .flat (FoamCat.curlStrand.shiftBy sign.value)

/-- The actual raw target complex is concentrated in homological degree zero. -/
theorem target_complex (sign : CrossingSign) :
    (target (P := P) (k := k) sign).complex =
      Cx.single (FoamCat.curlStrand.shiftBy sign.value) 0 := rfl

/-- Exact agreement with the existing positive/negative curl complexes. -/
theorem source_complex (sign : CrossingSign) :
    (source (P := P) (k := k) sign).complex =
      (match sign with | .positive => FoamCat.posCurl | .negative => FoamCat.negCurl) := by
  cases sign <;> rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- If a curl contributes raw shift `s`, a compensating correction `c-s` leaves
total shift `c`. This is only the shift arithmetic, not the geometric R1 theorem. -/
theorem compensated_shift {C : Type} (X : FoamCat P k C) (s c : ℤ) :
    (X.shiftBy s).shiftBy (c - s) = X.shiftBy c := by
  simp [FoamCat.shiftBy, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]

end CurlEndpoints

end ExoticS4.Movie
