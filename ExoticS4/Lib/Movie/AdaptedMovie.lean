/-
Adapted surface movie input for GM.3's reader (F l.587-601, 698-713).
-/
module

public import ExoticS4.Lib.Movie.SlabRealization
public import ExoticS4.Lib.Movie.FramedVocabulary

/-!
# Adapted surface movies

GM.2 supplies finite ordered regular/Morse slabs, simultaneous relative ambient
products and framed Morse-template realizations. GM.3 supplies projected readings
on regular slabs, retaining actual paths through the template models. This module
assembles those inputs into the frozen `FramedMovie` language with exact shared
decorated endpoints. It constructs no projection strata and asserts no existence
of the missing relative product or template certificates.

`MovieTrace` is a supplied geometric interpretation of the frozen syntax. Its
construction, relative gluing and compatibility with fillings remain obligations;
`readMovie` is not a definition of geometric isotopy or of a movie-move relation.
Coupons require separate charted pieces and are deliberately excluded from regular
slabs. This interface alone does not assert presentation of arbitrary cut pieces.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set TauCeti Gl2.Tangle
open scoped Manifold ContDiff Topology

variable {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
  {T : LocalTemplates P k Label} {C₀ : Type} {B : DiagramBoundary C₀}

namespace FramedMovie

/-- Only the existing planar-isotopy and Reidemeister constructors occur on a
regular slab. A coupon needs its own labelled chart; it cannot pass this test. -/
def IsRegular {C : Type} {B : DiagramBoundary C} {D E : FramedDiagram P k B} :
    FramedMovie T D E → Prop
  | .identity _ => True
  | .morse .. => False
  | .additional kind _ => match kind with | .coupon _ => False | _ => True
  | .then m n => m.IsRegular ∧ n.IsRegular
  | .inContext _ _ m => m.IsRegular

end FramedMovie

/-- The Morse index of the actual frozen constructor, using ascending height. -/
def frozenMorseIndex {D E : Gl2.Tangle.Diagram P k C₀} : Morse D E → ℕ
  | .birth _ => 0
  | .death _ => 2
  | .saddle .. => 1

variable (T) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A supplied geometric interpretation, chosen independently of the sheet being
read. It must implement actual oriented/framed templates, paths and exteriors.
There is no asserted instance, and an arbitrary trace does not prove presentation. -/
structure MovieTrace where
  /-- The full geometric defining germ assigned to a movie on this height band. -/
  trace : {C : Type} → {B : DiagramBoundary C} →
    (a b : ℝ) → {D E : FramedDiagram P k B} → FramedMovie T D E →
      SurfaceData (SlabSpace V)

variable {T V}
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [IsManifold I ∞ M] [T2Space M]

/-- F l.587-598: a finite relative adapted reading of an actual embedded sheet.
Every regular leaf retains its flow and spatial ambient product. Every Morse
leaf retains the intrinsic chart, exact frozen template and its framed ambient
realization. Append uses the same height and decorated diagram on both sides.
The sheet should have dimension two; this is enforced by `dimension` below. -/
inductive AdaptedMovie (I : ModelWithCorners ℝ E H) (G : MovieTrace T V) (f : M → ℝ)
    (e : M → SlabSpace V) (normal : SlabSpace V → E2) (C : Set V) :
    (a b : ℝ) → {C₀ : Type} → {B : DiagramBoundary C₀} →
      FramedDiagram P k B → FramedDiagram P k B → Type _
  | regular {a b : ℝ} {C₀ : Type} {B : DiagramBoundary C₀}
      {D E : FramedDiagram P k B} (hab : a ≤ b)
      (compact : IsCompact (f ⁻¹' Icc a b))
      (regular : ∀ s ∈ Icc a b, IsRegularValue I 𝓘(ℝ) f s)
      (flow : RegularSlabFlow I f a b)
      (product : RegularSlabProduct e normal flow C)
      (reading : FramedMovie T D E) (only_regular : reading.IsRegular)
      (realization : RelativeSlabRealization (G.trace a b reading)
        (embeddedSlab e normal f a b) (Set.univ ×ˢ C)) :
      AdaptedMovie I G f e normal C a b D E
  | morse {a b : ℝ} {C₀ C₁ : Type} {B₀ : DiagramBoundary C₀} {B₁ : DiagramBoundary C₁}
      {D E : FramedDiagram P k B₀}
      (slab : ElementaryMorseSlab I f a b)
      (event : Morse D.diagram E.diagram) (model : T.morse B₀ D E event)
      (index : manifoldMorseIndex I f slab.point = frozenMorseIndex event)
      (context : FramedContext P k B₀ B₁) (exterior : T.exterior context)
      (realization : RelativeSlabRealization
        (G.trace a b (.inContext context exterior (.morse event model)))
        (embeddedSlab e normal f a b) (Set.univ ×ˢ C)) :
      AdaptedMovie I G f e normal C a b (context.plug D) (context.plug E)
  | append {a m b : ℝ} {C₀ : Type} {B : DiagramBoundary C₀}
      {D E F : FramedDiagram P k B}
      (left : AdaptedMovie I G f e normal C a m D E)
      (right : AdaptedMovie I G f e normal C m b E F) :
      AdaptedMovie I G f e normal C a b D F

/-- The analytic input is one embedded surface band. The exact height and full
normal defining map are retained. The finite reading is further data, not an
existence consequence of this record or of scalar Morse regularity. -/
structure AdaptedSurfaceMovie [FiniteDimensional ℝ V] (G : MovieTrace T V) (a b : ℝ)
    {C₀ : Type} (B : DiagramBoundary C₀) (D₀ D₁ : FramedDiagram P k B) where
  /-- The actual height of the embedded surface sheet. -/
  height : M → ℝ
  smooth_height : ContMDiff I 𝓘(ℝ) ∞ height
  /-- The supplied jointly smooth embedding into height times spatial space. -/
  embedding : C^∞⟮I, M; slabModel V, SlabSpace V⟯
  embedded : Manifold.IsSmoothEmbedding I (slabModel V) ∞ embedding
  dimension : Module.finrank ℝ E = 2
  height_eq : ∀ x, (embedding x).1 = height x
  /-- The original ordered normal defining germ, including its framing. -/
  normal : SlabSpace V → E2
  compact : IsCompact (height ⁻¹' Icc a b)
  ambient_dimension : Module.finrank ℝ V = 3
  /-- The ambient orientation inducing the tangent-first surface orientation. -/
  orientation : TauCeti.Manifold.Orientation (slabModel V) (SlabSpace V) (Fin 4)
  normal_smooth : ∀ᶠ p in 𝓝ˢ (embedding '' (height ⁻¹' Icc a b)),
    ContMDiffAt (slabModel V) 𝓘(ℝ, E2) ∞ normal p
  normal_zero : ∀ x, height x ∈ Icc a b → normal (embedding x) = 0
  normal_regular : ∀ x, height x ∈ Icc a b →
    IsRegularPoint (slabModel V) 𝓘(ℝ, E2) normal (embedding x)
  normal_zeros : ∀ᶠ p in 𝓝ˢ (embedding '' (height ⁻¹' Icc a b)),
    p.1 ∈ Icc a b → normal p = 0 → p ∈ embedding '' (height ⁻¹' Icc a b)
  /-- The protected spatial region, fixed throughout its height cylinder. -/
  collars : Set V
  /-- The finite reading, with its actual flow paths and frozen templates. -/
  reading : AdaptedMovie I G height embedding normal collars a b D₀ D₁

/-- F l.587-598, 698-713: the outstanding geometric pasting adapter.
`Compatible` must check the actual seam collars/paths for this interpretation.
Shared decorated endpoints alone do not imply it. No instance is asserted. -/
structure SlabTracePasting (G : MovieTrace T V) (f : M → ℝ)
    (e : M → SlabSpace V) (normal : SlabSpace V → E2) (C : Set V) where
  /-- Physical seam compatibility for this geometric trace interpretation. -/
  Compatible : {C₀ : Type} → {B : DiagramBoundary C₀} →
    (a m b : ℝ) → {D E F : FramedDiagram P k B} →
      FramedMovie T D E → FramedMovie T E F → Prop
  /-- Construct a whole-band relative motion from compatible clip motions. -/
  paste : {C₀ : Type} → {B : DiagramBoundary C₀} →
    {a m b : ℝ} → {D E F : FramedDiagram P k B} →
    (left : FramedMovie T D E) → (right : FramedMovie T E F) →
    Compatible a m b left right →
    RelativeSlabRealization (G.trace a m left) (embeddedSlab e normal f a m) (univ ×ˢ C) →
    RelativeSlabRealization (G.trace m b right) (embeddedSlab e normal f m b) (univ ×ˢ C) →
    RelativeSlabRealization (G.trace a b (.then left right))
      (embeddedSlab e normal f a b) (univ ×ˢ C)

namespace AdaptedMovie

variable {G : MovieTrace T V} {f : M → ℝ} {e : M → SlabSpace V}
  {normal : SlabSpace V → E2} {C : Set V}

/-- GM.3 step 4: read the supplied projected strips and frozen Morse templates,
retaining their exact decorated endpoints and exteriors. -/
def readMovie {a b : ℝ} {D E : FramedDiagram P k B} :
    AdaptedMovie I G f e normal C a b D E → FramedMovie T D E
  | .regular _ _ _ _ _ reading _ _ => reading
  | .morse _ event model _ context exterior _ =>
      .inContext context exterior (.morse event model)
  | .append left right => .then left.readMovie right.readMovie

/-- The reader consumes the same intrinsic partition and its actual flows/charts. -/
def partition {a b : ℝ} {D E : FramedDiagram P k B} :
    AdaptedMovie I G f e normal C a b D E → IntrinsicSlabPartition I f a b
  | .regular hab hc hr flow _ _ _ _ => .regular hab hc hr flow
  | .morse slab _ _ _ _ _ _ => .elementary slab
  | .append left right => .append left.partition right.partition

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]

/-- Regular product motions retain their paths and full framed ambient realization
for GM.3's strip comparison, rather than being erased to endpoint identifications. -/
def regularProducts (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hheight : ∀ x, (e x).1 = f x)
    {a b : ℝ} {D E : FramedDiagram P k B} :
    AdaptedMovie I G f e normal C a b D E →
      List (Σ a b : ℝ, RelativeSlabRealization (lowerProduct e normal f a b)
        (embeddedSlab e normal f a b) (univ ×ˢ C))
  | .regular (a := a) (b := b) hab _ _ _ product _ _ _ =>
      [⟨a, b, product.realization hf hab hheight⟩]
  | .morse .. => []
  | .append left right => left.regularProducts hf hheight ++ right.regularProducts hf hheight

/-- Every join has the additional geometric compatibility required by the chosen
pasting adapter. This is an input to the global realization theorem. -/
def Compatible (J : SlabTracePasting G f e normal C)
    {a b : ℝ} {D E : FramedDiagram P k B} :
    AdaptedMovie I G f e normal C a b D E → Prop
  | .regular .. => True
  | .morse .. => True
  | .append (a := a) (m := m) (b := b) left right =>
      left.Compatible J ∧ right.Compatible J ∧
        J.Compatible a m b left.readMovie right.readMovie

/-- GM.3 step 4, conditional on actual relative pasting: the reading realizes the
whole embedded band through an ambient height-preserving motion with full germs.
This is not `Syntax.Presents`; existence of adapted data and compatible pasting
for arbitrary fillings/cut pieces remains to be constructed. -/
theorem readMovie_represents (J : SlabTracePasting G f e normal C)
    {a b : ℝ} {D E : FramedDiagram P k B} (A : AdaptedMovie I G f e normal C a b D E) :
    A.Compatible J → Nonempty (RelativeSlabRealization (G.trace a b A.readMovie)
      (embeddedSlab e normal f a b) (univ ×ˢ C)) :=
  match A with
  | .regular _ _ _ _ _ _ _ realization => fun _ => ⟨realization⟩
  | .morse _ _ _ _ _ _ realization => fun _ => ⟨realization⟩
  | .append left right => fun h =>
      (left.readMovie_represents J h.1).elim fun hl =>
        (right.readMovie_represents J h.2.1).elim fun hr =>
          ⟨J.paste left.readMovie right.readMovie h.2.2 hl hr⟩

/-- Reading a join is definitionally concatenation at its common decorated end. -/
theorem readMovie_append {a m b : ℝ} {D E F : FramedDiagram P k B}
    (left : AdaptedMovie I G f e normal C a m D E)
    (right : AdaptedMovie I G f e normal C m b E F) :
    (left.append right).readMovie = .then left.readMovie right.readMovie := rfl

/-- Every height is covered by an actual leaf of the reading's partition. -/
theorem covers {a b : ℝ} {D E : FramedDiagram P k B}
    (A : AdaptedMovie I G f e normal C a b D E) {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ q ∈ A.partition.intervals, t ∈ Icc q.1 q.2 := A.partition.covers ht

end AdaptedMovie

end ExoticS4.Movie
