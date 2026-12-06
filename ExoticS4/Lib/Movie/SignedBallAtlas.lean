/- Signed descent across actual labelled ball readings (F l.578–605, 1272–1302). -/
module

public import ExoticS4.Lib.Movie.SignedBallArrow
public import ExoticS4.Lib.Movie.PoleReadingChain

/-!
# Signed ball atlas

A signed move carries a comparison to the signed reference maps in a common
endpoint chart. We use signed moves to compare readings of a filling with its
original enumeration. A change of enumeration between two fillings instead
requires the Koszul coefficient of the actual bijection.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open CategoryTheory Gl2.Tangle

universe u v w
variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {S : Syntax.{0, w} (Filling H X o c)}
  {A : Type u} [Category.{v} A] [Preadditive A] {K L : Cx A}

/-- A signed reference comparison in the actual common endpoint complexes
(F l.1272–1302). -/
def SignedReferencePair (f g : K ⟶ L) : Prop :=
  ∃ (U V : Cx A) (source : K ≅ U) (target : L ≅ V) (left right : U ⟶ V),
    Gl2.Tangle.Movie.SignedEvaluatorComparison source target f g left right Cx.Homotopic ∧
      Cx.Homotopic left right

/-- Keep the ambient movie language and retain only moves with a signed
reference comparison (F l.599–605). -/
def Syntax.signedMoves (S : Syntax.{0, w} (Filling H X o c))
    (read : S.Presentation → (K ⟶ L)) : Syntax.{0, w} (Filling H X o c) :=
  { S with step := fun m n => S.step m n ∧ SignedReferencePair (read m) (read n) }

/-- A geometric reading context retains its chart, ordinary slices, data of
labelled inputs and exterior in the restricted language (F l.587–601). -/
def BallReadingContext.signedMoves (b : BallReadingContext S)
    (read : S.Presentation → (K ⟶ L)) : BallReadingContext (S.signedMoves read) where
  chart := b.chart
  collars := b.collars
  boundary_in_collars := b.boundary_in_collars
  productPatches := b.productPatches
  ordinaryProfiles := b.ordinaryProfiles
  compatible := b.compatible
  adapted := b.adapted
  realizesSlice := b.realizesSlice
  localStep := b.localStep

/-- The signed evaluator on the certified language uses the reference pair
attached to the move (F l.1272–1302). -/
def Syntax.signedEvaluator (S : Syntax.{0, w} (Filling H X o c))
    (read : S.Presentation → (K ⟶ L)) : SignedBallEvaluator (S.signedMoves read) K L where
  read := read
  compare := fun _ _ h => h.2

/-- A chain of certified moves compares the two maps without erasing their
signs (F l.599–605, 1272–1302). -/
theorem Syntax.signedClass_eq_of_moves (S : Syntax.{0, w} (Filling H X o c))
    (read : S.Presentation → (K ⟶ L)) {m n : S.Presentation}
    (h : Relation.EqvGen (S.signedMoves read).step m n) :
    Quot.mk Cx.Homotopic (read m) = Quot.mk Cx.Homotopic (read n) :=
  (S.signedMoves read).eval_eq_of_moves (fun p => Quot.mk Cx.Homotopic (read p))
    (fun _ _ step => (S.signedEvaluator read).class_eq_of_step step) h

/-- Transport an actual labelled ball along the GM.4 pole placement. The
local comparisons take the framed band supplied by GM.4 and the two relative
readings of the same filling. The subdivision composes the signed moves
without a global signed evaluator on the ambient syntax (F l.590–605). -/
theorem BallReadingContext.signedMoves_of_poleReading
    (evaluate : S.Presentation → (K ⟶ L)) {F : Filling H X o c} (i : Fin F.n)
    (P : PolePlacement (⊤ : TopologicalSpace.Opens ℝ)) (p : LinkPole (F.link i))
    (hAvoid : ∀ t, (P.pole p.point t : E4) ∉ linkSupport (F.link i))
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsClosed C)
    (hExterior : ∀ (t : (⊤ : TopologicalSpace.Opens ℝ)) (x : p.support),
      P.project p.point (t, PolePlacement.spherePoint p x) ∉ C)
    (B : unitInterval → BallReadingContext S) (hF : ∀ t, (B t).admissible F)
    (read : ∀ t, (B t).syntaxIn.Presentation)
    (hRead : ∀ t, (B t).syntaxIn.represents (read t) ⟨F, hF t⟩)
    {overlap : Set (unitInterval × unitInterval)} (hOpen : IsOpen overlap)
    (hDiag : ∀ t, (t, t) ∈ overlap)
    (compare : ∀ a b, (∀ t ∈ Set.Icc a b, (a, t) ∈ overlap) → P.BandTransport p a b C →
      (B a).syntaxIn.represents (read a) ⟨F, hF a⟩ →
      (B b).syntaxIn.represents (read b) ⟨F, hF b⟩ →
      Relation.EqvGen (S.signedMoves evaluate).step (read a).val (read b).val) :
    Relation.EqvGen (S.signedMoves evaluate).step (read 0).val (read 1).val :=
  let ⟨_, _, _, _, _, _, _, chain⟩ := BallReadingContext.exists_poleReading_chain
    (S := S.signedMoves evaluate) i P p hAvoid hC hExterior
    (fun t => (B t).signedMoves evaluate) hF read hRead hOpen hDiag compare
  chain

/-- Signed comparison data for presentations of one actual filling, with its
original labelled inputs in their original enumeration. The geometric atlas
supplies existence. The recut and overlap witnesses compare evaluations with
that enumeration fixed (F l.203–206, 585–605). -/
structure SignedBallAtlas {ι : Type w} (B : ι → BallReadingContext S)
    (read : S.Presentation → (K ⟶ L)) : Prop where
  /-- The geometric coverage of readings, including the ordinary geometry. -/
  geometry : BallMovieAtlas B
  /-- Bring a presentation to an atlas chart while preserving its signed evaluation. -/
  recut : ∀ {m F}, S.represents m F → ∃ (i : ι) (hF : (B i).admissible F)
    (p : (B i).syntaxIn.Presentation), (B i).syntaxIn.represents p ⟨F, hF⟩ ∧
      Relation.EqvGen (S.signedMoves read).step m p.val
  /-- Compare two chart readings of one filling, including the transport of its sphere links. -/
  overlap : ∀ {i j F} {hi : (B i).admissible F} {hj : (B j).admissible F}
    {p : (B i).syntaxIn.Presentation} {q : (B j).syntaxIn.Presentation},
    (B i).syntaxIn.represents p ⟨F, hi⟩ → (B j).syntaxIn.represents q ⟨F, hj⟩ →
      Relation.EqvGen (S.signedMoves read).step p.val q.val

namespace SignedBallAtlas

variable {ι : Type w} {B : ι → BallReadingContext S} {read : S.Presentation → (K ⟶ L)}
    (atlas : SignedBallAtlas B read)
include atlas

/-- Signed recuts and a signed overlap compare any two presentations of the
same actual labelled filling (F l.585–605). -/
theorem compareReadings {F : Filling H X o c} {m n : S.Presentation}
    (hm : S.represents m F) (hn : S.represents n F) :
    Relation.EqvGen (S.signedMoves read).step m n :=
  let ⟨_, _, p, hp, hmp⟩ := atlas.recut hm
  let ⟨_, _, q, hq, hnq⟩ := atlas.recut hn
  .trans _ p.val _ hmp (.trans _ q.val _ (atlas.overlap hp hq) (.symm _ _ hnq))

/-- Read the signed arrow of a filling in its prescribed endpoint complexes
using the geometric atlas (F l.578–605, 1294–1302). -/
def arrow (F : Filling H X o c) : Quot (Cx.Homotopic (K := K) (L := L)) :=
  Quot.mk _ (read (atlas.geometry.presents F).choose)

/-- Every presentation of the filling gives the same signed arrow in the
specified endpoint complexes (F l.585–605, 1294–1302). -/
theorem arrow_of_represents {F : Filling H X o c} {m : S.Presentation}
    (hm : S.represents m F) : atlas.arrow F = Quot.mk Cx.Homotopic (read m) :=
  S.signedClass_eq_of_moves read (atlas.compareReadings (atlas.geometry.presents F).choose_spec hm)

end SignedBallAtlas

end ExoticS4.Movie
