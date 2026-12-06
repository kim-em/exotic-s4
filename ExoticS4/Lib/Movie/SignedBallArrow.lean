/-
Signed arrows of geometric ball readings (F l.578–605, 1272–1302).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.RecutRealization
public import ExoticS4.Lib.Gl2.Tangle.Movie.SignedEvaluator
public import ExoticS4.Lib.Movie.PoleReading
public import ExoticS4.Lib.Movie.ConnectingPoles

/-!
# Marked classes of signed ball movies

The arrow is a chain homotopy class of the signed evaluation in common endpoint
complexes. The supplied comparison for each geometric template uses the signed
reference maps in that chart.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open CategoryTheory Gl2.Tangle

universe u v w
variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {S : Syntax.{0, w} (Filling H X o c)}
  {A : Type u} [Category.{v} A] [Preadditive A] {K L : Cx A}

/-- The comparison takes place in the stated common endpoint chart and uses
the indicated signed references (F l.1272–1302). -/
structure SignedBallEvaluator (S : Syntax.{0, w} (Filling H X o c)) (K L : Cx A) where
  /-- The signed chain map of the chosen labelled movie. -/
  read : S.Presentation → (K ⟶ L)
  /-- Each geometric generator has a signed comparison in a common chart. -/
  compare : ∀ m n, S.step m n →
    ∃ (U V : Cx A) (source : K ≅ U) (target : L ≅ V) (left right : U ⟶ V),
      Gl2.Tangle.Movie.SignedEvaluatorComparison source target (read m) (read n)
        left right Cx.Homotopic ∧ Cx.Homotopic left right

namespace SignedBallEvaluator

variable (D : SignedBallEvaluator S K L)

/-- The comparison in the reference chart proves equality of the signed
homotopy classes of the two readings (F l.601–605). -/
theorem class_eq_of_step {m n : S.Presentation} (h : S.step m n) :
    Quot.mk Cx.Homotopic (D.read m) = Quot.mk Cx.Homotopic (D.read n) :=
  let ⟨_, _, _, _, _, _, comparison, reference⟩ := D.compare m n h
  Quot.sound (comparison.homotopic reference)

variable {ι : Type*} {B : ι → BallReadingContext S} (atlas : BallMovieAtlas B)

/-- The signed arrow of a geometric filling, using one atlas presentation
(F l.582–605). -/
def arrow (F : Filling H X o c) : Quot (Cx.Homotopic (K := K) (L := L)) :=
  Quot.mk _ (D.read (atlas.presents F).choose)

/-- Any presentation of this same geometric filling computes the same signed
arrow, with homotopy as the comparison in the common endpoints (F l.585–605). -/
theorem arrow_of_represents {F : Filling H X o c} {m : S.Presentation}
    (hm : S.represents m F) : D.arrow atlas F = Quot.mk Cx.Homotopic (D.read m) :=
  S.eval_eq_of_moves (fun p => Quot.mk Cx.Homotopic (D.read p))
    (fun _ _ h => D.class_eq_of_step h)
    (atlas.ball_complete _ _ F F (atlas.presents F).choose_spec hm (BallSupportedChange.refl F))

end SignedBallEvaluator

/-- A geometric path of oriented pole charts gives equality of the signed
readings once its transported reference pair is compared in the common
endpoint chart (F l.590–601, 1272–1302). -/
theorem signed_class_eq_of_poles {link : FramedLink} (p q : LinkPole link)
    (read : LinkPole link → (K ⟶ L))
    (compare : ∀ E : PolePlacement (⊤ : TopologicalSpace.Opens ℝ),
      (∀ (t : (⊤ : TopologicalSpace.Opens ℝ)) x, (t : ℝ) ≤ 0 → E.motion (t, x) = (t, x)) →
      (∀ (t : (⊤ : TopologicalSpace.Opens ℝ)) x, 1 ≤ (t : ℝ) → E.motion (t, x) =
        (t, (PolePlacement.quaternionRotation p.point q.point).unitSphereEquiv x)) →
      (∀ t, (E.pole p.point t : E4) ∉ linkSupport link) →
      ∃ (U V : Cx A) (source : K ≅ U) (target : L ≅ V) (left right : U ⟶ V),
        Gl2.Tangle.Movie.SignedEvaluatorComparison source target (read p) (read q)
          left right Cx.Homotopic ∧ Cx.Homotopic left right) :
    Quot.mk Cx.Homotopic (read p) = Quot.mk Cx.Homotopic (read q) :=
  let ⟨E, h₀, h₁, _, hdisj⟩ := p.exists_connectingPlacement q
  let ⟨_, _, _, _, _, _, comparison, reference⟩ := compare E h₀ h₁ hdisj
  Quot.sound (comparison.homotopic reference)

section StationaryRecut

variable {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)] {Label Color : Type}
  {T : LocalTemplates P k Label} {B : DiagramBoundary Color}
  {D E : FramedDiagram P k B} {n m : ℤ} {U V : Cx (FoamCat P k Color)}
  {r : MovieTool.CubeRecut U V}
  {evaluate : AdditionalTemplate T B .planarIsotopy D E → (U ⟶ V)}

/-- A stationary geometric recut has the class of its signed cylinder, at the
specified source and target shifts (F l.585–601). -/
theorem RecutRealization.signedArrow_eq (h : RecutRealization T D E n m r evaluate) :
    Quot.mk Cx.Homotopic (evaluate h.geometry) = Quot.mk Cx.Homotopic r.iso.hom :=
  Quot.sound h.cylinder

end StationaryRecut

end ExoticS4.Movie
