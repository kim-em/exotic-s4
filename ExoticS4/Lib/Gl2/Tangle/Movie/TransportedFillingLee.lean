/- Signed comparison under transport of labelled fillings (F l.1302–1306, 1351–1354). -/
module

public import ExoticS4.Lib.Gl2.Tangle.OutsideBraidHom
public import ExoticS4.Lib.Movie.SignedBallArrow

/-!
# The signed comparison on actual labelled fillings

The ball atlas compares readings of a filling and its image under the ambient
motion, including its labelled balls. The signed evaluator supplies each local
comparison. After identifying the two rounded slide composites with their own
Lee readings, matching Hom detection lifts the comparison to the polynomial
theory.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace ExoticS4.Movie.SignedBallEvaluator

open Gl2.Tangle
open scoped Manifold ContDiff

universe u v w
variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {S : Syntax.{0, w} (Filling H X o c)}
  {A : Type u} [Category.{v} A] [Preadditive A] {K L : Cx A}
  {ι : Type w} {B : ι → BallReadingContext S}

/-- A finite chain of signed local moves compares the evaluated arrows in
their common endpoint complexes (F l.599–605, 1272–1302). -/
theorem read_homotopic_of_moves (evaluator : SignedBallEvaluator S K L)
    {m n : S.Presentation} (moves : Relation.EqvGen S.step m n) :
    Cx.Homotopic (evaluator.read m) (evaluator.read n) :=
  Relation.EqvGen.rec
    (motive := fun p q _ => Cx.Homotopic (evaluator.read p) (evaluator.read q))
    (fun p q h =>
      let ⟨_, _, _, _, _, _, comparison, reference⟩ := evaluator.compare p q h
      comparison.homotopic reference)
    (fun p => .refl (evaluator.read p))
    (fun _ _ _ h => h.symm)
    (fun _ _ _ _ _ h₁ h₂ => h₁.trans h₂)
    moves

/-- A signed ball evaluator compares arbitrary presentations of isotopic
labelled fillings in their common endpoint complexes (F l.1302–1306). -/
theorem read_homotopic_of_isotopic (evaluator : SignedBallEvaluator S K L)
    (atlas : BallMovieAtlas B) {F G : Filling H X o c} {m n : S.Presentation}
    (hm : S.represents m F) (hn : S.represents n G) (motion : F.Isotopic G) :
    Cx.Homotopic (evaluator.read m) (evaluator.read n) :=
  evaluator.read_homotopic_of_moves (atlas.complete m n F G hm hn motion)

/-- Carrying the entire filling and its dependent labels along the specified
motion preserves the signed homotopy class (F l.1302–1306). -/
theorem read_homotopic_of_move (evaluator : SignedBallEvaluator S K L)
    (atlas : BallMovieAtlas B) (F : Filling H X o c) (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X)
    {m n : S.Presentation} (hm : S.represents m F) (hn : S.represents n (move F Φ)) :
    Cx.Homotopic (evaluator.read m) (evaluator.read n) :=
  evaluator.read_homotopic_of_isotopic atlas hm hn (isotopic_move F Φ)

end ExoticS4.Movie.SignedBallEvaluator

namespace ExoticS4.Gl2.Tangle.BraidReduction

open ExoticS4.Movie

universe w
variable {R RLee k : Type} [CommRing R] [CommRing RLee] [CommRing k]
  [Algebra k R] [Algebra k RLee] [Invertible (2 : R)] [Invertible (2 : RLee)]
  {P : Pigments R} {C : Type} [Fintype C] [DecidableEq C]
  {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {S : Syntax.{0, w} (Filling H X o c)}
  {ι : Type w} {B : ι → BallReadingContext S}
  {D E : Diagram P k C} {a b : Arc P k C}

local notation "Read[" φ "]" => Cx.map (FoamCat.readSpecialization P φ)

/-- Lift the signed comparison of the two transported fillings from the Lee
fiber. The geometric signed evaluator and atlas are named inputs. Each
slide composite has its own rounded-boundary comparison with the evaluator
(F l.1294–1306, 1351–1354). -/
theorem homotopic_of_signed_fillings (φ : R →ₐ[k] RLee)
    (hT : Transcendental k P.teeVal) (hLee : φ P.teeVal = 1)
    (hScalar : Function.Injective (algebraMap k RLee))
    {s t : ℤ} (left : BraidReduction D (.flat (MatchingModel.obj P a s)))
    (right : BraidReduction E (.flat (MatchingModel.obj P b t))) {f g : D.complex ⟶ E.complex}
    (signedEvaluator : SignedBallEvaluator S (Read[φ].obj D.complex) (Read[φ].obj E.complex))
    (atlas : BallMovieAtlas B) {F G : Filling H X o c} {m n : S.Presentation}
    (hm : S.represents m F) (hn : S.represents n G) (motion : F.Isotopic G)
    (roundedLeft : Cx.Homotopic (Read[φ].map f) (signedEvaluator.read m))
    (roundedRight : Cx.Homotopic (Read[φ].map g) (signedEvaluator.read n)) :
    Cx.Homotopic f g :=
  BraidReduction.homotopic_of_lee φ hT hLee hScalar left right
    (roundedLeft.trans ((signedEvaluator.read_homotopic_of_isotopic atlas hm hn motion).trans
      roundedRight.symm))

end ExoticS4.Gl2.Tangle.BraidReduction
