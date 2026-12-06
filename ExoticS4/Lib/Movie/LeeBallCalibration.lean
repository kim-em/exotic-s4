module

public import ExoticS4.Lib.Gl2.Tangle.MatchingBend
public import ExoticS4.Lib.Movie.GeneratedLee
public import ExoticS4.Lib.Movie.LeeOrientationSum
public import ExoticS4.Lib.Movie.LinkCharts
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.StdBasis

/-!
# Calibration of signed Lee ball readings

A comparison on spanning input labels determines the marked ball operation
on the generated Lee modules. The cup and cap of the movie adjunction
then compare each bent slide with its independently signed ball reading
(F l.1294–1306, 1351–1354).
-/

@[expose] public noncomputable section

open CategoryTheory

namespace ExoticS4.Movie.SignedSphericalMovies

open Gl2 Gl2.Tangle
open scoped TensorProduct

variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
  [Invertible (2 : R)] [Invertible (2 : S)] {P : Pigments R} {Event : Type}
  {T : LocalTemplates P ℚ Event} {B : DiagramBoundary Empty}
  {realizes : SphericalLinkRealization P ℚ B} {G : SphericalMovieGeometry T B realizes}
  (M : SignedSphericalMovies G) (φ : R →ₐ[ℚ] S) (hLee : φ P.teeVal = 1)

/-- The coordinate basis indexed by all reversals of the given orientations
of the actual link components (F l.1294–1306, Ren–Willis Prop. 2.8(5)). -/
def orientationBasis (ℓ : FramedLink) :
    Module.Basis (LeeFilling.LinkComponent ℓ → Bool) ℚ (LeeFilling.Label ℓ) :=
  letI := finite_connectedComponents_linkSupport ℓ
  Pi.basisFun ℚ _

/-- Compare the two signed ball operations on arbitrary actual labels once
they agree on products of the canonical orientation labels. The exterior
and incoming split states are supplied independently. The empty tensor
tests the nullary ball by the same statement (F l.1294–1303). -/
theorem generatedLeeBall_eq_of_orientations {source target : FramedLink}
    (F : BallFilling LeeFilling.Label target) (exterior : SphericalCobordism source target)
    (states : (⨂[ℚ] i, LeeFilling.Label (F.link i)) →ₗ[ℚ]
      (generatedLeeComplex φ hLee (G.diagram source).diagram).H)
    (mark : LeeFilling.Label target ≃ₗ[ℚ]
      (generatedLeeComplex φ hLee (G.diagram target).diagram).H)
    (reading : ∀ v : (i : Fin F.n) → LeeFilling.LinkComponent (F.link i) → Bool,
      mark (LeeFilling.operation F (fun i => orientationBasis (F.link i) (v i))) =
        M.generatedLeeCobordism φ hLee exterior
          (states (⨂ₜ[ℚ] i, orientationBasis (F.link i) (v i)))) :
    mark (LeeFilling.evaluate F) =
      M.generatedLeeCobordism φ hLee exterior (states (⨂ₜ[ℚ] i, F.label i)) := by
  let geometric := mark.toLinearMap.compMultilinearMap (LeeFilling.operation F)
  let signed := (M.generatedLeeCobordism φ hLee exterior ∘ₗ states).compMultilinearMap
    (PiTensorProduct.tprod ℚ)
  have comparison : geometric = signed :=
    MultilinearMap.ext_of_span_eq_top (fun i => (orientationBasis (F.link i)).span_eq) reading
  exact DFunLike.congr_fun comparison F.label

end ExoticS4.Movie.SignedSphericalMovies

namespace ExoticS4.Gl2.Tangle.Cx

universe u

variable {k : Type} [CommRing k] {A : Type u}
  [Category.{0} A] [Preadditive A] [Linear k A] {K L : Cx A}
  {V : Type} [AddCommGroup V] [Module k V]
  {Closed Open : Type*} [Category Closed] [Category Open]
  {cup : Closed ⥤ Open} {cap : Open ⥤ Closed} (adj : cup ⊣ cap)
  (vac : Closed) (web : Open)
  (closedCoord : V ≃ (vac ⟶ cap.obj web))
  (bend : (homComplex₀ (k := k) K L).H →ₗ[k] V)

/-- With the cup fixed by the signed open movie, identifying a candidate ball
with the bent class is equivalent to reading the signed cap on that ball.
This is the adjunction test used in the meridional calibration of
F l.1296–1303 and in the Lee slide of F l.1351–1354. -/
theorem rounded_class_eq_iff_cap {f : K ⟶ L} {openClass : cup.obj vac ⟶ web}
    {ball : V}
    (cup_reading : closedCoord (bend (chainClass₀ f)) = adj.unit.app vac ≫ cap.map openClass) :
    bend (chainClass₀ f) = ball ↔
      cup.map (closedCoord ball) ≫ adj.counit.app web = openClass := by
  rw [← adj.eq_unit_comp_map_iff openClass (closedCoord ball), ← cup_reading,
    closedCoord.apply_eq_iff_eq, eq_comm]

/-- The signed cap identifies the bent class with independent ball evaluation
(F l.1296–1303, 1351–1354). -/
theorem rounded_class_eq_of_cup_cap {f : K ⟶ L} {openClass : cup.obj vac ⟶ web}
    {ball : V}
    (cup_reading : closedCoord (bend (chainClass₀ f)) = adj.unit.app vac ≫ cap.map openClass)
    (cap_reading : cup.map (closedCoord ball) ≫ adj.counit.app web = openClass) :
    bend (chainClass₀ f) = ball :=
  (rounded_class_eq_iff_cap adj vac web closedCoord bend cup_reading).mpr cap_reading

end ExoticS4.Gl2.Tangle.Cx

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
local notation "Bend[" φ ", " left ", " right "]" => MatchingModel.matchingBend φ left right

/-- Compute the two rounded slide comparisons from the separate signed cup
and cap readings at the two ends of the motion. The marked ball movie
provides the cap reading of each transported filling. The signed isotopy
compares the fillings and the matching reductions detect the result before
specialization (F l.1294–1306, 1351–1354). -/
theorem homotopic_of_signed_rounded_caps (φ : R →ₐ[k] RLee)
    (hT : Transcendental k P.teeVal) (hLee : φ P.teeVal = 1)
    (hScalar : Function.Injective (algebraMap k RLee))
    {s t : ℤ} (left : BraidReduction D (.flat (MatchingModel.obj P a s)))
    (right : BraidReduction E (.flat (MatchingModel.obj P b t))) {f g : D.complex ⟶ E.complex}
    (evaluator : SignedBallEvaluator S (Read[φ].obj D.complex) (Read[φ].obj E.complex))
    (atlas : BallMovieAtlas B) {F G : Filling H X o c} {m n : S.Presentation}
    (hm : S.represents m F) (hn : S.represents n G) (motion : F.Isotopic G)
    {Closed Open : Type*} [Category Closed] [Category Open]
    {cup : Closed ⥤ Open} {cap : Open ⥤ Closed} (adj : cup ⊣ cap)
    (vac : Closed) (web : Open)
    (closedCoord : (SignedSphericalMovies.leeVacuumHom φ
      (.flat (MatchingModel.roundedMatching a b))).H ≃ (vac ⟶ cap.obj web))
    (openCoord : (Cx.homComplex₀ (k := k) (Read[φ].obj D.complex)
      (Read[φ].obj E.complex)).H ≃ (cup.obj vac ⟶ web))
    (cupLeft : closedCoord (Bend[φ, left, right] (Cx.chainClass₀ (Read[φ].map f))) =
      adj.unit.app vac ≫ cap.map (openCoord (Cx.chainClass₀ (Read[φ].map f))))
    (cupRight : closedCoord (Bend[φ, left, right] (Cx.chainClass₀ (Read[φ].map g))) =
      adj.unit.app vac ≫ cap.map (openCoord (Cx.chainClass₀ (Read[φ].map g))))
    {ballLeft ballRight : (SignedSphericalMovies.leeVacuumHom φ
      (.flat (MatchingModel.roundedMatching a b))).H}
    (markLeft : Bend[φ, left, right] (Cx.chainClass₀ (evaluator.read m)) = ballLeft)
    (markRight : Bend[φ, left, right] (Cx.chainClass₀ (evaluator.read n)) = ballRight)
    (capLeft : cup.map (closedCoord ballLeft) ≫ adj.counit.app web =
      openCoord (Cx.chainClass₀ (Read[φ].map f)))
    (capRight : cup.map (closedCoord ballRight) ≫ adj.counit.app web =
      openCoord (Cx.chainClass₀ (Read[φ].map g))) :
    Cx.Homotopic f g :=
  let bend := Bend[φ, left, right]
  homotopic_of_rounded_classes φ hT hLee hScalar left right evaluator atlas hm hn motion
    (.flat (MatchingModel.roundedMatching a b)) bend
    (MatchingModel.matchingBend_injective φ left right).injOn
    ((Cx.rounded_class_eq_of_cup_cap adj vac web closedCoord bend cupLeft capLeft).trans
      markLeft.symm)
    ((Cx.rounded_class_eq_of_cup_cap adj vac web closedCoord bend cupRight capRight).trans
      markRight.symm)

end ExoticS4.Gl2.Tangle.BraidReduction
