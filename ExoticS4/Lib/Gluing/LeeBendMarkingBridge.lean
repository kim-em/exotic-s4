/-
Lee-calibrated matching bends, Lee orientation-sum ball calibration comparison, and
`CalibratedArcGluingPackage` C3→C9 handoff (nodes C3, C5a, K.5b.lee.ball;
F Theorem 1.1, l.237–287, 1201–1231, 1294–1306, 1351–1354).
-/
module

public import ExoticS4.Lib.Gluing.ArcMovieFunctoriality
public import ExoticS4.Lib.Gluing.MultiInputKhovanovBridge
public import ExoticS4.Lib.Movie.LeeBallCalibration
public import ExoticS4.Lib.Movie.LeeGraft
public import ExoticS4.Lib.Movie.LeeRadialUnit
public import ExoticS4.Lib.Movie.LeeRelativeBall
public import ExoticS4.Paper.MeridionalBendCalibration

/-!
# Lee-calibrated matching bends and `GeometricBendMarking` assembly

This module connects `ArcDiskGluingInputs` (`ArcMovieFunctoriality`), `ofArcBend` /
`arcRoundShift` (`ArcBend`), `matchingBend` (`MatchingBend`), the unfiltered Lee orientation-sum
machinery (`LeeOrientationSum`, `LeeRadialUnit`, `LeeGraft`, `SphericalLee`, `LeeBallCalibration`),
and meridional bend calibration (`MeridionalBendCalibration`):

1. **`RoundedMovies.ofArcBend`, `LeeCalibratedBendInputs`, and matching-bend cup/cap homotopy**:
   constructs `MarkedMeridionalCut.RoundedMovies` and `MarkedMeridionalCut.GeometricBendMarking` on
   `ArcDiskGluingInputs.toDerivedGluingTheory` directly from spanning open matching-Hom generators,
   `ofArcBend` / `arcRoundShift = -m`, and the movie-adjunction cup/cap snake calibration
   (`Cx.rounded_class_eq_of_cup_cap`, `RoundedMovies.reads_of_snake`), automatically discharging
   sign rigidity (`GeometricBendMarking.opposite_fails`) at every matching `a : Matching m`. It
   also couples `MatchingModel.matchingBend_injective` and `matchingBend_chainClass` with
   `Cx.rounded_class_eq_of_cup_cap` and `Cx.homotopic_of_rounded_class_eq`.
2. **Lee orientation-sum calibration comparison (`LeeOrientationComparison`)**:
   proves tensor extensionality on canonical `orientationBasis` pure tensors
   (`piTensor_ext_orientationBasis`), connects `LeeFilling.operation`, `evaluate_of_isRadial`,
   `operation_graft_connected`, and `generatedLeeBall_eq_of_orientations` with
   `SignedBallMarking.cylinder`, `SignedBallMarking.reindex_ball`, `ClosedDiskMovies.op_cylinder`,
   and `piTensor_ext_linkGrade`, showing that agreement on canonical `orientationBasis` tensors
   forces equality of the Lee-specialized ball operator with the `ofArc` signed movie evaluation.
3. **`CalibratedArcGluingPackage` (C3→C9 handoff)**:
   packages `ArcDiskGluingInputs` together with `MarkedMeridionalCut.GeometricBendMarking` into a
   single C3→C9 handoff exporting `G : DerivedGluingTheory k`, `G.marking.cylinder`,
   `G.marking.reindex_ball`, `opposite_fails`, and `K : MarkedMeridionalCut.GeometricBendMarking G`
   (directly feeding C9's `SignedCutPlacement.bendMarking`), together with a Laurent char-0
   specialization and a `GeometricSplitMovieData` calibration constructor.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4

open CategoryTheory Gl2 Gl2.Tangle Movie MarkedMeridionalCut
open scoped TensorProduct Manifold ContDiff Topology

/-! ### Part 1: `RoundedMovies.ofArcBend`, `LeeCalibratedBendInputs`, and matching-bend snake -/

section MatchingBendSnake

namespace Gl2.Tangle.MatchingModel

open CategoryTheory Equiv Web
open ExoticS4.Movie

variable {R S k : Type} [CommRing R] [CommRing S] [CommRing k]
  [Algebra k R] [Algebra k S] [Invertible (2 : R)] [Invertible (2 : S)]
  {O : Type} [Fintype O] [DecidableEq O] {P : Pigments R} (φ : R →ₐ[k] S)
  {D E : Diagram P k O} {a b : Arc P k O} {n m : ℤ}

local notation "Read[" φ "]" => FoamCat.readSpecialization P φ
local notation "EmptyWeb" => (MovieTool.BentMorse.empty (P := P) (k := k) 0)

/-- Two specialized open chain maps whose `matchingBend` images match the same closed ball via
the cup/cap snake calibration of a movie adjunction are chain homotopic (F l.1295–1303, 1351–1354).
Combines `Cx.rounded_class_eq_of_cup_cap`, `matchingBend_injective`, and
`Cx.homotopic_of_rounded_class_eq`. -/
theorem homotopic_of_matchingBend_cup_cap
    (left : BraidReduction D (.flat (obj P a n)))
    (right : BraidReduction E (.flat (obj P b m)))
    {f g : (Cx.map Read[φ]).obj D.complex ⟶ (Cx.map Read[φ]).obj E.complex}
    {Closed Open : Type*} [Category Closed] [Category Open]
    {cup : Closed ⥤ Open} {cap : Open ⥤ Closed} (adj : cup ⊣ cap)
    (vac : Closed) (web : Open)
    (closedCoord :
      (SignedSphericalMovies.leeVacuumHom φ (.flat (roundedMatching a b))).H ≃
        (vac ⟶ cap.obj web))
    {openF openG : cup.obj vac ⟶ web}
    {ball : (SignedSphericalMovies.leeVacuumHom φ (.flat (roundedMatching a b))).H}
    (cupF : closedCoord (matchingBend φ left right (Cx.chainClass₀ f)) =
      adj.unit.app vac ≫ cap.map openF)
    (capF : cup.map (closedCoord ball) ≫ adj.counit.app web = openF)
    (cupG : closedCoord (matchingBend φ left right (Cx.chainClass₀ g)) =
      adj.unit.app vac ≫ cap.map openG)
    (capG : cup.map (closedCoord ball) ≫ adj.counit.app web = openG) :
    Cx.Homotopic f g := by
  have hf : matchingBend φ left right (Cx.chainClass₀ f) = ball :=
    Cx.rounded_class_eq_of_cup_cap adj vac web closedCoord (matchingBend φ left right) cupF capF
  have hg : matchingBend φ left right (Cx.chainClass₀ g) = ball :=
    Cx.rounded_class_eq_of_cup_cap adj vac web closedCoord (matchingBend φ left right) cupG capG
  exact Cx.homotopic_of_rounded_class_eq (matchingBend φ left right)
    (matchingBend_injective φ left right).injOn (hf.trans hg.symm)

/-- Under the cup/cap snake calibration of a movie adjunction, the flat entry of the closed ball
class is computed explicitly by `bendEntry` on the reduced open matrix via `matchingBend_chainClass`
(F l.1295–1303, 1346–1354). -/
theorem flatEntry_eq_of_cup_cap
    (left : BraidReduction D (.flat (obj P a n)))
    (right : BraidReduction E (.flat (obj P b m)))
    (f : (Cx.map Read[φ]).obj D.complex ⟶ (Cx.map Read[φ]).obj E.complex)
    {Closed Open : Type*} [Category Closed] [Category Open]
    {cup : Closed ⥤ Open} {cap : Open ⥤ Closed} (adj : cup ⊣ cap)
    (vac : Closed) (web : Open)
    (closedCoord :
      (SignedSphericalMovies.leeVacuumHom φ (.flat (roundedMatching a b))).H ≃
        (vac ⟶ cap.obj web))
    {openClass : cup.obj vac ⟶ web}
    {ball : (SignedSphericalMovies.leeVacuumHom φ (.flat (roundedMatching a b))).H}
    (cupReading : closedCoord (matchingBend φ left right (Cx.chainClass₀ f)) =
      adj.unit.app vac ≫ cap.map openClass)
    (capReading : cup.map (closedCoord ball) ≫ adj.counit.app web = openClass) :
    flatEntry φ EmptyWeb (roundedMatching a b) ball =
      bendEntry φ a b n m ((((left.equiv.map Read[φ]).inv ≫ f) ≫
        (right.equiv.map Read[φ]).hom).f () ()) := by
  have hball : matchingBend φ left right (Cx.chainClass₀ f) = ball :=
    Cx.rounded_class_eq_of_cup_cap adj vac web closedCoord (matchingBend φ left right)
      cupReading capReading
  rw [← hball]
  exact matchingBend_chainClass φ left right f

end Gl2.Tangle.MatchingModel

end MatchingBendSnake

section ArcBendCalibration

variable {R k : Type} [CommRing R] [Field k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R} {hT : Transcendental k P.teeVal}

/-- Construct `MarkedMeridionalCut.RoundedMovies` on `I.toDerivedGluingTheory` directly from
spanning open matching-Hom generators of the arc disk theory `Gl2DiskTheory.arc P hT` and their
rounded labelled balls in `I.toFunctorialGl2Theory.linkHomology (I.round a b)` (F l.1294–1302). -/
def MarkedMeridionalCut.RoundedMovies.ofArcBend (I : ArcDiskGluingInputs P hT)
    {m : ℕ} (a b : Matching m) (Movie : Type)
    (disk : Movie →
      (((Gl2DiskTheory.arc P hT).disk m).Hom ((Gl2DiskTheory.arc P hT).web a)
        ((Gl2DiskTheory.arc P hT).web b)).H)
    (ball : Movie → BallFilling I.toFunctorialGl2Theory.linkHomology (I.round a b))
    (spanDisk : Submodule.span k (Set.range disk) = ⊤) :
    MarkedMeridionalCut.RoundedMovies I.toDerivedGluingTheory a b where
  Movie := Movie
  disk := disk
  ball := ball
  span_disk := spanDisk

/-- On `I.toDerivedGluingTheory`, the evaluator's matching bend is definitionally `I.bend a b`
(`FunctorialGl2Theory.ofArcBend`). -/
theorem ArcDiskGluingInputs.toDerivedGluingTheory_bend_eq (I : ArcDiskGluingInputs P hT)
    {m : ℕ} (a b : Matching m) :
    I.toDerivedGluingTheory.marking.evaluator.bend a b = I.bend a b :=
  rfl

/-- On `I.toDerivedGluingTheory`, the evaluator's rounding quantum shift is `arcRoundShift a b = -m`
(F l.1229–1231). -/
theorem ArcDiskGluingInputs.toDerivedGluingTheory_roundShift_eq (I : ArcDiskGluingInputs P hT)
    {m : ℕ} (a b : Matching m) :
    I.toDerivedGluingTheory.marking.evaluator.roundShift a b = -(m : ℤ) :=
  rfl

/-- On `I.toDerivedGluingTheory`, `ofArcBend` shifts quantum degree by `arcRoundShift = -m`
(F l.1229–1231). -/
theorem ArcDiskGluingInputs.toDerivedGluingTheory_bend_grade (I : ArcDiskGluingInputs P hT)
    {m : ℕ} (a b : Matching m) (h q : ℤ) :
    ((((Gl2DiskTheory.arc P hT).disk m).Hom ((Gl2DiskTheory.arc P hT).web a)
        ((Gl2DiskTheory.arc P hT).web b)).Hdeg h q).map
      (I.toDerivedGluingTheory.marking.evaluator.bend a b).toLinearMap =
      (I.toFunctorialGl2Theory.linkComplex (I.round a b)).Hdeg h (q + -(m : ℤ)) :=
  FunctorialGl2Theory.ofArcBend_grade P hT I.templates I.closedBoundary I.realizesLink I.spherical
    I.signedMovies a b (I.round a b) (I.round_diagram a b) h q

/-- Snake-adjunction calibration for `RoundedMovies.ofArcBend`: if a movie adjunction `adj : L ⊣ R`
intertwines `I.bend a b` (`ofArcBend`) on the cup side and `I.toDerivedGluingTheory.lasagna` ball
evaluation on the cap side, then `ofArcBend` satisfies `RoundedMovies.Reads` (F l.1296–1302). -/
theorem MarkedMeridionalCut.RoundedMovies.ofArcBend_reads_of_snake (I : ArcDiskGluingInputs P hT)
    {m : ℕ} (a b : Matching m) (Movie : Type)
    (disk : Movie →
      (((Gl2DiskTheory.arc P hT).disk m).Hom ((Gl2DiskTheory.arc P hT).web a)
        ((Gl2DiskTheory.arc P hT).web b)).H)
    (ball : Movie → BallFilling I.toFunctorialGl2Theory.linkHomology (I.round a b))
    (spanDisk : Submodule.span k (Set.range disk) = ⊤)
    {Closed Open : Type*} [Category Closed] [Category Open]
    {L : Closed ⥤ Open} {R : Open ⥤ Closed} (adj : L ⊣ R) (vac : Closed) (web : Open)
    (openCoord :
      (((Gl2DiskTheory.arc P hT).disk m).Hom ((Gl2DiskTheory.arc P hT).web a)
        ((Gl2DiskTheory.arc P hT).web b)).H ≃ (L.obj vac ⟶ web))
    (closedCoord : I.toFunctorialGl2Theory.linkHomology (I.round a b) ≃ (vac ⟶ R.obj web))
    (cup : ∀ i, closedCoord (I.bend a b (disk i)) = adj.unit.app vac ≫ R.map (openCoord (disk i)))
    (cap : ∀ i, L.map (closedCoord (I.toDerivedGluingTheory.lasagna.algebra.ev (ball i))) ≫
      adj.counit.app web = openCoord (disk i)) :
    (RoundedMovies.ofArcBend I a b Movie disk ball spanDisk).Reads
      (I.toDerivedGluingTheory.marking.evaluator.bend a b).toLinearMap :=
  (RoundedMovies.ofArcBend I a b Movie disk ball spanDisk).reads_of_snake adj vac web
    openCoord closedCoord cup cap

/-- Construct `MarkedMeridionalCut.GeometricBendMarking` on `I.toDerivedGluingTheory` directly from
spanning open movie generators at every pair of matchings and direct `ofArcBend` ball-evaluation
agreement (F l.1294–1302). -/
def MarkedMeridionalCut.GeometricBendMarking.ofArcBendReads (I : ArcDiskGluingInputs P hT)
    (movie : ∀ {m : ℕ}, Matching m → Matching m → Type)
    (disk : ∀ {m : ℕ} (a b : Matching m), movie a b →
      (((Gl2DiskTheory.arc P hT).disk m).Hom ((Gl2DiskTheory.arc P hT).web a)
        ((Gl2DiskTheory.arc P hT).web b)).H)
    (ball : ∀ {m : ℕ} (a b : Matching m), movie a b →
      BallFilling I.toFunctorialGl2Theory.linkHomology (I.round a b))
    (spanDisk : ∀ {m : ℕ} (a b : Matching m), Submodule.span k (Set.range (disk a b)) = ⊤)
    (reads : ∀ {m : ℕ} (a b : Matching m) (i : movie a b),
      I.bend a b (disk a b i) =
        I.toClosedDiskMovies.op (ball a b i).geometry (⨂ₜ[k] j, (ball a b i).label j)) :
    MarkedMeridionalCut.GeometricBendMarking I.toDerivedGluingTheory where
  movies a b := RoundedMovies.ofArcBend I a b (movie a b) (disk a b) (ball a b) (spanDisk a b)
  reads a b i := reads a b i

universe u v u' v'

/-- **Lee-calibrated matching-bend inputs on `ArcDiskGluingInputs`** (nodes C3, C5a,
K.5b.lee.ball; F l.1201–1231, 1294–1302).

Packages spanning open matching-Hom generators `(movie, disk, ball, spanDisk)` together with a
movie-adjunction cup/cap snake calibration (`cup ⊣ cap`, `openCoord`, `closedCoord`, `cupReading`,
`capReading`). Automatically builds `RoundedMovies.ofArcBend`, calibrates `ofArcBend` via
`RoundedMovies.reads_of_snake`, assembles `MarkedMeridionalCut.GeometricBendMarking` on
`I.toDerivedGluingTheory`, and discharges `GeometricBendMarking.opposite_fails` at every
matching. -/
structure LeeCalibratedBendInputs (I : ArcDiskGluingInputs P hT) where
  /-- Open movie index type for each pair of matching generators. -/
  movie : ∀ {m : ℕ}, Matching m → Matching m → Type
  /-- Open matching-Hom class carried by each movie generator. -/
  disk : ∀ {m : ℕ} (a b : Matching m), movie a b →
    (((Gl2DiskTheory.arc P hT).disk m).Hom ((Gl2DiskTheory.arc P hT).web a)
      ((Gl2DiskTheory.arc P hT).web b)).H
  /-- Labelled rounded ball obtained by rounding each open movie generator. -/
  ball : ∀ {m : ℕ} (a b : Matching m), movie a b →
    BallFilling I.toFunctorialGl2Theory.linkHomology (I.round a b)
  /-- The open movie classes span each matching Hom space over `k`. -/
  spanDisk : ∀ {m : ℕ} (a b : Matching m), Submodule.span k (Set.range (disk a b)) = ⊤
  /-- Closed movie category hosting the vacuum object for snake calibration. -/
  Closed : Type u
  /-- Category structure on `Closed`. -/
  closedCategory : Category.{u'} Closed
  /-- Open movie category hosting the matching web objects for snake calibration. -/
  Open : Type v
  /-- Category structure on `Open`. -/
  openCategory : Category.{v'} Open
  /-- Cup functor from closed movies to open movies. -/
  cup : @Functor Closed closedCategory Open openCategory
  /-- Cap functor from open movies to closed movies. -/
  cap : @Functor Open openCategory Closed closedCategory
  /-- Movie cup/cap adjunction `cup ⊣ cap` (F l.1296–1302). -/
  adj : @Adjunction Closed closedCategory Open openCategory cup cap
  /-- Closed vacuum object in `Closed`. -/
  vac : Closed
  /-- Open web object in `Open` representing each pair of matchings `(a, b)`. -/
  web : ∀ {m : ℕ}, Matching m → Matching m → Open
  /-- Identification of open matching-Hom classes with morphisms `cup.obj vac ⟶ web a b`. -/
  openCoord : ∀ {m : ℕ} (a b : Matching m),
    (((Gl2DiskTheory.arc P hT).disk m).Hom ((Gl2DiskTheory.arc P hT).web a)
      ((Gl2DiskTheory.arc P hT).web b)).H ≃
      (@Quiver.Hom Open openCategory.toQuiver (cup.obj vac) (web a b))
  /-- Identification of closed link homology of `I.round a b` with morphisms
  `vac ⟶ cap.obj (web a b)`. -/
  closedCoord : ∀ {m : ℕ} (a b : Matching m),
    I.toFunctorialGl2Theory.linkHomology (I.round a b) ≃
      (@Quiver.Hom Closed closedCategory.toQuiver vac (cap.obj (web a b)))
  /-- Cup comparison identifying `ofArcBend` with the adjunction unit applied to `openCoord`. -/
  cupReading : ∀ {m : ℕ} (a b : Matching m) (i : movie a b),
    closedCoord a b (I.bend a b (disk a b i)) =
      @CategoryStruct.comp Closed closedCategory.toCategoryStruct _ _ _
        (adj.unit.app vac) (cap.map (openCoord a b (disk a b i)))
  /-- Cap comparison identifying independent lasagna ball evaluation with the adjunction counit. -/
  capReading : ∀ {m : ℕ} (a b : Matching m) (i : movie a b),
    @CategoryStruct.comp Open openCategory.toCategoryStruct _ _ _
      (cup.map (closedCoord a b (I.toDerivedGluingTheory.lasagna.algebra.ev (ball a b i))))
      (adj.counit.app (web a b)) =
        openCoord a b (disk a b i)

namespace LeeCalibratedBendInputs

variable {I : ArcDiskGluingInputs P hT} (B : LeeCalibratedBendInputs.{u, v, u', v'} I)

/-- The `RoundedMovies` instance at `(a, b)` built via `RoundedMovies.ofArcBend`. -/
def roundedMovies {m : ℕ} (a b : Matching m) :
    MarkedMeridionalCut.RoundedMovies I.toDerivedGluingTheory a b :=
  RoundedMovies.ofArcBend I a b (B.movie a b) (B.disk a b) (B.ball a b) (B.spanDisk a b)

/-- Snake calibration proves `RoundedMovies.Reads` for `ofArcBend` at every matching pair
(F l.1296–1302). -/
theorem reads {m : ℕ} (a b : Matching m) :
    (B.roundedMovies a b).Reads
      (I.toDerivedGluingTheory.marking.evaluator.bend a b).toLinearMap := by
  let _ : Category.{u'} B.Closed := B.closedCategory
  let _ : Category.{v'} B.Open := B.openCategory
  exact RoundedMovies.ofArcBend_reads_of_snake I a b (B.movie a b) (B.disk a b) (B.ball a b)
    (B.spanDisk a b) B.adj B.vac (B.web a b) (B.openCoord a b) (B.closedCoord a b)
    (B.cupReading a b) (B.capReading a b)

/-- Assemble `MarkedMeridionalCut.GeometricBendMarking` on `I.toDerivedGluingTheory` directly from
`LeeCalibratedBendInputs` (F l.1294–1302). -/
def toGeometricBendMarking :
    MarkedMeridionalCut.GeometricBendMarking I.toDerivedGluingTheory where
  movies a b := B.roundedMovies a b
  reads a b := B.reads a b

/-- Both directions of the calibrated bend recover the independent open and rounded evaluations of
every generator movie, including the bend around the turned side (F l.1296–1302). -/
theorem snake_readings {m : ℕ} (a b : Matching m) (i : B.movie a b) :
    unbend I.toDerivedGluingTheory a b (Skein.mk (B.ball a b i)) = B.disk a b i ∧
    I.toDerivedGluingTheory.marking.evaluator.turnedBend a b
        (((I.toDerivedGluingTheory.disks.turn m).map
          ((Gl2DiskTheory.arc P hT).web a) ((Gl2DiskTheory.arc P hT).web b)).mapH (B.disk a b i)) =
      I.toDerivedGluingTheory.lasagna.algebra.ev (B.ball a b i) :=
  (B.roundedMovies a b).snake_readings (B.reads a b) i

/-- Uniqueness of the calibrated forward bend on the entire matching Hom space (F l.1294–1302). -/
theorem reads_unique {m : ℕ} (a b : Matching m)
    (f : (((Gl2DiskTheory.arc P hT).disk m).Hom ((Gl2DiskTheory.arc P hT).web a)
      ((Gl2DiskTheory.arc P hT).web b)).H →ₗ[k]
        I.toFunctorialGl2Theory.linkHomology (I.round a b))
    (hf : (B.roundedMovies a b).Reads f) :
    f = (I.bend a b).toLinearMap :=
  (B.roundedMovies a b).reads_unique hf (B.reads a b)

/-- **Automatic sign rigidity at every matching `a : Matching m`**: with the rounded movies fixed
by `B`, the negated bend `-(ofArcBend a a)` fails `Reads` (F l.1296–1302). -/
theorem opposite_fails [CharZero k] {m : ℕ} (a : Matching m) :
    ¬ (B.toGeometricBendMarking.movies a a).Reads
      (-(I.toDerivedGluingTheory.marking.evaluator.bend a a).toLinearMap) :=
  B.toGeometricBendMarking.opposite_fails a

/-- Grading shift of the calibrated bend: `ofArcBend` shifts quantum degree by `arcRoundShift = -m`
(F l.1229–1231). -/
theorem bend_grade {m : ℕ} (a b : Matching m) (h q : ℤ) :
    ((((Gl2DiskTheory.arc P hT).disk m).Hom ((Gl2DiskTheory.arc P hT).web a)
        ((Gl2DiskTheory.arc P hT).web b)).Hdeg h q).map
      (I.toDerivedGluingTheory.marking.evaluator.bend a b).toLinearMap =
      (I.toFunctorialGl2Theory.linkComplex (I.round a b)).Hdeg h (q + -(m : ℤ)) :=
  I.toDerivedGluingTheory_bend_grade a b h q

end LeeCalibratedBendInputs

end ArcBendCalibration

/-! ### Part 2: Lee orientation-sum calibration comparison -/

section LeeOrientationBridge

/-- Two `ℚ`-linear maps out of an `n`-fold tensor product of `LeeFilling.Label` agree everywhere
as soon as they agree on every pure tensor of canonical `SignedSphericalMovies.orientationBasis`
elements (Ren–Willis Prop. 2.8(5); F l.1294–1306). -/
theorem piTensor_ext_orientationBasis {n : ℕ} {links : Fin n → FramedLink} {V : Type*}
    [AddCommGroup V] [Module ℚ V]
    {f g : (⨂[ℚ] i : Fin n, LeeFilling.Label (links i)) →ₗ[ℚ] V}
    (h : ∀ v : (i : Fin n) → LeeFilling.LinkComponent (links i) → Bool,
      f (⨂ₜ[ℚ] i, SignedSphericalMovies.orientationBasis (links i) (v i)) =
        g (⨂ₜ[ℚ] i, SignedSphericalMovies.orientationBasis (links i) (v i))) :
    f = g := by
  refine PiTensorProduct.ext ?_
  exact MultilinearMap.ext_of_span_eq_top
    (fun i => (SignedSphericalMovies.orientationBasis (links i)).span_eq) h

/-- When every input homological degree is even (in particular, degree `0`), the Koszul sign of
any input-ball permutation is `+1`. -/
theorem Lasagna.SignedInputs.sign_eq_one_of_even {n : ℕ} {h : Fin n → ℤ}
    (heven : ∀ i, h i % 2 = 0) (a b : Fin n ≃ Fin n) :
    Lasagna.SignedInputs.sign h a b = 1 := by
  change ∏ p, Lasagna.SignedInputs.pairSign h a b p = 1
  refine Finset.prod_eq_one fun p _ => ?_
  induction p using Sym2.ind with
  | _ x y =>
    simp only [Lasagna.SignedInputs.pairSign, Lasagna.SignedInputs.pairSignOfPositions,
      Sym2.lift_mk, Function.comp_apply, heven x]
    norm_num

/-- Mapping the labels of a radial ball filling by any link-indexed family of functions preserves
`Filling.IsRadial`. -/
theorem Filling.IsRadial.mapLabel {H₁ H₂ : FramedLink → Type} {ℓ : FramedLink}
    {F : BallFilling H₁ ℓ} {v : H₁ ℓ} (hRad : F.IsRadial v)
    (f : ∀ K : FramedLink, H₁ K → H₂ K) :
    ({ F.geometry with label := fun i => f (F.link i) (F.label i) } :
      BallFilling H₂ ℓ).IsRadial (f ℓ v) := by
  obtain ⟨hn, r, hr, htag, hchart, hcarrier, hframe⟩ := hRad
  have hmap : ∀ (a b : Σ K : FramedLink, H₁ K), a = b →
      (⟨a.1, f a.1 a.2⟩ : Σ K : FramedLink, H₂ K) = ⟨b.1, f b.1 b.2⟩ := by
    rintro a _ rfl
    rfl
  exact ⟨hn, r, hr, hmap _ _ htag, hchart, hcarrier, hframe⟩

/-- The geometric Lee orientation-sum multilinear operator depends only on the underlying
unlabelled geometry `F.geometry`. -/
theorem LeeFilling.operation_geometry {H : FramedLink → Type} {L : FramedLink}
    (F : BallFilling H L) :
    LeeFilling.operation F.geometry = LeeFilling.operation F := by
  let e : LeeFilling.EndRadius F :=
    ⟨(LeeFilling.endRadius F.geometry).radius, (LeeFilling.endRadius F.geometry).pos,
      (LeeFilling.endRadius F.geometry).cone⟩
  rw [LeeFilling.operation_eq F e]
  rfl

/-- **Lee orientation-sum comparison data on `ArcDiskGluingInputs` over `ℚ`** (node K.5b.lee.ball;
F l.1294–1306; Ren–Willis Prop. 2.8(5)).

Connects three evaluations of every geometric ball `B` on `I : ArcDiskGluingInputs (k := ℚ) P hT`
at a Lee specialization `φ : R →ₐ[ℚ] S` (`φ P.teeVal = 1`):
1. `orientationBallOp B`: the geometric `LeeFilling.operation B` transported via `mark`;
2. `leeBallOp B`: the Lee-specialized spherical movie operator
   `I.signedMovies.generatedLeeCobordism φ hLee (I.toClosedDiskMovies.exterior B) ∘ leeStates`;
3. `ofArcBallOp B`: the `ofArc` signed movie evaluation `I.toClosedDiskMovies.op B` transported
   between canonical Lee labels and generated Lee homology via `lift` and `spec`. -/
structure LeeOrientationComparison {R S : Type} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] [Invertible (2 : R)] [Invertible (2 : S)]
    {P : Pigments R} {hT : Transcendental ℚ P.teeVal}
    (I : ArcDiskGluingInputs (k := ℚ) P hT) (φ : R →ₐ[ℚ] S) (hLee : φ P.teeVal = 1) where
  /-- Identification of canonical Lee orientation coordinates with generated Lee homology. -/
  mark : ∀ ℓ : FramedLink,
    LeeFilling.Label ℓ ≃ₗ[ℚ]
      (SignedSphericalMovies.generatedLeeComplex φ hLee (I.spherical.diagram ℓ).diagram).H
  /-- Incoming split states on canonical Lee orientation tensors for `splitInputs`. -/
  leeStates : ∀ {n : ℕ} (links : Fin n → FramedLink),
    (⨂[ℚ] i, LeeFilling.Label (links i)) →ₗ[ℚ]
      (SignedSphericalMovies.generatedLeeComplex φ hLee
        (I.spherical.diagram (ClosedDiskMovies.splitInputs links)).diagram).H
  /-- Lifting canonical Lee orientation labels into the `ofArc` link homology. -/
  lift : ∀ ℓ : FramedLink, LeeFilling.Label ℓ →ₗ[ℚ] I.toFunctorialGl2Theory.linkHomology ℓ
  /-- Specializing `ofArc` link homology into generated Lee link homology at `φ`. -/
  spec : ∀ ℓ : FramedLink,
    I.toFunctorialGl2Theory.linkHomology ℓ →ₗ[ℚ]
      (SignedSphericalMovies.generatedLeeComplex φ hLee (I.spherical.diagram ℓ).diagram).H

namespace LeeOrientationComparison

variable {R S : Type} [CommRing R] [CommRing S]
  [Algebra ℚ R] [Algebra ℚ S] [Invertible (2 : R)] [Invertible (2 : S)]
  {P : Pigments R} {hT : Transcendental ℚ P.teeVal}
  {I : ArcDiskGluingInputs (k := ℚ) P hT} {φ : R →ₐ[ℚ] S} {hLee : φ P.teeVal = 1}
  (C : LeeOrientationComparison I φ hLee)

/-- The geometric Lee orientation-sum ball operator lifted to `⨂_i LeeFilling.Label (B.link i)`. -/
def orientationBallOp {target : FramedLink} (B : BallFilling (fun _ => Unit) target) :
    (⨂[ℚ] i, LeeFilling.Label (B.link i)) →ₗ[ℚ]
      (SignedSphericalMovies.generatedLeeComplex φ hLee (I.spherical.diagram target).diagram).H :=
  (C.mark target).toLinearMap ∘ₗ PiTensorProduct.lift (LeeFilling.operation B)

/-- The Lee-specialized spherical movie ball operator on `I.toClosedDiskMovies.exterior B`. -/
def leeBallOp {target : FramedLink} (B : BallFilling (fun _ => Unit) target) :
    (⨂[ℚ] i, LeeFilling.Label (B.link i)) →ₗ[ℚ]
      (SignedSphericalMovies.generatedLeeComplex φ hLee (I.spherical.diagram target).diagram).H :=
  I.signedMovies.generatedLeeCobordism φ hLee (I.toClosedDiskMovies.exterior B) ∘ₗ
    C.leeStates B.link

/-- The `ofArc` signed movie evaluation `I.toClosedDiskMovies.op B`, pulled back along `C.lift`
and specialized via `C.spec`. -/
def ofArcBallOp {target : FramedLink} (B : BallFilling (fun _ => Unit) target) :
    (⨂[ℚ] i, LeeFilling.Label (B.link i)) →ₗ[ℚ]
      (SignedSphericalMovies.generatedLeeComplex φ hLee (I.spherical.diagram target).diagram).H :=
  C.spec target ∘ₗ I.toClosedDiskMovies.op B ∘ₗ
    PiTensorProduct.map (fun i => C.lift (B.link i))

/-- Relabel a Lee-labelled ball filling `F` by `C.lift` to obtain an `ofArc` lasagna ball
filling. -/
def liftedBall {target : FramedLink} (F : BallFilling LeeFilling.Label target) :
    BallFilling I.toFunctorialGl2Theory.linkHomology target :=
  { F.geometry with label := fun i => C.lift (F.link i) (F.label i) }

/-- Evaluating `ofArcBallOp` on the pure tensor of `F.label` computes `C.spec` of the assembled
`DerivedGluingTheory` lasagna evaluation on `C.liftedBall F`. -/
theorem ofArcBallOp_tprod_eq_ev {target : FramedLink} (F : BallFilling LeeFilling.Label target) :
    C.ofArcBallOp F.geometry (⨂ₜ[ℚ] i, F.label i) =
      C.spec target (I.toDerivedGluingTheory.lasagna.algebra.ev (C.liftedBall F)) := by
  simp only [ofArcBallOp, LinearMap.comp_apply, PiTensorProduct.map_tprod]
  exact congrArg (C.spec target) (I.toDerivedGluingTheory.marking.ball_eq (C.liftedBall F)).symm

/-- Agreement on canonical `orientationBasis` tensors forces equality of the geometric
`LeeFilling.operation` ball operator with the Lee-specialized spherical movie ball operator
everywhere on `⨂_i LeeFilling.Label (B.link i)` (Ren–Willis Prop. 2.8(5); F l.1294–1306). -/
theorem orientationBallOp_eq_leeBallOp_of_orientations {target : FramedLink}
    (B : BallFilling (fun _ => Unit) target)
    (h : ∀ v : (i : Fin B.n) → LeeFilling.LinkComponent (B.link i) → Bool,
      C.mark target (LeeFilling.operation B
          (fun i => SignedSphericalMovies.orientationBasis (B.link i) (v i))) =
        I.signedMovies.generatedLeeCobordism φ hLee (I.toClosedDiskMovies.exterior B)
          (C.leeStates B.link
            (⨂ₜ[ℚ] i, SignedSphericalMovies.orientationBasis (B.link i) (v i)))) :
    C.orientationBallOp B = C.leeBallOp B :=
  piTensor_ext_orientationBasis fun v => by
    change C.mark target (PiTensorProduct.lift (LeeFilling.operation B)
      (⨂ₜ[ℚ] i, SignedSphericalMovies.orientationBasis (B.link i) (v i))) = _
    rw [PiTensorProduct.lift.tprod]
    exact h v

/-- **Agreement on canonical `orientationBasis` tensors forces equality of the Lee-specialized ball
operator with the `ofArc` signed movie evaluation** across the entire tensor product
`⨂_i LeeFilling.Label (B.link i)` (node K.5b.lee.ball; F l.1294–1306). -/
theorem ofArcBallOp_eq_leeBallOp_of_orientations {target : FramedLink}
    (B : BallFilling (fun _ => Unit) target)
    (h : ∀ v : (i : Fin B.n) → LeeFilling.LinkComponent (B.link i) → Bool,
      C.spec target (I.toClosedDiskMovies.op B
          (⨂ₜ[ℚ] i, C.lift (B.link i)
            (SignedSphericalMovies.orientationBasis (B.link i) (v i)))) =
        I.signedMovies.generatedLeeCobordism φ hLee (I.toClosedDiskMovies.exterior B)
          (C.leeStates B.link
            (⨂ₜ[ℚ] i, SignedSphericalMovies.orientationBasis (B.link i) (v i)))) :
    C.ofArcBallOp B = C.leeBallOp B :=
  piTensor_ext_orientationBasis fun v => by
    change C.spec target (I.toClosedDiskMovies.op B
      (PiTensorProduct.map (fun i => C.lift (B.link i))
        (⨂ₜ[ℚ] i, SignedSphericalMovies.orientationBasis (B.link i) (v i)))) = _
    rw [PiTensorProduct.map_tprod]
    exact h v

/-- Combining `generatedLeeBall_eq_of_orientations` with `ofArcBallOp_eq_leeBallOp_of_orientations`:
when both the geometric Lee orientation sum and the `ofArc` signed movie evaluation match the
Lee-specialized cobordism on canonical `orientationBasis` tensors, all three evaluations agree on
every labelled ball filling `F : BallFilling LeeFilling.Label target` (F l.1294–1306). -/
theorem evaluate_eq_ofArc_of_orientations {target : FramedLink}
    (F : BallFilling LeeFilling.Label target)
    (hLeeOp : ∀ v : (i : Fin F.n) → LeeFilling.LinkComponent (F.link i) → Bool,
      C.mark target (LeeFilling.operation F
          (fun i => SignedSphericalMovies.orientationBasis (F.link i) (v i))) =
        I.signedMovies.generatedLeeCobordism φ hLee (I.toClosedDiskMovies.exterior F.geometry)
          (C.leeStates F.link
            (⨂ₜ[ℚ] i, SignedSphericalMovies.orientationBasis (F.link i) (v i))))
    (hArcOp : ∀ v : (i : Fin F.n) → LeeFilling.LinkComponent (F.link i) → Bool,
      C.spec target (I.toClosedDiskMovies.op F.geometry
          (⨂ₜ[ℚ] i, C.lift (F.link i)
            (SignedSphericalMovies.orientationBasis (F.link i) (v i)))) =
        I.signedMovies.generatedLeeCobordism φ hLee (I.toClosedDiskMovies.exterior F.geometry)
          (C.leeStates F.link
            (⨂ₜ[ℚ] i, SignedSphericalMovies.orientationBasis (F.link i) (v i)))) :
    C.mark target (LeeFilling.evaluate F) =
      C.spec target (I.toDerivedGluingTheory.lasagna.algebra.ev (C.liftedBall F)) ∧
    C.mark target (LeeFilling.evaluate F) =
      I.signedMovies.generatedLeeCobordism φ hLee (I.toClosedDiskMovies.exterior F.geometry)
        (C.leeStates F.link (⨂ₜ[ℚ] i, F.label i)) := by
  have h1 :
      C.mark target (LeeFilling.evaluate F) =
        I.signedMovies.generatedLeeCobordism φ hLee (I.toClosedDiskMovies.exterior F.geometry)
          (C.leeStates F.link (⨂ₜ[ℚ] i, F.label i)) :=
    I.signedMovies.generatedLeeBall_eq_of_orientations φ hLee F
      (I.toClosedDiskMovies.exterior F.geometry) (C.leeStates F.link) (C.mark target) hLeeOp
  have h2 :
      C.ofArcBallOp F.geometry (⨂ₜ[ℚ] i, F.label i) =
        C.leeBallOp F.geometry (⨂ₜ[ℚ] i, F.label i) :=
    LinearMap.congr_fun (C.ofArcBallOp_eq_leeBallOp_of_orientations F.geometry hArcOp)
      (⨂ₜ[ℚ] i, F.label i)
  refine ⟨?_, h1⟩
  rw [← C.ofArcBallOp_tprod_eq_ev F, h2]
  exact h1

/-- **Radial unit calibration**: on any radial ball filling `F` with label `v`,
`LeeFilling.evaluate_of_isRadial` and `ArcDiskGluingInputs.toDerivedGluingTheory_radial` match
the Lee marking `C.mark target v` with `C.spec target (C.lift target v)` whenever `F` is
calibrated on canonical `orientationBasis` tensors (MWW Ex. 5.6; F l.199–210). -/
theorem radial_calibrated_eq {target : FramedLink}
    (F : BallFilling LeeFilling.Label target) (v : LeeFilling.Label target) (hRad : F.IsRadial v)
    (hLeeOp : ∀ o : (i : Fin F.n) → LeeFilling.LinkComponent (F.link i) → Bool,
      C.mark target (LeeFilling.operation F
          (fun i => SignedSphericalMovies.orientationBasis (F.link i) (o i))) =
        I.signedMovies.generatedLeeCobordism φ hLee (I.toClosedDiskMovies.exterior F.geometry)
          (C.leeStates F.link
            (⨂ₜ[ℚ] i, SignedSphericalMovies.orientationBasis (F.link i) (o i))))
    (hArcOp : ∀ o : (i : Fin F.n) → LeeFilling.LinkComponent (F.link i) → Bool,
      C.spec target (I.toClosedDiskMovies.op F.geometry
          (⨂ₜ[ℚ] i, C.lift (F.link i)
            (SignedSphericalMovies.orientationBasis (F.link i) (o i)))) =
        I.signedMovies.generatedLeeCobordism φ hLee (I.toClosedDiskMovies.exterior F.geometry)
          (C.leeStates F.link
            (⨂ₜ[ℚ] i, SignedSphericalMovies.orientationBasis (F.link i) (o i)))) :
    C.mark target v = C.spec target (C.lift target v) ∧
    I.signedMovies.generatedLeeCobordism φ hLee (I.toClosedDiskMovies.exterior F.geometry)
      (C.leeStates F.link (⨂ₜ[ℚ] i, F.label i)) = C.mark target v := by
  obtain ⟨heq, hlee⟩ := C.evaluate_eq_ofArc_of_orientations F hLeeOp hArcOp
  have hEvalLee : LeeFilling.evaluate F = v := LeeFilling.evaluate_of_isRadial F v hRad
  have hEvalArc : I.toDerivedGluingTheory.lasagna.algebra.ev (C.liftedBall F) = C.lift target v :=
    I.toDerivedGluingTheory_radial (C.liftedBall F) (C.lift target v)
      (hRad.mapLabel fun K x => C.lift K x)
  rw [hEvalLee, hEvalArc] at heq
  rw [hEvalLee] at hlee
  exact ⟨heq, hlee.symm⟩

/-- **Cylinder law via `SignedBallMarking.cylinder` and `ClosedDiskMovies.op_cylinder`**: on any
spherical cobordism `c : SphericalCobordism source target`, `C.ofArcBallOp c.filling` evaluates
directly to `C.spec target` applied to `I.toFunctorialGl2Theory.cobordismMap c` (F l.1272–1302). -/
theorem cylinder_eq_ofArc_cobordismMap {source target : FramedLink}
    (c : SphericalCobordism source target)
    (x : ∀ i, LeeFilling.Label (c.filling.link i)) :
    C.ofArcBallOp c.filling (⨂ₜ[ℚ] i, x i) =
      C.spec target (I.toFunctorialGl2Theory.cobordismMap c
        (c.input ▸ C.lift _ (x ⟨0, by have := c.one; omega⟩))) ∧
    C.spec target (I.toDerivedGluingTheory.marking.label target
        (I.toDerivedGluingTheory.lasagna.algebra.ev
          { c.filling with label := fun i => C.lift _ (x i) })) =
      C.spec target (I.toFunctorialGl2Theory.cobordismMap c
        (c.input ▸ C.lift _ (x ⟨0, by have := c.one; omega⟩))) := by
  have hop :
      I.toClosedDiskMovies.op c.filling (⨂ₜ[ℚ] i, C.lift (c.filling.link i) (x i)) =
        I.toFunctorialGl2Theory.cobordismMap c
          (c.input ▸ C.lift _ (x ⟨0, by have := c.one; omega⟩)) :=
    I.toClosedDiskMovies.op_cylinder I.toSplitPresentations.states_mem_grade
      I.toSplitPresentations.toBallReadings I.toSplitPresentations.represents_splitReading
      I.toKhovanovLasagnaLaws c (fun i => C.lift (c.filling.link i) (x i))
  have hcyl :
      I.toDerivedGluingTheory.marking.label target
          (I.toDerivedGluingTheory.lasagna.algebra.ev
            { c.filling with label := fun i => C.lift _ (x i) }) =
        I.toFunctorialGl2Theory.cobordismMap c
          (c.input ▸ C.lift _ (x ⟨0, by have := c.one; omega⟩)) :=
    I.toDerivedGluingTheory.marking.cylinder c (fun i => C.lift _ (x i))
  refine ⟨?_, congrArg (C.spec target) hcyl⟩
  simp only [ofArcBallOp, LinearMap.comp_apply, PiTensorProduct.map_tprod]
  exact congrArg (C.spec target) hop

/-- **Cylinder calibration from `orientationBasis`**: on any spherical cobordism `c`, agreement on
canonical `orientationBasis` tensors between the Lee-specialized ball operator and `C.spec target`
of `I.toFunctorialGl2Theory.cobordismMap c` forces `C.ofArcBallOp c.filling = C.leeBallOp c.filling`
and identifies `C.leeBallOp c.filling` with `C.spec ∘ cobordismMap c` on all inputs
(F l.1272–1306). -/
theorem cylinder_calibrated_of_orientations {source target : FramedLink}
    (c : SphericalCobordism source target)
    (h : ∀ v : (i : Fin c.filling.n) → LeeFilling.LinkComponent (c.filling.link i) → Bool,
      C.spec target (I.toFunctorialGl2Theory.cobordismMap c
          (c.input ▸ C.lift _
            (SignedSphericalMovies.orientationBasis (c.filling.link ⟨0, by have := c.one; omega⟩)
              (v ⟨0, by have := c.one; omega⟩)))) =
        I.signedMovies.generatedLeeCobordism φ hLee (I.toClosedDiskMovies.exterior c.filling)
          (C.leeStates c.filling.link
            (⨂ₜ[ℚ] i, SignedSphericalMovies.orientationBasis (c.filling.link i) (v i)))) :
    C.ofArcBallOp c.filling = C.leeBallOp c.filling := by
  refine C.ofArcBallOp_eq_leeBallOp_of_orientations c.filling fun v => ?_
  have hcyl := (C.cylinder_eq_ofArc_cobordismMap c
    (fun i => SignedSphericalMovies.orientationBasis (c.filling.link i) (v i))).1
  rw [ofArcBallOp, LinearMap.comp_apply, LinearMap.comp_apply, PiTensorProduct.map_tprod] at hcyl
  exact hcyl.trans (h v)

/-- **Connected split-saddle graft calibration (`LeeFilling.operation_graft_connected`)**:
if the shell `B`, the connected inner filling `G`, and the grafted filling `D` satisfy the
hypotheses of `LeeFilling.operation_graft_connected` and are calibrated on canonical
`orientationBasis` tensors, then the Lee-specialized ball operator on `D` factors through
`LeeFilling.evaluate G` inserted into slot `i` of `B` (and agrees with `C.spec` of the `ofArc`
lasagna evaluation of `C.liftedBall D`) (F l.1294–1306, 1351–1354; Ren–Willis Prop. 2.8(5)). -/
theorem graft_connected_calibrated {target : FramedLink}
    {B D : BallFilling LeeFilling.Label target} {i : Fin B.n}
    {G : BallFilling LeeFilling.Label (B.link i)}
    {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}
    [ConnectedSpace B.surface.carrier] [ConnectedSpace G.surface.carrier]
    (hB : B.n = 1) (hPos : 0 < G.n) (hG : G.IsInUnitBall)
    (graft : B.IsSubstAlong i G D a) (hL : Nat.card (LeeFilling.LinkComponent target) = 2)
    (seam : linkSupport (B.link i) ≃ₜ Circle) (b : LeeFilling.EndRadius B)
    (pants : LeeFilling.Core B b.radius ≃ₜ TauCeti.planarSurface 2)
    (hLeeB : ∀ v : (j : Fin B.n) → LeeFilling.LinkComponent (B.link j) → Bool,
      C.mark target (LeeFilling.operation B
          (fun j => SignedSphericalMovies.orientationBasis (B.link j) (v j))) =
        I.signedMovies.generatedLeeCobordism φ hLee (I.toClosedDiskMovies.exterior B.geometry)
          (C.leeStates B.link
            (⨂ₜ[ℚ] j, SignedSphericalMovies.orientationBasis (B.link j) (v j))))
    (hLeeD : ∀ v : (j : Fin D.n) → LeeFilling.LinkComponent (D.link j) → Bool,
      C.mark target (LeeFilling.operation D
          (fun j => SignedSphericalMovies.orientationBasis (D.link j) (v j))) =
        I.signedMovies.generatedLeeCobordism φ hLee (I.toClosedDiskMovies.exterior D.geometry)
          (C.leeStates D.link
            (⨂ₜ[ℚ] j, SignedSphericalMovies.orientationBasis (D.link j) (v j))))
    (hArcD : ∀ v : (j : Fin D.n) → LeeFilling.LinkComponent (D.link j) → Bool,
      C.spec target (I.toClosedDiskMovies.op D.geometry
          (⨂ₜ[ℚ] j, C.lift (D.link j)
            (SignedSphericalMovies.orientationBasis (D.link j) (v j)))) =
        I.signedMovies.generatedLeeCobordism φ hLee (I.toClosedDiskMovies.exterior D.geometry)
          (C.leeStates D.link
            (⨂ₜ[ℚ] j, SignedSphericalMovies.orientationBasis (D.link j) (v j)))) :
    C.spec target (I.toDerivedGluingTheory.lasagna.algebra.ev (C.liftedBall D)) =
      C.leeBallOp B.geometry (⨂ₜ[ℚ] j, Function.update B.label i (LeeFilling.evaluate G) j) ∧
    C.leeBallOp D.geometry (⨂ₜ[ℚ] j, D.label j) =
      C.leeBallOp B.geometry (⨂ₜ[ℚ] j, Function.update B.label i (LeeFilling.evaluate G) j) := by
  have hGraft : LeeFilling.evaluate D =
      LeeFilling.operation B (Function.update B.label i (LeeFilling.evaluate G)) :=
    LeeFilling.operation_graft_connected hB hPos hG graft hL seam b pants
  obtain ⟨hDarc, hDlee⟩ := C.evaluate_eq_ofArc_of_orientations D hLeeD hArcD
  have hBop : C.orientationBallOp B.geometry = C.leeBallOp B.geometry :=
    C.orientationBallOp_eq_leeBallOp_of_orientations B.geometry hLeeB
  have hBval :
      C.mark target (LeeFilling.operation B (Function.update B.label i (LeeFilling.evaluate G))) =
        C.leeBallOp B.geometry (⨂ₜ[ℚ] j, Function.update B.label i (LeeFilling.evaluate G) j) := by
    have h1 := LinearMap.congr_fun hBop
      (⨂ₜ[ℚ] j, Function.update B.label i (LeeFilling.evaluate G) j)
    change C.mark target (PiTensorProduct.lift (LeeFilling.operation B.geometry)
      (⨂ₜ[ℚ] j, Function.update B.label i (LeeFilling.evaluate G) j)) = _ at h1
    rw [PiTensorProduct.lift.tprod, LeeFilling.operation_geometry B] at h1
    exact h1
  have hMain : C.mark target (LeeFilling.evaluate D) =
      C.leeBallOp B.geometry (⨂ₜ[ℚ] j, Function.update B.label i (LeeFilling.evaluate G) j) :=
    (congrArg (C.mark target) hGraft).trans hBval
  exact ⟨hDarc.symm.trans hMain, hDlee.symm.trans hMain⟩

/-- **Reindexing / Koszul sign compatibility (`SignedBallMarking.reindex_ball`)**: on a lifted
Lee ball filling whose lifted labels are bigraded-homogeneous, reindexing multiplies the `ofArc`
lasagna evaluation by the exact Koszul sign `Lasagna.SignedInputs.sign h (Equiv.refl _) e`
(F l.1283–1302). -/
theorem reindex_ball_calibrated {target : FramedLink}
    (F : BallFilling LeeFilling.Label target) (e : Equiv.Perm (Fin F.n))
    (h q : Fin F.n → ℤ)
    (homogeneous : ∀ i,
      C.lift (F.link i) (F.label i) ∈
        (I.toFunctorialGl2Theory.linkComplex (F.link i)).Hdeg (h i) (q i)) :
    C.spec target (I.toDerivedGluingTheory.lasagna.algebra.ev ((C.liftedBall F).reindex e)) =
      ((Lasagna.SignedInputs.sign h (Equiv.refl _) e : ℤ) : ℚ) •
        C.spec target (I.toDerivedGluingTheory.lasagna.algebra.ev (C.liftedBall F)) := by
  have hre := I.toDerivedGluingTheory.marking.reindex_ball (C.liftedBall F) e h q homogeneous
  rw [hre, map_smul]
  rfl

/-- **Degree-zero unsigned reindexing match**: when every lifted Lee label lies in even
homological degree (in particular homological degree `0`, matching the flat Lee orientation basis),
`SignedBallMarking.reindex_ball` is unsigned (`sign = 1`), matching `LeeFilling.evaluate_isotopic`
on `F.reindex e` (F l.1283–1306). -/
theorem reindex_ball_even_unsigned {target : FramedLink}
    (F : BallFilling LeeFilling.Label target) (e : Equiv.Perm (Fin F.n))
    (h q : Fin F.n → ℤ) (heven : ∀ i, h i % 2 = 0)
    (homogeneous : ∀ i,
      C.lift (F.link i) (F.label i) ∈
        (I.toFunctorialGl2Theory.linkComplex (F.link i)).Hdeg (h i) (q i)) :
    C.spec target (I.toDerivedGluingTheory.lasagna.algebra.ev ((C.liftedBall F).reindex e)) =
      C.spec target (I.toDerivedGluingTheory.lasagna.algebra.ev (C.liftedBall F)) ∧
    C.mark target (LeeFilling.evaluate (F.reindex e)) =
      C.mark target (LeeFilling.evaluate F) := by
  refine ⟨?_, congrArg (C.mark target) (LeeFilling.evaluate_isotopic (F.reindex_isotopicAlong e))⟩
  have hre := C.reindex_ball_calibrated F e h q homogeneous
  rw [Lasagna.SignedInputs.sign_eq_one_of_even heven] at hre
  simpa only [Units.val_one, Int.cast_one, one_smul] using hre

/-- **Homogeneous link-grade extensionality for `I.toClosedDiskMovies.op`**: applying
`piTensor_ext_linkGrade` (`MultiInputKhovanovBridge`), any linear map out of
`⨂_i I.toFunctorialGl2Theory.linkHomology (B.link i)` agrees with
`C.spec target ∘ₗ I.toClosedDiskMovies.op B` everywhere once they agree on pure tensors of
homologically homogeneous link classes. -/
theorem op_ext_linkGrade {target : FramedLink} (B : BallFilling (fun _ => Unit) target)
    (g : (⨂[ℚ] i : Fin B.n, I.toFunctorialGl2Theory.linkHomology (B.link i)) →ₗ[ℚ]
      (SignedSphericalMovies.generatedLeeComplex φ hLee (I.spherical.diagram target).diagram).H)
    (h : ∀ (degree : Fin B.n → ℤ) (x : ∀ i, I.toFunctorialGl2Theory.linkHomology (B.link i)),
      (∀ i, x i ∈ I.toFunctorialGl2Theory.linkGrade (B.link i) (degree i)) →
      C.spec target (I.toClosedDiskMovies.op B (PiTensorProduct.tprod ℚ x)) =
        g (PiTensorProduct.tprod ℚ x)) :
    C.spec target ∘ₗ I.toClosedDiskMovies.op B = g :=
  piTensor_ext_linkGrade (T := I.toFunctorialGl2Theory) fun degree x hx => h degree x hx

end LeeOrientationComparison

end LeeOrientationBridge

/-! ### Part 3: `CalibratedArcGluingPackage` (C3→C9 handoff) -/

section CalibratedPackage

variable {R k : Type} [CommRing R] [Field k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R} {hT : Transcendental k P.teeVal}

/-- **Unified C3→C9 calibrated arc gluing package** (nodes C3, C5a, K.5b.lee.ball;
F Theorem 1.1, l.237–287, 1294–1302).

Packages `ArcDiskGluingInputs P hT` together with a calibrated
`MarkedMeridionalCut.GeometricBendMarking` on its assembled `DerivedGluingTheory k`, exporting
`G : DerivedGluingTheory k`, `G.marking.cylinder`, `G.marking.reindex_ball`, `opposite_fails`,
and `K : MarkedMeridionalCut.GeometricBendMarking G` (directly feeding C9's
`SignedCutPlacement.bendMarking`). -/
structure CalibratedArcGluingPackage (P : Pigments R) (hT : Transcendental k P.teeVal) where
  /-- Underlying arc-theory gluing inputs assembling `DerivedGluingTheory k`. -/
  arcInputs : ArcDiskGluingInputs P hT
  /-- Calibrated geometric bend marking on `arcInputs.toDerivedGluingTheory`, directly feeding
  C9's `SignedCutPlacement.bendMarking`. -/
  bendMarking : MarkedMeridionalCut.GeometricBendMarking arcInputs.toDerivedGluingTheory

namespace CalibratedArcGluingPackage

/-- Build `CalibratedArcGluingPackage` directly from `ArcDiskGluingInputs` and
`LeeCalibratedBendInputs` (movie-adjunction cup/cap snake calibration). -/
def ofLeeCalibrated (I : ArcDiskGluingInputs P hT)
    (B : LeeCalibratedBendInputs.{u, v, u', v'} I) :
    CalibratedArcGluingPackage P hT where
  arcInputs := I
  bendMarking := B.toGeometricBendMarking

/-- Build `CalibratedArcGluingPackage` directly from `ArcDiskGluingInputs`, spanning open
matching-Hom generators, and direct `ofArcBend` ball-evaluation agreement. -/
def ofArcBendReads (I : ArcDiskGluingInputs P hT)
    (movie : ∀ {m : ℕ}, Matching m → Matching m → Type)
    (disk : ∀ {m : ℕ} (a b : Matching m), movie a b →
      (((Gl2DiskTheory.arc P hT).disk m).Hom ((Gl2DiskTheory.arc P hT).web a)
        ((Gl2DiskTheory.arc P hT).web b)).H)
    (ball : ∀ {m : ℕ} (a b : Matching m), movie a b →
      BallFilling I.toFunctorialGl2Theory.linkHomology (I.round a b))
    (spanDisk : ∀ {m : ℕ} (a b : Matching m), Submodule.span k (Set.range (disk a b)) = ⊤)
    (reads : ∀ {m : ℕ} (a b : Matching m) (i : movie a b),
      I.bend a b (disk a b i) =
        I.toClosedDiskMovies.op (ball a b i).geometry (⨂ₜ[k] j, (ball a b i).label j)) :
    CalibratedArcGluingPackage P hT where
  arcInputs := I
  bendMarking :=
    GeometricBendMarking.ofArcBendReads I movie disk ball spanDisk reads

variable (pkg : CalibratedArcGluingPackage P hT)

/-- The assembled C3 `DerivedGluingTheory k`. -/
def toDerivedGluingTheory : DerivedGluingTheory k :=
  pkg.arcInputs.toDerivedGluingTheory

/-- The calibrated C9 `MarkedMeridionalCut.GeometricBendMarking` on `pkg.toDerivedGluingTheory`,
directly feeding `SignedCutPlacement.bendMarking`. -/
def toGeometricBendMarking :
    MarkedMeridionalCut.GeometricBendMarking pkg.toDerivedGluingTheory :=
  pkg.bendMarking

/-- Definitional identification of the underlying disk theory with `Gl2DiskTheory.arc P hT`. -/
theorem toDerivedGluingTheory_gl2 :
    pkg.toDerivedGluingTheory.gl2 = Gl2DiskTheory.arc P hT :=
  rfl

/-- Definitional identification of the coherent disk algebra with the stationary arc disk turn. -/
theorem toDerivedGluingTheory_disks :
    pkg.toDerivedGluingTheory.disks = CoherentDiskAlgebra.stationary (Gl2DiskTheory.arc P hT) :=
  rfl

/-- Concrete equatorial unknot cone for the one-arc self-closure. -/
theorem round_oneArc_cone :
    (pkg.toDerivedGluingTheory.marking.evaluator.round Matching.oneArc Matching.oneArc).cone =
      {x : E4 | x ≠ 0 ∧ x 2 = 0 ∧ x 3 = 0} :=
  pkg.toDerivedGluingTheory.marking.evaluator.unknot_cone

/-- Concrete equatorial unknot framing germ for the one-arc self-closure. -/
theorem round_oneArc_frame :
    ∀ᶠ x in 𝓝ˢ (pkg.toDerivedGluingTheory.marking.evaluator.round
        Matching.oneArc Matching.oneArc).cone,
      (pkg.toDerivedGluingTheory.marking.evaluator.round Matching.oneArc Matching.oneArc).f x =
        ‖x‖⁻¹ • (WithLp.toLp 2 ![x 2, x 3] : E2) :=
  pkg.toDerivedGluingTheory.marking.evaluator.unknot_frame

/-- `SignedBallMarking.cylinder` on `pkg.toDerivedGluingTheory`. -/
theorem cylinder {a b : FramedLink} (c : SphericalCobordism a b)
    (v : ∀ i, pkg.toDerivedGluingTheory.lasagna.algebra.H (c.filling.link i)) :
    pkg.toDerivedGluingTheory.marking.label b
        (pkg.toDerivedGluingTheory.lasagna.algebra.ev { c.filling with label := v }) =
      pkg.toDerivedGluingTheory.marking.evaluator.signed.cobordismMap c
        (c.input ▸ pkg.toDerivedGluingTheory.marking.label _
          (v ⟨0, by have := c.one; omega⟩)) :=
  pkg.toDerivedGluingTheory.marking.cylinder c v

/-- `ClosedDiskMovies.op_cylinder` on `pkg.arcInputs.toClosedDiskMovies`. -/
theorem op_cylinder {a b : FramedLink} (c : SphericalCobordism a b)
    (x : ∀ i, pkg.arcInputs.toFunctorialGl2Theory.linkHomology (c.filling.link i)) :
    pkg.arcInputs.toClosedDiskMovies.op c.filling (⨂ₜ[k] i, x i) =
      pkg.arcInputs.toFunctorialGl2Theory.cobordismMap c
        (c.input ▸ x ⟨0, by have := c.one; omega⟩) :=
  pkg.arcInputs.toClosedDiskMovies.op_cylinder
    pkg.arcInputs.toSplitPresentations.states_mem_grade
    pkg.arcInputs.toSplitPresentations.toBallReadings
    pkg.arcInputs.toSplitPresentations.represents_splitReading
    pkg.arcInputs.toKhovanovLasagnaLaws c x

/-- `SignedBallMarking.reindex_ball` on `pkg.toDerivedGluingTheory`. -/
theorem reindex_ball {ℓ : FramedLink}
    (B : BallFilling pkg.toDerivedGluingTheory.lasagna.algebra.H ℓ)
    (e : Equiv.Perm (Fin B.n)) (h q : Fin B.n → ℤ)
    (homogeneous : ∀ i,
      pkg.toDerivedGluingTheory.marking.label _ (B.label i) ∈
        (pkg.toDerivedGluingTheory.marking.evaluator.signed.linkComplex (B.link i)).Hdeg
          (h i) (q i)) :
    pkg.toDerivedGluingTheory.lasagna.algebra.ev (B.reindex e) =
      ((Lasagna.SignedInputs.sign h (Equiv.refl _) e : ℤ) : k) •
        pkg.toDerivedGluingTheory.lasagna.algebra.ev B :=
  pkg.toDerivedGluingTheory.marking.reindex_ball B e h q homogeneous

/-- Unsigned permutation invariance on `pkg.toDerivedGluingTheory` when all input homological
degrees are even (in particular, degree `0`). -/
theorem reindex_ball_even {ℓ : FramedLink}
    (B : BallFilling pkg.toDerivedGluingTheory.lasagna.algebra.H ℓ)
    (e : Equiv.Perm (Fin B.n)) (h q : Fin B.n → ℤ) (heven : ∀ i, h i % 2 = 0)
    (homogeneous : ∀ i,
      pkg.toDerivedGluingTheory.marking.label _ (B.label i) ∈
        (pkg.toDerivedGluingTheory.marking.evaluator.signed.linkComplex (B.link i)).Hdeg
          (h i) (q i)) :
    pkg.toDerivedGluingTheory.lasagna.algebra.ev (B.reindex e) =
      pkg.toDerivedGluingTheory.lasagna.algebra.ev B := by
  have hre := pkg.reindex_ball B e h q homogeneous
  rw [Lasagna.SignedInputs.sign_eq_one_of_even heven] at hre
  simpa only [Units.val_one, Int.cast_one, one_smul] using hre

/-- Rounding quantum shift on `pkg.toDerivedGluingTheory` is `arcRoundShift = -m`. -/
theorem roundShift_eq {m : ℕ} (a b : Matching m) :
    pkg.toDerivedGluingTheory.marking.evaluator.roundShift a b = -(m : ℤ) :=
  rfl

/-- Grading shift of the calibrated bend on `pkg.toDerivedGluingTheory`. -/
theorem bend_grade {m : ℕ} (a b : Matching m) (h q : ℤ) :
    ((((Gl2DiskTheory.arc P hT).disk m).Hom ((Gl2DiskTheory.arc P hT).web a)
        ((Gl2DiskTheory.arc P hT).web b)).Hdeg h q).map
      (pkg.toDerivedGluingTheory.marking.evaluator.bend a b).toLinearMap =
      (pkg.arcInputs.toFunctorialGl2Theory.linkComplex (pkg.arcInputs.round a b)).Hdeg h
        (q + -(m : ℤ)) :=
  pkg.arcInputs.toDerivedGluingTheory_bend_grade a b h q

/-- Both directions of the marked bend on `pkg.toDerivedGluingTheory` recover the open and rounded
evaluations of every generator movie. -/
theorem snake_readings {m : ℕ} (a b : Matching m) (i : (pkg.bendMarking.movies a b).Movie) :
    unbend pkg.toDerivedGluingTheory a b (Skein.mk ((pkg.bendMarking.movies a b).ball i)) =
      (pkg.bendMarking.movies a b).disk i ∧
    pkg.toDerivedGluingTheory.marking.evaluator.turnedBend a b
        (((pkg.toDerivedGluingTheory.disks.turn m).map
          ((Gl2DiskTheory.arc P hT).web a) ((Gl2DiskTheory.arc P hT).web b)).mapH
            ((pkg.bendMarking.movies a b).disk i)) =
      pkg.toDerivedGluingTheory.marking.label _
        (pkg.toDerivedGluingTheory.lasagna.algebra.ev ((pkg.bendMarking.movies a b).ball i)) :=
  (pkg.bendMarking.movies a b).snake_readings (pkg.bendMarking.reads a b) i

/-- **Sign rigidity at every matching `a : Matching m`**: the negated bend fails `Reads` on
`pkg.toDerivedGluingTheory` (F l.1296–1302). -/
theorem opposite_fails [CharZero k] {m : ℕ} (a : Matching m) :
    ¬ (pkg.bendMarking.movies a a).Reads
      (-(pkg.toDerivedGluingTheory.marking.evaluator.bend a a).toLinearMap) :=
  pkg.bendMarking.opposite_fails a

end CalibratedArcGluingPackage

/-- **Geometric split-movie `GeometricBendMarking` assembly**: given `GeometricSplitMovieData`
(`MultiInputKhovanovBridge`) with matching bends and movie-adjunction cup/cap snake calibration,
assembles `MarkedMeridionalCut.GeometricBendMarking` directly on
`D.toDerivedGluingTheory` (nodes C3, C5a, C9). -/
def MarkedMeridionalCut.GeometricBendMarking.ofGeometricSplitSnake
    {T : FunctorialGl2Theory.{0, 0, 0} k} (D : GeometricSplitMovieData T)
    (round : ∀ {m}, Matching m → Matching m → FramedLink)
    (unknotCone : (round Matching.oneArc Matching.oneArc).cone =
      {x | x ≠ 0 ∧ x 2 = 0 ∧ x 3 = 0})
    (unknotFrame : ∀ᶠ x in 𝓝ˢ (round Matching.oneArc Matching.oneArc).cone,
      (round Matching.oneArc Matching.oneArc).f x = ‖x‖⁻¹ • (WithLp.toLp 2 ![x 2, x 3] : E2))
    (bend : ∀ {m} (a b : Matching m),
      ((T.toGl2DiskTheory.disk m).Hom (T.toGl2DiskTheory.web a)
        (T.toGl2DiskTheory.web b)).H ≃ₗ[k] T.linkHomology (round a b))
    (roundShift : ∀ {m}, Matching m → Matching m → ℤ)
    (bendGrade : ∀ {m} (a b : Matching m) h q,
      (((T.toGl2DiskTheory.disk m).Hom (T.toGl2DiskTheory.web a)
          (T.toGl2DiskTheory.web b)).Hdeg h q).map (bend a b).toLinearMap =
        (T.linkComplex (round a b)).Hdeg h (q + roundShift a b))
    (movie : ∀ {m : ℕ}, Matching m → Matching m → Type)
    (disk : ∀ {m : ℕ} (a b : Matching m), movie a b →
      ((T.toGl2DiskTheory.disk m).Hom (T.toGl2DiskTheory.web a)
        (T.toGl2DiskTheory.web b)).H)
    (ball : ∀ {m : ℕ} (a b : Matching m), movie a b →
      BallFilling T.linkHomology (round a b))
    (spanDisk : ∀ {m : ℕ} (a b : Matching m), Submodule.span k (Set.range (disk a b)) = ⊤)
    {Closed Open : Type*} [Category Closed] [Category Open]
    {L : Closed ⥤ Open} {R : Open ⥤ Closed} (adj : L ⊣ R) (vac : Closed)
    (web : ∀ {m : ℕ}, Matching m → Matching m → Open)
    (openCoord : ∀ {m : ℕ} (a b : Matching m),
      ((T.toGl2DiskTheory.disk m).Hom (T.toGl2DiskTheory.web a)
        (T.toGl2DiskTheory.web b)).H ≃ (L.obj vac ⟶ web a b))
    (closedCoord : ∀ {m : ℕ} (a b : Matching m),
      T.linkHomology (round a b) ≃ (vac ⟶ R.obj (web a b)))
    (cup : ∀ {m : ℕ} (a b : Matching m) (i : movie a b),
      closedCoord a b (bend a b (disk a b i)) =
        adj.unit.app vac ≫ R.map (openCoord a b (disk a b i)))
    (cap : ∀ {m : ℕ} (a b : Matching m) (i : movie a b),
      L.map (closedCoord a b (D.toLasagnaAlgebra.ev (ball a b i))) ≫
        adj.counit.app (web a b) = openCoord a b (disk a b i)) :
    MarkedMeridionalCut.GeometricBendMarking
      (D.toDerivedGluingTheory round unknotCone unknotFrame bend roundShift bendGrade) :=
  let G := D.toDerivedGluingTheory round unknotCone unknotFrame bend roundShift bendGrade
  { movies := fun a b =>
      { Movie := movie a b
        disk := disk a b
        ball := ball a b
        span_disk := spanDisk a b }
    reads := fun a b =>
      let M : MarkedMeridionalCut.RoundedMovies G a b :=
        { Movie := movie a b
          disk := disk a b
          ball := ball a b
          span_disk := spanDisk a b }
      M.reads_of_snake adj vac (web a b) (openCoord a b) (closedCoord a b) (cup a b) (cap a b) }

/-- **Characteristic-zero Laurent reduction for calibrated C3→C9 handoff**: over any
characteristic-zero field `k`, a `CalibratedArcGluingPackage` at `Pigments.laurent i hi` supplies
a `DerivedGluingTheory k` paired with its calibrated `MarkedMeridionalCut.GeometricBendMarking`
(feeding both C3's `exists_derivedGluingTheory` and C9's `SignedCutPlacement.bendMarking`). -/
theorem exists_calibratedDerivedGluingTheory_of_laurent (k : Type) [Field k] [CharZero k]
    (h : ∀ (i : AlgebraicClosure k) (hi : i ^ 2 = -1),
      letI := algebraicClosureInvertibleTwo k
      letI := laurentInvertibleTwo k
      Nonempty (CalibratedArcGluingPackage (k := k) (Pigments.laurent i hi)
        (Pigments.laurent_transcendental i hi (algebraMap k (AlgebraicClosure k)).injective))) :
    Nonempty (Σ G : DerivedGluingTheory k, MarkedMeridionalCut.GeometricBendMarking G) := by
  let _ := algebraicClosureInvertibleTwo k
  let _ := laurentInvertibleTwo k
  obtain ⟨i, hi, _⟩ := exists_laurentPigments k
  obtain ⟨pkg⟩ := h i hi
  exact ⟨⟨pkg.toDerivedGluingTheory, pkg.toGeometricBendMarking⟩⟩

end CalibratedPackage

end ExoticS4
