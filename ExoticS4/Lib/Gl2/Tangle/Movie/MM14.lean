/- Circle-bearing MM14 placements (F l.1272–1283; Bar-Natan l.1931–1938). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.BentMorse
public import ExoticS4.Lib.Gl2.Tangle.Movie.CircleHom

/-!
# The two birth/R2 placements of MM14

Reglue the R2 boundary before closing either cut. Its surviving matching is then
an interval plus a circle, rather than the single interval of `MovieTool.Bent`.
All maps below use the existing R2 contractions and explicit presentation cylinders.
The two final crossing diagrams are retained separately: identifying them by the
geometric planar movie is an additional obligation.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.Gl2.Tangle.MovieMove.MM14
open CategoryTheory Equiv
open MovieTool
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Swap the two incoming R2 boundary points before closing one of the cuts. -/
def exterior (b : Bool) : DiagramContext P k Bool Unit :=
  .close (Bent.cut b) (.reglue (swap false true) .hole)

/-- Both concrete R2 alignments in the circle-bearing closure. -/
def bigon (parallel b : Bool) : Diagram P k Unit :=
  (exterior b).plug (if parallel then ReidemeisterDiagram.parallelBigon
    else ReidemeisterDiagram.antiparallelBigon)

/-- The exact interval-plus-circle survivor of the placed R2 contraction. -/
def survivor (b : Bool) : FoamCat P k Unit :=
  (FoamCat.reindex (Bent.cut b)).obj
    ((FoamCat.reglue (swap false true)).obj FoamCat.swapArcs)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The boundary swap changes the exchanged matching into the identity matching. -/
theorem reglued_swap_web :
    (FoamCat.swapArcs (P := P) (k := k)).web.reglue (swap false true) =
      (FoamCat.twoArcs (P := P) (k := k)).web := by
  apply Web.ext
  · apply Equiv.ext
    intro a
    change ((FoamCat.swapArcs (P := P) (k := k)).web.reglue (swap false true)).next
      ((FoamCat.swapArcs (P := P) (k := k)).web.out a) = a
    rw [Web.reglue_next_out]
    cases a <;> rfl
  · rfl

/-- The circle-bearing survivor is exactly the turned two-arc smoothing of #270. -/
theorem survivor_eq (b : Bool) : survivor (P := P) (k := k) b =
    BentMorse.saddleSource false b :=
  congrArg (fun W : Web Bool Bool =>
    (⟨Bool, W.reindex (Bent.cut b), 0⟩ : FoamCat P k Unit)) reglued_swap_web

/-- Both placements have an explicit cylinder from the same core interval and circle. -/
def circleIso (b : Bool) :
    (FoamCat.curlCore (P := P) (k := k)).circleObject ≅ survivor b :=
  (FoamCat.curlCircleIso 0).trans
    (((eqToIso (survivor_eq b)).trans (BentMorse.saddleSourceIso false b)).symm)

/-- The survivor complex, with both closure functors and its presentation cylinders. -/
def survivorComplexIso (b : Bool) :
    ((exterior (P := P) (k := k) b).plug ReidemeisterDiagram.r2Strands).complex ≅
      Cx.single FoamCat.curlCore.circleObject 0 :=
  (((Cx.map (FoamCat.reindex (Bent.cut b))).mapIso
    (eqToIso (Cx.map_single (FoamCat.reglue (swap false true)) FoamCat.swapArcs 0))).trans
      (eqToIso (Cx.map_single (FoamCat.reindex (Bent.cut b))
        ((FoamCat.reglue (swap false true)).obj FoamCat.swapArcs) 0))).trans
          (Cx.singleIso (circleIso b).symm 0)

/-- Contract the actual four-term placed R2 complex to the interval plus circle.
Both alignment choices use the original explicit R2 maps and homotopies. -/
def toCircle (parallel b : Bool) :
    Cx.HEquiv (bigon (P := P) (k := k) parallel b).complex
      (Cx.single FoamCat.curlCore.circleObject 0) :=
  (((Bent.localEquiv parallel).map (FoamCat.reglue (swap false true))).map
    (FoamCat.reindex (Bent.cut b))).trans (Cx.HEquiv.ofIso (survivorComplexIso b))

/-- The framed interval at the top of each downward birth clip. -/
abbrev birthSource : FoamCat P k Unit := FoamCat.curlCore.shiftBy 1

/-- The framed interval at the end of each upward death clip. -/
abbrev deathTarget : FoamCat P k Unit := FoamCat.curlCore.shiftBy (-1)

/-- Actual placed R2 events, including the fixed survivor cylinders. -/
inductive Event : {C : Type} → Diagram P k C → Diagram P k C → Type
  | insert (parallel b : Bool) :
      Event (.flat FoamCat.curlCore.circleObject) (bigon parallel b)
  | remove (parallel b : Bool) :
      Event (bigon parallel b) (.flat FoamCat.curlCore.circleObject)

namespace Event
/-- Evaluate with the two original R2 contractions; no map is a caller input. -/
def map {C : Type} {D E : Diagram P k C} : Event D E → (D.complex ⟶ E.complex)
  | .insert parallel b => (toCircle parallel b).inv
  | .remove parallel b => (toCircle parallel b).hom
end Event

/-- Birth on the specified side of the interval, followed by its placed R2 insertion. -/
def down (parallel b : Bool) : Movie (Event (P := P) (k := k))
    (.flat birthSource) (bigon parallel b) :=
  .then (.morse (.birth birthSource)) (.event (.insert parallel b))

/-- The actual reverse clip: placed R2 removal followed by the Morse death. -/
def up (parallel b : Bool) : Movie (Event (P := P) (k := k))
    (bigon parallel b) (.flat deathTarget) :=
  .then (.event (.remove parallel b)) (.morse (.death deathTarget))

/-- The birth's exact shift arithmetic agrees with the undotted core cup. -/
theorem birthMap_eq : (birthSource (P := P) (k := k)).birthMap =
    Cx.singleMap FoamCat.curlCore.circleCup 0 := rfl

/-- The reverse shift arithmetic agrees with the undotted core cap. -/
theorem deathMap_eq : (deathTarget (P := P) (k := k)).deathMap =
    Cx.singleMap FoamCat.curlCore.circleCap 0 := rfl

/-- The computed contraction sends every downward clip to the actual undotted cup.
This checks the full chain maps; it is not an independent ETW normalization test. -/
theorem reduced_down (parallel b : Bool) :
    ((down (P := P) (k := k) parallel b).map Event.map) ≫ (toCircle parallel b).hom =
      Cx.singleMap FoamCat.curlCore.circleCup 0 :=
  Cx.single_homotopic_eq (by
    simpa only [down, Movie.map, Morse.map, Event.map, birthMap_eq,
      Category.assoc, Category.comp_id] using
      (toCircle (P := P) (k := k) parallel b).inv_hom.comp_right
        (Cx.singleMap FoamCat.curlCore.circleCup 0))

/-- The computed upward clip is the actual undotted cap after the same survivor cylinder. -/
theorem reduced_up (parallel b : Bool) :
    (toCircle (P := P) (k := k) parallel b).inv ≫ ((up parallel b).map Event.map) =
      Cx.singleMap FoamCat.curlCore.circleCap 0 :=
  Cx.single_homotopic_eq (by
    simpa only [up, Movie.map, Morse.map, Event.map, deathMap_eq,
      Category.assoc, Category.id_comp] using
      (toCircle (P := P) (k := k) parallel b).inv_hom.comp_left
        (Cx.singleMap FoamCat.curlCore.circleCap 0))

/-- An explicit comparison between the two final complexes, computed by the two
R2 contractions. It is not asserted to be the geometric planar identification. -/
def endpointComparison (parallel : Bool) :
    Cx.HEquiv (bigon (P := P) (k := k) parallel false).complex
      (bigon parallel true).complex :=
  (toCircle parallel false).trans (toCircle parallel true).symm

/-- The birth placements agree across their computed R2-induced endpoint comparison. -/
theorem down_endpointComparison (parallel : Bool) :
    (down (P := P) (k := k) parallel false).map Event.map ≫
      (endpointComparison parallel).hom = (down parallel true).map Event.map := by
  change (down (P := P) (k := k) parallel false).map Event.map ≫
    ((toCircle parallel false).hom ≫ (toCircle parallel true).inv) =
      Cx.singleMap FoamCat.curlCore.circleCup 0 ≫ (toCircle parallel true).inv
  rw [← Category.assoc, reduced_down]

/-- The death placements have the same compatibility in the reverse direction. -/
theorem up_endpointComparison (parallel : Bool) :
    (endpointComparison (P := P) (k := k) parallel).hom ≫
      (up parallel true).map Event.map = (up parallel false).map Event.map := by
  change ((toCircle (P := P) (k := k) parallel false).hom ≫
    (toCircle parallel true).inv) ≫ (up parallel true).map Event.map =
      (toCircle parallel false).hom ≫ Cx.singleMap FoamCat.curlCore.circleCap 0
  rw [Category.assoc, reduced_up]

/-- The downward certificate uses the generated Hom from the shifted core to the core
with a circle. -/
abbrev DownHomCoordinate :=
  ((birthSource (P := P) (k := k)) ⟶ FoamCat.curlCore.circleObject) ≃ₗ[k] k

/-- The upward certificate uses the generated Hom to the core with shift minus one. -/
abbrev UpHomCoordinate :=
  ((FoamCat.curlCore (P := P) (k := k)).circleObject ⟶ deathTarget) ≃ₗ[k] k

/-- The actual downward bending/cancellation reduction to which that coordinate applies. -/
def downReduction (parallel b : Bool) :
    Cx.LocalHomReduction (Diagram.flat (birthSource (P := P) (k := k))).complex
      (bigon parallel b).complex (Cx.single birthSource 0)
      (Cx.single FoamCat.curlCore.circleObject 0) :=
  Cx.LocalHomReduction.ofHEquivs (Cx.HEquiv.refl _) (toCircle parallel b)

/-- The reverse reduction uses the same computed maps, with no new contraction input. -/
def upReduction (parallel b : Bool) :
    Cx.LocalHomReduction (bigon (P := P) (k := k) parallel b).complex
      (Diagram.flat deathTarget).complex (Cx.single FoamCat.curlCore.circleObject 0)
      (Cx.single deathTarget 0) :=
  Cx.LocalHomReduction.ofHEquivs (toCircle parallel b) (Cx.HEquiv.refl _)

/-- The reduced birth clip has coordinate one in any cup-normalized coordinate. -/
theorem down_coordinate_one (parallel b : Bool)
    (e : DownHomCoordinate (P := P) (k := k)) (he : e FoamCat.curlCore.circleCup = 1) :
    (Cx.singleSimpleLocalHom 0 e).coefficient
      ((downReduction parallel b).bend ((down parallel b).map Event.map)) = 1 := by
  change e (((𝟙 _ ≫ (down (P := P) (k := k) parallel b).map Event.map ≫
    (toCircle parallel b).hom).f () ())) = 1
  rw [Category.id_comp, reduced_down]
  exact he

/-- The upward test requires the normalized integral cap coordinate, not circle endomorphisms. -/
theorem up_coordinate_one (parallel b : Bool)
    (e : UpHomCoordinate (P := P) (k := k)) (he : e FoamCat.curlCore.circleCap = 1) :
    (Cx.singleSimpleLocalHom 0 e).coefficient
      ((upReduction parallel b).bend ((up parallel b).map Event.map)) = 1 := by
  change e ((((toCircle (P := P) (k := k) parallel b).inv ≫
    (up parallel b).map Event.map ≫ 𝟙 _).f () ())) = 1
  rw [Category.comp_id, reduced_up]
  exact he

/-- The actual integral cup Hom line of the local interval and circle. -/
def downIntegralCoordinate [CharZero R] : DownHomCoordinate (P := P) (k := ℤ) :=
  FoamCat.matchingCircleCupHomEquiv (⟨1⟩ : Arc P ℤ Unit) 0 Int.cast_injective

/-- The actual integral cap Hom line of the same local model. -/
def upIntegralCoordinate [CharZero R] : UpHomCoordinate (P := P) (k := ℤ) :=
  FoamCat.matchingCircleCapHomEquiv (⟨1⟩ : Arc P ℤ Unit) 0 Int.cast_injective

/-- The existing birth clip has integral coordinate +1 for each alignment and cut. -/
theorem down_integral_one [CharZero R] (parallel b : Bool) :
    (Cx.singleSimpleLocalHom 0 (downIntegralCoordinate (P := P))).coefficient
      ((downReduction parallel b).bend ((down parallel b).map Event.map)) = 1 :=
  down_coordinate_one parallel b downIntegralCoordinate
    (congrArg downIntegralCoordinate (FoamCat.matchingCircleCupHomEquiv_symm_one
      (⟨1⟩ : Arc P ℤ Unit) 0 Int.cast_injective).symm |>.trans
        (downIntegralCoordinate.apply_symm_apply 1))

/-- The existing death clip has integral coordinate +1 for each alignment and cut. -/
theorem up_integral_one [CharZero R] (parallel b : Bool) :
    (Cx.singleSimpleLocalHom 0 (upIntegralCoordinate (P := P))).coefficient
      ((upReduction parallel b).bend ((up parallel b).map Event.map)) = 1 :=
  up_coordinate_one parallel b upIntegralCoordinate
    (congrArg upIntegralCoordinate (FoamCat.matchingCircleCapHomEquiv_symm_one
      (⟨1⟩ : Arc P ℤ Unit) 0 Int.cast_injective).symm |>.trans
        (upIntegralCoordinate.apply_symm_apply 1))

end ExoticS4.Gl2.Tangle.MovieMove.MM14
