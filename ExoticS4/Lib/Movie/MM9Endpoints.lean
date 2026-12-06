module

public import ExoticS4.Lib.Movie.ExceptionalModel
public import ExoticS4.Lib.Movie.FramedVocabulary
public import ExoticS4.Lib.Gl2.Tangle.Movie.Reidemeister

/-!
# Geometric endpoints of the MM9 overlap

Bar–Natan Figure 12, l.1308–1319, and F l.596–601, 1272–1283.
The two placed R2 moves share the same middle level of the cubic double
locus. Both blue strands are oriented by increasing graph coordinate.
The ordered depths are fixed, and swapping the displayed coordinates
gives the mirrored crossings. This reads the geometric overlap before
checking the two explicit algebraic cut systems.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.MM9Endpoints

open ExceptionalModel
open ExceptionalQuadruple (Plane planarDet)

/-- Regular model levels before, between and after the two R2 events. -/
inductive Scene
  | before
  | middle
  | after
  deriving DecidableEq

namespace Scene

/-- A positive outer parameter and three regular movie heights. -/
def height : Scene → ℝ
  | .before => -3 / 256
  | .middle => 0
  | .after => 3 / 256

/-- The fixed sheet of the actual MM9 model. Blue travels in increasing `u`. -/
def lower (scene : Scene) (u : ℝ) : FlagAmbientSpace :=
  (doubleGraph fun s t v => t - cubicHeight s v).sheet (1 / 64) (0 : Fin 2) (scene.height, u)

/-- The moving sheet, at depth one, with the same blue direction. -/
def upper (scene : Scene) (u : ℝ) : FlagAmbientSpace :=
  (doubleGraph fun s t v => t - cubicHeight s v).sheet (1 / 64) (1 : Fin 2) (scene.height, u)

/-- The planar coordinates in the mirrored movie. -/
def mirror (p : FlagAmbientSpace) : Plane := (p.1.2.1, p.1.1)

/-- The two actual sheets are always disjoint in space and the same sheet
stays over at all three crossings. -/
theorem depth_order (scene : Scene) (u v : ℝ) : (scene.lower u).2 < (scene.upper v).2 := by
  change (0 : ℝ) < 1
  norm_num

/-- A projected intersection must use the same graph parameter on both sheets. -/
theorem crossing_iff (scene : Scene) (u v : ℝ) :
    mirror (scene.lower u) = mirror (scene.upper v) ↔
      u = v ∧ cubicHeight (1 / 64) v = scene.height := by
  change ((0 : ℝ), u) = (scene.height - cubicHeight (1 / 64) v, v) ↔ _
  grind [Prod.ext_iff]

/-- Exact crossing positions in all three regular levels. -/
theorem crossings (scene : Scene) (u : ℝ) :
    mirror (scene.lower u) = mirror (scene.upper u) ↔
      match scene with
      | .before => u = -1 / 4
      | .middle => u = -1 / 8 ∨ u = 0 ∨ u = 1 / 8
      | .after => u = 1 / 4 := by
  simp only [crossing_iff, true_and]
  cases scene
  · change u ^ 3 - (1 / 64) * u = -3 / 256 ↔ u = -1 / 4
    constructor
    · intro h
      have hf : (u + 1 / 4) * ((u - 1 / 8) ^ 2 + 1 / 32) = 0 := by
        linear_combination h
      rcases mul_eq_zero.mp hf with h | h
      · linarith
      · nlinarith [sq_nonneg (u - 1 / 8)]
    · rintro rfl
      norm_num
  · change u ^ 3 - (1 / 64) * u = 0 ↔ u = -1 / 8 ∨ u = 0 ∨ u = 1 / 8
    have h : (u + 1 / 8) * u * (u - 1 / 8) = u ^ 3 - (1 / 64) * u := by ring
    rw [← h, mul_eq_zero, mul_eq_zero]
    grind
  · change u ^ 3 - (1 / 64) * u = 3 / 256 ↔ u = 1 / 4
    constructor
    · intro h
      have hf : (u - 1 / 4) * ((u + 1 / 8) ^ 2 + 1 / 32) = 0 := by
        linear_combination h
      rcases mul_eq_zero.mp hf with h | h
      · linarith
      · nlinarith [sq_nonneg (u + 1 / 8)]
    · rintro rfl
      norm_num

/-- The crossing determinant reads the oriented overpass vector first in the
mirrored plane. The two blue tangent vectors point toward increasing `u`. -/
def crossingDet (scene : Scene) (u : ℝ) : ℝ :=
  planarDet (deriv (mirror ∘ scene.upper) u) (deriv (mirror ∘ scene.lower) u)

/-- Exact signed determinant on the two actual oriented sheets. -/
theorem crossingDet_eq (scene : Scene) (u : ℝ) :
    scene.crossingDet u = 1 / 64 - 3 * u ^ 2 := by
  have hU : HasDerivAt (mirror ∘ scene.lower) (0, 1) u := by
    simpa [lower, doubleGraph, mirror, Function.comp_def] using
      (hasDerivAt_const u (0 : ℝ)).prodMk (hasDerivAt_id u)
  have hO : HasDerivAt (mirror ∘ scene.upper) (-(3 * u ^ 2 - 1 / 64), 1) u := by
    simpa [upper, doubleGraph, mirror, Function.comp_def] using
      (((hasDerivAt_cubicHeight (1 / 64) u).const_sub scene.height).prodMk (hasDerivAt_id u))
  rw [crossingDet, hO.deriv, hU.deriv]
  simp [planarDet]

/-- In shared left-to-right order the overlap crossings have signs `-,+,-`.
Each R2 uses a neighboring opposite-sign pair and the two pairs share the
middle crossing. Both outer regular scenes have the remaining negative sign. -/
theorem crossing_signs :
    Scene.before.crossingDet (-1 / 4) < 0 ∧
    Scene.middle.crossingDet (-1 / 8) < 0 ∧ 0 < Scene.middle.crossingDet 0 ∧
    Scene.middle.crossingDet (1 / 8) < 0 ∧ Scene.after.crossingDet (1 / 4) < 0 := by
  norm_num [crossingDet_eq]

end Scene

/-- At each R2 the left-to-right orientation is parallel. The earlier tangency
is on the right and the later tangency is on the left of the common clip. -/
theorem tangencies {t u : ℝ} :
    (t - cubicHeight (1 / 64) u = 0 ∧
      deriv (fun v => t - cubicHeight (1 / 64) v) u = 0) ↔
    (0 < u ∧ t = -(2 * u ^ 3) ∧ 3 * u ^ 2 = 1 / 64) ∨
    (u < 0 ∧ t = -(2 * u ^ 3) ∧ 3 * u ^ 2 = 1 / 64) := by
  rw [cubic_tangency_iff]
  grind


/-- The two positions of the parallel R2 bigon in the three-crossing overlap. -/
inductive Site
  | left
  | right
  deriving DecidableEq

namespace Site

open Gl2.Tangle

/-- A local tab records whether it is on the upper sheet and whether the blue
arrow enters the crossing disc. Both sheets are oriented by increasing
planar graph coordinate. -/
def rightTab (positive : Bool) : Bool ⊕ Bool → Bool × Bool
  | .inl b => (positive, if positive then b else !b)
  | .inr b => (!positive, !b)

/-- Reverse the local cut names when the negative neighbor is to the left.
The negative spectator has the same tabs as the left neighbor. -/
def tab (site : Site) (positive : Bool) (p : Bool ⊕ Bool) : Bool × Bool :=
  rightTab positive (if site = .right then p else p.map (fun b => !b) (fun b => !b))

/-- The oriented smoothings for the two parallel crossings, in either clip.
The positive crossing takes identity and the negative crossing takes swap. -/
theorem oriented_smoothings :
    (∀ (site : Site) (b : Bool), (site.tab true (.inl b)).2 ≠
      (site.tab true (.inr b)).2) ∧
    (∀ (site : Site) (b : Bool), (site.tab false (.inl b)).2 ≠
      (site.tab false (.inr (!b))).2) := by
  constructor <;> intro site b <;> cases site <;> cases b <;> decide

/-- The outgoing tab of a two-crossing cut, read before closing the bigon. -/
def pairOut (site : Site) (c : Bool ⊕ Bool) : Bool × Bool :=
  c.elim (fun b => site.tab true (.inl b)) (fun b => site.tab false (.inl b))

/-- The incoming tab of a two-crossing cut before reglueing. -/
def pairIn (site : Site) (c : Bool ⊕ Bool) : Bool × Bool :=
  c.elim (fun b => site.tab true (.inr b)) (fun b => site.tab false (.inr b))

/-- The two internal bigon joins connect the correct sheets with opposite
blue arrows. The chronological direction reverses between the placements. -/
theorem internal_arrows (site : Site) :
    ((site.pairOut (.inl false)).1 =
        (site.pairIn (FoamCat.bigonPerm (.inl false))).1 ∧
      (site.pairOut (.inl false)).2 ≠
        (site.pairIn (FoamCat.bigonPerm (.inl false))).2) ∧
    ((site.pairOut (.inr false)).1 =
        (site.pairIn (FoamCat.bigonPerm (.inr false))).1 ∧
      (site.pairOut (.inr false)).2 ≠
        (site.pairIn (FoamCat.bigonPerm (.inr false))).2) := by
  cases site <;> decide

/-- The outgoing port of the retained bigon cut. -/
def portOut (site : Site) (b : Bool) : Bool × Bool :=
  site.pairOut (FoamCat.bigonEmb b)

/-- The incoming port of the retained bigon cut. -/
def portIn (site : Site) (b : Bool) : Bool × Bool :=
  site.pairIn (FoamCat.bigonPerm (FoamCat.bigonEmb b))

/-- The flat exchanged matching joins the same two actual blue strands
after an R2 contraction at either site. -/
theorem flat_arrows (site : Site) (b : Bool) :
    (site.portOut b).1 = (site.portIn (!b)).1 ∧
      (site.portOut b).2 ≠ (site.portIn (!b)).2 := by
  cases site <;> cases b <;> decide

/-- The negative spectator cut facing the inserted bigon. -/
def joinedSpectator : Site → Bool
  | .left => true
  | .right => false

/-- Both joins to the negative spectator preserve the same sheet and the
blue orientation. The pair is in the left tensor factor in both presentations. -/
theorem spectator_arrows (site : Site) :
    ((site.portOut false).1 = ((Site.left.tab false) (.inr site.joinedSpectator)).1 ∧
      (site.portOut false).2 ≠ ((Site.left.tab false) (.inr site.joinedSpectator)).2) ∧
    (((Site.left.tab false) (.inl site.joinedSpectator)).1 = (site.portIn false).1 ∧
      ((Site.left.tab false) (.inl site.joinedSpectator)).2 ≠ (site.portIn false).2) := by
  cases site <;> decide

/-- The selected external cut at each physical end of the MM9 overlap.
The two retained ends at a given physical side belong to that one cut. -/
def retainedCut (site : Site) : Bool ↪ Bool ⊕ Bool where
  toFun b :=
    match site, b with
    | .left, false => .inl true
    | .left, true => .inr false
    | .right, false => .inr true
    | .right, true => .inl true
  inj' := by cases site <;> decide

/-- The outer ports are lower at checkerboard outgoing tabs and upper at
checkerboard incoming tabs. Both left ports enter and both right ports leave. -/
theorem external_arrows (site : Site) (b : Bool) :
    (site.retainedCut b).elim site.portOut (fun c => Site.left.tab false (.inl c)) = (false, !b) ∧
    (site.retainedCut b).elim site.portIn (fun c => Site.left.tab false (.inr c)) = (true, !b) := by
  cases site <;> cases b <;> decide

variable {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type}

/-- Place the parallel R2 diagram next to the specified negative spectator. -/
def exterior (site : Site) : DiagramContext P k Bool Bool :=
  .close site.retainedCut (.reglue (Equiv.swap (.inl false) (.inr site.joinedSpectator))
    (.left .hole (.negative FoamCat.swapArcs false true Bool.false_ne_true)))

/-- The two explicit cut presentations of the common three-crossing scene. -/
def expanded (site : Site) : Diagram P k Bool :=
  site.exterior.plug ReidemeisterDiagram.parallelBigon

/-- The one-crossing endpoint at either side of the middle scene. -/
def contracted (site : Site) : Diagram P k Bool :=
  site.exterior.plug ReidemeisterDiagram.r2Strands

/-- Tensor order starts with the middle positive crossing, then the negative
on the chosen side, then the other negative crossing. -/
theorem expanded_signs (site : Site) :
    List.ofFn (Movie.Diagram.crossingSign (site.expanded (P := P) (k := k))) =
      [.positive, .negative, .negative] := by
  cases site <;> rfl

/-- Contracting either pair leaves the other negative crossing. -/
theorem contracted_sign (site : Site) :
    List.ofFn (Movie.Diagram.crossingSign (site.contracted (P := P) (k := k))) =
      [.negative] := by
  cases site <;> rfl

/-- External blue arrows and clockwise mirrored boundary order.
The two lower-sheet ends are checkerboard outgoing. -/
def boundary : DiagramBoundary Bool where
  count := 2
  order :=
    { toFun := fun p =>
        match p with
        | .inl false => 0
        | .inr true => 1
        | .inl true => 2
        | .inr false => 3
      invFun := fun i =>
        if i = 0 then .inl false else if i = 1 then .inr true
        else if i = 2 then .inl true else .inr false
      left_inv := by decide
      right_inv := by decide }
  out_even := by decide
  in_odd := by decide
  blueIn := fun p => p.elim (fun b => !b) (fun b => !b)
  blue_balanced := by decide

/-- Decorate the exact expanded and contracted endpoints.
All crossings are mixed and the correction is the supplied framing
relative to the chosen closure reference on each sheet. -/
def decorate (site : Site) (withBigon : Bool) (framing : Fin 2 → ℤ) :
    FramedDiagram P k boundary where
  diagram := if withBigon then site.expanded else site.contracted
  decoration :=
    { components := 2
      boundaryComponent := fun p => p.elim (fun _ => 0) (fun _ => 1)
      boundary_shape := by
        intro i
        fin_cases i
        · exact Or.inr ⟨.inl false, .inl true, rfl, rfl, by decide⟩
        · exact Or.inr ⟨.inr false, .inr true, rfl, rfl, by decide⟩
      overComponent := fun _ => 1
      underComponent := fun _ => 0
      correction := framing }

/-- The two cuts start with the shared middle crossing in tensor order.
They then exchange the sites of the other two crossings. -/
def crossingPositions : Site → List ℝ
  | .left => [0, -1 / 8, 1 / 8]
  | .right => [0, 1 / 8, -1 / 8]

/-- This tensor ordering agrees with the mirrored signs of the actual
three spatial crossings. -/
theorem expanded_geometry (site : Site) :
    site.crossingPositions.map (fun u => if 0 < Scene.middle.crossingDet u
      then CrossingSign.positive else CrossingSign.negative) =
      List.ofFn (Movie.Diagram.crossingSign (site.expanded (P := P) (k := k))) := by
  rw [expanded_signs]
  cases site <;> norm_num [crossingPositions, Scene.crossingDet_eq]

/-- The literal middle level is common to the two expanded cut diagrams. -/
def scene (site : Site) (withBigon : Bool) : Scene :=
  if withBigon then .middle else if site = .right then .before else .after

end Site

end ExoticS4.Movie.MM9Endpoints
