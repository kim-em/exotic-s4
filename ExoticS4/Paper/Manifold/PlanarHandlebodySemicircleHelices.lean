import ExoticS4.Paper.Manifold.PlanarHandlebodySemicircleEndpoints
import TauCeti.Topology.Circle.Loop

/-! # Parallel wall segments between the labelled cap arcs

For X 1493–1496 every inner-wall segment makes one clockwise turn between
the actual lower and upper junction circles. The reference wall has no
angular turn. Distinct endpoint angles give disjoint parallel segments.
Smooth joins to the cap arcs require a further construction.
-/

open Set Function Topology
open scoped Manifold ContDiff unitInterval
noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

/-- Choose the left or right endpoint of an entire labelled arc
(X 1493–1496). -/
def drawingEndpoint {n : ℕ} (e : Pants.Edge n) (right : Bool) : Region (Pants.genus n) :=
  if right then drawingRightEndpoint e else drawingLeftEndpoint e

/-- The corresponding actual endpoint wall (X 1493–1496). -/
def drawingEndpointWall {n : ℕ} (e : Pants.Edge n) (right : Bool) : WallLabel (Pants.genus n) :=
  if right then some (drawingRightHole e) else drawingLeftWall e

/-- The corresponding actual endpoint angle (X 1493–1496). -/
def drawingEndpointAngle {n : ℕ} (e : Pants.Edge n) (right : Bool) : Circle :=
  if right then drawingRightAngle e else drawingLeftAngle e

/-- Each endpoint is retained in its full labelled arc (X 1493–1496). -/
theorem drawingEndpoint_mem {n : ℕ} (e : Pants.Edge n) (right : Bool) :
    drawingEndpoint e right ∈ drawingArc e := by
  cases right <;> first
    | exact drawingLeftEndpoint_mem e
    | exact drawingRightEndpoint_mem e

/-- Both endpoint parametrizations agree with the actual wall points
(X 1493–1496). -/
theorem drawingEndpoint_wallPoint {n : ℕ} (e : Pants.Edge n) (right : Bool) :
    (drawingEndpoint e right).val =
      wallPoint (drawingEndpointWall e right) (drawingEndpointAngle e right) := by
  cases right <;> first
    | exact drawingLeftEndpoint_wallPoint e
    | exact drawingRightEndpoint_wallPoint e

/-- The wall endpoint selected by a Boolean is the corresponding path
endpoint (X 1493–1496). -/
theorem drawingEndpoint_path {n : ℕ} (e : Pants.Edge n) (right : Bool) :
    drawingEndpoint e right = drawingPath e (if right then 1 else 0) := by
  cases right <;> first
    | exact (drawingPath_zero e).symm
    | exact (drawingPath_one e).symm

/-- Distinct labelled ends give distinct physical endpoint points
(X 1493–1496). -/
theorem drawingEndpoint_injective (n : ℕ) :
    Injective (fun p : Pants.Edge n × Bool => drawingEndpoint p.1 p.2) := by
  intro p q h
  change drawingEndpoint p.1 p.2 = drawingEndpoint q.1 q.2 at h
  by_cases he : p.1 = q.1
  case pos =>
    apply Prod.ext he
    simp only [drawingEndpoint_path, he] at h
    have ht := (drawingPath_isClosedEmbedding q.1).injective h
    cases hp : p.2 <;> cases hq : q.2 <;> simp_all
  case neg =>
    exact False.elim ((disjoint_left.mp (drawingArcs_disjoint n he))
      (drawingEndpoint_mem p.1 p.2) (h.symm ▸ drawingEndpoint_mem q.1 q.2))

/-- On any one wall, distinct labelled ends have distinct angular
parameters (X 1493–1496). -/
theorem drawingEndpointAngles_ne {n : ℕ} {p q : Pants.Edge n × Bool}
    (hne : p ≠ q) (hw : drawingEndpointWall p.1 p.2 = drawingEndpointWall q.1 q.2) :
    drawingEndpointAngle p.1 p.2 ≠ drawingEndpointAngle q.1 q.2 := by
  exact fun ha => hne (drawingEndpoint_injective n (Subtype.ext
    ((drawingEndpoint_wallPoint p.1 p.2).trans
      ((congrArg₂ (wallPoint (g := Pants.genus n)) hw ha).trans
        (drawingEndpoint_wallPoint q.1 q.2).symm))))

/-- The inner-wall angular motion makes one clockwise turn. The
reference wall retains its angle (X 1493–1496). -/
def junctionWallPhase {g : ℕ} (i : WallLabel g) (u : Circle) (t : ℝ) : Circle :=
  match i with
  | none => u
  | some _ => u * Circle.exp (2 * Real.pi * (1 - t))

/-- Every angular motion is continuous (X 1493–1496). -/
theorem junctionWallPhase_continuous {g : ℕ} (i : WallLabel g) (u : Circle) :
    Continuous (junctionWallPhase i u) := by
  cases i <;> unfold junctionWallPhase
  case none => exact continuous_const
  case some =>
    exact continuous_const.mul ((contMDiff_circleExp (m := ∞)).continuous.comp (by fun_prop))

/-- A full wall segment between actual heights minus one and one, with
one clockwise turn on inner walls and no turn on the reference wall
(X 1493–1496). -/
def junctionWallHelix {g : ℕ} (i : WallLabel g) (u : Circle) : C(I, Boundary g) :=
  ⟨fun t => closedWall i (junctionWallPhase i u t,
      ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.property.1, t.property.2]⟩),
    (closedWall_continuous i).comp
      (((junctionWallPhase_continuous i u).comp continuous_subtypeVal).prodMk
        ((show Continuous (fun t : I => 2 * (t : ℝ) - 1) from by fun_prop).subtype_mk _))⟩

/-- Each full wall segment ends at its original angular parameters on
both actual junction circles (X 1493–1496). -/
theorem junctionWallHelix_end {g : ℕ} (i : WallLabel g) (u : Circle) (top : Bool) :
    junctionWallHelix i u (if top then 1 else 0) = wallJunction i top u := by
  cases i <;> cases top <;> norm_num [junctionWallHelix, junctionWallPhase, wallJunction]

/-- The full oriented ascending wall path with its exact junction
endpoints (X 1493–1496). -/
def junctionWallPath {g : ℕ} (i : WallLabel g) (u : Circle) :
    Path (wallJunction i false u) (wallJunction i true u) where
  toFun := junctionWallHelix i u
  continuous_toFun := (junctionWallHelix i u).continuous
  source' := junctionWallHelix_end i u false
  target' := junctionWallHelix_end i u true

/-- Equal wall points have equal affine height parameters
(X 1493–1496). -/
theorem junctionWallHelix_time_eq {g : ℕ} {i j : WallLabel g} {u v : Circle} {s t : I}
    (h : junctionWallHelix i u s = junctionWallHelix j v t) : s = t := by
  apply Subtype.ext
  have hh := congrArg (fun x : Boundary g => x.val.val.2) h
  change 2 * (s : ℝ) - 1 = 2 * (t : ℝ) - 1 at hh
  linarith

/-- At each height the angular motion is injective in its initial
angle (X 1493–1496). -/
theorem junctionWallPhase_injective {g : ℕ} (i : WallLabel g) (t : ℝ) :
    Injective (fun u => junctionWallPhase i u t) := by
  cases i with
  | none => exact injective_id
  | some _ => exact fun _ _ h => mul_right_cancel h

/-- Parallel wall segments preserve every relative angular displacement
at each height (X 1493–1496). -/
theorem junctionWallPhase_relative {g : ℕ} (i : WallLabel g) (u v : Circle) (t : ℝ) :
    (junctionWallPhase i u t)⁻¹ * junctionWallPhase i v t = u⁻¹ * v := by
  cases i <;> simp [junctionWallPhase, mul_assoc, mul_comm, mul_left_comm]

/-- Every full wall segment is closed embedded (X 1493–1496). -/
theorem junctionWallHelix_isClosedEmbedding {g : ℕ} (i : WallLabel g) (u : Circle) :
    IsClosedEmbedding (junctionWallHelix i u) :=
  (junctionWallHelix i u).continuous.isClosedEmbedding (fun _ _ h =>
    junctionWallHelix_time_eq h)

/-- Full parallel segments with distinct initial angles are disjoint,
including both junction endpoints (X 1493–1496). -/
theorem junctionWallHelices_disjoint {g : ℕ} (i : WallLabel g) {u v : Circle}
    (huv : u ≠ v) :
    Disjoint (range (junctionWallHelix i u)) (range (junctionWallHelix i v)) := by
  apply disjoint_left.mpr
  rintro _ ⟨s, hs⟩ ⟨t, ht⟩
  have he := hs.trans ht.symm
  obtain rfl := junctionWallHelix_time_eq he
  exact huv (junctionWallPhase_injective i s (congrArg Prod.fst (closedWall_injective i he)))

/-- Full wall segments on distinct walls are disjoint
(X 1493–1496). -/
theorem junctionWallHelices_disjoint_walls {g : ℕ} {i j : WallLabel g}
    (hij : i ≠ j) (u v : Circle) :
    Disjoint (range (junctionWallHelix i u)) (range (junctionWallHelix j v)) := by
  exact disjoint_left.mpr fun _ ⟨s, hs⟩ ⟨t, ht⟩ =>
    wallPoint_ne hij _ _ (congrArg (fun x : Boundary g => x.val.val.1) (hs.trans ht.symm))

/-- The full wall segment assigned to each labelled arc end
(X 1493–1496). -/
def drawingWallPath {n : ℕ} (e : Pants.Edge n) (right : Bool) :=
  junctionWallPath (drawingEndpointWall e right) (drawingEndpointAngle e right)

/-- The entire family of wall segments is simultaneously disjoint,
including endpoints on both caps (X 1493–1496). -/
theorem drawingWallPaths_disjoint (n : ℕ) : Pairwise fun p q : Pants.Edge n × Bool =>
    Disjoint (range (drawingWallPath p.1 p.2)) (range (drawingWallPath q.1 q.2)) := by
  intro p q hpq
  by_cases hw : drawingEndpointWall p.1 p.2 = drawingEndpointWall q.1 q.2
  case pos =>
    change Disjoint
      (range (junctionWallHelix (drawingEndpointWall p.1 p.2) (drawingEndpointAngle p.1 p.2)))
      (range (junctionWallHelix (drawingEndpointWall q.1 q.2) (drawingEndpointAngle q.1 q.2)))
    simpa only [hw] using
      junctionWallHelices_disjoint (drawingEndpointWall p.1 p.2)
        (drawingEndpointAngles_ne hpq hw)
  case neg =>
    exact junctionWallHelices_disjoint_walls hw _ _

/-- A cap can meet a full wall segment only at that segment's endpoint
on the same cap (X 1493–1496). -/
theorem capGraph_eq_junctionWallHelix_time {g : ℕ} (top : Bool) (z : Region g)
    (i : WallLabel g) (u : Circle) (t : I)
    (h : capGraph g top z = junctionWallHelix i u t) :
    t = if top then 1 else 0 := by
  have hh := congrArg (fun x : Boundary g => x.val.val.2) h
  change (if top then height g z else -height g z) = 2 * (t : ℝ) - 1 at hh
  cases top <;> apply Subtype.ext
  all_goals simp only [Bool.false_eq_true, ↓reduceIte] at hh ⊢
  case false =>
    change (t : ℝ) = 0
    linarith [one_le_height g z, t.property.1, t.property.2]
  case true =>
    change (t : ℝ) = 1
    linarith [one_le_height g z, t.property.1, t.property.2]

/-- Equality of a cap point and a wall segment is exactly the endpoint
condition with its specified wall angle (X 1493–1496). -/
theorem capGraph_eq_junctionWallHelix_iff {g : ℕ} (top : Bool) (z : Region g)
    (i : WallLabel g) (u : Circle) (t : I) :
    capGraph g top z = junctionWallHelix i u t ↔
      t = (if top then 1 else 0) ∧ z.val = wallPoint i u := by
  constructor
  case mp =>
    exact fun h => ⟨capGraph_eq_junctionWallHelix_time top z i u t h,
      congrArg (fun x : Boundary g => x.val.val.1)
        (h.trans ((congrArg (junctionWallHelix i u)
          (capGraph_eq_junctionWallHelix_time top z i u t h)).trans
            (junctionWallHelix_end i u top)))⟩
  case mpr =>
    exact fun ⟨ht, hz⟩ => (capGraph_wallJunction top z i u hz).trans
      ((junctionWallHelix_end i u top).symm.trans
        (congrArg (junctionWallHelix i u) ht.symm))

/-- A full cap arc is disjoint from every wall segment belonging to a
different edge (X 1493–1496). -/
theorem capDrawingPath_disjoint_drawingWallPath {n : ℕ} {e f : Pants.Edge n}
    (hef : e ≠ f) (top right : Bool) :
    Disjoint (range (capDrawingPath top e)) (range (drawingWallPath f right)) := by
  apply disjoint_left.mpr
  rintro _ ⟨s, hs⟩ ⟨t, ht⟩
  have hp := (capGraph_eq_junctionWallHelix_iff top (drawingPath e s)
    (drawingEndpointWall f right) (drawingEndpointAngle f right) t).mp (hs.trans ht.symm)
  have hz : drawingPath e s = drawingEndpoint f right :=
    Subtype.ext (hp.2.trans (drawingEndpoint_wallPoint f right).symm)
  exact (disjoint_left.mp (drawingArcs_disjoint n hef))
    (show drawingPath e s ∈ drawingArc e from
      (drawingPath_range e) ▸ mem_range_self s)
    (hz.symm ▸ drawingEndpoint_mem f right)

/-- The complete cap path with endpoints expressed in their actual
wall-junction coordinates (X 1493–1496). -/
def capDrawingJunctionPath {n : ℕ} (top : Bool) (e : Pants.Edge n) :
    Path (wallJunction (drawingEndpointWall e false) top (drawingEndpointAngle e false))
      (wallJunction (drawingEndpointWall e true) top (drawingEndpointAngle e true)) :=
  (capDrawingPath top e).cast
    ((capDrawingPath_zero top e).symm.trans (capDrawingPath top e).source)
    ((capDrawingPath_one top e).symm.trans (capDrawingPath top e).target)

/-- The full continuous closed loop consists of the ascending left
segment, the upper arc, the descending right segment and the reverse
lower arc. Smooth joins and the based word are not inferred
(X 1493–1496). -/
def drawingHelicalLoop {n : ℕ} (e : Pants.Edge n) :
    Path (wallJunction (drawingEndpointWall e false) false (drawingEndpointAngle e false))
      (wallJunction (drawingEndpointWall e false) false (drawingEndpointAngle e false)) :=
  (((drawingWallPath e false).trans (capDrawingJunctionPath true e)).trans
    (drawingWallPath e true).symm).trans (capDrawingJunctionPath false e).symm

/-- The loop retains all four closed constituent segments
(X 1493–1496). -/
theorem drawingHelicalLoop_range {n : ℕ} (e : Pants.Edge n) :
    range (drawingHelicalLoop e) =
      ((range (drawingWallPath e false) ∪ range (capDrawingPath true e)) ∪
        range (drawingWallPath e true)) ∪ range (capDrawingPath false e) := by
  simp only [drawingHelicalLoop, Path.trans_range, Path.symm_range]
  rfl

private theorem capDrawingPaths_disjoint_all {n : ℕ} {e f : Pants.Edge n} (hef : e ≠ f)
    (top bot : Bool) :
    Disjoint (range (capDrawingPath top e)) (range (capDrawingPath bot f)) := by
  cases top <;> cases bot
  · exact capDrawingPaths_disjoint n false hef
  · exact (capDrawingPaths_opposite_disjoint f e).symm
  · exact capDrawingPaths_opposite_disjoint e f
  · exact capDrawingPaths_disjoint n true hef

/-- The full four-segment closed loops are simultaneously disjoint.
This does not assert smooth embedded cuffs or complementary pants
(X 1489–1496). -/
theorem drawingHelicalLoops_disjoint (n : ℕ) : Pairwise fun e f : Pants.Edge n =>
    Disjoint (range (drawingHelicalLoop e)) (range (drawingHelicalLoop f)) := by
  intro e f hef
  have hww (r s : Bool) :
      Disjoint (range (drawingWallPath e r)) (range (drawingWallPath f s)) :=
    drawingWallPaths_disjoint n (i := (e, r)) (j := (f, s))
      (fun h => hef (congrArg Prod.fst h))
  have hcw := capDrawingPath_disjoint_drawingWallPath hef
  have hwc (r s : Bool) := (capDrawingPath_disjoint_drawingWallPath hef.symm s r).symm
  have hcc := capDrawingPaths_disjoint_all hef
  simp only [drawingHelicalLoop_range, disjoint_union_left, disjoint_union_right]
  aesop

/-- The full straight vertical segment between the same actual junction
circles, with no angular motion (X 1493–1496). -/
def junctionWallVerticalPath {g : ℕ} (i : WallLabel g) (u : Circle) :
    Path (wallJunction i false u) (wallJunction i true u) where
  toFun t := closedWall i (u,
    ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.property.1, t.property.2]⟩)
  continuous_toFun := (closedWall_continuous i).comp
    (continuous_const.prodMk
      ((show Continuous (fun t : I => 2 * (t : ℝ) - 1) from by fun_prop).subtype_mk _))
  source' := by congr 2; apply Subtype.ext; norm_num
  target' := by congr 2; apply Subtype.ext; norm_num

/-- The reference-wall path is exactly vertical, not a turn around the
outer circle (X 1494–1496). -/
theorem junctionWallPath_none {g : ℕ} (u : Circle) :
    junctionWallPath (none : WallLabel g) u = junctionWallVerticalPath none u := rfl

/-- Closing the reference-wall path by its reverse vertical segment
is nullhomotopic in the actual boundary (X 1494–1496). -/
theorem junctionWallPath_none_return {g : ℕ} (u : Circle) :
    ((junctionWallPath (none : WallLabel g) u).trans
      (junctionWallVerticalPath none u).symm).Homotopic
        (Path.refl (wallJunction none false u)) := by
  exact Path.Homotopic.trans_symm (junctionWallVerticalPath none u)

/-- The full four-segment closed loop as a continuous map from the
circle. No smoothness or embedding is inferred (X 1493–1496). -/
def drawingHelicalCircle {n : ℕ} (e : Pants.Edge n) : C(Circle, Boundary (Pants.genus n)) :=
  (drawingHelicalLoop e).toCircle

/-- Passing to a circle parameter retains the entire closed loop
(X 1493–1496). -/
theorem drawingHelicalCircle_range {n : ℕ} (e : Pants.Edge n) :
    range (drawingHelicalCircle e) = range (drawingHelicalLoop e) := by
  change range (drawingHelicalLoop e).toCircle = range (fun t : I => drawingHelicalLoop e t)
  simpa only [Function.comp_def, Path.toCircle_unitToCircle] using
    (TauCeti.unitToCircle_surjective.range_comp (drawingHelicalLoop e).toCircle).symm

/-- All continuous circle maps have disjoint full images
(X 1493–1496). -/
theorem drawingHelicalCircles_disjoint (n : ℕ) : Pairwise fun e f : Pants.Edge n =>
    Disjoint (range (drawingHelicalCircle e)) (range (drawingHelicalCircle f)) := by
  simpa only [drawingHelicalCircle_range] using drawingHelicalLoops_disjoint n

end ExoticS4.KnotBar.PlanarHandlebody
