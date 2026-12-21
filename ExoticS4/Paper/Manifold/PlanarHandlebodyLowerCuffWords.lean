import ExoticS4.Paper.Manifold.PlanarHandlebodyCuffAccess
import ExoticS4.Paper.Manifold.PlanarHandlebodyLowerJunctionWords

/-! # Whole C7 cuff words for the lower planar page

For X 1493–1496, the entire lower-page cap arcs and their endpoint
tails lie in the actual contractible central region. This computes
both complete wall turns with compatible solid basing paths.
-/

open TauCeti Set Topology Function
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.KnotBar.PlanarHandlebody

local instance : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩

local instance (g : ℕ) : ContractibleSpace (cutClosedHandles g).core :=
  contractible_solidCore g

local instance (g : ℕ) : ContractibleSpace (cutHandleStarCover g).U :=
  (cutClosedHandles g).contractible_center

/-- Every point of a lower-page arc has nonpositive imaginary part
(X 1493–1496). -/
theorem drawingPath_im_nonpos_of_lower {n : ℕ} (e : Pants.Edge n)
    (hp : Pants.edgePage e = false) (t : I) : (drawingPath e t).val.im ≤ 0 := by
  simp [drawingPath, drawingPoint, semicirclePoint, hp]

/-- Both complete lifts of a lower-page cap arc lie in the actual
central region (X 1493–1496). -/
theorem drawingCapSolidPath_mem_center_of_lower {n : ℕ} (e : Pants.Edge n)
    (hp : Pants.edgePage e = false) (top : Bool) (t : I) :
    drawingCapSolidPath top e t ∈ (cutHandleStarCover (Pants.genus n)).U :=
  (cutClosedHandles (Pants.genus n)).core_subset_center
    (solid_mem_core_of_im_nonpos _ (by
      simpa only [drawingCapSolidPath_projection] using drawingPath_im_nonpos_of_lower e hp t))

/-- The right junction angle of a lower-page arc lies on the lower
semicircle (X 1493–1496). -/
theorem drawingRightAngle_im_nonpos_of_lower {n : ℕ} (e : Pants.Edge n)
    (hp : Pants.edgePage e = false) : (drawingRightAngle e : ℂ).im ≤ 0 := by
  simpa only [drawingPath_one, drawingRightEndpoint_wallPoint, wallPoint, wallCenter,
    wallRadius, holeCenter, one_smul, Complex.add_im, Complex.ofReal_im, zero_add]
    using drawingPath_im_nonpos_of_lower e hp 1

/-- The left inner junction angle of a lower-page arc lies on the
lower semicircle (X 1493–1496). -/
theorem drawingLeftAngle_im_nonpos_of_lower {n : ℕ} (e : Pants.Edge n)
    (i : Fin (Pants.genus n)) (h : drawingLeftWall e = some i)
    (hp : Pants.edgePage e = false) : (drawingLeftAngle e : ℂ).im ≤ 0 := by
  simpa only [drawingPath_zero, drawingLeftEndpoint_wallPoint, h, wallPoint, wallCenter,
    wallRadius, holeCenter, one_smul, Complex.add_im, Complex.ofReal_im, zero_add]
    using drawingPath_im_nonpos_of_lower e hp 0

/-- The whole lower cap path, retained in the actual central region
with its two original inner-wall labels (X 1493–1496). -/
def drawingLowerCapCentralPath {n : ℕ} (e : Pants.Edge n)
    (i : Fin (Pants.genus n)) (h : drawingLeftWall e = some i)
    (hp : Pants.edgePage e = false) :
    Path (lowerJunctionCentralPoint i (drawingLeftAngle e)
      (drawingLeftAngle_im_nonpos_of_lower e i h hp))
      (lowerJunctionCentralPoint (drawingRightHole e) (drawingRightAngle e)
        (drawingRightAngle_im_nonpos_of_lower e hp)) where
  toFun t := ⟨drawingCapSolidPath false e t,
    drawingCapSolidPath_mem_center_of_lower e hp false t⟩
  continuous_toFun := (drawingCapSolidPath false e).continuous.subtype_mk _
  source' := Subtype.ext (by
    simpa only [lowerJunctionCentralPoint, drawingEndpointWall, drawingEndpointAngle,
      Bool.false_eq_true, ↓reduceIte, h] using (drawingCapSolidPath false e).source)
  target' := Subtype.ext (by
    simpa only [lowerJunctionCentralPoint, drawingEndpointWall, drawingEndpointAngle,
      ↓reduceIte] using (drawingCapSolidPath false e).target)

/-- A right basing path in the central region for a lower-page cuff
(X 1493–1496). -/
def drawingLowerRightCentralTail {n : ℕ} (e : Pants.Edge n)
    (hp : Pants.edgePage e = false) :=
  (wallCentralTail (drawingRightHole e)).trans
    (lowerJunctionCentralTrace (drawingRightHole e) (drawingRightAngle e)
      (drawingRightAngle_im_nonpos_of_lower e hp))

/-- The compatible left basing path includes the reverse of the
entire lower cap arc and stays in the central region (X 1493–1496). -/
def drawingLowerLeftCentralTail {n : ℕ} (e : Pants.Edge n)
    (i : Fin (Pants.genus n)) (h : drawingLeftWall e = some i)
    (hp : Pants.edgePage e = false) :=
  (drawingLowerRightCentralTail e hp).trans (drawingLowerCapCentralPath e i h hp).symm

/-- The actual solid tail of the full lower-page cuff (X 1493–1496). -/
def drawingLowerHelicalTail {n : ℕ} (e : Pants.Edge n)
    (i : Fin (Pants.genus n)) (h : drawingLeftWall e = some i)
    (hp : Pants.edgePage e = false) :
    Path (cutBasepoint (Pants.genus n))
      (wallJunction (drawingEndpointWall e false) false (drawingEndpointAngle e false)).val :=
  ((drawingLowerLeftCentralTail e i h hp).map continuous_subtypeVal).cast rfl
    (congrArg (fun j => (wallJunction j false (drawingLeftAngle e)).val) h)

/-- The complete lower-page helical cuff with compatible central
basing, including both copies of the tail (X 1493–1496). -/
def drawingLowerHelicalBasedLoop {n : ℕ} (e : Pants.Edge n)
    (i : Fin (Pants.genus n)) (h : drawingLeftWall e = some i)
    (hp : Pants.edgePage e = false) :=
  (((drawingLowerHelicalTail e i h hp).trans
    ((drawingHelicalLoop e).map continuous_subtypeVal)).trans
      (drawingLowerHelicalTail e i h hp).symm)

/-- The compatible solid tail is the right central tail followed by
the reverse of the entire actual lower cap arc (X 1493–1496). -/
theorem drawingLowerHelicalTail_eq {n : ℕ} (e : Pants.Edge n)
    (i : Fin (Pants.genus n)) (h : drawingLeftWall e = some i)
    (hp : Pants.edgePage e = false) :
    drawingLowerHelicalTail e i h hp =
      ((drawingLowerRightCentralTail e hp).map continuous_subtypeVal).trans
        (drawingCapSolidPath false e).symm := by
  apply Path.ext
  funext t
  simp [drawingLowerHelicalTail, drawingLowerLeftCentralTail, Path.trans_apply,
    Path.symm_apply, Path.map_coe, drawingLowerCapCentralPath]

/-- The left turn with the actual compatible cuff tail has the
positive left disk-dual class (X 1493–1496). -/
theorem drawingLowerLeftTurn_class {n : ℕ} (e : Pants.Edge n)
    (i : Fin (Pants.genus n)) (h : drawingLeftWall e = some i)
    (hp : Pants.edgePage e = false) :
    pathClass (((drawingLowerHelicalTail e i h hp).trans
      (drawingTurnSolidPath e false)).trans (drawingLowerHelicalTail e i h hp).symm) =
        cutDualLoop i := by
  have he : (((drawingLowerHelicalTail e i h hp).trans
      (drawingTurnSolidPath e false)).trans (drawingLowerHelicalTail e i h hp).symm) =
      ((((drawingLowerLeftCentralTail e i h hp).map continuous_subtypeVal).trans
        ((junctionWallTurn (some i) (drawingLeftAngle e)).map continuous_subtypeVal)).trans
          ((drawingLowerLeftCentralTail e i h hp).map continuous_subtypeVal).symm) := by
    apply Path.ext
    funext t
    simp [drawingLowerHelicalTail, Path.trans_apply, Path.symm_apply, Path.cast_coe,
      drawingTurnSolidPath, junctionWallTurn, Path.map_coe, junctionAngleLoop_apply,
      drawingEndpointWall, drawingEndpointAngle, h]
  simpa only [he] using lowerJunctionTurn_class_of_centralTail i (drawingLeftAngle e)
    (drawingLeftAngle_im_nonpos_of_lower e i h hp) (drawingLowerLeftCentralTail e i h hp)

/-- The complete lower-page cuff has exactly its two original
disk-dual generators, in left-to-right order (X 1493–1496). -/
theorem drawingLowerHelicalBasedLoop_class {n : ℕ} (e : Pants.Edge n)
    (i : Fin (Pants.genus n)) (h : drawingLeftWall e = some i)
    (hp : Pants.edgePage e = false) :
    pathClass (drawingLowerHelicalBasedLoop e i h hp) =
      cutDualLoop i * (cutDualLoop (drawingRightHole e))⁻¹ := by
  rw [← drawingLowerLeftTurn_class e i h hp,
    ← lowerJunctionTurnTail_class (drawingRightHole e) (drawingRightAngle e)
      (drawingRightAngle_im_nonpos_of_lower e hp)]
  apply toPathClass_injective
  change Path.Homotopic.Quotient.mk (drawingLowerHelicalBasedLoop e i h hp) =
    Path.Homotopic.Quotient.mk
      (((drawingLowerHelicalTail e i h hp).trans (drawingTurnSolidPath e false)).trans
        (drawingLowerHelicalTail e i h hp).symm) ▷
      (Path.Homotopic.Quotient.mk
        (((lowerJunctionTurnTail (drawingRightHole e) (drawingRightAngle e)
          (drawingRightAngle_im_nonpos_of_lower e hp)).trans
          ((junctionWallTurn (some (drawingRightHole e)) (drawingRightAngle e)).map
            continuous_subtypeVal)).trans
          (lowerJunctionTurnTail (drawingRightHole e) (drawingRightAngle e)
            (drawingRightAngle_im_nonpos_of_lower e hp)).symm)).symm
  simp only [drawingLowerHelicalBasedLoop, drawingLowerHelicalTail_eq,
    lowerJunctionTurnTail, drawingLowerRightCentralTail, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, drawingHelicalLoop_class, rev_trans,
    Path.Homotopic.Quotient.symm_symm, Path.Homotopic.Quotient.trans_assoc, left_cancelled]
  rfl

/-- The access loop comparing the compatible left tail with the
central lower-junction tail, in the actual solid (X 1493–1496). -/
def drawingLowerAccessLoop {n : ℕ} (e : Pants.Edge n)
    (i : Fin (Pants.genus n)) (h : drawingLeftWall e = some i)
    (hp : Pants.edgePage e = false) :
    Path (cutBasepoint (Pants.genus n)) (cutBasepoint (Pants.genus n)) :=
  ((drawingLowerLeftCentralTail e i h hp).trans
    ((wallCentralTail i).trans (lowerJunctionCentralTrace i (drawingLeftAngle e)
      (drawingLeftAngle_im_nonpos_of_lower e i h hp))).symm).map continuous_subtypeVal

/-- The entire lower-page access loop is nullhomotopic, since both
actual basing paths lie in the same contractible central region
(X 1493–1496). -/
theorem drawingLowerAccessLoop_class {n : ℕ} (e : Pants.Edge n)
    (i : Fin (Pants.genus n)) (h : drawingLeftWall e = some i)
    (hp : Pants.edgePage e = false) : pathClass (drawingLowerAccessLoop e i h hp) = 1 := by
  simpa only [drawingLowerAccessLoop, Path.map_refl, pathClass_refl] using
    pathClass_eq ((SimplyConnectedSpace.paths_homotopic
      ((drawingLowerLeftCentralTail e i h hp).trans
        ((wallCentralTail i).trans (lowerJunctionCentralTrace i (drawingLeftAngle e)
          (drawingLeftAngle_im_nonpos_of_lower e i h hp))).symm)
      (Path.refl (cutHandleStarCover (Pants.genus n)).center)).map
        (⟨Subtype.val, continuous_subtypeVal⟩ :
          C((cutHandleStarCover (Pants.genus n)).U, Solid (Pants.genus n))))

/-- The complete lower-page cuff has its ordered endpoint word in
the checked Hamiltonian basis (X 1493–1496). -/
theorem drawingLowerHelicalBasedLoop_orderedWord {n : ℕ} (e : Pants.Edge n)
    (i : Fin (Pants.genus n)) (h : drawingLeftWall e = some i)
    (hp : Pants.edgePage e = false) :
    pathClass (drawingLowerHelicalBasedLoop e i h hp) =
      Pants.hamiltonianFreeBasis n (drawingOrderedCuffWord e) := by
  rw [drawingLowerHelicalBasedLoop_class e i h hp, drawingOrderedCuffWord, h,
    map_mul, map_inv, drawingWallWord_some, drawingWallWord_some]

/-- The compatible lower-page tail at circle parameter `1`
(X 1493–1496). -/
def drawingLowerHelicalCircleTail {n : ℕ} (e : Pants.Edge n)
    (i : Fin (Pants.genus n)) (h : drawingLeftWall e = some i)
    (hp : Pants.edgePage e = false) :
    Path (cutBasepoint (Pants.genus n)) (drawingHelicalCircle e 1).val :=
  (drawingLowerHelicalTail e i h hp).cast rfl
    (congrArg Subtype.val (drawingHelicalLoop e).toCircle_one)

/-- The complete standard angular traversal with compatible
lower-page basing (X 1493–1496). -/
def drawingLowerHelicalCircleBasedLoop {n : ℕ} (e : Pants.Edge n)
    (i : Fin (Pants.genus n)) (h : drawingLeftWall e = some i)
    (hp : Pants.edgePage e = false) :=
  (((drawingLowerHelicalCircleTail e i h hp).trans
    ((Circle.expLoop.map (drawingHelicalCircle e).continuous).map continuous_subtypeVal)).trans
      (drawingLowerHelicalCircleTail e i h hp).symm)

/-- The whole circle traversal equals the original whole helical
loop, including both compatible tails (X 1493–1496). -/
theorem drawingLowerHelicalCircleBasedLoop_eq {n : ℕ} (e : Pants.Edge n)
    (i : Fin (Pants.genus n)) (h : drawingLeftWall e = some i)
    (hp : Pants.edgePage e = false) :
    drawingLowerHelicalCircleBasedLoop e i h hp =
      drawingLowerHelicalBasedLoop e i h hp := by
  apply Path.ext
  funext t
  simp only [drawingLowerHelicalCircleBasedLoop, drawingLowerHelicalBasedLoop,
    drawingLowerHelicalCircleTail, Path.trans_apply, Path.symm_apply, Path.cast_coe,
    Path.map_coe, Function.comp_def, Circle.expLoop_apply, drawingHelicalCircle,
    Path.toCircle_exp]

/-- The complete nonreference lower-page circle has its original
edge word in the Hamiltonian basis, allowing inversion
(X 1493–1496). -/
theorem drawingLowerHelicalCircle_cuffWord {n : ℕ} (e : Pants.Edge n)
    (i : Fin (Pants.genus n)) (h : drawingLeftWall e = some i)
    (hp : Pants.edgePage e = false) :
    pathClass (drawingLowerHelicalCircleBasedLoop e i h hp) =
        Pants.hamiltonianFreeBasis n (Pants.cuffWord e) ∨
      pathClass (drawingLowerHelicalCircleBasedLoop e i h hp) =
        (Pants.hamiltonianFreeBasis n (Pants.cuffWord e))⁻¹ := by
  rcases drawingOrderedCuffWord_eq_or_inv e with hw | hw
  case inl =>
    exact Or.inl (by simpa only [drawingLowerHelicalCircleBasedLoop_eq, hw] using
      drawingLowerHelicalBasedLoop_orderedWord e i h hp)
  case inr =>
    exact Or.inr (by simpa only [drawingLowerHelicalCircleBasedLoop_eq, hw, map_inv] using
      drawingLowerHelicalBasedLoop_orderedWord e i h hp)

/-- Every lower-page cuff, including reference edges, admits an actual
solid tail realizing its original edge difference up to inversion
(X 1493–1496). -/
theorem exists_drawingHelicalCircleTail_cuffWord_of_lower {n : ℕ} (e : Pants.Edge n)
    (hp : Pants.edgePage e = false) :
    ∃ tail : Path (cutBasepoint (Pants.genus n)) (drawingHelicalCircle e 1).val,
      let loop := (tail.trans
        ((Circle.expLoop.map (drawingHelicalCircle e).continuous).map continuous_subtypeVal)).trans
          tail.symm
      pathClass loop = Pants.hamiltonianFreeBasis n (Pants.cuffWord e) ∨
        pathClass loop = (Pants.hamiltonianFreeBasis n (Pants.cuffWord e))⁻¹ := by
  cases h : drawingLeftWall e with
  | none =>
    exact ⟨drawingHelicalCircleTail e, drawingHelicalCircle_reference_cuffWord e h⟩
  | some i =>
    exact ⟨drawingLowerHelicalCircleTail e i h hp, drawingLowerHelicalCircle_cuffWord e i h hp⟩

/-- Changing only the actual solid tail conjugates the whole cuff
class and does not change the circle (X 1493–1496). -/
theorem drawingHelicalCircle_isConj_of_tail {n : ℕ} (e : Pants.Edge n)
    (tail : Path (cutBasepoint (Pants.genus n)) (drawingHelicalCircle e 1).val) :
    IsConj (pathClass (drawingHelicalCircleBasedLoop e))
      (pathClass ((tail.trans
        ((Circle.expLoop.map (drawingHelicalCircle e).continuous).map continuous_subtypeVal)).trans
          tail.symm)) := by
  refine isConj_iff.mpr ⟨pathClass (tail.trans (drawingHelicalCircleTail e).symm), ?_⟩
  apply toPathClass_injective
  change (Path.Homotopic.Quotient.mk (tail.trans (drawingHelicalCircleTail e).symm) ▷
      Path.Homotopic.Quotient.mk (drawingHelicalCircleBasedLoop e)) ▷
        (Path.Homotopic.Quotient.mk (tail.trans (drawingHelicalCircleTail e).symm)).symm =
    Path.Homotopic.Quotient.mk ((tail.trans
      ((Circle.expLoop.map (drawingHelicalCircle e).continuous).map continuous_subtypeVal)).trans
        tail.symm)
  simp only [drawingHelicalCircleBasedLoop, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, rev_trans, Path.Homotopic.Quotient.symm_symm,
    Path.Homotopic.Quotient.trans_assoc, left_cancelled]

/-- Every entire lower-page cuff has the prescribed original edge
class in the Hamiltonian basis, up to conjugation and inversion
(X 1493–1496). -/
theorem drawingHelicalCircle_cuffWord_of_lower {n : ℕ} (e : Pants.Edge n)
    (hp : Pants.edgePage e = false) :
    IsConj (pathClass (drawingHelicalCircleBasedLoop e))
        (Pants.hamiltonianFreeBasis n (Pants.cuffWord e)) ∨
      IsConj (pathClass (drawingHelicalCircleBasedLoop e))
        (Pants.hamiltonianFreeBasis n (Pants.cuffWord e))⁻¹ := by
  obtain ⟨tail, hw⟩ := exists_drawingHelicalCircleTail_cuffWord_of_lower e hp
  exact hw.imp
    (fun h => by simpa only [h] using drawingHelicalCircle_isConj_of_tail e tail)
    (fun h => by simpa only [h] using drawingHelicalCircle_isConj_of_tail e tail)

end ExoticS4.KnotBar.PlanarHandlebody
