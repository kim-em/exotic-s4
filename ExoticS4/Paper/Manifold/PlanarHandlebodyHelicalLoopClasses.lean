import ExoticS4.Paper.Manifold.PlanarHandlebodyJunctionWords

/-! # Whole continuous helical cuff classes in the actual solid

For X 1493–1496, compute the full four-segment loops before any
smoothing. The lower cap path remains in the conjugation of the second
angular turn. It cannot be suppressed by counting the two wall turns.
-/

open TauCeti Set Topology Function
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.KnotBar.PlanarHandlebody

/-- The complete cap path included in the actual solid, with its
junction endpoints (X 1493–1496). -/
def drawingCapSolidPath {n : ℕ} (top : Bool) (e : Pants.Edge n) :=
  (capDrawingJunctionPath top e).map (continuous_subtypeVal : Continuous (Subtype.val :
    Boundary (Pants.genus n) → Solid (Pants.genus n)))

/-- The full vertical segment at one labelled arc endpoint, included
in the solid (X 1493–1496). -/
def drawingVerticalSolidPath {n : ℕ} (e : Pants.Edge n) (right : Bool) :=
  (junctionWallVerticalPath (drawingEndpointWall e right) (drawingEndpointAngle e right)).map
    (continuous_subtypeVal : Continuous (Subtype.val :
      Boundary (Pants.genus n) → Solid (Pants.genus n)))

/-- The cap deformation retains the full vertical endpoint paths and
both entire cap arcs (X 1493–1496). -/
theorem drawingCapSolidPath_square {n : ℕ} (e : Pants.Edge n) :
    ((drawingCapSolidPath false e).trans (drawingVerticalSolidPath e true)).Homotopic
      ((drawingVerticalSolidPath e false).trans (drawingCapSolidPath true e)) := by
  have h := (capPath_homotopic_square (drawingPath e)).pathCast
    (congrArg (Subtype.val : Boundary (Pants.genus n) → Solid (Pants.genus n))
      ((capDrawingPath_zero false e).symm.trans (capDrawingPath false e).source))
    (congrArg (Subtype.val : Boundary (Pants.genus n) → Solid (Pants.genus n))
      ((capDrawingPath_one true e).symm.trans (capDrawingPath true e).target))
  convert h using 1
  all_goals try rfl
  all_goals apply Path.ext
  all_goals funext t
  all_goals simp only [Path.cast_coe, Path.trans_apply]
  all_goals split_ifs <;> try rfl
  all_goals apply Subtype.ext
  case neg =>
    exact (capDeformation_wall _ (some (drawingRightHole e)) (drawingRightAngle e)
      ((congrArg Subtype.val ((drawingPath e).target.symm.trans (drawingPath_one e))).trans
        (drawingRightEndpoint_wallPoint e)) _).symm
  case pos =>
    exact (capDeformation_wall _ (drawingLeftWall e) (drawingLeftAngle e)
      (drawingLeftEndpoint_wallPoint e) _).symm

/-- The complete angular turn at a labelled endpoint, in the actual
solid (X 1493–1496). -/
def drawingTurnSolidPath {n : ℕ} (e : Pants.Edge n) (right : Bool) :=
  (junctionWallTurn (drawingEndpointWall e right) (drawingEndpointAngle e right)).map
    (continuous_subtypeVal : Continuous (Subtype.val :
      Boundary (Pants.genus n) → Solid (Pants.genus n)))

/-- The entire continuous helical loop is the left angular turn times
the inverse right turn transported along the full lower cap path.
This is an equality in the actual solid fundamental groupoid
(X 1493–1496). -/
theorem drawingHelicalLoop_class {n : ℕ} (e : Pants.Edge n) :
    Path.Homotopic.Quotient.mk ((drawingHelicalLoop e).map continuous_subtypeVal) =
      Path.Homotopic.Quotient.mk (drawingTurnSolidPath e false) ▷
        Path.Homotopic.Quotient.mk (drawingCapSolidPath false e) ▷
          (Path.Homotopic.Quotient.mk (drawingTurnSolidPath e true)).symm ▷
            (Path.Homotopic.Quotient.mk (drawingCapSolidPath false e)).symm := by
  have hc := congrArg (fun p =>
    (Path.Homotopic.Quotient.mk (drawingVerticalSolidPath e false)).symm ▷ p)
      (Path.Homotopic.Quotient.eq.mpr (drawingCapSolidPath_square e))
  simp only [Path.Homotopic.Quotient.mk_trans,
    left_cancelled] at hc
  have hw (right : Bool) := congrArg (fun p => p.map
    (⟨Subtype.val, continuous_subtypeVal⟩ : C(Boundary (Pants.genus n), Solid (Pants.genus n))))
      (junctionWallPath_class (drawingEndpointWall e right) (drawingEndpointAngle e right))
  simp only [map_trans, ← Path.Homotopic.Quotient.mk_map] at hw
  change ∀ right, Path.Homotopic.Quotient.mk
    ((drawingWallPath e right).map continuous_subtypeVal) =
      Path.Homotopic.Quotient.mk (drawingTurnSolidPath e right) ▷
        Path.Homotopic.Quotient.mk (drawingVerticalSolidPath e right) at hw
  simp only [drawingHelicalLoop, Path.map_trans, ← Path.map_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, hw]
  change (((Path.Homotopic.Quotient.mk (drawingTurnSolidPath e false) ▷
    Path.Homotopic.Quotient.mk (drawingVerticalSolidPath e false)) ▷
      Path.Homotopic.Quotient.mk (drawingCapSolidPath true e)) ▷
        (Path.Homotopic.Quotient.mk (drawingTurnSolidPath e true) ▷
          Path.Homotopic.Quotient.mk (drawingVerticalSolidPath e true)).symm) ▷
            (Path.Homotopic.Quotient.mk (drawingCapSolidPath false e)).symm = _
  simp only [← hc, rev_trans, Path.Homotopic.Quotient.trans_assoc, right_cancelled]

/-- Base the full curve by the right endpoint's disk-dual tail followed
by the reverse of the actual lower cap arc (X 1493–1496). -/
def drawingHelicalTail {n : ℕ} (e : Pants.Edge n) :
    Path (cutBasepoint (Pants.genus n))
      (wallJunction (drawingEndpointWall e false) false (drawingEndpointAngle e false)).val :=
  (junctionTurnTail (drawingRightHole e) (drawingRightAngle e)).trans
    (drawingCapSolidPath false e).symm

/-- The whole continuous cuff, retaining both copies of its solid tail
(X 1493–1496). -/
def drawingHelicalBasedLoop {n : ℕ} (e : Pants.Edge n) :
    Path (cutBasepoint (Pants.genus n)) (cutBasepoint (Pants.genus n)) :=
  ((drawingHelicalTail e).trans ((drawingHelicalLoop e).map continuous_subtypeVal)).trans
    (drawingHelicalTail e).symm

/-- The left wall turn with the same actual tail as the full cuff
(X 1493–1496). -/
def drawingLeftTurnBasedLoop {n : ℕ} (e : Pants.Edge n) :
    Path (cutBasepoint (Pants.genus n)) (cutBasepoint (Pants.genus n)) :=
  ((drawingHelicalTail e).trans (drawingTurnSolidPath e false)).trans
    (drawingHelicalTail e).symm

/-- Compute the entire based continuous cuff: the left turn with its
actual connecting path, followed by the inverse right disk-dual
generator (X 1493–1496). -/
theorem drawingHelicalBasedLoop_class {n : ℕ} (e : Pants.Edge n) :
    pathClass (drawingHelicalBasedLoop e) =
      pathClass (drawingLeftTurnBasedLoop e) * (cutDualLoop (drawingRightHole e))⁻¹ := by
  rw [← junctionTurnTail_class (drawingRightHole e) (drawingRightAngle e)]
  apply toPathClass_injective
  change Path.Homotopic.Quotient.mk (drawingHelicalBasedLoop e) =
    Path.Homotopic.Quotient.mk (drawingLeftTurnBasedLoop e) ▷
      (Path.Homotopic.Quotient.mk
        (((junctionTurnTail (drawingRightHole e) (drawingRightAngle e)).trans
          ((junctionWallTurn (some (drawingRightHole e)) (drawingRightAngle e)).map
            continuous_subtypeVal)).trans
              (junctionTurnTail (drawingRightHole e) (drawingRightAngle e)).symm)).symm
  simp only [drawingHelicalBasedLoop, drawingLeftTurnBasedLoop, drawingHelicalTail,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    drawingHelicalLoop_class, rev_trans, Path.Homotopic.Quotient.symm_symm,
    Path.Homotopic.Quotient.trans_assoc, left_cancelled]
  rfl

/-- For a reference-wall endpoint the complete left turn vanishes,
including both actual copies of the tail (X 1494–1496). -/
theorem drawingLeftTurnBasedLoop_class_none {n : ℕ} (e : Pants.Edge n)
    (h : drawingLeftWall e = none) : pathClass (drawingLeftTurnBasedLoop e) = 1 := by
  apply toPathClass_injective
  change Path.Homotopic.Quotient.mk (drawingLeftTurnBasedLoop e) =
    Path.Homotopic.Quotient.refl (cutBasepoint (Pants.genus n))
  have ht : drawingTurnSolidPath e false = Path.refl
      (wallJunction (drawingEndpointWall e false) false (drawingEndpointAngle e false)).val := by
    apply Path.ext
    funext t
    simp [drawingTurnSolidPath, junctionWallTurn, junctionAngleLoop, Path.map_coe,
      drawingEndpointWall, h, wallJunction]
  simp [drawingLeftTurnBasedLoop, ht, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm]

/-- The whole reference cuff, rather than just its outer-wall segment,
has the inverse right disk-dual class with the displayed tail
(X 1494–1496). -/
theorem drawingHelicalBasedLoop_class_none {n : ℕ} (e : Pants.Edge n)
    (h : drawingLeftWall e = none) :
    pathClass (drawingHelicalBasedLoop e) = (cutDualLoop (drawingRightHole e))⁻¹ := by
  simp only [drawingHelicalBasedLoop_class, drawingLeftTurnBasedLoop_class_none e h, one_mul]

/-- View the actual cuff tail at the specified nonreference left wall,
using the proved endpoint label (X 1493–1496). -/
def drawingLeftInnerTail {n : ℕ} (e : Pants.Edge n) (i : Fin (Pants.genus n))
    (h : drawingLeftWall e = some i) :
    Path (cutBasepoint (Pants.genus n)) (wallJunction (some i) false (drawingLeftAngle e)).val :=
  (drawingHelicalTail e).cast rfl
    (congrArg (fun j => (wallJunction j false (drawingLeftAngle e)).val) h.symm)

/-- The loop comparing the actual connecting path with the original
disk-dual tail at the left endpoint (X 1493–1496). -/
def drawingLeftAccessLoop {n : ℕ} (e : Pants.Edge n) (i : Fin (Pants.genus n))
    (h : drawingLeftWall e = some i) :
    Path (cutBasepoint (Pants.genus n)) (cutBasepoint (Pants.genus n)) :=
  (drawingLeftInnerTail e i h).trans (junctionTurnTail i (drawingLeftAngle e)).symm

/-- The left turn in a complete cuff is the conjugate of its original
disk-dual generator by the actual access loop (X 1493–1496). -/
theorem drawingLeftTurnBasedLoop_class_some {n : ℕ} (e : Pants.Edge n)
    (i : Fin (Pants.genus n)) (h : drawingLeftWall e = some i) :
    pathClass (drawingLeftTurnBasedLoop e) =
      pathClass (drawingLeftAccessLoop e i h) * cutDualLoop i *
        (pathClass (drawingLeftAccessLoop e i h))⁻¹ := by
  have he : drawingLeftTurnBasedLoop e =
      (((drawingLeftInnerTail e i h).trans
        ((junctionWallTurn (some i) (drawingLeftAngle e)).map continuous_subtypeVal)).trans
          (drawingLeftInnerTail e i h).symm) := by
    apply Path.ext
    funext t
    simp only [drawingLeftTurnBasedLoop, drawingLeftInnerTail, Path.trans_apply,
      Path.symm_apply, Path.cast_coe]
    split_ifs <;> try rfl
    simp [drawingTurnSolidPath, junctionWallTurn, Path.map_coe,
      junctionAngleLoop_apply, drawingEndpointWall, drawingEndpointAngle, h]
  simpa only [he, drawingLeftAccessLoop] using
    junctionWallTurn_based_class i (drawingLeftAngle e) (drawingLeftInnerTail e i h)

/-- The complete nonreference cuff class, with its actual access-loop
conjugation retained. Determining that conjugation in the fixed free
basis is a further calculation (X 1493–1496). -/
theorem drawingHelicalBasedLoop_class_some {n : ℕ} (e : Pants.Edge n)
    (i : Fin (Pants.genus n)) (h : drawingLeftWall e = some i) :
    pathClass (drawingHelicalBasedLoop e) =
      (pathClass (drawingLeftAccessLoop e i h) * cutDualLoop i *
        (pathClass (drawingLeftAccessLoop e i h))⁻¹) *
          (cutDualLoop (drawingRightHole e))⁻¹ := by
  rw [drawingHelicalBasedLoop_class, drawingLeftTurnBasedLoop_class_some e i h]

/-- Express an actual hole generator in the checked Hamiltonian
relabelling, with no change of solid basepoint (X 1493–1496). -/
theorem cutDualLoop_hamiltonian {n : ℕ} (i : Fin (Pants.genus n)) :
    cutDualLoop i = Pants.hamiltonianFreeBasis n
      (FreeGroup.of ((Pants.hamiltonianHoleEquiv n).symm i)) := by
  simpa only [Equiv.apply_symm_apply] using
    (Pants.hamiltonianFreeBasis_of ((Pants.hamiltonianHoleEquiv n).symm i)).symm

/-- The whole reference cuff in the relabelled free basis has its
negative nonreference generator, not an outer-circle class
(X 1494–1496). -/
theorem drawingHelicalBasedLoop_class_none_hamiltonian {n : ℕ} (e : Pants.Edge n)
    (h : drawingLeftWall e = none) :
    pathClass (drawingHelicalBasedLoop e) = Pants.hamiltonianFreeBasis n
      ((FreeGroup.of ((Pants.hamiltonianHoleEquiv n).symm (drawingRightHole e)))⁻¹) := by
  rw [drawingHelicalBasedLoop_class_none e h, cutDualLoop_hamiltonian, map_inv]

/-- The actual tail at circle parameter `1`, as required for the
source cuff-class input (X 1493–1496). -/
def drawingHelicalCircleTail {n : ℕ} (e : Pants.Edge n) :
    Path (cutBasepoint (Pants.genus n)) (drawingHelicalCircle e 1).val :=
  (drawingHelicalTail e).cast rfl
    (congrArg Subtype.val (drawingHelicalLoop e).toCircle_one)

/-- The complete based loop obtained from the continuous circle map
by the standard angular traversal (X 1493–1496). -/
def drawingHelicalCircleBasedLoop {n : ℕ} (e : Pants.Edge n) :
    Path (cutBasepoint (Pants.genus n)) (cutBasepoint (Pants.genus n)) :=
  ((drawingHelicalCircleTail e).trans
    ((Circle.expLoop.map (drawingHelicalCircle e).continuous).map continuous_subtypeVal)).trans
      (drawingHelicalCircleTail e).symm

/-- The standard circle traversal gives exactly the original whole
four-segment based loop, including both tails and all time parameters
(X 1493–1496). -/
theorem drawingHelicalCircleBasedLoop_eq {n : ℕ} (e : Pants.Edge n) :
    drawingHelicalCircleBasedLoop e = drawingHelicalBasedLoop e := by
  apply Path.ext
  funext t
  simp only [drawingHelicalCircleBasedLoop, drawingHelicalBasedLoop, drawingHelicalCircleTail,
    Path.trans_apply, Path.symm_apply, Path.cast_coe, Path.map_coe, Function.comp_def,
    Circle.expLoop_apply, drawingHelicalCircle, Path.toCircle_exp]

/-- The vertex word assigned to a wall label in the checked
Hamiltonian relabelling (X 1493–1496). -/
def drawingWallWord (n : ℕ) (i : WallLabel (Pants.genus n)) : FreeGroup (Pants.BasisLabel n) :=
  Pants.vertexWord ((Pants.hamiltonianWallEquiv n).symm i)

/-- Face zero gives the trivial word in the relabelled basis
(X 1494–1496). -/
theorem drawingWallWord_none (n : ℕ) : drawingWallWord n none = 1 := by
  simpa only [drawingWallWord, ← Pants.hamiltonianWallEquiv_zero n,
    Equiv.symm_apply_apply] using Pants.vertexWord_zero n

/-- Each nonreference wall word maps to its actual disk-dual class
in the solid (X 1493–1496). -/
theorem drawingWallWord_some {n : ℕ} (i : Fin (Pants.genus n)) :
    Pants.hamiltonianFreeBasis n (drawingWallWord n (some i)) = cutDualLoop i := by
  have hv : (Pants.hamiltonianWallEquiv n).symm (some i) =
      Pants.basisVertex ((Pants.hamiltonianHoleEquiv n).symm i) := by
    apply (Pants.hamiltonianWallEquiv n).injective
    simp only [Equiv.apply_symm_apply, Pants.hamiltonianWallEquiv_basisVertex]
  simpa only [drawingWallWord, hv, Pants.vertexWord_basisVertex, Equiv.apply_symm_apply] using
    Pants.hamiltonianFreeBasis_of ((Pants.hamiltonianHoleEquiv n).symm i)

/-- The oriented endpoint difference in left-to-right drawing order
(X 1493–1496). -/
def drawingOrderedCuffWord {n : ℕ} (e : Pants.Edge n) : FreeGroup (Pants.BasisLabel n) :=
  drawingWallWord n (drawingLeftWall e) * (drawingWallWord n (some (drawingRightHole e)))⁻¹

/-- Incidence identifies the drawing-order difference with the
original edge word, allowing precisely inversion (X 1493–1496). -/
theorem drawingOrderedCuffWord_eq_or_inv {n : ℕ} (e : Pants.Edge n) :
    drawingOrderedCuffWord e = Pants.cuffWord e ∨
      drawingOrderedCuffWord e = (Pants.cuffWord e)⁻¹ := by
  have hp : ({drawingLeftWall e, some (drawingRightHole e)} : Set _) =
      {Pants.hamiltonianWallEquiv n (Pants.edge e).1,
        Pants.hamiltonianWallEquiv n (Pants.edge e).2} := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      congrArg (fun s : Finset (WallLabel (Pants.genus n)) => (s : Set (WallLabel (Pants.genus n))))
        (drawingEndpointWalls_incidence e)
  rcases Set.pair_eq_pair_iff.mp hp with
    ⟨hL, hR⟩ | ⟨hL, hR⟩
  · exact Or.inl (by simp only [drawingOrderedCuffWord, drawingWallWord, hL, hR,
      Equiv.symm_apply_apply, Pants.cuffWord])
  · exact Or.inr (by simp only [drawingOrderedCuffWord, drawingWallWord, hL, hR,
      Equiv.symm_apply_apply, Pants.cuffWord, mul_inv_rev, inv_inv])

/-- The complete reference cuff has exactly its ordered endpoint
difference in the relabelled free basis, including the actual circle
traversal and basing path (X 1494–1496). -/
theorem drawingHelicalCircle_reference_orderedWord {n : ℕ} (e : Pants.Edge n)
    (h : drawingLeftWall e = none) :
    pathClass (drawingHelicalCircleBasedLoop e) =
      Pants.hamiltonianFreeBasis n (drawingOrderedCuffWord e) := by
  rw [drawingHelicalCircleBasedLoop_eq, drawingHelicalBasedLoop_class_none e h,
    drawingOrderedCuffWord, h, drawingWallWord_none, one_mul, map_inv, drawingWallWord_some]

/-- For every reference edge the full continuous cuff has the original
prescribed edge word, allowing the orientation reversal explicitly
permitted by the paper (X 1493–1496). -/
theorem drawingHelicalCircle_reference_cuffWord {n : ℕ} (e : Pants.Edge n)
    (h : drawingLeftWall e = none) :
    pathClass (drawingHelicalCircleBasedLoop e) =
        Pants.hamiltonianFreeBasis n (Pants.cuffWord e) ∨
      pathClass (drawingHelicalCircleBasedLoop e) =
        (Pants.hamiltonianFreeBasis n (Pants.cuffWord e))⁻¹ := by
  rcases drawingOrderedCuffWord_eq_or_inv e with hw | hw
  · exact Or.inl (by simpa only [hw] using drawingHelicalCircle_reference_orderedWord e h)
  · exact Or.inr (by simpa only [hw, map_inv] using drawingHelicalCircle_reference_orderedWord e h)

/-- Every original edge incident to face zero has its left drawing
endpoint on the outer wall (X 1494–1496). -/
theorem drawingLeftWall_none_of_reference {n : ℕ} (e : Pants.Edge n)
    (h : (Pants.edge e).1 = .inl 0 ∨ (Pants.edge e).2 = .inl 0) :
    drawingLeftWall e = none := by
  have hm : none ∈ ({Pants.hamiltonianWallEquiv n (Pants.edge e).1,
      Pants.hamiltonianWallEquiv n (Pants.edge e).2} : Finset _) := by
    rcases h with h | h <;> simp [h]
  have hm' := (drawingEndpointWalls_incidence e).symm ▸ hm
  simpa [eq_comm] using hm'

/-- Every original reference edge has its complete prescribed cuff
word in the checked relabelled basis, up to orientation
(X 1493–1496). -/
theorem drawingHelicalCircle_cuffWord_of_reference {n : ℕ} (e : Pants.Edge n)
    (h : (Pants.edge e).1 = .inl 0 ∨ (Pants.edge e).2 = .inl 0) :
    pathClass (drawingHelicalCircleBasedLoop e) =
        Pants.hamiltonianFreeBasis n (Pants.cuffWord e) ∨
      pathClass (drawingHelicalCircleBasedLoop e) =
        (Pants.hamiltonianFreeBasis n (Pants.cuffWord e))⁻¹ :=
  drawingHelicalCircle_reference_cuffWord e (drawingLeftWall_none_of_reference e h)

end ExoticS4.KnotBar.PlanarHandlebody
