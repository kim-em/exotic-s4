import ExoticS4.Paper.Manifold.PlanarHandlebodyUpperJunctionWords

/-! # Whole C7 cuff words for the upper planar page

For X 1493–1496, the entire upper-page cap arcs and their endpoint
tails lie in the reflected contractible central region. This computes
both complete wall turns with compatible solid basing paths. The
result uses upper centrally based wall classes, whose comparison with
the original disk-dual basis is a separate requirement.
-/

open TauCeti Set Topology Function
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.KnotBar.PlanarHandlebody

local instance : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩

local instance (g : ℕ) : ContractibleSpace (upperCentralRegion g) :=
  contractible_upperCentralRegion g

private theorem inverseGenerators_comp (α : Type*) :
    (FreeGroup.lift (fun a : α => (FreeGroup.of a)⁻¹)).comp
      (FreeGroup.lift (fun a : α => (FreeGroup.of a)⁻¹)) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro a
  simp

private def inverseGenerators (α : Type*) : FreeGroup α ≃* FreeGroup α where
  toFun := FreeGroup.lift (fun a : α => (FreeGroup.of a)⁻¹)
  invFun := FreeGroup.lift (fun a : α => (FreeGroup.of a)⁻¹)
  left_inv x := congrArg (fun f : FreeGroup α →* FreeGroup α => f x) (inverseGenerators_comp α)
  right_inv x := congrArg (fun f : FreeGroup α →* FreeGroup α => f x) (inverseGenerators_comp α)
  map_mul' := (FreeGroup.lift (fun a : α => (FreeGroup.of a)⁻¹)).map_mul

/-- The reflected free basis, with every angular generator inverted
to retain clockwise wall orientations. This is a different, explicitly
defined basis from `Pants.hamiltonianFreeBasis` (X 1493–1496). -/
def upperHamiltonianFreeBasis (n : ℕ) : FreeGroup (Pants.BasisLabel n) ≃*
    Loops (Solid (Pants.genus n)) (upperBasepoint (Pants.genus n)) :=
  ((inverseGenerators (Pants.BasisLabel n)).trans (Pants.hamiltonianFreeBasis n)).trans
    (groupIso (pageReflection (Pants.genus n)) (cutBasepoint (Pants.genus n)))

/-- Each relabelled upper generator is exactly its whole clockwise
wall class, including its reflected central tail (X 1493–1496). -/
theorem upperHamiltonianFreeBasis_of {n : ℕ} (j : Pants.BasisLabel n) :
    upperHamiltonianFreeBasis n (FreeGroup.of j) =
      upperWallClass (Pants.hamiltonianHoleEquiv n j) := by
  change groupIso (pageReflection (Pants.genus n)) (cutBasepoint (Pants.genus n))
    (Pants.hamiltonianFreeBasis n
      (FreeGroup.lift (fun a : Pants.BasisLabel n => (FreeGroup.of a)⁻¹) (FreeGroup.of j))) = _
  rw [FreeGroup.lift_apply_of, map_inv, Pants.hamiltonianFreeBasis_of,
    map_inv, pageReflection_cutDualLoop, inv_inv]

/-- Every point of an upper-page arc has nonnegative imaginary part
(X 1493–1496). -/
theorem drawingPath_im_nonneg_of_upper {n : ℕ} (e : Pants.Edge n)
    (hp : Pants.edgePage e = true) (t : I) : 0 ≤ (drawingPath e t).val.im := by
  simp [drawingPath, drawingPoint, semicirclePoint, hp]

/-- Both complete lifts of an upper-page cap arc lie in the reflected
central region (X 1493–1496). -/
theorem drawingCapSolidPath_mem_center_of_upper {n : ℕ} (e : Pants.Edge n)
    (hp : Pants.edgePage e = true) (top : Bool) (t : I) :
    drawingCapSolidPath top e t ∈ upperCentralRegion (Pants.genus n) :=
  solid_mem_upperCentral_of_im_nonneg _ (by
    simpa only [drawingCapSolidPath_projection] using drawingPath_im_nonneg_of_upper e hp t)

/-- The right junction angle of an upper-page arc lies on the upper
semicircle (X 1493–1496). -/
theorem drawingRightAngle_im_nonneg_of_upper {n : ℕ} (e : Pants.Edge n)
    (hp : Pants.edgePage e = true) : 0 ≤ (drawingRightAngle e : ℂ).im := by
  simpa only [drawingPath_one, drawingRightEndpoint_wallPoint, wallPoint, wallCenter,
    wallRadius, holeCenter, one_smul, Complex.add_im, Complex.ofReal_im, zero_add]
    using drawingPath_im_nonneg_of_upper e hp 1

/-- The left inner junction angle of an upper-page arc lies on the
upper semicircle (X 1493–1496). -/
theorem drawingLeftAngle_im_nonneg_of_upper {n : ℕ} (e : Pants.Edge n)
    (i : Fin (Pants.genus n)) (h : drawingLeftWall e = some i)
    (hp : Pants.edgePage e = true) : 0 ≤ (drawingLeftAngle e : ℂ).im := by
  simpa only [drawingPath_zero, drawingLeftEndpoint_wallPoint, h, wallPoint, wallCenter,
    wallRadius, holeCenter, one_smul, Complex.add_im, Complex.ofReal_im, zero_add]
    using drawingPath_im_nonneg_of_upper e hp 0

/-- The whole cap path over the upper page, retained in the reflected central region
with its two original inner-wall labels (X 1493–1496). -/
def drawingUpperCapCentralPath {n : ℕ} (e : Pants.Edge n)
    (i : Fin (Pants.genus n)) (h : drawingLeftWall e = some i)
    (hp : Pants.edgePage e = true) :
    Path (upperJunctionCentralPoint i (drawingLeftAngle e)
      (drawingLeftAngle_im_nonneg_of_upper e i h hp))
      (upperJunctionCentralPoint (drawingRightHole e) (drawingRightAngle e)
        (drawingRightAngle_im_nonneg_of_upper e hp)) where
  toFun t := ⟨drawingCapSolidPath false e t,
    drawingCapSolidPath_mem_center_of_upper e hp false t⟩
  continuous_toFun := (drawingCapSolidPath false e).continuous.subtype_mk _
  source' := Subtype.ext (by
    simpa only [upperJunctionCentralPoint, drawingEndpointWall, drawingEndpointAngle,
      Bool.false_eq_true, ↓reduceIte, h] using (drawingCapSolidPath false e).source)
  target' := Subtype.ext (by
    simpa only [upperJunctionCentralPoint, drawingEndpointWall, drawingEndpointAngle,
      ↓reduceIte] using (drawingCapSolidPath false e).target)

/-- A right basing path in the reflected central region for an upper-page cuff
(X 1493–1496). -/
def drawingUpperRightCentralTail {n : ℕ} (e : Pants.Edge n)
    (hp : Pants.edgePage e = true) :=
  (upperWallCentralTail (drawingRightHole e)).trans
    (upperJunctionCentralTrace (drawingRightHole e) (drawingRightAngle e)
      (drawingRightAngle_im_nonneg_of_upper e hp))

/-- The compatible left basing path includes the reverse of the
entire cap arc and stays in the reflected central region (X 1493–1496). -/
def drawingUpperLeftCentralTail {n : ℕ} (e : Pants.Edge n)
    (i : Fin (Pants.genus n)) (h : drawingLeftWall e = some i)
    (hp : Pants.edgePage e = true) :=
  (drawingUpperRightCentralTail e hp).trans (drawingUpperCapCentralPath e i h hp).symm

/-- The actual solid tail of the full upper-page cuff (X 1493–1496). -/
def drawingUpperHelicalTail {n : ℕ} (e : Pants.Edge n)
    (i : Fin (Pants.genus n)) (h : drawingLeftWall e = some i)
    (hp : Pants.edgePage e = true) :
    Path (upperBasepoint (Pants.genus n))
      (wallJunction (drawingEndpointWall e false) false (drawingEndpointAngle e false)).val :=
  ((drawingUpperLeftCentralTail e i h hp).map continuous_subtypeVal).cast rfl
    (congrArg (fun j => (wallJunction j false (drawingLeftAngle e)).val) h)

/-- The complete upper-page helical cuff with compatible central
basing, including both copies of the tail (X 1493–1496). -/
def drawingUpperHelicalBasedLoop {n : ℕ} (e : Pants.Edge n)
    (i : Fin (Pants.genus n)) (h : drawingLeftWall e = some i)
    (hp : Pants.edgePage e = true) :=
  (((drawingUpperHelicalTail e i h hp).trans
    ((drawingHelicalLoop e).map continuous_subtypeVal)).trans
      (drawingUpperHelicalTail e i h hp).symm)

/-- The compatible solid tail is the right central tail followed by
the reverse of the entire actual cap arc (X 1493–1496). -/
theorem drawingUpperHelicalTail_eq {n : ℕ} (e : Pants.Edge n)
    (i : Fin (Pants.genus n)) (h : drawingLeftWall e = some i)
    (hp : Pants.edgePage e = true) :
    drawingUpperHelicalTail e i h hp =
      ((drawingUpperRightCentralTail e hp).map continuous_subtypeVal).trans
        (drawingCapSolidPath false e).symm := by
  apply Path.ext
  funext t
  simp [drawingUpperHelicalTail, drawingUpperLeftCentralTail, Path.trans_apply,
    Path.symm_apply, Path.map_coe, drawingUpperCapCentralPath]

/-- The left turn with the actual compatible cuff tail has the
left clockwise wall class (X 1493–1496). -/
theorem drawingUpperLeftTurn_class {n : ℕ} (e : Pants.Edge n)
    (i : Fin (Pants.genus n)) (h : drawingLeftWall e = some i)
    (hp : Pants.edgePage e = true) :
    pathClass (((drawingUpperHelicalTail e i h hp).trans
      (drawingTurnSolidPath e false)).trans (drawingUpperHelicalTail e i h hp).symm) =
        upperWallClass i := by
  have he : (((drawingUpperHelicalTail e i h hp).trans
      (drawingTurnSolidPath e false)).trans (drawingUpperHelicalTail e i h hp).symm) =
      ((((drawingUpperLeftCentralTail e i h hp).map continuous_subtypeVal).trans
        ((junctionWallTurn (some i) (drawingLeftAngle e)).map continuous_subtypeVal)).trans
          ((drawingUpperLeftCentralTail e i h hp).map continuous_subtypeVal).symm) := by
    apply Path.ext
    funext t
    simp [drawingUpperHelicalTail, Path.trans_apply, Path.symm_apply, Path.cast_coe,
      drawingTurnSolidPath, junctionWallTurn, Path.map_coe, junctionAngleLoop_apply,
      drawingEndpointWall, drawingEndpointAngle, h]
  simpa only [he] using upperJunctionTurn_class_of_centralTail i (drawingLeftAngle e)
    (drawingLeftAngle_im_nonneg_of_upper e i h hp) (drawingUpperLeftCentralTail e i h hp)

/-- The complete upper-page cuff has exactly its two clockwise wall
classes with upper central basing, in left-to-right order (X 1493–1496). -/
theorem drawingUpperHelicalBasedLoop_class {n : ℕ} (e : Pants.Edge n)
    (i : Fin (Pants.genus n)) (h : drawingLeftWall e = some i)
    (hp : Pants.edgePage e = true) :
    pathClass (drawingUpperHelicalBasedLoop e i h hp) =
      upperWallClass i * (upperWallClass (drawingRightHole e))⁻¹ := by
  rw [← drawingUpperLeftTurn_class e i h hp,
    ← upperJunctionTurnTail_class (drawingRightHole e) (drawingRightAngle e)
      (drawingRightAngle_im_nonneg_of_upper e hp)]
  apply toPathClass_injective
  change Path.Homotopic.Quotient.mk (drawingUpperHelicalBasedLoop e i h hp) =
    Path.Homotopic.Quotient.mk
      (((drawingUpperHelicalTail e i h hp).trans (drawingTurnSolidPath e false)).trans
        (drawingUpperHelicalTail e i h hp).symm) ▷
      (Path.Homotopic.Quotient.mk
        (((upperJunctionTurnTail (drawingRightHole e) (drawingRightAngle e)
          (drawingRightAngle_im_nonneg_of_upper e hp)).trans
          ((junctionWallTurn (some (drawingRightHole e)) (drawingRightAngle e)).map
            continuous_subtypeVal)).trans
          (upperJunctionTurnTail (drawingRightHole e) (drawingRightAngle e)
            (drawingRightAngle_im_nonneg_of_upper e hp)).symm)).symm
  simp only [drawingUpperHelicalBasedLoop, drawingUpperHelicalTail_eq,
    upperJunctionTurnTail, drawingUpperRightCentralTail, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, drawingHelicalLoop_class, rev_trans,
    Path.Homotopic.Quotient.symm_symm, Path.Homotopic.Quotient.trans_assoc, left_cancelled]
  rfl

/-- The access loop comparing the compatible left tail with the
central upper-junction tail, in the actual solid (X 1493–1496). -/
def drawingUpperAccessLoop {n : ℕ} (e : Pants.Edge n)
    (i : Fin (Pants.genus n)) (h : drawingLeftWall e = some i)
    (hp : Pants.edgePage e = true) :
    Path (upperBasepoint (Pants.genus n)) (upperBasepoint (Pants.genus n)) :=
  ((drawingUpperLeftCentralTail e i h hp).trans
    ((upperWallCentralTail i).trans (upperJunctionCentralTrace i (drawingLeftAngle e)
      (drawingLeftAngle_im_nonneg_of_upper e i h hp))).symm).map continuous_subtypeVal

/-- The entire upper-page access loop is nullhomotopic, since both
actual basing paths lie in the same reflected contractible central region
(X 1493–1496). -/
theorem drawingUpperAccessLoop_class {n : ℕ} (e : Pants.Edge n)
    (i : Fin (Pants.genus n)) (h : drawingLeftWall e = some i)
    (hp : Pants.edgePage e = true) : pathClass (drawingUpperAccessLoop e i h hp) = 1 := by
  simpa only [drawingUpperAccessLoop, Path.map_refl, pathClass_refl] using
    pathClass_eq ((SimplyConnectedSpace.paths_homotopic
      ((drawingUpperLeftCentralTail e i h hp).trans
        ((upperWallCentralTail i).trans (upperJunctionCentralTrace i (drawingLeftAngle e)
          (drawingLeftAngle_im_nonneg_of_upper e i h hp))).symm)
      (Path.refl (upperCentralBasepoint (Pants.genus n)))).map
        (⟨Subtype.val, continuous_subtypeVal⟩ :
          C(upperCentralRegion (Pants.genus n), Solid (Pants.genus n))))


/-- The compatible actual solid tail for any upper cuff, including
the reference wall, based at the reflected basepoint (X 1493–1496). -/
def drawingUpperCuffTail {n : ℕ} (e : Pants.Edge n) (hp : Pants.edgePage e = true) :=
  ((drawingUpperRightCentralTail e hp).map continuous_subtypeVal).trans
    (drawingCapSolidPath false e).symm

/-- The full upper cuff with its compatible reflected basing
(X 1493–1496). -/
def drawingUpperCuffBasedLoop {n : ℕ} (e : Pants.Edge n) (hp : Pants.edgePage e = true) :=
  (((drawingUpperCuffTail e hp).trans
    ((drawingHelicalLoop e).map continuous_subtypeVal)).trans (drawingUpperCuffTail e hp).symm)

/-- For an inner left wall this is the already computed entire
upper-page loop (X 1493–1496). -/
theorem drawingUpperCuffBasedLoop_eq {n : ℕ} (e : Pants.Edge n)
    (i : Fin (Pants.genus n)) (h : drawingLeftWall e = some i)
    (hp : Pants.edgePage e = true) :
    drawingUpperCuffBasedLoop e hp = drawingUpperHelicalBasedLoop e i h hp := by
  simp only [drawingUpperCuffBasedLoop, drawingUpperHelicalBasedLoop,
    drawingUpperHelicalTail_eq, drawingUpperCuffTail]

/-- The reference upper cuff has exactly its inverse right wall
class; its reference-wall turn is constant (X 1494–1496). -/
theorem drawingUpperCuffBasedLoop_class_none {n : ℕ} (e : Pants.Edge n)
    (h : drawingLeftWall e = none) (hp : Pants.edgePage e = true) :
    pathClass (drawingUpperCuffBasedLoop e hp) = (upperWallClass (drawingRightHole e))⁻¹ := by
  have hz : drawingTurnSolidPath e false = Path.refl _ := by
    apply Path.ext
    funext t
    simp [drawingTurnSolidPath, junctionWallTurn, junctionAngleLoop, Path.map_coe,
      drawingEndpointWall, h, wallJunction]
  rw [← upperJunctionTurnTail_class (drawingRightHole e) (drawingRightAngle e)
    (drawingRightAngle_im_nonneg_of_upper e hp)]
  apply toPathClass_injective
  simp only [pathClass, toPathClass_toLoop, toPathClass_inv, drawingUpperCuffBasedLoop,
    drawingUpperCuffTail, upperJunctionTurnTail, drawingUpperRightCentralTail,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    drawingHelicalLoop_class, hz,
    Path.Homotopic.Quotient.mk_refl, rev_trans, Path.Homotopic.Quotient.symm_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.refl_trans, left_cancelled]
  rfl

/-- The original label of a nonreference wall evaluates to its whole
upper centrally based class in the reflected basis (X 1493–1496). -/
theorem upperHamiltonianFreeBasis_wallWord {n : ℕ} (i : Fin (Pants.genus n)) :
    upperHamiltonianFreeBasis n (drawingWallWord n (some i)) = upperWallClass i := by
  have hv : (Pants.hamiltonianWallEquiv n).symm (some i) =
      Pants.basisVertex ((Pants.hamiltonianHoleEquiv n).symm i) := by
    apply (Pants.hamiltonianWallEquiv n).injective
    simp only [Equiv.apply_symm_apply, Pants.hamiltonianWallEquiv_basisVertex]
  simpa only [drawingWallWord, hv, Pants.vertexWord_basisVertex, Equiv.apply_symm_apply] using
    upperHamiltonianFreeBasis_of ((Pants.hamiltonianHoleEquiv n).symm i)

/-- Every entire upper cuff has its ordered endpoint difference in
the explicitly reflected free basis, including face zero
(X 1493–1496). -/
theorem drawingUpperCuffBasedLoop_orderedWord {n : ℕ} (e : Pants.Edge n)
    (hp : Pants.edgePage e = true) :
    pathClass (drawingUpperCuffBasedLoop e hp) =
      upperHamiltonianFreeBasis n (drawingOrderedCuffWord e) := by
  cases h : drawingLeftWall e with
  | none =>
    rw [drawingUpperCuffBasedLoop_class_none e h hp, drawingOrderedCuffWord, h,
      drawingWallWord_none, one_mul, map_inv, upperHamiltonianFreeBasis_wallWord]
  | some i =>
    rw [drawingUpperCuffBasedLoop_eq e i h hp, drawingUpperHelicalBasedLoop_class e i h hp,
      drawingOrderedCuffWord, h, map_mul, map_inv,
      upperHamiltonianFreeBasis_wallWord, upperHamiltonianFreeBasis_wallWord]

/-- The compatible upper-page tail at circle parameter `1`
(X 1493–1496). -/
def drawingUpperCuffCircleTail {n : ℕ} (e : Pants.Edge n)
    (hp : Pants.edgePage e = true) :
    Path (upperBasepoint (Pants.genus n)) (drawingHelicalCircle e 1).val :=
  (drawingUpperCuffTail e hp).cast rfl
    (congrArg Subtype.val (drawingHelicalLoop e).toCircle_one)

/-- The complete standard angular traversal with compatible
upper-page basing (X 1493–1496). -/
def drawingUpperCuffCircleBasedLoop {n : ℕ} (e : Pants.Edge n)
    (hp : Pants.edgePage e = true) :=
  (((drawingUpperCuffCircleTail e hp).trans
    ((Circle.expLoop.map (drawingHelicalCircle e).continuous).map continuous_subtypeVal)).trans
      (drawingUpperCuffCircleTail e hp).symm)

/-- The whole circle traversal equals the original whole helical
loop, including both compatible tails (X 1493–1496). -/
theorem drawingUpperCuffCircleBasedLoop_eq {n : ℕ} (e : Pants.Edge n)
    (hp : Pants.edgePage e = true) :
    drawingUpperCuffCircleBasedLoop e hp =
      drawingUpperCuffBasedLoop e hp := by
  apply Path.ext
  funext t
  simp only [drawingUpperCuffCircleBasedLoop, drawingUpperCuffBasedLoop,
    drawingUpperCuffCircleTail, Path.trans_apply, Path.symm_apply, Path.cast_coe,
    Path.map_coe, Function.comp_def, Circle.expLoop_apply, drawingHelicalCircle,
    Path.toCircle_exp]

/-- The complete upper-page circle has its original
edge word in the reflected Hamiltonian basis, allowing inversion
(X 1493–1496). -/
theorem drawingUpperCuffCircle_cuffWord {n : ℕ} (e : Pants.Edge n)
    (hp : Pants.edgePage e = true) :
    pathClass (drawingUpperCuffCircleBasedLoop e hp) =
        upperHamiltonianFreeBasis n (Pants.cuffWord e) ∨
      pathClass (drawingUpperCuffCircleBasedLoop e hp) =
        (upperHamiltonianFreeBasis n (Pants.cuffWord e))⁻¹ := by
  rcases drawingOrderedCuffWord_eq_or_inv e with hw | hw
  case inl =>
    exact Or.inl (by simpa only [drawingUpperCuffCircleBasedLoop_eq, hw] using
      drawingUpperCuffBasedLoop_orderedWord e hp)
  case inr =>
    exact Or.inr (by simpa only [drawingUpperCuffCircleBasedLoop_eq, hw, map_inv] using
      drawingUpperCuffBasedLoop_orderedWord e hp)


end ExoticS4.KnotBar.PlanarHandlebody
