import ExoticS4.Paper.Manifold.PlanarHandlebodyPageReflection

/-! # Upper junction turns based through the reflected central region

For the smooth-solid construction proposed for X 1493–1496, upper
junctions have compatible tails in the reflected central region. The
clockwise wall classes below retain the reflected basepoint.
-/

open TauCeti Set Topology Function
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.KnotBar.PlanarHandlebody

local instance : ContractibleSpace (Icc (-1 : ℝ) 1) :=
  (convex_Icc (-1 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩

local instance (g : ℕ) : ContractibleSpace (upperCentralRegion g) :=
  contractible_upperCentralRegion g

/-- Move the angular basepoint within the upper unit semicircle
(X 1493–1496). -/
def upperAnglePath (u : Circle) (hu : 0 ≤ (u : ℂ).im) : Path (-1 : Circle) u :=
  ((lowerAnglePath u⁻¹ (by simpa using hu)).map
    (continuous_inv : Continuous (Inv.inv : Circle → Circle))).cast
      (by simp) (by simp)

/-- Every point of the entire upper angular path stays in the upper
half-plane (X 1493–1496). -/
theorem upperAnglePath_im (u : Circle) (hu : 0 ≤ (u : ℂ).im) (t : I) :
    0 ≤ (upperAnglePath u hu t : ℂ).im := by
  simpa [upperAnglePath, Circle.coe_inv_eq_conj] using
    lowerAnglePath_im u⁻¹ (by simpa using hu) t

/-- Rotate the basepoint through the upper semicircle and descend to
the actual junction height (X 1493–1496). -/
def upperJunctionHomotopy {g : ℕ} (i : Fin g) (u : Circle) (hu : 0 ≤ (u : ℂ).im) :
    (wallLeftCircle i).Homotopy (junctionTurnCircle (some i) u) where
  toFun q := closedWall (some i) (upperAnglePath u hu q.1 * q.2,
    ⟨-(q.1 : ℝ), by constructor <;> linarith [q.1.property.1, q.1.property.2]⟩)
  continuous_toFun := (closedWall_continuous (some i)).comp
    ((((upperAnglePath u hu).continuous.comp continuous_fst).mul continuous_snd).prodMk
      ((continuous_fst.subtypeVal.neg).subtype_mk _))
  map_zero_left w := by simp [wallLeftCircle, wallCoreCircle]
  map_one_left w := by simp [junctionTurnCircle, wallJunction]

/-- The complete moving-basepoint trace stays in the reflected
central region (X 1493–1496). -/
theorem upperJunctionHomotopy_trace_mem_center {g : ℕ} (i : Fin g) (u : Circle)
    (hu : 0 ≤ (u : ℂ).im) (t : I) :
    ((upperJunctionHomotopy i u hu).evalAt 1 t).val ∈ upperCentralRegion g := by
  apply solid_mem_upperCentral_of_im_nonneg
  change 0 ≤ (wallPoint (some i) (upperAnglePath u hu t * 1)).im
  simpa [wallPoint, wallCenter, wallRadius, holeCenter] using upperAnglePath_im u hu t

/-- Reflection fixes the left point on each whole wall circle and
reverses its angular coordinate (X 1493–1496). -/
theorem pageReflection_wallLeftCircle {g : ℕ} (i : Fin g) (w : Circle) :
    pageReflection g (wallLeftCircle i w).val = (wallLeftCircle i w⁻¹).val := by
  apply Subtype.ext
  dsimp [pageReflection, wallLeftCircle, wallCoreCircle, closedWall, wallPoint,
    wallCenter, wallRadius]
  simp [Complex.inv_def,
    show starRingEnd ℂ (holeCenter i) = holeCenter i from RCLike.conj_ofReal _]

/-- The left wall point, retained in the reflected central region
(X 1493–1496). -/
def upperWallCentralPoint {g : ℕ} (i : Fin g) : upperCentralRegion g :=
  ⟨(wallCoreCircle (some i) (-1)).val,
    solid_mem_upperCentral_of_im_nonneg _ (by
      simp [wallCoreCircle, closedWall, wallPoint, wallCenter, wallRadius, holeCenter])⟩

/-- A whole central tail from the reflected basepoint to the left
wall point (X 1493–1496). -/
def upperWallCentralTail {g : ℕ} (i : Fin g) :
    Path (upperCentralBasepoint g) (upperWallCentralPoint i) :=
  ((wallCentralTail i).map (upperCentralHomeomorph g).symm.continuous).cast rfl
    (Subtype.ext (by
      simpa [wallLeftCircle, wallCentralPoint, upperWallCentralPoint, upperCentralHomeomorph]
        using (pageReflection_wallLeftCircle i 1).symm))

/-- This actual solid tail retains its reflected basepoint
(X 1493–1496). -/
def upperWallLeftTail {g : ℕ} (i : Fin g) :
    Path (upperBasepoint g) (wallCoreCircle (some i) (-1)).val :=
  (upperWallCentralTail i).map continuous_subtypeVal

/-- The complete clockwise wall class with upper central basing.
It is not identified here with the original `cutDualLoop`
(X 1493–1496). -/
def upperWallClass {g : ℕ} (i : Fin g) : Loops (Solid g) (upperBasepoint g) :=
  pathClass (((upperWallLeftTail i).trans
    ((Circle.expLoop.symm.map (wallLeftCircle i).continuous).map
      continuous_subtypeVal)).trans (upperWallLeftTail i).symm)

/-- An upper angular junction as a point of the reflected central
region (X 1493–1496). -/
def upperJunctionCentralPoint {g : ℕ} (i : Fin g) (u : Circle) (hu : 0 ≤ (u : ℂ).im) :
    upperCentralRegion g :=
  ⟨(wallJunction (some i) false u).val,
    solid_mem_upperCentral_of_im_nonneg _ (by
      simpa [wallJunction, closedWall, wallPoint, wallCenter, wallRadius, holeCenter] using hu)⟩

/-- The entire moving-basepoint trace as a path in the reflected
central region (X 1493–1496). -/
def upperJunctionCentralTrace {g : ℕ} (i : Fin g) (u : Circle) (hu : 0 ≤ (u : ℂ).im) :
    Path (upperWallCentralPoint i) (upperJunctionCentralPoint i u hu) where
  toFun t := ⟨((upperJunctionHomotopy i u hu).evalAt 1 t).val,
    upperJunctionHomotopy_trace_mem_center i u hu t⟩
  continuous_toFun :=
    (continuous_subtypeVal.comp ((upperJunctionHomotopy i u hu).evalAt 1).continuous).subtype_mk _
  source' := Subtype.ext (by simp [wallLeftCircle, upperWallCentralPoint])
  target' := Subtype.ext (by simp [junctionTurnCircle, upperJunctionCentralPoint])

/-- Base a complete upper junction turn through the reflected central
region (X 1493–1496). -/
def upperJunctionTurnTail {g : ℕ} (i : Fin g) (u : Circle) (hu : 0 ≤ (u : ℂ).im) :
    Path (upperBasepoint g) (wallJunction (some i) false u).val :=
  ((upperWallCentralTail i).trans (upperJunctionCentralTrace i u hu)).map continuous_subtypeVal

/-- The entire upper junction turn gives the same clockwise wall
class with its actual upper central tail (X 1493–1496). -/
theorem upperJunctionTurnTail_class {g : ℕ} (i : Fin g) (u : Circle)
    (hu : 0 ≤ (u : ℂ).im) :
    pathClass (((upperJunctionTurnTail i u hu).trans
      ((junctionWallTurn (some i) u).map continuous_subtypeVal)).trans
        (upperJunctionTurnTail i u hu).symm) = upperWallClass i := by
  have h := Path.Homotopic.Quotient.map_trans_evalAt (upperJunctionHomotopy i u hu)
    (Path.Homotopic.Quotient.mk Circle.expLoop.symm)
  have h' := congrArg (fun p =>
    ((Path.Homotopic.Quotient.mk (upperWallLeftTail i) ▷
      p.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(Boundary g, Solid g))) ▷
      (Path.Homotopic.Quotient.mk
        (((upperJunctionHomotopy i u hu).evalAt 1).map continuous_subtypeVal)).symm) ▷
      (Path.Homotopic.Quotient.mk (upperWallLeftTail i)).symm) h
  simp only [map_trans, ← Path.Homotopic.Quotient.mk_map,
    Path.Homotopic.Quotient.trans_assoc, right_cancelled] at h'
  have he : (((upperJunctionTurnTail i u hu).trans
      ((junctionWallTurn (some i) u).map continuous_subtypeVal)).trans
        (upperJunctionTurnTail i u hu).symm) =
      (((upperWallLeftTail i).trans (((upperJunctionHomotopy i u hu).evalAt 1).map
        continuous_subtypeVal)).trans
          ((Circle.expLoop.symm.map (junctionTurnCircle (some i) u).continuous).map
            continuous_subtypeVal)).trans
              ((upperWallLeftTail i).trans (((upperJunctionHomotopy i u hu).evalAt 1).map
                continuous_subtypeVal)).symm := by
    simp only [upperJunctionTurnTail, Path.map_trans]
    exact Path.ext (funext fun _ => rfl)
  simpa only [he, upperWallClass, pathClass, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, rev_trans, Path.Homotopic.Quotient.trans_assoc]
    using congrArg toLoop h'.symm

/-- Every tail in the reflected central region gives this same whole
clockwise wall class (X 1493–1496). -/
theorem upperJunctionTurn_class_of_centralTail {g : ℕ} (i : Fin g) (u : Circle)
    (hu : 0 ≤ (u : ℂ).im)
    (tail : Path (upperCentralBasepoint g) (upperJunctionCentralPoint i u hu)) :
    pathClass ((((tail.map continuous_subtypeVal).trans
      ((junctionWallTurn (some i) u).map continuous_subtypeVal)).trans
        (tail.map continuous_subtypeVal).symm)) = upperWallClass i := by
  have ht := Path.Homotopic.Quotient.eq.mpr
    ((SimplyConnectedSpace.paths_homotopic tail
      ((upperWallCentralTail i).trans (upperJunctionCentralTrace i u hu))).map
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(upperCentralRegion g, Solid g)))
  simpa only [pathClass, upperJunctionTurnTail, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, ht] using upperJunctionTurnTail_class i u hu

private theorem expLoop_symm_inv (t : I) :
    (Circle.expLoop.symm t)⁻¹ = Circle.expLoop t := by
  simp [Path.symm_apply, Circle.expLoop_apply, unitInterval.coe_symm_eq, mul_sub]

/-- Reflection reverses the entire clockwise wall traversal, with the
fixed wall point retained explicitly (X 1493–1496). -/
theorem pageReflection_wallClockwise {g : ℕ} (i : Fin g) :
    ((Circle.expLoop.symm.map (wallLeftCircle i).continuous).map continuous_subtypeVal).map
      (pageReflection g).continuous =
    ((Circle.expLoop.map (wallLeftCircle i).continuous).map continuous_subtypeVal).cast
      (by simpa only [inv_one] using pageReflection_wallLeftCircle i 1)
      (by simpa only [inv_one] using pageReflection_wallLeftCircle i 1) := by
  apply Path.ext
  funext t
  simpa only [Path.map_coe, Path.cast_coe, Function.comp_apply, expLoop_symm_inv]
    using pageReflection_wallLeftCircle i (Circle.expLoop.symm t)

/-- The upper tail is exactly the reflection of the original central
tail, with its unchanged wall endpoint (X 1493–1496). -/
theorem upperWallLeftTail_reflected {g : ℕ} (i : Fin g) :
    upperWallLeftTail i = ((wallLeftTail i).map (pageReflection g).continuous).cast rfl
      (by simpa [wallLeftCircle] using (pageReflection_wallLeftCircle i 1).symm) :=
  Path.ext (funext fun _ => rfl)

/-- The reflection sends the original positive disk-dual generator
to the inverse upper centrally based clockwise class. Both actual
basepoints are retained (X 1493–1496). -/
theorem pageReflection_cutDualLoop {g : ℕ} (i : Fin g) :
    groupIso (pageReflection g) (cutBasepoint g) (cutDualLoop i) = (upperWallClass i)⁻¹ := by
  rw [← wallLeftCircle_based_class i]
  apply toPathClass_injective
  simp only [groupIso, MulEquiv.ofBijective, mapLoops, mapBasedLoops, pathClass,
    toPathClass_toLoop, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.symm_refl, Path.Homotopic.Quotient.trans_refl,
    toPathClass_inv, upperWallClass]
  change (Path.Homotopic.Quotient.mk
    ((((wallLeftTail i).trans ((Circle.expLoop.symm.map (wallLeftCircle i).continuous).map
      continuous_subtypeVal)).trans (wallLeftTail i).symm).map
        (pageReflection g).continuous)) =
    (Path.Homotopic.Quotient.mk (((upperWallLeftTail i).trans
      ((Circle.expLoop.symm.map (wallLeftCircle i).continuous).map
        continuous_subtypeVal)).trans (upperWallLeftTail i).symm)).symm
  have he : ((((wallLeftTail i).trans
      ((Circle.expLoop.symm.map (wallLeftCircle i).continuous).map continuous_subtypeVal)).trans
        (wallLeftTail i).symm).map (pageReflection g).continuous) =
      (((upperWallLeftTail i).trans
        ((Circle.expLoop.map (wallLeftCircle i).continuous).map continuous_subtypeVal)).trans
          (upperWallLeftTail i).symm) := by
    apply Path.ext
    funext t
    simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply,
      upperWallLeftTail_reflected, Path.cast_coe]
    split_ifs
    all_goals simp [pageReflection_wallLeftCircle, Circle.expLoop_apply,
      unitInterval.coe_symm_eq, mul_sub]
  rw [he]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    rev_trans, Path.Homotopic.Quotient.symm_symm, Path.Homotopic.Quotient.trans_assoc,
    ← Path.map_symm]

end ExoticS4.KnotBar.PlanarHandlebody
