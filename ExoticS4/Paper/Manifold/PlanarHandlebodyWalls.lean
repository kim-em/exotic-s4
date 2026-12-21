import ExoticS4.Paper.Manifold.PlanarHandlebodyProduct
import TauCeti.Geometry.Manifold.Boundary.SmoothMap
import TauCeti.Geometry.Manifold.InvarianceOfDomain
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Circular wall coordinates on the smooth planar thickening

The circular walls in the product model at X 1489–1496 retain their actual
angular and vertical parameters. These coordinates alone do not identify the
C7 pants or their edge meridians.
-/

open TauCeti Set Topology Function
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

attribute [local instance] finrank_real_complex_fact' isManifold_boundary

/-- The intrinsic smooth boundary of the thickening (X 1489–1496). -/
abbrev Boundary (g : ℕ) := (𝓡∂ (2 + 1)).boundary (Solid g)

/-- The outer wall and the `g` inner walls (X 1489–1496). -/
abbrev WallLabel (g : ℕ) := Option (Fin g)

/-- Centre of a circular wall (X 1489–1496). -/
def wallCenter {g : ℕ} : WallLabel g → ℂ
  | none => 0
  | some i => holeCenter i

/-- Radius of a circular wall (X 1489–1496). -/
def wallRadius {g : ℕ} : WallLabel g → ℝ
  | none => outerRadius g
  | some _ => 1

/-- All circular walls have positive radius (X 1489–1496). -/
theorem wallRadius_pos {g : ℕ} (i : WallLabel g) : 0 < wallRadius i :=
  match i with
  | none => show 0 < 3 * (g : ℝ) + 3 from by positivity
  | some _ => zero_lt_one

/-- Angular coordinate on each circular wall (X 1489–1496). -/
def wallPoint {g : ℕ} (i : WallLabel g) (u : Circle) : ℂ :=
  wallCenter i + wallRadius i • (u : ℂ)

/-- The angular coordinate has exactly the specified radius (X 1489–1496). -/
theorem wallPoint_norm {g : ℕ} (i : WallLabel g) (u : Circle) :
    ‖wallPoint i u - wallCenter i‖ = wallRadius i := by
  simp [wallPoint, Real.norm_of_nonneg (wallRadius_pos i).le]

/-- Every angular coordinate lies on the actual zero set (X 1489–1496). -/
theorem wallPoint_zero {g : ℕ} (i : WallLabel g) (u : Circle) :
    planar g (wallPoint i u) = 0 := by
  exact (planar_zero_iff g _).mpr (match i with
    | none => Or.inl (by
        simpa only [wallCenter, sub_zero, wallRadius] using
          (wallPoint_norm (none : WallLabel g) u))
    | some j => Or.inr ⟨j, wallPoint_norm (some j) u⟩)

/-- The closed vertical coordinate interval (X 1489–1496). -/
abbrev WallInterval := Icc (-1 : ℝ) 1

private theorem wall_equation {g : ℕ} (i : WallLabel g) (u : Circle) (t : WallInterval) :
    equation g (wallPoint i u, t.val) = 0 := by
  simp only [equation, wallPoint_zero, sub_zero,
    expNegInvGlue.zero_of_nonpos (show t.val ^ 2 - 1 ≤ 0 from by
      nlinarith [t.property.1, t.property.2])]

/-- The actual closed circular wall in the intrinsic smooth boundary, with
its full angular and height coordinates (X 1489–1496). -/
def closedWall {g : ℕ} (i : WallLabel g) (q : Circle × WallInterval) : Boundary g :=
  ⟨⟨(wallPoint i q.1, q.2.val), (wall_equation i q.1 q.2).le⟩,
    (mem_boundary_iff g _).mpr (wall_equation i q.1 q.2)⟩

/-- Both closed wall coordinates are retained exactly (X 1489–1496). -/
theorem closedWall_val {g : ℕ} (i : WallLabel g) (q : Circle × WallInterval) :
    (closedWall i q).val.val = (wallPoint i q.1, q.2.val) := rfl

/-- The entire closed wall parametrization is continuous (X 1489–1496). -/
theorem closedWall_continuous {g : ℕ} (i : WallLabel g) : Continuous (closedWall i) :=
  ((show Continuous (fun q : Circle × WallInterval =>
    (wallCenter i + wallRadius i • (q.1 : ℂ), q.2.val)) from by
      fun_prop).subtype_mk _).subtype_mk _

/-- Angular coordinates on a wall are unique (X 1489–1496). -/
theorem wallPoint_injective {g : ℕ} (i : WallLabel g) : Injective (wallPoint i) :=
  fun _ _ h => Subtype.ext
    (smul_right_injective ℂ (wallRadius_pos i).ne' (add_left_cancel h))

private theorem outerWall_norm (g : ℕ) (u : Circle) :
    ‖wallPoint (none : WallLabel g) u‖ = outerRadius g := by
  simpa only [wallCenter, sub_zero, wallRadius] using (wallPoint_norm (none : WallLabel g) u)

/-- Different angular walls are disjoint (X 1489–1496). -/
theorem wallPoint_ne {g : ℕ} : ∀ {i j : WallLabel g}, i ≠ j →
    ∀ u v : Circle, wallPoint i u ≠ wallPoint j v
  | none, none, hij, _, _ => (hij rfl).elim
  | none, some j, _, u, v => fun h =>
      (holeCircle_inside j _ (wallPoint_norm (some j) v)).ne
        ((congrArg norm h).symm.trans (outerWall_norm g u))
  | some i, none, _, u, v => fun h =>
      (holeCircle_inside i _ (wallPoint_norm (some i) u)).ne
        ((congrArg norm h).trans (outerWall_norm g v))
  | some i, some j, hij, u, v => fun h =>
      (holeCircle_other i j (fun he => hij (congrArg some he)) _
        (wallPoint_norm (some i) u)).ne'
        ((congrArg (fun z => ‖z - holeCenter j‖) h).trans (wallPoint_norm (some j) v))

/-- The actual closed wall annuli are pairwise disjoint (X 1489–1496). -/
theorem closedWalls_disjoint {g : ℕ} {i j : WallLabel g} (hij : i ≠ j) :
    Disjoint (range (closedWall i)) (range (closedWall j)) :=
  disjoint_left.mpr (fun _ ⟨p, hp⟩ ⟨q, hq⟩ =>
    wallPoint_ne hij p.1 q.1
      (congrArg (fun x : Boundary g => x.val.val.1) (hp.trans hq.symm)))

/-- Both coordinates of a closed wall are unique (X 1489–1496). -/
theorem closedWall_injective {g : ℕ} (i : WallLabel g) : Injective (closedWall i) :=
  fun _ _ h => Prod.ext
    (wallPoint_injective i (congrArg (fun x : Boundary g => x.val.val.1) h))
    (Subtype.ext (congrArg (fun x : Boundary g => x.val.val.2) h))

/-- Each entire closed wall is an embedded closed annulus (X 1489–1496). -/
theorem closedWall_isClosedEmbedding {g : ℕ} (i : WallLabel g) :
    IsClosedEmbedding (closedWall i) :=
  (closedWall_continuous i).isClosedEmbedding (closedWall_injective i)

/-- The open height interval on each wall (X 1489–1496). -/
def wallHeight : TopologicalSpace.Opens ℝ := ⟨Ioo (-1) 1, isOpen_Ioo⟩

/-- The circular wall away from its two junction circles (X 1489–1496). -/
def openWall {g : ℕ} (i : WallLabel g) (q : Circle × wallHeight) : Boundary g :=
  closedWall i (q.1, ⟨q.2.val, q.2.property.1.le, q.2.property.2.le⟩)

/-- The open annular coordinate retains its angular and height parameters
(X 1489–1496). -/
theorem openWall_val {g : ℕ} (i : WallLabel g) (q : Circle × wallHeight) :
    (openWall i q).val.val = (wallPoint i q.1, q.2.val) := rfl

private theorem openWall_continuous {g : ℕ} (i : WallLabel g) : Continuous (openWall i) :=
  (closedWall_continuous i).comp (continuous_fst.prodMk
    ((continuous_subtypeVal.comp continuous_snd).subtype_mk _))

private theorem openWall_injective {g : ℕ} (i : WallLabel g) : Injective (openWall i) :=
  fun _ _ h => Prod.ext
    (wallPoint_injective i (congrArg (fun x : Boundary g => x.val.val.1) h))
    (Subtype.ext (congrArg (fun x : Boundary g => x.val.val.2) h))

/-- Each open circular wall is an actual open annulus of the smooth boundary
(X 1489–1496). Invariance of domain is used only for the displayed injection. -/
theorem openWall_isOpenEmbedding {g : ℕ} (i : WallLabel g) :
    IsOpenEmbedding (openWall i) :=
  let a := BoundarylessModel.homeomorph ((𝓡 1).prod 𝓘(ℝ)) (Circle × wallHeight)
  (((openWall_continuous i).comp a.symm.continuous).isOpenEmbedding_of_injective
    (E := EuclideanSpace ℝ (Fin 1) × ℝ) (F := EuclideanSpace ℝ (Fin 2))
    ((openWall_injective i).comp a.symm.injective)
    (by simp [Module.finrank_prod])).comp a.isOpenEmbedding

private theorem openWall_ambient_smooth {g : ℕ} (i : WallLabel g) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ × ℝ) ∞
      (fun q : Circle × wallHeight => (wallPoint i q.1, q.2.val)) :=
  (show ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞
      (fun _ : Circle × wallHeight => wallCenter i) from contMDiff_const).add
    ((show ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        (fun _ : Circle × wallHeight => wallRadius i) from contMDiff_const).smul
      ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_fst)) |>.prodMk_space
    ((show ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (Subtype.val : wallHeight → ℝ) from
      contMDiff_subtypeVal).comp
      (show ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        (Prod.snd : Circle × wallHeight → wallHeight) from contMDiff_snd))

/-- The wall coordinates are smooth in the intrinsic boundary atlas
(X 1489–1496), including the circle direction. -/
theorem openWall_smooth {g : ℕ} (i : WallLabel g) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ (openWall i) :=
  contMDiff_iff_comp_subtypeVal_boundary.mpr
    (contMDiffOn_univ.mp ((contMDiffOn_subtypeVal_comp_scalarRegularSublevel_iff
      (equation_regular g) (by simp [Module.finrank_prod]) (by simp)
      (equation_smooth g).contMDiff le_rfl).mp (openWall_ambient_smooth i).contMDiffOn))

private def wallAngle {g : ℕ} (i : WallLabel g) (z : ℂ)
    (hz : ‖z - wallCenter i‖ = wallRadius i) : Circle :=
  ⟨(wallRadius i)⁻¹ • (z - wallCenter i), mem_sphere_zero_iff_norm.mpr (by
    simp only [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (wallRadius_pos i)).le,
      hz, inv_mul_cancel₀ (wallRadius_pos i).ne'])⟩

private theorem wallPoint_angle {g : ℕ} (i : WallLabel g) (z : ℂ)
    (hz : ‖z - wallCenter i‖ = wallRadius i) : wallPoint i (wallAngle i z hz) = z := by
  simp only [wallPoint, wallAngle, smul_inv_smul₀ (wallRadius_pos i).ne',
    ← add_sub_assoc, add_sub_cancel_left]

/-- The open image of the displayed annular parametrization (X 1489–1496). -/
def openWallRange {g : ℕ} (i : WallLabel g) : TopologicalSpace.Opens (Boundary g) :=
  ⟨range (openWall i), (openWall_isOpenEmbedding i).isOpen_range⟩

/-- The open annulus is exactly the corresponding circular wall at heights
strictly between its two junction circles (X 1489–1496). -/
theorem mem_openWallRange_iff {g : ℕ} (i : WallLabel g) (x : Boundary g) :
    x ∈ openWallRange i ↔
      ‖x.val.val.1 - wallCenter i‖ = wallRadius i ∧ x.val.val.2 ∈ Ioo (-1) 1 :=
  ⟨fun ⟨q, hq⟩ => hq ▸ ⟨wallPoint_norm i q.1, q.2.property⟩,
    fun ⟨hz, ht⟩ => ⟨(wallAngle i x.val.val.1 hz, ⟨x.val.val.2, ht⟩),
      Subtype.ext (Subtype.ext (Prod.ext (wallPoint_angle i _ hz) rfl))⟩⟩

private theorem central_planar_zero {g : ℕ} (x : Boundary g)
    (ht : x.val.val.2 ∈ Ioo (-1) 1) : planar g x.val.val.1 = 0 := by
  simpa only [equation, expNegInvGlue.zero_of_nonpos
    (show x.val.val.2 ^ 2 - 1 ≤ 0 from by nlinarith [ht.1, ht.2]),
    zero_sub, neg_eq_zero] using (mem_boundary_iff g x.val).mp x.property

/-- The open circular walls exhaust precisely the part of the actual boundary
strictly between heights `-1` and `1` (X 1489–1496). -/
theorem exists_mem_openWallRange_iff {g : ℕ} (x : Boundary g) :
    (∃ i : WallLabel g, x ∈ openWallRange i) ↔ x.val.val.2 ∈ Ioo (-1) 1 :=
  ⟨fun ⟨i, hi⟩ => ((mem_openWallRange_iff i x).mp hi).2,
    fun ht => match (planar_zero_iff g _).mp (central_planar_zero x ht) with
    | .inl ho => ⟨none, (mem_openWallRange_iff _ x).mpr ⟨by
        simpa only [wallCenter, sub_zero, wallRadius] using ho, ht⟩⟩
    | .inr ⟨i, hi⟩ => ⟨some i, (mem_openWallRange_iff _ x).mpr ⟨hi, ht⟩⟩⟩

/-- Angular and vertical coordinates identify the open circular wall with an
open annulus (X 1489–1496). -/
def openWallHomeomorph {g : ℕ} (i : WallLabel g) :
    (Circle × wallHeight) ≃ₜ openWallRange i :=
  (openWall_isOpenEmbedding i).isEmbedding.toHomeomorph

private theorem openWallHomeomorph_symm_eq {g : ℕ} (i : WallLabel g)
    (x : openWallRange i) : openWall i ((openWallHomeomorph i).symm x) = x.val :=
  congrArg Subtype.val ((openWallHomeomorph i).apply_symm_apply x)

/-- The inverse annular coordinate has the original vertical height
(X 1489–1496). -/
theorem openWallHomeomorph_symm_height {g : ℕ} (i : WallLabel g)
    (x : openWallRange i) : (((openWallHomeomorph i).symm x).2 : ℝ) = x.val.val.val.2 :=
  congrArg (fun y : Boundary g => y.val.val.2) (openWallHomeomorph_symm_eq i x)

/-- The inverse annular coordinate has the original angular parameter
(X 1489–1496). -/
theorem openWallHomeomorph_symm_angle {g : ℕ} (i : WallLabel g)
    (x : openWallRange i) :
    (((openWallHomeomorph i).symm x).1 : ℂ) =
      (wallRadius i)⁻¹ • (x.val.val.val.1 - wallCenter i) := by
  simpa only [openWall, closedWall, wallPoint, add_sub_cancel_left,
    inv_smul_smul₀ (wallRadius_pos i).ne'] using
      (congrArg (fun y : Boundary g => (wallRadius i)⁻¹ • (y.val.val.1 - wallCenter i))
        (openWallHomeomorph_symm_eq i x))

private theorem boundaryAmbient_smooth (g : ℕ) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ × ℝ) ∞ (fun x : Boundary g => x.val.val) :=
  (show ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℂ × ℝ) ∞
    (Subtype.val : Solid g → ℂ × ℝ) from
      contMDiff_subtypeVal_scalarRegularSublevel (equation_regular g)
        (by simp [Module.finrank_prod]) (by simp)
        (equation_smooth g).contMDiff).comp_subtypeVal_boundary

private theorem inverse_angle_coe_smooth {g : ℕ} (i : WallLabel g) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞
      (fun x : openWallRange i => (((openWallHomeomorph i).symm x).1 : ℂ)) :=
  ((show ContDiff ℝ ∞ (fun x : ℂ × ℝ =>
      (wallRadius i)⁻¹ • (x.1 - wallCenter i)) from by fun_prop).contMDiff.comp
        ((boundaryAmbient_smooth g).comp contMDiff_subtypeVal)).congr
          (openWallHomeomorph_symm_angle i)

private theorem inverse_height_coe_smooth {g : ℕ} (i : WallLabel g) :
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞
      (fun x : openWallRange i => (((openWallHomeomorph i).symm x).2 : ℝ)) :=
  (contDiff_snd.contMDiff.comp ((boundaryAmbient_smooth g).comp contMDiff_subtypeVal)).congr
    (openWallHomeomorph_symm_height i)

/-- Both inverse annular coordinates are smooth (X 1489–1496). -/
theorem openWallHomeomorph_symm_smooth {g : ℕ} (i : WallLabel g) :
    ContMDiff (𝓡 2) ((𝓡 1).prod 𝓘(ℝ)) ∞ (openWallHomeomorph i).symm :=
  ((inverse_angle_coe_smooth i).codRestrict_sphere
    (fun x => ((openWallHomeomorph i).symm x).1.property)).prodMk
    ((TauCeti.ContMDiff.subtypeVal_comp_iff wallHeight _).mp (inverse_height_coe_smooth i))

/-- The smooth open wall annuli are pairwise disjoint (X 1489–1496). -/
theorem openWalls_disjoint {g : ℕ} {i j : WallLabel g} (hij : i ≠ j) :
    Disjoint (openWallRange i : Set (Boundary g)) (openWallRange j) :=
  disjoint_left.mpr (fun _ ⟨p, hp⟩ ⟨q, hq⟩ =>
    wallPoint_ne hij p.1 q.1
      (congrArg (fun x : Boundary g => x.val.val.1) (hp.trans hq.symm)))

/-- Smooth annular coordinates on the actual intrinsic boundary of the
thickening (X 1489–1496), with no surface-classification hypothesis. -/
def openWallDiffeomorph {g : ℕ} (i : WallLabel g) :
    (Circle × wallHeight) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ), 𝓡 2⟯ openWallRange i where
  toEquiv := (openWallHomeomorph i).toEquiv
  contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff (openWallRange i) _).mp
    (openWall_smooth i)
  contMDiff_invFun := openWallHomeomorph_symm_smooth i

end ExoticS4.KnotBar.PlanarHandlebody
