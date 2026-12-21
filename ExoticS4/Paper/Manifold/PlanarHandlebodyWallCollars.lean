import ExoticS4.Paper.Manifold.PlanarHandlebodyWallCuts
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Interval

/-! # Complete transverse coordinates for circular wall collars

The actual smooth wall annuli at X 1489–1496 are parametrized by
`Circle × ℝ`, with height `2 / π * arctan t`. The zero section and
both transverse directions retain their full angular parameter.
-/

open TauCeti Set Topology Function
open scoped Manifold ContDiff unitInterval
noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

private abbrev heightTan := OpenInterval.tanPartialDiffeomorph ∞

/-- A complete smooth transverse parameter for an actual wall collar
(X 1489–1496). -/
def wallHeightParam (t : ℝ) : wallHeight :=
  ⟨heightTan.symm t, by
    simpa [wallHeight] using heightTan.symm.map_source (by simp : t ∈ heightTan.target)⟩

/-- The real transverse parameter exhausts the whole open wall height
interval (X 1489–1496). -/
def wallHeightDiffeomorph : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ wallHeight where
  toFun := wallHeightParam
  invFun t := heightTan t.val
  left_inv t := heightTan.right_inv (by simp)
  right_inv t := Subtype.ext (heightTan.left_inv t.property)
  contMDiff_toFun := by
    exact (TauCeti.ContMDiff.subtypeVal_comp_iff wallHeight _).mp
      ((show ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ => 2 / Real.pi * Real.arctan t) from
        (contDiff_const.mul Real.contDiff_arctan).contMDiff).congr
          (fun t => OpenInterval.tanPartialDiffeomorph_symm_apply (n := ∞) t))
  contMDiff_invFun := by
    exact heightTan.contMDiffOn_toFun.comp_contMDiff contMDiff_subtypeVal
      (fun t => t.property)

/-- The full transverse coordinate is explicit (X 1489–1496). -/
theorem wallHeightParam_val (t : ℝ) :
    (wallHeightParam t : ℝ) = 2 / Real.pi * Real.arctan t :=
  OpenInterval.tanPartialDiffeomorph_symm_apply (n := ∞) t

/-- Transverse zero is the original wall core (X 1489–1496). -/
@[simp] theorem wallHeightParam_zero : (wallHeightParam 0 : ℝ) = 0 := by
  simp [wallHeightParam_val]

/-- The two transverse parameters `±1` are the original heights `±1/2`
(X 1489–1496). -/
theorem wallHeightParam_sign (b : Bool) :
    (wallHeightParam (if b then 1 else -1) : ℝ) = if b then 1 / 2 else -1 / 2 := by
  cases b <;> simp [wallHeightParam_val, Real.arctan_one, Real.arctan_neg] <;>
    field_simp <;> norm_num

/-- Smooth product coordinates on an entire open circular wall, with an
unbounded transverse parameter (X 1489–1496). -/
def wallCollarDiffeomorph {g : ℕ} (i : WallLabel g) :
    (Circle × ℝ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ), 𝓡 2⟯ openWallRange i :=
  ((Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr wallHeightDiffeomorph).trans
    (openWallDiffeomorph i)

/-- The corresponding actual boundary map (X 1489–1496). -/
def wallCollarMap {g : ℕ} (i : WallLabel g) (q : Circle × ℝ) : Boundary g :=
  (wallCollarDiffeomorph i q).val

/-- Both ambient coordinates of the collar are retained for all parameters
(X 1489–1496). -/
theorem wallCollarMap_val {g : ℕ} (i : WallLabel g) (u : Circle) (t : ℝ) :
    (wallCollarMap i (u, t)).val.val =
      (wallPoint i u, 2 / Real.pi * Real.arctan t) := by
  exact Prod.ext rfl (wallHeightParam_val t)

/-- The complete open wall is the image of the collar (X 1489–1496). -/
theorem range_wallCollarMap {g : ℕ} (i : WallLabel g) :
    range (wallCollarMap i) = openWallRange i := by
  exact ((wallCollarDiffeomorph i).surjective.range_comp Subtype.val).trans
    Subtype.range_val

/-- Each parametrized collar is an open embedding in the actual boundary
(X 1489–1496). -/
theorem wallCollarMap_isOpenEmbedding {g : ℕ} (i : WallLabel g) :
    IsOpenEmbedding (wallCollarMap i) :=
  (openWallRange i).isOpen.isOpenEmbedding_subtypeVal.comp
    (wallCollarDiffeomorph i).toHomeomorph.isOpenEmbedding

/-- The annular coordinates as an open partial homeomorphism with full
source, as required by the pants interface (X 1489–1496). -/
def wallCollar {g : ℕ} (i : WallLabel g) :
    OpenPartialHomeomorph (Circle × ℝ) (Boundary g) :=
  (wallCollarMap_isOpenEmbedding i).toOpenPartialHomeomorph _

/-- Every angular and transverse parameter is available (X 1489–1496). -/
@[simp] theorem wallCollar_source {g : ℕ} (i : WallLabel g) :
    (wallCollar i).source = univ := rfl

/-- The collar occupies precisely its actual open wall (X 1489–1496). -/
theorem wallCollar_target {g : ℕ} (i : WallLabel g) :
    (wallCollar i).target = openWallRange i := by
  simpa only [wallCollar, IsOpenEmbedding.toOpenPartialHomeomorph_target] using
    range_wallCollarMap i

/-- The zero section retains the original angular core map (X 1489–1496). -/
theorem wallCollar_zero {g : ℕ} (i : WallLabel g) (u : Circle) :
    wallCollar i (u, 0) = wallCoreCircle i u := by
  exact Subtype.ext (Subtype.ext (Prod.ext rfl wallHeightParam_zero))

/-- Distinct full collars are disjoint (X 1489–1496). -/
theorem wallCollars_disjoint {g : ℕ} {i j : WallLabel g} (hij : i ≠ j) :
    Disjoint (wallCollar i).target (wallCollar j).target := by
  simpa only [wallCollar_target] using openWalls_disjoint hij

/-- The full collar map is smooth in the intrinsic boundary atlas
(X 1489–1496). -/
theorem wallCollar_smooth {g : ℕ} (i : WallLabel g) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ (wallCollar i) :=
  contMDiff_subtypeVal.comp (wallCollarDiffeomorph i).contMDiff

private theorem wallCollar_symm_apply {g : ℕ} (i : WallLabel g) (x : openWallRange i) :
    (wallCollar i).symm x.val = (wallCollarDiffeomorph i).symm x := by
  exact (wallCollarMap_isOpenEmbedding i).injective
    (((wallCollar i).right_inv ((wallCollar_target i).symm ▸ x.property)).trans
      (congrArg Subtype.val ((wallCollarDiffeomorph i).apply_symm_apply x)).symm)

/-- The inverse full collar coordinates are smooth on the actual wall
(X 1489–1496). -/
theorem wallCollar_symm_smooth {g : ℕ} (i : WallLabel g) :
    ContMDiffOn (𝓡 2) ((𝓡 1).prod 𝓘(ℝ)) ∞ (wallCollar i).symm
      (wallCollar i).target := by
  exact fun x hx => (contMDiffAt_subtype_iff.mp
    (((wallCollarDiffeomorph i).symm.contMDiff.congr
      (wallCollar_symm_apply i)).contMDiffAt
        (x := ⟨x, (Set.ext_iff.mp (wallCollar_target i) x).mp hx⟩))).contMDiffWithinAt

end ExoticS4.KnotBar.PlanarHandlebody
