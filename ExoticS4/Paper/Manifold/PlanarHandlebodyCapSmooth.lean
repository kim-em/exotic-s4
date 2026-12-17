import ExoticS4.Paper.Manifold.PlanarHandlebodyCapGraphs

/-! # Smoothness of the curved caps away from their wall junctions

For X 1489–1496, the cap height has an explicit logarithmic expression
above the interior of the planar region. It is smooth there. This does
not assert smoothness of the planar graph parameter at a wall junction.
-/

open TauCeti Set Topology Function
open scoped Manifold ContDiff unitInterval
noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

attribute [local instance] finrank_real_complex_fact' isManifold_boundary

/-- On the planar interior, the defining equation determines the logarithm
of the planar function exactly (X 1489–1496). -/
theorem log_planar_height {g : ℕ} (z : Region g) (hz : 0 < planar g z.val) :
    Real.log (planar g z.val) = -(height g z ^ 2 - 1)⁻¹ := by
  rw [← height_equation, expNegInvGlue, ite_eq_right (by
    nlinarith [one_lt_height_of_planar_pos z hz]), Real.log_exp]

/-- The positive cap height is the explicit logarithmic graph function
on the planar interior (X 1489–1496). -/
theorem height_formula {g : ℕ} (z : Region g) (hz : 0 < planar g z.val) :
    height g z = Real.sqrt (1 - (Real.log (planar g z.val))⁻¹) := by
  rw [log_planar_height z hz, inv_neg, inv_inv, sub_neg_eq_add,
    show 1 + (height g z ^ 2 - 1) = height g z ^ 2 by ring,
    Real.sqrt_sq (zero_le_one.trans (one_le_height g z))]

/-- The radicand of the logarithmic graph function is strictly positive
on the planar interior (X 1489–1496). -/
theorem cap_radicand_pos {g : ℕ} (z : Region g) (hz : 0 < planar g z.val) :
    0 < 1 - (Real.log (planar g z.val))⁻¹ := by
  simpa only [log_planar_height z hz, inv_neg, inv_inv, sub_neg_eq_add,
    add_sub_cancel] using sq_pos_of_pos (zero_lt_one.trans_le (one_le_height g z))

/-- The planar defining function has negative logarithm on its positive
region (X 1489–1496). -/
theorem log_planar_neg {g : ℕ} (z : Region g) (hz : 0 < planar g z.val) :
    Real.log (planar g z.val) < 0 := by
  exact Real.log_neg hz ((planar_lt_half z.property).trans (by norm_num))

/-- The logarithmic cap graph function is smooth at every interior
planar point (X 1489–1496). No wall-junction smoothness is asserted. -/
theorem capHeightFormula_smoothAt {g : ℕ} (z : Region g) (hz : 0 < planar g z.val) :
    ContDiffAt ℝ ∞ (fun w : ℂ => Real.sqrt (1 - (Real.log (planar g w))⁻¹)) z.val := by
  exact (contDiffAt_const.sub (((planar_smooth g).contDiffAt.log hz.ne').inv
    (log_planar_neg z hz).ne)).sqrt (cap_radicand_pos z hz).ne'

/-- Smoothness of the explicit graph function on the whole open planar
interior (X 1489–1496). -/
theorem capHeightFormula_smoothOn (g : ℕ) :
    ContDiffOn ℝ ∞ (fun w : ℂ => Real.sqrt (1 - (Real.log (planar g w))⁻¹))
      {w | 0 < planar g w} := by
  exact fun z hz => (capHeightFormula_smoothAt
    ⟨z, (planar_nonneg g z).mp hz.le⟩ hz).contDiffWithinAt

/-- The open planar interior used to parametrize either cap away from
its wall junction circles (X 1489–1496). -/
def planarInterior (g : ℕ) : TopologicalSpace.Opens ℂ :=
  ⟨{z | 0 < planar g z}, isOpen_lt continuous_const (planar_smooth g).continuous⟩

/-- Include the planar interior in the actual closed planar region
(X 1489–1496). -/
def interiorToRegion (g : ℕ) (z : planarInterior g) : Region g :=
  ⟨z.val, (planar_nonneg g z.val).mp z.property.le⟩

/-- The actual cap height is smooth on the planar interior in its induced
smooth structure (X 1489–1496). -/
theorem capInteriorHeight_smooth (g : ℕ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (fun z : planarInterior g => height g (interiorToRegion g z)) := by
  exact (show ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞
    (fun z : planarInterior g => Real.sqrt (1 - (Real.log (planar g z.val))⁻¹)) from
      fun z => (show ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞
        (fun w : ℂ => Real.sqrt (1 - (Real.log (planar g w))⁻¹)) z.val from
          (capHeightFormula_smoothAt (interiorToRegion g z) z.property).contMDiffAt).comp z
            (show ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
              (Subtype.val : planarInterior g → ℂ) z from contMDiff_subtypeVal.contMDiffAt)).congr
          (fun z => height_formula (interiorToRegion g z) z.property)

/-- Restrict the actual cap graph to the open planar interior
(X 1489–1496). -/
def capInteriorGraph (g : ℕ) (top : Bool) (z : planarInterior g) : Boundary g :=
  capGraph g top (interiorToRegion g z)

private theorem capInteriorGraph_ambient_smooth (g : ℕ) (top : Bool) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℝ) ∞
      (fun z : planarInterior g => (capInteriorGraph g top z).val.val) := by
  exact contMDiff_subtypeVal.prodMk_space
    (show ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞
      (fun z : planarInterior g => if top then height g (interiorToRegion g z)
        else -height g (interiorToRegion g z)) from by
      cases top <;> first
      | exact capInteriorHeight_smooth g
      | exact (capInteriorHeight_smooth g).neg)

/-- Both cap graph maps are smooth in the actual intrinsic boundary
atlas away from their junction circles (X 1489–1496). -/
theorem capInteriorGraph_smooth (g : ℕ) (top : Bool) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ (capInteriorGraph g top) := by
  exact contMDiff_iff_comp_subtypeVal_boundary.mpr
    (contMDiffOn_univ.mp ((contMDiffOn_subtypeVal_comp_scalarRegularSublevel_iff
      (equation_regular g) (by simp [Module.finrank_prod]) (by simp)
      (equation_smooth g).contMDiff le_rfl).mp
        (capInteriorGraph_ambient_smooth g top).contMDiffOn))

/-- Planar projection makes the smooth interior cap parametrization
injective (X 1489–1496). -/
theorem capInteriorGraph_injective (g : ℕ) (top : Bool) : Injective (capInteriorGraph g top) := by
  exact fun _ _ h => Subtype.ext (congrArg (fun x : Boundary g => x.val.val.1) h)

/-- Each open cap interior is an open embedded subset of the actual
smooth boundary (X 1489–1496). -/
theorem capInteriorGraph_isOpenEmbedding (g : ℕ) (top : Bool) :
    IsOpenEmbedding (capInteriorGraph g top) := by
  exact (capInteriorGraph_smooth g top).continuous.isOpenEmbedding_of_injective
    (E := ℂ) (F := EuclideanSpace ℝ (Fin 2)) (capInteriorGraph_injective g top) (by simp)

/-- The open image of either cap interior in the actual smooth boundary
(X 1489–1496). -/
def capInteriorRange (g : ℕ) (top : Bool) : TopologicalSpace.Opens (Boundary g) :=
  ⟨range (capInteriorGraph g top), (capInteriorGraph_isOpenEmbedding g top).isOpen_range⟩

/-- Planar coordinates identify the open cap with its image
(X 1489–1496). -/
def capInteriorHomeomorph (g : ℕ) (top : Bool) :
    planarInterior g ≃ₜ capInteriorRange g top :=
  (capInteriorGraph_isOpenEmbedding g top).isEmbedding.toHomeomorph

/-- The inverse cap parameter is exactly the original planar coordinate
(X 1489–1496). -/
theorem capInteriorHomeomorph_symm_planar (g : ℕ) (top : Bool) (x : capInteriorRange g top) :
    ((capInteriorHomeomorph g top).symm x).val = x.val.val.val.1 := by
  exact congrArg (fun y : Boundary g => y.val.val.1)
    (congrArg Subtype.val ((capInteriorHomeomorph g top).apply_symm_apply x))

private theorem boundaryAmbient_smooth (g : ℕ) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ × ℝ) ∞ (fun x : Boundary g => x.val.val) := by
  exact (show ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℂ × ℝ) ∞
    (Subtype.val : Solid g → ℂ × ℝ) from
      contMDiff_subtypeVal_scalarRegularSublevel (equation_regular g)
        (by simp [Module.finrank_prod]) (by simp)
        (equation_smooth g).contMDiff).comp_subtypeVal_boundary

/-- The inverse cap coordinates are smooth in the induced boundary
atlas (X 1489–1496). -/
theorem capInteriorHomeomorph_symm_smooth (g : ℕ) (top : Bool) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (capInteriorHomeomorph g top).symm := by
  exact (TauCeti.ContMDiff.subtypeVal_comp_iff (planarInterior g) _).mp
    ((contDiff_fst.contMDiff.comp ((boundaryAmbient_smooth g).comp
      contMDiff_subtypeVal)).congr (capInteriorHomeomorph_symm_planar g top))

/-- Smooth graph coordinates on the entire open curved cap, with the
original planar coordinate as smooth inverse (X 1489–1496). -/
def capInteriorDiffeomorph (g : ℕ) (top : Bool) :
    planarInterior g ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ capInteriorRange g top where
  toEquiv := (capInteriorHomeomorph g top).toEquiv
  contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff (capInteriorRange g top) _).mp
    (capInteriorGraph_smooth g top)
  contMDiff_invFun := capInteriorHomeomorph_symm_smooth g top

end ExoticS4.KnotBar.PlanarHandlebody
