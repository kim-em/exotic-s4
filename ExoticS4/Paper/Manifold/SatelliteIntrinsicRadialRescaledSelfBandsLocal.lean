import ExoticS4.Paper.Manifold.SatelliteBoundaryRadialRescaledComparison
import ExoticS4.Paper.Manifold.SatelliteStandardSelfHeightRegularity
import ExoticS4.Paper.Manifold.SatelliteIntrinsicSelfCollars
import ExoticS4.Paper.Manifold.GenusTwoSmooth

/-!
# Self-band regularity of the rescaled intrinsic satellite comparison

Paper X describes the three annuli of the handle-bar marking (lines 648–655)
and the strand annuli of the knot bar (lines 856–860, 867–874). The rescaled radial
comparison fixes the two puncture walls pointwise. Given the exact self-band
formula, the comparison is a local `C¹` diffeomorphism on each open band and
fails to be `C²` at the central cuff.
-/

open TauCeti Set Topology TopologicalSpace Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open EndPantsAnnuli SeparatingSlit DrilledTube CornerRounding StandardMarking BarAtlas

attribute [local instance] finrank_real_complex_fact'

section StandardBoundarySelfBands

/- The standard boundary comparison uses this equivalence. Retain the exact
self-band formula from the construction of the homeomorphism. -/

open Metric Filter

variable (p : ℕ) (hp : Odd p) (n : ℤ)
variable (s : I) (E : Bool → ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ)
variable (h₀ : ∀ b, E b 0 = 0) (h₁ : ∀ b, E b 1 = 1)

private abbrev normalizedBoundaryEquiv := boundaryModelEquiv p hp n s E h₀ h₁

private theorem normalization_symm_eq_of_norm_gt
    (hf : ∀ b, EqOn (E b) id (ball 0 (1 / 3) ∪ ball 1 (1 / 3))ᶜ)
    (b : Bool) {z : ℂ} (hz : 3 / 2 < ‖z‖) : (E b).symm z = z := by
  apply (E b).toHomeomorph.symm_apply_eq.mpr
  apply Eq.symm
  apply hf b
  rintro (h | h)
  · rw [mem_ball, dist_zero_right] at h
    linarith
  · rw [mem_ball, dist_eq_norm] at h
    have h' := norm_add_le (z - 1) (1 : ℂ)
    simp only [sub_add_cancel, norm_one] at h'
    linarith

private theorem norm_cuffToPants_external {i : Fin 2} {x : Circle × ℝ}
    (hx : x ∈ (cuffToPants i 2).source) : 3 / 2 < ‖(cuffToPants i 2 x : planarPants).val‖ := by
  let z := cuffToPants i 2 x
  have h := (cuffToPants i 2).map_source hx
  rw [cuffToPants_target] at h
  have hu : ‖(2 * z.val)⁻¹‖ < 1 / 3 := h.2
  rw [norm_inv, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, ← one_div] at hu
  have hz : 0 < ‖z.val‖ := norm_pos_iff.mpr z.property.1
  have hnorm := (div_lt_iff₀ (by positivity)).mp hu
  change 3 / 2 < ‖z.val‖
  linarith

private theorem normalizedBoundaryEquiv_external
    (hf : ∀ b, EqOn (E b) id (ball 0 (1 / 3) ∪ ball 1 (1 / 3))ᶜ) (x : Circle × ℝ) :
    normalizedBoundaryEquiv p hp n s E h₀ h₁ (cuffInclusion 2 x) =
      polarCollar p hp n s x := by
  rcases x with ⟨w, t⟩
  by_cases ht : t = 0
  · subst t
    change normalizedBoundaryEquiv p hp n s E h₀ h₁ (markedCuff 2 w) = _
    rw [boundaryModelEquiv_cuff, polarCollar_zero]
    exact Subtype.ext (roundedSectorCollar_zero p hp n s _).symm
  obtain ⟨i, r, z, hj, he, hd⟩ := exists_pants_of_cuff 2 (w, t) ht
  have hr : r = 2 := by
    by_contra hn
    rw [pantsLegCuff, ite_eq_right hn] at hj
    exact Fin.castSucc_ne_last i hj.symm
  subst r
  obtain ⟨hs, hz⟩ := (cuffToPants_eq_iff i 2 (w, t) z).mpr hd
  rw [he, boundaryModelEquiv_pants, ← hz, polarCollar_standard p hp n s i _ hs]
  simp only [normalizedChart, OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply]
  apply congrArg (roundedChart p hp n s (decide (i = 1))).symm
  exact normalization_symm_eq_of_norm_gt E hf _ (norm_cuffToPants_external hs)

private theorem normalizedBoundaryEquiv_selfBand (i : Fin 2) {R : ℝ}
    (hR : R ∈ Ioo (0 : ℝ) (1 / 15))
    (hf : ∀ r : Fin 3, r ≠ 2 → ∀ (w : Circle) (v : UnitBandHeight),
      (w, v.val) ∈ (cuffToPants i r).source →
      (normalizedChart p hp n s (decide (i = 1)) (E (decide (i = 1)))).symm
        (cuffToPants i r (w, v.val) : planarPants).val =
        standardSelfBand p hp n (decide (i = 1)) hR (w, v)) (w : Circle) (v : UnitBandHeight) :
    normalizedBoundaryEquiv p hp n s E h₀ h₁ (cuffInclusion i.castSucc (w, v.val)) =
      standardSelfBand p hp n (decide (i = 1)) hR (w, v) := by
  by_cases hv : v.val = 0
  · obtain rfl : v = ⟨0, by norm_num⟩ := Subtype.ext hv
    change normalizedBoundaryEquiv p hp n s E h₀ h₁ (markedCuff i.castSucc w) = _
    rw [boundaryModelEquiv_cuff, standardSelfBand_zero]
    fin_cases i <;> rfl
  obtain ⟨j, r, z, hj, he, hd⟩ := exists_pants_of_cuff i.castSucc (w, v.val) hv
  have hr : r ≠ 2 := by
    rintro rfl
    exact Fin.castSucc_ne_last i hj
  rw [pantsLegCuff, ite_eq_right hr] at hj
  obtain rfl : i = j := Fin.castSucc_inj.mp hj
  obtain ⟨hs, hz⟩ := (cuffToPants_eq_iff i r (w, v.val) z).mpr hd
  rw [he, boundaryModelEquiv_pants, ← hz]
  exact hf r hr w v hs

private theorem continuousAt_normalizedBoundaryEquiv_pants (i : Fin 2) (z : planarPants) :
    ContinuousAt (normalizedBoundaryEquiv p hp n s E h₀ h₁) (pantsInclusion i z) := by
  apply (isOpenEmbedding_pantsInclusion i).continuousAt_iff.mp
  let P := normalizedChart p hp n s (decide (i = 1)) (E (decide (i = 1)))
  have ht : P.target = PantsShear.pants := normalizedChart_target p hp n s _ _ (h₀ _) (h₁ _)
  have hc : Continuous (fun q : planarPants ↦ P.symm q.val) :=
    P.continuousOn_symm.comp_continuous continuous_subtypeVal (fun q ↦ ht ▸ q.property)
  exact hc.continuousAt.congr
    (Filter.Eventually.of_forall fun q ↦ (boundaryModelEquiv_pants p hp n s E h₀ h₁ i q).symm)

private theorem continuousAt_normalizedBoundaryEquiv_selfCuff (i : Fin 2) {R : ℝ}
    (hR : R ∈ Ioo (0 : ℝ) (1 / 15))
    (hband : ∀ (w : Circle) (v : UnitBandHeight),
      normalizedBoundaryEquiv p hp n s E h₀ h₁ (cuffInclusion i.castSucc (w, v.val)) =
      standardSelfBand p hp n (decide (i = 1)) hR (w, v)) (w : Circle) :
    ContinuousAt (normalizedBoundaryEquiv p hp n s E h₀ h₁) (markedCuff i.castSucc w) := by
  apply (isOpenEmbedding_cuffInclusion i.castSucc).continuousAt_iff.mp
  let clip := projIcc (-1 : ℝ) 1 (by norm_num)
  let g (q : Circle × ℝ) :=
    standardSelfBand p hp n (decide (i = 1)) hR (q.1, clip q.2)
  have hg : Continuous g := (standardSelfBand p hp n _ hR).continuous.comp
    (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))
  apply hg.continuousAt.congr
  have hh : ∀ᶠ q : Circle × ℝ in 𝓝 (w, 0), q.2 ∈ Ioo (-1 : ℝ) 1 :=
    continuous_snd.continuousAt (isOpen_Ioo.mem_nhds (by norm_num))
  filter_upwards [hh] with q hq
  dsimp only [g, clip, Function.comp_apply]
  rw [projIcc_of_mem _ (Ioo_subset_Icc_self hq)]
  exact (hband q.1 _).symm

/-- The standard boundary comparison retains its exact native self-band
parametrizations, with the same planar normalizations for the pants and cuffs
(X, lines 648–655, 856–860, 867–874). -/
private theorem exists_standardBoundaryHomeomorph_selfBands :
    ∃ (R : Bool → ℝ) (hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15)),
      ∃ (E : Bool → (ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ)), (∀ b, E b 0 = 0 ∧ E b 1 = 1) ∧
      ∀ s : I, ∃ H : MarkedSurface ≃ₜ boundaryFaces p hp,
        (∀ (i : Fin 2) (z : planarPants), H (pantsInclusion i z) =
          (normalizedChart p hp n s (decide (i = 1)) (E (decide (i = 1)))).symm z.val) ∧
        (∀ (r : Fin 3) (w : Circle), H (markedCuff r w) =
          threeCuffs p hp n s r (modelCuffPhase p hp n r w)) ∧
        (∀ x : Circle × ℝ, H (cuffInclusion 2 x) = polarCollar p hp n s x) ∧
        ∀ (i : Fin 2) (w : Circle) (v : UnitBandHeight),
          let b := decide (i = 1)
          H (cuffInclusion i.castSucc (w, v.val)) = standardSelfBand p hp n b (hR b) (w, v) := by
  choose R hR e h0 h1 hfix hband using exists_standardSelfBands p hp n
  refine ⟨R, hR, e, fun b ↦ ⟨h0 b, h1 b⟩, ?_⟩
  intro u
  let f := normalizedBoundaryEquiv p hp n u e h0 h1
  have hx := normalizedBoundaryEquiv_external p hp n u e h0 h1 hfix
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun x ↦ by
    by_cases hz : x ∈ ⋃ i, range (pantsInclusion i)
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.mp hz
      exact continuousAt_normalizedBoundaryEquiv_pants p hp n u e h0 h1 i z
    · rw [pants_complement_cuffs, mem_compl_iff, not_not] at hz
      obtain ⟨r, w, rfl⟩ := mem_iUnion.mp hz
      have hself (i : Fin 2) : ContinuousAt f (markedCuff i.castSucc w) :=
        continuousAt_normalizedBoundaryEquiv_selfCuff p hp n u e h0 h1 i (hR _)
          (normalizedBoundaryEquiv_selfBand p hp n u e h0 h1 i (hR _) (hband _ u i)) w
      fin_cases r
      · exact hself 0
      · exact hself 1
      · apply (isOpenEmbedding_cuffInclusion 2).continuousAt_iff.mp
        have h : Continuous (polarCollar p hp n u) :=
          continuousOn_univ.mp (by simpa using (polarCollar p hp n u).continuousOn)
        exact h.continuousAt.congr (Filter.Eventually.of_forall fun q ↦ (hx q).symm))
  have hh := isHomeomorph_iff_continuous_bijective.mpr ⟨hc, f.bijective⟩
  exact ⟨f.toHomeomorphOfContinuousOpen hc hh.isOpenMap, boundaryModelEquiv_pants p hp n u e h0 h1,
    boundaryModelEquiv_cuff p hp n u e h0 h1, hx,
    fun i w v ↦ normalizedBoundaryEquiv_selfBand p hp n u e h0 h1 i (hR _) (hband _ u i) w v⟩

end StandardBoundarySelfBands

variable (p : ℕ) (hp : Odd p) (n : ℤ)

/-- The rescaled radial comparison fixes both original puncture walls
pointwise (X, lines 648–655, 856–860, 867–874). -/
theorem radialRescaledPhysicalBoundary_selfCollar (s : I) (b : Bool) (w : Circle)
    (t : InnerHeight) :
    radialRescaledPhysicalBoundary p hp n s (selfCollar p hp n b (w, t)) =
      selfCollar p hp n b (w, t) := by
  let z := (placementHomeomorph p hp n).symm (selfCollar p hp n b (w, t))
  have hz : z.val.1 = (halfAnnulus b (w, 0)).val := by
    apply Subtype.ext
    exact (selfCollar_coordinates p hp n b w t).1.trans (halfAnnulus_inner b w).symm
  have hf : radialProductBoundaryWith innerRadialParameterChange z = z := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    change radialPantsWith innerRadialParameterChange z.val.1 = z.val.1
    rw [hz, radialPants_halfWith, innerRadialParameterChange.zero, smoothHalfAnnulus_inner]
  simpa only [radialRescaledPhysicalBoundary, hf, z, Homeomorph.apply_symm_apply,
    ambient_selfCollar] using
    radialPhysicalBoundary_placedWith innerRadialParameterChange p hp n s z

private abbrev IntrinsicBoundary := ↥((𝓡∂ 3).boundary (Bar p hp))

/-- The compact bar atlas used by its intrinsic boundary (X, lines 856–866). -/
local instance radialRescaledSelfBandBarCharts :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) :=
  barChartedSpace p hp

/-- The smooth structure on the compact knot bar (X, lines 856–866). -/
local instance radialRescaledSelfBandBarManifold :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) :=
  barIsManifold p hp

/-- The smooth structure induced on the boundary of the knot bar
(X, lines 856–860). -/
local instance radialRescaledSelfBandBoundaryManifold :
    IsManifold (𝓡 2) ∞ (IntrinsicBoundary p hp) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

/-- Given the self-band radii `0 < R b < 1 / 15` and a marked-surface
homeomorphism `H`, this formula specifies its angular and height coordinates
throughout each closed self band in the original puncture wall coordinates
(X, lines 648–655, 856–860, 867–874). -/
abbrev RadialRescaledSelfBandFormula (R : Bool → ℝ)
    (hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15))
    (H : MarkedSurface ≃ₜ IntrinsicBoundary p hp) :=
  ∀ (i : Fin 2) (w : Circle) (v : UnitBandHeight),
    let b := decide (i = 1)
    H (cuffInclusion i.castSucc (w, v.val)) =
      (selfBandDiffeomorph p hp n b (w⁻¹, standardSelfHeight (hR b) v)).val

set_option maxRecDepth 4096 in
/-- A single rescaled marked comparison has the normalized pants, cuff,
exterior collar and exact native self-band formulas
(X, lines 648–655, 856–860, 867–874). -/
theorem exists_intrinsicRadialRescaledStandardBoundary_selfBands :
    ∃ (R : Bool → ℝ) (hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15))
      (E : Bool → (ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ)),
        (∀ b, E b 0 = 0 ∧ E b 1 = 1) ∧
        ∀ s : I, ∃ H : MarkedSurface ≃ₜ IntrinsicBoundary p hp,
          (∀ (i : Fin 2) (z : planarPants), physicalBar p hp (H (pantsInclusion i z)).val =
            (radialRescaledPhysicalBoundary p hp n s
              ((normalizedChart p hp n s (decide (i = 1)) (E (decide (i = 1)))).symm z.val)).val) ∧
          (∀ (r : Fin 3) (w : Circle), physicalBar p hp (H (markedCuff r w)).val =
            (threeCuffs p hp n s r (modelCuffPhase p hp n r w)).val) ∧
          (∀ x : Circle × ℝ, physicalBar p hp (H (cuffInclusion 2 x)).val =
            (radialRescaledPhysicalBoundary p hp n s (polarCollar p hp n s x)).val) ∧
          RadialRescaledSelfBandFormula p hp n R hR H := by
  obtain ⟨R, hR, E, hE, h⟩ := exists_standardBoundaryHomeomorph_selfBands p hp n
  refine ⟨R, hR, E, hE, fun s ↦ ?_⟩
  obtain ⟨H, hpants, hcuff, houter, hband⟩ := h s
  let A := radialRescaledPhysicalBoundary p hp n s
  let B := physicalBoundary p hp
  have hv (x : boundaryFaces p hp) : physicalBar p hp (B.symm x).val = x.val :=
    congrArg Subtype.val (B.apply_symm_apply x)
  refine ⟨(H.trans A).trans B.symm, ?_, ?_, ?_, ?_⟩
  · intro i z
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hv, hpants]
  · intro r w
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hv, hcuff]
    exact congrArg Subtype.val (radialRescaledPhysicalBoundary_threeCuffs p hp n s r _)
  · intro x
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hv, houter]
  · intro i w v
    dsimp only
    apply B.injective
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, B.apply_symm_apply, hband]
    change A (selfCollar p hp n _ (w⁻¹, standardSelfHeight _ v)) =
      physicalBoundary p hp (selfBandDiffeomorph p hp n _ _).val
    rw [selfBandDiffeomorph_physical]
    exact radialRescaledPhysicalBoundary_selfCollar p hp n s _ _ _

private def openBand : Opens (Circle × ℝ) :=
  ⟨Prod.snd ⁻¹' Ioo (-1) 1, isOpen_Ioo.preimage continuous_snd⟩

private def wallParam {R : ℝ} (hR : R ∈ Ioo (0 : ℝ) (1 / 15))
    (q : openBand) : Circle × selfHeights :=
  (q.val.1⁻¹, standardSelfHeight hR ⟨q.val.2, Ioo_subset_Icc_self q.property⟩)

private def circleInversion : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle where
  toEquiv := Equiv.inv Circle
  contMDiff_toFun := contMDiff_inv (𝓡 1) ∞
  contMDiff_invFun := contMDiff_inv (𝓡 1) ∞

private theorem wallParam_local {R : ℝ} (hR : R ∈ Ioo (0 : ℝ) (1 / 15)) (q : openBand) :
    IsLocalDiffeomorphAt cuffModel cuffModel 1 (wallParam hR) q := by
  let incl (y : Circle × selfHeights) : Circle × ℝ := (y.1, y.2.val)
  have hIncl : IsLocalDiffeomorph cuffModel cuffModel 1 incl :=
    ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph.prodMap
      (isLocalDiffeomorph_subtype_val (U := selfHeights))).of_le (by simp)
  have hHeight := standardSelfHeightReal_local hR.1 q.val.2
  have hq := (isLocalDiffeomorph_subtype_val («I» := cuffModel) q).of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)
  have h := hq.comp
    (hg := ((circleInversion.isLocalDiffeomorph q.val.1).of_le (by simp)).prodMap hHeight)
  have hh : Continuous (standardSelfHeightReal R) :=
    continuous_iff_continuousAt.mpr fun x ↦ (standardSelfHeightReal_hasDerivAt hR.1 x).continuousAt
  have hc : ContinuousAt (wallParam hR) q :=
    (circleInversion.continuous.comp
      (continuous_fst.comp continuous_subtypeVal)).continuousAt.prodMk
      ((hh.comp (continuous_snd.comp continuous_subtypeVal)).subtype_mk _).continuousAt
  have hcomp : IsLocalDiffeomorphAt cuffModel cuffModel 1 (incl ∘ wallParam hR) q := h
  exact IsLocalDiffeomorphAt.of_comp_left (f := incl) hcomp (hIncl _) hc

private def smoothCuffChart (j : Fin 3) :
    PartialDiffeomorph cuffModel 𝓘(ℝ, ℂ) (Circle × ℝ) MarkedSurface ∞ where
  toPartialEquiv := (markedCuffCollar j).toPartialEquiv
  open_source := (markedCuffCollar j).open_source
  open_target := (markedCuffCollar j).open_target
  contMDiffOn_toFun := (cuffInclusion_smooth j).contMDiffOn
  contMDiffOn_invFun := markedCuffCollar_symm_smooth j

private theorem cuffInclusion_local (j : Fin 3) (q : Circle × ℝ) :
    IsLocalDiffeomorphAt cuffModel 𝓘(ℝ, ℂ) ∞ (cuffInclusion j) q := by
  apply PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ (smoothCuffChart j)
  change q ∈ (markedCuffCollar j).source
  rw [markedCuffCollar, IsOpenEmbedding.toOpenPartialHomeomorph_source]
  exact mem_univ _

/-- Given radii `0 < R b < 1 / 15` and a homeomorphism satisfying
`RadialRescaledSelfBandFormula`, its restriction is a `C¹` local diffeomorphism
at every point of each open self band, including its central cuff
(X, lines 648–655, 856–860, 867–874). -/
theorem intrinsicRadialRescaledSelfBand_local {R : Bool → ℝ}
    (hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15))
    (H : MarkedSurface ≃ₜ IntrinsicBoundary p hp) (hH : RadialRescaledSelfBandFormula p hp n R hR H)
    (i : Fin 2) (w : Circle) (v : ℝ) (hv : v ∈ Ioo (-1) 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) 1 H (cuffInclusion i.castSucc (w, v)) := by
  let b := decide (i = 1)
  let q : openBand := ⟨(w, v), hv⟩
  let source := cuffInclusion i.castSucc ∘ (Subtype.val : openBand → Circle × ℝ)
  let D := selfBandDiffeomorph p hp n b
  let target := (Subtype.val : intrinsicBand p hp n b → IntrinsicBoundary p hp) ∘ D
  have hsource : IsLocalDiffeomorphAt cuffModel 𝓘(ℝ, ℂ) 1 source q :=
    ((isLocalDiffeomorph_subtype_val q).comp (hg := cuffInclusion_local i.castSucc q.val)).of_le
      (by simp)
  have ht := ((D.isLocalDiffeomorph (wallParam (hR b) q)).comp
    (hg := isLocalDiffeomorph_subtype_val (D (wallParam (hR b) q)))).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have he : H ∘ source = target ∘ wallParam (hR b) :=
    funext fun x ↦ hH i x.val.1 ⟨x.val.2, Ioo_subset_Icc_self x.property⟩
  have hcomp : IsLocalDiffeomorphAt cuffModel (𝓡 2) 1 (H ∘ source) q :=
    he.symm ▸ (wallParam_local (hR b) q).comp (hg := ht)
  exact IsLocalDiffeomorphAt.of_comp_right (e := source) (f := H) hcomp hsource

private def openBandHeights : Opens ℝ := ⟨Ioo (-1) 1, isOpen_Ioo⟩

/-- Given radii `0 < R b < 1 / 15` and a homeomorphism satisfying
`RadialRescaledSelfBandFormula`, the intrinsic wall height shows that the
homeomorphism fails to be `C²` at every point of either central self cuff
(X, lines 648–655, 856–860, 867–874). -/
theorem intrinsicRadialRescaledSelfBand_not_contMDiffAt_two {R : Bool → ℝ}
    (hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15))
    (H : MarkedSurface ≃ₜ IntrinsicBoundary p hp) (hH : RadialRescaledSelfBandFormula p hp n R hR H)
    (i : Fin 2) (w : Circle) :
    ¬ ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) 2 H (markedCuff i.castSucc w) := by
  intro hc
  let b := decide (i = 1)
  let z : openBandHeights := ⟨0, by norm_num [openBandHeights]⟩
  let f (v : openBandHeights) := cuffInclusion i.castSucc (w, v.val)
  let D := selfBandDiffeomorph p hp n b
  let g (v : openBandHeights) :=
    D (w⁻¹, standardSelfHeight (hR b) ⟨v.val, Ioo_subset_Icc_self v.property⟩)
  have hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ f :=
    (cuffInclusion_smooth i.castSucc).comp (contMDiff_const.prodMk contMDiff_subtypeVal)
  have hcomp : ContMDiffAt 𝓘(ℝ) (𝓡 2) 2 (H ∘ f) z :=
    hc.comp z (hf.contMDiffAt.of_le (by simp))
  have he : H ∘ f = Subtype.val ∘ g :=
    funext fun v ↦ hH i w ⟨v.val, Ioo_subset_Icc_self v.property⟩
  have hg := (TauCeti.ContMDiffAt.subtypeVal_comp_iff (intrinsicBand p hp n b) g z).mp
    (he ▸ hcomp)
  have hback : ContMDiffAt 𝓘(ℝ) cuffModel 2 (D.symm ∘ g) z :=
    (D.symm.contMDiff.contMDiffAt.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).comp z hg
  have hheight : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 2 (fun v ↦ ((D.symm (g v)).2 : ℝ)) z :=
    (contMDiff_subtypeVal.contMDiffAt.comp z (contMDiff_snd.contMDiffAt.comp z hback))
  have he' : (fun v ↦ ((D.symm (g v)).2 : ℝ)) =
      standardSelfHeightReal (R b) ∘ (Subtype.val : openBandHeights → ℝ) := by
    funext v
    dsimp only [g, Function.comp_apply]
    rw [D.symm_apply_apply]
    rfl
  have hs := ((isLocalDiffeomorph_subtype_val z).contMDiffAt_comp_iff
    (by simp : (2 : ℕ∞ω) ≤ ∞)).mp (he' ▸ hheight)
  exact standardSelfHeightReal_not_contDiffAt_two (hR b).1 (contMDiffAt_iff_contDiffAt.mp hs)

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
