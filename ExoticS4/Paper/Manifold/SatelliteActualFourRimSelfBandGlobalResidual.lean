import ExoticS4.Paper.Manifold.SatelliteActualFourRimSelfBandLocalInverse
import ExoticS4.Paper.Manifold.SatelliteActualFourRimSelfBandOffRectangles

/-!
# Fixed outer rims and the failure locus after self-band and rim smoothing

The original and corrected parametrizations agree at signed depth zero. Since
the endpoint charts have disjoint sources, the induced boundary homeomorphism
fixes both native outer rims pointwise. The common self-band correction cancels
in this homeomorphism.

At nonzero signed depth, use the local inverse on the closed rim rectangle. A
zero-depth rim point covered by either angular core has a local inverse from
the corresponding rectangle at the same end. Elsewhere, away from the rounded
exterior cuff and both native outer rims, transfer the local inverse of the
self-band-corrected reference via equality of comparison germs
(Paper X, §2.2, lines 649–656 and §2.4, lines 857–875).
-/

open TauCeti Set Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open AnnulusEndpoint BarAtlas CornerRounding DrilledTube SignedDepth StandardMarking

/-- The compact bar atlas used by its intrinsic boundary (Paper X, §2.4, lines 857–860). -/
local instance globalRimBarChart (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

/-- The smooth structure on the compact bar (Paper X, §2.4, lines 857–860). -/
local instance globalRimBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

/-- The induced smooth structure on the boundary (Paper X, §2.4, lines 857–860). -/
local instance globalRimBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev Boundary (p : ℕ) (hp : Odd p) := ↥((𝓡∂ 3).boundary (Bar p hp))

open private StandardPantsFormula
  from ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialRescaledInnerLocal

/-- Given the two closed angular cores used at each end, the points of the native outer
rims at zero depth whose phases are outside both cores
(Paper X, §2.2, lines 649–656 and §2.4, lines 857–875). -/
def zeroDepthOuterRimsOutsideCores (p : ℕ) (hp : Odd p) {ε : ℝ}
    (P : ∀ b, RegularRimAngularIntervals b ε) : Set (Boundary p hp) :=
  ⋃ e : Bool, fullOuterSeamRim p hp e ''
    {w | ∀ b, w ∉ Circle.exp '' Icc (P b).coreLower (P b).coreUpper}

/-- Given a four-rim comparison agreeing with the reference outside its open rectangles,
the induced target homeomorphism fixes both entire native outer rims at zero depth
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem ActualFourRoundedRimComparison.fixes_fullOuterSeamRim
    {p : ℕ} {hp : Odd p} {n : ℤ} {s : I} {M : MarkedSurface ≃ₜ Boundary p hp} {ε : ℝ}
    {P : ∀ b, RegularRimAngularIntervals b ε}
    (W : ActualFourRoundedRimComparison p hp n s M P) (hW : W.AgreesOffOpenRectangles)
    (e : Bool) (w : Circle) :
    (M.symm.trans W.homeomorph) (fullOuterSeamRim p hp e w) = fullOuterSeamRim p hp e w := by
  let y := fullOuterSeamRim p hp e w
  let z : fullOuterSeamDomain := ⟨(w, 0), by norm_num [fullOuterSeamDomain]⟩
  have hz : fullOuterSeamMap p hp e z = y := fullOuterSeamMap_zero p hp e w
  change W.homeomorph (M.symm y) = y
  by_cases hpatch : M.symm y ∈ ⋃ i : Bool × Bool,
      markedRimPatch (if i.2 then 1 else 0) (W.rectangle i.1 i.2).old
  · obtain ⟨⟨f, b⟩, q, _, hq⟩ := mem_iUnion.mp hpatch
    let A := W.rectangle f b
    change pantsInclusion (if b then 1 else 0) (A.old q) = M.symm y at hq
    have htarget : A.target q = y :=
      (A.original_seam q).symm.trans ((congrArg M hq).trans (M.apply_symm_apply y))
    have hfe : f = e := by
      by_contra hne
      have hdisj := disjoint_typedChart_endpoint_sources p hp hne
      exact disjoint_left.mp hdisj
        ((mem_fullOuterSeamImage_iff p hp f y).mp ⟨A.native q, htarget⟩).1
        ((mem_fullOuterSeamImage_iff p hp e y).mp ⟨z, hz⟩).1
    subst f
    have hn : A.native q = z :=
      (fullOuterSeamDiffeomorph p hp e).injective (Subtype.ext (htarget.trans hz.symm))
    have hqzero : q.val.2 = 0 :=
      (A.native_depth q).symm.trans (congrArg (fun v : fullOuterSeamDomain ↦ v.val.2) hn)
    rw [← hq, A.zero_trace q hqzero]
    exact (A.corrected_seam q).trans htarget
  · exact (hW hpatch).trans (M.apply_symm_apply y)

/-- Given a four-rim comparison and a self-height correction, precomposing both boundary
comparisons with the correction preserves the induced homeomorphism of the intrinsic boundary
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem ActualFourRoundedRimComparison.selfBandCorrection_target_eq
    {p : ℕ} {hp : Odd p} {n : ℤ} {M : MarkedSurface ≃ₜ Boundary p hp} {ε : ℝ}
    {P : ∀ b, RegularRimAngularIntervals b ε}
    (W : ActualFourRoundedRimComparison p hp n 1 M P)
    {R : Bool → ℝ} {hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15)}
    {δ : Fin 2 → ℝ} (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1) :
    let S := intrinsicSmoothSelfBandCorrection hδ hR
    (S.trans M).symm.trans (S.trans W.homeomorph) = M.symm.trans W.homeomorph := by
  intro S
  apply Homeomorph.ext
  intro y
  change W.homeomorph (S (S.symm (M.symm y))) = W.homeomorph (M.symm y)
  rw [S.apply_symm_apply]

/-- Given a four-rim comparison agreeing with the reference outside its open rectangles
and a self-height correction, precomposing both comparisons with that correction preserves
the induced target homeomorphism. It fixes both entire native zero-depth rims, and hence
the uncovered rim arcs, as well as the rounded exterior cuff
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem ActualFourRoundedRimComparison.selfBandCorrection_fixes_zeroDepth
    {p : ℕ} {hp : Odd p} {n : ℤ} {M : MarkedSurface ≃ₜ Boundary p hp} {ε : ℝ}
    {P : ∀ b, RegularRimAngularIntervals b ε}
    (W : ActualFourRoundedRimComparison p hp n 1 M P) (hW : W.AgreesOffOpenRectangles)
    {R : Bool → ℝ} {hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15)}
    {δ : Fin 2 → ℝ} (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1) :
    let S := intrinsicSmoothSelfBandCorrection hδ hR
    let T := S.trans M
    let J := S.trans W.homeomorph
    (∀ e w, (T.symm.trans J) (fullOuterSeamRim p hp e w) = fullOuterSeamRim p hp e w) ∧
    EqOn (T.symm.trans J) id (smoothCuffSet p hp n ∪ zeroDepthOuterRimsOutsideCores p hp P) := by
  intro S T J
  rw [W.selfBandCorrection_target_eq (hR := hR) hδ]
  refine ⟨W.fixes_fullOuterSeamRim hW, ?_⟩
  intro y hy
  change (M.symm.trans W.homeomorph) y = y
  rcases hy with hcuff | hrim
  · obtain ⟨w, hw⟩ := hcuff
    let v := (modelCuffPhase p hp n 2).symm w
    have hv : modelCuffPhase p hp n 2 v = w := Homeomorph.apply_symm_apply _ _
    have hJ : W.homeomorph (markedCuff 2 v) = y := by
      apply Subtype.ext
      apply (physicalBar p hp).injective
      rw [W.physical_cuff, hv]
      exact hw
    have hM : M (markedCuff 2 v) = y := (W.cuff 2 v).symm.trans hJ
    change W.homeomorph (M.symm y) = y
    rw [← hM, M.symm_apply_apply, W.cuff]
  · obtain ⟨e, w, _, rfl⟩ := mem_iUnion.mp hrim
    exact W.fixes_fullOuterSeamRim hW e w

set_option maxRecDepth 4096 in
/-- Given the rescaled pants and self-band formulas and the simultaneous comparison
agreeing with the reference outside the four open marked rectangles, the failure of smooth
local invertibility after the self-band correction is confined to the rounded exterior cuff
and the native zero-depth outer rims outside both closed angular cores at each end
(Paper X, §2.2, lines 649–656 and §2.4, lines 857–875). -/
theorem ActualFourRoundedRimComparison.selfBandCorrection_failure_locus_subset
    {p : ℕ} {hp : Odd p} {n : ℤ} {M : MarkedSurface ≃ₜ Boundary p hp} {ε : ℝ}
    {P : ∀ b, RegularRimAngularIntervals b ε}
    (W : ActualFourRoundedRimComparison p hp n 1 M P) (hW : W.AgreesOffOpenRectangles)
    (htarget : ∀ e b q, (W.rectangle e b).target q ∈
      regularOuterRimSupport p hp (e, b) W.margin W.width)
    (E : Bool → ℂ ≃ₘ[ℝ] ℂ) (hE : ∀ b, E b 0 = 0 ∧ E b 1 = 1)
    (hM : StandardPantsFormula p hp n 1 E M)
    {R : Bool → ℝ} {hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15)}
    {δ : Fin 2 → ℝ} (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1)
    (hband : RadialRescaledSelfBandFormula p hp n R hR M) :
    let J := (intrinsicSmoothSelfBandCorrection hδ hR).trans W.homeomorph
    {y | ¬ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ J (J.symm y)} ⊆
      smoothCuffSet p hp n ∪ zeroDepthOuterRimsOutsideCores p hp P := by
  intro J y hy
  change ¬ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ J (J.symm y) at hy
  by_cases hcuff : y ∈ smoothCuffSet p hp n
  · exact Or.inl hcuff
  apply Or.inr
  have hrim (e : Bool) (w : Circle) (he : fullOuterSeamRim p hp e w = y) :
      y ∈ zeroDepthOuterRimsOutsideCores p hp P := by
    unfold zeroDepthOuterRimsOutsideCores
    refine mem_iUnion.mpr ⟨e, w, ?_, he⟩
    intro b hw
    let z : fullOuterSeamDomain := ⟨(w, 0), by norm_num [fullOuterSeamDomain]⟩
    obtain ⟨_, _, _, hlocal⟩ :=
      (W.selfBandCorrection_rectangle_local hδ hband htarget e b).2.1 z rfl hw
    rw [fullOuterSeamMap_zero p hp e w, he] at hlocal
    exact hy hlocal
  by_cases hrect : y ∈ ⋃ i : Bool × Bool, range (W.rectangle i.1 i.2).target
  · obtain ⟨⟨e, b⟩, q, rfl⟩ := mem_iUnion.mp hrect
    let Q := W.rectangle e b
    have hzero : q.val.2 = 0 := by
      by_contra hq
      exact hy ((W.selfBandCorrection_rectangle_local hδ hband htarget e b).1 q hq)
    let w := (Q.native q).val.1
    have hq : Q.native q = ⟨(w, 0), by norm_num [fullOuterSeamDomain]⟩ :=
      Subtype.ext (Prod.ext rfl ((Q.native_depth q).trans hzero))
    apply hrim e w
    change fullOuterSeamRim p hp e w = fullOuterSeamMap p hp e (Q.native q)
    rw [hq, fullOuterSeamMap_zero]
  by_cases hout : ∃ (e : Bool) (w : Circle), fullOuterSeamRim p hp e w = y
  · obtain ⟨e, w, he⟩ := hout
    exact hrim e w he
  have hg := W.selfBandCorrection_germs_off_rectangles hW (hR := hR) hδ y hrect
  exact (hy (hg.isLocalDiffeomorphAt_iff.mpr
    (intrinsicRadialRescaledReference_local_of_off_cuff_and_outerRims p hp n hδ hR E hE M hM hband
      y hcuff (fun e w he ↦ hout ⟨e, w, he⟩)))).elim

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
