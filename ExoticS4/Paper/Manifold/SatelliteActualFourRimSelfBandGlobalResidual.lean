import ExoticS4.Paper.Manifold.SatelliteActualFourRimSelfBandLocalInverse
import ExoticS4.Paper.Manifold.SatelliteActualFourRimSelfBandOffRectangles

/-!
# Global containment of the failure locus after self-band and rim smoothing

At nonzero signed depth, use the local inverse on the closed rim rectangle. A
zero-depth rim point covered by either angular core has a local inverse from
the corresponding rectangle at the same end. Elsewhere, away from the rounded
exterior cuff and both native outer rims, transfer the local inverse of the
self-band-corrected reference via equality of comparison germs
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883).
-/

open TauCeti Set Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open BarAtlas CornerRounding DrilledTube SignedDepth StandardMarking

/-- The compact bar atlas used by its intrinsic boundary (Paper X, §2.4, lines 861–867). -/
local instance globalRimBarChart (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

/-- The smooth structure on the compact bar (Paper X, §2.4, lines 861–867). -/
local instance globalRimBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

/-- The induced smooth structure on the boundary (Paper X, §2.4, lines 861–867). -/
local instance globalRimBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev Boundary (p : ℕ) (hp : Odd p) := ↥((𝓡∂ 3).boundary (Bar p hp))

open private StandardPantsFormula
  from ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialRescaledInnerLocal

/-- Given the two closed angular cores used at each end, the points of the native outer
rims at zero depth whose phases are outside both cores
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def zeroDepthOuterRimsOutsideCores (p : ℕ) (hp : Odd p) {ε : ℝ}
    (P : ∀ b, RegularRimAngularIntervals b ε) : Set (Boundary p hp) :=
  ⋃ e : Bool, fullOuterSeamRim p hp e ''
    {w | ∀ b, w ∉ Circle.exp '' Icc (P b).coreLower (P b).coreUpper}

set_option maxRecDepth 4096 in
/-- Given the rescaled pants and self-band formulas and the simultaneous comparison
agreeing with the reference outside the four open marked rectangles, the failure of smooth
local invertibility after the self-band correction is confined to the rounded exterior cuff
and the native zero-depth outer rims outside both closed angular cores at each end
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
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
  have hg := (W.selfBandCorrection_germs_off_rectangles hW (hR := hR) hδ y hrect).1
  exact (hy (hg.isLocalDiffeomorphAt_iff.mpr
    (intrinsicRadialRescaledReference_local_of_off_cuff_and_outerRims p hp n hδ hR E hE M hM hband
      y hcuff (fun e w he ↦ hout ⟨e, w, he⟩)))).elim

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
