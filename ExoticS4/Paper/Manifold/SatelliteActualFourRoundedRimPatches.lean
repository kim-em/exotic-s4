import ExoticS4.Paper.Manifold.SatelliteActualRoundedMarkedRimCorrection
import ExoticS4.Paper.Manifold.SatelliteProtectedRimAngularIntervals
import ExoticS4.Paper.Manifold.SatelliteFourRegularRimCorrections

/-!
# Supported corrections of the marked boundary comparison on the four rounded rim patches

At both ends of the compact bar, the two closed angular cores have a common positive
signed-depth bound on which the corrected comparison is a local diffeomorphism. The
correction preserves the three cuff parametrizations and the germs along the two closed
puncture walls (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883).
-/

open TauCeti Set Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open BarAtlas CornerRounding DrilledTube StandardMarking
open private rimAngleSign from ExoticS4.Paper.Manifold.SatelliteNestedRimAngularCutoffs

/-- The compact bar atlas for the intrinsic boundary (Paper X, §2.4, lines 861–867). -/
local instance actualFourRimBarChart (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

/-- The smooth structure on the compact bar (Paper X, §2.4, lines 861–867). -/
local instance actualFourRimBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

/-- The induced smooth structure on the boundary of the compact bar
(Paper X, §2.4, lines 861–867). -/
local instance actualFourRimBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev Boundary (p : ℕ) (hp : Odd p) := ↥((𝓡∂ 3).boundary (Bar p hp))
private abbrev Comparison (p : ℕ) (hp : Odd p) := MarkedSurface ≃ₜ Boundary p hp

/-- Given a marked comparison with the rescaled pants and cuff parametrizations and nested regular
angular intervals with a cutoff on each side, there is a correction on the four rounded rim
patches. It preserves the cuff maps pointwise and has the original germ off the compact supports.
The patch closures avoid both closed puncture walls. Over both closed angular cores, the corrected
comparison is a local diffeomorphism throughout a common band of absolute signed depth less than
`δ`, where `0 < δ < R` (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_actual_four_rounded_rim_corrections (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (E : Bool → ℂ ≃ₘ[ℝ] ℂ) (hE : ∀ b, E b 0 = 0 ∧ E b 1 = 1)
    (M : Comparison p hp)
    (hM : ∀ (i : Fin 2) (z : planarPants), physicalBar p hp (M (pantsInclusion i z)).val =
      (radialRescaledPhysicalBoundary p hp n s
        ((normalizedChart p hp n s (decide (i = 1)) (E (decide (i = 1)))).symm z.val)).val)
    (hC : ∀ (j : Fin 3) (w : Circle), physicalBar p hp (M (markedCuff j w)).val =
      (threeCuffs p hp n s j (modelCuffPhase p hp n j w)).val)
    {ε R : ℝ} (P : ∀ b : Bool, RegularRimAngularIntervals b ε)
    (hcutoff : ∀ b : Bool, ∃ η : ℝ → ℝ, IsRegularRimAngularCutoff (P b) η) (hR : 0 < R) :
    ∃ (M' : Comparison p hp) (m r δ : ℝ), 0 < m ∧ 0 < δ ∧ δ < R ∧ δ < r ∧ 2 * r < 1 / 8 ∧
      (∀ j w, M' (markedCuff j w) = M (markedCuff j w)) ∧
      (∀ j w, physicalBar p hp (M' (markedCuff j w)).val =
        (threeCuffs p hp n s j (modelCuffPhase p hp n j w)).val) ∧
      (∀ y ∉ ⋃ i, regularOuterRimSupport p hp i m r, BoundaryComparisonGermEq M' M y) ∧
      (∀ i b, Disjoint (closure (regularOuterRimPatch p hp i m r))
        (range (closedPunctureWall p hp n b))) ∧
      ∀ (e b : Bool) (q : fullOuterSeamDomain), |q.val.2| < δ →
        q.val.1 ∈ Circle.exp '' Icc (P b).coreLower (P b).coreUpper →
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ M' (M'.symm (fullOuterSeamMap p hp e q)) := by
  obtain ⟨m, r, hm, hr, hsmall, hdisj, hprotect, hcover⟩ :=
    exists_protectedRegularRimPatches_for_angular_intervals p hp n s P
  let K := fun i ↦ regularOuterRimSupport p hp i m r
  let T := fun i ↦ regularOuterRimPatch p hp i m r
  have hregular (b : Bool) (w : Circle) (hw : 0 < rimAngleSide b w) :
      if b then 1 / 4 < (w : ℂ).re else (w : ℂ).re < 1 / 4 := by
    cases b <;> simpa [rimAngleSide, rimAngleSign, sub_pos] using hw
  have one (i : Bool × Bool) : ∃ (N : Comparison p hp) (d : ℝ), 0 < d ∧ d < min r R ∧
      EqOn N M (M ⁻¹' K i)ᶜ ∧
      ∀ q : fullOuterSeamDomain, |q.val.2| < d / 4 →
        q.val.1 ∈ Circle.exp '' Icc (P i.2).coreLower (P i.2).coreUpper →
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ N (N.symm (fullOuterSeamMap p hp i.1 q)) := by
    let j : Fin 2 := if i.2 then 1 else 0
    have hj : decide (j = 1) = i.2 := by cases h : i.2 <;> simp [j, h]
    let B := P (decide (j = 1))
    obtain ⟨η, hinj, hη, hηrange, hηcore, hηleft, hηright⟩ := hcutoff (decide (j = 1))
    obtain ⟨N, _, d, _, hd, hdR, hfix, _, hs, hcore⟩ :=
      exists_actual_rounded_single_rim_patch p hp i.1 j n s (E _) (hE _).1 (hE _).2 M
        (hM j) B.nested.1 B.nested.2.1.le B.nested.2.2 hinj
        (fun θ hθ ↦ hregular _ _ (B.regular θ hθ))
        (η := η) hη hηrange hηleft hηright hηcore (lt_min hr hR)
    refine ⟨N, d, hd, hdR, ?_, ?_⟩
    · intro z hz
      apply hfix
      intro h
      obtain ⟨x, q, hx, ht, hq, he⟩ := hs z h
      apply hz
      change M z ∈ K i
      rw [he]
      apply hcover i.1 i.2 x q
      · rw [← hj]
        exact Ioo_subset_Icc_self hx
      · exact hq
      · exact ht.trans (hdR.trans_le (min_le_left ..)).le
    · rintro q ht ⟨x, hx, hxq⟩
      apply hcore x (by
        change x ∈ Icc (P (decide (j = 1))).coreLower (P (decide (j = 1))).coreUpper
        rw [hj]
        exact hx) _ q ht
      exact Prod.ext hxq.symm rfl
  choose N d hd hdr hfix hcore using one
  have hno (i : Bool × Bool) (j : Fin 3) (w : Circle) : M (markedCuff j w) ∉ K i := by
    intro hy
    exact (hprotect i).2.2.2.2.2 j _ _ (subset_closure ((hprotect i).2.2.1 hy)) (hC j w)
  obtain ⟨M', hcuff, _, hfar, hgerm, hoff⟩ := exists_fourRegularRimCorrections n s m r M hC N K
    (fun i j hij ↦ (hdisj hij).mono subset_closure subset_closure)
    (fun i ↦ (hprotect i).2.1) (fun i ↦ (hprotect i).2.2.1) hfix hno
  let δ := (Finset.univ.inf' Finset.univ_nonempty d) / 4
  have hδ : 0 < δ := by
    apply div_pos _ (by norm_num)
    exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun i _ ↦ hd i)
  have hδd (i : Bool × Bool) : δ ≤ d i / 4 := by
    exact div_le_div_of_nonneg_right (Finset.inf'_le d (Finset.mem_univ i)) (by norm_num)
  have hδr : δ < min r R :=
    (hδd (false, false)).trans_lt (by linarith [hd (false, false), hdr (false, false)])
  refine ⟨M', m, r, δ, hm, hδ, hδr.trans_le (min_le_right ..), hδr.trans_le (min_le_left ..),
    hsmall, ?_, hcuff, hoff, fun i ↦ (hprotect i).2.2.2.2.1, ?_⟩
  · intro j w
    exact hfar (by
      simpa only [mem_compl_iff, mem_preimage, mem_iUnion, not_exists] using fun i ↦ hno i j w)
  · intro e b q ht hx
    have hi : fullOuterSeamMap p hp e q ∈ T (e, b) := by
      obtain ⟨x, hx', he⟩ := hx
      exact (hprotect _).2.2.1 (hcover e b x q
        ⟨(P b).nested.1.le.trans hx'.1, hx'.2.trans (P b).nested.2.2.le⟩ he.symm
        (ht.trans (hδr.trans_le (min_le_left ..))).le)
    exact ((hgerm (e, b) _ hi).isLocalDiffeomorphAt_iff).mpr
      (hcore (e, b) q (ht.trans_le (hδd _)) hx)

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open BarAtlas CornerRounding DrilledTube StandardMarking
open private regularOuterRimSupport_subset_patch from
  ExoticS4.Paper.Manifold.SatelliteDisjointRegularOuterRimSupports
open private rimAngleSign from ExoticS4.Paper.Manifold.SatelliteNestedRimAngularCutoffs

/-- Given an odd bar parameter, a winding, a rounding time, an angular margin
`0 < ε < 1 / 8`, and a positive depth bound `R`, there is a rescaled marked comparison and a
correction on its four rounded rim patches preserving all cuff
parametrizations and the original germs along both closed puncture walls and off the compact
supports. In a common band of absolute signed depth less than `δ < R`, failure of the local
diffeomorphism condition implies that the real part of the phase differs from `1 / 4` by less
than `ε` (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_rescaled_four_rounded_rim_corrections (p : ℕ) (hp : Odd p) (n : ℤ)
    (s : I) {ε R : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 8) (hR : 0 < R) :
    ∃ (M M' : Comparison p hp) (m r δ : ℝ), 0 < δ ∧ δ < R ∧
      (∀ j w, M' (markedCuff j w) = M (markedCuff j w) ∧
        physicalBar p hp (M' (markedCuff j w)).val =
          (threeCuffs p hp n s j (modelCuffPhase p hp n j w)).val) ∧
      (∀ y ∉ ⋃ i, regularOuterRimSupport p hp i m r, BoundaryComparisonGermEq M' M y) ∧
      (∀ b z, BoundaryComparisonGermEq M' M (closedPunctureWall p hp n b z)) ∧
      ∀ (e : Bool) (q : fullOuterSeamDomain), |q.val.2| < δ →
        ¬ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ M' (M'.symm (fullOuterSeamMap p hp e q)) →
          |(q.val.1 : ℂ).re - 1 / 4| < ε := by
  obtain ⟨E, hE, h⟩ := exists_intrinsicRadialRescaledStandardBoundary p hp n
  obtain ⟨M, hM, hC, _⟩ := h s
  choose P hcutoff using fun b : Bool ↦ exists_regularRimAngularCutoff b hε hε'
  obtain ⟨M', m, r, δ, hm, hδ, hδR, hδr, _, hc, hc', hoff, hwall, hcore⟩ :=
    exists_actual_four_rounded_rim_corrections p hp n s E hE M hM hC P hcutoff hR
  refine ⟨M, M', m, r, δ, hδ, hδR, fun j w ↦ ⟨hc j w, hc' j w⟩, hoff, ?_, ?_⟩
  · intro b z
    apply hoff
    rintro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    apply (Set.disjoint_left.mp (hwall i b)) _ (mem_range_self z)
    apply subset_closure
    exact regularOuterRimSupport_subset_patch p hp i hm (hδ.trans hδr) hi
  · intro e q hdepth hfail
    by_contra! hgap
    rcases le_total (1 / 4 : ℝ) (q.val.1 : ℂ).re with hpos | hneg
    · apply hfail (hcore e true q hdepth ((P true).core_cover _ ?_))
      rw [abs_of_nonneg (sub_nonneg.mpr hpos)] at hgap
      simpa [rimAngleSide, rimAngleSign] using hgap
    · apply hfail (hcore e false q hdepth ((P false).core_cover _ ?_))
      rw [abs_of_nonpos (sub_nonpos.mpr hneg)] at hgap
      simpa [rimAngleSide, rimAngleSign] using hgap

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
