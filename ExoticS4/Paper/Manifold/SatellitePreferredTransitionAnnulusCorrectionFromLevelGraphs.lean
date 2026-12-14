import ExoticS4.Paper.Manifold.SatelliteActualPreferredAnnuliAssembly
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualInnerLevelGraphs
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualOuterLevelGraphs
import ExoticS4.Paper.Manifold.SatelliteCylinderNestedLevelGraphOrder
import ExoticS4.Paper.Manifold.SatelliteCylinderExpandedGluingAtLevels

/-!
# Actual relative correction on a preferred transition annulus

Given the inner and outer level graphs of the same boundary comparison,
there is a relative correction on either side of the preferred cuff.
The enlarged closed annulus stays on its chosen side and the correction
fixes all three marked cuff maps (X, §2.2, lines 652–656, and §2.4,
lines 864–883).
-/

open TauCeti Set Filter Topology TopologicalSpace Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite StandardMarking BarAtlas CornerRounding CutPants DrilledTube SignedDepth

variable {p : ℕ} {hp : Odd p}

attribute [local instance] preferredSideBarCharts preferredSideBarManifold
  preferredSideBoundaryManifold

private abbrev SideBoundary := ↥((𝓡∂ 3).boundary (Bar p hp))
private abbrev SideComparison := MarkedSurface ≃ₜ SideBoundary (p := p) (hp := hp)
private abbrev CircleDiff := Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle
private abbrev DepthBand (a b : ℝ) : Set (Circle × ℝ) := Prod.snd ⁻¹' Ioo a b

open private depthOrientationDiffeomorph
  from ExoticS4.Paper.Manifold.SatelliteCentralCylinderInnerLevelGraphs
open private cuffInclusion_local
  from ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialRescaledSelfBandsLocal
open private shiftOuterLevel
  from ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualOuterLevelGraphs

open private positiveCuff_ne_cuffInclusion_of_nonzero_depth
  from ExoticS4.Paper.Manifold.SatelliteActualPreferredAnnuliAssembly

set_option maxRecDepth 4096 in
/-- Given a boundary comparison in a common cylinder with ordered, degree-one
level graphs and smooth local inverses at both selected levels, there is a
relative correction with expanded endpoints in the cylinder. The correction
preserves the expanded closed image and agrees with the original comparison
on both selected levels and off the expanded open annulus
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_preferredPhysicalAnnulusCorrection_of_order
    {L a b σ : ℝ} (ha : -L < a) (hab : a < b) (hb : b < L) (side : Bool)
    (hs : if side then 0 < a else b < 0)
    {W : Opens (SideBoundary (p := p) (hp := hp))}
    (c : (Circle × ℝ) ≃ₘ⟮cuffModel, 𝓡 2⟯ W)
    (Q : PositiveSatelliteBoundaryComparison p hp (preferredSmoothCuff p hp))
    (E : preferredTransitionCuffBuffer L → Circle × ℝ)
    (hE : IsOpenEmbedding E)
    (hEeq : ∀ q : preferredTransitionCuffBuffer L,
      (c (E q)).val = Q.homeomorph (cuffInclusion 2 q.val))
    (e₀ e₁ : CircleDiff)
    (haLocal : ∀ w, IsLocalDiffeomorphAt cuffModel cuffModel ∞
      (preferredTransitionCuffCoordinates E) (w, a))
    (hbLocal : ∀ w, IsLocalDiffeomorphAt cuffModel cuffModel ∞
      (preferredTransitionCuffCoordinates E) (w, b))
    (hea : ∀ w, (preferredTransitionCuffCoordinates E (w, a)).1 = e₀ w)
    (heb : ∀ w, (preferredTransitionCuffCoordinates E (w, b)).1 = e₁ w)
    (hdeg₀ : e₀.toHomeomorph.toContinuousMap.circleDegree = 1)
    (hdeg₁ : e₁.toHomeomorph.toContinuousMap.circleDegree = 1)
    (hσ : σ = 1 ∨ σ = -1)
    (horder : ∃ w, σ * (preferredTransitionCuffCoordinates E (e₀.symm w, a)).2 <
      σ * (preferredTransitionCuffCoordinates E (e₁.symm w, b)).2) :
    ∃ J : PreferredPhysicalAnnulusCorrection Q a b side,
      -L < J.lower ∧ J.upper < L ∧
      EqOn J.comparison.homeomorph Q.homeomorph
        (cuffInclusion 2 '' DepthBand J.lower J.upper)ᶜ ∧
      preferredTransitionAnnularBand J.comparison.homeomorph J.lower J.upper =
        preferredTransitionAnnularBand Q.homeomorph J.lower J.upper ∧
      (∀ j w, Q.homeomorph (positiveSatelliteBoundaryMarking.cuff j w) ∉
        preferredTransitionAnnularBand Q.homeomorph J.lower J.upper) ∧
      ∀ w : Circle,
        J.comparison.homeomorph (cuffInclusion 2 (w, a)) = Q.homeomorph (cuffInclusion 2 (w, a)) ∧
        J.comparison.homeomorph (cuffInclusion 2 (w, b)) =
          Q.homeomorph (cuffInclusion 2 (w, b)) := by
  let l := if side then a / 2 else -L
  let u := if side then L else b / 2
  have hla : l < a := by
    cases side
    · exact ha
    · exact half_lt_self (show 0 < a from hs)
  have hbu : b < u := by
    cases side
    · change b < b / 2
      have hb₀ : b < 0 := hs
      linarith
    · exact hb
  have hll : -L ≤ l := by
    cases side
    · exact le_rfl
    · change -L ≤ a / 2
      have hL : 0 < L := by linarith [ha, hab, hb]
      exact (neg_nonpos.mpr hL.le).trans (half_pos hs).le
  have huu : u ≤ L := by
    cases side
    · change b / 2 ≤ L
      have hL : 0 < L := by linarith [ha, hab, hb]
      have hb₀ : b < 0 := hs
      linarith
    · exact le_rfl
  have hside (t : ℝ) (ht : t ∈ Ioo l u) : t ≠ 0 := by
    cases side
    · have h : u < 0 := div_neg_of_neg_of_pos (show b < 0 from hs) (by norm_num)
      exact ne_of_lt (ht.2.trans h)
    · have h : 0 < l := half_pos hs
      exact ne_of_gt (h.trans ht.1)
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let N := depthOrientationDiffeomorph σ hσ2
  let O := preferredTransitionCuffCoordinates E
  let P := N ∘ O
  let j : Circle × ℝ → SideBoundary (p := p) (hp := hp) := Subtype.val ∘ c ∘ N.symm
  let i := cuffInclusion 2
  let fixed : Set MarkedSurface := ⋃ k, range (positiveSatelliteBoundaryMarking.cuff k)
  have hi : IsOpenEmbedding i := isOpenEmbedding_cuffInclusion 2
  have hsub : DepthBand l u ⊆ (preferredTransitionCuffBuffer L : Set (Circle × ℝ)) :=
    fun _ hq ↦ abs_lt.mpr ⟨hll.trans_lt hq.1, hq.2.trans_le huu⟩
  have hO : IsOpenEmbedding (fun q : DepthBand l u ↦ O q.val) := by
    have hV : IsOpen (DepthBand l u) := isOpen_Ioo.preimage continuous_snd
    have he := hE.comp (IsOpenEmbedding.inclusion hsub (hV.preimage continuous_subtypeVal))
    have hrestrict : (fun q : DepthBand l u ↦ O q.val) = E ∘ inclusion hsub :=
      funext fun q ↦ preferredTransitionCuffCoordinates_val E (inclusion hsub q)
    exact hrestrict.symm ▸ he
  have hP : IsOpenEmbedding (fun q : DepthBand l u ↦ P q.val) :=
    N.toHomeomorph.isOpenEmbedding.comp hO
  have hcomparison : EqOn ((Q.homeomorph : MarkedSurface → SideBoundary) ∘ i) (j ∘ P)
      (DepthBand l u) := by
    intro q hq
    have he := preferredTransitionCuffCoordinates_val E ⟨q, hsub hq⟩
    change Q.homeomorph (i q) = (c (N.symm (N (O q)))).val
    rw [N.symm_apply_apply]
    exact (hEeq ⟨q, hsub hq⟩).symm.trans (congrArg (fun z : Circle × ℝ ↦ (c z).val) he.symm)
  have hj (y : Circle × ℝ) : IsLocalDiffeomorphAt cuffModel (𝓡 2) ∞ j y :=
    (N.symm.isLocalDiffeomorph y).comp
      (hg := (c.isLocalDiffeomorph (N.symm y)).comp (hg := isLocalDiffeomorph_subtype_val _))
  have hfix : Disjoint fixed (i '' DepthBand l u) := by
    refine disjoint_left.mpr ?_
    rintro y hy ⟨q, hq, rfl⟩
    obtain ⟨k, w, hw⟩ := mem_iUnion.mp hy
    exact positiveCuff_ne_cuffInclusion_of_nonzero_depth k w q (hside q.2 hq) hw
  obtain ⟨K, G, a', b', hla', ha', hb', hb'u, hGlevel, hGimage, hKG, hoff, hfixed,
      _, _, hlocal⟩ :=
    exists_marked_expanded_annulus_at_levels Q.homeomorph hi hla hab hbu hP hcomparison
      (fun y _ ↦ hj y) e₀ e₁
      (fun w ↦ (haLocal w).comp (hg := N.isLocalDiffeomorph (O (w, a))))
      (fun w ↦ (hbLocal w).comp (hg := N.isLocalDiffeomorph (O (w, b))))
      hea heb hdeg₀ hdeg₁ horder hfix
  have hF (k : Fin 3) (w : Circle) :
      K (positiveSatelliteBoundaryMarking.cuff k w) =
        Q.homeomorph (positiveSatelliteBoundaryMarking.cuff k w) :=
    hfixed (mem_iUnion_of_mem k (mem_range_self w))
  let J : PositiveSatelliteBoundaryComparison p hp (preferredSmoothCuff p hp) :=
    ⟨K, fun w ↦ (congrArg (fun y : SideBoundary ↦ physicalBar p hp y.val) (hF 0 w)).trans
        (Q.selfZero w),
      fun w ↦ (congrArg (fun y : SideBoundary ↦ physicalBar p hp y.val) (hF 1 w)).trans
        (Q.selfOne w),
      fun w ↦ (hF 2 w).trans (Q.external w)⟩
  let S := ClosedCylinderBand a' b'
  have hS : S ⊆ DepthBand l u := fun _ h ↦ ⟨hla'.trans_le h.1, h.2.trans_lt hb'u⟩
  have himage : J.homeomorph '' (i '' S) = Q.homeomorph '' (i '' S) := by
    calc
      J.homeomorph '' (i '' S) = ((K : MarkedSurface → SideBoundary) ∘ i) '' S :=
        image_image _ _ _
      _ = (j ∘ G) '' S := image_congr hKG
      _ = j '' (G '' S) := (image_image j G S).symm
      _ = j '' (P '' S) := congrArg (Set.image j) hGimage
      _ = (j ∘ P) '' S := image_image _ _ _
      _ = ((Q.homeomorph : MarkedSurface → SideBoundary) ∘ i) '' S :=
        (image_congr (hcomparison.mono hS)).symm
      _ = Q.homeomorph '' (i '' S) :=
        (image_image (Q.homeomorph : MarkedSurface → SideBoundary) i S).symm
  have hband (H : SideComparison (p := p) (hp := hp)) :
      preferredTransitionAnnularBand H a' b' = H '' (i '' S) := by
    rw [preferredTransitionAnnularBand, image_image]
    apply congrArg (Set.image (H ∘ i))
    ext q
    simp [S, ClosedCylinderBand]
  have hsame : if side then 0 < a' else b' < 0 := by
    cases side
    · exact hb'u.trans (div_neg_of_neg_of_pos (show b < 0 from hs) (by norm_num))
    · exact (half_pos hs).trans hla'
  have hoffClosed : EqOn J.homeomorph Q.homeomorph
      (Q.homeomorph ⁻¹' preferredTransitionAnnularBand Q.homeomorph a' b')ᶜ := by
    refine hoff.mono ?_
    rintro x hx ⟨q, hq, rfl⟩
    exact hx ⟨q, ⟨mem_univ _, Ioo_subset_Icc_self hq⟩, rfl⟩
  have htargetLocal : ∀ y ∈ preferredTransitionAnnularBand Q.homeomorph a' b',
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ J.homeomorph (J.homeomorph.symm y) := by
    intro y hy
    have hy' : y ∈ J.homeomorph '' (i '' S) :=
      ((hband Q.homeomorph).trans himage.symm) ▸ hy
    obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hy'
    have h := IsLocalDiffeomorphAt.of_comp_right (e := i) (f := K)
      (hlocal q hq).2 (cuffInclusion_local 2 q)
    have he : J.homeomorph.symm (J.homeomorph (i q)) = i q := J.homeomorph.symm_apply_apply _
    exact he.symm ▸ h
  refine ⟨⟨J, a', b', ha', hb', hsame, hoffClosed, htargetLocal⟩,
    hll.trans_lt hla', hb'u.trans_le huu, hoff, ?_, ?_, ?_⟩
  · exact (hband J.homeomorph).trans (himage.trans (hband Q.homeomorph).symm)
  · intro k w hy
    have hy' : Q.homeomorph (positiveSatelliteBoundaryMarking.cuff k w) ∈
        Q.homeomorph '' (i '' S) := (hband Q.homeomorph) ▸ hy
    obtain ⟨_, ⟨q, hq, rfl⟩, he⟩ := hy'
    exact positiveCuff_ne_cuffInclusion_of_nonzero_depth k w q (hside q.2 (hS hq))
      (Q.homeomorph.injective he).symm
  · intro w
    have haS : (w, a) ∈ S := ⟨ha'.le, (hab.trans hb').le⟩
    have hbS : (w, b) ∈ S := ⟨(ha'.trans hab).le, hb'.le⟩
    change K (i (w, a)) = Q.homeomorph (i (w, a)) ∧
      K (i (w, b)) = Q.homeomorph (i (w, b))
    exact ⟨(hKG haS).trans ((congrArg j (hGlevel w).1).trans (hcomparison (hS haS)).symm),
      (hKG hbS).trans ((congrArg j (hGlevel w).2).trans (hcomparison (hS hbS)).symm)⟩

set_option maxRecDepth 4096 in
/-- Given an open embedding for `Q` in common cylinder coordinates that fixes
the central circle, the preferred collar formula through half-width `η`,
agreement of the germs of `Q` and `T'` over the images of the outer levels
`±R`, and local smooth inverses for `T'` and the angular maps there, the two
signed annuli admit relative corrections with inner levels at depths `±r`,
where `0 < r < R`, `r < η`, and `r < rMax`. The expanded annuli lie in the
buffer, avoid the marked cuffs, and have the same closed images under `Q`
and the corrections. Each correction agrees with `Q` on both selected
levels and off its expanded open annulus
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_preferredTransition_actualAnnulusCorrectionAtSignedLevels_of_centerWidth
    (T T' : SideComparison (p := p) (hp := hp))
    {R L : ℝ} (hR : 0 < R) (hRL : R < L)
    {W Uo : Opens (SideBoundary (p := p) (hp := hp))}
    (c : (Circle × ℝ) ≃ₘ⟮cuffModel, 𝓡 2⟯ W)
    (K : ActualPreferredBicollarComparison p hp T R)
    (Q : PositiveSatelliteBoundaryComparison p hp (preferredSmoothCuff p hp))
    (E : preferredTransitionCuffBuffer L → Circle × ℝ)
    (hE : IsOpenEmbedding E)
    (hEeq : ∀ q : preferredTransitionCuffBuffer L,
      (c (E q)).val = Q.homeomorph (cuffInclusion 2 q.val))
    (hE₀ : ∀ (w : Circle) (h₀ : |(0 : ℝ)| < L), E ⟨(w, 0), h₀⟩ = (w, 0))
    {η : ℝ} (hη : 0 < η)
    (hext : ∀ (w : Circle) (t : ℝ), |t| ≤ η →
      Q.homeomorph (positiveSatelliteBoundaryMarking.cuffCollar 2 (w, t)) =
        (K.collar (w, -t)).val)
    (houter : ∀ q : Circle × ℝ, |q.2| = R → T' (cuffInclusion 2 q) ∈ Uo)
    (hgerm : ∀ y ∈ Uo, BoundaryComparisonGermEq Q.homeomorph T' y)
    (hLocal : ∀ q : Circle × ℝ, |q.2| = R →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ T' (cuffInclusion 2 q))
    (hang : ∀ (t : ℝ) (ht : |t| = R), IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞
      (fun w : Circle ↦ (E ⟨(w, t), ht.trans_lt hRL⟩).1))
    {rMax : ℝ} (hrMax : 0 < rMax) :
    ∃ r ∈ Ioo (0 : ℝ) R, r < rMax ∧ r < η ∧ ∀ side : Bool,
      let a := if side then r else -R
      let b := if side then R else -r
      ∃ J : PreferredPhysicalAnnulusCorrection Q a b side,
        -L < J.lower ∧ J.upper < L ∧
        EqOn J.comparison.homeomorph Q.homeomorph
          (cuffInclusion 2 '' DepthBand J.lower J.upper)ᶜ ∧
        preferredTransitionAnnularBand J.comparison.homeomorph J.lower J.upper =
          preferredTransitionAnnularBand Q.homeomorph J.lower J.upper ∧
        (∀ j w, Q.homeomorph (positiveSatelliteBoundaryMarking.cuff j w) ∉
          preferredTransitionAnnularBand Q.homeomorph J.lower J.upper) ∧
        ∀ w : Circle,
          J.comparison.homeomorph (cuffInclusion 2 (w, a)) =
            Q.homeomorph (cuffInclusion 2 (w, a)) ∧
          J.comparison.homeomorph (cuffInclusion 2 (w, b)) =
            Q.homeomorph (cuffInclusion 2 (w, b)) := by
  let O := preferredTransitionCuffCoordinates E
  have hL := hR.trans hRL
  obtain ⟨σ, r, A, hσ, hrAll, hrL, _, hrη, _, _, _, hsign, hinner⟩ :=
    exists_preferredTransition_actualInnerLevelGraphs_of_centerWidth
      c K Q E hη hext hEeq hE hE₀ hL (lt_min hR hrMax)
  have hr : r ∈ Ioo (0 : ℝ) R := ⟨hrAll.1, hrAll.2.trans_le (min_le_left _ _)⟩
  have hrMax' : r < rMax := hrAll.2.trans_le (min_le_right _ _)
  obtain ⟨eI, hdegI, hI, _⟩ :=
    hinner (-r) ⟨le_rfl, (neg_nonpos.mpr hr.1.le).trans hr.1.le⟩
  obtain ⟨eJ, hdegJ, hJ, _⟩ :=
    hinner r ⟨(neg_nonpos.mpr hr.1.le).trans hr.1.le, le_rfl⟩
  have hrneg : |-r| < L := by simpa only [abs_neg, abs_of_nonneg hr.1.le] using hrL
  have hrpos : |r| < L := by simpa only [abs_of_nonneg hr.1.le] using hrL
  have heI (w : Circle) : O (w, -r) = (eI w, σ * A (eI w, -r)) :=
    (preferredTransitionCuffCoordinates_val E ⟨(w, -r), hrneg⟩).trans (hI w hrneg).1
  have heJ (w : Circle) : O (w, r) = (eJ w, σ * A (eJ w, r)) :=
    (preferredTransitionCuffCoordinates_val E ⟨(w, r), hrpos⟩).trans (hJ w hrpos).1
  have hOuter := exists_preferredTransition_actualOuterLevelGraphs
    T' hR hRL c Q E hE hEeq hE₀ houter hgerm hLocal hang zero_lt_one
  obtain ⟨δ₀, e₀, D₀, C₀, hδ₀, hdeg₀, _, hD₀, hC₀, hshift₀, _, _, hloc₀, _, _⟩ :=
    hOuter (-R) (by simp [abs_of_nonneg hR.le])
  obtain ⟨δ₁, e₁, D₁, C₁, hδ₁, hdeg₁, _, hD₁, hC₁, hshift₁, _, _, hloc₁, _, _⟩ :=
    hOuter R (abs_of_nonneg hR.le)
  have he₀ (w : Circle) : O (w, -R) = (e₀ w, D₀ (e₀ w)) := by
    have h := hshift₀ (w, 0)
    simpa only [O, mul_zero, add_zero, hC₀] using h.symm
  have he₁ (w : Circle) : O (w, R) = (e₁ w, D₁ (e₁ w)) := by
    have h := hshift₁ (w, 0)
    simpa only [O, mul_zero, add_zero, hC₁] using h.symm
  have hlInner (w : Circle) {t : ℝ} (htL : |t| < L) (htη : |t| < η) :
      IsLocalDiffeomorphAt cuffModel cuffModel ∞ O (w, t) := by
    let q : preferredTransitionCuffBuffer L := ⟨(w, t), htL⟩
    have h := preferredTransition_commonCylinder_inner_local_of_centerWidth
      c K Q E hext hEeq hE q htη
    have he : O ∘ Subtype.val = E := funext (preferredTransitionCuffCoordinates_val E)
    exact IsLocalDiffeomorphAt.of_comp_right (e := Subtype.val) (f := O)
      (he.symm ▸ h) (isLocalDiffeomorph_subtype_val q)
  have hlOuter (t : ℝ) (C : Circle × ℝ → Circle × ℝ)
      (he : ∀ q, C q = O (q.1, t + (2 * R) * q.2))
      (h : ∀ w, IsLocalDiffeomorphAt cuffModel cuffModel ∞ C (w, 0)) (w : Circle) :
      IsLocalDiffeomorphAt cuffModel cuffModel ∞ O (w, t) := by
    let j := shiftOuterLevel t R hR
    have hj : j (w, 0) = (w, t) := Prod.ext rfl (by change t + 2 * R * 0 = t; simp)
    have hC : O ∘ j = C := funext fun q ↦ (he q).symm
    rw [← hj]
    exact IsLocalDiffeomorphAt.of_comp_right (e := j) (f := O)
      (hC.symm ▸ h w) (j.isLocalDiffeomorph (w, 0))
  have ho : IsOpenEmbedding (fun q : DepthBand (-L) L ↦ O q.val) := by
    have hs : DepthBand (-L) L ⊆ (preferredTransitionCuffBuffer L : Set (Circle × ℝ)) :=
      fun _ h ↦ abs_lt.mpr h
    have hout := hE.comp (IsOpenEmbedding.inclusion hs
      ((isOpen_Ioo.preimage continuous_snd).preimage continuous_subtypeVal))
    have he : (fun q : DepthBand (-L) L ↦ O q.val) = E ∘ inclusion hs :=
      funext fun q ↦ preferredTransitionCuffCoordinates_val E (inclusion hs q)
    exact he.symm ▸ hout
  have hz : |(0 : ℝ)| < L := by simpa using hL
  have hc₀ (w : Circle) : O (w, 0) = (w, 0) :=
    (preferredTransitionCuffCoordinates_val E ⟨(w, 0), hz⟩).trans (hE₀ w hz)
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have range_of_preferredLevelGraph {C : Circle × ℝ → Circle × ℝ}
      (e : CircleDiff) {t : ℝ} {A : Circle → ℝ} (h : ∀ w, C (w, t) = (e w, A (e w))) :
      range (fun w : Circle ↦ C (w, t)) = range (fun w : Circle ↦ (w, A w)) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, rfl⟩
      exact ⟨e w, (h w).symm⟩
    · rintro _ ⟨z, rfl⟩
      obtain ⟨w, rfl⟩ := e.surjective z
      exact ⟨w, h w⟩
  have hOrder := cylinder_nestedLevelGraphs_order ho hc₀ (neg_lt_neg hRL) (neg_lt_neg hr.2)
    (I := fun w ↦ σ * A (w, -r)) (J := fun w ↦ σ * A (w, r))
    (neg_lt_zero.mpr hr.1) hr.1 hr.2 hRL hD₀.continuous hD₁.continuous
    (range_of_preferredLevelGraph e₀ he₀) (range_of_preferredLevelGraph eI heI)
    (range_of_preferredLevelGraph eJ heJ) (range_of_preferredLevelGraph e₁ he₁) hσ
    ⟨1, by rw [← mul_assoc, hσ2, one_mul]; exact (hsign 1).2⟩
  have hord₀ : σ * (O (e₀.symm 1, -R)).2 < σ * (O (eI.symm 1, -r)).2 := by
    rw [he₀, heI, e₀.apply_symm_apply, eI.apply_symm_apply]
    exact (hOrder 1).1
  have hord₁ : σ * (O (eJ.symm 1, r)).2 < σ * (O (e₁.symm 1, R)).2 := by
    rw [heJ, he₁, eJ.apply_symm_apply, e₁.apply_symm_apply]
    exact (hOrder 1).2.2.2
  refine ⟨r, hr, hrMax', hrη, fun side ↦ ?_⟩
  cases side
  · exact exists_preferredPhysicalAnnulusCorrection_of_order (neg_lt_neg hRL)
      (neg_lt_neg hr.2) ((neg_lt_zero.mpr hr.1).trans hL) false (neg_lt_zero.mpr hr.1)
      c Q E hE hEeq e₀ eI
      (hlOuter (-R) C₀ hshift₀ (fun w ↦ (hloc₀ (w, 0) (by simpa using hδ₀.1.le)).2.1))
      (fun w ↦ hlInner w hrneg (by simpa only [abs_neg, abs_of_nonneg hr.1.le] using hrη))
      (fun w ↦ congrArg Prod.fst (he₀ w)) (fun w ↦ congrArg Prod.fst (heI w))
      hdeg₀ hdegI hσ ⟨1, hord₀⟩
  · exact exists_preferredPhysicalAnnulusCorrection_of_order
      ((neg_lt_zero.mpr hL).trans hr.1) hr.2 hRL true hr.1 c Q E hE hEeq eJ e₁
      (fun w ↦ hlInner w hrpos (by simpa only [abs_of_nonneg hr.1.le] using hrη))
      (hlOuter R C₁ hshift₁ (fun w ↦ (hloc₁ (w, 0) (by simpa using hδ₁.1.le)).2.1))
      (fun w ↦ congrArg Prod.fst (heJ w)) (fun w ↦ congrArg Prod.fst (he₁ w))
      hdegJ hdeg₁ hσ ⟨1, hord₁⟩

end ExoticS4.KnotBar.Satellite
