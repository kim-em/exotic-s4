import ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualAnnulusCorrection
import ExoticS4.Paper.Manifold.SatelliteTwoClosedSupportedCorrections

/-!
# Assembly of the two preferred transition annuli

Given relative replacements on the two signed annuli, the assembled comparison
has the replacement germs on the enlarged closed annuli and the original germ
off their union (X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open TauCeti Set Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite StandardMarking BarAtlas CornerRounding CutPants DrilledTube

variable {p : ℕ} {hp : Odd p}

/-- The compact bar atlas used in the preferred boundary comparison
(X, §2.4, lines 857–860). -/
local instance preferredAssemblyCharts : ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) :=
  barChartedSpace p hp

/-- The smooth structure of the compact bar (X, §2.4, lines 857–860). -/
local instance preferredAssemblyManifold : IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) :=
  barIsManifold p hp

/-- The induced boundary smooth structure (X, §2.4, lines 857–860). -/
local instance preferredAssemblyBoundaryManifold :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev PreferredAssemblyBoundary := ↥((𝓡∂ 3).boundary (Bar p hp))

/-- Given a preferred boundary comparison, each point on a physical cuff
is the image of a marked cuff parameter
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
private theorem exists_marked_phase_of_physical_cuff
    (Q : PositiveSatelliteBoundaryComparison p hp (preferredSmoothCuff p hp))
    (j : Fin 3) (w : Circle) :
    ∃ (i : Fin 3) (v : Circle),
      physicalBar p hp (Q.homeomorph (positiveSatelliteBoundaryMarking.cuff i v)).val =
        (threeCuffs p hp longitudeWinding 1 j w).val := by
  fin_cases j
  · exact ⟨1, w, Q.selfOne w⟩
  · exact ⟨0, w, Q.selfZero w⟩
  · let D := preferredSmoothCuff p hp
    let z := roundedCuffHomeomorph p hp longitudeWinding w
    have hz : z.val ∈ smoothCuffSet p hp longitudeWinding := z.property
    have he := roundedCuffHomeomorph_physical p hp longitudeWinding w
    have hz' : z.val ∈ Set.range D.toContinuousMap :=
      (Set.ext_iff.mp D.range_toContinuousMap z.val).2 hz
    obtain ⟨v, hva⟩ := hz'
    refine ⟨2, v⁻¹, ?_⟩
    rw [Q.external, inv_inv, hva]
    exact he

/-- Given a point at nonzero depth in the exterior cuff cylinder, that point
avoids the three marked cuffs (X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
private theorem positiveCuff_ne_cuffInclusion_of_nonzero_depth
    (j : Fin 3) (w : Circle) (q : Circle × ℝ) (hq : q.2 ≠ 0) :
    positiveSatelliteBoundaryMarking.cuff j w ≠ cuffInclusion 2 q := by
  obtain ⟨k, z, he⟩ : ∃ (k : Fin 3) (z : Circle),
      positiveSatelliteBoundaryMarking.cuff j w = markedCuff k z := by
    fin_cases j
    · exact ⟨1, w⁻¹, rfl⟩
    · exact ⟨0, w⁻¹, rfl⟩
    · exact ⟨2, w⁻¹, rfl⟩
  intro hh
  have h := he.symm.trans hh
  have hk : k = 2 := congrArg Sigma.fst (OpenGlue.inl_injective h)
  subst k
  exact hq (congrArg Prod.snd ((isOpenEmbedding_cuffInclusion 2).injective h)).symm

/-- Given two preferred transition annulus corrections, there is a comparison
with their germs on the enlarged closed annuli and the original germ off their
union. It preserves all three marked cuff maps and agrees pointwise with the
original comparison off the preimage of that union. Its nonsmooth locus is
the original nonsmooth locus minus that union, so coverage by the original
signed annuli suffices for a local diffeomorphism everywhere
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_actualPreferredAnnuli_exactAssembly
    (Q : PositiveSatelliteBoundaryComparison p hp (preferredSmoothCuff p hp))
    {r R : ℝ}
    (J₀ : PreferredPhysicalAnnulusCorrection Q (-R) (-r) false)
    (J₁ : PreferredPhysicalAnnulusCorrection Q r R true) :
    let B₀ := preferredTransitionAnnularBand Q.homeomorph J₀.lower J₀.upper
    let B₁ := preferredTransitionAnnularBand Q.homeomorph J₁.lower J₁.upper
    let U := B₀ ∪ B₁
    let V := preferredTransitionAnnularBand Q.homeomorph (-R) (-r) ∪
      preferredTransitionAnnularBand Q.homeomorph r R
    ∃ H : PositiveSatelliteBoundaryComparison p hp (preferredSmoothCuff p hp),
      V ⊆ U ∧
      (∀ j w, H.homeomorph (positiveSatelliteBoundaryMarking.cuff j w) =
        Q.homeomorph (positiveSatelliteBoundaryMarking.cuff j w)) ∧
      (∀ y ∈ B₀, BoundaryComparisonGermEq H.homeomorph J₀.comparison.homeomorph y) ∧
      (∀ y ∈ B₁, BoundaryComparisonGermEq H.homeomorph J₁.comparison.homeomorph y) ∧
      EqOn H.homeomorph Q.homeomorph (Q.homeomorph ⁻¹' U)ᶜ ∧
      (∀ y ∉ U, BoundaryComparisonGermEq H.homeomorph Q.homeomorph y) ∧
      positiveBoundaryNonsmoothLocus p hp H.homeomorph =
        positiveBoundaryNonsmoothLocus p hp Q.homeomorph \ U ∧
      (positiveBoundaryNonsmoothLocus p hp Q.homeomorph ⊆ V →
        IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ H.homeomorph) := by
  dsimp only
  let B₀ := preferredTransitionAnnularBand Q.homeomorph J₀.lower J₀.upper
  let B₁ := preferredTransitionAnnularBand Q.homeomorph J₁.lower J₁.upper
  let B (b : Bool) := if b then B₁ else B₀
  let C (b : Bool) := if b then J₁.comparison.homeomorph else J₀.comparison.homeomorph
  have hB (b : Bool) : IsClosed (B b) := by
    cases b
    · exact (isCompact_preferredTransitionAnnularBand _ _ _).isClosed
    · exact (isCompact_preferredTransitionAnnularBand _ _ _).isClosed
  have hdisj : Disjoint (B false) (B true) := by
    refine disjoint_left.mpr ?_
    rintro y ⟨v, hv, rfl⟩ ⟨w, hw, he⟩
    have h : w = v := (isOpenEmbedding_cuffInclusion 2).injective (Q.homeomorph.injective he)
    subst w
    have h₀ : J₀.upper < 0 := J₀.same_side
    have h₁ : 0 < J₁.lower := J₁.same_side
    exact (h₁.trans_le hw.2.1).not_gt (hv.2.2.trans_lt h₀)
  have hcuff (b : Bool) (i : Fin 3) (v : Circle) :
      Q.homeomorph (positiveSatelliteBoundaryMarking.cuff i v) ∉ B b := by
    cases b
    · rintro ⟨q, hq, he⟩
      have hq₀ : q.2 < 0 := hq.2.2.trans_lt J₀.same_side
      exact positiveCuff_ne_cuffInclusion_of_nonzero_depth i v q hq₀.ne
        (Q.homeomorph.injective he).symm
    · rintro ⟨q, hq, he⟩
      have hq₀ : 0 < q.2 := (show 0 < J₁.lower from J₁.same_side).trans_le hq.2.1
      exact positiveCuff_ne_cuffInclusion_of_nonzero_depth i v q hq₀.ne'
        (Q.homeomorph.injective he).symm
  have hav (y : PreferredAssemblyBoundary (p := p) (hp := hp))
      (hy : y ∈ B false ∪ B true) (j : Fin 3) (w : Circle) :
      physicalBar p hp y.val ≠ (threeCuffs p hp longitudeWinding 1 j w).val := by
    intro hyc
    obtain ⟨i, v, hiv⟩ := exists_marked_phase_of_physical_cuff Q j w
    have he : y = Q.homeomorph (positiveSatelliteBoundaryMarking.cuff i v) :=
      Subtype.ext ((physicalBar p hp).injective (hyc.trans hiv.symm))
    rw [he] at hy
    exact hy.elim (hcuff false i v) (hcuff true i v)
  have hfix (b : Bool) : EqOn (C b) Q.homeomorph (Q.homeomorph ⁻¹' B b)ᶜ := by
    cases b
    · exact J₀.eqOn_off_closed_target
    · exact J₁.eqOn_off_closed_target
  have hloc (b : Bool) (y) (hy : y ∈ B b) :
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (C b) ((C b).symm y) := by
    cases b
    · exact J₀.target_local y hy
    · exact J₁.target_local y hy
  have hcover : preferredTransitionAnnularBand Q.homeomorph (-R) (-r) ∪
      preferredTransitionAnnularBand Q.homeomorph r R ⊆ B false ∪ B true := by
    refine union_subset (Subset.trans ?_ subset_union_left) (Subset.trans ?_ subset_union_right)
    · rintro y ⟨q, hq, rfl⟩
      exact ⟨q, ⟨hq.1, J₀.lower_expanded.le.trans hq.2.1, hq.2.2.trans J₀.upper_expanded.le⟩, rfl⟩
    · rintro y ⟨q, hq, rfl⟩
      exact ⟨q, ⟨hq.1, J₁.lower_expanded.le.trans hq.2.1, hq.2.2.trans J₁.upper_expanded.le⟩, rfl⟩
  obtain ⟨H, hm, _, hg, hoff, hgoff, hres, hsmooth⟩ :=
    exists_twoClosedSupportedCorrections hB hdisj Q C hav hfix hloc
  exact ⟨H, hcover, hm, hg false, hg true, hoff, hgoff, hres,
    fun h ↦ hsmooth (h.trans hcover)⟩

end ExoticS4.KnotBar.Satellite
