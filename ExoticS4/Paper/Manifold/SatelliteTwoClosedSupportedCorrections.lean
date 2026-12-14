import ExoticS4.Paper.Manifold.SatelliteDisjointSupportedPositiveBoundaryComparison
import ExoticS4.Paper.Manifold.SatellitePositiveBoundaryNonsmoothLocus
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionAnnularSide
import ExoticS4.Paper.Manifold.SatelliteThreeCollarTargets

/-!
# Assembly of corrections on two disjoint closed supports

Two boundary comparisons supported on disjoint closed subsets of the intrinsic
boundary combine relative to one marked comparison. The replacement germs
persist on their supports, and the original germ persists off their union
(X, lines 652–656 and 864–883).
-/

open TauCeti Set Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite StandardMarking BarAtlas CornerRounding CutPants DrilledTube

variable {p : ℕ} {hp : Odd p}

/-- The compact bar atlas used in the closed-support assembly (X, lines 861–867). -/
local instance closedSupportsBarCharts :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

local instance closedSupportsBarManifold : IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) :=
  barIsManifold p hp

local instance closedSupportsBoundaryManifold :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev AnnularBoundary := ↥((𝓡∂ 3).boundary (Bar p hp))
private abbrev AnnularComparison := MarkedSurface ≃ₜ AnnularBoundary (p := p) (hp := hp)

/-- Physical avoidance of all three cuffs implies avoidance of the literal
cuff maps of the positive boundary comparison (X, lines 652–656 and 864–883). -/
private theorem literalCuff_avoids_of_physical
    (Q : PositiveSatelliteBoundaryComparison p hp (preferredSmoothCuff p hp))
    {F : Set AnnularBoundary} (hF : ∀ y ∈ F, ∀ (j : Fin 3) (w : Circle),
      physicalBar p hp y.val ≠ (threeCuffs p hp longitudeWinding 1 j w).val)
    (j : Fin 3) (w : Circle) : Q.homeomorph (positiveSatelliteBoundaryMarking.cuff j w) ∉ F := by
  intro hy
  fin_cases j
  · exact hF _ hy 1 w (Q.selfZero w)
  · exact hF _ hy 0 w (Q.selfOne w)
  · have hc : Q.homeomorph (positiveSatelliteBoundaryMarking.cuff 2 w) ∈
        smoothCuffSet p hp longitudeWinding := by
      rw [Q.external, ← (preferredSmoothCuff p hp).range_toContinuousMap]
      exact mem_range_self _
    obtain ⟨z, hz⟩ := hc
    exact hF _ hy 2 z hz.symm

set_option maxRecDepth 4096 in
/-- Given a positive satellite boundary comparison `Q`, two disjoint closed subsets `B false` and
`B true` of the intrinsic boundary avoiding all three physical cuff circles, and two replacement
homeomorphisms `C b` agreeing with `Q.homeomorph` outside `Q.homeomorph ⁻¹' B b` and locally
diffeomorphic at `(C b).symm y` for every `y ∈ B b`, there exists a positive satellite boundary
comparison `J` with the same three cuff maps. The assembled map has each replacement germ
throughout `B b` and the original germ off `B false ∪ B true`, and its nonsmooth locus is
`positiveBoundaryNonsmoothLocus p hp Q.homeomorph \ (B false ∪ B true)`
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_twoClosedSupportedCorrections
    {B : Bool → Set AnnularBoundary} (hB : ∀ b, IsClosed (B b))
    (hdisj : Disjoint (B false) (B true))
    (Q : PositiveSatelliteBoundaryComparison p hp (preferredSmoothCuff p hp))
    (C : Bool → AnnularComparison (p := p) (hp := hp))
    (havoid : ∀ y ∈ B false ∪ B true, ∀ (j : Fin 3) (w : Circle),
      physicalBar p hp y.val ≠ (threeCuffs p hp longitudeWinding 1 j w).val)
    (hfix : ∀ b, EqOn (C b) Q.homeomorph
      (Q.homeomorph ⁻¹' B b)ᶜ)
    (hloc : ∀ b y, y ∈ B b →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (C b) ((C b).symm y)) :
    ∃ J : PositiveSatelliteBoundaryComparison p hp (preferredSmoothCuff p hp),
      let U := B false ∪ B true
      (∀ j w, J.homeomorph (positiveSatelliteBoundaryMarking.cuff j w) =
        Q.homeomorph (positiveSatelliteBoundaryMarking.cuff j w)) ∧
      (∀ b, EqOn J.homeomorph (C b) (Q.homeomorph ⁻¹' B b)) ∧
      (∀ b y, y ∈ B b →
        BoundaryComparisonGermEq J.homeomorph (C b) y) ∧
      EqOn J.homeomorph Q.homeomorph (Q.homeomorph ⁻¹' U)ᶜ ∧
      (∀ y ∉ U, BoundaryComparisonGermEq J.homeomorph Q.homeomorph y) ∧
      positiveBoundaryNonsmoothLocus p hp J.homeomorph =
        positiveBoundaryNonsmoothLocus p hp Q.homeomorph \ U ∧
      (positiveBoundaryNonsmoothLocus p hp Q.homeomorph ⊆ U →
        IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ J.homeomorph) := by
  let U := B false ∪ B true
  let S (b : Bool) : Set MarkedSurface := Q.homeomorph ⁻¹' B b
  have hsub (b : Bool) : B b ⊆ U := by
    cases b
    · exact subset_union_left
    · exact subset_union_right
  have hU : IsClosed U := (hB false).union (hB true)
  have hsep (b : Bool) : Disjoint (B b) (B (!b)) := by
    cases b
    · exact hdisj
    · exact hdisj.symm
  have hSdisj : Pairwise fun i j ↦ Disjoint (S i) (S j) := by
    intro i j hij
    have hj : j = !i := by cases i <;> cases j <;> simp_all
    rw [hj]
    exact (hsep i).preimage Q.homeomorph
  let e (b : Bool) : MarkedSurface ≃ₜ MarkedSurface := (C b).trans Q.homeomorph.symm
  have he (b : Bool) : (e b).trans Q.homeomorph = C b := by
    apply Homeomorph.ext
    intro x
    exact Q.homeomorph.apply_symm_apply ((C b) x)
  have hefix (b : Bool) : EqOn (e b) id (S b)ᶜ := by
    intro x hx
    change Q.homeomorph.symm ((C b) x) = x
    rw [hfix b hx]
    exact Q.homeomorph.symm_apply_apply x
  have hmark (j : Fin 3) (w : Circle) :
      Q.homeomorph (positiveSatelliteBoundaryMarking.cuff j w) ∉ U :=
    literalCuff_avoids_of_physical Q havoid j w
  obtain ⟨J, hpatch, hoff⟩ := exists_disjointSupportedPositiveBoundaryComparison Q e hSdisj
    (fun _ ↦ Subset.rfl) hefix (fun b j w ↦ hefix b (fun h ↦ hmark j w (hsub b h)))
  have hOn (b : Bool) : EqOn J.homeomorph (C b) (S b) := by
    intro x hx
    exact (hpatch b hx).trans (congrArg (fun f : AnnularComparison ↦ f x) (he b))
  have hJoff : EqOn J.homeomorph Q.homeomorph (Q.homeomorph ⁻¹' U)ᶜ := by
    intro x hx
    exact hoff (fun h ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact hx (hsub i hi))
  have hJagree (b : Bool) : EqOn J.homeomorph (C b) (S (!b))ᶜ := by
    intro x hx
    by_cases h : x ∈ S b
    · exact hOn b h
    · have hnot : x ∈ (Q.homeomorph ⁻¹' U)ᶜ := by
        intro hu
        cases b
        · exact hu.elim h hx
        · exact hu.elim hx h
      exact (hJoff hnot).trans (hfix b h).symm
  have hg (b : Bool) (y : AnnularBoundary) (hy : y ∈ B b) :
      BoundaryComparisonGermEq J.homeomorph (C b) y := by
    refine comparisonGermEq_of_agreement_on_open _ _
      ((hB (!b)).isOpen_compl.preimage Q.homeomorph.continuous) (hJagree b) ?_
    intro hx
    have hnot : (C b).symm y ∉ S b :=
      fun h ↦ disjoint_left.mp (hsep b) h hx
    have hQy : Q.homeomorph ((C b).symm y) = y :=
      (hfix b hnot).symm.trans ((C b).apply_symm_apply y)
    exact disjoint_left.mp (hsep b) hy (hQy ▸ hx)
  have hgoff (y : AnnularBoundary) (hy : y ∉ U) :
      BoundaryComparisonGermEq J.homeomorph Q.homeomorph y := by
    refine comparisonGermEq_of_agreement_on_open _ _
      (hU.isOpen_compl.preimage Q.homeomorph.continuous) hJoff ?_
    change Q.homeomorph (Q.homeomorph.symm y) ∉ U
    rwa [Q.homeomorph.apply_symm_apply]
  have hfailure : positiveBoundaryNonsmoothLocus p hp J.homeomorph =
      positiveBoundaryNonsmoothLocus p hp Q.homeomorph \ U := by
    ext y
    change (¬ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ J.homeomorph (J.homeomorph.symm y)) ↔
      (¬ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ Q.homeomorph (Q.homeomorph.symm y)) ∧ y ∉ U
    by_cases hy : y ∈ U
    · have hJ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ J.homeomorph (J.homeomorph.symm y) := by
        rcases hy with hy | hy
        · exact (hg false y hy).isLocalDiffeomorphAt_iff.mpr (hloc false y hy)
        · exact (hg true y hy).isLocalDiffeomorphAt_iff.mpr (hloc true y hy)
      exact ⟨fun h ↦ (h hJ).elim, fun h ↦ (h.2 hy).elim⟩
    · have h := (hgoff y hy).isLocalDiffeomorphAt_iff
      exact ⟨fun hJ ↦ ⟨fun hQ ↦ hJ (h.mpr hQ), hy⟩, fun hQ hJ ↦ hQ.1 (h.mp hJ)⟩
  refine ⟨J, fun j w ↦ hJoff (hmark j w), hOn, hg, hJoff, hgoff, hfailure, ?_⟩
  intro hcover x
  by_contra hn
  have hy : J.homeomorph x ∈ positiveBoundaryNonsmoothLocus p hp J.homeomorph := by
    change ¬ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ J.homeomorph
      (J.homeomorph.symm (J.homeomorph x))
    simpa only [J.homeomorph.symm_apply_apply] using hn
  rw [hfailure] at hy
  exact hy.2 (hcover hy.1)

end ExoticS4.KnotBar.Satellite
