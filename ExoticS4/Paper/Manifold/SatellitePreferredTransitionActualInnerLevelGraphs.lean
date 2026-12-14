import ExoticS4.Paper.Manifold.SatellitePreferredTransitionSmoothInnerLevels
import ExoticS4.Paper.Manifold.SatelliteCentralCylinderInnerLevelGraphs

/-!
# Exact inner level graphs in the common preferred cylinder

On a sufficiently short strip the same preferred comparison has degree-one
angular maps on its physical inner levels. Their signed graph depths strictly
increase through the exact preferred zero section (X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open TauCeti Set Topology TopologicalSpace Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite StandardMarking BarAtlas CornerRounding CutPants DrilledTube

variable {p : ℕ} {hp : Odd p}

/-- The compact bar atlas of the two-strand exterior (X, §2.4, lines 857–860). -/
local instance preferredInnerGraphBarCharts :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

local instance preferredInnerGraphBarManifold : IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) :=
  barIsManifold p hp

local instance preferredInnerGraphBoundaryManifold :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev InnerGraphBoundary := ↥((𝓡∂ 3).boundary (Bar p hp))

set_option maxRecDepth 4096 in
/-- Given a common cylinder diffeomorphism `c`, a preferred bicollar comparison `K`, a
boundary comparison `Q` satisfying the preferred collar formula in the positive marking
on `|t| ≤ η` for `η > 0`, and an open embedding `E` representing `Q` on the cuff buffer
of positive half-width `L` and fixing the zero section, there is a positive half-width
`r` smaller than `η`, `L`, `K.radius`, and any prescribed positive bound.
Each inner level in `[-r, r]` is a graph with a degree-one angular diffeomorphism.
A single sign `σ` makes the graph depth `A` strictly increasing through zero, and each graph
parametrization agrees pointwise with `Q` and with `K.collar (w⁻¹, t)` in the original cuff
coordinates. The bound `r < η` allows the same `E` to be used with
`preferredTransition_commonCylinder_inner_local_of_centerWidth` at both endpoint levels
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_preferredTransition_actualInnerLevelGraphs_of_centerWidth
    {T : MarkedSurface ≃ₜ InnerGraphBoundary (p := p) (hp := hp)} {R L : ℝ}
    {W : Opens (InnerGraphBoundary (p := p) (hp := hp))}
    (c : (Circle × ℝ) ≃ₘ⟮cuffModel, 𝓡 2⟯ W)
    (K : ActualPreferredBicollarComparison p hp T R)
    (Q : PositiveSatelliteBoundaryComparison p hp (preferredSmoothCuff p hp))
    (E : preferredTransitionCuffBuffer L → Circle × ℝ)
    {η : ℝ} (hη : 0 < η)
    (hext : ∀ (w : Circle) (t : ℝ), |t| ≤ η →
      Q.homeomorph (positiveSatelliteBoundaryMarking.cuffCollar 2 (w, t)) =
        (K.collar (w, -t)).val)
    (hEeq : ∀ q : preferredTransitionCuffBuffer L,
      (c (E q)).val = Q.homeomorph (cuffInclusion 2 q.val))
    (hE : IsOpenEmbedding E)
    (hE₀ : ∀ (w : Circle) (h₀ : |(0 : ℝ)| < L), E ⟨(w, 0), h₀⟩ = (w, 0))
    (hL : 0 < L) {a : ℝ} (ha : 0 < a) :
    ∃ (σ r : ℝ) (A : Circle × ℝ → ℝ),
      (σ = 1 ∨ σ = -1) ∧ r ∈ Ioo (0 : ℝ) a ∧ r < L ∧ r < K.radius ∧ r < η ∧
      ContMDiffOn cuffModel 𝓘(ℝ) ∞ A (Prod.snd ⁻¹' Icc (-r) r) ∧
      (∀ w, A (w, 0) = 0) ∧
      (∀ w : Circle, StrictMonoOn (fun t ↦ A (w, t)) (Icc (-r) r)) ∧
      (∀ w : Circle, A (w, -r) < 0 ∧ 0 < A (w, r)) ∧
      ∀ t ∈ Icc (-r) r, ∃ e : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle,
        e.toHomeomorph.toContinuousMap.circleDegree = 1 ∧
        (∀ (w : Circle) (htL : |t| < L),
          E ⟨(w, t), htL⟩ = (e w, σ * A (e w, t)) ∧
          (c (e w, σ * A (e w, t))).val = Q.homeomorph (cuffInclusion 2 (w, t)) ∧
          (c (e w, σ * A (e w, t))).val = (K.collar (w⁻¹, t)).val) ∧
        range (fun w : Circle ↦ Q.homeomorph (cuffInclusion 2 (w, t))) =
          range (fun z : Circle ↦ (c (z, σ * A (z, t))).val) := by
  obtain ⟨δ, hδ, hδL, hδK, hδa, hδη, hInner⟩ :=
    exists_preferredTransition_commonCylinder_smoothInnerBand_of_centerWidth
      c K Q E hext hEeq hE hL hη ha
  let U := preferredTransitionCuffBuffer L
  let C := preferredTransitionCuffCoordinates E
  have hCE (q : U) : C q.val = E q := preferredTransitionCuffCoordinates_val E q
  let V : Set (Circle × ℝ) := Prod.snd ⁻¹' Ioo (-δ) δ
  have hVU : V ⊆ (U : Set (Circle × ℝ)) :=
    fun _ hq ↦ (abs_lt.mpr hq).trans hδL
  have hV : IsOpen V := isOpen_Ioo.preimage continuous_snd
  have hVe : IsOpenEmbedding (fun q : V ↦ C q.val) := by
    have he := hE.comp (IsOpenEmbedding.inclusion hVU (hV.preimage continuous_subtypeVal))
    have hcomp : (fun q : V ↦ C q.val) = E ∘ inclusion hVU :=
      funext fun q ↦ hCE (inclusion hVU q)
    exact hcomp.symm ▸ he
  have h₀L : |(0 : ℝ)| < L := by simpa using hL
  have hc₀ (w : Circle) : C (w, 0) = (w, 0) :=
    (hCE ⟨(w, 0), h₀L⟩).trans (hE₀ w h₀L)
  have hcLocal (w : Circle) : IsLocalDiffeomorphAt cuffModel cuffModel ∞ C (w, 0) := by
    let q : U := ⟨(w, 0), h₀L⟩
    have hq : |q.val.2| ≤ δ := by simpa [q] using hδ.le
    have he : (C ∘ (Subtype.val : U → Circle × ℝ)) = E := funext hCE
    have hlocal : IsLocalDiffeomorphAt cuffModel cuffModel ∞
        (C ∘ (Subtype.val : U → Circle × ℝ)) q := he.symm ▸ (hInner q hq).2
    exact IsLocalDiffeomorphAt.of_comp_right (e := Subtype.val) (f := C)
      hlocal (isLocalDiffeomorph_subtype_val q)
  obtain ⟨σ, s, A, hσ, hs, hA, hA₀, hg, hm⟩ :=
    SignedDepth.exists_centralCylinder_innerLevel_graphs hδ hVe hc₀ hcLocal
  let r := s / 2
  have hr : 0 < r := half_pos hs.1
  have hrs : r < s := half_lt_self hs.1
  have hrδ : r < δ := hrs.trans hs.2
  have hrL := hrδ.trans hδL
  have hI : Icc (-r) r ⊆ Ioo (-s) s :=
    fun _ ht ↦ ⟨(neg_lt_neg hrs).trans_le ht.1, ht.2.trans_lt hrs⟩
  have hlvl (t : ℝ) (ht : t ∈ Icc (-r) r) : |t| ≤ r := abs_le.mpr ht
  have hmono (w : Circle) := (hm w).mono hI
  refine ⟨σ, r, A, hσ, ⟨hr, hrδ.trans hδa⟩, hrL, hrδ.trans hδK, hrδ.trans hδη,
    hA.mono (preimage_mono hI), hA₀, hmono, ?_, ?_⟩
  · intro w
    have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr.le, hr.le⟩
    have hneg : -r ∈ Icc (-r) r := ⟨le_rfl, (neg_nonpos.mpr hr.le).trans hr.le⟩
    have hpos : r ∈ Icc (-r) r := ⟨hneg.2, le_rfl⟩
    exact ⟨(hmono w hneg h0 (neg_lt_zero.mpr hr)).trans_le (hA₀ w).le,
      (hA₀ w).ge.trans_lt (hmono w h0 hpos hr)⟩
  · intro t ht
    obtain ⟨e, hdeg, hge⟩ := hg t (hI ht)
    have hgraphEq (w : Circle) (htL : |t| < L) :
        E ⟨(w, t), htL⟩ = (e w, σ * A (e w, t)) ∧
        (c (e w, σ * A (e w, t))).val = Q.homeomorph (cuffInclusion 2 (w, t)) ∧
        (c (e w, σ * A (e w, t))).val = (K.collar (w⁻¹, t)).val := by
      let q : U := ⟨(w, t), htL⟩
      have hEc : E q = (e w, σ * A (e w, t)) := (hCE q).symm.trans (hge w)
      have hphys : (c (e w, σ * A (e w, t))).val = (c (E q)).val :=
        congrArg (fun z : Circle × ℝ ↦ (c z).val) hEc.symm
      exact ⟨hEc, hphys.trans (hEeq q),
        hphys.trans (hInner q ((hlvl t ht).trans hrδ.le)).1⟩
    refine ⟨e, hdeg, hgraphEq, ?_⟩
    have htL := (hlvl t ht).trans_lt hrL
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, rfl⟩
      exact ⟨e w, (hgraphEq w htL).2.1⟩
    · rintro _ ⟨z, rfl⟩
      obtain ⟨w, rfl⟩ := e.surjective z
      exact ⟨w, (hgraphEq w htL).2.1.symm⟩

end ExoticS4.KnotBar.Satellite
