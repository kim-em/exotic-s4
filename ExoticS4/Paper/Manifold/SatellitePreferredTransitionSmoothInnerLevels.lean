import ExoticS4.Paper.Manifold.SatelliteActualPreferredBicollarComparison
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionCuffBuffer

/-!
# Smooth inner levels in the common preferred transition cylinder

On the exterior cuff of the marked handle bar (X, §2.2, lines 652–656, and
§2.4, lines 864–883), agreement with the preferred collar on a given central
band implies smooth local inverses for the common cylinder coordinates.
The exact formula `K.collar (w⁻¹, t)` in the original coordinates `(w, t)`
holds on a smaller closed band of uniform positive half-width.
-/

open TauCeti Set Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite StandardMarking BarAtlas CornerRounding CutPants DrilledTube

variable {p : ℕ} {hp : Odd p}

/-- The compact bar atlas of the two-strand exterior (X, §2.4, lines 857–860). -/
local instance commonInnerLevelBarCharts :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

local instance commonInnerLevelBarManifold : IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) :=
  barIsManifold p hp

local instance commonInnerLevelBoundaryManifold :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev InnerLevelBoundary := ↥((𝓡∂ 3).boundary (Bar p hp))

open private reflection from ExoticS4.Paper.Manifold.SatelliteSmoothCuffParam

variable {T : MarkedSurface ≃ₜ InnerLevelBoundary (p := p) (hp := hp)} {R L : ℝ}
  {W : TopologicalSpace.Opens (InnerLevelBoundary (p := p) (hp := hp))}
  (c : (Circle × ℝ) ≃ₘ⟮cuffModel, 𝓡 2⟯ W)
  (K : ActualPreferredBicollarComparison p hp T R)
  (Q : PositiveSatelliteBoundaryComparison p hp (preferredSmoothCuff p hp))
  (E : preferredTransitionCuffBuffer L → Circle × ℝ)

variable {η : ℝ}
  (hext : ∀ (w : Circle) (t : ℝ), |t| ≤ η →
    Q.homeomorph (positiveSatelliteBoundaryMarking.cuffCollar 2 (w, t)) =
      (K.collar (w, -t)).val)
  (hEeq : ∀ q : preferredTransitionCuffBuffer L,
    (c (E q)).val = Q.homeomorph (cuffInclusion 2 q.val))

include hext hEeq

private theorem preferredTransition_commonCylinder_inner_apply_of_centerWidth
    (q : preferredTransitionCuffBuffer L) (hq : |q.val.2| ≤ η) :
    (c (E q)).val = (K.collar (q.val.1⁻¹, q.val.2)).val := by
  have he := hext q.val.1⁻¹ (-q.val.2) (by rwa [abs_neg])
  change Q.homeomorph (cuffInclusion 2 ((q.val.1⁻¹)⁻¹, -(-q.val.2))) =
    (K.collar (q.val.1⁻¹, -(-q.val.2))).val at he
  rw [inv_inv, neg_neg] at he
  exact (hEeq q).trans he

/-- Given a target cylinder diffeomorphism `c`, preferred bicollar comparison `K`, boundary
comparison `Q`, and open embedding `E` agreeing with `Q` on the open cuff buffer and with
`K.collar` on `|t| ≤ η`, `E` is a smooth local diffeomorphism at every buffer point `q` with
`|q.val.2| < η` (X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem preferredTransition_commonCylinder_inner_local_of_centerWidth
    (hE : IsOpenEmbedding E) (q : preferredTransitionCuffBuffer L)
    (hq : |q.val.2| < η) :
    IsLocalDiffeomorphAt cuffModel cuffModel ∞ E q := by
  let j : (Circle × ℝ) ≃ₘ⟮cuffModel, cuffModel⟯ (Circle × ℝ) :=
    reflection.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)
  let f : Circle × ℝ → InnerLevelBoundary (p := p) (hp := hp) := Subtype.val ∘ c
  let g : preferredTransitionCuffBuffer L → InnerLevelBoundary (p := p) (hp := hp) :=
    fun z ↦ (K.collar (j z.val)).val
  have hj : IsLocalDiffeomorphAt cuffModel cuffModel ∞ (j ∘ Subtype.val) q :=
    (isLocalDiffeomorph_subtype_val q).comp (hg := j.isLocalDiffeomorph q.val)
  have hg : IsLocalDiffeomorphAt cuffModel (𝓡 2) ∞ g q := hj.comp
    (hg := (K.collar.isLocalDiffeomorph (j q.val)).comp
      (hg := isLocalDiffeomorph_subtype_val _))
  have hf : IsLocalDiffeomorphAt cuffModel (𝓡 2) ∞ f (E q) :=
    (c.isLocalDiffeomorph (E q)).comp (hg := isLocalDiffeomorph_subtype_val _)
  have hU : IsOpen {z : preferredTransitionCuffBuffer L | |z.val.2| < η} :=
    isOpen_lt (continuous_snd.comp continuous_subtypeVal).abs continuous_const
  have he : f ∘ E =ᶠ[𝓝 q] g := by
    filter_upwards [hU.mem_nhds hq] with z hz
    exact preferredTransition_commonCylinder_inner_apply_of_centerWidth c K Q E hext hEeq z
      (show |z.val.2| < η from hz).le
  exact IsLocalDiffeomorphAt.of_comp_left (f := f)
    (hg.congr_of_eventuallyEq he) hf hE.continuous.continuousAt

/-- Given a target cylinder diffeomorphism `c`, preferred bicollar comparison `K`, boundary
comparison `Q`, an open embedding `E` agreeing with `Q` on the open cuff buffer and with
`K.collar` on `|t| ≤ η`, and positive bounds `L`, `η`, and `a`, there exists `δ > 0` strictly
below `L`, `K.radius`, `a`, and `η` such that throughout `|q.val.2| ≤ δ`, `c (E q)` satisfies
the preferred collar formula and `E` is a smooth local diffeomorphism
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_preferredTransition_commonCylinder_smoothInnerBand_of_centerWidth
    (hE : IsOpenEmbedding E) (hL : 0 < L) (hη : 0 < η) {a : ℝ} (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ δ < L ∧ δ < K.radius ∧ δ < a ∧ δ < η ∧
      ∀ q : preferredTransitionCuffBuffer L, |q.val.2| ≤ δ →
        (c (E q)).val = (K.collar (q.val.1⁻¹, q.val.2)).val ∧
        IsLocalDiffeomorphAt cuffModel cuffModel ∞ E q := by
  let bound := min a η
  let δ := min (L / 2) (min (K.radius / 2) (bound / 2))
  have hbound : 0 < bound := lt_min ha hη
  have hδ : 0 < δ := lt_min (half_pos hL) (lt_min (half_pos K.radius_pos) (half_pos hbound))
  have hδL : δ < L := (min_le_left _ _).trans_lt (half_lt_self hL)
  have hδK : δ < K.radius := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt
    (half_lt_self K.radius_pos)
  have hδbound : δ < bound := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
    (half_lt_self hbound)
  have hδa : δ < a := hδbound.trans_le (min_le_left _ _)
  have hδη : δ < η := hδbound.trans_le (min_le_right _ _)
  refine ⟨δ, hδ, hδL, hδK, hδa, hδη, fun q hq ↦ ?_⟩
  have hqη := hq.trans_lt hδη
  exact ⟨preferredTransition_commonCylinder_inner_apply_of_centerWidth c K Q E hext hEeq q hqη.le,
    preferredTransition_commonCylinder_inner_local_of_centerWidth c K Q E hext hEeq hE q hqη⟩

end ExoticS4.KnotBar.Satellite
