import ExoticS4.Paper.Manifold.SatelliteFullOuterSeamSourceCalibration

/-!
# Uniform outer seam charts on compact phase sets

On a compact set of meridian phases strictly on one side of the exterior
cuff, a single signed-depth interval lies in the corresponding standard
pants replacement domain. The corresponding source points under the inverse
rescaled radial boundary comparison lie in any prescribed open neighborhood
of the zero-depth slice (X, lines 652–656 and 857–898).
-/

open TauCeti Set Topology TopologicalSpace Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open BarAtlas CornerRounding DrilledTube SeparatingSlit StandardMarking
open AnnulusEndpoint EndPantsAnnuli

/-- The charted space of the compact satellite bar (X, lines 857–867). -/
local instance outerCompactBarChart (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

/-- The smooth manifold structure of the compact satellite bar (X, lines 857–867). -/
local instance outerCompactBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

/-- The smooth structure of the intrinsic satellite boundary (X, lines 857–867). -/
local instance outerCompactBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

set_option maxRecDepth 1024 in
/-- Given the native outer seam parametrization at end `e` and the rescaled
radial boundary comparison at parameters `n` and `s`, the source point
depends continuously on the phase and signed depth (X, lines 857–883). -/
private theorem fullOuterSeamSourcePoint_continuous (p : ℕ) (hp : Odd p) (e : Bool)
    (n : ℤ) (s : I) : Continuous (fullOuterSeamSourcePoint p hp e n s) := by
  have hn : Continuous (fullOuterSeamMap p hp e) := by
    exact continuous_iff_continuousAt.mpr fun q ↦
      (fullOuterSeamMap_local p hp e q).contMDiffAt.continuousAt
  let R := (radialRescaledPhysicalBoundary p hp n s).symm
  let P := physicalBoundary p hp
  have hP : Continuous (P ∘ fullOuterSeamMap p hp e) := P.continuous.comp hn
  change Continuous (R ∘ (P ∘ fullOuterSeamMap p hp e))
  exact R.continuous.comp hP

/-- Given odd `p`, an end `e`, a pants choice `b`, a meridional winding `n`,
a rounding parameter `s`, and a planar diffeomorphism `E` fixing `0` and `1`,
let `K` be a compact set of meridian phases strictly on the side of the
exterior cuff specified by `b`. Given an open set `O` containing the
zero-depth source points over `K`, a single positive radius below `1 / 8`
keeps the closed symmetric strip in the pants replacement domain and its
source points in `O` (X, lines 652–656 and 857–898). -/
theorem exists_fullOuterSeam_compact_source_strip (p : ℕ) (hp : Odd p) (e b : Bool)
    (n : ℤ) (s : I) (E : ℂ ≃ₘ[ℝ] ℂ) (h₀ : E 0 = 0) (h₁ : E 1 = 1)
    {K : Set Circle} (hK : IsCompact K)
    (hside : ∀ w ∈ K, if b then 1 / 4 < (w : ℂ).re else (w : ℂ).re < 1 / 4)
    {O : Set (boundaryFaces p hp)} (hO : IsOpen O)
    (hzero : ∀ w ∈ K, fullOuterSeamSourcePoint p hp e n s
      ⟨(w, 0), by norm_num [fullOuterSeamDomain]⟩ ∈ O) :
    ∃ r : ℝ, 0 < r ∧ r < 1 / 8 ∧
      ∀ q : fullOuterSeamDomain, q.val.1 ∈ K → |q.val.2| ≤ r →
        q ∈ (fullOuterSeamPantsReplacement p hp e b n s E).source ∧
          fullOuterSeamSourcePoint p hp e n s q ∈ O := by
  let V := (fullOuterSeamPantsReplacement p hp e b n s E).source ∩
    fullOuterSeamSourcePoint p hp e n s ⁻¹' O
  have hV : IsOpen V :=
    (fullOuterSeamPantsReplacement p hp e b n s E).open_source.inter
      (hO.preimage (fullOuterSeamSourcePoint_continuous p hp e n s))
  obtain ⟨N, hN, hNV⟩ := isOpen_induced_iff.mp hV
  have hKN : K ×ˢ ({0} : Set ℝ) ⊆ N := by
    rintro ⟨w, d⟩ ⟨hw, hd⟩
    have hd' : d = 0 := Set.mem_singleton_iff.mp hd
    subst d
    let q : fullOuterSeamDomain := ⟨(w, 0), by norm_num [fullOuterSeamDomain]⟩
    change q.val ∈ N
    have hq : q ∈ V := ⟨(fullOuterSeamPantsReplacement_zero p hp e b n s E h₀ h₁
      q rfl (hside w hw)).1, hzero w hw⟩
    change q ∈ Subtype.val ⁻¹' N
    rwa [hNV]
  obtain ⟨U, J, _, hJ, hKU, h0J, hUJ⟩ :=
    generalized_tube_lemma hK isCompact_singleton hN hKN
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hJ 0 (h0J (by simp))
  let r := min (δ / 2) (1 / 16 : ℝ)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hrt : r < 1 / 8 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨r, hr, hrt, fun q hqK hqd ↦ ?_⟩
  have hd : q.val.2 ∈ J := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hqd.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ)))
  have hq : q.val ∈ N := hUJ ⟨hKU hqK, hd⟩
  change q ∈ V
  rw [← hNV]
  exact hq

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
