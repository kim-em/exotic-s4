import ExoticS4.Paper.Manifold.SatelliteFullOuterSeamSourceCalibration

/-!
# Uniform outer seam charts on compact phase sets

An outer rim subarc off the exterior cuff has one uniform native depth width
in its standard pants. The whole source strip can be kept in any open
neighborhood of the corresponding zero-depth slice.
-/

open TauCeti Set Topology TopologicalSpace Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open BarAtlas CornerRounding DrilledTube SeparatingSlit StandardMarking
open AnnulusEndpoint EndPantsAnnuli

/-- The compact bar atlas used in the outer seam support estimate. -/
local instance outerCompactBarChart (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

/-- The smooth compact bar in the outer seam support estimate. -/
local instance outerCompactBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

/-- The intrinsic smooth boundary in the outer seam support estimate. -/
local instance outerCompactBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

set_option maxRecDepth 1024 in
/-- Both boundary homeomorphisms are continuous in their induced atlas instances. -/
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

/-- On a compact phase set strictly on the given side of the exterior cuff,
one symmetric depth interval lies wholly in the actual standard pants.
The original source strip can be confined to an arbitrary open neighborhood
of its zero-depth slice (X l.652–656, 864–883). -/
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
