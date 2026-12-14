import ExoticS4.Paper.Manifold.SatelliteNestedRimAngularCutoffs
import ExoticS4.Paper.Manifold.SatellitePreferredCollarRimMargin

/-!
# Coverage of the actual outer rims by the preferred collar and regular cores

The strict preferred collar and the inner regular angular arcs cover both
actual native outer rims. For both rims, the same collar contains the points
at sufficiently small signed depth whose phases are in the outer angular
arcs outside the interiors of the inner arcs (X, lines 652–656 and 864–883).
-/

open TauCeti Set Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite StandardMarking BarAtlas CornerRounding CutPants DrilledTube

open private rimAngleSign from ExoticS4.Paper.Manifold.SatelliteNestedRimAngularCutoffs

/-- The compact bar atlas used in the actual rim cover (X, lines 861–867). -/
local instance preferredCoreBarChart (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

local instance preferredCoreBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

local instance preferredCoreBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

/-- The nested angular intervals for the preferred collar cover on one strict rim side
(X, lines 652–656 and 864–883). -/
structure RegularRimAngularIntervals (b : Bool) (ε : ℝ) where
  /-- Left endpoint of the outer angular interval. -/
  lower : ℝ
  /-- Left endpoint of the inner angular interval. -/
  coreLower : ℝ
  /-- Right endpoint of the inner angular interval. -/
  coreUpper : ℝ
  /-- Right endpoint of the outer angular interval. -/
  upper : ℝ
  /-- The inner compact interval lies strictly inside the outer interval. -/
  nested : lower < coreLower ∧ coreLower < coreUpper ∧ coreUpper < upper
  /-- Phases at signed distance at least `ε` from the separating line are covered by the core. -/
  core_cover : ∀ w : Circle, ε ≤ rimAngleSide b w → w ∈ Circle.exp '' Icc coreLower coreUpper
  /-- The entire outer interval lies on the strict side. -/
  regular : ∀ θ ∈ Icc lower upper, 0 < rimAngleSide b (Circle.exp θ)
  /-- Outside the core interior, angles lie within the preferred margin. -/
  transition : ∀ θ ∈ Icc lower upper, θ ∉ Ioo coreLower coreUpper →
    |(Circle.exp θ : ℂ).re - 1 / 4| < ε

/-- On the outer interval the circle exponential is injective. The angular cutoff is smooth,
takes values in `[0, 1]`, equals one near each core angle, and vanishes near each outer endpoint
(X, lines 652–656 and 864–883). -/
def IsRegularRimAngularCutoff {b : Bool} {ε : ℝ}
    (P : RegularRimAngularIntervals b ε) (η : ℝ → ℝ) : Prop :=
  InjOn Circle.exp (Icc P.lower P.upper) ∧ ContDiff ℝ ∞ η ∧ (∀ t, η t ∈ Icc 0 1) ∧
    (∀ t ∈ Icc P.coreLower P.coreUpper, ∀ᶠ θ in 𝓝 t, η θ = 1) ∧
    (∀ᶠ θ in 𝓝 P.lower, η θ = 0) ∧ (∀ᶠ θ in 𝓝 P.upper, η θ = 0)

/-- Given a strict rim side `b` and `0 < ε < 1 / 8`, there are nested angular intervals and
a smooth angular cutoff on those intervals (X, lines 652–656 and 864–883). -/
theorem exists_regularRimAngularCutoff (b : Bool) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε < 1 / 8) :
    ∃ (P : RegularRimAngularIntervals b ε) (η : ℝ → ℝ), IsRegularRimAngularCutoff P η := by
  obtain ⟨l, l', u', u, η, hl, hmid, hu, _, hi, hdiff, hrange, h₁, h₀l,
    h₀u, hcover, hreg, htrans⟩ := exists_nested_regularRim_angularCutoff b hε hε'
  exact ⟨⟨l, l', u', u, ⟨hl, hmid, hu⟩, hcover, hreg, htrans⟩,
    η, hi, hdiff, hrange, h₁, h₀l, h₀u⟩

private abbrev CoreBoundary (p : ℕ) (hp : Odd p) := ↥((𝓡∂ 3).boundary (Bar p hp))

/-- Given a reference boundary homeomorphism `T`, an actual preferred bicollar comparison
`K`, and a positive depth bound `r₀`, the preferred smooth collar and the two regular angular
cores cover both actual outer rims. At each end, points whose angles lie in an
outer interval outside the interior of its core lie in the same strict
collar for all signed depths of absolute value at most `r`. The bound `r`
may be taken arbitrarily small. The theorem also supplies smooth cutoffs on the selected
intervals for the rounded rim corrections (X, lines 652–656 and 864–883). -/
theorem ActualPreferredBicollarComparison.exists_regularRim_core_cover
    {p : ℕ} {hp : Odd p} {T : MarkedSurface ≃ₜ CoreBoundary p hp} {R : ℝ}
    (K : ActualPreferredBicollarComparison p hp T R) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ (ε r : ℝ) (P : ∀ b : Bool, RegularRimAngularIntervals b ε),
      0 < ε ∧ ε < 1 / 8 ∧ 0 < r ∧ r < min r₀ (1 / 8) ∧
      (∀ e : Bool, ∀ w : Circle,
        fullOuterSeamRim p hp e w ∈ K.smoothCollarImage ∨
          ∃ (b : Bool) (θ : ℝ), θ ∈ Icc (P b).coreLower (P b).coreUpper ∧
            Circle.exp θ = w) ∧
      (∀ (e b : Bool) (q : fullOuterSeamDomain) (θ : ℝ),
        θ ∈ Icc (P b).lower (P b).upper → θ ∉ Ioo (P b).coreLower (P b).coreUpper →
        q.val.1 = Circle.exp θ → |q.val.2| ≤ r →
        fullOuterSeamMap p hp e q ∈ K.smoothCollarImage) ∧
      (∀ b : Bool, ∃ η : ℝ → ℝ, IsRegularRimAngularCutoff (P b) η) := by
  obtain ⟨ε, r, hε, hε', hr, hr', hstrip, _⟩ :=
    K.exists_uniform_rim_margin (ε₀ := 1 / 8) (by norm_num) hr₀
  choose P hcutoff using fun b : Bool ↦ exists_regularRimAngularCutoff b hε hε'
  have coreCover (e : Bool) (w : Circle) :
      fullOuterSeamRim p hp e w ∈ K.smoothCollarImage ∨
        ∃ (b : Bool) (θ : ℝ), θ ∈ Icc (P b).coreLower (P b).coreUpper ∧
          Circle.exp θ = w := by
    by_cases hw : fullOuterSeamRim p hp e w ∈ K.smoothCollarImage
    · exact Or.inl hw
    · right
      let q : fullOuterSeamDomain := ⟨(w, 0), by norm_num [fullOuterSeamDomain]⟩
      have hgap : ε < |(w : ℂ).re - 1 / 4| := by
        refine lt_of_not_ge fun h ↦ hw ?_
        rw [← fullOuterSeamMap_zero]
        exact hstrip e q h (by simpa [q] using hr.le)
      have covered (b : Bool) (hb : |(w : ℂ).re - 1 / 4| = rimAngleSide b w) :
          ∃ (b : Bool) (θ : ℝ), θ ∈ Icc (P b).coreLower (P b).coreUpper ∧
            Circle.exp θ = w := by
        obtain ⟨θ, hθ, he⟩ := (P b).core_cover w (hb ▸ hgap.le)
        exact ⟨b, θ, hθ, he⟩
      by_cases hw₀ : 1 / 4 ≤ (w : ℂ).re
      · apply covered true
        rw [abs_of_nonneg (sub_nonneg.mpr hw₀)]
        simp [rimAngleSide, rimAngleSign]
      · apply covered false
        rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hw₀))]
        simp [rimAngleSide, rimAngleSign]
  refine ⟨ε, r, P, hε, hε', hr, hr', coreCover, ?_, hcutoff⟩
  intro e b q θ hi ho hphase hd
  apply hstrip e q _ hd
  rw [hphase]
  exact ((P b).transition θ hi ho).le

end ExoticS4.KnotBar.Satellite
