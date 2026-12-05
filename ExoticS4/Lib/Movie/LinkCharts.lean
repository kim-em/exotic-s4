/-
The actual framed spherical link as a compact one-manifold (F l.582–586, 590–591).
-/
module

public import ExoticS4.Lib.Movie.Geometric
public import TauCeti.Geometry.Manifold.RegularValue.Level.Open
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Connected.LocallyConnected

/-!
# Regular-level charts for the original framed spherical link

Radial invariance kills the radial direction under the framing differential. The
sphere equation detects that direction, so the combined defining map has rank three.
TauCeti's regular-level atlas then applies directly to the actual link support.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Metric Filter TauCeti
open scoped Manifold ContDiff Topology RealInnerProductSpace

/-- The normal framing differential vanishes on the radial vector. F l.590–591.
This is a differential consequence of the supplied positive-rescaling invariance. -/
theorem framedLink_fderiv_radial (L : FramedLink) {y : E4} (hy : y ∈ L.cone) :
    fderiv ℝ L.f y y = 0 := by
  have heq : (fun t : ℝ => L.f (t • y)) =ᶠ[𝓝 (1 : ℝ)] fun _ => L.f y :=
    (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).mono
      (fun t ht => L.f_smul t ht y)
  have hs : ContDiffAt ℝ ∞ L.f y := (subset_of_mem_nhdsSet L.smooth) hy
  have hd := (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 1
    ((hasDerivAt_id (1 : ℝ)).smul_const y) (by simp)
  simpa only [one_smul] using
    hd.unique ((hasDerivAt_const (1 : ℝ) (L.f y)).congr_of_eventuallyEq heq)

/-- The supplied normal germ together with the squared-radius equation. Its relevant
level is `(0, 1)`, so no choice of parametrization or framing is made. -/
def linkEquation (L : FramedLink) (y : E4) : E2 × ℝ := (L.f y, ‖y‖ ^ 2)

/-- The differential of the actual combined defining equation. -/
theorem hasFDerivAt_linkEquation (L : FramedLink) {y : E4} (hy : y ∈ L.cone) :
    HasFDerivAt (linkEquation L)
      ((fderiv ℝ L.f y).prod (2 • innerSL ℝ y)) y := by
  have hs : ContDiffAt ℝ ∞ L.f y := (subset_of_mem_nhdsSet L.smooth) hy
  exact (hs.differentiableAt (by simp)).hasFDerivAt.prodMk
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt

/-- The framing differential and sphere differential are jointly surjective. The
radial direction is in the kernel of the former and maps to `2` under the latter. -/
theorem surjective_linkEquation_deriv (L : FramedLink) {y : E4}
    (hy : y ∈ linkSupport L) :
    Function.Surjective ((fderiv ℝ L.f y).prod (2 • innerSL ℝ y)) := by
  have hn : ‖y‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hy.2
  rintro ⟨a, b⟩
  obtain ⟨v, hv⟩ := L.submersion y hy.1 a
  refine ⟨v + ((b - 2 * inner ℝ y v) / 2) • y, ?_⟩
  apply Prod.ext
  · simp [framedLink_fderiv_radial L hy.1, hv]
  · simp [inner_add_right, inner_smul_right, hn]
    ring

/-- The actual spherical defining equation is regular at every link point. -/
theorem isRegularPoint_linkEquation (L : FramedLink) {y : E4} (hy : y ∈ linkSupport L) :
    IsRegularPoint (𝓡 4) 𝓘(ℝ, E2 × ℝ) (linkEquation L) y := by
  apply isRegularPoint_iff_surjective_fderiv.mpr
  simpa only [(hasFDerivAt_linkEquation L hy.1).fderiv] using
    surjective_linkEquation_deriv L hy

/-- Smoothness is only required near the original cone, as in `FramedLink`. -/
theorem contMDiffAt_linkEquation (L : FramedLink) {y : E4} (hy : y ∈ L.cone) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, E2 × ℝ) ∞ (linkEquation L) y := by
  have hs : ContDiffAt ℝ ∞ L.f y := (subset_of_mem_nhdsSet L.smooth) hy
  exact (hs.prodMk (contDiff_norm_sq ℝ).contDiffAt).contMDiffAt

/-- The original spherical carrier is exactly the `(0,1)` level on some open
neighbourhood. Extraneous zeros away from the supplied germ are excluded. -/
theorem exists_linkEquation_open (L : FramedLink) :
    ∃ U : TopologicalSpace.Opens E4, ∀ y,
      y ∈ linkSupport L ↔ y ∈ U ∧ linkEquation L y = (0, 1) := by
  obtain ⟨U, hU, hcone, hzero⟩ := eventually_nhdsSet_iff_exists.mp L.zeros
  refine ⟨⟨U, hU⟩, fun y => ⟨?_, ?_⟩⟩
  · intro hy
    have hn : ‖y‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hy.2
    exact ⟨hcone hy.1, by simp [linkEquation, L.f_eq_zero _ hy.1, hn]⟩
  · rintro ⟨hyU, heq⟩
    have hn : ‖y‖ ^ 2 = 1 := congrArg Prod.snd heq
    have hn₁ : ‖y‖ = 1 := by nlinarith [norm_nonneg y]
    exact ⟨hzero y hyU (congrArg Prod.fst heq),
      by simpa only [mem_sphere, dist_zero_right] using hn₁⟩

/-- A one-dimensional regular-level atlas on the actual spherical link support.
The carrier topology and the supplied normal germ are unchanged. -/
@[instance_reducible]
def framedLinkChartedSpace (L : FramedLink) : ChartedSpace (Fin 1 → ℝ) (linkSupport L) :=
  regularLevelOnChartedSpace
    (fun y hy => (contMDiffAt_linkEquation L hy.1).of_le (by simp))
    (exists_linkEquation_open L).choose_spec
    (fun y hy => isRegularPoint_linkEquation L hy) (by simp)

/-- The actual spherical link is a smooth one-manifold for its regular-level atlas. -/
theorem isManifold_framedLink (L : FramedLink) : letI := framedLinkChartedSpace L
    IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ (linkSupport L) := by
  exact isManifold_regularLevelOn (m := ∞) (by simp)
    (fun y hy => contMDiffAt_linkEquation L hy.1)
    (exists_linkEquation_open L).choose_spec
    (fun y hy => isRegularPoint_linkEquation L hy) (by simp)

/-- The original spherical link includes smoothly into the original ambient space. -/
theorem isSmoothEmbedding_framedLink (L : FramedLink) : letI := framedLinkChartedSpace L
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 1 → ℝ) (𝓡 4) ∞
      (Subtype.val : linkSupport L → E4) := by
  exact isSmoothEmbedding_coe_regularLevelOn (m := ∞) (by simp)
    (fun y hy => contMDiffAt_linkEquation L hy.1)
    (exists_linkEquation_open L).choose_spec
    (fun y hy => isRegularPoint_linkEquation L hy) (by simp)

/-- The original spherical support is compact by the closedness supplied in FramedLink. -/
theorem isCompact_linkSupport (L : FramedLink) : IsCompact (linkSupport L) := by
  exact (isCompact_sphere (0 : E4) 1).of_isClosed_subset L.isClosed inter_subset_right

/-- The inherited topology on the spherical link is locally connected. -/
instance locallyConnectedSpace_linkSupport (L : FramedLink) :
    LocallyConnectedSpace (linkSupport L) :=
  letI := framedLinkChartedSpace L
  ChartedSpace.locallyConnectedSpace (Fin 1 → ℝ) (linkSupport L)

/-- Compactness of the actual link as a topological space. -/
instance compactSpace_linkSupport (L : FramedLink) : CompactSpace (linkSupport L) :=
  isCompact_iff_compactSpace.mp (isCompact_linkSupport L)

/-- F l.582–586, 590–591: the original cone-and-germ framed link has finitely many
connected components. Compactness is used only after constructing its local charts. -/
theorem finite_connectedComponents_linkSupport (L : FramedLink) :
    Finite (ConnectedComponents (linkSupport L)) := by
  infer_instance

end ExoticS4.Movie
