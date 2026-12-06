/-
Extending actual spherical link phases to radial germs (F l.582–586, 596–598).
-/
module

public import ExoticS4.Lib.Movie.LinkCircles
public import ExoticS4.Lib.Movie.LinkTwist
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
public import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Radial extension of smooth framing phases

The original embedded spherical carrier admits a genuine smooth tubular retraction.
Composing that retraction with radial normalization extends smooth nonzero complex
phases on the actual link to normal gauges near its whole cone. This does not
construct a relative polygonal approximation or classify relative framings.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Function TauCeti
open scoped Manifold ContDiff Topology

/-- Positive radial normalization, with value zero at the origin. -/
def linkRadialNormalize (y : E4) : E4 := ‖y‖⁻¹ • y

/-- Radial normalization is unchanged by every positive rescaling, even at zero. -/
theorem linkRadialNormalize_smul (t : ℝ) (ht : 0 < t) (y : E4) :
    linkRadialNormalize (t • y) = linkRadialNormalize y :=
  NormedSpace.normalize_smul_of_pos ht y

/-- Radial normalization is smooth away from the cone vertex. -/
theorem contDiffAt_linkRadialNormalize {y : E4} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ linkRadialNormalize y := by
  exact ((contDiffAt_id.norm ℝ hy).inv (norm_ne_zero_iff.mpr hy)).smul contDiffAt_id

/-- Normalizing a point of the original cone lands on the original spherical link. -/
theorem linkRadialNormalize_mem (L : FramedLink) {y : E4} (hy : y ∈ L.cone) :
    linkRadialNormalize y ∈ linkSupport L := by
  have hy0 : y ≠ 0 := fun h => L.zero_notMem (h ▸ hy)
  refine ⟨(L.smul_mem_cone _ (inv_pos.mpr (norm_pos_iff.mpr hy0)) y).mpr hy, ?_⟩
  simp [linkRadialNormalize, norm_smul, norm_inv,
    norm_ne_zero_iff.mpr hy0]

/-- Normalization fixes every point of the original spherical carrier. -/
@[simp] theorem linkRadialNormalize_coe (L : FramedLink) (x : linkSupport L) :
    linkRadialNormalize x = x := by
  have hn : ‖(x : E4)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using x.property.2
  exact NormedSpace.normalize_eq_self_of_norm_eq_one hn

variable (L : FramedLink)

/-- Use the unchanged regular-level link atlas for extending its smooth phases. -/
local instance : ChartedSpace (Fin 1 → ℝ) (linkSupport L) := framedLinkChartedSpace L
/-- The original spherical carrier is smooth in the regular-level atlas. -/
local instance : IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ (linkSupport L) := isManifold_framedLink L

/-- Every smooth nonzero complex phase on a nonempty actual link extends to a
smooth radial normal gauge near its entire cone. All multiplier values are values
of the original phase; in particular unit phases extend to unit gauges. A phase
locally constant at a link point extends with that same full ambient germ. -/
theorem exists_normalGauge_of_contMDiff [Nonempty (linkSupport L)]
    (a : linkSupport L → ℂ) (ha : ContMDiff 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, ℂ) ∞ a)
    (hne : ∀ x, a x ≠ 0) :
    ∃ g : NormalGauge L, (∀ x : linkSupport L, g.value x = a x) ∧
      range g.value ⊆ range a ∧
      ∀ (x : linkSupport L) (c : ℂ), (∀ᶠ z in 𝓝 x, a z = c) →
        ∀ᶠ y in 𝓝 (x : E4), g.value y = c := by
  obtain ⟨U, hU, hinc, -, r, hr, hri⟩ :=
    (SmoothEmbedding.ofIsSmoothEmbedding (Subtype.val : linkSupport L → E4)
      (isSmoothEmbedding_framedLink L)).exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  have har : ContDiffOn ℝ ∞ (a ∘ r) U := (ha.comp_contMDiffOn hr).contDiffOn
  refine ⟨{ value := a ∘ r ∘ linkRadialNormalize
            radial := fun t ht y => congrArg (a ∘ r) (linkRadialNormalize_smul t ht y)
            smooth := ?_
            nonzero := .of_forall fun _ => hne _ }, ?_, ?_, ?_⟩
  · refine eventually_nhdsSet_iff_forall.mpr fun y hy => ?_
    have hy0 : y ≠ 0 := fun h => L.zero_notMem (h ▸ hy)
    have hyU : linkRadialNormalize y ∈ U :=
      hinc ⟨⟨_, linkRadialNormalize_mem L hy⟩, by simp⟩
    filter_upwards [eventually_ne_nhds hy0,
      (contDiffAt_linkRadialNormalize hy0).continuousAt.preimage_mem_nhds (hU.mem_nhds hyU)]
      with z hz0 hzU
    exact (har.contDiffAt (hU.mem_nhds hzU)).comp z (contDiffAt_linkRadialNormalize hz0)
  · intro x
    simpa [Function.comp_def] using congrArg a (hri x)
  · exact fun _ ⟨y, hy⟩ => ⟨r (linkRadialNormalize y), hy⟩
  · intro x c hc
    have hxU : (x : E4) ∈ U := hinc ⟨x, by simp⟩
    have hrx : r (x : E4) = x := by simpa using hri x
    have ht : Tendsto (r ∘ linkRadialNormalize) (𝓝 (x : E4)) (𝓝 x) := by
      simpa only [Function.comp_apply, linkRadialNormalize_coe, hrx] using
        ((hr.contMDiffAt (hU.mem_nhds hxU)).continuousAt.comp_of_eq
          (contDiffAt_linkRadialNormalize
            (fun h => L.zero_notMem (h ▸ x.property.1))).continuousAt
          (linkRadialNormalize_coe L x)).tendsto
    exact ht.eventually hc

end ExoticS4.Movie
