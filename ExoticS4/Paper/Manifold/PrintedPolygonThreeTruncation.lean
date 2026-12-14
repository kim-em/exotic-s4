import ExoticS4.Paper.Manifold.PolygonThreeTruncation
import ExoticS4.Paper.Manifold.PrintedPolygonThreeInterface

/-!
# The truncated 2|4 interface in the printed exterior

The transverse arcs reach both incident collars at positive native height.
The seam-4 endpoints leave compact subsets at the inner cap radius
(X l.658–669, 692–711, and Figure 3).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology OAI.AlgebraicTopology.VanKampen
open scoped unitInterval OAI.AlgebraicTopology.VanKampen Manifold ContDiff

namespace ExoticS4.KnotBar.PrintedFourBar

open BarAttachment BarPantsCollar ProductBar CableBar PolygonThree PolygonCap

variable (H J : KnotBarPiece) (a b c d i j : Fin 2 → ℤ)

local notation "k" => PrintedFourBar.coreMap H J a b c d i j
local notation "Y" => PrintedFourBar.Space H J a b c d i j
local notation "cl" => Path.Homotopic.Quotient.mk

/-- The truncated arc in the printed exterior, oriented from seam 4
to seam 2 (X Figure 3). -/
def truncatedSlotTwoFourArc (u : Torus) (s : ℝ) (hs : 4 < s) :
    Path (k (seamFourCollar (truncationSeamFour u s hs)))
      (k (seamTwoCollar (truncationSeamTwo u s hs))) :=
  (PolygonThree.truncatedSlotTwoFourArc u s hs).map (k).continuous

/-- With both accesses in the original core, the truncated arc contributes
the identity to the based cap meridian word (X l.658–669 and l.732–735). -/
theorem truncatedSlotTwoFourArc_toLoop_eq_one
    (h₁₂ : a 1 + b 1 = 0) (h₄₅ : c 1 + d 1 = 1) (h₀₃ : i 1 + j 1 = 0)
    (u : Torus) (s : ℝ) (hs : 4 < s)
    (α : Path (k oBase) (k (seamFourCollar (truncationSeamFour u s hs))))
    (β : Path (k oBase) (k (seamTwoCollar (truncationSeamTwo u s hs))))
    (hα : ∀ t, α t ∈ range k) (hβ : ∀ t, β t ∈ range k) :
    toLoop (cl α ▷ cl (truncatedSlotTwoFourArc H J a b c d i j u s hs) ▷ (cl β).symm) = 1 := by
  have he : IsOpenEmbedding k :=
    ((isOpenEmbedding_core (SeamPair.withPrintedSeamZero (FourBarAttachment.seamPair H a b c d))
      J i j).comp OpenGlue.isOpenEmbedding_inl).comp
      ((isOpenEmbedding_core (barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H a b)
        roundedProductBarPiece c d).comp (isOpenEmbedding_core barTwelveSeamPair H a b))
  exact FourBarAttachment.coreConnector_reading_of_map_eq_one k he.isEmbedding oBase
    (map_core_eq_one H J a b c d i j h₁₂ h₄₅ h₀₃) α _ β hα
    (fun t ↦ mem_range_self (PolygonThree.truncatedSlotTwoFourArc u s hs t)) hβ

/-- The seam-4 endpoints of the positive-height truncation escape every
compact subset of the printed exterior as s tends to infinity
(X l.692–711 and Figure 3). -/
theorem truncatedSlotTwoFour_seamFour_tendsto_cocompact {ι : Type*} {l : Filter ι}
    (u : ι → Torus) (s : ι → ℝ) (hh : ∀ n, 4 < s n) (hs : Tendsto s l atTop) :
    Tendsto (fun n ↦ k (seamFourCollar (truncationSeamFour (u n) (s n) (hh n)))) l
      (cocompact Y) := by
  apply seamFour_tendsto_cocompact H J a b c d i j
  · simpa only [truncationSeamFour_norm, sub_eq_add_neg, Function.comp_apply] using
      tendsto_atTop_add_const_right l (-2) (Real.tendsto_exp_atTop.comp hs)
  · exact hs

/-- The seam-4 endpoint portion of the attaching graph has no limit
over the inner cap circle, independently of the cap angles
(X l.692–711 and Figure 3). -/
theorem truncatedSlotTwoFour_seamFour_inner_notMem_closure
    (cap : Torus × Ioi (4 : ℝ) → Cap)
    (hr : ∀ p, ‖((cap p).2 : ℂ)‖ = (1 + Real.exp (-p.2.val)) / 2)
    (x : Y) (z : Cap) (hz : ‖(z.2 : ℂ)‖ = 1 / 2) :
    (x, z) ∉ closure (range fun p : Torus × Ioi (4 : ℝ) ↦
      (k (seamFourCollar (truncationSeamFour p.1 p.2.val p.2.property)), cap p)) := by
  let f (p : Torus × Ioi (4 : ℝ)) :=
    (k (seamFourCollar (truncationSeamFour p.1 p.2.val p.2.property)), cap p)
  let l := comap f (𝓝 (x, z))
  intro h
  have : l.NeBot := comap_neBot_iff.mpr fun U hU ↦ by
    obtain ⟨_, hm, p, rfl⟩ := mem_closure_iff_nhds.mp h U hU
    exact ⟨p, hm⟩
  have hf : Tendsto f l (𝓝 (x, z)) := tendsto_comap
  have hcont : Continuous (fun q : Y × Cap ↦ ‖(q.2.2 : ℂ)‖) :=
    (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)).norm
  have hn := hz ▸ hcont.continuousAt.tendsto.comp hf
  change Tendsto (fun p ↦ ‖((cap p).2 : ℂ)‖) l (𝓝 (1 / 2)) at hn
  have he : Tendsto (fun p : Torus × Ioi (4 : ℝ) ↦ Real.exp (-p.2.val)) l (𝓝 0) := by
    have h := (hn.mul_const 2).sub_const 1
    rw [show (1 / 2 : ℝ) * 2 - 1 = 0 by norm_num] at h
    exact h.congr fun p ↦ by rw [hr]; ring
  have hs : Tendsto (fun p : Torus × Ioi (4 : ℝ) ↦ p.2.val) l atTop := by
    refine tendsto_atTop.mpr fun M ↦ ?_
    filter_upwards [he.eventually_lt_const (Real.exp_pos (-M))] with p hp
    exact (neg_lt_neg_iff.mp (Real.exp_lt_exp.mp hp)).le
  let p (q : Torus × Ioi (4 : ℝ)) := truncationSeamFour q.1 q.2.val q.2.property
  have hp : Tendsto (fun q ↦ ‖((p q).2.1 : ℂ)‖) l atTop := by
    simpa only [p, truncationSeamFour_norm, sub_eq_add_neg, Function.comp_apply] using
      tendsto_atTop_add_const_right l (-2) (Real.tendsto_exp_atTop.comp hs)
  exact seamFour_no_printed_limit H J a b c d i j p hp hs x
    (continuous_fst.continuousAt.tendsto.comp hf)

end ExoticS4.KnotBar.PrintedFourBar
