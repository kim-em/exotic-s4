/-
Supported source displacement extension (F l.582–586, 596–601).
-/
module

public import ExoticS4.Lib.Movie.EmbeddedPerturbation
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension.CompactSupport
public import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Extending relative link displacements

Smooth displacements on a compact embedded source, whose closed support avoids a
closed protected ambient set, extend to compactly supported ambient displacements
vanishing near that set. Small scalar multiples are realized by relative ambient
diffeotopies. The extension and its smallness threshold are conclusions.

This does not yet give a uniform finite-atlas `C¹` neighbourhood of the initial
embedding or the simultaneous relative rounding of polygon vertices.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Function TauCeti Manifold
open scoped Manifold ContDiff Topology NNReal

variable {E V H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]
  [CompactSpace M]

/-- Extend actual source data with support avoiding the closed protected set.
No extension or smallness certificate is supplied as input. -/
theorem exists_relativeLinkExtension
    {f u : M → V} (hf : IsSmoothEmbedding I 𝓘(ℝ, V) ∞ f)
    (hu : ContMDiff I 𝓘(ℝ, V) ∞ u) {C : Set V} (hC : IsClosed C)
    (hrel : Disjoint (f '' tsupport u) C) :
    ∃ v : V → V, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      tsupport v ⊆ Cᶜ ∧ ∀ x, v (f x) = u x := by
  obtain ⟨v, hv, hvcompact, hvu⟩ :=
    hf.exists_contMDiff_extension_hasCompactSupport hu (isClosed_tsupport u).isCompact
  have himg : IsClosed (f '' tsupport u) :=
    ((isClosed_tsupport u).isCompact.image hf.contMDiff.continuous).isClosed
  obtain ⟨ρ, hρ, -, hsupp, hone⟩ :=
    himg.exists_contMDiff_tsupport_subset_eq_one_iff (I := 𝓘(ℝ, V)) hC.isOpen_compl
      (Set.disjoint_left.mp hrel)
  refine ⟨fun y => ρ y • v y, (hρ.smul hv).contDiff, hvcompact.smul_left,
    (tsupport_smul_subset_left ρ v).trans hsupp, fun x => ?_⟩
  change ρ (f x) • v (f x) = u x
  rw [show v (f x) = u x from congrFun hvu x]
  by_cases hx : x ∈ tsupport u
  · simp only [(hone _).mp (mem_image_of_mem f hx), one_smul]
  · simp only [image_eq_zero_of_notMem_tsupport hx, smul_zero]

/-- Every smooth source displacement supported away from a closed protected set
has a positive amplitude interval of actual compactly supported relative ambient
realizations. Smallness and the ambient extension are constructed from the data. -/
theorem exists_pos_relativeLinkDisplacement
    {f u : M → V} (hf : IsSmoothEmbedding I 𝓘(ℝ, V) ∞ f)
    (hu : ContMDiff I 𝓘(ℝ, V) ∞ u) {C : Set V} (hC : IsClosed C)
    (hrel : Disjoint (f '' tsupport u) C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : ℝ, ‖a‖ < ε →
      ∃ Φ : Diffeotopy 𝓘(ℝ, V) ∞ V, ∃ K : Set V, IsCompact K ∧
        (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧
        (∀ t, ∀ y ∈ C, Φ (t, y) = y) ∧
        (∀ t x, Φ (t, f x) =
          f x + (unitInterval.smoothTransition t : ℝ) • (a • u x)) ∧
        ∀ x, Φ.final (f x) = f x + a • u x := by
  obtain ⟨v, hv, hvcompact, hsupp, hvu⟩ := exists_relativeLinkExtension hf hu hC hrel
  obtain ⟨L, hL⟩ := hv.lipschitzWith_of_hasCompactSupport hvcompact (by simp)
  refine ⟨1 / ((L : ℝ) + 1), by positivity, fun a ha => ?_⟩
  have haL : ‖a‖ * (L : ℝ) < 1 := by
    nlinarith [(lt_div_iff₀ (show (0 : ℝ) < (L : ℝ) + 1 by positivity)).mp ha,
      norm_nonneg a]
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨Φ, K, hK, hout, hΦ, hfix⟩ := exists_relativeDisplacement
    (contDiff_const.smul hv) ((lipschitzWith_smul a).comp hL) (by exact_mod_cast haL)
    hvcompact.smul_left hC.isOpen_compl
    ((tsupport_smul_subset_right (fun _ : V => a) v).trans hsupp)
    (isCompact_range hf.contMDiff.continuous)
  have hform (t : unitInterval) (x : M) : Φ (t, f x) =
      f x + (unitInterval.smoothTransition t : ℝ) • (a • u x) := by
    simpa only [Pi.smul_apply', hvu x] using hΦ t (f x) (mem_range_self x)
  refine ⟨Φ, K, hK, hout, fun t y hy => hfix t y (not_not.mpr hy), hform, fun x => ?_⟩
  simpa only [Diffeotopy.final_apply, Set.Icc.coe_one,
    unitInterval.smoothTransition_one, one_smul] using hform 1 x

end ExoticS4.Movie
