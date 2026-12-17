import ExoticS4.Paper.Manifold.PlanarHandlebodyCapSmooth
import TauCeti.Geometry.Manifold.RegularValue.Section
import TauCeti.Geometry.Manifold.Immersion.Differential

/-! # Smooth curves through cap-wall junctions

For the direct construction at X 1489–1496, a local smooth section of the
planar defining function lifts the flat transition function through each
wall point. It gives a smooth curve that agrees exactly with a vertical
wall segment on the wall side and enters the actual curved cap.
-/

open TauCeti Set Topology Function
open scoped Manifold ContDiff unitInterval
noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

attribute [local instance] finrank_real_complex_fact' isManifold_boundary

private theorem exists_wallCapSection {g : ℕ} (i : WallLabel g) (u : Circle) :
    ∃ U : TopologicalSpace.Opens ℝ, (0 : ℝ) ∈ U ∧ ∃ s : ℝ → ℂ,
      s 0 = wallPoint i u ∧ ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ s U ∧
        ∀ r ∈ U, planar g (s r) = r := by
  obtain ⟨U, hU, h0, s, hs0, hs, hps⟩ :=
    ((planar_regular g).isRegularPoint (wallPoint_zero i u)).exists_contMDiffOn_section
      (planar_smooth g).contMDiff.contMDiffOn isOpen_univ (mem_univ _) (by simp)
  exact ⟨⟨U, hU⟩, wallPoint_zero i u ▸ h0, s, wallPoint_zero i u ▸ hs0, hs, hps⟩

/-- Every vertical wall segment extends smoothly and embeddedly through
both cap junctions, with actual height as parameter (X 1489–1496). -/
theorem exists_smoothWallExtension {g : ℕ} (i : WallLabel g) (u : Circle) :
    ∃ V : TopologicalSpace.Opens ℝ, Icc (-1 : ℝ) 1 ⊆ V ∧ ∃ c : V → Boundary g,
      ContMDiff 𝓘(ℝ) (𝓡 2) ∞ c ∧ IsEmbedding c ∧
        (∀ t, (c t).val.val.2 = t.val) ∧
        (∀ t, |t.val| ≤ 1 → (c t).val.val.1 = wallPoint i u) := by
  obtain ⟨U, h0, s, hs0, hs, hps⟩ := exists_wallCapSection i u
  let V : TopologicalSpace.Opens ℝ :=
    ⟨{t | expNegInvGlue (t ^ 2 - 1) ∈ U}, U.isOpen.preimage
      ((expNegInvGlue.contDiff (n := 1)).continuous.comp (by fun_prop))⟩
  have he (t : V) : equation g (s (expNegInvGlue (t.val ^ 2 - 1)), t.val) = 0 :=
    sub_eq_zero.mpr (hps _ t.property).symm
  let c : V → Boundary g := fun t =>
    ⟨⟨(s (expNegInvGlue (t.val ^ 2 - 1)), t.val), (he t).le⟩,
      (mem_boundary_iff g _).mpr (he t)⟩
  have ht : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞
      (fun t : V => expNegInvGlue (t.val ^ 2 - 1)) :=
    (show ContDiff ℝ ∞ expNegInvGlue from expNegInvGlue.contDiff).contMDiff.comp
      ((contMDiff_subtypeVal.pow 2).sub contMDiff_const)
  have hcA : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ (fun t : V => (c t).val.val) :=
    (hs.comp_contMDiff ht (fun t => t.property)).prodMk_space contMDiff_subtypeVal
  have hc : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ c :=
    contMDiff_iff_comp_subtypeVal_boundary.mpr
      (contMDiffOn_univ.mp ((contMDiffOn_subtypeVal_comp_scalarRegularSublevel_iff
        (equation_regular g) (by simp [Module.finrank_prod]) (by simp)
        (equation_smooth g).contMDiff le_rfl).mp hcA.contMDiffOn))
  refine ⟨V, ?_, c, hc, ?_, fun _ => rfl, ?_⟩
  case refine_2 =>
    exact IsEmbedding.of_comp hc.continuous
      (show Continuous (fun x : Boundary g => x.val.val.2) from by fun_prop)
      (show IsEmbedding (fun t : V => t.val) from IsEmbedding.subtypeVal)
  case refine_1 =>
    exact fun t ht => (show expNegInvGlue (t ^ 2 - 1) ∈ U from by
      simpa only [expNegInvGlue.zero_of_nonpos (show t ^ 2 - 1 ≤ 0 from by
        nlinarith [ht.1, ht.2])] using h0)
  exact fun t ht => (congrArg s (expNegInvGlue.zero_of_nonpos
    (sub_nonpos.mpr ((sq_le_one_iff_abs_le_one t.val).mpr ht)))).trans hs0

/-- The local extension through both cap junctions is a smooth embedding,
with actual height as a smooth inverse coordinate (X 1489–1496). -/
theorem exists_smoothWallEmbedding {g : ℕ} (i : WallLabel g) (u : Circle) :
    ∃ V : TopologicalSpace.Opens ℝ, Icc (-1 : ℝ) 1 ⊆ V ∧ ∃ c : V → Boundary g,
      Manifold.IsSmoothEmbedding 𝓘(ℝ) (𝓡 2) ∞ c ∧
        (∀ t, (c t).val.val.2 = t.val) ∧
        (∀ t, |t.val| ≤ 1 → (c t).val.val.1 = wallPoint i u) := by
  obtain ⟨V, hV, c, hc, he, hh, hv⟩ := exists_smoothWallExtension i u
  have hH : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun x : Boundary g => x.val.val.2) :=
    contDiff_snd.contMDiff.comp ((show ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℂ × ℝ) ∞
      (Subtype.val : Solid g → ℂ × ℝ) from
        contMDiff_subtypeVal_scalarRegularSublevel (equation_regular g)
          (by simp [Module.finrank_prod]) (by simp)
          (equation_smooth g).contMDiff).comp_subtypeVal_boundary)
  refine ⟨V, hV, c, ⟨?_, he⟩, hh, hv⟩
  exact hc.isImmersion_of_isImmersion_comp (IP := 𝓘(ℝ))
    (g := fun x : Boundary g => x.val.val.2) (by simp)
    (fun _ => hH.mdifferentiableAt (by simp)) (by
      simpa only [show (fun x : Boundary g => x.val.val.2) ∘ c =
        (Subtype.val : V → ℝ) from funext hh] using
          (show Manifold.IsImmersion 𝓘(ℝ) 𝓘(ℝ) ∞
            (Subtype.val : V → ℝ) from Manifold.IsImmersion.of_opens V))

end ExoticS4.KnotBar.PlanarHandlebody
