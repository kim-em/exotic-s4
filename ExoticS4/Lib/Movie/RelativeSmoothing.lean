/-
Relative smooth approximation for link diagram constructions (F l.582–586, 596–601).
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Smoothing
public import TauCeti.Geometry.Manifold.ContMDiffMap.Extension

/-!
# Smoothing while preserving prescribed germs

A vector-valued `C^N` map, smooth on a neighbourhood of a compact protected set,
admits smooth approximants in every weak Whitney neighbourhood which agree with
the original on an open neighbourhood of that set. In particular `N = 1` controls
the first derivatives, unlike uniform approximation of a continuous polygon.

This is the relative analytic approximation step for F l.582–586 and 596–601.
Embedding stability and framing transport are separate from this theorem. A
piecewise linear polygon is not a `C¹` input to this result.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Function Topology TauCeti
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {N : ℕ∞}

/-- F l.582–586, 596–601: arbitrary-order smooth approximation relative to an
entire neighbourhood of a compact protected set. At `N = 1`, the neighbourhood
is in the `C¹` weak Whitney topology, so coordinate derivatives are controlled. -/
theorem exists_relativeSmoothApproximation
    (f : C^N⟮I, M; 𝓘(ℝ, F), F⟯) {P O : Set M}
    (hP : IsCompact P) (hO : IsOpen O) (hPO : P ⊆ O)
    (hfO : ContMDiffOn I 𝓘(ℝ, F) ∞ f O)
    {W : Set C^N⟮I, M; 𝓘(ℝ, F), F⟯} (hW : W ∈ 𝓝 f) :
    ∃ g : C^N⟮I, M; 𝓘(ℝ, F), F⟯, ContMDiff I 𝓘(ℝ, F) ∞ g ∧ g ∈ W ∧
      ∃ V : Set M, IsOpen V ∧ P ⊆ V ∧ EqOn g f V := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨K, hK, hPK, hKO⟩ := exists_compact_between hP hO hPO
  obtain ⟨ρ, hρ, -, hsupp, hone⟩ :=
    hK.isClosed.exists_contMDiff_tsupport_subset_eq_one_iff (I := I) hO hKO
  let A : C^N⟮I, M; 𝓘(ℝ, F →L[ℝ] F), F →L[ℝ] F⟯ :=
    ⟨fun x => (1 - ρ x) • ContinuousLinearMap.id ℝ F,
      (contMDiff_const.sub hρ).smul contMDiff_const |>.of_le (by simp)⟩
  let T : C^N⟮I, M; 𝓘(ℝ, F), F⟯ → C^N⟮I, M; 𝓘(ℝ, F), F⟯ :=
    fun g => f + ContMDiffMap.clmApplyLinearMap A (g - f)
  have hT : Continuous T := continuous_const.add
    ((ContMDiffMap.continuous_clmApplyLinearMap A).comp (continuous_id.sub continuous_const))
  have hTf : T f = f := by simp [T]
  obtain ⟨g, hg, hgW⟩ := (ContMDiffMap.dense_setOf_contMDiff (I := I) (M := M) (F := F)
    (N := N)).inter_nhds_nonempty (hT.continuousAt.preimage_mem_nhds (hTf.symm ▸ hW))
  have hformula : (T g : M → F) = fun x => ρ x • f x + (1 - ρ x) • g x := by
    funext x
    rw [show (T g) x = f x + ContMDiffMap.clmApplyLinearMap A (g - f) x from rfl,
      ContMDiffMap.clmApplyLinearMap_apply]
    change f x + (1 - ρ x) • (g x - f x) = _
    simp [smul_sub, sub_smul]
    abel
  refine ⟨T g, ?_, hgW, interior K, isOpen_interior, hPK, ?_⟩
  · rw [hformula]
    exact (hfO.contMDiff_smul_of_tsupport_subset hO hρ.contMDiffOn hsupp).add
      ((contMDiff_const.sub hρ).smul hg)
  · intro x hx
    simp only [congrFun hformula x, (hone x).mp (interior_subset hx),
      one_smul, sub_self, zero_smul, add_zero]

end ExoticS4.Movie
