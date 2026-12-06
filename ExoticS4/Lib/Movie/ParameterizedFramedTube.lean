/-
Framed tubes inside prescribed open neighbourhoods (F l.587–598).
-/
module

public import ExoticS4.Lib.Movie.FramedTube
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# Framed tubes over open height windows

The parameter may be an open height window. The original normal map need only
be smooth on the prescribed ambient neighbourhood, and the constructed inverse
remains inside that neighbourhood. Before inversion the tubular retraction is
corrected to retain the actual parameter, including away from the zero section.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Function TauCeti
open scoped Manifold ContDiff Topology

variable {E H B EP HP P F V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  [TopologicalSpace.PseudoMetrizableSpace B] [Nonempty B]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  [T2Space P] [SecondCountableTopology P] [Nonempty P]
  [TopologicalSpace.PseudoMetrizableSpace P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- F l.587–598: construct the original-normal tube over an arbitrary smooth
parameter manifold, inside a prescribed open neighbourhood. In particular the
parameter can be a padded open height window; no global-in-height embedding or
normal smoothness is assumed. The entire parameter is retained off the sheet. -/
theorem exists_parameterFramedTubeOn {q : P × B → V} {N : P × V → F}
    (hq : Manifold.IsSmoothEmbedding (IP.prod I) (IP.prod 𝓘(ℝ, V)) ∞
      (fun p => (p.1, q p))) {O : Set (P × V)} (hO : IsOpen O)
    (hqO : ∀ p, (p.1, q p) ∈ O)
    (hN : ContMDiffOn (IP.prod 𝓘(ℝ, V)) 𝓘(ℝ, F) ∞ N O)
    (hzero : ∀ p, N (p.1, q p) = 0)
    (hreg : ∀ p, IsRegularPoint (IP.prod 𝓘(ℝ, V)) 𝓘(ℝ, F) N (p.1, q p))
    (hdim : Module.finrank ℝ E + Module.finrank ℝ F = Module.finrank ℝ V) :
    ∃ W : TopologicalSpace.Opens (P × V), (W : Set (P × V)) ⊆ O ∧
      ∃ Φ : PartialDiffeomorph (IP.prod 𝓘(ℝ, V)) ((IP.prod I).prod 𝓘(ℝ, F))
          W ((P × B) × F) ∞,
        (∀ p, (p, (0 : F)) ∈ Φ.target) ∧
        (∀ p ∈ Φ.target, (Φ.symm p : P × V).1 = p.1.1 ∧
          N (Φ.symm p : P × V) = p.2) ∧
        ∀ p, (Φ.symm (p, 0) : P × V) = (p.1, q p) := by
  obtain ⟨W, hW, hqW, hWO, r, hr, hrq⟩ :=
    (SmoothEmbedding.ofIsSmoothEmbedding
      (fun p : P × B => (p.1, q p)) hq).exists_contMDiffOn_retraction
      hO (by simpa using range_subset_iff.mpr hqO)
  have hqW' (p : P × B) : (p.1, q p) ∈ W := by
    simpa using hqW (mem_range_self p)
  have hrq' (p : P × B) : r (p.1, q p) = p := by simpa using hrq p
  obtain ⟨Φ, -, htarget, hΦ, hnormal, hcore⟩ := exists_framedTube_of_retraction
    (hq.codRestrict (⟨W, hW⟩ : TopologicalSpace.Opens (P × V)) hqW')
    ((contMDiff_fst.comp contMDiff_subtypeVal).prodMk
      (contMDiff_snd.comp (hr.comp_contMDiff contMDiff_subtypeVal (fun y => y.property))))
    (fun p => by simp only [comp_apply, hrq' p])
    (hN.comp_contMDiff contMDiff_subtypeVal (fun y => hWO y.property)) hzero
    (fun p => IsRegularPoint.comp (f := N) (g := Subtype.val)
      (hreg p) (isRegularPoint_subtype_val _))
    (by simpa only [Module.finrank_prod, add_assoc] using
      congrArg (Module.finrank ℝ EP + ·) hdim)
  refine ⟨⟨W, hW⟩, hWO, Φ, htarget, fun p hp => ⟨?_, hnormal p hp⟩,
    fun p => congrArg Subtype.val (hcore p)⟩
  simpa only [PartialDiffeomorph.coe_toPartialEquiv_symm, hΦ, comp_apply] using
    congrArg (fun z : (P × B) × F => z.1.1) (Φ.right_inv hp)

end ExoticS4.Movie
