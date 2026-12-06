/-
Relative Morse perturbations on compact cut pieces (F l.587-598, 698-713).
-/
module

public import ExoticS4.Lib.Movie.AmbientLift
public import ExoticS4.Lib.Movie.FramedPerturbation
public import ExoticS4.Lib.Movie.Continuation

/-!
# Relative Morse heights on compact parts of continued sheets

A compact portion of a boundaryless embedded sheet need not itself be boundaryless.
Construct a supported ambient height increment which is Morse on that portion and
realize it on a neighbourhood by an ambient diffeotopy. All protected exterior
points stay fixed. This applies to the actual regular continuation of a framed
surface through its input boundaries, without capping it or choosing a boundary
atlas on its punctured carrier.

The original height must be Morse at protected carrier points. Neither separation
of critical values nor generic projected strata, elementary events, product slabs,
label straightening, or a finite adapted movie follows from this construction.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set Filter TauCeti
open scoped Manifold ContDiff Topology NNReal

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- Morse nondegeneracy on a compact piece is determined by the full source germs,
including at its boundary points (F l.596-598). Pointwise equality on the piece
would not suffice. -/
theorem isMorseOn_of_eventuallyEq {f g : M → ℝ} {K : Set M}
    (hf : IsMorseOn I f K) (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    (heq : ∀ x ∈ K, g =ᶠ[𝓝 x] f) : IsMorseOn I g K := by
  refine isMorseOn_iff_criticalPoints.mpr ⟨hg.contMDiffOn, fun x hx hc => ?_⟩
  exact (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hx
    ((heq x hx).mem_criticalPoints_iff.mp hc)).congr_of_eventuallyEq (heq x hx).symm

/-- F l.587-598, 698-713: perturb a compact portion of an embedded continued
sheet relative to the protected exterior. The source may be noncompact. The final
height is Morse on the portion, using the full continued source germs. -/
theorem exists_relativeEmbeddedMorseOn
    (e : C^∞⟮I, M; 𝓘(ℝ, V), V⟯) (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e)
    (height : V →L[ℝ] ℝ) (v : V) (hv : height v = 1)
    {A : Set M} (hA : IsCompact A) {U : Set V} (hU : IsOpen U)
    (hfC : IsMorseOn I (fun x => height (e x)) (A \ e ⁻¹' U)) :
    ∃ Φ : Diffeotopy 𝓘(ℝ, V) ∞ V, ∃ K : Set V, IsCompact K ∧
      (∀ t, ∀ x ∉ K, Φ (t, x) = x) ∧
      (∀ t, ∀ x ∉ U, Φ (t, x) = x) ∧
      Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ (fun x => Φ.final (e x)) ∧
      IsMorseOn I (fun x => height (Φ.final (e x))) A := by
  let J : ℝ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨δ, k, hδ, hδc, hδs, hδlip, hk, hm⟩ :=
    exists_smallRelativeAmbientMorseOn he
      ⟨fun x => height (e x), height.contDiff.contMDiff.comp e.contMDiff⟩
      hA hU hfC (‖J‖₊ + 1)⁻¹ (by positivity)
  have hsmall : ‖J‖₊ * k < 1 :=
    (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (zero_le : (0 : ℝ≥0) ≤ 1)) (zero_le : 0 ≤ k)).trans_lt
        ((lt_inv_mul_iff₀ (by positivity : (0 : ℝ≥0) < ‖J‖₊ + 1)).mp
          (by simpa only [mul_one] using hk))
  obtain ⟨B, hB, hAB, -⟩ := exists_compact_between
    (hA.image e.contMDiff.continuous) isOpen_univ (subset_univ _)
  obtain ⟨Φ, K, hK, hout, hfix, hΦ⟩ := exists_relativeHeightPerturbation height v hv
    hδ (by simpa only [J, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, Function.comp_def] using J.lipschitzWith.comp hδlip)
    hsmall hδc hU hδs hB
  refine ⟨Φ, K, hK, hout, hfix, isSmoothEmbedding_diffeomorph_comp he Φ.final,
    isMorseOn_of_eventuallyEq hm
      (height.contDiff.contMDiff.comp (Φ.final.contMDiff.comp e.contMDiff)) ?_⟩
  refine fun x hx => Filter.eventuallyEq_of_mem
    ((isOpen_interior.preimage e.contMDiff.continuous).mem_nhds (hAB ⟨x, hx, rfl⟩))
    (fun y hy => ?_)
  simpa only [Diffeotopy.final_apply, Set.Icc.coe_one,
    unitInterval.smoothTransition_one, one_mul, ContMDiffMap.coeFn_mk] using
      hΦ 1 (e y) (interior_subset hy)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- F l.587-598: compactness makes the continued-sheet critical set finite;
nondegeneracy is needed only on the compact portion, not on the whole sheet. -/
theorem finite_criticalPoints_inter_of_isMorseOn {f : M → ℝ} {A : Set M}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hA : IsCompact A) (hm : IsMorseOn I f A) :
    (criticalPoints I f ∩ A).Finite := by
  exact finite_criticalPoints_inter_of_forall_isManifoldNondegenerateCriticalPoint
    (hf.of_le (by simp)) hA fun x hx =>
      (isMorseOn_iff_criticalPoints.mp hm).2 x hx.2 hx.1

namespace RegularContinuation

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W]
  [IsManifold (𝓡 4) ∞ W] {S : SurfaceData W} {hole : Set W}
  (C : RegularContinuation S hole)

/-- The original compact carrier regarded as a portion of its uncut continuation.
Its boundary is retained; the manifold structure belongs to the continued sheet. -/
def portion : Set C.sheet.carrier := Subtype.val ⁻¹' S.carrier

omit [IsManifold (𝓡 4) ∞ W] in
/-- F l.590-598: compactness of the original carrier passes to the portion in the
continued source, without requiring compactness or closedness of that source. -/
theorem isCompact_portion (hcompact : IsCompact S.carrier) : IsCompact C.portion := by
  exact Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hcompact
    (fun x hx => ⟨⟨x, C.cover hx, ((C.carrier_iff x).mp hx).2.1⟩, rfl⟩)

/-- F l.587-598, 698-713: the actual punctured framed carrier admits a relative
ambient Morse perturbation with finitely many critical points, measured using its
original regular continuation through the boundary. Protected collars must lie
outside `U` and their original height must already be Morse. The entire normal
defining germ is transported, with no cap or replacement framing. -/
theorem exists_relativeFramedMorseOn
    {S₄ : SurfaceData E4} {holes : Set E4} (D : RegularContinuation S₄ holes)
    (hcompact : IsCompact S₄.carrier) (height : E4 →L[ℝ] ℝ)
    (v : E4) (hv : height v = 1) {U : Set E4} (hU : IsOpen U)
    (hfC : letI := D.chartedSpace
      IsMorseOn 𝓘(ℝ, Fin 2 → ℝ) (fun x : D.sheet.carrier => height x.val)
        (D.portion \ Subtype.val ⁻¹' U)) :
    letI := D.chartedSpace
    ∃ Φ : Diffeotopy (𝓡 4) ∞ E4, ∃ K : Set E4, IsCompact K ∧
      (∀ t, ∀ x ∉ K, Φ (t, x) = x) ∧
      (∀ t, ∀ x ∉ U, Φ (t, x) = x) ∧
      IsFramedSurface (S₄.map Φ.final.toEquiv) (Φ.final '' holes) ∧
      IsMorseOn 𝓘(ℝ, Fin 2 → ℝ)
        (fun x : D.sheet.carrier => height (Φ.final x.val)) D.portion ∧
      (criticalPoints 𝓘(ℝ, Fin 2 → ℝ)
        (fun x : D.sheet.carrier => height (Φ.final x.val)) ∩ D.portion).Finite ∧
      (∀ x, (S₄.map Φ.final.toEquiv).f (Φ.final x) = S₄.f x) ∧
      ∀ x ∉ U, (S₄.map Φ.final.toEquiv).f x = S₄.f x := by
  let := D.chartedSpace
  have := D.isManifold
  let e : C^∞⟮𝓘(ℝ, Fin 2 → ℝ), D.sheet.carrier; 𝓡 4, E4⟯ :=
    ⟨Subtype.val, D.isSmoothEmbedding.isImmersion.contMDiff⟩
  obtain ⟨Φ, K, hK, hout, hfix, -, hm⟩ := exists_relativeEmbeddedMorseOn e
    D.isSmoothEmbedding height v hv (D.isCompact_portion hcompact) hU hfC
  refine ⟨Φ, K, hK, hout, hfix, (D.isFramedSurface hcompact.isClosed).map Φ.final,
    hm, finite_criticalPoints_inter_of_isMorseOn
      (height.contDiff.contMDiff.comp (Φ.final.contMDiff.comp e.contMDiff))
      (D.isCompact_portion hcompact) hm,
    fun x => congrArg S₄.f (Φ.final.symm_apply_apply x), ?_⟩
  intro x hx
  have hfx : Φ.final x = x := by simpa only [Diffeotopy.final_apply] using hfix 1 x hx
  exact congrArg S₄.f ((congrArg Φ.final.symm hfx).symm.trans
    (Φ.final.symm_apply_apply x))

end RegularContinuation

end ExoticS4.Movie
