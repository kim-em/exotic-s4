/-
Relative ambient realization of distinct Morse heights (F l.587-598).
-/
module

public import ExoticS4.Lib.Movie.CriticalHeights

/-!
# Ambient motions separating critical heights

The actual ambient motion is uniformly small, compactly supported, and fixes the
protected exterior. The full framed defining germ is transported by its inverse.
The source is the boundaryless continued sheet; its compact portion may have cuts.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set Filter Function TauCeti
open scoped Manifold ContDiff Topology NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [CompleteSpace V]

omit [FiniteDimensional ℝ V] in
/-- F l.587-598: the supported small-displacement path is itself an ambient
smooth diffeotopy, with its formula on the whole ambient space. -/
theorem exists_displacementDiffeotopy {u : V → V} {k : ℝ≥0}
    (hu : ContDiff ℝ ∞ u) (hlip : LipschitzWith k u) (hk : k < 1) :
    ∃ Φ : Diffeotopy 𝓘(ℝ, V) ∞ V, ∀ t y,
      Φ (t, y) = y + Real.smoothTransition (t : ℝ) • u y := by
  have hw (t : ℝ) : ‖Real.smoothTransition t‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg t)] using
      Real.smoothTransition.le_one t
  let H (t : ℝ) : V ≃ₜ V := hlip.idAddSmulHomeomorph hk (Real.smoothTransition t) (hw t)
  have hinv : ContDiff ℝ ∞ (fun p : ℝ × V => (H p.1).symm p.2) :=
    contDiff_iff_contDiffAt.mpr fun _ => hlip.contDiffAt_idAddSmulHomeomorph_symm hk
      Real.smoothTransition.contDiff hw isOpen_univ hu.contDiffOn (by simp) (mem_univ _)
  let F : (unitInterval × V) ≃ (unitInterval × V) := {
    toFun := fun p => (p.1, H p.1 p.2)
    invFun := fun p => (p.1, (H p.1).symm p.2)
    left_inv := fun p => Prod.ext rfl ((H p.1).symm_apply_apply p.2)
    right_inv := fun p => Prod.ext rfl ((H p.1).apply_symm_apply p.2) }
  have htime : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, V)) 𝓘(ℝ) ∞
      (fun p : unitInterval × V => (p.1 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_fst
  have hF : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, V)) ((𝓡∂ 1).prod 𝓘(ℝ, V)) ∞ F := by
    simpa only [F, H, Equiv.coe_fn_mk, LipschitzWith.coe_idAddSmulHomeomorph,
      comp_def, Pi.add_apply, Pi.smul_apply'] using
      contMDiff_fst.prodMk (contMDiff_snd.add
        ((Real.smoothTransition.contDiff.contMDiff.comp htime).smul
          (hu.contMDiff.comp contMDiff_snd)))
  have hFi : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, V)) ((𝓡∂ 1).prod 𝓘(ℝ, V)) ∞ F.symm :=
    contMDiff_fst.prodMk (hinv.contMDiff.comp (htime.prodMk_space contMDiff_snd))
  let Φ : Diffeotopy 𝓘(ℝ, V) ∞ V := {
    toDiffeomorph := { toEquiv := F, contMDiff_toFun := hF, contMDiff_invFun := hFi }
    fst_apply := fun _ => rfl
    snd_apply_zero' := fun y => by
      simp [← Diffeomorph.coe_toEquiv, F, H, LipschitzWith.coe_idAddSmulHomeomorph] }
  exact ⟨Φ, fun t y => by
    simp only [Φ, ← Diffeomorph.coe_toEquiv, F, H,
      Equiv.coe_fn_mk, LipschitzWith.coe_idAddSmulHomeomorph]⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]

/-- F l.587-598, 698-713: an arbitrarily small compactly supported ambient
motion separates the finite Morse heights on a compact piece of a continued
sheet, fixes its protected regular exterior, and avoids specified cut heights. -/
theorem exists_relativeEmbeddedDistinctHeights
    (e : C^∞⟮I, M; 𝓘(ℝ, V), V⟯) (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e)
    (height : V →L[ℝ] ℝ) (v : V) (hv : height v = 1)
    {A : Set M} (hA : IsCompact A)
    (hm : IsMorseOn I (fun x => height (e x)) A)
    {U : Set V} (hU : IsOpen U)
    (hregular : criticalPoints I (fun x => height (e x)) ∩ A ⊆ e ⁻¹' U)
    {cuts : Set ℝ} (hcuts : cuts.Finite) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ Φ : Diffeotopy 𝓘(ℝ, V) ∞ V, ∃ K : Set V, IsCompact K ∧ K ⊆ U ∧
      (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧
      (∀ t, ∀ y ∉ U, Φ (t, y) = y) ∧
      (∀ t y, ‖Φ (t, y) - y‖ < ε) ∧
      IsMorseOn I (fun x => height (Φ.final (e x))) A ∧
      criticalPoints I (fun x => height (Φ.final (e x))) ∩ A =
        criticalPoints I (fun x => height (e x)) ∩ A ∧
      InjOn (fun x => height (Φ.final (e x)))
        (criticalPoints I (fun x => height (Φ.final (e x))) ∩ A) ∧
      (∀ x ∈ criticalPoints I (fun x => height (Φ.final (e x))) ∩ A,
        height (Φ.final (e x)) ∉ cuts) := by
  let f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ :=
    ⟨fun x => height (e x), height.contDiff.contMDiff.comp e.contMDiff⟩
  let J : ℝ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let C : ℝ≥0 := ‖J‖₊ + 1
  let η : ℝ≥0 := min (ε / C) C⁻¹
  have hC : 0 < C := by positivity
  obtain ⟨δ, k, hδ, hδc, hδs, hlip, hk, hnorm, hm', hcrit, hinj, havoid, -⟩ :=
    exists_smallAmbientDistinctHeights he f hA hm hU hregular hcuts η (by positivity)
  have hsmall : ‖J‖₊ * k < 1 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (zero_le : (0 : ℝ≥0) ≤ 1))
      (zero_le : 0 ≤ k)).trans_lt ((lt_inv_mul_iff₀ hC).mp
        (by simpa only [mul_one] using hk.trans_le (min_le_right (ε / C) C⁻¹)))
  obtain ⟨Φ, hΦ⟩ := exists_displacementDiffeotopy (u := fun y => δ y • v)
    (by simpa only [Pi.smul_def'] using hδ.smul (contDiff_const (c := v)))
    (by simpa only [J, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, comp_def] using J.lipschitzWith.comp hlip) hsmall
  have hfix (t : unitInterval) (y : V) (hy : y ∉ tsupport δ) : Φ (t, y) = y := by
    simp only [hΦ, image_eq_zero_of_notMem_tsupport hy, zero_smul, smul_zero, add_zero]
  have hheight : (fun x => height (Φ.final (e x))) = (fun x => f x + δ (e x)) := by
    funext x
    simp only [Diffeotopy.final_apply, hΦ, Set.Icc.coe_one, Real.smoothTransition.one,
      one_smul, map_add, map_smul, hv, smul_eq_mul, mul_one, f, ContMDiffMap.coeFn_mk]
  have hη : C * η ≤ ε := by
    simpa only [mul_comm] using (le_div_iff₀ hC).mp (min_le_left (ε / C) C⁻¹)
  have hsize (y : V) : ‖δ y • v‖ < ε := by
    calc
      ‖δ y • v‖ = ‖J (δ y)‖ := by simp only [J, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply]
      _ ≤ ‖J‖ * ‖δ y‖ := J.le_opNorm _
      _ ≤ (C : ℝ) * ‖δ y‖ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast
          (le_add_of_nonneg_right (zero_le : (0 : ℝ≥0) ≤ 1) : ‖J‖₊ ≤ C))
        (norm_nonneg _)
      _ < (C : ℝ) * η := mul_lt_mul_of_pos_left (hnorm y) (by exact_mod_cast hC)
      _ ≤ ε := by exact_mod_cast hη
  have hcrit' : criticalPoints I (fun x => height (Φ.final (e x))) ∩ A =
      criticalPoints I (fun x => height (e x)) ∩ A :=
    (congrArg (fun h => criticalPoints I h ∩ A) hheight).trans hcrit
  refine ⟨Φ, tsupport δ, hδc, hδs, hfix,
    fun t y hy => hfix t y (fun hs => hy (hδs hs)), fun t y => ?_,
    hheight.symm ▸ hm', hcrit', ?_,
    fun x hx => (congrFun hheight x).symm ▸ havoid x (hcrit' ▸ hx)⟩
  · calc
      ‖Φ (t, y) - y‖ = ‖Real.smoothTransition (t : ℝ) • (δ y • v)‖ := by
        simp only [hΦ, add_sub_cancel_left]
      _ ≤ ‖δ y • v‖ := (norm_smul_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (by
          simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)] using
            Real.smoothTransition.le_one (t : ℝ)))
      _ < ε := hsize y
  · simpa only [hheight, hcrit] using hinj

namespace RegularContinuation

/-- F l.587-598, 698-713: the actual compact punctured framed carrier admits
an arbitrarily small relative ambient motion separating its Morse heights and
avoiding all specified boundary/cut heights. The full defining germ, holes and
normal framing are transported together. Protected collars must be regular and
contained in the fixed exterior; no projection genericity is asserted. -/
theorem exists_relativeFramedDistinctHeights
    {S : SurfaceData E4} {holes : Set E4} (D : RegularContinuation S holes)
    (hcompact : IsCompact S.carrier) (height : E4 →L[ℝ] ℝ)
    (v : E4) (hv : height v = 1) {U : Set E4} (hU : IsOpen U)
    (hm : letI := D.chartedSpace
      IsMorseOn 𝓘(ℝ, Fin 2 → ℝ) (fun x : D.sheet.carrier => height x.val) D.portion)
    (hregular : letI := D.chartedSpace
      criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (fun x : D.sheet.carrier => height x.val) ∩ D.portion ⊆
        Subtype.val ⁻¹' U)
    {cuts : Set ℝ} (hcuts : cuts.Finite) (ε : ℝ≥0) (hε : 0 < ε) :
    letI := D.chartedSpace
    ∃ Φ : Diffeotopy (𝓡 4) ∞ E4, ∃ K : Set E4, IsCompact K ∧ K ⊆ U ∧
      (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧
      (∀ t, ∀ y ∉ U, Φ (t, y) = y) ∧
      (∀ t y, ‖Φ (t, y) - y‖ < ε) ∧
      IsFramedSurface (S.map Φ.final.toEquiv) (Φ.final '' holes) ∧
      IsMorseOn 𝓘(ℝ, Fin 2 → ℝ)
        (fun x : D.sheet.carrier => height (Φ.final x.val)) D.portion ∧
      (criticalPoints 𝓘(ℝ, Fin 2 → ℝ)
        (fun x : D.sheet.carrier => height (Φ.final x.val)) ∩ D.portion).Finite ∧
      InjOn (fun x : D.sheet.carrier => height (Φ.final x.val))
        (criticalPoints 𝓘(ℝ, Fin 2 → ℝ)
          (fun x : D.sheet.carrier => height (Φ.final x.val)) ∩ D.portion) ∧
      (∀ x ∈ criticalPoints 𝓘(ℝ, Fin 2 → ℝ)
        (fun x : D.sheet.carrier => height (Φ.final x.val)) ∩ D.portion,
        height (Φ.final x.val) ∉ cuts) ∧
      (∀ x, (S.map Φ.final.toEquiv).f (Φ.final x) = S.f x) ∧
      ∀ x ∉ U, (S.map Φ.final.toEquiv).f x = S.f x := by
  let := D.chartedSpace
  have := D.isManifold
  let e : C^∞⟮𝓘(ℝ, Fin 2 → ℝ), D.sheet.carrier; 𝓡 4, E4⟯ :=
    ⟨Subtype.val, D.isSmoothEmbedding.isImmersion.contMDiff⟩
  obtain ⟨Φ, K, hK, hKU, hout, hfix, hsmall, hm', -, hinj, hcuts'⟩ :=
    exists_relativeEmbeddedDistinctHeights e D.isSmoothEmbedding height v hv
      (D.isCompact_portion hcompact) hm hU hregular hcuts ε hε
  refine ⟨Φ, K, hK, hKU, hout, hfix, hsmall,
    (D.isFramedSurface hcompact.isClosed).map Φ.final, hm',
    finite_criticalPoints_inter_of_isMorseOn
      (height.contDiff.contMDiff.comp (Φ.final.contMDiff.comp e.contMDiff))
      (D.isCompact_portion hcompact) hm', hinj, hcuts',
    fun x => congrArg S.f (Φ.final.symm_apply_apply x), ?_⟩
  intro x hx
  have hfx : Φ.final x = x := by simpa only [Diffeotopy.final_apply] using hfix 1 x hx
  exact congrArg S.f ((congrArg Φ.final.symm hfx).symm.trans (Φ.final.symm_apply_apply x))

end RegularContinuation

end ExoticS4.Movie
