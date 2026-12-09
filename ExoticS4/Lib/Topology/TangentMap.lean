/-
Continuity of the tangent prolongation in the weak Whitney topology.
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Analysis.Calculus.IteratedFDeriv.Bilinear.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Continuity of the tangent prolongation

For smooth maps between manifolds with corners, `f ↦ Tf` is continuous for the weak Whitney
topologies (`ExoticS4.continuous_smoothTangentMap`). In tangent-bundle charts `Tf` reads
`(z, v) ↦ (φ z, Dφ(z) v)` for the coordinate expression `φ` of `f`
(`ExoticS4.extChartAt_tangentMap_extChartAt_symm`), so its order-`m` chart derivatives are
controlled by those of `f` through order `m + 1`
(`ExoticS4.norm_iteratedFDerivWithin_tangentCoord_sub_le`). These converge uniformly on compact
subsets of chart targets for maps near a given one. This is the input to F l.391–398.
-/

@[expose] public noncomputable section

open Set Filter Bundle
open scoped Manifold Topology ContDiff TauCeti.ManifoldWeakWhitney

namespace ExoticS4

section Analytic

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Derivatives within `Prod.fst ⁻¹' S` of maps depending on the first coordinate only are
controlled by the derivatives within `S`. -/
theorem norm_iteratedFDerivWithin_comp_fst_sub_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {S : Set E} (hS : UniqueDiffOn 𝕜 S) {g₁ g₂ : E → G} {i : ℕ}
    (hg₁ : ContDiffOn 𝕜 i g₁ S) (hg₂ : ContDiffOn 𝕜 i g₂ S) {w : E × E} (hw : w.1 ∈ S) :
    ‖iteratedFDerivWithin 𝕜 i (fun y : E × E ↦ g₁ y.1) (Prod.fst ⁻¹' S) w -
        iteratedFDerivWithin 𝕜 i (fun y : E × E ↦ g₂ y.1) (Prod.fst ⁻¹' S) w‖ ≤
      ‖iteratedFDerivWithin 𝕜 i g₁ S w.1 - iteratedFDerivWithin 𝕜 i g₂ S w.1‖ := by
  have hD : UniqueDiffOn 𝕜 (Prod.fst ⁻¹' S : Set (E × E)) := by
    simpa only [← prod_univ] using hS.prod uniqueDiffOn_univ
  have h₁ := (ContinuousLinearMap.fst 𝕜 E E).iteratedFDerivWithin_comp_right hg₁ hS hD hw le_rfl
  have h₂ := (ContinuousLinearMap.fst 𝕜 E E).iteratedFDerivWithin_comp_right hg₂ hS hD hw le_rfl
  have hsub : (iteratedFDerivWithin 𝕜 i g₁ S w.1).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.fst 𝕜 E E) -
      (iteratedFDerivWithin 𝕜 i g₂ S w.1).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.fst 𝕜 E E) =
      (iteratedFDerivWithin 𝕜 i g₁ S w.1 -
        iteratedFDerivWithin 𝕜 i g₂ S w.1).compContinuousLinearMap
          (fun _ ↦ ContinuousLinearMap.fst 𝕜 E E) := by
    ext; simp
  change ‖iteratedFDerivWithin 𝕜 i (g₁ ∘ ContinuousLinearMap.fst 𝕜 E E)
      (ContinuousLinearMap.fst 𝕜 E E ⁻¹' S) w -
    iteratedFDerivWithin 𝕜 i (g₂ ∘ ContinuousLinearMap.fst 𝕜 E E)
      (ContinuousLinearMap.fst 𝕜 E E ⁻¹' S) w‖ ≤ _
  rw [h₁, h₂, ContinuousLinearMap.coe_fst', hsub]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ ContinuousLinearMap.norm_fst_le ..

/-- The order-`m` derivative of `(z, v) ↦ (Φ z, DΦ(z) v)` within `S × E` is controlled by the
derivatives of `Φ` through order `m + 1` within `S`. -/
theorem norm_iteratedFDerivWithin_tangentCoord_sub_le {S : Set E} (hS : UniqueDiffOn 𝕜 S)
    {Φ₁ Φ₂ : E → F} {m : ℕ} (h₁ : ContDiffOn 𝕜 (m + 1 : ℕ) Φ₁ S)
    (h₂ : ContDiffOn 𝕜 (m + 1 : ℕ) Φ₂ S) {w : E × E} (hw : w.1 ∈ S) :
    ‖iteratedFDerivWithin 𝕜 m (fun y : E × E ↦ (Φ₁ y.1, fderivWithin 𝕜 Φ₁ S y.1 y.2))
          (Prod.fst ⁻¹' S) w -
        iteratedFDerivWithin 𝕜 m (fun y : E × E ↦ (Φ₂ y.1, fderivWithin 𝕜 Φ₂ S y.1 y.2))
          (Prod.fst ⁻¹' S) w‖ ≤
      (1 + 2 ^ m * ∑ i ∈ Finset.range (m + 1),
          ‖iteratedFDerivWithin 𝕜 i (Prod.snd : E × E → E) (Prod.fst ⁻¹' S) w‖) *
        ∑ j ∈ Finset.range (m + 2),
          ‖iteratedFDerivWithin 𝕜 j Φ₁ S w.1 - iteratedFDerivWithin 𝕜 j Φ₂ S w.1‖ := by
  set D : Set (E × E) := Prod.fst ⁻¹' S
  have hD : UniqueDiffOn 𝕜 D := by
    simpa only [D, ← prod_univ] using hS.prod uniqueDiffOn_univ
  have hwD : w ∈ D := hw
  have hfstD : MapsTo Prod.fst D S := fun _ h ↦ h
  set Δ := ∑ j ∈ Finset.range (m + 2),
    ‖iteratedFDerivWithin 𝕜 j Φ₁ S w.1 - iteratedFDerivWithin 𝕜 j Φ₂ S w.1‖
  set N := ∑ i ∈ Finset.range (m + 1), ‖iteratedFDerivWithin 𝕜 i (Prod.snd : E × E → E) D w‖
  have hΔ (j : ℕ) (hj : j ≤ m + 1) :
      ‖iteratedFDerivWithin 𝕜 j Φ₁ S w.1 - iteratedFDerivWithin 𝕜 j Φ₂ S w.1‖ ≤ Δ :=
    Finset.single_le_sum (f := fun j ↦
      ‖iteratedFDerivWithin 𝕜 j Φ₁ S w.1 - iteratedFDerivWithin 𝕜 j Φ₂ S w.1‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.2 (by omega))
  have hN (i : ℕ) (hi : i ≤ m) : ‖iteratedFDerivWithin 𝕜 i (Prod.snd : E × E → E) D w‖ ≤ N :=
    Finset.single_le_sum (f := fun i ↦ ‖iteratedFDerivWithin 𝕜 i (Prod.snd : E × E → E) D w‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.2 (by omega))
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hΔ0 : 0 ≤ Δ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hle : (m : WithTop ℕ∞) + 1 ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast le_rfl
  have hm : (m : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_succ m
  -- the two coordinate functions of each representative
  have hA₁ : ContDiffOn 𝕜 m (fderivWithin 𝕜 Φ₁ S) S := h₁.fderivWithin hS hle
  have hA₂ : ContDiffOn 𝕜 m (fderivWithin 𝕜 Φ₂ S) S := h₂.fderivWithin hS hle
  have hP₁ : ContDiffOn 𝕜 m (fun y : E × E ↦ Φ₁ y.1) D :=
    (h₁.of_le hm).comp contDiffOn_fst hfstD
  have hP₂ : ContDiffOn 𝕜 m (fun y : E × E ↦ Φ₂ y.1) D :=
    (h₂.of_le hm).comp contDiffOn_fst hfstD
  have hQ₁ : ContDiffOn 𝕜 m (fun y : E × E ↦ fderivWithin 𝕜 Φ₁ S y.1) D :=
    hA₁.comp contDiffOn_fst hfstD
  have hQ₂ : ContDiffOn 𝕜 m (fun y : E × E ↦ fderivWithin 𝕜 Φ₂ S y.1) D :=
    hA₂.comp contDiffOn_fst hfstD
  have hsnd : ContDiffOn 𝕜 m (Prod.snd : E × E → E) D := contDiffOn_snd
  set B := ContinuousLinearMap.id 𝕜 (E →L[𝕜] F)
  have hR₁ : ContDiffOn 𝕜 m (fun y : E × E ↦ B (fderivWithin 𝕜 Φ₁ S y.1) y.2) D :=
    B.isBoundedBilinearMap.contDiff.comp_contDiffOn (hQ₁.prodMk hsnd)
  have hR₂ : ContDiffOn 𝕜 m (fun y : E × E ↦ B (fderivWithin 𝕜 Φ₂ S y.1) y.2) D :=
    B.isBoundedBilinearMap.contDiff.comp_contDiffOn (hQ₂.prodMk hsnd)
  have hpair₁ := iteratedFDerivWithin_prodMk (hP₁ w hwD) (hR₁ w hwD) hD hwD le_rfl
  have hpair₂ := iteratedFDerivWithin_prodMk (hP₂ w hwD) (hR₂ w hwD) hD hwD le_rfl
  change ‖iteratedFDerivWithin 𝕜 m
      (fun y : E × E ↦ (Φ₁ y.1, B (fderivWithin 𝕜 Φ₁ S y.1) y.2)) D w -
    iteratedFDerivWithin 𝕜 m
      (fun y : E × E ↦ (Φ₂ y.1, B (fderivWithin 𝕜 Φ₂ S y.1) y.2)) D w‖ ≤ _
  rw [hpair₁, hpair₂]
  -- first coordinate
  have hfirst := norm_iteratedFDerivWithin_comp_fst_sub_le hS (h₁.of_le hm) (h₂.of_le hm) hw
  -- second coordinate
  have hδ₁ (i : ℕ) (hi : i ≤ m) :
      ‖iteratedFDerivWithin 𝕜 i (fun y : E × E ↦ fderivWithin 𝕜 Φ₁ S y.1) D w -
        iteratedFDerivWithin 𝕜 i (fun y : E × E ↦ fderivWithin 𝕜 Φ₂ S y.1) D w‖ ≤ Δ := by
    have hi' : (i : WithTop ℕ∞) ≤ m := by exact_mod_cast hi
    refine (norm_iteratedFDerivWithin_comp_fst_sub_le hS (hA₁.of_le hi') (hA₂.of_le hi')
      hw).trans ?_
    refine le_trans (le_of_eq ?_) (hΔ (i + 1) (by omega))
    rw [iteratedFDerivWithin_succ_eq_comp_right hS hw,
      iteratedFDerivWithin_succ_eq_comp_right hS hw, Function.comp_apply, Function.comp_apply,
      ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
  have hsecond := B.norm_iteratedFDerivWithin_sub_le_of_bilinear hD hwD hQ₁ hQ₂ hsnd hsnd hδ₁ hN
    (M := ∑ i ∈ Finset.range (m + 1),
      ‖iteratedFDerivWithin 𝕜 i (fun y : E × E ↦ fderivWithin 𝕜 Φ₂ S y.1) D w‖)
    (fun i hi ↦ Finset.single_le_sum (f := fun i ↦
      ‖iteratedFDerivWithin 𝕜 i (fun y : E × E ↦ fderivWithin 𝕜 Φ₂ S y.1) D w‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.2 (by omega)))
    (δ₂ := 0) (fun _ _ ↦ by simp)
  have hB : ‖B‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hsecond' : ‖iteratedFDerivWithin 𝕜 m
        (fun y : E × E ↦ B (fderivWithin 𝕜 Φ₁ S y.1) y.2) D w -
      iteratedFDerivWithin 𝕜 m (fun y : E × E ↦ B (fderivWithin 𝕜 Φ₂ S y.1) y.2) D w‖ ≤
      2 ^ m * N * Δ := by
    refine hsecond.trans ?_
    simp only [mul_zero, add_zero]
    calc ‖B‖ * 2 ^ m * (Δ * N) ≤ 1 * 2 ^ m * (Δ * N) := by gcongr
      _ = 2 ^ m * N * Δ := by ring
  have hprod : ∀ (a₁ a₂ : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E × E) F)
      (b₁ b₂ : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E × E) F),
      a₁.prod b₁ - a₂.prod b₂ = (a₁ - a₂).prod (b₁ - b₂) := by
    intros; ext <;> simp
  rw [hprod, ContinuousMultilinearMap.opNorm_prod]
  refine max_le ?_ ?_
  · refine (hfirst.trans (hΔ m (by omega))).trans ?_
    nlinarith [mul_nonneg (mul_nonneg (pow_nonneg (zero_le_two (α := ℝ)) m) hN0) hΔ0]
  · refine hsecond'.trans ?_
    nlinarith [hΔ0]

end Analytic

section Chart

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- **The tangent map in tangent-bundle charts.** If `f` is visible in the chart at `q.proj` at
a point with coordinates `w.1` in the chart at `p.proj`, the tangent map of `f` reads
`(z, v) ↦ (φ z, Dφ(z) v)` in the tangent-bundle charts at `p` and `q`, where `φ` is the coordinate
expression of `f` and the derivative is taken within `range I`, including at boundary points. -/
theorem extChartAt_tangentMap_extChartAt_symm {f : M → M'} (hf : MDifferentiable I I' f)
    (p : TangentBundle I M) (q : TangentBundle I' M') {w : E × E}
    (hw : w ∈ (extChartAt I.tangent p).target)
    (hfw : f ((extChartAt I p.proj).symm w.1) ∈ (extChartAt I' q.proj).source) :
    extChartAt I'.tangent q (tangentMap I I' f ((extChartAt I.tangent p).symm w)) =
      ((extChartAt I' q.proj ∘ f ∘ (extChartAt I p.proj).symm) w.1,
        fderivWithin 𝕜 (extChartAt I' q.proj ∘ f ∘ (extChartAt I p.proj).symm) (range I) w.1
          w.2) := by
  set b := (extChartAt I.tangent p).symm w
  have ha : b.proj = (extChartAt I p.proj).symm w.1 := proj_extChartAt_symm p hw
  obtain ⟨hbase, hsnd⟩ := TauCeti.Manifold.extChartAt_tangent_symm_mem_baseSet_and_snd p hw
  have hz : w.1 ∈ (extChartAt I p.proj).target := fst_mem_extChartAt_target p hw
  have hfa : f b.proj ∈ (chartAt H' q.proj).source := by
    rw [ha]; simpa [extChartAt_source] using hfw
  have hbase' : f b.proj ∈ (trivializationAt E' (TangentSpace I') q.proj).baseSet := by
    simpa using hfa
  have hachart : b.proj ∈ (chartAt H p.proj).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hbase
  have hw1 : extChartAt I p.proj b.proj = w.1 := by
    rw [ha]; exact (extChartAt I p.proj).right_inv hz
  -- the fibre coordinate of `b` is the inverse chart derivative applied to `w.2`
  have hbsnd :
      b.snd = mfderivWithin 𝓘(𝕜, E) I (extChartAt I p.proj).symm (range I) w.1 w.2 := by
    have h1 := (trivializationAt E (TangentSpace I) p.proj).symm_apply_apply_mk hbase b.snd
    rw [← hsnd, ← hw1, ← TangentBundle.symmL_trivializationAt hachart]
    exact ((Trivialization.symmL_apply _ hbase _).trans h1).symm
  have hTf : tangentMap I I' f b = ⟨f b.proj, mfderiv I I' f b.proj b.snd⟩ := rfl
  rw [hTf, extChartAt_apply_of_mem_baseSet q hbase']
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) _ hbase',
    TangentBundle.continuousLinearMapAt_trivializationAt hfa, hbsnd]
  have hzI : w.1 ∈ range I := extChartAt_target_subset_range p.proj hz
  have hchain : mfderivWithin 𝓘(𝕜, E) 𝓘(𝕜, E')
      (extChartAt I' q.proj ∘ f ∘ (extChartAt I p.proj).symm) (range I) w.1 =
      (mfderiv I' 𝓘(𝕜, E') (extChartAt I' q.proj) (f b.proj)).comp
        ((mfderiv I I' f b.proj).comp
          (mfderivWithin 𝓘(𝕜, E) I (extChartAt I p.proj).symm (range I) w.1)) := by
    have hu : UniqueMDiffWithinAt 𝓘(𝕜, E) (range I) w.1 :=
      (I.uniqueDiffOn _ hzI).uniqueMDiffWithinAt
    have hsymm := mdifferentiableWithinAt_extChartAt_symm (I := I) hz
    rw [mfderiv_comp_mfderivWithin_of_eq (mdifferentiableAt_extChartAt hfa)
      ((hf _).comp_mdifferentiableWithinAt w.1 hsymm) hu (by simp [ha]),
      mfderiv_comp_mfderivWithin_of_eq (hf _) hsymm hu ha.symm]
  refine Prod.ext (by simp [ha]) ?_
  have hderiv : fderivWithin 𝕜 (extChartAt I' q.proj ∘ f ∘ (extChartAt I p.proj).symm)
      (range I) w.1 w.2 = mfderivWithin 𝓘(𝕜, E) 𝓘(𝕜, E')
      (extChartAt I' q.proj ∘ f ∘ (extChartAt I p.proj).symm) (range I) w.1 w.2 := by
    rw [mfderivWithin_eq_fderivWithin]; rfl
  change _ = fderivWithin 𝕜 _ _ _ _
  rw [hderiv, hchain]
  rfl

end Chart

section Main

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']

/-- The tangent map of a smooth map, bundled as a smooth map of tangent bundles. -/
def smoothTangentMap (f : C^∞⟮I, M; I', M'⟯) :
    C^∞⟮I.tangent, TangentBundle I M; I'.tangent, TangentBundle I' M'⟯ :=
  ⟨tangentMap I I' f, f.contMDiff.contMDiff_tangentMap (by simp)⟩

/-- **Continuity of the tangent prolongation.** The tangent map `f ↦ Tf` is continuous for the
weak Whitney topologies on smooth maps and on smooth maps of tangent bundles. A chart derivative
test of order `m` on `Tf` is controlled on compact sets by the chart derivatives of `f` through
order `m + 1`. The models may have boundary and corners. -/
theorem continuous_smoothTangentMap :
    Continuous (smoothTangentMap : C^∞⟮I, M; I', M'⟯ → _) := by
  rw [continuous_iff_continuousAt]
  intro f₀
  refine ContMDiffMap.tendsto_manifoldWeakWhitney_iff.2 ?_
  intro p q m hm K hK V hV hf₀
  set x := p.proj
  set y := q.proj
  set S := (extChartAt I x).target with hS_def
  have hSu : UniqueDiffOn 𝕜 S := uniqueDiffOn_extChartAt_target x
  -- the tangent chart target is `S × E`
  have hT : (extChartAt I.tangent p).target = Prod.fst ⁻¹' S := by
    rw [FiberBundle.extChartAt_target, prod_univ, inter_eq_left.2]
    exact fun z hz ↦ TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hz
  -- visibility of the tangent map in the target chart is visibility of the map
  have hsrc (f : C^∞⟮I, M; I', M'⟯) {w : E × E} (hw : w ∈ (extChartAt I.tangent p).target) :
      smoothTangentMap f ((extChartAt I.tangent p).symm w) ∈ (extChartAt I'.tangent q).source ↔
        f ((extChartAt I x).symm w.1) ∈ (extChartAt I' y).source := by
    rw [mem_extChartAt_source_iff]
    have hproj : (smoothTangentMap f ((extChartAt I.tangent p).symm w)).proj =
        f ((extChartAt I x).symm w.1) := by
      change f ((extChartAt I.tangent p).symm w).proj = _
      rw [proj_extChartAt_symm p hw]
    rw [hproj, TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I'), and_self]
  set Φ : C^∞⟮I, M; I', M'⟯ → E → E' := fun f ↦ extChartAt I' y ∘ f ∘ (extChartAt I x).symm
  -- the chart expression of the tangent map near points where `f` is visible
  have hrep (f : C^∞⟮I, M; I', M'⟯) {O : Set E} (hO : IsOpen O)
      (hgood : ∀ z ∈ S ∩ O, f ((extChartAt I x).symm z) ∈ (extChartAt I' y).source)
      {w : E × E} (hw : w ∈ Prod.fst ⁻¹' (S ∩ O)) :
      iteratedFDerivWithin 𝕜 m
          (extChartAt I'.tangent q ∘ smoothTangentMap f ∘ (extChartAt I.tangent p).symm)
          (extChartAt I.tangent p).target w =
        iteratedFDerivWithin 𝕜 m
          (fun v : E × E ↦ (Φ f v.1, fderivWithin 𝕜 (Φ f) (S ∩ O) v.1 v.2))
          (Prod.fst ⁻¹' (S ∩ O)) w := by
    have hO' : IsOpen (Prod.fst ⁻¹' O : Set (E × E)) := hO.preimage continuous_fst
    rw [hT, ← iteratedFDerivWithin_inter_open hO' hw.2, ← preimage_inter]
    refine iteratedFDerivWithin_congr ?_ hw m
    intro v hv
    have hvT : v ∈ (extChartAt I.tangent p).target := by rw [hT]; exact hv.1
    refine (extChartAt_tangentMap_extChartAt_symm (f.contMDiff.mdifferentiable (by simp)) p q
      hvT (hgood v.1 hv)).trans ?_
    have hopen : IsOpen ((I.symm ⁻¹' (chartAt H x).target) ∩ O) :=
      (I.continuous_symm.isOpen_preimage _ (chartAt H x).open_target).inter hO
    have hset : S ∩ O = range I ∩ ((I.symm ⁻¹' (chartAt H x).target) ∩ O) := by
      rw [hS_def, extChartAt_target]; ext z; simp only [mem_inter_iff, mem_preimage]; tauto
    have hmem : v.1 ∈ (I.symm ⁻¹' (chartAt H x).target) ∩ O := by
      have h := hv.1; rw [hS_def, extChartAt_target] at h; exact ⟨h.1, hv.2⟩
    dsimp only
    rw [hset, fderivWithin_inter (hopen.mem_nhds hmem)]
  have hsmooth (f : C^∞⟮I, M; I', M'⟯) {O : Set E}
      (hgood : ∀ z ∈ S ∩ O, f ((extChartAt I x).symm z) ∈ (extChartAt I' y).source) :
      ContDiffOn 𝕜 ∞ (Φ f) (S ∩ O) := fun z hz ↦
    (f.contDiffWithinAt_extChartAt hz.1 (hgood z hz)).mono inter_subset_left
  -- pointwise comparison with `f₀`
  set N : E × E → ℝ := fun w ↦ ∑ i ∈ Finset.range (m + 1),
    ‖iteratedFDerivWithin 𝕜 i (Prod.snd : E × E → E) (Prod.fst ⁻¹' S) w‖
  set Δ : C^∞⟮I, M; I', M'⟯ → E → ℝ := fun f z ↦ ∑ j ∈ Finset.range (m + 2),
    ‖iteratedFDerivWithin 𝕜 j (Φ f) S z - iteratedFDerivWithin 𝕜 j (Φ f₀) S z‖
  have hbound (f : C^∞⟮I, M; I', M'⟯) {w : E × E} (hw : w ∈ Prod.fst ⁻¹' S)
      (hf : f ((extChartAt I x).symm w.1) ∈ (extChartAt I' y).source)
      (hf' : f₀ ((extChartAt I x).symm w.1) ∈ (extChartAt I' y).source) :
      ‖iteratedFDerivWithin 𝕜 m
          (extChartAt I'.tangent q ∘ smoothTangentMap f ∘ (extChartAt I.tangent p).symm)
          (extChartAt I.tangent p).target w -
        iteratedFDerivWithin 𝕜 m
          (extChartAt I'.tangent q ∘ smoothTangentMap f₀ ∘ (extChartAt I.tangent p).symm)
          (extChartAt I.tangent p).target w‖ ≤ (1 + 2 ^ m * N w) * Δ f w.1 := by
    have hU : ∀ᶠ z in 𝓝[S] w.1, f ((extChartAt I x).symm z) ∈ (extChartAt I' y).source ∧
        f₀ ((extChartAt I x).symm z) ∈ (extChartAt I' y).source :=
      ((map_continuous f).continuousAt.eventually_mem_extChartAt_source hw hf).and
        ((map_continuous f₀).continuousAt.eventually_mem_extChartAt_source hw hf')
    obtain ⟨O, hO, hwO, hOS⟩ := mem_nhdsWithin.1 hU
    have hgood : ∀ z ∈ S ∩ O, f ((extChartAt I x).symm z) ∈ (extChartAt I' y).source :=
      fun z hz ↦ (hOS ⟨hz.2, hz.1⟩).1
    have hgood' : ∀ z ∈ S ∩ O, f₀ ((extChartAt I x).symm z) ∈ (extChartAt I' y).source :=
      fun z hz ↦ (hOS ⟨hz.2, hz.1⟩).2
    have hwSO : w ∈ Prod.fst ⁻¹' (S ∩ O) := ⟨hw, hwO⟩
    rw [hrep f hO hgood hwSO, hrep f₀ hO hgood' hwSO]
    have hle : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have key := norm_iteratedFDerivWithin_tangentCoord_sub_le (hSu.inter hO)
      ((hsmooth f hgood).of_le hle) ((hsmooth f₀ hgood').of_le hle) hwSO (m := m)
    have hO' : IsOpen (Prod.fst ⁻¹' O : Set (E × E)) := hO.preimage continuous_fst
    simp only [preimage_inter, iteratedFDerivWithin_inter_open hO' hwO,
      iteratedFDerivWithin_inter_open hO hwO] at key
    rw [preimage_inter, iteratedFDerivWithin_inter_open hO' hwO,
      iteratedFDerivWithin_inter_open hO' hwO]
    exact key
  -- the compact sets tested
  have hD : UniqueDiffOn 𝕜 (Prod.fst ⁻¹' S : Set (E × E)) := by
    simpa only [← prod_univ] using hSu.prod uniqueDiffOn_univ
  set K' : Set (E × E) := Subtype.val '' K
  have hK' : IsCompact K' := hK.image continuous_subtypeVal
  have hK'T : K' ⊆ Prod.fst ⁻¹' S := by rintro _ ⟨w, -, rfl⟩; rw [← hT]; exact w.property
  set K₁ : Set E := Prod.fst '' K'
  have hK₁ : IsCompact K₁ := hK'.image continuous_fst
  have hK₁S : K₁ ⊆ S := by rintro _ ⟨w, hw, rfl⟩; exact hK'T hw
  have hf₀K : ∀ w ∈ K, _ := ContMDiffMap.mem_chartJetSet.1 hf₀
  have hf₀K₁ : ∀ z ∈ K₁, f₀ ((extChartAt I x).symm z) ∈ (extChartAt I' y).source := by
    rintro _ ⟨_, ⟨w, hwK, rfl⟩, rfl⟩
    exact (hsrc f₀ w.property).1 (hf₀K w hwK).1
  -- the jets of `f₀` on `K'` form a compact subset of `V`
  set g₀ : E × E → (E × E) [×m]→L[𝕜] (E' × E') := fun w ↦ iteratedFDerivWithin 𝕜 m
    (extChartAt I'.tangent q ∘ smoothTangentMap f₀ ∘ (extChartAt I.tangent p).symm)
    (extChartAt I.tangent p).target w
  have hg₀ : ContinuousOn g₀ K' := by
    rintro _ ⟨w, hwK, rfl⟩
    refine ContinuousWithinAt.mono ?_ (by rintro _ ⟨v, -, rfl⟩; exact v.property)
    exact ((smoothTangentMap f₀).contDiffWithinAt_extChartAt w.property
      (hf₀K w hwK).1).continuousWithinAt_iteratedFDerivWithin
        (uniqueDiffOn_extChartAt_target p) hm w.property
  have hV' : g₀ '' K' ⊆ V := by
    rintro _ ⟨_, ⟨w, hwK, rfl⟩, rfl⟩; exact (hf₀K w hwK).2
  obtain ⟨δ, hδ, hδV⟩ := (hK'.image_of_continuousOn hg₀).exists_thickening_subset_open hV hV'
  -- a bound for the derivatives of the fibre coordinate on `K'`
  have hNc : ContinuousOn N K' := by
    refine continuousOn_finsetSum _ fun i _ ↦ ?_
    exact ((contDiffOn_snd (s := (Prod.fst ⁻¹' S : Set (E × E))))
      |>.continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast le_top) hD).norm.mono hK'T
  obtain ⟨C, hC⟩ := hK'.exists_bound_of_continuousOn hNc
  set η : ℝ := δ / ((1 + 2 ^ m * |C|) * (m + 2))
  have hη : 0 < η := by positivity
  have hunif : ∀ j ∈ Finset.range (m + 2), ∀ᶠ f in 𝓝 f₀, ∀ z ∈ K₁,
      dist (iteratedFDerivWithin 𝕜 j (Φ f₀) S z) (iteratedFDerivWithin 𝕜 j (Φ f) S z) < η :=
    fun j _ ↦ Metric.tendstoUniformlyOn_iff.1
      (ContMDiffMap.tendstoUniformlyOn_iteratedFDerivWithin_extChartAt hK₁ hK₁S hf₀K₁
        (by exact_mod_cast le_top)) η hη
  have hK₁c : IsCompact (Subtype.val ⁻¹' K₁ : Set S) := by
    refine Topology.IsEmbedding.subtypeVal.isCompact_iff.2 ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hK₁S]
    exact hK₁
  have hgood_ev : ∀ᶠ f in 𝓝 f₀, ∀ z ∈ K₁,
      f ((extChartAt I x).symm z) ∈ (extChartAt I' y).source := by
    have h := (ContMDiffMap.isOpen_chartJetSet (I := I) (J := I') (n := ∞) x y 0 (by simp)
      hK₁c isOpen_univ).mem_nhds
        (ContMDiffMap.mem_chartJetSet.2 fun z hz ↦ ⟨hf₀K₁ z hz, mem_univ _⟩)
    filter_upwards [h] with f hf z hz
    exact (ContMDiffMap.mem_chartJetSet.1 hf ⟨z, hK₁S hz⟩ hz).1
  filter_upwards [(Finset.eventually_all _).2 hunif, hgood_ev] with f hfu hfg
  rw [ContMDiffMap.mem_chartJetSet]
  intro w hwK
  have hwK' : w.val ∈ K' := ⟨w, hwK, rfl⟩
  have hw1 : w.val.1 ∈ K₁ := ⟨w.val, hwK', rfl⟩
  refine ⟨(hsrc f w.property).2 (hfg _ hw1), hδV ?_⟩
  refine Metric.mem_thickening_iff.2 ⟨g₀ w.val, ⟨w.val, hwK', rfl⟩, ?_⟩
  rw [dist_eq_norm]
  refine (hbound f (hK'T hwK') (hfg _ hw1) (hf₀K₁ _ hw1)).trans_lt ?_
  have hΔ : Δ f w.val.1 < (m + 2) * η := by
    calc Δ f w.val.1 < ∑ _j ∈ Finset.range (m + 2), η := by
          refine Finset.sum_lt_sum_of_nonempty ⟨0, by simp⟩ fun j hj ↦ ?_
          rw [← dist_eq_norm, dist_comm]
          exact hfu j hj _ hw1
      _ = (m + 2) * η := by simp
  have hNw : N w.val ≤ |C| := (Real.le_norm_self _).trans ((hC _ hwK').trans (le_abs_self C))
  have hΔ0 : 0 ≤ Δ f w.val.1 := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  calc (1 + 2 ^ m * N w.val) * Δ f w.val.1 ≤ (1 + 2 ^ m * |C|) * Δ f w.val.1 := by gcongr
    _ < (1 + 2 ^ m * |C|) * ((m + 2) * η) := by gcongr
    _ = δ := by simp only [η]; field_simp

end Main

end ExoticS4
