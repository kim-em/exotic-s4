/-
Adapted source coordinates for actual projection branches (F l.587–601, S8 §3, T4).
-/
module

public import ExoticS4.Lib.Movie.FlagGeneric
public import ExoticS4.Lib.Movie.ProjectionAtlasAdapters
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import TauCeti.Analysis.Calculus.FDeriv.Prod
public import TauCeti.Analysis.Calculus.InverseFunctionTheorem
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Adapted source charts at projection branches

A regular projected coordinate and depth give actual source coordinates through
a projection singularity. The time-preserving change of coordinates produces a
smooth spatial graph germ in the argument order of the signed branch equation.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

/-- At a singular projection of an immersed plane, a regular projected
coordinate and the omitted depth form a linear coordinate system (S8 §3).
The projected coordinate can be the actual movie height when it is regular. -/
theorem injective_branchSourceCoordinates
    (L : FlagSourcePlane →L[ℝ] FlagAmbientSpace)
    (read : FlagProjectionSpace →L[ℝ] ℝ) (hL : Injective L)
    (hP : ¬ Injective ((ContinuousLinearMap.fst ℝ FlagProjectionSpace ℝ).comp L))
    (hread : read.comp ((ContinuousLinearMap.fst ℝ FlagProjectionSpace ℝ).comp L) ≠ 0) :
    Injective ((read.comp ((ContinuousLinearMap.fst ℝ FlagProjectionSpace ℝ).comp L)).prod
      ((ContinuousLinearMap.snd ℝ FlagProjectionSpace ℝ).comp L)) := by
  let P := (ContinuousLinearMap.fst ℝ FlagProjectionSpace ℝ).comp L
  let H := read.comp P
  change ¬ Injective P at hP
  change H ≠ 0 at hread
  have hker : P.toLinearMap.ker ≤ H.toLinearMap.ker :=
    fun v hv => LinearMap.mem_ker.mpr (show read (P v) = 0 by
      rw [show P v = 0 from LinearMap.mem_ker.mp hv, map_zero])
  have hPdim : 1 ≤ Module.finrank ℝ P.toLinearMap.ker :=
    Submodule.one_le_finrank_iff.mpr (fun h => hP (LinearMap.ker_eq_bot.mp h))
  have hHrange : 1 ≤ Module.finrank ℝ (LinearMap.range H.toLinearMap) :=
    Submodule.one_le_finrank_iff.mpr
      (fun h => hread (ContinuousLinearMap.coe_injective (LinearMap.range_eq_bot.mp h)))
  have hHdim : Module.finrank ℝ H.toLinearMap.ker ≤ 1 := by
    have h := H.toLinearMap.finrank_range_add_finrank_ker
    have hPlane : Module.finrank ℝ FlagSourcePlane = 2 := by
      simp [FlagSourcePlane, Module.finrank_prod]
    rw [hPlane] at h
    omega
  have hEq := Submodule.eq_of_le_of_finrank_le hker (hHdim.trans hPdim)
  intro v w hvw
  have hHeight : H v = H w := congrArg Prod.fst hvw
  have hDiff : v - w ∈ H.toLinearMap.ker := LinearMap.mem_ker.mpr (by simp [hHeight])
  have hProjZero : P (v - w) = 0 := LinearMap.mem_ker.mp (hEq.symm ▸ hDiff)
  have hProj := sub_eq_zero.mp ((map_sub P v w).symm.trans hProjZero)
  have hDepth : (L v).2 = (L w).2 := congrArg (fun z : FlagSourcePlane => z.2) hvw
  exact hL (Prod.ext hProj hDepth)

/-- The coordinate maps and their local inverses preserve family time. The
hypotheses use the spatial derivative in the original Euclidean source chart. -/
theorem exists_branchSourceCoordinates
    {e : ℝ × FlagSourcePlane → FlagAmbientSpace} {a : ℝ × FlagSourcePlane}
    {O : Set (ℝ × FlagSourcePlane)} (hO : IsOpen O) (ha : a ∈ O)
    (he : ContDiffOn ℝ ∞ e O) (read : FlagProjectionSpace →L[ℝ] ℝ)
    (hImm : Injective (fderiv ℝ (fun p => e (a.1, p)) a.2))
    (hBranch : ¬ Injective (fderiv ℝ (fun p => (e (a.1, p)).1) a.2))
    (hRead : fderiv ℝ (fun p => read (e (a.1, p)).1) a.2 ≠ 0) :
    ∃ C : OpenPartialHomeomorph (ℝ × FlagSourcePlane) (ℝ × FlagSourcePlane),
      a ∈ C.source ∧ C.source ⊆ O ∧
      (⇑C = fun z => (z.1, (read (e z).1, (e z).2))) ∧
      ContDiffOn ℝ ∞ C.symm C.target := by
  let readDepth : FlagAmbientSpace →L[ℝ] FlagSourcePlane :=
    (read.comp (ContinuousLinearMap.fst ℝ FlagProjectionSpace ℝ)).prod
      (ContinuousLinearMap.snd ℝ FlagProjectionSpace ℝ)
  let κ : ℝ × FlagSourcePlane → ℝ × FlagSourcePlane := fun z => (z.1, readDepth (e z))
  let L := fderiv ℝ (fun p => e (a.1, p)) a.2
  have hSmoothOn : ContDiffOn ℝ ∞ κ O :=
    contDiff_fst.contDiffOn.prodMk (readDepth.contDiff.comp_contDiffOn he)
  have hSmooth := (hSmoothOn a ha).contDiffAt (hO.mem_nhds ha)
  have heDiff := ((he a ha).contDiffAt (hO.mem_nhds ha)).differentiableAt
    (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hSlice : HasFDerivAt (fun p => e (a.1, p)) L a.2 :=
    (heDiff.hasFDerivAt.comp a.2 (hasFDerivAt_prodMk_right a.1 a.2)).differentiableAt.hasFDerivAt
  let P := (ContinuousLinearMap.fst ℝ FlagProjectionSpace ℝ).comp L
  have hP : HasFDerivAt (fun p => (e (a.1, p)).1) P a.2 :=
    (ContinuousLinearMap.fst ℝ FlagProjectionSpace ℝ).hasFDerivAt.comp a.2 hSlice
  have hH : HasFDerivAt (fun p => read (e (a.1, p)).1) (read.comp P) a.2 :=
    read.hasFDerivAt.comp a.2 hP
  rw [hP.fderiv] at hBranch
  rw [hH.fderiv] at hRead
  have hQ : Injective (readDepth.comp L) :=
    injective_branchSourceCoordinates L read hImm hBranch hRead
  let D := (ContinuousLinearMap.fst ℝ ℝ FlagSourcePlane).prod
    (readDepth.comp (fderiv ℝ e a))
  have hD : HasFDerivAt κ D a :=
    hasFDerivAt_fst.prodMk (readDepth.hasFDerivAt.comp a heDiff.hasFDerivAt)
  have hRight (v : FlagSourcePlane) : D (0, v) = (0, (readDepth.comp L) v) := by
    have h := congrArg (fun g : FlagSourcePlane →L[ℝ] FlagAmbientSpace => g v)
      (fderiv_slice_right heDiff)
    change (0, readDepth (fderiv ℝ e a (0, v))) = (0, readDepth (L v))
    exact Prod.ext rfl (congrArg readDepth h.symm)
  have hInj : Injective D := by
    intro v w hvw
    have hTime : v.1 = w.1 := by
      change (D v).1 = (D w).1
      exact congrArg Prod.fst hvw
    have hSub : v - w = (0, v.2 - w.2) := Prod.ext (sub_eq_zero.mpr hTime) rfl
    have hZero := (map_sub D v w).trans (sub_eq_zero.mpr hvw)
    rw [hSub, hRight] at hZero
    have hSource : (readDepth.comp L) (v.2 - w.2) = 0 := congrArg Prod.snd hZero
    exact Prod.ext hTime (sub_eq_zero.mp (hQ (hSource.trans (map_zero _).symm)))
  let E := (D.toLinearMap.linearEquivOfInjective hInj rfl).toContinuousLinearEquiv
  have hE : HasFDerivAt κ (E : _ →L[ℝ] _) a := hD
  have hInvAt : (fderiv ℝ κ a).IsInvertible :=
    hE.fderiv.symm ▸ ContinuousLinearMap.isInvertible_equiv
  obtain ⟨U, hU, hUOpen, haU⟩ := mem_nhds_iff.mp
    ((hSmooth.continuousAt_fderiv (by simp)).eventually hInvAt.eventually_nhds)
  let C₀ := hSmooth.toOpenPartialHomeomorph κ hE (by simp)
  let C := C₀.restr (O ∩ U)
  have hSource : C.source = C₀.source ∩ (O ∩ U) :=
    C₀.restr_source' _ (hO.inter hUOpen)
  have hCO : C.source ⊆ O := fun x hx => (hSource ▸ hx).2.1
  have hCU : C.source ⊆ U := fun x hx => (hSource ▸ hx).2.2
  have haC : a ∈ C.source := hSource.symm ▸
    ⟨hSmooth.mem_toOpenPartialHomeomorph_source hE (by simp), ha, haU⟩
  exact ⟨C, haC, hCO, rfl, C.contDiffOn_symm_of_isInvertible_fderiv
    (hSmoothOn.mono hCO) (fun x hx => hU (hCU hx))⟩

namespace FlagFamily

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
private theorem fderiv_sourceChart {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : M → V) (p : M) :
    fderiv ℝ (f ∘ (chartAt FlagSourcePlane p).symm) (chartAt FlagSourcePlane p p) =
      mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, V) f p := by
  rw [fderiv_comp_chartAt_symm]
  rfl

/-- Any colliding pair in the closure of the actual distinct multisheet locus
lies over a projected branch. A projected immersion gives uniform local
injectivity at nearby outer times, so regular pairs are excluded from every
partial diagonal of the compactification (F l.599–601, S8 §5). -/
theorem isBranch_of_mem_closure_multiple_of_collision (A : FlagFamily M)
    {k : ℕ} {q : ℝ × (Fin k → M)} (hq : q ∈ closure (A.multiple k))
    {i j : Fin k} (hij : i ≠ j) (hcol : q.2 i = q.2 j) :
    A.IsBranch q.1 (q.2 i) := by
  classical
  intro hImm
  let p := q.2 i
  let c := chartAt FlagSourcePlane p
  let a := (q.1, c p)
  let f (z : ℝ × FlagSourcePlane) := A.projection z.1 (c.symm z.2)
  let O := (univ : Set ℝ) ×ˢ c.target
  have hO : IsOpen O := isOpen_univ.prod c.open_target
  have ha : a ∈ O := ⟨mem_univ _, c.map_source (mem_chart_source _ _)⟩
  have hf : ContDiffOn ℝ ∞ f O :=
    contDiff_fst.fun_comp_contDiffOn (contDiffOn_family_chart A.smooth p)
  obtain ⟨g, hg, _, hEq⟩ := exists_contDiff_extension_near_compact hf hO
    (isCompact_singleton (x := a)) (singleton_subset_iff.mpr ha)
  have hgEq := hEq a (mem_singleton a)
  have hSlice : (fun u => g (q.1, u)) =ᶠ[𝓝 (c p)] fun u => f (q.1, u) :=
    hgEq.comp_tendsto (show ContinuousAt (fun u : FlagSourcePlane => (q.1, u)) (c p)
      from (continuous_const.prodMk continuous_id).continuousAt).tendsto
  have hgImm : Injective (fderiv ℝ (fun u => g (a.1, u)) a.2) :=
    (hSlice.fderiv_eq (𝕜 := ℝ)).symm ▸
      ((fderiv_sourceChart (A.projection q.1) p).symm ▸ hImm)
  obtain ⟨N, hN, haN, hinj⟩ := exists_noDoublePoints_near_immersion hg a hgImm
  let track (l : Fin k) (z : ℝ × (Fin k → M)) := (z.1, c (z.2 l))
  have hNear (l : Fin k) (hl : q.2 l = p) : ∀ᶠ z in 𝓝 q,
      z.2 l ∈ c.source ∧ track l z ∈ N ∧ g (track l z) = A.projection z.1 (z.2 l) := by
    have hsrc : q.2 l ∈ c.source := hl.symm ▸ mem_chart_source FlagSourcePlane p
    have hc : ContinuousAt (fun z : ℝ × (Fin k → M) => z.2 l) q :=
      ((continuous_apply l).comp continuous_snd).continuousAt
    have hc' : ContinuousAt (fun z : ℝ × (Fin k → M) => c (z.2 l)) q :=
      ContinuousAt.comp' (f := fun z : ℝ × (Fin k → M) => z.2 l) (x := q)
        (c.continuousAt hsrc) hc
    have ht₀ : ContinuousAt (track l) q := continuous_fst.continuousAt.prodMk hc'
    have ht : Tendsto (track l) (𝓝 q) (𝓝 a) := by
      simpa only [track, a, hl] using ht₀.tendsto
    exact ((hc.tendsto.eventually (c.open_source.mem_nhds hsrc)).and
      ((ht.eventually (hN.mem_nhds haN)).and (ht.eventually hgEq))).mono fun z ⟨hz, hzN, he⟩ =>
        ⟨hz, hzN, he.trans (congrArg (A.projection z.1) (c.left_inv hz))⟩
  have hNo : ∀ᶠ z in 𝓝 q, z ∉ A.multiple k := by
    filter_upwards [hNear i rfl, hNear j hcol.symm] with z hi hj
    intro hz
    exact hij (hz.1 (c.injOn hi.1 hj.1
      (hinj z.1 _ _ hi.2.1 hj.2.1 (hi.2.2.trans ((hz.2 i j).trans hj.2.2.symm)))))
  obtain ⟨z, hn, hz⟩ := mem_closure_iff_nhds.mp hq _ hNo
  exact hn hz

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
/-- Even at a critical point of movie height, an immersed source plane has a
regular projected scalar coordinate, since the omitted depth is one-dimensional
(F l.587–601, S8 §3). -/
theorem exists_regularProjectedCoordinate (A : FlagFamily M) (s : ℝ) (p : M) :
    ∃ read : FlagProjectionSpace →L[ℝ] ℝ,
      mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, ℝ) (fun q => read (A.projection s q)) p ≠ 0 := by
  let L : FlagSourcePlane →L[ℝ] FlagAmbientSpace :=
    mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, FlagAmbientSpace) (A.embed s) p
  let P := (ContinuousLinearMap.fst ℝ FlagProjectionSpace ℝ).comp L
  let depth := (ContinuousLinearMap.snd ℝ FlagProjectionSpace ℝ).comp L
  have hP : P ≠ 0 := by
    intro h
    have hZero (v : FlagSourcePlane) : P v = 0 :=
      congrArg (fun g : FlagSourcePlane →L[ℝ] FlagProjectionSpace => g v) h
    have hDepth : Injective depth := fun v w hvw =>
      A.immersion s p (Prod.ext ((hZero v).trans (hZero w).symm) hvw)
    have hDim : Module.finrank ℝ FlagSourcePlane = 2 := by
      simp [FlagSourcePlane, Module.finrank_prod]
    have hRank := depth.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.ker_eq_bot.mpr hDepth, finrank_bot, add_zero, hDim] at hRank
    have hLe := (LinearMap.range depth.toLinearMap).finrank_le
    rw [Module.finrank_self] at hLe
    omega
  have hPoint : ∃ v, P v ≠ 0 := by
    by_contra! h
    exact hP (ContinuousLinearMap.ext fun v => h v)
  obtain ⟨v, hv⟩ := hPoint
  obtain ⟨read, -, hNorm⟩ := exists_dual_vector ℝ (P v) (norm_ne_zero_iff.mpr hv)
  have he := (mdifferentiableAt_of_mfderiv_injective (A.immersion s p)).hasMFDerivAt
  have hScalar : HasMFDerivAt 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, ℝ)
      (fun q => read (A.projection s q)) p (read.comp P) :=
    (read.comp (ContinuousLinearMap.fst ℝ FlagProjectionSpace ℝ)).hasMFDerivAt.comp p he
  refine ⟨read, fun hz => (norm_ne_zero_iff.mpr hv) ?_⟩
  rw [hScalar.mfderiv] at hz
  exact hNorm.symm.trans (congrArg (fun g : FlagSourcePlane →L[ℝ] ℝ => g v) hz)

/-- F l.587–601, S8 §3: the embedded family itself supplies a jointly smooth
adapted source chart wherever a projected scalar coordinate is regular at a
projection branch. On the new chart the retained scalar and depth are the
actual ambient coordinates, with isotopy time unchanged. -/
theorem exists_branchSourceChart (A : FlagFamily M) {s : ℝ} {p : M}
    (hBranch : A.IsBranch s p) (read : FlagProjectionSpace →L[ℝ] ℝ)
    (hRead : mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, ℝ)
      (fun q => read (A.projection s q)) p ≠ 0) :
    ∃ C : OpenPartialHomeomorph (ℝ × FlagSourcePlane) (ℝ × FlagSourcePlane),
      (s, chartAt FlagSourcePlane p p) ∈ C.source ∧
      C.source ⊆ (univ : Set ℝ) ×ˢ (chartAt FlagSourcePlane p).target ∧
      ContDiffOn ℝ ∞ C.symm C.target ∧
      ∀ z ∈ C.target,
        (C.symm z).1 = z.1 ∧
        read (A.projection z.1 ((chartAt FlagSourcePlane p).symm (C.symm z).2)) = z.2.1 ∧
        (A.embed z.1 ((chartAt FlagSourcePlane p).symm (C.symm z).2)).2 = z.2.2 := by
  let a := (s, chartAt FlagSourcePlane p p)
  let e : ℝ × FlagSourcePlane → FlagAmbientSpace :=
    fun z => A.embed z.1 ((chartAt FlagSourcePlane p).symm z.2)
  have hOpen : IsOpen ((univ : Set ℝ) ×ˢ (chartAt FlagSourcePlane p).target) :=
    isOpen_univ.prod (chartAt FlagSourcePlane p).open_target
  have ha : a ∈ (univ : Set ℝ) ×ˢ (chartAt FlagSourcePlane p).target :=
    ⟨mem_univ _, (chartAt FlagSourcePlane p).map_source (mem_chart_source _ _)⟩
  have hSmooth : ContDiffOn ℝ ∞ e (univ ×ˢ (chartAt FlagSourcePlane p).target) :=
    contDiffOn_family_chart A.smooth p
  have hEmb : Injective (fderiv ℝ (fun q => e (a.1, q)) a.2) :=
    (fderiv_sourceChart (A.embed s) p).symm ▸ A.immersion s p
  have hProj : ¬ Injective (fderiv ℝ (fun q => (e (a.1, q)).1) a.2) :=
    (fderiv_sourceChart (A.projection s) p).symm ▸ hBranch
  have hScalar : fderiv ℝ (fun q => read (e (a.1, q)).1) a.2 ≠ 0 :=
    (fderiv_sourceChart (fun q => read (A.projection s q)) p).symm ▸ hRead
  obtain ⟨C, haC, hCO, hC, hInv⟩ :=
    exists_branchSourceCoordinates hOpen ha hSmooth read hEmb hProj hScalar
  refine ⟨C, haC, hCO, hInv, fun z hz => ?_⟩
  have hValues := C.right_inv hz
  change (⇑C) (C.symm z) = z at hValues
  rw [hC] at hValues
  have hTime := congrArg Prod.fst hValues
  have hScalarBack := congrArg (fun v : ℝ × FlagSourcePlane => v.2.1) hValues
  have hDepthBack := congrArg (fun v : ℝ × FlagSourcePlane => v.2.2) hValues
  change (C.symm z).1 = z.1 at hTime
  change read (A.projection (C.symm z).1 ((chartAt FlagSourcePlane p).symm (C.symm z).2)) =
    z.2.1 at hScalarBack
  change (A.embed (C.symm z).1 ((chartAt FlagSourcePlane p).symm (C.symm z).2)).2 =
    z.2.2 at hDepthBack
  exact ⟨hTime, hTime ▸ hScalarBack, hTime ▸ hDepthBack⟩

/-- At a regular-height branch the actual projected height and omitted depth
can be used as the two source coordinates. The spatial graph has a smooth
global representative of its germ, in the argument order of the divided
difference. No choice of a new height function is needed (F l.587–601, T4). -/
theorem exists_heightDepthBranchGraph (A : FlagFamily M) {s : ℝ} {p : M}
    (hBranch : A.IsBranch s p) (hHeight : ¬ A.IsHeightCritical s p) :
    ∃ (C : OpenPartialHomeomorph (ℝ × FlagSourcePlane) (ℝ × FlagSourcePlane))
      (f : (ℝ × ℝ) × ℝ → ℝ × ℝ),
      (s, chartAt FlagSourcePlane p p) ∈ C.source ∧
      C.source ⊆ (univ : Set ℝ) ×ˢ (chartAt FlagSourcePlane p).target ∧
      ContDiffOn ℝ ∞ C.symm C.target ∧ ContDiff ℝ ∞ f ∧
      ∀ᶠ z in 𝓝 (C (s, chartAt FlagSourcePlane p p)),
        (C.symm z).1 = z.1 ∧
        A.embed z.1 ((chartAt FlagSourcePlane p).symm (C.symm z).2) =
          (((f ((z.1, z.2.1), z.2.2)).1, (f ((z.1, z.2.1), z.2.2)).2, z.2.1), z.2.2) := by
  let read := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  obtain ⟨C, ha, hSource, hInv, hBack⟩ :=
    A.exists_branchSourceChart hBranch read hHeight
  let e : ℝ × FlagSourcePlane → FlagAmbientSpace :=
    fun z => A.embed z.1 ((chartAt FlagSourcePlane p).symm z.2)
  let spatial (z : ℝ × FlagSourcePlane) := ((e (C.symm z)).1.1, (e (C.symm z)).1.2.1)
  have hComp : ContDiffOn ℝ ∞ (e ∘ C.symm) C.target :=
    (contDiffOn_family_chart A.smooth p).comp hInv
      (fun z hz => hSource (C.map_target hz))
  have hSpatial : ContDiffOn ℝ ∞ spatial C.target :=
    hComp.fst.fst.prodMk hComp.fst.snd.fst
  let b := C (s, chartAt FlagSourcePlane p p)
  have hb : b ∈ C.target := C.map_source ha
  obtain ⟨f₀, hf₀, -, hEq⟩ := exists_contDiff_extension_near_compact
    hSpatial C.open_target (isCompact_singleton (x := b)) (singleton_subset_iff.mpr hb)
  let f : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun z => f₀ (z.1.1, (z.1.2, z.2))
  have hf : ContDiff ℝ ∞ f :=
    hf₀.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd))
  refine ⟨C, f, ha, hSource, hInv, hf, ?_⟩
  filter_upwards [C.open_target.mem_nhds hb, hEq b (mem_singleton b)] with z hz hSpatialEq
  obtain ⟨hTime, hHeightBack, hDepth⟩ := hBack z hz
  refine ⟨hTime, Prod.ext ?_ hDepth⟩
  have h1 := congrArg Prod.fst hSpatialEq
  have h2 := congrArg Prod.snd hSpatialEq
  change (f₀ z).1 =
    (A.embed (C.symm z).1 ((chartAt FlagSourcePlane p).symm (C.symm z).2)).1.1 at h1
  change (f₀ z).2 =
    (A.embed (C.symm z).1 ((chartAt FlagSourcePlane p).symm (C.symm z).2)).1.2.1 at h2
  rw [hTime] at h1 h2
  exact Prod.ext h1.symm (Prod.ext h2.symm hHeightBack)

end FlagFamily

end ExoticS4.Movie
