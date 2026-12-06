module

public import ExoticS4.Lib.Movie.FlagMorseSheet
public import ExoticS4.Lib.Movie.FlagAdaptedSource
public import TauCeti.Analysis.Calculus.Hadamard.Basic
import all TauCeti.Analysis.Calculus.Hadamard.Basic
import ExoticS4.Lib.Movie.FlagDiagonalFiniteness

/-! # Excision of mixed critical-sheet incidences at a source collision

F l.599–601. An equal-projection secant based at a height-critical source
annihilates the averaged projected derivative and the quadratic height
remainder. Their limits test the projection kernel and the height Hessian.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

private theorem continuous_quadraticRemainder {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : E → ℝ} (hH : ContDiff ℝ ∞ H) :
    Continuous (fun z : E × E => taylorRemainderFactor 1 H z.1 z.2) := by
  have hd : ContDiff ℝ 0 (fun z : E × E => iteratedFDeriv ℝ 2 H (z.1 + z.2)) :=
    (hH.iteratedFDeriv_right (by simp)).comp (contDiff_fst.add contDiff_snd)
  have ha := (hd.contDiff_segmentAverage_param (w := fun t => 1 - t)
    ((continuous_const.sub continuous_id).intervalIntegrable 0 1) 0).comp
    (contDiff_fst.prodMk (contDiff_snd.sub contDiff_fst) :
      ContDiff ℝ 0 (fun z : E × E => (z.1, z.2 - z.1)))
  convert ha.continuous using 1
  funext z
  simp [taylorRemainderFactor, segmentAverage]

/-- In a smooth spacetime source chart, non-nullity of the height Hessian
on the spatial projection kernel excludes all sufficiently short distinct
projected secants based at a spatial critical point (F l.599–601, MM12–15). -/
theorem eventually_no_morseSheet_secant
    {P : ℝ × FlagSourcePlane → FlagProjectionSpace} (hP : ContDiff ℝ ∞ P)
    (read : FlagProjectionSpace →L[ℝ] ℝ) (a : ℝ × FlagSourcePlane)
    (hker : ∀ v : FlagSourcePlane, ‖v‖ = 1 → fderiv ℝ P a (0, v) = 0 →
      iteratedFDeriv ℝ 2 (read ∘ P) a (fun _ => (0, v)) ≠ 0) :
    ∀ᶠ z : (ℝ × FlagSourcePlane) × (ℝ × FlagSourcePlane) in 𝓝 (a, a),
      z.1.1 = z.2.1 → P z.1 = P z.2 →
      (∀ v, fderiv ℝ (read ∘ P) z.1 (0, v) = 0) → z.1 = z.2 := by
  let H := read ∘ P
  have hH : ContDiff ℝ ∞ H := read.contDiff.comp hP
  let F (b : FlagSourcePlane × ((ℝ × FlagSourcePlane) × (ℝ × FlagSourcePlane))) :=
    (hadamardFactor P b.2.1 b.2.2 (0, b.1),
     taylorRemainderFactor 1 H b.2.1 b.2.2 (fun _ => (0, b.1)))
  have hfc : Continuous F := by
    have hl := (ContDiff.contDiff_hadamardFactor_uncurry P hP).continuous.comp
      (continuous_snd (X := FlagSourcePlane))
    have hq := (continuous_quadraticRemainder hH).comp (continuous_snd (X := FlagSourcePlane))
    exact (hl.clm_apply (continuous_const.prodMk continuous_fst)).prodMk
      (hq.eval (continuous_pi fun _ => continuous_const.prodMk continuous_fst))
  have hne (v : FlagSourcePlane) (hv : v ∈ sphere 0 1) : F (v, a, a) ≠ 0 := by
    intro he
    have hp : fderiv ℝ P a (0, v) = 0 := by simpa [F] using congrArg Prod.fst he
    have hh := congrArg Prod.snd he
    have hvnorm : ‖v‖ = 1 := by simpa using hv
    simp [F, H, taylorRemainderFactor_self, Nat.factorial, hker v hvnorm hp] at hh
  have hTube := (isCompact_sphere (0 : FlagSourcePlane) 1).mem_nhdsSet_prod_of_forall
    (s := {b | F b ≠ 0}) (l := 𝓝 (a, a)) fun v hv => by
      rw [← nhds_prod_eq]
      exact hfc.continuousAt.eventually_ne (hne v hv)
  obtain ⟨U, hU, V, hV, hprod⟩ := Filter.mem_prod_iff.mp hTube
  filter_upwards [hV] with z hz
  intro ht hp hc
  by_contra hneq
  let d := z.2.2 - z.1.2
  have hd : d ≠ 0 := fun e => hneq (Prod.ext ht (sub_eq_zero.mp e).symm)
  let v := ‖d‖⁻¹ • d
  have hv : v ∈ sphere 0 1 := by simpa [v] using norm_smul_inv_norm (𝕜 := ℝ) hd
  have hvU := subset_of_mem_nhdsSet hU hv
  have he : z.2 - z.1 = (0, d) := Prod.ext (sub_eq_zero.mpr ht.symm) rfl
  have hs : (0, v) = ‖d‖⁻¹ • (z.2 - z.1) := by rw [he]; exact Prod.ext (smul_zero _).symm rfl
  have hp' := ContDiff.sub_eq_hadamardFactor_apply P (hP.of_le (by simp)) z.1 z.2
  rw [hp, sub_self] at hp'
  have hquad := (hH.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).eq_sum_add_taylorRemainderFactor_apply
    (n := 1) z.1 z.2
  have heH : H z.2 = H z.1 := congrArg read hp.symm
  have hD : fderiv ℝ H z.1 (z.2 - z.1) = 0 := he ▸ hc d
  have hR : taylorRemainderFactor 1 H z.1 z.2 (fun _ => z.2 - z.1) = 0 := by
    simpa [Finset.sum_range_succ, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply,
      hD, heH, eq_comm] using hquad
  apply hprod (show (v, z) ∈ U ×ˢ V from ⟨hvU, hz⟩)
  apply Prod.ext
  · change hadamardFactor P z.1 z.2 (0, v) = 0
    rw [hs, map_smul, ← hp', smul_zero]
  · change taylorRemainderFactor 1 H z.1 z.2 (fun _ => (0, v)) = 0
    rw [hs, (taylorRemainderFactor 1 H z.1 z.2).map_smul_univ, hR, smul_zero]

namespace FlagFamily

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

private def projectionInSourceChart (A : FlagFamily M) (p : M)
    (z : ℝ × FlagSourcePlane) : FlagProjectionSpace :=
  A.projection z.1 ((chartAt FlagSourcePlane p).symm z.2)

private def readHeight : FlagProjectionSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- At a critical projection branch the spatial kernel avoids the null cone
of the spatial height Hessian (F l.599–601, MM12/13). Expressing the test
using pure source directions in spacetime keeps time fixed in both jets. -/
def MorseBranchKernelRegular (A : FlagFamily M) (s : ℝ) (p : M) : Prop :=
  let P (z : ℝ × FlagSourcePlane) := A.projection z.1 ((chartAt FlagSourcePlane p).symm z.2)
  let H (z : ℝ × FlagSourcePlane) := A.heightInChart p z.1 z.2
  let a := (s, chartAt FlagSourcePlane p p)
  ∀ v : FlagSourcePlane, ‖v‖ = 1 → fderiv ℝ P a (0, v) = 0 →
    iteratedFDeriv ℝ 2 H a (fun _ => (0, v)) ≠ 0

/-- A non-null branch kernel excludes distinct mixed critical-sheet events
near the full source diagonal of the actual family (F l.599–601). -/
theorem MorseBranchKernelRegular.eventually_no_distinct_morseSheet {A : FlagFamily M}
    {q : ℝ × (Fin 2 → M)} (hcol : q.2 1 = q.2 0)
    (h : A.MorseBranchKernelRegular q.1 (q.2 0)) :
    ∀ᶠ w in 𝓝 q, w ∈ A.morseSheetIncidence → w.2 1 = w.2 0 := by
  let p := q.2 0
  let c := chartAt FlagSourcePlane p
  let a := (q.1, c p)
  let F := A.projectionInSourceChart p
  have hFo : ContDiffOn ℝ ∞ F (univ ×ˢ c.target) :=
    (contDiffOn_family_chart A.smooth p).fst
  have ha : a ∈ (univ : Set ℝ) ×ˢ c.target := ⟨mem_univ _, mem_chart_target _ _⟩
  obtain ⟨P, hP, -, heq⟩ := exists_contDiff_extension_near_compact hFo
    (isOpen_univ.prod c.open_target) (isCompact_singleton (x := a)) (singleton_subset_iff.mpr ha)
  have hEq := heq a (mem_singleton a)
  have hH : readHeight ∘ P =ᶠ[𝓝 a] readHeight ∘ F := hEq.fun_comp readHeight
  have htest := eventually_no_morseSheet_secant hP readHeight a (fun v hv hzero =>
    (hH.iteratedFDeriv (𝕜 := ℝ) 2).self_of_nhds.symm ▸ h v hv (hEq.fderiv_eq (𝕜 := ℝ) ▸ hzero))
  let track (i : Fin 2) (w : ℝ × (Fin 2 → M)) := (w.1, c (w.2 i))
  have hsrc (i : Fin 2) (hi : q.2 i = p) : q.2 i ∈ c.source := hi.symm ▸ mem_chart_source _ _
  have htrack (i : Fin 2) (hi : q.2 i = p) : Tendsto (track i) (𝓝 q) (𝓝 a) := by
    have hc : ContinuousAt (fun w : ℝ × (Fin 2 → M) => c (w.2 i)) q :=
      ContinuousAt.comp' (f := fun w : ℝ × (Fin 2 → M) => w.2 i) (x := q)
        (c.continuousAt (hsrc i hi)) (((continuous_apply i).comp continuous_snd).continuousAt)
    simpa only [track, a, hi] using (continuous_fst.continuousAt.prodMk hc).tendsto
  have hSource (i : Fin 2) (hi : q.2 i = p) : ∀ᶠ w in 𝓝 q, w.2 i ∈ c.source :=
    ((continuous_apply i).comp continuous_snd).continuousAt.tendsto.eventually
      (c.open_source.mem_nhds (hsrc i hi))
  filter_upwards [((htrack 0 rfl).prodMk_nhds (htrack 1 hcol)).eventually htest,
    (htrack 0 rfl).eventually hEq, (htrack 1 hcol).eventually hEq,
    (htrack 0 rfl).eventually hH.eventuallyEq_nhds, hSource 0 rfl, hSource 1 hcol] with
    w hw h₀ h₁ hH₀ hc₀ hc₁
  intro hm
  have hp₀ : F (track 0 w) = A.projection w.1 (w.2 0) :=
    congrArg (A.projection w.1) (c.left_inv hc₀)
  have hp₁ : F (track 1 w) = A.projection w.1 (w.2 1) :=
    congrArg (A.projection w.1) (c.left_inv hc₁)
  have hh : A.IsHeightCritical w.1 (c.symm (c (w.2 0))) := (c.left_inv hc₀).symm ▸ hm.2
  have hzero := (A.heightInChart_fderiv_eq_zero_iff p w.1 (c.map_source hc₀)).mpr hh
  have hslice : (fun u => (readHeight ∘ P) (w.1, u)) =ᶠ[𝓝 (c (w.2 0))] A.heightInChart p w.1 :=
    hH₀.comp_tendsto ((continuous_const.prodMk continuous_id).continuousAt.tendsto)
  have hdiff := fderiv_slice_right
    ((readHeight.contDiff.comp hP).differentiable (by simp) (track 0 w))
  have he := hw rfl ((h₀.trans hp₀).trans (hm.1.symm.trans (h₁.trans hp₁).symm)) fun v =>
    (DFunLike.congr_fun hdiff.symm v).trans (DFunLike.congr_fun (hslice.fderiv_eq.trans hzero) v)
  exact c.injOn hc₁ hc₀ (congrArg Prod.snd he).symm

/-- On a compact core all actual ordered mixed events are finite once their
five equations have full rank and the height Hessian is non-null on the
kernel at critical branches. Local isolation, off-diagonal closedness and
collision exclusion are conclusions of the argument (F l.599–601). -/
theorem finite_distinct_morseSheetIncidence [T2Space M] (A : FlagFamily M)
    {K : Set (ℝ × (Fin 2 → M))} (hK : IsCompact K)
    (hr : ∀ q ∈ K, q ∈ A.morseSheetIncidence → q.2 1 ≠ q.2 0 →
      A.IsRegularMorseSheetPassage q.1 q.2)
    (hb : ∀ q ∈ K, q.2 1 = q.2 0 → A.IsBranch q.1 (q.2 0) →
      A.IsHeightCritical q.1 (q.2 0) → A.MorseBranchKernelRegular q.1 (q.2 0)) :
    {q ∈ K | q ∈ A.morseSheetIncidence ∧ q.2 1 ≠ q.2 0}.Finite := by
  let S := {q ∈ K | q ∈ A.morseSheetIncidence ∧ q.2 1 ≠ q.2 0}
  have hmultiple : S ⊆ A.multiple 2 := by
    intro w hw
    have hs := hw.2
    refine ⟨?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact (hs.2 hij).elim | exact (hs.2 hij.symm).elim
    · intro i j
      fin_cases i <;> fin_cases j <;> first | rfl | exact hs.1.1 | exact hs.1.1.symm
  change S.Finite
  apply finite_of_locally_finite_on_compact (E := S) hK (fun _ h => h.1)
  intro q hq
  by_cases hm : q ∈ A.morseSheetIncidence
  · by_cases he : q.2 1 = q.2 0
    · have hno : ∀ᶠ w in 𝓝 q, w ∉ S := by
        by_cases hc : q ∈ closure S
        · have hbranch := A.isBranch_of_mem_closure_multiple_of_collision
            (closure_mono hmultiple hc) (i := 0) (j := 1) (by decide) he.symm
          exact ((hb q hq he hbranch hm.2).eventually_no_distinct_morseSheet he).mono
            fun w h hw => hw.2.2 (h hw.2.1)
        · have hnear : ∀ᶠ w in 𝓝 q, w ∉ closure S := isClosed_closure.isOpen_compl.mem_nhds hc
          exact hnear.mono fun w hw h => hw (subset_closure h)
      exact ⟨_, hno, finite_empty.subset fun _ hw => (hw.2 hw.1).elim⟩
    · have hloc := (hr q hq hm he).eventually_eq_of_mem hm
      exact ⟨_, hloc, (finite_singleton q).subset fun _ hw => hw.2 hw.1.2.1⟩
  · exact ⟨_, A.isClosed_morseSheetIncidence.isOpen_compl.mem_nhds hm,
      finite_empty.subset fun _ hw => (hw.2 hw.1.2.1).elim⟩

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
private theorem mixedMorse_sites {A : FlagFamily M} {c : FlagConfiguration A}
    {C : (FlagSourcePlane → ℝ) → FlagSourcePlane → Prop} (h : c.mixedMorse false C) :
    ∃ p q, (c.sources : Set M) = {p, q} ∧ p ≠ q ∧ A.IsHeightCritical c.parameter p ∧
      A.projection c.parameter p = A.projection c.parameter q := by
  obtain ⟨p, hp, _, q, hs, hne, he, -⟩ := h
  exact ⟨p, q, hs, hne, hp, he⟩

/-- The geometric rank tests give finiteness of the actual unordered MM14/15
exceptional points on the full compact core. This does not use the finiteness
or time-separation fields of `FlagGeneric` (F l.599–601). -/
theorem finite_mixedMorse_exceptionalPoints [T2Space M] (A : FlagFamily M)
    (hr : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : Fin 2 → M, (∀ i, x i ∈ A.core) →
      A.projection s (x 1) = A.projection s (x 0) → A.IsHeightCritical s (x 0) →
      x 1 ≠ x 0 → A.IsRegularMorseSheetPassage s x)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ A.core, A.IsBranch s p → A.IsHeightCritical s p →
      A.MorseBranchKernelRegular s p) :
    {e : ExceptionalPoint A | e.kind = .sheetAtHeightExtremum ∨
      e.kind = .sheetAtHeightSaddle}.Finite := by
  classical
  let K := Icc (0 : ℝ) 1 ×ˢ univ.pi (fun _ : Fin 2 => A.core)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_univ_pi fun _ => A.compact_core)
  have hf := A.finite_distinct_morseSheetIncidence hK
    (fun z hz hm hn => hr z.1 hz.1 z.2 (fun i => hz.2 i (mem_univ _)) hm.1 hm.2 hn)
    (fun z hz _ hB hC => hb z.1 hz.1 (z.2 0) (hz.2 0 (mem_univ _)) hB hC)
  let encode (e : ExceptionalPoint A) := (e.parameter, e.height, e.sources, e.kind)
  have hinj : Injective encode := by
    rintro ⟨⟨s,t,T,_,_,_⟩,_,k,_⟩ ⟨⟨s',t',T',_,_,_⟩,_,k',_⟩ he
    obtain ⟨rfl, rfl, rfl, rfl⟩ :=
      (show s = s' ∧ t = t' ∧ T = T' ∧ k = k' by simpa [encode] using he)
    rfl
  let read (b : (ℝ × (Fin 2 → M)) × ExceptionalKind) :=
    (b.1.1, A.height b.1.1 (b.1.2 0), ({b.1.2 0, b.1.2 1} : Finset M), b.2)
  let kinds : Set ExceptionalKind := {.sheetAtHeightExtremum, .sheetAtHeightSaddle}
  have hk : kinds.Finite := (finite_singleton _).insert _
  apply (((hf.prod hk).image read).preimage hinj.injOn).subset
  intro e he
  have hw : ∃ p q, (e.sources : Set M) = {p, q} ∧ p ≠ q ∧ A.IsHeightCritical e.parameter p ∧
      A.projection e.parameter p = A.projection e.parameter q := by
    rcases he with he | he
    · exact mixedMorse_sites
        (he ▸ e.incidence : e.toFlagConfiguration.IsExceptional .sheetAtHeightExtremum)
    · exact mixedMorse_sites
        (he ▸ e.incidence : e.toFlagConfiguration.IsExceptional .sheetAtHeightSaddle)
  obtain ⟨p, q, hs, hn, hc, hP⟩ := hw
  have hp : p ∈ e.sources := show p ∈ (e.sources : Set M) from hs.symm ▸ mem_insert _ _
  have hq : q ∈ e.sources := show q ∈ (e.sources : Set M) from
    hs.symm ▸ mem_insert_of_mem _ (mem_singleton _)
  have hcore (i : Fin 2) : (![p,q] i) ∈ A.core := by
    fin_cases i
    · exact e.in_core hp
    · exact e.in_core hq
  have heSet : ({p,q} : Finset M) = e.sources := Finset.coe_injective (by simpa using hs.symm)
  exact ⟨((e.parameter, ![p,q]), e.kind),
    ⟨⟨⟨⟨e.active.1.le, e.active.2.le⟩, fun i _ => hcore i⟩, ⟨hP.symm, hc⟩, hn.symm⟩, he⟩,
    show (e.parameter, A.height e.parameter p, ({p,q} : Finset M), e.kind) = encode e from
      (e.height_eq p hp) ▸ heSet ▸ rfl⟩

end FlagFamily

end ExoticS4.Movie
