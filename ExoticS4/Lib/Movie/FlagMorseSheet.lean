module

public import ExoticS4.Lib.Movie.FlagQuadrupleCharts
import ExoticS4.Lib.Movie.FlagDiagonalFiniteness
import ExoticS4.Lib.Movie.ProjectionAtlasAdapters
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-! # Isolation of mixed critical-sheet passages

F l.599–601 (MM14/15). Equal projection and vanishing spatial height
differential form a square system on outer time and two source charts.
-/

@[expose] public section

namespace ExoticS4.Movie.FlagFamily

open Filter Function Set
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

/-- Smoothness of the five actual incidence equations in source coordinates
(F l.599–601). Spatial differentiation leaves the outer parameter free. -/
theorem contDiffAt_morseSheetEquation (A : FlagFamily M) (s : ℝ) (x : Fin 2 → M) :
    ContDiffAt ℝ ∞ (A.morseSheetEquation x) (s, fun i => chartAt FlagSourcePlane (x i) (x i)) := by
  let z := (s, fun i : Fin 2 => chartAt FlagSourcePlane (x i) (x i))
  let node (w : ℝ × (Fin 2 → FlagSourcePlane)) := w.2 0
  let c := chartAt FlagSourcePlane (x 0)
  have hc : (s, node z) ∈ (univ : Set ℝ) ×ˢ c.target := ⟨mem_univ _, mem_chart_target _ _⟩
  have he := ((contDiffOn_family_chart A.smooth (x 0)) (s, node z) hc).contDiffAt
    ((isOpen_univ.prod c.open_target).mem_nhds hc)
  have hH : ContDiffAt ℝ ∞ (uncurry fun (w : ℝ × (Fin 2 → FlagSourcePlane)) =>
      A.heightInChart (x 0) w.1) (z, node z) :=
    he.fst.snd.snd.comp
      (f := fun u : (ℝ × (Fin 2 → FlagSourcePlane)) × FlagSourcePlane => (u.1.1, u.2))
      (z, node z) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (A.contDiffAt_multipleDifference s x).prodMk
    (hH.fderiv ((contDiffAt_apply ℝ _ 0 z.2).comp z contDiffAt_snd) (by simp))

/-- A regular Morse–sheet passage is isolated in all five configuration
variables, including its outer time (F l.599–601). -/
theorem IsRegularMorseSheetPassage.eventually_eq_of_equation_eq {A : FlagFamily M} {s : ℝ}
    {x : Fin 2 → M} (h : A.IsRegularMorseSheetPassage s x) :
    let z := (s, fun i => chartAt FlagSourcePlane (x i) (x i))
    ∀ᶠ w in 𝓝 z, A.morseSheetEquation x w = A.morseSheetEquation x z → w = z := by
  let z := (s, fun i : Fin 2 => chartAt FlagSourcePlane (x i) (x i))
  have hdim : Module.finrank ℝ (ℝ × (Fin 2 → FlagSourcePlane)) =
      Module.finrank ℝ ((Fin 1 → FlagProjectionSpace) × (FlagSourcePlane →L[ℝ] ℝ)) := by
    simp [ContinuousLinearMap.dual_finrank_eq, FlagSourcePlane, FlagProjectionSpace,
      Module.finrank_pi_fintype, Module.finrank_prod]
  obtain ⟨L, hL⟩ :=
    (ContinuousLinearMap.isInvertible_iff_surjective_of_finrank_eq hdim).mpr h
  have hsm := A.contDiffAt_morseSheetEquation s x
  have hd : HasStrictFDerivAt (A.morseSheetEquation x) (L : _ →L[ℝ] _) z :=
    hsm.hasStrictFDerivAt (hL.symm ▸ (hsm.differentiableAt (by simp)).hasFDerivAt) (by simp)
  exact hd.eventually_left_inverse.mono fun _ hw heq =>
    hw.symm.trans ((congrArg _ heq).trans hd.localInverse_apply_image)

/-- The spatial critical equation in a fixed source chart detects the actual
height critical points everywhere inside that chart (F l.599–601). -/
theorem heightInChart_fderiv_eq_zero_iff (A : FlagFamily M) (p : M) (s : ℝ)
    {y : FlagSourcePlane} (hy : y ∈ (chartAt FlagSourcePlane p).target) :
    fderiv ℝ (A.heightInChart p s) y = 0 ↔
      A.IsHeightCritical s ((chartAt FlagSourcePlane p).symm y) := by
  let c := chartAt FlagSourcePlane p
  have h := TauCeti.mvfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero
    (I := 𝓘(ℝ, FlagSourcePlane)) (f := A.height s) (x := p) (y := c.symm y)
    (by rw [extChartAt_source]; exact c.map_target hy)
  rw [TauCeti.extChartAt_model_symm_eq_chartAt_symm,
    TauCeti.extChartAt_model_apply_eq_chartAt_apply,
    show chartAt FlagSourcePlane p (c.symm y) = y from c.right_inv hy] at h
  exact h.symm

/-- In moving source coordinates the zero set of the five equations is exactly
projected incidence with the first sheet height-critical (F l.599–601). -/
theorem morseSheetEquation_eq_zero_iff (A : FlagFamily M) (x : Fin 2 → M)
    (w : ℝ × (Fin 2 → FlagSourcePlane)) (hw : w.2 0 ∈ (chartAt FlagSourcePlane (x 0)).target) :
    A.morseSheetEquation x w = 0 ↔
      A.projection w.1 ((chartAt FlagSourcePlane (x 1)).symm (w.2 1)) =
        A.projection w.1 ((chartAt FlagSourcePlane (x 0)).symm (w.2 0)) ∧
      A.IsHeightCritical w.1 ((chartAt FlagSourcePlane (x 0)).symm (w.2 0)) := by
  change (_, _) = ((0 : Fin 1 → FlagProjectionSpace), 0) ↔ _
  rw [Prod.mk.injEq, A.heightInChart_fderiv_eq_zero_iff _ _ hw]
  exact and_congr_left fun _ =>
    ⟨fun h => sub_eq_zero.mp (congrFun h 0),
      fun h => funext fun i => (Subsingleton.elim i 0).symm ▸ sub_eq_zero.mpr h⟩

/-- The closed equations before excision of the source diagonal. The pair is
ordered with its critical sheet first (F l.599–601). -/
def morseSheetIncidence (A : FlagFamily M) : Set (ℝ × (Fin 2 → M)) :=
  {w | A.projection w.1 (w.2 1) = A.projection w.1 (w.2 0) ∧ A.IsHeightCritical w.1 (w.2 0)}

private def pairCoordinates (x : Fin 2 → M) (w : ℝ × (Fin 2 → M)) :
    ℝ × (Fin 2 → FlagSourcePlane) := (w.1, fun i => chartAt FlagSourcePlane (x i) (w.2 i))

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
private theorem continuousAt_pairCoordinates (q : ℝ × (Fin 2 → M)) :
    ContinuousAt (pairCoordinates q.2) q :=
  continuous_fst.continuousAt.prodMk <| continuousAt_pi.mpr fun i =>
    ContinuousAt.comp' (f := fun w : ℝ × (Fin 2 → M) => w.2 i) (x := q)
      ((chartAt FlagSourcePlane (q.2 i)).continuousAt (mem_chart_source _ _))
      (((continuous_apply i).comp continuous_snd).continuousAt)

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
private theorem eventually_in_pairCharts (q : ℝ × (Fin 2 → M)) :
    ∀ᶠ w in 𝓝 q, ∀ i, w.2 i ∈ (chartAt FlagSourcePlane (q.2 i)).source :=
  eventually_all.mpr fun i =>
    ((continuous_apply i).comp continuous_snd).continuousAt.tendsto.eventually
    ((chartAt FlagSourcePlane (q.2 i)).open_source.mem_nhds (mem_chart_source _ _))

private theorem incidence_iff_equation_zero (A : FlagFamily M) (x : Fin 2 → M)
    (w : ℝ × (Fin 2 → M)) (hw : ∀ i, w.2 i ∈ (chartAt FlagSourcePlane (x i)).source) :
    w ∈ A.morseSheetIncidence ↔ A.morseSheetEquation x (pairCoordinates x w) = 0 := by
  rw [A.morseSheetEquation_eq_zero_iff _ _ ((chartAt FlagSourcePlane (x 0)).map_source (hw 0))]
  simp only [pairCoordinates, (chartAt FlagSourcePlane (x 0)).left_inv (hw 0),
    (chartAt FlagSourcePlane (x 1)).left_inv (hw 1)]
  rfl

/-- Projection coincidence with a critical first source is closed even when
the sources coincide. Thus off-diagonal closedness for the mixed events
does not need a separate hypothesis (F l.599–601). -/
theorem isClosed_morseSheetIncidence (A : FlagFamily M) : IsClosed A.morseSheetIncidence := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro q hq
  have hn := mt (A.incidence_iff_equation_zero q.2 q (fun i => mem_chart_source _ _)).mpr hq
  have hcont := (A.contDiffAt_morseSheetEquation q.1 q.2).continuousAt.comp'
    (f := pairCoordinates q.2) (x := q)
    (continuousAt_pairCoordinates q)
  exact ((hcont.eventually_ne hn).and (eventually_in_pairCharts q)).mono fun w ⟨h, hc⟩ hm =>
    h ((A.incidence_iff_equation_zero q.2 w hc).mp hm)

/-- The actual incidence has an isolated point in the manifold configuration
space at each transverse mixed passage (F l.599–601). -/
theorem IsRegularMorseSheetPassage.eventually_eq_of_mem {A : FlagFamily M} {q : ℝ × (Fin 2 → M)}
    (h : A.IsRegularMorseSheetPassage q.1 q.2) (hq : q ∈ A.morseSheetIncidence) :
    ∀ᶠ w in 𝓝 q, w ∈ A.morseSheetIncidence → w = q := by
  have hzero := (A.incidence_iff_equation_zero q.2 q (fun i => mem_chart_source _ _)).mp hq
  have hloc := (continuousAt_pairCoordinates q).tendsto.eventually h.eventually_eq_of_equation_eq
  filter_upwards [hloc, eventually_in_pairCharts q] with w hw hc
  intro hm
  have he := hw (((A.incidence_iff_equation_zero q.2 w hc).mp hm).trans hzero.symm)
  exact Prod.ext (congrArg (fun z : ℝ × (Fin 2 → FlagSourcePlane) => z.1) he) (funext fun i =>
    (chartAt FlagSourcePlane (q.2 i)).injOn (hc i) (mem_chart_source _ _)
      (congrFun (congrArg Prod.snd he) i))

/-- On each compact part of distinct configurations, the rank of the five
actual equations alone gives finiteness of the mixed passages (F l.599–601).
No separate isolation or relative closedness assumption is used. -/
theorem finite_morseSheetIncidence_inter {A : FlagFamily M} {K : Set (ℝ × (Fin 2 → M))}
    (hK : IsCompact K)
    (hr : ∀ q ∈ K ∩ A.morseSheetIncidence, A.IsRegularMorseSheetPassage q.1 q.2) :
    (K ∩ A.morseSheetIncidence).Finite := by
  have hcompact := hK.inter_right A.isClosed_morseSheetIncidence
  apply finite_of_locally_finite_on_compact hcompact (Subset.rfl)
  intro q hq
  have h := (hr q hq).eventually_eq_of_mem hq.2
  exact ⟨_, h, (finite_singleton q).subset fun w hw => hw.2 hw.1.2⟩

end ExoticS4.Movie.FlagFamily
