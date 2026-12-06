/-
Exact-height local Morse matching in the original ordered normal coordinates
(F l.582–598).
-/
module

public import TauCeti.Analysis.Calculus.Morse.CriticalPointContinuation
public import TauCeti.Analysis.Calculus.Morse.Splitting

/-!
# Morse charts with an ordered normal parameter

The critical value on the zero fibre is the event height. Its variation on
nearby normal fibres is part of the full defining germ. Keep that function
in the height equation when normalizing or comparing two placed cores.
-/

@[expose] public noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace ExoticS4.Movie

/-- The signed Euclidean quadratic form of a given Morse index. -/
def morseQuadratic {d : ℕ} (index : ℕ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, (if i.val < index then -1 else 1) * y i ^ 2

variable {A P F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- F l.587–598. Local chart of an ambient height at a Morse point of the
framed zero sheet. The chart's first coordinate is the original ordered
normal value throughout its open source. -/
structure MorseHeightChart (height : A → ℝ) (normal : A → P) (x : A) (d index : ℕ) where
  /-- The critical value of height on the nearby normal fibres. -/
  criticalValue : P → ℝ
  /-- The normalized local ambient coordinates. -/
  chart : OpenPartialHomeomorph A (P × EuclideanSpace ℝ (Fin d))
  mem_source : x ∈ chart.source
  center : chart x = (normal x, 0)
  smooth : ContDiffOn ℝ ∞ chart chart.source
  smooth_inv : ContDiffOn ℝ ∞ chart.symm chart.target
  criticalValue_smooth : ContDiffAt ℝ ∞ criticalValue (normal x)
  normal_eq : ∀ z ∈ chart.source, (chart z).1 = normal z
  height_eq : ∀ z ∈ chart.source,
    height z = criticalValue (normal z) + morseQuadratic index (chart z).2

section Construction

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ F]

/-- F l.587–598. A jointly smooth height with a Morse critical point in one
normal fibre has a simultaneous normalized chart in the nearby fibres. Its
critical-value function is obtained by continuing the critical point. -/
theorem exists_morseHeightChart {f : P × F → ℝ} {a : P} {x : F} {W : Set (P × F)}
    (hW : W ∈ 𝓝 (a, x)) (hf : ContDiffOn ℝ ∞ f W)
    (hcrit : fderiv ℝ (fun v ↦ f (a, v)) x = 0)
    (hH : (fderiv ℝ (fderiv ℝ (fun v ↦ f (a, v))) x).IsInvertible) :
    ∃ K : MorseHeightChart f Prod.fst (a, x) (Module.finrank ℝ F)
        (TauCeti.morseIndex (fun v ↦ f (a, v)) x),
      K.chart.source ⊆ W ∧
      ∃ c : P → F, c a = x ∧ ContDiffAt ℝ ∞ c a ∧
        K.criticalValue = (fun b ↦ f (b, c b)) ∧
        (∀ᶠ z in 𝓝 (a, x), fderiv ℝ (fun v ↦ f (z.1, v)) z.2 = 0 ↔ z.2 = c z.1) := by
  obtain ⟨c, U, hU, haU, hc, hcSmooth, -, hcCrit, hcUnique⟩ :=
    TauCeti.exists_vertical_critical_section_of_contDiffOn (n := ∞)
      hW hf hcrit hH (by simp)
  obtain ⟨ψ, U', V, -, -, haU', h0V, -, hsource, hψW, hfst, hcenter,
    -, hψ, hψinv, heq⟩ :=
    TauCeti.exists_normalized_splitting_chart_of_contDiffOn (n := ⊤)
      (by simpa only [hc] using hW) hf hU haU hcSmooth hcCrit (hc.symm ▸ hH) (by simp)
  exact ⟨{
    criticalValue := fun b => f (b, c b)
    chart := ψ
    mem_source := hsource.symm ▸
      (show (a, x) ∈ {z | z.1 ∈ U' ∧ z.2 - c z.1 ∈ V} from
        ⟨haU', by simpa only [hc, sub_self] using h0V⟩)
    center := hc ▸ hcenter a
    smooth := hψ
    smooth_inv := hψinv
    criticalValue_smooth := (hf.contDiffAt (hc.symm ▸ hW)).comp a
      (contDiffAt_id.prodMk (hcSmooth.contDiffAt (hU.mem_nhds haU)))
    normal_eq := fun z _ => hfst z
    height_eq := fun z hz => by simpa only [morseQuadratic, hc] using heq z hz },
    hψW, c, hc, hcSmooth.contDiffAt (hU.mem_nhds haU), rfl, hcUnique⟩

/-- F l.587–598. Normalize the original ambient height in given full normal
coordinates. The chart can be chosen inside an active core by choosing the
source of the original coordinates there. -/
theorem exists_morseHeightChart_of_coordinates {height : A → ℝ} {normal : A → P} {x : A}
    (φ : OpenPartialHomeomorph A (P × F)) (hx : x ∈ φ.source)
    (hφ : ContDiffOn ℝ ∞ φ φ.source) (hφinv : ContDiffOn ℝ ∞ φ.symm φ.target)
    (hN : ∀ z ∈ φ.source, (φ z).1 = normal z)
    (hh : ContDiffOn ℝ ∞ height φ.source)
    (hcrit : fderiv ℝ (fun v ↦ height (φ.symm ((φ x).1, v))) (φ x).2 = 0)
    (hH : (fderiv ℝ (fderiv ℝ (fun v ↦ height (φ.symm ((φ x).1, v))))
      (φ x).2).IsInvertible) :
    ∃ K : MorseHeightChart height normal x (Module.finrank ℝ F)
        (TauCeti.morseIndex (fun v ↦ height (φ.symm ((φ x).1, v))) (φ x).2),
      K.chart.source ⊆ φ.source ∧
      ∃ c : P → F, c (normal x) = (φ x).2 ∧ ContDiffAt ℝ ∞ c (normal x) ∧
        K.criticalValue = (fun b ↦ height (φ.symm (b, c b))) ∧
        ∀ᶠ z in 𝓝 (φ x),
          fderiv ℝ (fun v ↦ height (φ.symm (z.1, v))) z.2 = 0 ↔ z.2 = c z.1 := by
  obtain ⟨K, -, c, hc, hcSmooth, hvalue, hcUnique⟩ := exists_morseHeightChart
    (f := height ∘ φ.symm) (W := φ.target)
    (by simpa only [Prod.mk.eta] using (φ.open_target.mem_nhds (φ.map_source hx)))
    (hh.comp hφinv fun _ hz ↦ φ.map_target hz) hcrit hH
  exact ⟨{
    criticalValue := K.criticalValue
    chart := φ.trans K.chart
    mem_source := ⟨hx, K.mem_source⟩
    center := (hN x hx) ▸ K.center
    smooth := K.smooth.comp (hφ.mono inter_subset_left) inter_subset_right
    smooth_inv := hφinv.comp (K.smooth_inv.mono inter_subset_left) inter_subset_right
    criticalValue_smooth := (hN x hx) ▸ K.criticalValue_smooth
    normal_eq := fun z hz => (K.normal_eq (φ z) hz.2).trans (hN z hz.1)
    height_eq := fun z hz => by
      simpa only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, φ.left_inv hz.1,
        hN z hz.1] using (K.height_eq (φ z) hz.2) },
    inter_subset_left, c, (hN x hx) ▸ hc, (hN x hx) ▸ hcSmooth, hvalue,
    by simpa only [Prod.mk.eta, Function.comp_apply] using hcUnique⟩

end Construction

namespace MorseHeightChart

variable {A' : Type*} [NormedAddCommGroup A'] [NormedSpace ℝ A']
  {height : A → ℝ} {normal : A → P} {x : A}
  {height' : A' → ℝ} {normal' : A' → P} {x' : A'} {d index : ℕ}

/-- On the central normal fibre the critical value is the actual event height. -/
theorem center_value (K : MorseHeightChart height normal x d index) :
    K.criticalValue (normal x) = height x := by
  simpa [K.center, morseQuadratic] using (K.height_eq x K.mem_source).symm

/-- F l.587–598. Matching critical-value germs and the same Morse index give
an actual smooth local comparison preserving height and the original normal
value on an open neighbourhood, including at nonzero normal offsets. -/
theorem exists_match (K : MorseHeightChart height normal x d index)
    (L : MorseHeightChart height' normal' x' d index) (hcenter : normal x = normal' x')
    (hvalue : K.criticalValue =ᶠ[𝓝 (normal x)] L.criticalValue) :
    ∃ Φ : OpenPartialHomeomorph A A', x ∈ Φ.source ∧ Φ x = x' ∧
      Φ.source ⊆ K.chart.source ∧ Φ.target ⊆ L.chart.source ∧
      ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      (∀ z ∈ Φ.source, height' (Φ z) = height z ∧ normal' (Φ z) = normal z) := by
  have hcharts : K.chart x = L.chart x' := by rw [K.center, L.center, hcenter]
  have hc := K.chart.continuousOn.continuousAt (K.chart.open_source.mem_nhds K.mem_source)
  have hvalues : ∀ᶠ z in 𝓝 x, K.criticalValue (K.chart z).1 = L.criticalValue (K.chart z).1 :=
    hc.fst.tendsto.eventually ((K.normal_eq x K.mem_source).symm ▸ hvalue)
  obtain ⟨U, hUval, hU, hxU⟩ := mem_nhds_iff.mp hvalues
  refine ⟨(K.chart.trans L.chart.symm).restrOpen U hU,
    ⟨⟨K.mem_source, show K.chart x ∈ L.chart.target from
      hcharts.symm ▸ L.chart.map_source L.mem_source⟩, hxU⟩,
    by simpa only [OpenPartialHomeomorph.coe_restrOpen, OpenPartialHomeomorph.coe_trans,
      Function.comp_apply, hcharts] using (L.chart.left_inv L.mem_source),
    fun _ hz => hz.1.1, fun _ hz => hz.1.1,
    (L.smooth_inv.comp (K.smooth.mono inter_subset_left) inter_subset_right).mono inter_subset_left,
    (K.smooth_inv.comp (L.smooth.mono inter_subset_left) inter_subset_right).mono inter_subset_left,
    ?_⟩
  intro z hz
  have hright : L.chart (L.chart.symm (K.chart z)) = K.chart z := L.chart.right_inv hz.1.2
  exact
    let w := L.chart.symm (K.chart z)
    let hw := L.chart.map_target hz.1.2
    let hn := (L.normal_eq w hw).symm.trans (congrArg Prod.fst hright)
    ⟨calc
      height' w = L.criticalValue (normal' w) + morseQuadratic index (L.chart w).2 :=
        L.height_eq w hw
      _ = K.criticalValue (normal z) + morseQuadratic index (K.chart z).2 :=
        congrArg₂ (· + ·)
          ((congrArg L.criticalValue hn).trans
            ((hUval hz.2).symm.trans (congrArg K.criticalValue (K.normal_eq z hz.1.1))))
          (congrArg (fun q => morseQuadratic index q.2) hright)
      _ = height z := (K.height_eq z hz.1.1).symm,
      hn.trans (K.normal_eq z hz.1.1)⟩

end MorseHeightChart

end ExoticS4.Movie
