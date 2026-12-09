module

public import TauCeti.Geometry.Manifold.Morse.Persistence
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.Morse.CriticalPointContinuation
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import TauCeti.Analysis.Fredholm.LevelSet.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Crossings of critical values in a path of Morse functions

Let `f` be a smooth path of Morse functions on a closed surface `S`, parametrized by the unit
interval, with no two critical points at the same value at the ends. We perturb `f`, keeping the
ends and staying in any prescribed neighbourhood for the weak Whitney topology, so that every
slice stays Morse, ties between critical values happen at finitely many times, each tie involves
a single pair of critical points, and the two values cross transversally there.

The perturbation is `f + ∑ k, ε k * α k t * γ k x`, where each term is supported near a branch
of critical points and is constant in space near the critical set
(`ExoticS4.ValueCrossing.eventually_term_eq`). For small `ε` the slices keep their critical
points and stay Morse (`ExoticS4.ValueCrossing.eventually_isMorse`). Along two branches the
difference of the critical values is affine in `ε`, so parametric transversality
(`TauCeti.ae_isRegularParameterOn`) gives transverse crossings and no double crossings for almost
every `ε` (`ExoticS4.ValueCrossing.ae_hasDerivAt_ne`, `ExoticS4.ValueCrossing.ae_not_and`).
The envelope formula `ExoticS4.ValueCrossing.hasDerivAt_branch` turns derivatives along the
branches into derivatives at frozen points.

## Main result

* `ExoticS4.ValueCrossing.exists_crossings`
-/

@[expose] public noncomputable section

open Set Filter Function TauCeti MeasureTheory
open scoped Manifold ContDiff Topology unitInterval TauCeti.ManifoldWeakWhitney

namespace ExoticS4.ValueCrossing

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]

/-- Criticality of the slice at `t`. -/
def Crit (F : ℝ × S → ℝ) (t : ℝ) (x : S) : Prop :=
  mfderiv (𝓡 2) 𝓘(ℝ) (fun y ↦ F (t, y)) x = 0

/-- A local branch of critical points. -/
theorem exists_branch {F : ℝ × S → ℝ} {t₀ : ℝ} {x₀ : S} {O : Set ℝ} (hO : IsOpen O)
    (ht₀ : t₀ ∈ O) (hF : ∀ t ∈ O, ∀ x, ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ) 3 F (t, x))
    (hnd : ∀ t ∈ O, ∀ x, Crit F t x →
      IsManifoldNondegenerateCriticalPoint (𝓡 2) (fun y ↦ F (t, y)) x)
    (hx₀ : Crit F t₀ x₀) :
    ∃ (J : Set ℝ) (V : Set S) (ψ : ℝ → S), IsOpen J ∧ IsOpen V ∧ t₀ ∈ J ∧ J ⊆ O ∧ ψ t₀ = x₀ ∧
      MapsTo ψ J V ∧ (∀ t ∈ J, ∀ x ∈ V, Crit F t x ↔ x = ψ t) ∧
      (∀ t ∈ J, ContMDiffAt 𝓘(ℝ) (𝓡 2) 2 ψ t) ∧
      (∀ t ∈ J, ContDiffAt ℝ 2 (fun s ↦ F (s, ψ s)) t) ∧
      (∀ t ∈ J, fderiv ℝ (fun s ↦ F (s, ψ s)) t = fderiv ℝ (fun s ↦ F (s, ψ t)) t) := by
  obtain ⟨ψ, hψ₀, hψc, -, -, huniq, -, -⟩ :=
    (hnd t₀ ht₀ x₀ hx₀).exists_contMDiffAt_criticalPoint_continuation (hF t₀ ht₀ x₀)
  obtain ⟨N, hNu, hNo, hNm⟩ := eventually_nhds_iff.1 huniq
  obtain ⟨J₀, V, hJ₀, hV, ht₀J₀, hx₀V, hJV⟩ := isOpen_prod_iff.1 hNo t₀ x₀ hNm
  have hψt : ContinuousAt ψ t₀ := hψc.continuousAt
  have hpre : ψ ⁻¹' V ∈ 𝓝 t₀ := hψt.preimage_mem_nhds (hV.mem_nhds (hψ₀ ▸ hx₀V))
  obtain ⟨J, hJsub, hJ, ht₀J⟩ := mem_nhds_iff.1
    (inter_mem (inter_mem hpre (hJ₀.mem_nhds ht₀J₀)) (hO.mem_nhds ht₀))
  have hJV' : MapsTo ψ J V := fun t ht ↦ (hJsub ht).1.1
  have hJJ₀ : J ⊆ J₀ := fun t ht ↦ (hJsub ht).1.2
  have hJO : J ⊆ O := fun t ht ↦ (hJsub ht).2
  have hcrit : ∀ t ∈ J, ∀ x ∈ V, Crit F t x ↔ x = ψ t := fun t ht x hx ↦ by
    rw [eq_comm]; exact hNu (t, x) (hJV ⟨hJJ₀ ht, hx⟩)
  -- Near each `t ∈ J` the branch agrees with the continuation at `(t, ψ t)`.
  have hloc : ∀ t ∈ J, ∃ ψ' : ℝ → S, ψ =ᶠ[𝓝 t] ψ' ∧ ContMDiffAt 𝓘(ℝ) (𝓡 2) 2 ψ' t ∧
      ContDiffAt ℝ 2 (fun s ↦ F (s, ψ' s)) t ∧
      fderiv ℝ (fun s ↦ F (s, ψ' s)) t = fderiv ℝ (fun s ↦ F (s, ψ t)) t := by
    intro t ht
    have hct : Crit F t (ψ t) := (hcrit t ht _ (hJV' ht)).2 rfl
    obtain ⟨ψ', hψ'₀, hψ'c, -, -, hu', hv', hd'⟩ :=
      (hnd t (hJO ht) _ hct).exists_contMDiffAt_criticalPoint_continuation (hF t (hJO ht) _)
    refine ⟨ψ', ?_, hψ'c, hv', hψ'₀ ▸ hd'⟩
    have h1 : ∀ᶠ s in 𝓝 t, (s, ψ' s) ∈ {q : ℝ × S | Crit F q.1 q.2 ↔ ψ' q.1 = q.2} :=
      (continuousAt_id.prodMk hψ'c.continuousAt).preimage_mem_nhds
        (by rw [hψ'₀]; exact hu')
    have h2 : ∀ᶠ s in 𝓝 t, ψ' s ∈ V :=
      hψ'c.continuousAt.preimage_mem_nhds (hV.mem_nhds (hψ'₀ ▸ hJV' ht))
    filter_upwards [h1, h2, hJ.mem_nhds ht] with s hs1 hs2 hs3
    exact ((hcrit s hs3 _ hs2).1 (hs1.2 rfl)).symm
  refine ⟨J, V, ψ, hJ, hV, ht₀J, hJO, hψ₀, hJV', hcrit, fun t ht ↦ ?_, fun t ht ↦ ?_,
    fun t ht ↦ ?_⟩
  · obtain ⟨ψ', he, hc, -⟩ := hloc t ht
    exact hc.congr_of_eventuallyEq he
  · obtain ⟨ψ', he, -, hc, -⟩ := hloc t ht
    exact hc.congr_of_eventuallyEq (he.mono fun s hs ↦ by simp only [hs])
  · obtain ⟨ψ', he, -, -, hd⟩ := hloc t ht
    rw [← hd]
    have he' : (fun s ↦ F (s, ψ s)) =ᶠ[𝓝 t] fun s ↦ F (s, ψ' s) :=
      he.mono fun s hs ↦ by simp only [hs]
    exact he'.fderiv_eq

/-- Uniform isolation of a critical point along a Morse path. -/
theorem exists_isolating (f : C^∞⟮IP.prod (𝓡 2), P × S; 𝓘(ℝ), ℝ⟯)
    {t₀ : P} (hf : IsMorse (𝓡 2) (fun x => f (t₀, x))) {x₀ : S}
    (hx₀ : mfderiv (𝓡 2) 𝓘(ℝ) (fun x => f (t₀, x)) x₀ = 0) {V : Set S} (hV : V ∈ 𝓝 x₀) :
    ∃ K ∈ 𝓝 x₀, K ⊆ V ∧ IsCompact K ∧ ∀ U ∈ 𝓝 x₀, ∀ W ∈ 𝓝 (f (t₀, x₀)),
      ∀ᶠ t in 𝓝 t₀, ∃ y ∈ K ∩ U, f (t, y) ∈ W ∧
        mfderiv (𝓡 2) 𝓘(ℝ) (fun x => f (t, x)) y = 0 ∧
        ∀ z ∈ K, mfderiv (𝓡 2) 𝓘(ℝ) (fun x => f (t, x)) z = 0 → z = y := by
  let fc := ContMDiffMap.manifoldWeakWhitneyCurry f
  have hfc : ∀ t, ⇑(fc t) = fun x ↦ f (t, x) :=
    fun t ↦ funext fun x ↦ ContMDiffMap.manifoldWeakWhitneyCurry_apply f t x
  have hnd : IsManifoldNondegenerateCriticalPoint (𝓡 2) (fc t₀) x₀ := by
    rw [hfc]
    exact hf.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero hx₀
  obtain ⟨K, hK, hKV, hKc, hev⟩ := hnd.exists_mem_nhds_eventually_criticalPoint
    (n := ∞) (by simp) hV
  refine ⟨K, hK, hKV, hKc, fun U hU W hW ↦ ?_⟩
  have hW' : W ∈ 𝓝 (fc t₀ x₀) := by rwa [hfc]
  filter_upwards [fc.continuous.continuousAt.eventually (hev U hU W hW')] with t ht
  rw [hfc] at ht
  obtain ⟨y, hy, hyW, hynd, -, huniq⟩ := ht
  refine ⟨y, hy, hyW, ?_, fun z hz hzc ↦ huniq z hz ?_⟩
  · exact mem_criticalPoints_iff_mfderiv_eq_zero.1 hynd.mem_criticalPoints
  · exact mem_criticalPoints_iff_mfderiv_eq_zero.2 hzc


/-- Criticality read in a fixed chart of a boundaryless surface. -/
theorem mfderiv_eq_zero_iff_chart (g : S → ℝ) (α : S) {y : S}
    (hy : y ∈ (extChartAt (𝓡 2) α).source) :
    mfderiv (𝓡 2) 𝓘(ℝ) g y = 0 ↔
      fderiv ℝ (g ∘ (extChartAt (𝓡 2) α).symm) (extChartAt (𝓡 2) α y) = 0 := by
  have h := TauCeti.fderivWithin_comp_extChartAt_symm (f := g) α hy
  rw [ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ] at h
  rw [h]
  have hy' : y ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) α).source := by
    simpa only [extChartAt_source] using hy
  have hsurj : ∀ w, tangentCoordChange (𝓡 2) α y y (tangentCoordChange (𝓡 2) y α y w) = w :=
    fun w ↦ by
      rw [tangentCoordChange_comp (w := y) ⟨⟨mem_extChartAt_source y, hy⟩,
        mem_extChartAt_source y⟩, tangentCoordChange_self (mem_extChartAt_source y)]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ContinuousLinearMap.ext fun w ↦ ?_⟩
  · rw [h0]; rfl
  · have := congr($h0 (tangentCoordChange (𝓡 2) y α y w))
    exact ((congrArg (mfderiv (𝓡 2) 𝓘(ℝ) g y) (hsurj w).symm).trans this).trans rfl

/-- The critical set of a smooth path of functions is closed. -/
theorem isClosed_crit (f : C^∞⟮IP.prod (𝓡 2), P × S; 𝓘(ℝ), ℝ⟯) :
    IsClosed {p : P × S | mfderiv (𝓡 2) 𝓘(ℝ) (fun x => f (p.1, x)) p.2 = 0} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨t₀, x₀⟩ hp
  set ψ := extChartAt (𝓡 2) x₀
  have hcont := f.contMDiff.continuousOn_iteratedFDerivWithin_extChartAt x₀ (0 : ℝ) 1
    (by simp)
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
    PartialEquiv.refl_source, mem_univ, ofPred_true] at hcont
  have hopen : IsOpen ψ.target := isOpen_extChartAt_target x₀
  have hd : ∀ (t : P) (y : S), y ∈ ψ.source →
      (mfderiv (𝓡 2) 𝓘(ℝ) (fun x => f (t, x)) y = 0 ↔
        iteratedFDerivWithin ℝ 1 (fun b ↦ f (t, ψ.symm b)) ψ.target (ψ y) = 0) := by
    intro t y hy
    rw [mfderiv_eq_zero_iff_chart _ x₀ hy, ← norm_eq_zero (a := iteratedFDerivWithin _ _ _ _ _),
      norm_iteratedFDerivWithin_one, fderivWithin_of_isOpen hopen (ψ.map_source hy),
      norm_eq_zero]
    · rfl
    · exact hopen.uniqueDiffWithinAt (ψ.map_source hy)
  set N : Set (P × S) := univ ×ˢ ψ.source
  have hN : IsOpen N := isOpen_univ.prod (isOpen_extChartAt_source x₀)
  set Dq : P × S → _ := fun q ↦
    iteratedFDerivWithin ℝ 1 (fun b ↦ f (q.1, ψ.symm b)) ψ.target (ψ q.2)
  have hDc : ContinuousOn Dq N := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hm : Continuous fun q : N ↦
        ((q.val.1, ⟨ψ q.val.2, ψ.map_source q.property.2⟩) : P × ψ.target) :=
      (continuous_fst.comp continuous_subtypeVal).prodMk
        (((continuousOn_extChartAt x₀).comp_continuous
          (continuous_snd.comp continuous_subtypeVal) fun q ↦ q.property.2).subtype_mk _)
    have hc2 := (continuousOn_univ.1 hcont).comp hm
    exact hc2.congr fun q ↦ rfl
  refine ⟨N ∩ Dq ⁻¹' {0}ᶜ, fun q hq hqc ↦ hq.2 ((hd q.1 q.2 hq.1.2).1 hqc),
    hDc.isOpen_inter_preimage hN isOpen_compl_singleton,
    ⟨⟨mem_univ _, mem_extChartAt_source x₀⟩, fun h0 ↦ hp ((hd t₀ x₀
      (mem_extChartAt_source x₀)).2 h0)⟩⟩


/-- Two distinct critical points of the slice at `t` with the same value. -/
def Tie (f : P × S → ℝ) (t : P) (x y : S) : Prop :=
  x ≠ y ∧ mfderiv (𝓡 2) 𝓘(ℝ) (fun z => f (t, z)) x = 0 ∧
    mfderiv (𝓡 2) 𝓘(ℝ) (fun z => f (t, z)) y = 0 ∧ f (t, x) = f (t, y)

/-- Absence of ties is an open condition along a Morse path. -/
theorem eventually_tie_near [CompactSpace S] [T2Space S]
    (f : C^∞⟮IP.prod (𝓡 2), P × S; 𝓘(ℝ), ℝ⟯)
    {t₀ : P} (hf : IsMorse (𝓡 2) (fun x => f (t₀, x))) {V : S → Set S}
    (hV : ∀ c, V c ∈ 𝓝 c) : ∀ᶠ t in 𝓝 t₀, ∀ x y, Tie f t x y →
      ∃ c d, Tie f t₀ c d ∧ x ∈ V c ∧ y ∈ V d := by
  set C₀ := {x : S | mfderiv (𝓡 2) 𝓘(ℝ) (fun z => f (t₀, z)) x = 0}
  have hC₀ : C₀.Finite := by
    refine (hf.finite_criticalPoints_inter isCompact_univ).subset fun x hx ↦ ?_
    exact ⟨mem_criticalPoints_iff_mfderiv_eq_zero.2 hx, mem_univ x⟩
  obtain ⟨U, hU, hUd⟩ := hC₀.t2_separation
  obtain ⟨W, hW, hWd⟩ := (hC₀.image fun x ↦ f (t₀, x)).t2_separation
  have hloc : ∀ c ∈ C₀, ∃ K ∈ 𝓝 c, K ⊆ U c ∩ V c ∧ ∀ᶠ t in 𝓝 t₀, ∃ y ∈ K, f (t, y) ∈ W (f (t₀, c)) ∧
      ∀ z ∈ K, mfderiv (𝓡 2) 𝓘(ℝ) (fun x => f (t, x)) z = 0 → z = y := by
    intro c hc
    obtain ⟨K, hK, hKU, -, hev⟩ := exists_isolating f hf hc
      (inter_mem ((hU c).2.mem_nhds (hU c).1) (hV c))
    refine ⟨K, hK, hKU, ?_⟩
    filter_upwards [hev univ univ_mem _ ((hW _).2.mem_nhds (hW _).1)] with t ht
    obtain ⟨y, hy, hyW, -, hu⟩ := ht
    exact ⟨y, hy.1, hyW, hu⟩
  choose! K hK hKU hKev using hloc
  set Ω := ⋃ c ∈ C₀, interior (K c)
  have hΩ : IsOpen Ω := isOpen_biUnion fun _ _ ↦ isOpen_interior
  have hcov : ∀ᶠ t in 𝓝 t₀, ∀ x, mfderiv (𝓡 2) 𝓘(ℝ) (fun z => f (t, z)) x = 0 → x ∈ Ω := by
    set Z := {p : P × S | mfderiv (𝓡 2) 𝓘(ℝ) (fun x => f (p.1, x)) p.2 = 0} ∩
      (univ ×ˢ Ωᶜ)
    have hZ : IsClosed (Prod.fst '' Z) :=
      isClosedMap_fst_of_compactSpace _ ((isClosed_crit f).inter
        (isClosed_univ.prod hΩ.isClosed_compl))
    have ht₀ : t₀ ∉ Prod.fst '' Z := by
      rintro ⟨⟨t, x⟩, ⟨hx, -, hxΩ⟩, rfl⟩
      exact hxΩ (mem_biUnion hx (mem_interior_iff_mem_nhds.2 (hK x hx)))
    filter_upwards [hZ.isOpen_compl.mem_nhds ht₀] with t ht x hx
    by_contra hxΩ
    exact ht ⟨(t, x), ⟨hx, mem_univ _, hxΩ⟩, rfl⟩
  filter_upwards [hcov, hC₀.eventually_all.2 hKev] with t hcov hKev
  rintro x y ⟨hxy, hx, hy, hv⟩
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hcov x hx)
  obtain ⟨d, hd, hyd⟩ := mem_iUnion₂.1 (hcov y hy)
  obtain ⟨u, -, huW, hu⟩ := hKev c hc
  obtain ⟨w, -, hwW, hw⟩ := hKev d hd
  have hxu := hu x (interior_subset hxc) hx
  have hyw := hw y (interior_subset hyd) hy
  by_cases hcd : c = d
  · subst hcd
    exact (hxy (hxu.trans (hu y (interior_subset hyd) hy).symm)).elim
  · refine ⟨c, d, ⟨hcd, hc, hd, ?_⟩, (hKU c hc (interior_subset hxc)).2,
      (hKU d hd (interior_subset hyd)).2⟩
    by_contra hne
    have h1 : f (t, x) ∈ W (f (t₀, c)) := by rw [hxu]; exact huW
    have h2 : f (t, x) ∈ W (f (t₀, d)) := by rw [hv, hyw]; exact hwW
    exact (hWd (mem_image_of_mem _ hc) (mem_image_of_mem _ hd) hne).le_bot ⟨h1, h2⟩

/-- Absence of ties is an open condition along a Morse path. -/
theorem eventually_not_tie [CompactSpace S] [T2Space S]
    (f : C^∞⟮IP.prod (𝓡 2), P × S; 𝓘(ℝ), ℝ⟯)
    {t₀ : P} (hf : IsMorse (𝓡 2) (fun x => f (t₀, x)))
    (h₀ : ∀ x y, ¬ Tie f t₀ x y) : ∀ᶠ t in 𝓝 t₀, ∀ x y, ¬ Tie f t x y := by
  filter_upwards [eventually_tie_near f hf (V := fun _ ↦ univ) fun _ ↦ univ_mem] with t ht x y h
  obtain ⟨c, d, hcd, -⟩ := ht x y h
  exact h₀ c d hcd


section Boxes

variable [CompactSpace S] [T2Space S]

/-- A perturbation box: a branch of critical points with a time bump and a space bump. -/
structure Box (F : ℝ × S → ℝ) where
  /-- time interval of the branch -/
  J : Set ℝ
  /-- smaller time interval where the time bump is one -/
  J' : Set ℝ
  /-- space neighbourhood of the branch -/
  V : Set S
  /-- the branch -/
  ψ : ℝ → S
  /-- time bump -/
  α : ℝ → ℝ
  /-- space bump -/
  γ : C^∞⟮𝓡 2, S; 𝓘(ℝ), ℝ⟯
  isOpen_J : IsOpen J
  J_subset : J ⊆ Ioo 0 1
  isOpen_J' : IsOpen J'
  isOpen_V : IsOpen V
  mapsTo : MapsTo ψ J V
  crit_iff : ∀ t ∈ J, ∀ x ∈ V, Crit F t x ↔ x = ψ t
  smooth_ψ : ∀ t ∈ J, ContMDiffAt 𝓘(ℝ) (𝓡 2) 2 ψ t
  smooth_value : ∀ t ∈ J, ContDiffAt ℝ 2 (fun s ↦ F (s, ψ s)) t
  fderiv_value : ∀ t ∈ J, fderiv ℝ (fun s ↦ F (s, ψ s)) t = fderiv ℝ (fun s ↦ F (s, ψ t)) t
  contDiff_α : ContDiff ℝ ∞ α
  α_mem : ∀ t, α t ∈ Icc (0 : ℝ) 1
  tsupport_α : tsupport α ⊆ J
  α_eq_one : ∀ t ∈ J', α t = 1
  γ_mem : ∀ x, γ x ∈ Icc (0 : ℝ) 1
  tsupport_γ : tsupport γ ⊆ V
  γ_eq_one : ∀ t ∈ tsupport α, ∀ᶠ y in 𝓝 (ψ t), γ y = 1

/-- A box around an interior critical point. -/
theorem exists_box {F : ℝ × S → ℝ}
    (hF : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ) 3 F (t, x))
    (hnd : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, Crit F t x →
      IsManifoldNondegenerateCriticalPoint (𝓡 2) (fun y ↦ F (t, y)) x)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) {x₀ : S} (hx₀ : Crit F t₀ x₀) :
    ∃ b : Box F, t₀ ∈ b.J' ∧ x₀ ∈ b.V := by
  obtain ⟨J, V, ψ, hJ, hV, ht₀J, hJO, hψ₀, hmaps, hcrit, hψ, hval, hder⟩ :=
    exists_branch isOpen_Ioo ht₀ hF hnd hx₀
  obtain ⟨r, hr, hrJ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hJ.mem_nhds ht₀J)
  let α : ContDiffBump t₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hKc : IsCompact (ψ '' Metric.closedBall t₀ r) :=
    (isCompact_closedBall t₀ r).image_of_continuousOn fun t ht ↦
      (hψ t (hrJ ht)).continuousAt.continuousWithinAt
  obtain ⟨V₁, hV₁, hKV₁, hV₁V, -⟩ := exists_open_between_and_isCompact_closure hKc hV
    (image_subset_iff.2 fun t ht ↦ hmaps (hrJ ht))
  obtain ⟨γ, hγ1, hγ0, hγm⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 2)
    (n := (⊤ : ℕ∞)) hKc.isClosed (hKV₁.trans (interior_maximal subset_closure hV₁))
  have htα : tsupport α = Metric.closedBall t₀ r := α.tsupport_eq
  refine ⟨⟨J, Metric.ball t₀ (r / 2), V, ψ, α, γ, hJ, hJO, Metric.isOpen_ball, hV, hmaps,
    hcrit, hψ, hval, hder, α.contDiff, fun t ↦ ⟨α.nonneg, α.le_one⟩, htα ▸ hrJ,
    fun t ht ↦ α.one_of_mem_closedBall (Metric.ball_subset_closedBall ht), hγm, ?_, ?_⟩,
    Metric.mem_ball_self (half_pos hr), hψ₀ ▸ hmaps ht₀J⟩
  · refine (closure_minimal (fun x hx ↦ ?_) isClosed_closure).trans hV₁V
    by_contra h
    exact hx (hγ0 x h)
  · intro t ht
    rw [htα] at ht
    exact hγ1.filter_mono (nhds_le_nhdsSet (mem_image_of_mem ψ ht))

end Boxes

section Coeff

variable {F : ℝ × S → ℝ}

omit [IsManifold (𝓡 2) ∞ S] in
/-- Two distinct critical points cannot both see a box term. -/
theorem Box.coeff_eq_zero (bx : Box F) {t : ℝ} {x y : S} (hx : Crit F t x) (hy : Crit F t y)
    (hxy : x ≠ y) (h : bx.α t * bx.γ x ≠ 0) : bx.α t * bx.γ y = 0 := by
  by_contra h'
  have hJ : t ∈ bx.J := bx.tsupport_α (subset_tsupport _ (left_ne_zero_of_mul h))
  have hxV : x ∈ bx.V := bx.tsupport_γ (subset_tsupport _ (right_ne_zero_of_mul h))
  have hyV : y ∈ bx.V := bx.tsupport_γ (subset_tsupport _ (right_ne_zero_of_mul h'))
  exact hxy (((bx.crit_iff t hJ x hxV).1 hx).trans ((bx.crit_iff t hJ y hyV).1 hy).symm)

omit [IsManifold (𝓡 2) ∞ S] in
/-- A box term is one at a critical point it covers. -/
theorem Box.coeff_eq_one (bx : Box F) {t : ℝ} {x : S} (ht : t ∈ bx.J') (hx : x ∈ bx.V)
    (hc : Crit F t x) : bx.α t * bx.γ x = 1 := by
  have h1 := bx.α_eq_one t ht
  have hts : t ∈ tsupport bx.α := subset_tsupport _ (by rw [mem_support, h1]; exact one_ne_zero)
  have hψ := (bx.crit_iff t (bx.tsupport_α hts) x hx).1 hc
  rw [h1, one_mul, hψ]
  exact (bx.γ_eq_one t hts).self_of_nhds

omit [IsManifold (𝓡 2) ∞ S] in
/-- Every box branch point is critical. -/
theorem Box.crit_ψ (bx : Box F) {t : ℝ} (ht : t ∈ bx.J) : Crit F t (bx.ψ t) :=
  (bx.crit_iff t ht _ (bx.mapsTo ht)).2 rfl

end Coeff

section Perturb

variable {F : ℝ × S → ℝ} {K : ℕ} (b : Fin K → Box F)

/-- The perturbation with coefficients `ε`. -/
def pert (ε : Fin K → ℝ) (t : ℝ) (x : S) : ℝ := ∑ k, ε k * ((b k).α t * (b k).γ x)

omit [IsManifold (𝓡 2) ∞ S] in
/-- Near a critical point of `F` each box term does not depend on the space variable. -/
theorem eventually_term_eq {t : ℝ} {x : S} (hx : Crit F t x) (k : Fin K) :
    ∀ᶠ p in 𝓝 (t, x), (b k).α p.1 * (b k).γ p.2 = (b k).α p.1 * (b k).γ x := by
  by_cases ht : t ∈ tsupport (b k).α
  · by_cases hxV : x ∈ (b k).V
    · have hψ : x = (b k).ψ t := ((b k).crit_iff t ((b k).tsupport_α ht) x hxV).1 hx
      have h1 := (b k).γ_eq_one t ht
      rw [← hψ] at h1
      filter_upwards [(continuous_snd.tendsto (t, x)).eventually h1] with p hp
      rw [hp, h1.self_of_nhds]
    · have h0 : (b k).γ =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hxV ((b k).tsupport_γ h)
      filter_upwards [(continuous_snd.tendsto (t, x)).eventually h0] with p hp
      rw [hp, h0.self_of_nhds]
      rfl
  · have h0 : (b k).α =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.1 ht
    filter_upwards [(continuous_fst.tendsto (t, x)).eventually h0] with p hp
    simp [hp]

/-- The neighbourhood of the critical set of `F` where the perturbation is locally constant in
space. -/
def calm : Set (ℝ × S) :=
  ⋃ c ∈ {c : ℝ × S | Crit F c.1 c.2},
    interior {p | ∀ k, (b k).α p.1 * (b k).γ p.2 = (b k).α p.1 * (b k).γ c.2}

omit [IsManifold (𝓡 2) ∞ S] in
/-- The set `calm` is open. -/
theorem isOpen_calm : IsOpen (calm b) := isOpen_biUnion fun _ _ ↦ isOpen_interior

omit [IsManifold (𝓡 2) ∞ S] in
/-- The critical points of `F` lie in `calm`. -/
theorem crit_subset_calm {t : ℝ} {x : S} (hx : Crit F t x) : (t, x) ∈ calm b :=
  mem_biUnion (x := (t, x)) hx (mem_interior_iff_mem_nhds.2
    (Filter.eventually_all.2 (eventually_term_eq b hx)))

omit [IsManifold (𝓡 2) ∞ S] in
/-- On `calm` the perturbation is locally constant in space. -/
theorem eventually_pert_eq {t : ℝ} {x : S} (h : (t, x) ∈ calm b) (ε : Fin K → ℝ) :
    ∀ᶠ y in 𝓝 x, pert b ε t y = pert b ε t x := by
  obtain ⟨c, hc, hcx⟩ := mem_iUnion₂.1 h
  have hev : ∀ᶠ y in 𝓝 x, (t, y) ∈ interior {p : ℝ × S |
      ∀ k, (b k).α p.1 * (b k).γ p.2 = (b k).α p.1 * (b k).γ c.2} :=
    (Continuous.prodMk_right t).continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hcx)
  filter_upwards [hev] with y hy
  have h1 := interior_subset hy
  have h2 := interior_subset hcx
  simp only [mem_ofPred_eq] at h1 h2
  simp only [pert, h1, h2]

end Perturb

/-- An affine family of functions of time with coefficients `ε`. -/
def aff (d : ℝ → ℝ) (a : ℝ → Fin K → ℝ) (p : ℝ × (Fin K → ℝ)) : ℝ :=
  d p.1 + ∑ k, p.2 k * a p.1 k

/-- An affine family with `C²` data is jointly `C²`. -/
theorem contDiffAt_aff {d : ℝ → ℝ} {a : ℝ → Fin K → ℝ} {t : ℝ} (ε : Fin K → ℝ)
    (hd : ContDiffAt ℝ 2 d t) (ha : ∀ k, ContDiffAt ℝ 2 (fun s ↦ a s k) t) :
    ContDiffAt ℝ 2 (aff d a) (t, ε) := by
  unfold aff
  refine (hd.comp _ contDiffAt_fst).add (ContDiffAt.sum fun k _ ↦ ?_)
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k).contDiff.contDiffAt.comp
    _ contDiffAt_snd).mul (ContDiffAt.comp (g := fun s ↦ a s k) (t, ε) (ha k) contDiffAt_fst)

/-- The derivative of an affine family in a coefficient direction. -/
theorem fderiv_aff_inr {d : ℝ → ℝ} {a : ℝ → Fin K → ℝ} {t : ℝ} {ε : Fin K → ℝ}
    (h : DifferentiableAt ℝ (aff d a) (t, ε)) (e : Fin K → ℝ) :
    fderiv ℝ (aff d a) (t, ε) (0, e) = ∑ k, e k * a t k := by
  have hl : HasDerivAt (fun r : ℝ ↦ ((t, ε + r • e) : ℝ × (Fin K → ℝ))) (0, e) 0 := by
    refine HasDerivAt.prodMk (hasDerivAt_const _ t) ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add ε
  have h1 := h.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have h2 : HasDerivAt (fun r : ℝ ↦ aff d a (t, ε + r • e))
      (∑ k, e k * a t k) 0 := by
    have : (fun r : ℝ ↦ aff d a (t, ε + r • e)) =
        fun r ↦ aff d a (t, ε) + r * ∑ k, e k * a t k := by
      funext r
      simp only [aff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [add_assoc, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [this]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (∑ k, e k * a t k)).const_add
      (aff d a (t, ε))
  exact h1.unique h2

/-- **Generic transversality for one affine family.** -/
theorem ae_hasDerivAt_ne {d : ℝ → ℝ} {a : ℝ → Fin K → ℝ} {U : Set ℝ}
    (hd : ∀ t ∈ U, ContDiffAt ℝ 2 d t) (ha : ∀ t ∈ U, ∀ k, ContDiffAt ℝ 2 (fun s ↦ a s k) t)
    (hne : ∀ t ∈ U, a t ≠ 0) :
    ∀ᵐ ε ∂(volume : Measure (Fin K → ℝ)), ∀ t ∈ U, aff d a (t, ε) = 0 →
      deriv (fun s ↦ aff d a (s, ε)) t ≠ 0 := by
  have hcont : ∀ z ∈ U ×ˢ (univ : Set (Fin K → ℝ)), aff d a z = 0 →
      ContDiffAt ℝ 2 (aff d a) z := fun z hz _ ↦ contDiffAt_aff z.2 (hd z.1 hz.1) (ha z.1 hz.1)
  have htotal : ∀ z ∈ U ×ˢ (univ : Set (Fin K → ℝ)), aff d a z = 0 →
      Surjective (fderiv ℝ (aff d a) z) := by
    rintro ⟨t, ε⟩ hz hz0
    have hdiff := (hcont _ hz hz0).differentiableAt (by simp)
    obtain ⟨k, hk⟩ := Function.ne_iff.1 (hne t hz.1)
    intro y
    refine ⟨(0, (y / a t k) • Pi.single k 1), ?_⟩
    rw [fderiv_aff_inr hdiff]
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact div_mul_cancel₀ y hk
  filter_upwards [ae_isRegularParameterOn volume hcont htotal (by simp)] with ε hε t ht h0 hder
  rw [isRegularParameterOn_iff] at hε
  have hz : (t, ε) ∈ U ×ˢ (univ : Set (Fin K → ℝ)) := ⟨ht, mem_univ _⟩
  have hdiff := (hcont _ hz h0).differentiableAt (by simp)
  have hd : HasDerivAt (fun s ↦ aff d a (s, ε)) (fderiv ℝ (aff d a) (t, ε) (1, 0)) t :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq t ((hasDerivAt_id t).prodMk (hasDerivAt_const t ε))
      rfl
  obtain ⟨r, hr⟩ := hε t hz h0 1
  rw [hd.deriv] at hder
  have : fderiv ℝ (aff d a) (t, ε) (r, 0) = r * fderiv ℝ (aff d a) (t, ε) (1, 0) := by
    rw [← smul_eq_mul, ← map_smul]
    simp
  simp only [ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearMap.inl_apply] at hr
  rw [this, hder, mul_zero] at hr
  exact zero_ne_one hr

/-- Pairing a combination of two basis vectors with `a`. -/
theorem sum_two_singles (a : Fin K → ℝ) (k₀ k : Fin K) (l m : ℝ) :
    ∑ j, (l • Pi.single k₀ (1 : ℝ) + m • Pi.single k 1 : Fin K → ℝ) j * a j =
      l * a k₀ + m * a k := by
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- **Generic absence of double zeros for two affine families.** -/
theorem ae_not_and {d₁ d₂ : ℝ → ℝ} {a₁ a₂ : ℝ → Fin K → ℝ} {U : Set ℝ}
    (hd₁ : ∀ t ∈ U, ContDiffAt ℝ 2 d₁ t) (ha₁ : ∀ t ∈ U, ∀ k, ContDiffAt ℝ 2 (fun s ↦ a₁ s k) t)
    (hd₂ : ∀ t ∈ U, ContDiffAt ℝ 2 d₂ t) (ha₂ : ∀ t ∈ U, ∀ k, ContDiffAt ℝ 2 (fun s ↦ a₂ s k) t)
    (hrank : ∀ t ∈ U, ∃ k₀ k, a₁ t k₀ ≠ 0 ∧ a₁ t k = 0 ∧ a₂ t k ≠ 0) :
    ∀ᵐ ε ∂(volume : Measure (Fin K → ℝ)), ∀ t ∈ U,
      ¬ (aff d₁ a₁ (t, ε) = 0 ∧ aff d₂ a₂ (t, ε) = 0) := by
  set P : ℝ × (Fin K → ℝ) → ℝ × ℝ := fun z ↦ (aff d₁ a₁ z, aff d₂ a₂ z)
  have hcont : ∀ z ∈ U ×ˢ (univ : Set (Fin K → ℝ)), P z = 0 → ContDiffAt ℝ 2 P z :=
    fun z hz _ ↦ (contDiffAt_aff z.2 (hd₁ z.1 hz.1) (ha₁ z.1 hz.1)).prodMk
      (contDiffAt_aff z.2 (hd₂ z.1 hz.1) (ha₂ z.1 hz.1))
  have htotal : ∀ z ∈ U ×ˢ (univ : Set (Fin K → ℝ)), P z = 0 → Surjective (fderiv ℝ P z) := by
    rintro ⟨t, ε⟩ hz -
    have h₁ := (contDiffAt_aff ε (hd₁ t hz.1) (ha₁ t hz.1)).differentiableAt (by simp)
    have h₂ := (contDiffAt_aff ε (hd₂ t hz.1) (ha₂ t hz.1)).differentiableAt (by simp)
    obtain ⟨k₀, k, hk₀, hk, hk'⟩ := hrank t hz.1
    rintro ⟨u, v⟩
    set l := u / a₁ t k₀
    refine ⟨(0, l • Pi.single k₀ 1 + ((v - l * a₂ t k₀) / a₂ t k) • Pi.single k 1), ?_⟩
    rw [DifferentiableAt.fderiv_prodMk h₁ h₂]
    simp only [ContinuousLinearMap.prod_apply, fderiv_aff_inr h₁, fderiv_aff_inr h₂,
      sum_two_singles, hk, mul_zero, add_zero]
    rw [div_mul_cancel₀ _ hk', div_mul_cancel₀ _ hk₀]
    simp [l]
  filter_upwards [ae_isRegularParameterOn volume hcont htotal (by simp)] with ε hε t ht h0
  rw [isRegularParameterOn_iff] at hε
  have hz : (t, ε) ∈ U ×ˢ (univ : Set (Fin K → ℝ)) := ⟨ht, mem_univ _⟩
  have hs := hε t hz (Prod.ext h0.1 h0.2)
  set L := (fderiv ℝ P (t, ε)).comp (ContinuousLinearMap.inl ℝ ℝ (Fin K → ℝ))
  have hL : ∀ r, L r = r • L 1 := fun r ↦ by rw [← map_smul, smul_eq_mul, mul_one]
  obtain ⟨r₁, hr₁⟩ := hs (1, 0)
  obtain ⟨r₂, hr₂⟩ := hs (0, 1)
  rw [hL] at hr₁ hr₂
  have e₁ := congrArg Prod.fst hr₁
  have e₂ := congrArg Prod.snd hr₁
  have e₃ := congrArg Prod.fst hr₂
  have e₄ := congrArg Prod.snd hr₂
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e₁ e₂ e₃ e₄
  have hr₁0 : r₁ ≠ 0 := by rintro rfl; simp at e₁
  have : (L 1).2 = 0 := by
    rcases mul_eq_zero.1 e₂ with h | h
    · exact absurd h hr₁0
    · exact h
  rw [this, mul_zero] at e₄
  exact zero_ne_one e₄


section ExtDef

/-- The extension of a path of heights over `ℝ`, constant beyond the ends. -/
def extI (f : I × S → ℝ) (p : ℝ × S) : ℝ := f (projIcc 0 1 zero_le_one p.1, p.2)

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- The extension agrees with the path on the unit interval. -/
theorem extI_val (f : I × S → ℝ) (t : I) (x : S) : extI f (t, x) = f (t, x) := by
  simp [extI]

omit [IsManifold (𝓡 2) ∞ S] in
/-- Criticality for the extension at a time of the unit interval. -/
theorem crit_ext_iff (f : I × S → ℝ) (t : I) (x : S) :
    Crit (extI f) t x ↔ mfderiv (𝓡 2) 𝓘(ℝ) (fun y => f (t, y)) x = 0 := by
  have h : (fun y => f (projIcc (0 : ℝ) 1 zero_le_one (t : ℝ), y)) = fun y => f (t, y) := by
    funext y
    rw [projIcc_val]
  exact Iff.of_eq (congrArg (fun g => mfderiv (𝓡 2) 𝓘(ℝ) g x = 0) h)

end ExtDef

section Ext

variable [CompactSpace S] [T2Space S] (f : C^∞⟮(𝓡∂ 1).prod (𝓡 2), I × S; 𝓘(ℝ), ℝ⟯)

omit [CompactSpace S] [T2Space S] [IsManifold (𝓡 2) ∞ S] in
/-- The extension is smooth at interior times. -/
theorem contMDiffAt_ext {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (x : S) :
    ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ) ∞ (extI f) (t, x) := by
  have hp : ContMDiffAt 𝓘(ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one) t :=
    (contMDiffOn_projIcc (x := 0) (y := 1) t (Ioo_subset_Icc_self ht)).contMDiffAt
      (Icc_mem_nhds ht.1 ht.2)
  exact f.contMDiff.contMDiffAt.comp (t, x)
    ((hp.comp (t, x) contMDiffAt_fst).prodMk contMDiffAt_snd)

omit [CompactSpace S] [T2Space S] [IsManifold (𝓡 2) ∞ S] in
/-- Critical points of the extension are nondegenerate. -/
theorem isNondeg_ext (hf : ∀ t, IsMorse (𝓡 2) (fun x => f (t, x))) {t : ℝ} {x : S}
    (hx : Crit (extI f) t x) :
    IsManifoldNondegenerateCriticalPoint (𝓡 2) (fun y ↦ extI f (t, y)) x :=
  (hf (projIcc 0 1 zero_le_one t)).isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero hx

omit [CompactSpace S] [T2Space S] in
/-- The critical set of the extension is closed. -/
theorem isClosed_crit_ext : IsClosed {p : ℝ × S | Crit (extI f) p.1 p.2} :=
  (isClosed_crit f).preimage
    (((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp
      continuous_fst).prodMk continuous_snd)

/-- Finitely many boxes cover the critical points over a compact set of interior times. -/
theorem exists_cover (hf : ∀ t, IsMorse (𝓡 2) (fun x => f (t, x))) {T : Set ℝ}
    (hT : IsCompact T) (hT' : T ⊆ Ioo 0 1) :
    ∃ (L : ℕ) (br : Fin L → Box (extI f)), ∀ t ∈ T, ∀ x, Crit (extI f) t x →
      ∃ m, t ∈ (br m).J' ∧ x ∈ (br m).V := by
  set C := {p : ℝ × S | Crit (extI f) p.1 p.2} ∩ (T ×ˢ univ)
  have hC : IsCompact C :=
    (hT.prod isCompact_univ).inter_left (isClosed_crit_ext f)
  have hbox : ∀ p ∈ C, ∃ b : Box (extI f), p.1 ∈ b.J' ∧ p.2 ∈ b.V := fun p hp ↦
    exists_box (fun t ht x ↦ (contMDiffAt_ext f ht x).of_le (by simp))
      (fun t _ x hx ↦ isNondeg_ext f hf hx) (hT' hp.2.1) hp.1
  choose bx hbx using hbox
  obtain ⟨u, hcov⟩ := hC.elim_nhds_subcover' (fun p hp ↦ (bx p hp).J' ×ˢ (bx p hp).V)
    fun p hp ↦ ((bx p hp).isOpen_J'.prod (bx p hp).isOpen_V).mem_nhds
      ⟨(hbx p hp).1, (hbx p hp).2⟩
  refine ⟨u.card, fun m ↦ bx _ (u.equivFin.symm m).val.property, fun t ht x hx ↦ ?_⟩
  have hmemC : ((t, x) : ℝ × S) ∈ C := ⟨hx, ht, mem_univ x⟩
  obtain ⟨p, hp, hmem⟩ := mem_iUnion₂.1 (hcov hmemC)
  refine ⟨u.equivFin ⟨p, hp⟩, ?_⟩
  simpa using hmem

end Ext

section Family

variable [CompactSpace S] [T2Space S]

variable (f : C^∞⟮(𝓡∂ 1).prod (𝓡 2), I × S; 𝓘(ℝ), ℝ⟯) {K : ℕ} (b : Fin K → Box (extI f))

omit [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] in
/-- The perturbation is jointly smooth in the coefficients, the time and the point. -/
theorem contMDiff_pert : ContMDiff ((𝓘(ℝ, Fin K → ℝ).prod (𝓡∂ 1)).prod (𝓡 2)) 𝓘(ℝ) ∞
    (fun q : ((Fin K → ℝ) × I) × S ↦ pert b q.1.1 q.1.2 q.2) := by
  unfold pert
  refine contMDiff_finsetSum fun k _ ↦ ?_
  have h1 : ContMDiff ((𝓘(ℝ, Fin K → ℝ).prod (𝓡∂ 1)).prod (𝓡 2)) 𝓘(ℝ) ∞
      (fun q : ((Fin K → ℝ) × I) × S ↦ q.1.1 k) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k).contDiff.contMDiff).comp
      (contMDiff_fst.comp contMDiff_fst)
  have h2 : ContMDiff ((𝓘(ℝ, Fin K → ℝ).prod (𝓡∂ 1)).prod (𝓡 2)) 𝓘(ℝ) ∞
      (fun q : ((Fin K → ℝ) × I) × S ↦ (b k).α q.1.2) :=
    (b k).contDiff_α.contMDiff.comp
      (contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp contMDiff_fst))
  have h3 : ContMDiff ((𝓘(ℝ, Fin K → ℝ).prod (𝓡∂ 1)).prod (𝓡 2)) 𝓘(ℝ) ∞
      (fun q : ((Fin K → ℝ) × I) × S ↦ (b k).γ q.2) :=
    (b k).γ.contMDiff.comp contMDiff_snd
  exact h1.mul (h2.mul h3)

/-- The perturbed family, jointly in the coefficients and the path. -/
def gfam : C^∞⟮(𝓘(ℝ, Fin K → ℝ).prod (𝓡∂ 1)).prod (𝓡 2), ((Fin K → ℝ) × I) × S; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun q ↦ f (q.1.2, q.2) + pert b q.1.1 q.1.2 q.2,
    (f.contMDiff.comp ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)).add
      (contMDiff_pert f b)⟩

omit [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] in
/-- Evaluation of the perturbed family. -/
theorem gfam_apply (ε : Fin K → ℝ) (t : I) (x : S) :
    gfam f b ((ε, t), x) = f (t, x) + pert b ε t x := rfl

omit [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] in
/-- The perturbation vanishes for zero coefficients. -/
theorem pert_zero (t : ℝ) (x : S) : pert b 0 t x = 0 := by simp [pert]

omit [CompactSpace S] [T2Space S] [IsManifold (𝓡 2) ∞ S] in
/-- Slices of a smooth path are differentiable. -/
theorem mdifferentiableAt_slice (t : I) (x : S) :
    MDifferentiableAt (𝓡 2) 𝓘(ℝ) (fun y => f (t, y)) x :=
  ((f.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) x).mdifferentiableAt (by simp)

omit [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] in
/-- On `calm` the perturbed slice has the same differential. -/
theorem mfderiv_gfam_of_calm {ε : Fin K → ℝ} {t : I} {x : S} (h : ((t : ℝ), x) ∈ calm b) :
    mfderiv (𝓡 2) 𝓘(ℝ) (fun y => gfam f b ((ε, t), y)) x =
      mfderiv (𝓡 2) 𝓘(ℝ) (fun y => f (t, y)) x := by
  have hev : (fun y => gfam f b ((ε, t), y)) =ᶠ[𝓝 x] fun y => f (t, y) + pert b ε t x := by
    filter_upwards [eventually_pert_eq b h ε] with y hy
    rw [gfam_apply, hy]
  rw [hev.mfderiv_eq]
  ext v
  change mfderiv (𝓡 2) 𝓘(ℝ) ((fun y => f (t, y)) + fun _ => pert b ε t x) x v = _
  rw [mfderiv_add (mdifferentiableAt_slice f t x) mdifferentiableAt_const, mfderiv_const]
  erw [add_apply]
  exact add_zero _

omit [T2Space S] in
/-- For small coefficients the perturbed slices have the same critical points. -/
theorem eventually_crit_iff : ∀ᶠ ε in 𝓝 (0 : Fin K → ℝ), ∀ (t : I) (x : S),
    mfderiv (𝓡 2) 𝓘(ℝ) (fun y => gfam f b ((ε, t), y)) x = 0 ↔ Crit (extI f) t x := by
  set Z := {q : ((Fin K → ℝ) × I) × S |
    mfderiv (𝓡 2) 𝓘(ℝ) (fun y => gfam f b (q.1, y)) q.2 = 0} ∩
      {q | ((q.1.2 : ℝ), q.2) ∈ calm b}ᶜ
  have hZ : IsClosed Z := (isClosed_crit (gfam f b)).inter (IsOpen.isClosed_compl
    ((isOpen_calm b).preimage ((continuous_subtypeVal.comp (continuous_snd.comp
      continuous_fst)).prodMk continuous_snd)))
  have hZ' : IsClosed ((fun q : ((Fin K → ℝ) × I) × S ↦ q.1.1) '' Z) := by
    rw [show (fun q : ((Fin K → ℝ) × I) × S ↦ q.1.1) = Prod.fst ∘ Prod.fst from rfl, image_comp]
    exact isClosedMap_fst_of_compactSpace _ (isClosedMap_fst_of_compactSpace _ hZ)
  have h0 : (0 : Fin K → ℝ) ∉ (fun q : ((Fin K → ℝ) × I) × S ↦ q.1.1) '' Z := by
    rintro ⟨⟨⟨ε, t⟩, x⟩, ⟨hc, hn⟩, rfl⟩
    refine hn (crit_subset_calm b ((crit_ext_iff f t x).2 ?_))
    have hc' : mfderiv (𝓡 2) 𝓘(ℝ) (fun y => gfam f b ((0, t), y)) x = 0 := hc
    have heq : (fun y => gfam f b ((0, t), y)) = fun y => f (t, y) := by
      funext y
      simp [gfam_apply, pert]
    rwa [heq] at hc'
  filter_upwards [hZ'.isOpen_compl.mem_nhds h0] with ε hε t x
  constructor
  · intro hc
    have hcalm : ((t : ℝ), x) ∈ calm b := by
      by_contra hn
      exact hε ⟨((ε, t), x), ⟨hc, hn⟩, rfl⟩
    rw [mfderiv_gfam_of_calm f b hcalm] at hc
    exact (crit_ext_iff f t x).2 hc
  · intro hc
    rw [mfderiv_gfam_of_calm f b (crit_subset_calm b hc)]
    exact (crit_ext_iff f t x).1 hc

omit [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] in
/-- Near a critical point of `f` the perturbed slice is the slice of `f` plus a constant. -/
theorem gfam_eventuallyEq {ε : Fin K → ℝ} {t : I} {x : S} (h : ((t : ℝ), x) ∈ calm b) :
    (fun y => gfam f b ((ε, t), y)) =ᶠ[𝓝 x] fun y => f (t, y) + pert b ε t x := by
  filter_upwards [eventually_pert_eq b h ε] with y hy
  rw [gfam_apply, hy]

omit [T2Space S] in
/-- For small coefficients the perturbed slices are Morse. -/
theorem eventually_isMorse (hf : ∀ t, IsMorse (𝓡 2) (fun x => f (t, x))) :
    ∀ᶠ ε in 𝓝 (0 : Fin K → ℝ), ∀ t : I, IsMorse (𝓡 2) (fun y => gfam f b ((ε, t), y)) := by
  filter_upwards [eventually_crit_iff f b] with ε hε t
  refine isMorse_iff.2 ⟨(gfam f b).contMDiff.comp (contMDiff_const.prodMk contMDiff_id),
    fun x hx ↦ ?_⟩
  have hc : Crit (extI f) t x :=
    (hε t x).1 ((mfderiv_eq_zero_iff_chart _ x (mem_extChartAt_source x)).2 hx)
  have hnd := (hf t).isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
    ((crit_ext_iff f t x).1 hc)
  have hnd' : IsManifoldNondegenerateCriticalPoint (𝓡 2)
      (fun y => f (t, y) + pert b ε t x) x := by
    rw [isManifoldNondegenerateCriticalPoint_iff] at hnd ⊢
    exact (isNondegenerateCriticalPoint_add_const_iff (f := (fun y => f (t, y)) ∘
      (extChartAt (𝓡 2) x).symm) (pert b ε t x)).2 hnd
  exact hnd'.congr_of_eventuallyEq (gfam_eventuallyEq f b (crit_subset_calm b hc)).symm

/-- The perturbed height over `ℝ`. -/
def Gr (ε : Fin K → ℝ) (p : ℝ × S) : ℝ := extI f p + pert b ε p.1 p.2

omit [CompactSpace S] [T2Space S] [IsManifold (𝓡 2) ∞ S] in
/-- The perturbation is differentiable in time. -/
theorem differentiableAt_pert (ε : Fin K → ℝ) (x : S) (t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ pert b ε s x) t := by
  unfold pert
  refine DifferentiableAt.fun_sum fun k _ ↦ ?_
  exact (((b k).contDiff_α.differentiable (by simp) t).mul_const _).const_mul _

omit [CompactSpace S] [T2Space S] [IsManifold (𝓡 2) ∞ S] in
/-- The extension is differentiable in time at interior times. -/
theorem differentiableAt_extI {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (x : S) :
    DifferentiableAt ℝ (fun s ↦ extI f (s, x)) t := by
  have h := (contMDiffAt_ext f ht x).comp t (contMDiffAt_id.prodMk contMDiffAt_const)
  exact (h.mdifferentiableAt (by simp)).differentiableAt

omit [CompactSpace S] [T2Space S] [IsManifold (𝓡 2) ∞ S] in
/-- **Envelope formula.** Along a branch of critical points the perturbed height has the
derivative of the height at the frozen point. -/
theorem hasDerivAt_branch (bx : Box (extI f)) {t : ℝ} (ht : t ∈ bx.J) (ε : Fin K → ℝ) :
    HasDerivAt (fun s ↦ Gr f b ε (s, bx.ψ s)) (deriv (fun s ↦ Gr f b ε (s, bx.ψ t)) t) t := by
  have hI := bx.J_subset ht
  have hF1 : DifferentiableAt ℝ (fun s ↦ extI f (s, bx.ψ s)) t :=
    (bx.smooth_value t ht).differentiableAt (by simp)
  have hF2 := differentiableAt_extI f hI (bx.ψ t)
  have hP2 := differentiableAt_pert f b ε (bx.ψ t) t
  have hF : HasDerivAt (fun s ↦ extI f (s, bx.ψ s)) (deriv (fun s ↦ extI f (s, bx.ψ t)) t) t := by
    have h := hF1.hasDerivAt
    have he : deriv (fun s ↦ extI f (s, bx.ψ s)) t = deriv (fun s ↦ extI f (s, bx.ψ t)) t := by
      rw [← fderiv_apply_one_eq_deriv, ← fderiv_apply_one_eq_deriv, bx.fderiv_value t ht]
    rwa [he] at h
  have hcrit := bx.crit_ψ ht
  have htend : Tendsto (fun s ↦ (s, bx.ψ s)) (𝓝 t) (𝓝 (t, bx.ψ t)) :=
    (continuousAt_id.prodMk (bx.smooth_ψ t ht).continuousAt).tendsto
  have hPeq : (fun s ↦ pert b ε s (bx.ψ s)) =ᶠ[𝓝 t] fun s ↦ pert b ε s (bx.ψ t) := by
    filter_upwards [htend.eventually (Filter.eventually_all.2 (eventually_term_eq b hcrit))]
      with s hs
    simp only [pert]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hs k]
  have hP : HasDerivAt (fun s ↦ pert b ε s (bx.ψ s)) (deriv (fun s ↦ pert b ε s (bx.ψ t)) t) t :=
    hP2.hasDerivAt.congr_of_eventuallyEq hPeq
  have hsum := hF.add hP
  have hd : deriv (fun s ↦ Gr f b ε (s, bx.ψ t)) t =
      deriv (fun s ↦ extI f (s, bx.ψ t)) t + deriv (fun s ↦ pert b ε s (bx.ψ t)) t :=
    deriv_add hF2 hP2
  rw [hd]
  exact hsum

/-- Difference of the heights along two branches. -/
def dd (m n : Box (extI f)) (s : ℝ) : ℝ := extI f (s, m.ψ s) - extI f (s, n.ψ s)

/-- Coefficients of the perturbation along two branches. -/
def aa (m n : Box (extI f)) (s : ℝ) (k : Fin K) : ℝ :=
  (b k).α s * (b k).γ (m.ψ s) - (b k).α s * (b k).γ (n.ψ s)

omit [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] in
/-- The affine family along two branches is the difference of the perturbed heights. -/
theorem aff_dd_aa (m n : Box (extI f)) (s : ℝ) (ε : Fin K → ℝ) :
    aff (dd f m n) (aa f b m n) (s, ε) = Gr f b ε (s, m.ψ s) - Gr f b ε (s, n.ψ s) := by
  simp only [aff, dd, aa, Gr, pert, mul_sub, Finset.sum_sub_distrib]
  ring

end Family

section Small

/-- A set without accumulation points in a compact space is finite. -/
theorem finite_of_eventually {X : Type*} [TopologicalSpace X] [CompactSpace X] {T : Set X}
    (h : ∀ t₀, ∀ᶠ t in 𝓝 t₀, t ∈ T → t = t₀) : T.Finite := by
  obtain ⟨u, -, hu⟩ := isCompact_univ.elim_nhds_subcover (fun t₀ ↦ {t | t ∈ T → t = t₀})
    fun t₀ _ ↦ h t₀
  refine u.finite_toSet.subset fun t ht ↦ ?_
  obtain ⟨t₀, ht₀, h'⟩ := mem_iUnion₂.1 (hu (mem_univ t))
  rw [h' ht]
  exact ht₀

/-- A function of time with nonzero derivative has nonzero derivative on the unit interval. -/
theorem mfderiv_comp_val_ne_zero {h : ℝ → ℝ} {t : I} (hd : HasDerivAt h (deriv h t) t)
    (hne : deriv h t ≠ 0) : mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun s : I ↦ h s) t ≠ 0 := by
  intro h0
  have hv : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : I → ℝ) t :=
    (contMDiff_subtypeVal_Icc (n := 1) t).mdifferentiableAt one_ne_zero
  have hh : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) h t := hd.differentiableAt.mdifferentiableAt
  have hc := mfderiv_comp (f := (Subtype.val : I → ℝ)) (g := h) t hh hv
  have h1 := congrArg (fun L ↦ L 1) hc
  simp only [Function.comp_def] at h1
  rw [h0] at h1
  simp only [zero_apply, ContinuousLinearMap.coe_comp, comp_apply,
    mfderiv_subtypeVal_Icc_one, mfderiv_eq_fderiv] at h1
  apply hne
  rw [hd.hasFDerivAt.fderiv] at h1
  have h2 := h1.symm
  simp at h2
  exact h2.resolve_left fun h3 ↦ one_ne_zero (α := ℝ) h3

end Small

omit [IsManifold (𝓡 2) ∞ S] in
/-- The time bump is one only inside the branch interval. -/
theorem Box.J'_subset {F : ℝ × S → ℝ} (bx : Box F) : bx.J' ⊆ bx.J := fun t ht ↦
  bx.tsupport_α (subset_tsupport _ (by rw [mem_support, bx.α_eq_one t ht]; exact one_ne_zero))

section Main

variable [CompactSpace S] [T2Space S] (f : C^∞⟮(𝓡∂ 1).prod (𝓡 2), I × S; 𝓘(ℝ), ℝ⟯) {K : ℕ}
  (b : Fin K → Box (extI f))

/-- The perturbed path with coefficients `ε`. -/
def gε (ε : Fin K → ℝ) : C^∞⟮(𝓡∂ 1).prod (𝓡 2), I × S; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun q ↦ gfam f b ((ε, q.1), q.2),
    (gfam f b).contMDiff.comp ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)⟩

omit [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] in
/-- Evaluation of the perturbed path. -/
theorem gε_apply (ε : Fin K → ℝ) (t : I) (x : S) : gε f b ε (t, x) = Gr f b ε (t, x) := by
  simp only [gε, Gr, extI_val]
  rfl

omit [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] in
/-- The perturbed path with zero coefficients is `f`. -/
theorem gε_zero : gε f b 0 = f := by
  ext q
  simp [gε, gfam_apply, pert]

omit [CompactSpace S] [T2Space S] in
/-- The perturbed path depends continuously on the coefficients. -/
theorem continuous_gε : Continuous (gε f b) := by
  refine ContMDiff.continuous_manifoldWeakWhitney (I' := 𝓘(ℝ, Fin K → ℝ)) ?_
  exact (gfam f b).contMDiff.comp ((contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
    (contMDiff_snd.comp contMDiff_snd))

omit [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] in
/-- The perturbation vanishes at a point that no box term sees. -/
theorem pert_eq_zero_of_inactive {ε : Fin K → ℝ} {t : ℝ} {x : S}
    (h : ∀ k, (b k).α t * (b k).γ x = 0) : pert b ε t x = 0 := by
  simp [pert, h]

omit [CompactSpace S] [T2Space S] [IsManifold (𝓡 2) ∞ S] in
/-- A critical point that no box term sees lies outside the covered times. -/
theorem notMem_of_inactive {c₀ : ℝ}
    (hb : ∀ t ∈ Icc c₀ (1 - c₀), ∀ x, Crit (extI f) t x → ∃ k, t ∈ (b k).J' ∧ x ∈ (b k).V)
    {t : ℝ} {x : S} (hx : Crit (extI f) t x) (h : ∀ k, (b k).α t * (b k).γ x = 0) :
    t ∉ Icc c₀ (1 - c₀) := by
  intro ht
  obtain ⟨k, hk, hkV⟩ := hb t ht x hx
  have := h k
  rw [(b k).coeff_eq_one hk hkV hx] at this
  exact one_ne_zero this

omit [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] in
/-- A tie of the perturbed path at a time without `f`-ties has an active point. -/
theorem exists_active {c₀ : ℝ}
    (hb : ∀ t ∈ Icc c₀ (1 - c₀), ∀ x, Crit (extI f) t x → ∃ k, t ∈ (b k).J' ∧ x ∈ (b k).V)
    (hends : ∀ t : I, ((t : ℝ) < c₀ ∨ 1 - c₀ < t) → ∀ x y, ¬ Tie f t x y) {ε : Fin K → ℝ}
    (hcrit : ∀ (t : I) x, mfderiv (𝓡 2) 𝓘(ℝ) (fun z ↦ gε f b ε (t, z)) x = 0 ↔
      Crit (extI f) t x)
    {t : I} {x y : S} (h : Tie (gε f b ε) t x y) :
    ∃ k, (b k).α t * (b k).γ x ≠ 0 ∨ (b k).α t * (b k).γ y ≠ 0 := by
  by_contra hn
  push Not at hn
  obtain ⟨hxy, hx, hy, hv⟩ := h
  have hx' := (hcrit t x).1 hx
  have hnot := notMem_of_inactive f b hb hx' fun k ↦ (hn k).1
  have ht : (t : ℝ) < c₀ ∨ 1 - c₀ < t := by
    simp only [mem_Icc, not_and_or, not_le] at hnot
    exact hnot
  refine hends t ht x y ⟨hxy, (crit_ext_iff f t x).1 hx', (crit_ext_iff f t y).1
    ((hcrit t y).1 hy), ?_⟩
  rw [gε_apply, gε_apply] at hv
  simpa [Gr, extI_val, pert_eq_zero_of_inactive f b fun k ↦ (hn k).1,
    pert_eq_zero_of_inactive f b fun k ↦ (hn k).2] using hv

/-- The data and genericity conditions the final perturbation satisfies. -/
structure Good (c₀ : ℝ) (T₀ : Set ℝ) {L : ℕ} (br : Fin L → Box (extI f)) (ε : Fin K → ℝ) :
    Prop where
  /-- The perturbing boxes cover the critical points over the middle times. -/
  hb : ∀ t ∈ Icc c₀ (1 - c₀), ∀ x, Crit (extI f) t x → ∃ k, t ∈ (b k).J' ∧ x ∈ (b k).V
  /-- `f` has no ties near the ends. -/
  hends : ∀ t : I, ((t : ℝ) < c₀ ∨ 1 - c₀ < t) → ∀ x y, ¬ Tie f t x y
  /-- The perturbed slices have the critical points of `f`. -/
  hcrit : ∀ (t : I) x, mfderiv (𝓡 2) 𝓘(ℝ) (fun z ↦ gε f b ε (t, z)) x = 0 ↔
    Crit (extI f) t x
  /-- The time bumps are supported in `T₀`. -/
  hT : ∀ k, tsupport (b k).α ⊆ T₀
  /-- The analysis branches cover the critical points over `T₀`. -/
  hbr : ∀ t ∈ T₀, ∀ x, Crit (extI f) t x → ∃ m, t ∈ (br m).J' ∧ x ∈ (br m).V
  /-- Zeros of the affine families along pairs of branches are transverse. -/
  P1 : ∀ m n, ∀ t, t ∈ (br m).J → t ∈ (br n).J → aa f b (br m) (br n) t ≠ 0 →
    aff (dd f (br m) (br n)) (aa f b (br m) (br n)) (t, ε) = 0 →
      deriv (fun s ↦ aff (dd f (br m) (br n)) (aa f b (br m) (br n)) (s, ε)) t ≠ 0
  /-- Two independent affine families do not vanish together. -/
  P2 : ∀ m n m' n', ∀ t, t ∈ (br m).J → t ∈ (br n).J → t ∈ (br m').J → t ∈ (br n').J →
    (∃ k₀ k, aa f b (br m) (br n) t k₀ ≠ 0 ∧ aa f b (br m) (br n) t k = 0 ∧
      aa f b (br m') (br n') t k ≠ 0) →
    ¬ (aff (dd f (br m) (br n)) (aa f b (br m) (br n)) (t, ε) = 0 ∧
      aff (dd f (br m') (br n')) (aa f b (br m') (br n')) (t, ε) = 0)

variable {f b} {c₀ : ℝ} {T₀ : Set ℝ} {L : ℕ} {br : Fin L → Box (extI f)} {ε : Fin K → ℝ}

omit [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] in
/-- A tie point lies on a branch of the analysis cover. -/
theorem Good.exists_branch (hG : Good f b c₀ T₀ br ε) {t : I} {x y : S}
    (h : Tie (gε f b ε) t x y) (z : S) (hz : mfderiv (𝓡 2) 𝓘(ℝ) (fun w ↦ gε f b ε (t, w)) z = 0) :
    ∃ m, (t : ℝ) ∈ (br m).J' ∧ z ∈ (br m).V ∧ z = (br m).ψ t := by
  obtain ⟨k, hk⟩ := exists_active f b hG.hb hG.hends hG.hcrit h
  have hα : (b k).α t ≠ 0 := by
    rcases hk with hk | hk <;> exact left_ne_zero_of_mul hk
  have hT := hG.hT k (subset_tsupport _ hα)
  have hc := (hG.hcrit t z).1 hz
  obtain ⟨m, hm, hmV⟩ := hG.hbr _ hT z hc
  exact ⟨m, hm, hmV, ((br m).crit_iff _ ((br m).J'_subset hm) z hmV).1 hc⟩

omit [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] in
/-- Along the branches of a tie the coefficient vector does not vanish. -/
theorem Good.aa_ne (hG : Good f b c₀ T₀ br ε) {t : I} {x y : S}
    (h : Tie (gε f b ε) t x y) {m n : Fin L} (hx : x = (br m).ψ t) (hy : y = (br n).ψ t) :
    aa f b (br m) (br n) t ≠ 0 := by
  obtain ⟨k, hk⟩ := exists_active f b hG.hb hG.hends hG.hcrit h
  have hxc := (hG.hcrit t x).1 h.2.1
  have hyc := (hG.hcrit t y).1 h.2.2.1
  intro h0
  have h1 := congrFun h0 k
  simp only [aa, Pi.zero_apply, ← hx, ← hy, sub_eq_zero] at h1
  rcases hk with hk | hk
  · exact hk (h1.trans ((b k).coeff_eq_zero hxc hyc h.1 hk))
  · exact hk (h1.symm.trans ((b k).coeff_eq_zero hyc hxc h.1.symm hk))

omit [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] in
/-- The affine family along the branches of a pair is the difference of its values. -/
theorem aff_tie {t : I} {x y : S} {m n : Fin L} (hx : x = (br m).ψ t) (hy : y = (br n).ψ t) :
    aff (dd f (br m) (br n)) (aa f b (br m) (br n)) ((t : ℝ), ε) =
      gε f b ε (t, x) - gε f b ε (t, y) := by
  rw [aff_dd_aa, gε_apply, gε_apply, hx, hy]

omit [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] in
/-- Ties are transverse. -/
theorem Good.transverse (hG : Good f b c₀ T₀ br ε) {t : I} {x y : S}
    (h : Tie (gε f b ε) t x y) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun s ↦ gε f b ε (s, x) - gε f b ε (s, y)) t ≠ 0 := by
  obtain ⟨m, hm, -, hx⟩ := hG.exists_branch h x h.2.1
  obtain ⟨n, hn, -, hy⟩ := hG.exists_branch h y h.2.2.1
  have hmJ := (br m).J'_subset hm
  have hnJ := (br n).J'_subset hn
  have hne := hG.P1 m n t hmJ hnJ (hG.aa_ne h hx hy)
    (by rw [aff_tie hx hy, h.2.2.2, sub_self])
  set H : ℝ → ℝ := fun s ↦ Gr f b ε (s, x) - Gr f b ε (s, y)
  have hI := (br m).J_subset hmJ
  have hHd : DifferentiableAt ℝ H t :=
    ((differentiableAt_extI f hI x).add (differentiableAt_pert f b ε x t)).sub
      ((differentiableAt_extI f hI y).add (differentiableAt_pert f b ε y t))
  have hA : HasDerivAt (fun s ↦ aff (dd f (br m) (br n)) (aa f b (br m) (br n)) (s, ε))
      (deriv H t) t := by
    have h1 := ((hasDerivAt_branch f b (br m) hmJ ε).sub (hasDerivAt_branch f b (br n) hnJ ε))
    have hd : deriv H t = deriv (fun s ↦ Gr f b ε (s, (br m).ψ t)) t -
        deriv (fun s ↦ Gr f b ε (s, (br n).ψ t)) t := by
      rw [← hx, ← hy]
      exact deriv_sub ((differentiableAt_extI f hI _).add (differentiableAt_pert f b ε _ t))
        ((differentiableAt_extI f hI _).add (differentiableAt_pert f b ε _ t))
    rw [hd]
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    exact aff_dd_aa f b _ _ s ε
  rw [hA.deriv] at hne
  have hfun : (fun s : I ↦ gε f b ε (s, x) - gε f b ε (s, y)) = fun s : I ↦ H s := by
    funext s
    simp only [H, gε_apply]
  rw [hfun]
  exact mfderiv_comp_val_ne_zero hHd.hasDerivAt hne

omit [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] in
/-- Two inactive critical points never tie. -/
theorem Good.not_tie_inactive (hG : Good f b c₀ T₀ br ε) {t : I} {w w' : S}
    (h : Tie (gε f b ε) t w w') (hw : ∀ k, (b k).α t * (b k).γ w = 0) :
    ¬ ∀ k, (b k).α t * (b k).γ w' = 0 := by
  intro hw'
  obtain ⟨k, hk⟩ := exists_active f b hG.hb hG.hends hG.hcrit h
  rcases hk with hk | hk
  · exact hk (hw k)
  · exact hk (hw' k)

omit [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] in
/-- The rank condition from an active point of the second pair outside the first. -/
theorem Good.rank (hG : Good f b c₀ T₀ br ε) {t : I} {x y x' y' z : S}
    (h : Tie (gε f b ε) t x y) (h' : Tie (gε f b ε) t x' y') {m n m' n' : Fin L}
    (hx : x = (br m).ψ t) (hy : y = (br n).ψ t) (hx' : x' = (br m').ψ t)
    (hy' : y' = (br n').ψ t) (hz : z = x' ∨ z = y') (hzx : z ≠ x) (hzy : z ≠ y) {k : Fin K}
    (hk : (b k).α t * (b k).γ z ≠ 0) :
    ∃ k₀ k, aa f b (br m) (br n) t k₀ ≠ 0 ∧ aa f b (br m) (br n) t k = 0 ∧
      aa f b (br m') (br n') t k ≠ 0 := by
  have cx := (hG.hcrit t x).1 h.2.1
  have cy := (hG.hcrit t y).1 h.2.2.1
  have cx' := (hG.hcrit t x').1 h'.2.1
  have cy' := (hG.hcrit t y').1 h'.2.2.1
  have cz : Crit (extI f) t z := by rcases hz with rfl | rfl <;> assumption
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 (hG.aa_ne h hx hy)
  refine ⟨k₀, k, hk₀, ?_, ?_⟩
  · simp only [aa, ← hx, ← hy, (b k).coeff_eq_zero cz cx hzx hk,
      (b k).coeff_eq_zero cz cy hzy hk, sub_self]
  · simp only [aa, ← hx', ← hy']
    rcases hz with rfl | rfl
    · rw [(b k).coeff_eq_zero cx' cy' h'.1 hk, sub_zero]
      exact hk
    · rw [(b k).coeff_eq_zero cy' cx' h'.1.symm hk, zero_sub, neg_ne_zero]
      exact hk

omit [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] in
/-- Ties are unique up to order. -/
theorem Good.unique (hG : Good f b c₀ T₀ br ε) {t : I} {x y x' y' : S}
    (h : Tie (gε f b ε) t x y) (h' : Tie (gε f b ε) t x' y') :
    (x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x) := by
  by_contra hne
  push Not at hne
  obtain ⟨m, hm, -, hx⟩ := hG.exists_branch h x h.2.1
  obtain ⟨n, hn, -, hy⟩ := hG.exists_branch h y h.2.2.1
  obtain ⟨m', hm', -, hx'⟩ := hG.exists_branch h x' h'.2.1
  obtain ⟨n', hn', -, hy'⟩ := hG.exists_branch h y' h'.2.2.1
  have hz0 : aff (dd f (br m) (br n)) (aa f b (br m) (br n)) ((t : ℝ), ε) = 0 := by
    rw [aff_tie hx hy, h.2.2.2, sub_self]
  have hz0' : aff (dd f (br m') (br n')) (aa f b (br m') (br n')) ((t : ℝ), ε) = 0 := by
    rw [aff_tie hx' hy', h'.2.2.2, sub_self]
  by_cases c1 : ∃ z k, (z = x' ∨ z = y') ∧ z ≠ x ∧ z ≠ y ∧ (b k).α t * (b k).γ z ≠ 0
  · obtain ⟨z, k, hz, hzx, hzy, hk⟩ := c1
    exact hG.P2 m n m' n' t ((br m).J'_subset hm) ((br n).J'_subset hn)
      ((br m').J'_subset hm') ((br n').J'_subset hn')
      (hG.rank h h' hx hy hx' hy' hz hzx hzy hk) ⟨hz0, hz0'⟩
  by_cases c2 : ∃ z k, (z = x ∨ z = y) ∧ z ≠ x' ∧ z ≠ y' ∧ (b k).α t * (b k).γ z ≠ 0
  · obtain ⟨z, k, hz, hzx, hzy, hk⟩ := c2
    exact hG.P2 m' n' m n t ((br m').J'_subset hm') ((br n').J'_subset hn')
      ((br m).J'_subset hm) ((br n).J'_subset hn)
      (hG.rank h' h hx' hy' hx hy hz hzx hzy hk) ⟨hz0', hz0⟩
  push Not at c1 c2
  obtain ⟨k, hk⟩ := exists_active f b hG.hb hG.hends hG.hcrit h
  rcases hk with hk | hk
  · have hxin : x = x' ∨ x = y' := by
      by_contra hc
      push Not at hc
      exact hk (c2 x k (Or.inl rfl) hc.1 hc.2)
    rcases hxin with e | e
    · have hyy' : y ≠ y' := fun e2 ↦ hne.1 e.symm e2.symm
      refine hG.not_tie_inactive (w := y) (w' := y') ⟨hyy', h.2.2.1, h'.2.2.1, ?_⟩
        (fun k ↦ c2 y k (Or.inr rfl) (by rw [← e]; exact h.1.symm) hyy')
        (fun k ↦ c1 y' k (Or.inr rfl) (by rw [e]; exact h'.1.symm) fun e2 ↦ hyy' e2.symm)
      rw [← h.2.2.2, ← h'.2.2.2, e]
    · have hyx' : y ≠ x' := fun e2 ↦ hne.2 e2.symm e.symm
      refine hG.not_tie_inactive (w := y) (w' := x') ⟨hyx', h.2.2.1, h'.2.1, ?_⟩
        (fun k ↦ c2 y k (Or.inr rfl) hyx' (by rw [← e]; exact h.1.symm))
        (fun k ↦ c1 x' k (Or.inl rfl) (by rw [e]; exact h'.1) fun e2 ↦ hyx' e2.symm)
      rw [← h.2.2.2, h'.2.2.2, e]
  · have hyin : y = x' ∨ y = y' := by
      by_contra hc
      push Not at hc
      exact hk (c2 y k (Or.inr rfl) hc.1 hc.2)
    rcases hyin with e | e
    · have hxy' : x ≠ y' := fun e2 ↦ hne.2 e.symm e2.symm
      refine hG.not_tie_inactive (w := x) (w' := y') ⟨hxy', h.2.1, h'.2.2.1, ?_⟩
        (fun k ↦ c2 x k (Or.inl rfl) (by rw [← e]; exact h.1) hxy')
        (fun k ↦ c1 y' k (Or.inr rfl) (fun e2 ↦ hxy' e2.symm) (by rw [e]; exact h'.1.symm))
      rw [h.2.2.2, ← h'.2.2.2, e]
    · have hxx' : x ≠ x' := fun e2 ↦ hne.1 e2.symm e.symm
      refine hG.not_tie_inactive (w := x) (w' := x') ⟨hxx', h.2.1, h'.2.1, ?_⟩
        (fun k ↦ c2 x k (Or.inl rfl) hxx' (by rw [← e]; exact h.1))
        (fun k ↦ c1 x' k (Or.inl rfl) (fun e2 ↦ hxx' e2.symm) (by rw [e]; exact h'.1))
      rw [h.2.2.2, h'.2.2.2, e]

omit [CompactSpace S] [T2Space S] [IsManifold (𝓡 2) ∞ S] in
/-- The affine family along two branches is differentiable in time. -/
theorem differentiableAt_aff {m n : Box (extI f)} {t : ℝ} (hm : t ∈ m.J) (hn : t ∈ n.J) :
    DifferentiableAt ℝ (fun s ↦ aff (dd f m n) (aa f b m n) (s, ε)) t := by
  have hfun : (fun s ↦ aff (dd f m n) (aa f b m n) (s, ε)) =
      fun s ↦ Gr f b ε (s, m.ψ s) - Gr f b ε (s, n.ψ s) := funext fun s ↦ aff_dd_aa f b m n s ε
  rw [hfun]
  exact ((hasDerivAt_branch f b m hm ε).sub (hasDerivAt_branch f b n hn ε)).differentiableAt

/-- The tie times are finite. -/
theorem Good.finite (hG : Good f b c₀ T₀ br ε)
    (hM : ∀ t : I, IsMorse (𝓡 2) (fun x ↦ gε f b ε (t, x))) :
    {t : I | ∃ x y, Tie (gε f b ε) t x y}.Finite := by
  classical
  refine finite_of_eventually fun t₀ ↦ ?_
  by_cases h0 : ∃ x y, Tie (gε f b ε) t₀ x y
  · obtain ⟨x, y, hxy⟩ := h0
    obtain ⟨m, hm, hxV, hx⟩ := hG.exists_branch hxy x hxy.2.1
    obtain ⟨n, hn, hyV, hy⟩ := hG.exists_branch hxy y hxy.2.2.1
    have hmJ := (br m).J'_subset hm
    have hnJ := (br n).J'_subset hn
    set V : S → Set S := fun c ↦ if c = x then (br m).V else if c = y then (br n).V else univ
    have hV : ∀ c, V c ∈ 𝓝 c := by
      intro c
      by_cases hcx : c = x
      · simp only [V, hcx, ↓reduceIte]
        exact (br m).isOpen_V.mem_nhds hxV
      · by_cases hcy : c = y
        · subst hcy
          simp only [V, hcx, ↓reduceIte]
          exact (br n).isOpen_V.mem_nhds hyV
        · simp only [V, hcx, hcy, ↓reduceIte]
          exact univ_mem
    set A : ℝ → ℝ := fun s ↦ aff (dd f (br m) (br n)) (aa f b (br m) (br n)) (s, ε)
    have hA0 : A t₀ = 0 := by
      simp only [A]
      rw [aff_tie hx hy, hxy.2.2.2, sub_self]
    have hAd := (differentiableAt_aff (ε := ε) (b := b) hmJ hnJ).hasDerivAt
    have hne := hG.P1 m n t₀ hmJ hnJ (hG.aa_ne hxy hx hy) hA0
    have hev := hAd.eventually_ne (c := 0) hne
    rw [eventually_nhdsWithin_iff] at hev
    have hval := continuous_subtypeVal.continuousAt (x := t₀)
    filter_upwards [eventually_tie_near (gε f b ε) (hM t₀) hV,
      hval.preimage_mem_nhds ((br m).isOpen_J.mem_nhds hmJ),
      hval.preimage_mem_nhds ((br n).isOpen_J.mem_nhds hnJ),
      hval.eventually hev] with t hnear htm htn hne' ht
    obtain ⟨x', y', h'⟩ := ht
    obtain ⟨c, d, hcd, hx'c, hy'd⟩ := hnear x' y' h'
    by_contra htt
    have hne'' := hne' fun e ↦ htt (Subtype.ext e)
    have cx' := (hG.hcrit t x').1 h'.2.1
    have cy' := (hG.hcrit t y').1 h'.2.2.1
    have hxy' : x ≠ y := hxy.1
    rcases hG.unique hxy hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [V, hxy'.symm, ↓reduceIte] at hx'c hy'd
      have e1 := ((br m).crit_iff _ htm x' hx'c).1 cx'
      have e2 := ((br n).crit_iff _ htn y' hy'd).1 cy'
      apply hne''
      rw [aff_tie e1 e2, h'.2.2.2, sub_self]
    · simp only [V, hxy'.symm, ↓reduceIte] at hx'c hy'd
      have e1 := ((br n).crit_iff _ htn x' hx'c).1 cx'
      have e2 := ((br m).crit_iff _ htm y' hy'd).1 cy'
      apply hne''
      rw [aff_tie e2 e1, h'.2.2.2, sub_self]
  · filter_upwards [eventually_not_tie (gε f b ε) (hM t₀) fun x y h ↦ h0 ⟨x, y, h⟩]
      with t ht hex
    obtain ⟨x, y, h⟩ := hex
    exact (ht x y h).elim

end Main

section Final

variable [CompactSpace S] [T2Space S] (f : C^∞⟮(𝓡∂ 1).prod (𝓡 2), I × S; 𝓘(ℝ), ℝ⟯) {K : ℕ}
  (b : Fin K → Box (extI f))

omit [CompactSpace S] [T2Space S] [IsManifold (𝓡 2) ∞ S] in
/-- The difference of heights along two branches is `C²`. -/
theorem contDiffAt_dd {m n : Box (extI f)} {t : ℝ} (hm : t ∈ m.J) (hn : t ∈ n.J) :
    ContDiffAt ℝ 2 (dd f m n) t :=
  (m.smooth_value t hm).sub (n.smooth_value t hn)

omit [CompactSpace S] [T2Space S] [IsManifold (𝓡 2) ∞ S] in
/-- A box term along a branch is `C²`. -/
theorem contDiffAt_coeff (k : Fin K) {m : Box (extI f)} {t : ℝ} (hm : t ∈ m.J) :
    ContDiffAt ℝ 2 (fun s ↦ (b k).α s * (b k).γ (m.ψ s)) t := by
  have hγ : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 2 (fun s ↦ (b k).γ (m.ψ s)) t :=
    ((b k).γ.contMDiff.of_le (by simp)).contMDiffAt.comp t (m.smooth_ψ t hm)
  exact ((b k).contDiff_α.contDiffAt.of_le (by simp)).mul (contMDiffAt_iff_contDiffAt.1 hγ)

omit [CompactSpace S] [T2Space S] [IsManifold (𝓡 2) ∞ S] in
/-- The coefficients along two branches are `C²`. -/
theorem contDiffAt_aa (k : Fin K) {m n : Box (extI f)} {t : ℝ} (hm : t ∈ m.J) (hn : t ∈ n.J) :
    ContDiffAt ℝ 2 (fun s ↦ aa f b m n s k) t :=
  (contDiffAt_coeff f b k hm).sub (contDiffAt_coeff f b k hn)

omit [CompactSpace S] [T2Space S] [IsManifold (𝓡 2) ∞ S] in
/-- Generic coefficients satisfy the transversality conditions. -/
theorem ae_generic {L : ℕ} (br : Fin L → Box (extI f)) :
    ∀ᵐ ε ∂(volume : Measure (Fin K → ℝ)),
      (∀ m n, ∀ t, t ∈ (br m).J → t ∈ (br n).J → aa f b (br m) (br n) t ≠ 0 →
        aff (dd f (br m) (br n)) (aa f b (br m) (br n)) (t, ε) = 0 →
          deriv (fun s ↦ aff (dd f (br m) (br n)) (aa f b (br m) (br n)) (s, ε)) t ≠ 0) ∧
      (∀ m n m' n', ∀ t, t ∈ (br m).J → t ∈ (br n).J → t ∈ (br m').J → t ∈ (br n').J →
        (∃ k₀ k, aa f b (br m) (br n) t k₀ ≠ 0 ∧ aa f b (br m) (br n) t k = 0 ∧
          aa f b (br m') (br n') t k ≠ 0) →
        ¬ (aff (dd f (br m) (br n)) (aa f b (br m) (br n)) (t, ε) = 0 ∧
          aff (dd f (br m') (br n')) (aa f b (br m') (br n')) (t, ε) = 0)) := by
  refine (ae_all_iff.2 fun m ↦ ae_all_iff.2 fun n ↦ ?_).and
    (ae_all_iff.2 fun m ↦ ae_all_iff.2 fun n ↦ ae_all_iff.2 fun m' ↦ ae_all_iff.2 fun n' ↦ ?_)
  · filter_upwards [ae_hasDerivAt_ne
      (U := {t | t ∈ (br m).J ∧ t ∈ (br n).J ∧ aa f b (br m) (br n) t ≠ 0})
      (fun t ht ↦ contDiffAt_dd f ht.1 ht.2.1) (fun t ht k ↦ contDiffAt_aa f b k ht.1 ht.2.1)
      fun t ht ↦ ht.2.2] with ε hε t hm hn ha h0
    exact hε t ⟨hm, hn, ha⟩ h0
  · filter_upwards [ae_not_and
      (U := {t | t ∈ (br m).J ∧ t ∈ (br n).J ∧ t ∈ (br m').J ∧ t ∈ (br n').J ∧
        ∃ k₀ k, aa f b (br m) (br n) t k₀ ≠ 0 ∧ aa f b (br m) (br n) t k = 0 ∧
          aa f b (br m') (br n') t k ≠ 0})
      (fun t ht ↦ contDiffAt_dd f ht.1 ht.2.1) (fun t ht k ↦ contDiffAt_aa f b k ht.1 ht.2.1)
      (fun t ht ↦ contDiffAt_dd f ht.2.2.1 ht.2.2.2.1)
      (fun t ht k ↦ contDiffAt_aa f b k ht.2.2.1 ht.2.2.2.1) fun t ht ↦ ht.2.2.2.2]
      with ε hε t hm hn hm' hn' hk
    exact hε t ⟨hm, hn, hm', hn', hk⟩

/-- An almost-everywhere property holds somewhere in every neighbourhood. -/
theorem exists_of_ae_of_eventually {p q : (Fin K → ℝ) → Prop}
    (hp : ∀ᵐ ε ∂(volume : Measure (Fin K → ℝ)), p ε) (hq : ∀ᶠ ε in 𝓝 0, q ε) :
    ∃ ε, p ε ∧ q ε := by
  by_contra hn
  push Not at hn
  have hsub : {ε | q ε} ⊆ {ε | ¬ p ε} := fun ε hq' hp' ↦ hn ε hp' hq'
  have h0 : volume {ε | ¬ p ε} = 0 := ae_iff.1 hp
  exact (Measure.measure_pos_of_mem_nhds (μ := (volume : Measure (Fin K → ℝ))) hq).ne'
    (measure_mono_null hsub h0)

end Final

/-- **Critical value crossings.** -/
theorem exists_crossings [CompactSpace S] [T2Space S]
    (f : C^∞⟮(𝓡∂ 1).prod (𝓡 2), I × S; 𝓘(ℝ), ℝ⟯)
    (hf : ∀ t, IsMorse (𝓡 2) (fun x => f (t, x)))
    (hends : ∀ t : I, t = 0 ∨ t = 1 → ∀ x y, ¬ Tie f t x y)
    {A : Set C^∞⟮(𝓡∂ 1).prod (𝓡 2), I × S; 𝓘(ℝ), ℝ⟯} (hA : A ∈ 𝓝 f) :
    ∃ g ∈ A,
      (∀ t : I, t = 0 ∨ t = 1 → ∀ x, g (t, x) = f (t, x)) ∧
      (∀ t, IsMorse (𝓡 2) (fun x => g (t, x))) ∧
      {t : I | ∃ x y, Tie g t x y}.Finite ∧
      ∀ t x y, Tie g t x y →
        (mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun s => g (s, x) - g (s, y)) t ≠ 0) ∧
        (∀ x' y', Tie g t x' y' → (x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x)) := by
  -- A margin at the ends without ties of `f`.
  obtain ⟨e₀, he₀, H₀⟩ := Metric.eventually_nhds_iff.1
    (eventually_not_tie f (hf 0) (hends 0 (Or.inl rfl)))
  obtain ⟨e₁, he₁, H₁⟩ := Metric.eventually_nhds_iff.1
    (eventually_not_tie f (hf 1) (hends 1 (Or.inr rfl)))
  set c₀ := min (min e₀ e₁) (1 / 4)
  have hc₀ : 0 < c₀ := lt_min (lt_min he₀ he₁) (by norm_num)
  have hc₀' : c₀ ≤ 1 / 4 := min_le_right _ _
  have hends' : ∀ t : I, ((t : ℝ) < c₀ ∨ 1 - c₀ < t) → ∀ x y, ¬ Tie f t x y := by
    intro t ht
    rcases ht with ht | ht
    · refine H₀ ?_
      rw [Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero, abs_of_nonneg t.property.1]
      exact ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    · refine H₁ ?_
      rw [Subtype.dist_eq, Real.dist_eq, Icc.coe_one, abs_sub_comm, abs_of_nonneg (by
        linarith [t.property.2])]
      have : c₀ ≤ e₁ := (min_le_left _ _).trans (min_le_right _ _)
      linarith
  -- Perturbing boxes over the middle.
  obtain ⟨K, b, hb⟩ := exists_cover f hf (T := Icc c₀ (1 - c₀)) isCompact_Icc
    fun t ht ↦ ⟨hc₀.trans_le ht.1, by linarith [ht.2]⟩
  -- Analysis branches over the supports of the time bumps.
  set T₀ := ⋃ k, tsupport (b k).α
  have hT₀sub : T₀ ⊆ Ioo 0 1 := iUnion_subset fun k ↦ ((b k).tsupport_α).trans (b k).J_subset
  have hT₀ : IsCompact T₀ := isCompact_iUnion fun k ↦ isCompact_Icc.of_isClosed_subset
    (isClosed_tsupport _) ((((b k).tsupport_α).trans (b k).J_subset).trans Ioo_subset_Icc_self)
  obtain ⟨L, br, hbr⟩ := exists_cover f hf hT₀ hT₀sub
  -- Small generic coefficients.
  have hq : ∀ᶠ ε in 𝓝 (0 : Fin K → ℝ),
      (∀ (t : I) (x : S), mfderiv (𝓡 2) 𝓘(ℝ) (fun y => gfam f b ((ε, t), y)) x = 0 ↔
        Crit (extI f) t x) ∧
      (∀ t : I, IsMorse (𝓡 2) (fun y => gfam f b ((ε, t), y))) ∧ gε f b ε ∈ A := by
    have hc := (continuous_gε f b).tendsto 0
    rw [gε_zero] at hc
    exact (eventually_crit_iff f b).and ((eventually_isMorse f b hf).and (hc hA))
  obtain ⟨ε, ⟨hP1, hP2⟩, hcrit, hmorse, hgA⟩ := exists_of_ae_of_eventually (ae_generic f b br) hq
  have hG : Good f b c₀ T₀ br ε :=
    ⟨hb, hends', hcrit, fun k ↦ subset_iUnion (fun k ↦ tsupport (b k).α) k, hbr, hP1, hP2⟩
  refine ⟨gε f b ε, hgA, ?_, hmorse, hG.finite hmorse, fun t x y h ↦
    ⟨hG.transverse h, fun x' y' h' ↦ hG.unique h h'⟩⟩
  intro t ht x
  have hα : ∀ k, (b k).α t = 0 := by
    intro k
    refine image_eq_zero_of_notMem_tsupport fun hk ↦ ?_
    have := (b k).J_subset ((b k).tsupport_α hk)
    rcases ht with rfl | rfl
    · exact this.1.ne rfl
    · exact this.2.ne rfl
  rw [gε_apply]
  simp [Gr, pert, hα, extI_val]

end ExoticS4.ValueCrossing
