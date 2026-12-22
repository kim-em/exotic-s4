/- Finiteness of transverse crossings of smooth circles (F l.582–586). -/
module

public import ExoticS4.Lib.Movie.SmoothCurveProjection

/-!
# Compactness and crossing finiteness

Local injectivity excludes accumulation on the source diagonal; transverse
double incidence isolates the remaining configurations.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothLinkProjectionGenericity

open Set Function Filter TauCeti
open scoped ContDiff Manifold Topology

section Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

/-- Ordered distinct source points with equal projected values (F l.582–586). -/
def crossingPairs (f : X → Y) : Set (X × X) :=
  {q | q.1 ≠ q.2 ∧ f q.1 = f q.2}

/-- Local injectivity makes the distinct-source double locus closed: it
cannot accumulate on the source diagonal (F l.582–586). -/
theorem isClosed_crossingPairs {f : X → Y} (hf : Continuous f)
    (hinj : IsLocallyInjective f) : IsClosed (crossingPairs f) := by
  apply isClosed_of_closure_subset
  intro q hq
  have heq : f q.1 = f q.2 := closure_minimal
    (show crossingPairs f ⊆ {q | f q.1 = f q.2} from fun _ h => h.2)
    (isClosed_eq (hf.comp continuous_fst) (hf.comp continuous_snd)) hq
  refine ⟨?_, heq⟩
  intro hdiag
  obtain ⟨U, hU, hx, hI⟩ := hinj q.1
  obtain ⟨z, hzU, hzD⟩ := mem_closure_iff.mp hq (U ×ˢ U) (hU.prod hU) ⟨hx, hdiag ▸ hx⟩
  exact hzD.1 (hI hzU.1 hzU.2 hzD.2)

/-- On a compact source, locally injective projections with isolated double
incidence have finitely many ordered crossings (F l.582–586). -/
theorem finite_crossingPairs [CompactSpace X] {f : X → Y} (hf : Continuous f)
    (hinj : IsLocallyInjective f)
    (hcross : ∀ q ∈ crossingPairs f, ∃ U ∈ 𝓝 q,
      ∀ z ∈ U, f z.1 = f z.2 → z = q) : (crossingPairs f).Finite := by
  apply (isClosed_crossingPairs hf hinj).isCompact.finite
  apply IsDiscrete.of_nhdsWithin
  intro q hq
  obtain ⟨U, hU, hIso⟩ := hcross q hq
  exact le_pure_iff.mpr (mem_of_superset
    (inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin)
    (fun z hz => hIso z hz.1 hz.2.2))

end Topology

variable {ι W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- Exponential coordinates on one labelled component (F l.582–586). -/
def componentParameter (i : ι) (t : ℝ) : Σ _ : ι, Circle := ⟨i, Circle.exp t⟩

/-- The coordinate map is open in the disjoint union of component circles
(F l.582–586). -/
theorem isOpenMap_componentParameter (i : ι) : IsOpenMap (componentParameter i) := by
  exact isOpenMap_sigmaMk.comp (show IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp from
    fun t => isLocalDiffeomorphAt_circleExp t).isOpenMap

omit [FiniteDimensional ℝ W] in
/-- A smooth real curve with nonzero velocity is injective on a neighborhood
of the parameter (F l.582–586). -/
theorem exists_injOn_nhds_of_deriv_ne_zero {f : ℝ → W} (hf : ContDiff ℝ ∞ f)
    (u : ℝ) (hu : deriv f u ≠ 0) : ∃ U ∈ 𝓝 u, InjOn f U := by
  have hi : Injective (fderiv ℝ f u) := (injective_iff_map_eq_zero _).mpr fun v hv =>
    (smul_eq_zero.mp ((fderiv_eq_smul_deriv v).symm.trans hv)).resolve_right hu
  simpa only [nhdsWithin_univ, fderivWithin_univ] using
    (hf.contDiffAt.contDiffWithinAt (s := univ)).exists_nhdsWithin_injOn
      (by simp) convex_univ (mem_univ u) uniqueDiffWithinAt_univ
      (by simpa only [fderivWithin_univ] using hi)

omit [FiniteDimensional ℝ W] in
/-- Nonzero exponential-coordinate velocities give local injectivity on the
whole disjoint union of component circles (F l.582–586). -/
theorem isLocallyInjective_circleFamily (g : ι → Circle → W)
    (hg : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, W) ∞ (g i))
    (hvel : ∀ i u, deriv (g i ∘ Circle.exp) u ≠ 0) :
    IsLocallyInjective (fun x : Σ _ : ι, Circle => g x.1 x.2) := by
  apply isLocallyInjective_iff_nhds.mpr
  rintro ⟨i, z⟩
  obtain ⟨u, rfl⟩ := Circle.exp_surjective z
  obtain ⟨U, hU, hI⟩ := exists_injOn_nhds_of_deriv_ne_zero
    (contMDiff_iff_contDiff.mp ((hg i).comp contMDiff_circleExp)) u (hvel i u)
  refine ⟨componentParameter i '' U, (isOpenMap_componentParameter i).image_mem_nhds hU, ?_⟩
  exact (show InjOn ((fun x : Σ _ : ι, Circle => g x.1 x.2) ∘ componentParameter i) U
    from hI).image_of_comp

/-- Exponential coordinates on two labelled components (F l.582–586). -/
def pairParameter (c : Fin 2 → ι) (u : Fin 2 → ℝ) :
    (Σ _ : ι, Circle) × (Σ _ : ι, Circle) :=
  (componentParameter (c 0) (u 0), componentParameter (c 1) (u 1))

/-- Pair coordinates are open on the actual disjoint union of circles
(F l.582–586). -/
theorem isOpenMap_pairParameter (c : Fin 2 → ι) : IsOpenMap (pairParameter c) := by
  exact ((isOpenMap_componentParameter (c 0)).prodMap
    (isOpenMap_componentParameter (c 1))).comp
      (Homeomorph.finTwoArrow : (Fin 2 → ℝ) ≃ₜ ℝ × ℝ).isOpenMap

/-- The actual two-sheet projection difference in real circle coordinates.
The singleton index agrees with the existing incidence API (F l.582–586). -/
def doubleEquation (g : ι → Circle → W) (c : Fin 2 → ι)
    (u : Fin 2 → ℝ) : Fin 1 → W :=
  fun _ => g (c 1) (Circle.exp (u 1)) - g (c 0) (Circle.exp (u 0))

omit [FiniteDimensional ℝ W] in
/-- The crossing equation is smooth in both parameters (F l.582–586). -/
theorem contDiff_doubleEquation (g : ι → Circle → W)
    (hg : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, W) ∞ (g i)) (c : Fin 2 → ι) :
    ContDiff ℝ ∞ (doubleEquation g c) := by
  exact contDiff_pi.mpr fun _ =>
    ((contMDiff_iff_contDiff.mp ((hg (c 1)).comp contMDiff_circleExp)).comp
      (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1)).sub
    ((contMDiff_iff_contDiff.mp ((hg (c 0)).comp contMDiff_circleExp)).comp
      (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0))

/-- A smooth family of finitely many circles immersed in the plane has only
finitely many transverse crossings. The diagonal is excluded using local
injectivity, rather than an assumed separation bound (F l.582–586). -/
theorem finite_crossingPairs_circleFamily [Finite ι] (g : ι → Circle → W)
    (hg : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, W) ∞ (g i))
    (hW : Module.finrank ℝ W = 2)
    (hvel : ∀ i u, deriv (g i ∘ Circle.exp) u ≠ 0)
    (hdouble : ∀ (c : Fin 2 → ι) (u : Fin 2 → ℝ),
      (pairParameter c u).1 ≠ (pairParameter c u).2 → doubleEquation g c u = 0 →
        Surjective (fderiv ℝ (doubleEquation g c) u)) :
    (crossingPairs (fun x : Σ _ : ι, Circle => g x.1 x.2)).Finite := by
  apply finite_crossingPairs (continuous_sigma fun i => (hg i).continuous)
    (isLocallyInjective_circleFamily g hg hvel)
  rintro ⟨⟨i, z⟩, ⟨j, w⟩⟩ hq
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  obtain ⟨t, rfl⟩ := Circle.exp_surjective w
  have hz : doubleEquation g ![i, j] ![s, t] = 0 :=
    funext fun _ => sub_eq_zero.mpr hq.2.symm
  have hi : Injective (fderiv ℝ (doubleEquation g ![i, j]) ![s, t]) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Module.finrank_pi_fintype, hW])
      (f := (fderiv ℝ (doubleEquation g ![i, j]) ![s, t]).toLinearMap)).mpr
        (hdouble ![i, j] ![s, t] hq.1 hz)
  obtain ⟨U, hU, hI⟩ : ∃ U ∈ 𝓝 ![s, t], InjOn (doubleEquation g ![i, j]) U := by
    simpa only [nhdsWithin_univ, fderivWithin_univ] using
      ((contDiff_doubleEquation g hg ![i, j]).contDiffAt.contDiffWithinAt
        (s := univ)).exists_nhdsWithin_injOn
        (by simp) convex_univ (mem_univ ![s, t]) uniqueDiffWithinAt_univ
        (by simpa only [fderivWithin_univ] using hi)
  refine ⟨pairParameter ![i, j] '' U,
    (isOpenMap_pairParameter ![i, j]).image_mem_nhds hU, ?_⟩
  rintro _ ⟨v, hv, rfl⟩ heqv
  exact congrArg (pairParameter ![i, j]) (hI hv (mem_of_mem_nhds hU)
    ((funext fun _ => sub_eq_zero.mpr heqv.symm).trans hz.symm))

end ExoticS4.Movie.SmoothLinkProjectionGenericity
