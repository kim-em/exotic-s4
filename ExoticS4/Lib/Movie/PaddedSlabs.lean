/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Exact-height end padding from a local unit-speed region (F l.587–598).
The closed-band unit-speed argument is adapted from TauCeti
Geometry/Manifold/Morse/Deformation.lean.
-/
module

public import ExoticS4.Lib.Movie.RegularSlabs
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse
import TauCeti.Geometry.Manifold.Diffeomorph.Family

/-!
# Retaining the unit-speed neighbourhood

The compact-set form of TauCeti's deformation theorem supplies an open region
in which every contained orbit segment has unit speed. Keeping that region
allows padding the actual regular-level family at both cut heights without
asserting compactness of a larger saturated band.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Function Filter TauCeti
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [IsManifold I ∞ M] [T2Space M] {f : M → ℝ} {a b : ℝ}

/-- Exact unit speed on every orbit segment contained in an open region.
This retains the neighbourhood discarded by the closed-band flow interface. -/
def RegularSlabFlow.UnitSpeedOn (D : RegularSlabFlow I f a b) (U : Set M) : Prop :=
  ∀ x r t, r ≤ t → (∀ s ∈ Icc r t, D.flow s x ∈ U) →
    f (D.flow t x) = f (D.flow r x) - (t - r)

/-- F l.587–598: construct compatible slab-flow data together with a genuine
open unit-speed region around the ORIGINAL compact saturated band. -/
theorem exists_regularSlabFlow_unitSpeedOn (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hc : IsCompact (f ⁻¹' Icc a b))
    (hr : ∀ s ∈ Icc a b, IsRegularValue I 𝓘(ℝ) f s) :
    ∃ D : RegularSlabFlow I f a b, ∃ U : Set M,
      IsOpen U ∧ f ⁻¹' Icc a b ⊆ U ∧ D.UnitSpeedOn U := by
  obtain ⟨φ, hφ, hanti, U, hU, hKU, hφU⟩ :=
    exists_flow_apply_eq_sub_of_isCompact hf hc fun x hx =>
      mvfderiv_eq_zero_iff.not.mp (isRegularPoint_iff_mvfderiv_ne_zero.mp
        ((hr (f x) hx).isRegularPoint rfl))
  have hnear (x : M) (u : ℝ) (hu : φ u x ∈ U) :
      ∃ η > 0, ∀ s ∈ Icc u (u + η), φ s x ∈ U := by
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp
      (hU.preimage (φ.continuous continuous_id continuous_const)) u hu
    refine ⟨η / 2, half_pos hη, fun s hs => hball ?_⟩
    simpa only [Metric.mem_ball, Real.dist_eq, abs_lt] using
      (show -η < s - u ∧ s - u < η from ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hstrict (x : M) (t : ℝ) (hxa : a ≤ f x) (hxb : f x ≤ b) (ht : 0 < t) :
      f (φ t x) < f x := by
    obtain ⟨η, hη, hηU⟩ := hnear x 0 (by simpa using hKU ⟨hxa, hxb⟩)
    have h := hφU x 0 (min η t) (by positivity) fun s hs =>
      hηU s ⟨hs.1, by linarith [hs.2, min_le_left η t]⟩
    exact (hanti x (min_le_right η t)).trans_lt (by
      simpa only [h, Flow.map_zero_apply, sub_zero] using sub_lt_self (f x) (lt_min hη ht))
  have hunit (x : M) (t : ℝ) (ht : 0 ≤ t) (hxt : a ≤ f x - t) (hxb : f x ≤ b) :
      f (φ t x) = f x - t := by
    let S := {u : ℝ | f (φ u x) = f x - u}
    have hS : IsClosed S := isClosed_eq
      (hf.continuous.comp (φ.continuous continuous_id continuous_const))
      (continuous_const.sub continuous_id)
    suffices Icc 0 t ⊆ S from this ⟨ht, le_rfl⟩
    refine (hS.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin (by simp [S]) ?_
    rintro u ⟨hu, hu0, hut⟩
    obtain ⟨η, hη, hηU⟩ := hnear x u (hKU
      ⟨by linarith [show f (φ u x) = f x - u from hu],
        by linarith [show f (φ u x) = f x - u from hu]⟩)
    filter_upwards [Ioo_mem_nhdsGT (show u < u + η by linarith)] with s hs
    have h := hφU x u s hs.1.le fun r hr => hηU r ⟨hr.1, hr.2.trans hs.2.le⟩
    exact (show f (φ s x) = f x - s by
      linarith [show f (φ u x) = f x - u from hu])
  exact ⟨⟨φ, hφ, hanti, hstrict, hunit⟩, U, hU, hKU, hφU⟩

namespace RegularSlabFlow

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Uniform short-time control of a compact source set inside an open flow
region. No compactness of an enlarged saturated band is used. -/
theorem exists_shortTime_region (D : RegularSlabFlow I f a b) {K U : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ t ∈ Icc (-δ) δ, D.flow t x ∈ U := by
  obtain ⟨T, W, hT, -, h0T, hKW, hTW⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) hK (hU.preimage D.smooth.continuous)
    (fun ⟨t, x⟩ ⟨ht, hx⟩ => by
      simpa only [mem_preimage, show t = 0 from ht, Flow.map_zero_apply] using hKU hx)
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp (hT.mem_nhds (h0T (mem_singleton 0)))
  exact ⟨η / 2, half_pos hη, fun x hx t ht => hTW (show (t, x) ∈ T ×ˢ W from
    ⟨hball (by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] using
        (show -η < t ∧ t < η from ⟨by linarith [ht.1], by linarith [ht.2]⟩)), hKW hx⟩)⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- F l.587–598: the stored lower-level paths extend at exact height beyond
BOTH ends, inside the same open unit-speed region. The only compact set used
is the original saturated closed band, including in the zero-length case. -/
theorem exists_height_padding (D : RegularSlabFlow I f a b)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b)
    (hc : IsCompact (f ⁻¹' Icc a b)) {U : Set M} (hU : IsOpen U)
    (hKU : f ⁻¹' Icc a b ⊆ U) (hspeed : D.UnitSpeedOn U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, f x = a → ∀ s ∈ Icc (a - δ) (b + δ),
      f (D.flow (a - s) x) = s ∧ D.flow (a - s) x ∈ U := by
  obtain ⟨δ, hδ, hshort⟩ := D.exists_shortTime_region hc hU hKU
  have hheight (x : M) (hx : f x = a) (r : ℝ) (hr : r ∈ Icc (a - b) 0) :
      f (D.flow r x) = a - r := by
    simpa only [sub_sub_cancel] using D.height_ascending hf hab hx
      (s := a - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hband (x : M) (hx : f x = a) (r : ℝ) (hr : r ∈ Icc (a - b) 0) :
      D.flow r x ∈ f ⁻¹' Icc a b :=
    show f (D.flow r x) ∈ Icc a b from (hheight x hx r hr).symm ▸
      ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have htrack (x : M) (hx : f x = a) (r : ℝ)
      (hr : r ∈ Icc (a - b - δ) δ) : D.flow r x ∈ U := by
    exact (le_total 0 r).elim
      (fun hr0 => hshort x (show f x ∈ Icc a b from ⟨hx.ge, hx.le.trans hab⟩) r
        ⟨by linarith, hr.2⟩)
      (fun hr0 => (le_total r (a - b)).elim
        (fun hrb => by
          simpa only [← Flow.map_add, sub_add_cancel] using
            hshort (D.flow (a - b) x) (hband x hx _ ⟨le_rfl, sub_nonpos.mpr hab⟩)
              (r - (a - b)) ⟨by linarith [hr.1], by linarith⟩)
        (fun hrb => hKU (hband x hx r ⟨hrb, hr0⟩)))
  have hexact (x : M) (hx : f x = a) (r : ℝ)
      (hr : r ∈ Icc (a - b - δ) δ) : f (D.flow r x) = a - r := by
    exact (le_total 0 r).elim
      (fun hr0 => by
        simpa only [Flow.map_zero_apply, hx, sub_zero] using
          hspeed x 0 r hr0 (fun t ht => htrack x hx t
            ⟨by linarith [ht.1], ht.2.trans hr.2⟩))
      (fun hr0 => by
        linarith [show a = f (D.flow r x) - (0 - r) from by
          simpa only [Flow.map_zero_apply, hx] using
            hspeed x r 0 hr0 (fun t ht => htrack x hx t
              ⟨hr.1.trans ht.1, by linarith [ht.2]⟩)])
  exact ⟨δ, hδ, fun x hx s hs =>
    ⟨by simpa only [sub_sub_cancel] using
        hexact x hx (a - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      htrack x hx (a - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The spatial coordinate of the literal stored ascending level path.
It is defined in real time; restricting to a padded window will preserve height. -/
def spatialLevelPath (D : RegularSlabFlow I f a b) (e : M → ℝ × V)
    (p : ℝ × {x : M // f x = a}) : V := (e (D.flow (a - p.1) p.2)).2

omit [T2Space M] in
/-- Joint real-time smoothness uses the actual regular-level atlas and the
same stored flow, without choosing a different endpoint identification. -/
theorem contMDiff_spatialLevelPath (D : RegularSlabFlow I f a b)
    {e : M → ℝ × V} (he : ContMDiff I (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) ∞ e)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (ha : IsRegularValue I 𝓘(ℝ) f a) {n : ℕ}
    (hn : Module.finrank ℝ E - Module.finrank ℝ ℝ = n) :
    letI := regularLevelChartedSpace (fun _ _ => hf.contMDiffAt.of_le (by simp)) ha hn
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, V) ∞ (D.spatialLevelPath e) := by
  let := regularLevelChartedSpace (fun _ _ => hf.contMDiffAt.of_le (by simp)) ha hn
  exact contMDiff_snd.comp (he.comp (D.smooth.comp
    ((contMDiff_const.sub contMDiff_fst).prodMk
      ((isSmoothEmbedding_coe_regularLevel (by simp) (fun _ _ => hf.contMDiffAt)
        ha hn).contMDiff.comp contMDiff_snd))))

omit [T2Space M] in
/-- At any height where the stored path has the asserted exact height, its
spatial slice is a genuine smooth embedding. This applies on the padded window. -/
theorem isSmoothEmbedding_spatialLevelPath [FiniteDimensional ℝ V]
    (D : RegularSlabFlow I f a b) {e : M → ℝ × V}
    (he : Manifold.IsSmoothEmbedding I (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) ∞ e)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (ha : IsRegularValue I 𝓘(ℝ) f a) {n : ℕ}
    (hn : Module.finrank ℝ E - Module.finrank ℝ ℝ = n) (s : ℝ)
    (hheight : ∀ x, (e x).1 = f x)
    (hs : ∀ x, f x = a → f (D.flow (a - s) x) = s) :
    letI := regularLevelChartedSpace (fun _ _ => hf.contMDiffAt.of_le (by simp)) ha hn
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, V) ∞
      (fun x => D.spatialLevelPath e (s, x)) := by
  let := regularLevelChartedSpace (fun _ _ => hf.contMDiffAt.of_le (by simp)) ha hn
  have := isManifold_regularLevel (m := ∞) (by simp) (fun _ _ => hf.contMDiffAt) ha hn
  have hinc := isSmoothEmbedding_coe_regularLevel (by simp) (fun _ _ => hf.contMDiffAt) ha hn
  have hfull := isSmoothEmbedding_comp_diffeomorph (D.timeMap (a - s)) he
  have hlevel : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ)
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) ∞
      ((e ∘ D.timeMap (a - s)) ∘ (Subtype.val : {x : M // f x = a} → M)) := by
    refine ⟨(hfull.contMDiff.comp hinc.contMDiff).isImmersion_of_injective_mfderiv
      (by simp) ?_, hfull.isEmbedding.comp hinc.isEmbedding⟩
    intro x
    rw [mfderiv_comp x (hfull.contMDiff.mdifferentiable (by simp) _)
      (hinc.contMDiff.mdifferentiable (by simp) _), ContinuousLinearMap.coe_comp]
    exact (hfull.isImmersion.mfderiv_injective (by simp) _).comp
      (hinc.isImmersion.mfderiv_injective (by simp) x)
  have hlevel' : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ)
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) ∞
      (fun x : {x : M // f x = a} => e (D.flow (a - s) x)) := by
    simpa only [comp_def, timeMap_apply] using hlevel
  have heq : (fun x : {x : M // f x = a} => (s, D.spatialLevelPath e (s, x))) =
      (fun x : {x : M // f x = a} => e (D.flow (a - s) x)) :=
    funext fun x => Prod.ext ((hheight _).trans (hs x x.property)).symm rfl
  have hgraph : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ)
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) ∞
      (fun x : {x : M // f x = a} => (s, D.spatialLevelPath e (s, x))) := heq.symm ▸ hlevel'
  have hconst : Manifold.IsSmoothEmbedding 𝓘(ℝ, V)
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) ∞ (fun y : V => (s, y)) :=
    (contMDiff_const.prodMk contMDiff_id).isSmoothEmbedding_of_leftInverse
      (by simp) contMDiff_snd (fun _ => rfl)
  exact ⟨hconst.isImmersion_of_isImmersion_comp (by simp) hgraph.isImmersion,
    hconst.isEmbedding.of_comp_iff.mp hgraph.isEmbedding⟩

omit [T2Space M] in
/-- The full real-time track is a smooth embedding on any open window of exact
heights. This is the actual track required by the framed tubular construction. -/
theorem isSmoothEmbedding_levelTrack [FiniteDimensional ℝ V]
    (D : RegularSlabFlow I f a b) {e : M → ℝ × V}
    (he : Manifold.IsSmoothEmbedding I (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) ∞ e)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (ha : IsRegularValue I 𝓘(ℝ) f a) {n : ℕ}
    (hn : Module.finrank ℝ E - Module.finrank ℝ ℝ = n)
    (S : TopologicalSpace.Opens ℝ) (hheight : ∀ x, (e x).1 = f x)
    (hs : ∀ t : S, ∀ x, f x = a → f (D.flow (a - t) x) = t) :
    letI := regularLevelChartedSpace (fun _ _ => hf.contMDiffAt.of_le (by simp)) ha hn
    Manifold.IsSmoothEmbedding (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ))
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) ∞
      (fun p : S × {x : M // f x = a} => (p.1, D.spatialLevelPath e (p.1, p.2))) := by
  let := regularLevelChartedSpace (fun _ _ => hf.contMDiffAt.of_le (by simp)) ha hn
  have := isManifold_regularLevel (m := ∞) (by simp) (fun _ _ => hf.contMDiffAt) ha hn
  have htime : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : S × M => D.timeMap (a - p.1) p.2) := by
    simpa only [timeMap_apply, comp_def] using D.smooth.comp
      ((contMDiff_const.sub (contMDiff_subtypeVal.comp contMDiff_fst)).prodMk contMDiff_snd)
  let Φ := Diffeomorph.prodCongrRight (fun t : S => D.timeMap (a - t)) htime (by simp)
  have heProd : Manifold.IsSmoothEmbedding (𝓘(ℝ, ℝ).prod I)
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V))) ∞
      (fun p : S × M => (p.1, e p.2)) :=
    (Manifold.IsSmoothEmbedding.id (I := 𝓘(ℝ, ℝ)) (M := S)).prodMap he
  have hfull := isSmoothEmbedding_comp_diffeomorph Φ heProd
  have hinc : Manifold.IsSmoothEmbedding (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ))
      (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : S × {x : M // f x = a} => (p.1, (p.2 : M))) :=
    (Manifold.IsSmoothEmbedding.id (I := 𝓘(ℝ, ℝ)) (M := S)).prodMap
      (isSmoothEmbedding_coe_regularLevel (by simp) (fun _ _ => hf.contMDiffAt) ha hn)
  have hlevel : Manifold.IsSmoothEmbedding (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ))
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V))) ∞
      (((fun p : S × M => (p.1, e p.2)) ∘ Φ) ∘
        (fun p : S × {x : M // f x = a} => (p.1, (p.2 : M)))) := by
    refine ⟨(hfull.contMDiff.comp hinc.contMDiff).isImmersion_of_injective_mfderiv
      (by simp) ?_, hfull.isEmbedding.comp hinc.isEmbedding⟩
    intro x
    rw [mfderiv_comp x (hfull.contMDiff.mdifferentiable (by simp) _)
      (hinc.contMDiff.mdifferentiable (by simp) _), ContinuousLinearMap.coe_comp]
    exact (hfull.isImmersion.mfderiv_injective (by simp) _).comp
      (hinc.isImmersion.mfderiv_injective (by simp) x)
  have hlevel' : Manifold.IsSmoothEmbedding (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ))
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V))) ∞
      (fun p : S × {x : M // f x = a} => (p.1, e (D.flow (a - p.1) p.2))) := by
    simpa only [comp_def, Φ, Diffeomorph.prodCongrRight_apply, timeMap_apply] using hlevel
  have heq : (fun p : S × {x : M // f x = a} =>
      (p.1, ((p.1 : ℝ), D.spatialLevelPath e (p.1, p.2)))) =
      (fun p : S × {x : M // f x = a} => (p.1, e (D.flow (a - p.1) p.2))) :=
    funext fun p => Prod.ext rfl
      (Prod.ext ((hheight _).trans (hs p.1 p.2 p.2.property)).symm rfl)
  have hgraph : Manifold.IsSmoothEmbedding (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ))
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V))) ∞
      (fun p : S × {x : M // f x = a} =>
        (p.1, ((p.1 : ℝ), D.spatialLevelPath e (p.1, p.2)))) := heq.symm ▸ hlevel'
  have hC : Manifold.IsSmoothEmbedding (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V))
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V))) ∞
      (fun p : S × V => (p.1, ((p.1 : ℝ), p.2))) :=
    (contMDiff_fst.prodMk
      ((contMDiff_subtypeVal.comp contMDiff_fst).prodMk contMDiff_snd))
      |>.isSmoothEmbedding_of_leftInverse (by simp)
        (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)) (fun _ => rfl)
  exact ⟨hC.isImmersion_of_isImmersion_comp (by simp) hgraph.isImmersion,
    hC.isEmbedding.of_comp_iff.mp hgraph.isEmbedding⟩

end RegularSlabFlow

/-- A compact saturated regular band constructs slab-flow data whose ORIGINAL
ascending paths retain exact height on a larger height window. This includes
empty lower levels and zero-length bands (F l.587–598). -/
theorem exists_paddedRegularSlabFlow (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b)
    (hc : IsCompact (f ⁻¹' Icc a b))
    (hr : ∀ s ∈ Icc a b, IsRegularValue I 𝓘(ℝ) f s) :
    ∃ D : RegularSlabFlow I f a b, ∃ δ : ℝ, 0 < δ ∧
      ∀ x, f x = a → ∀ s ∈ Icc (a - δ) (b + δ), f (D.flow (a - s) x) = s := by
  obtain ⟨D, U, hU, hKU, hspeed⟩ := exists_regularSlabFlow_unitSpeedOn hf hc hr
  obtain ⟨δ, hδ, hheight⟩ := D.exists_height_padding hf hab hc hU hKU hspeed
  exact ⟨D, δ, hδ, fun x hx s hs => (hheight x hx s hs).1⟩

end ExoticS4.Movie
