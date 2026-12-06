module

public import TauCeti.Analysis.Calculus.Hadamard.Basic
public import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Supported deformation to the tangent graph of a movie germ

F lines 587–601, Bar-Natan Fig. 12. In common graph coordinates, dilation
scales both flag coordinates and the planar coordinates by the same positive
factor. The averaged derivative extends the rescaled graph smoothly to scale
zero. A cutoff makes this a deformation of the germ relative to its exterior.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ExceptionalGraphDeformation

open Set Filter
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Rescale a centered graph relative to its central value, including a nonzero
depth offset. At scale zero the result is the affine tangent graph. -/
def rescale (f : E → F) (v : ℝ) (z : E) : F :=
  f 0 + hadamardFactor f 0 (v • z) z

/-- Smoothness through the affine endpoint in the deformation and graph variables. -/
theorem smooth_rescale {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun q : ℝ × E => rescale f q.1 q.2) := by
  exact contDiff_const.add (((hf.contDiff_hadamardFactor f 0).comp
    (contDiff_fst.smul contDiff_snd)).clm_apply contDiff_snd)

variable [CompleteSpace F]

/-- The endpoint at zero scale, including the graph's intercept. -/
@[simp] theorem rescale_zero (f : E → F) (z : E) :
    rescale f 0 z = f 0 + fderiv ℝ f 0 z := by
  simp [rescale]

/-- Dilating back recovers the original displacement without division. -/
theorem smul_rescale_sub {f : E → F} (hf : ContDiff ℝ 1 f) (v : ℝ) (z : E) :
    v • (rescale f v z - f 0) = f (v • z) - f 0 := by
  simpa [rescale] using hf.sub_eq_hadamardFactor_apply f 0 (v • z) |>.symm

/-- The deformation starts at the entire actual graph. -/
@[simp] theorem rescale_one {f : E → F} (hf : ContDiff ℝ ∞ f) (z : E) :
    rescale f 1 z = f z :=
  sub_left_injective (b := f 0) (by simpa using smul_rescale_sub (hf.of_le (by simp)) 1 z)

/-- Localize the homothety throughout a prescribed neighborhood. The common
cutoff works for all sheet and incidence functions on the graph domain. -/
def supported (χ : E → ℝ) (f : E → F) (u : ℝ) (z : E) : F :=
  rescale f (1 - u * χ z) z

omit [CompleteSpace F] in
/-- The localized graphs depend smoothly on the parameter even at scale zero. -/
theorem smooth_supported {χ : E → ℝ} {f : E → F}
    (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun q : ℝ × E => supported χ f q.1 q.2) :=
  (smooth_rescale hf).comp
    ((contDiff_const.sub (contDiff_fst.mul (hχ.comp contDiff_snd))).prodMk contDiff_snd)

/-- One compact support works simultaneously for the four graphs and their
differences. On a common open germ the path is exactly the homothety, and on
the exterior of the support each entire graph is stationary. -/
theorem exists_supported [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U) (h0 : 0 ∈ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ range χ ⊆ Icc 0 1 ∧
      IsCompact (tsupport χ) ∧ tsupport χ ⊆ U ∧
      (∀ᶠ z in 𝓝 0, ∀ (f : E → F) (u : ℝ), supported χ f u z = rescale f (1 - u) z) ∧
      ∀ z ∉ tsupport χ, ∀ (f : E → F), ContDiff ℝ ∞ f → ∀ u : ℝ, supported χ f u z = f z := by
  obtain ⟨χ, hχ, hr, hone, hc, hs⟩ :=
    (isCompact_singleton (x := (0 : E))).exists_contDiff_cutoff_eventuallyEq_one hU
      (singleton_subset_iff.mpr h0)
  refine ⟨χ, hχ, hr, hc, hs, (hone 0 (mem_singleton 0)).mono fun z hz f u => ?_,
    fun z hz f hf u => ?_⟩
  · simp [supported, hz]
  · simp [supported, image_eq_zero_of_notMem_tsupport hz, rescale_one hf]

omit [CompleteSpace F] in
private theorem eventually_rescaled {p : E → Prop} (hp : ∀ᶠ z in 𝓝 0, p z) :
    ∀ᶠ z in 𝓝 0, ∀ v ∈ Icc (0 : ℝ) 1, p (v • z) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hp
  refine Filter.Eventually.mono (p := fun z : E => z ∈ Metric.ball 0 ε)
    (Metric.ball_mem_nhds 0 hε) fun z hz v hv => hball ?_
  simpa [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hv.1]
    using (mul_le_of_le_one_left (norm_nonneg z) hv.2).trans_lt
      (show ‖z‖ < ε by simpa using hz)

/-- At positive scale the exact zero set dilates with the coordinates. -/
theorem rescale_eq_zero_iff {f : E → F} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    {v : ℝ} (hv : v ≠ 0) (z : E) : rescale f v z = 0 ↔ f (v • z) = 0 := by
  simpa [h0, smul_eq_zero, hv] using
    (congrArg (· = (0 : F)) (smul_rescale_sub (hf.of_le (by simp)) v z)).to_iff

omit [CompleteSpace F] in
/-- Solve a fixed-time transverse *linear* triple incidence for its event
track in the three remaining coordinates. -/
theorem tangent_graph {L : ℝ × E →L[ℝ] F} (B : E ≃L[ℝ] F)
    (hB : L.comp (ContinuousLinearMap.inr ℝ ℝ E) = B.toContinuousLinearMap) (s : ℝ) (e : E) :
    L (s, e) = 0 ↔ e = s • B.symm (-L (1, 0)) := by
  have hsplit : (s, e) = s • ((1, 0) : ℝ × E) + (0, e) := by simp
  have he : L (0, e) = B e := DFunLike.congr_fun hB e
  rw [hsplit, map_add, map_smul, he, ← B.injective.eq_iff, map_smul,
    B.apply_symm_apply, smul_neg, add_eq_zero_iff_neg_eq, eq_comm]

variable [CompleteSpace E]

/-- The fixed-time triple minor supplies a true event track on one common
spacetime germ for the *whole* deformation interval. For MM10, take `E` to
be the movie height and planar point, and `f` the three sheet equations. -/
theorem exists_rescaled_event {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    (B : E ≃L[ℝ] F) (hB : fderiv ℝ f 0 ∘L ContinuousLinearMap.inr ℝ ℝ E =
      B.toContinuousLinearMap) :
    ∃ g : ℝ → E, ContDiff ℝ 2 g ∧ g 0 = 0 ∧
      (∀ᶠ z : ℝ × E in 𝓝 0, ∀ v ∈ Icc (0 : ℝ) 1,
        rescale f v z = 0 ↔ z.2 = rescale g v z.1) := by
  have hi : (fderiv ℝ f 0 ∘L ContinuousLinearMap.inr ℝ ℝ E).IsInvertible := ⟨B, hB.symm⟩
  let a := hf.contDiffAt (x := (0 : ℝ × E))
  obtain ⟨g, hg, _, hga⟩ := ContDiffAt.exists_contDiff_eventuallyEq_of_finiteDimensional 2
    ((a.contDiffAt_implicitFunction (by simp) hi).of_le (by simp))
  have hg0 : g 0 = 0 := hga.self_of_nhds.trans (a.implicitFunction_apply_self (by simp) hi)
  have hgraph : ∀ᶠ z : ℝ × E in 𝓝 0, f z = 0 ↔ z.2 = g z.1 :=
    ((a.eventually_apply_eq_iff_implicitFunction (by simp) hi).and
      (hga.comp_tendsto (continuous_fst.continuousAt (x := (0 : ℝ × E))))).mono
      fun z ⟨hz, he⟩ => by
        simpa only [h0, (show g z.1 = a.implicitFunction (by simp) hi z.1 from he)]
          using hz.trans eq_comm
  refine ⟨g, hg, hg0, (eventually_rescaled hgraph).mono fun z hz v hv => ?_⟩
  by_cases hv0 : v = 0
  · have hd := ((a.hasStrictFDerivAt_implicitFunction (by simp) hi).hasFDerivAt
      |>.congr_of_eventuallyEq hga).fderiv
    have hd1 : fderiv ℝ g 0 1 = B.symm (-fderiv ℝ f 0 (1, 0)) := by
      simpa [hB] using DFunLike.congr_fun hd (1 : ℝ)
    have hlin : fderiv ℝ g 0 z.1 = z.1 • B.symm (-fderiv ℝ f 0 (1, 0)) := by
      simpa [hd1] using (fderiv ℝ g 0).map_smul z.1 (1 : ℝ)
    simpa only [hv0, rescale_zero, h0, hg0, zero_add, hlin] using
      tangent_graph B hB z.1 z.2
  · have hgv : v • rescale g v z.1 = g (v • z.1) := by
      simpa [hg0] using smul_rescale_sub (hg.of_le (by norm_num) : ContDiff ℝ 1 g) v z.1
    simpa only [rescale_eq_zero_iff hf h0 hv0, Prod.smul_fst, Prod.smul_snd, ← hgv,
      (smul_right_injective E hv0).eq_iff] using hz v hv

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

omit [CompleteSpace E] in
/-- Reading linear differences of sheet coordinates commutes with rescaling
the lifted graphs, including at the tangent endpoint. -/
theorem rescale_comp (T : G →L[ℝ] F) {f : E → G} (hf : ContDiff ℝ ∞ f) (v : ℝ) (z : E) :
    rescale (T ∘ f) v z = T (rescale f v z) := by
  by_cases hv : v = 0
  · simp [hv, fderiv_comp _ T.differentiableAt (hf.differentiable (by simp) _), T.fderiv]
  have h := congrArg T (smul_rescale_sub (hf.of_le (by simp)) v z)
  apply sub_left_injective (b := T (f 0))
  apply smul_right_injective F hv
  exact (smul_rescale_sub (T.contDiff.comp (hf.of_le (by simp))) v z).trans (by
    simpa only [Function.comp_apply, map_smul, map_sub] using h.symm)

/-- Simultaneously localize all the triple incidences of the actual graph.
In a four-strand braid chart, `f` records the lateral coordinates and
`T i` reads the two differences for the triple omitting strand `i`.
The single cutoff leaves a stationary exterior for all the lifted sheets. -/
theorem exists_supported_event_tracks [FiniteDimensional ℝ E] {ι : Type*} [Finite ι]
    {f : ℝ × E → G} (hf : ContDiff ℝ ∞ f) (T : ι → G →L[ℝ] F) (h0 : ∀ i, T i (f 0) = 0)
    (B : ι → E ≃L[ℝ] F) (hB : ∀ i, fderiv ℝ (T i ∘ f) 0 ∘L ContinuousLinearMap.inr ℝ ℝ E =
      (B i).toContinuousLinearMap) {U : Set (ℝ × E)} (hU : IsOpen U) (hU0 : 0 ∈ U) :
    ∃ (χ : ℝ × E → ℝ) (g : ι → ℝ → E), ContDiff ℝ ∞ χ ∧ IsCompact (tsupport χ) ∧
      tsupport χ ⊆ U ∧ (∀ i, ContDiff ℝ 2 (g i) ∧ g i 0 = 0) ∧
      (∀ z ∉ tsupport χ, ∀ u, supported χ f u z = f z) ∧
      (∀ᶠ z in 𝓝 (0 : ℝ × E), ∀ u ∈ Icc (0 : ℝ) 1, ∀ i,
        T i (supported χ f u z) = 0 ↔ z.2 = rescale (g i) (1 - u) z.1) ∧
      (∀ᶠ z in 𝓝 (0 : ℝ × E), supported χ f 1 z = f 0 + fderiv ℝ f 0 z) := by
  obtain ⟨χ, hc, _, hK, hKU, hone, hout⟩ := exists_supported (F := G) hU hU0
  choose g hg hg0 he using fun i => exists_rescaled_event ((T i).contDiff.comp hf)
    (h0 i) (B i) (hB i)
  refine ⟨χ, g, hc, hK, hKU, fun i => ⟨hg i, hg0 i⟩, fun z hz => hout z hz f hf,
    ?_, hone.mono fun z hz => by simpa using hz f 1⟩
  filter_upwards [hone, Filter.eventually_all.mpr he] with z hz hez u hu i
  simpa only [hz, ← rescale_comp (T i) hf] using
    hez i (1 - u) ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩

omit [CompleteSpace E] in
/-- A rescaled twice differentiable track is continuously differentiable
jointly in scale and outer time, through the affine endpoint. -/
theorem contDiff_one_track {g : ℝ → E} (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 1 (fun q : ℝ × ℝ => rescale g q.1 q.2) :=
  contDiff_const.add (((hg.contDiff_hadamardFactor_of_succ 1 g 0).comp
    (contDiff_fst.smul contDiff_snd)).clm_apply contDiff_snd)

/-- All the tracks enter every prescribed event neighborhood at sufficiently
small outer time, uniformly in scale. Combined with the zero-set iff this
guarantees existence as well as uniqueness in the chosen common box. -/
theorem eventually_tracks_mem {ι : Type*} [Finite ι] {g : ι → ℝ → E}
    (hg : ∀ i, ContDiff ℝ 2 (g i)) (hg0 : ∀ i, g i 0 = 0)
    {V : Set (ℝ × E)} (hV : V ∈ 𝓝 0) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ v ∈ Icc (0 : ℝ) 1, ∀ i, (s, rescale (g i) v s) ∈ V := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro v _
  refine Filter.eventually_all.mpr fun i => ?_
  exact (continuous_fst.prodMk ((contDiff_one_track (hg i)).continuous.comp continuous_swap))
    |>.continuousAt (x := (0, v)) (by
      simpa [rescale, hg0] using (show V ∈ 𝓝 ((0, 0) : ℝ × E) from hV))

/-- Strict tangent height order gives the two opposite physical event orders
uniformly over the supported deformation's central germ. -/
theorem eventually_height_order {a b : ℝ → E} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (h0 : a 0 = b 0) (height : E →L[ℝ] ℝ)
    (hlt : height (fderiv ℝ a 0 1) < height (fderiv ℝ b 0 1)) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ v ∈ Icc (0 : ℝ) 1,
      (0 < s → height (rescale a v s) < height (rescale b v s)) ∧
      (s < 0 → height (rescale b v s) < height (rescale a v s)) := by
  have hc (f : ℝ → E) (hf : ContDiff ℝ 2 f) :
      Continuous (fun x => height (hadamardFactor f 0 x 1)) :=
    height.continuous.comp ((hf.contDiff_hadamardFactor_of_succ 1 f 0).continuous.clm_apply
      continuous_const)
  have hord := ((hc a ha).continuousAt (x := 0)).eventually_lt (hc b hb).continuousAt
    (by simpa using hlt)
  filter_upwards [eventually_rescaled hord] with s hs v hv
  have hread (f : ℝ → E) : height (rescale f v s) =
      height (f 0) + s * height (hadamardFactor f 0 (v • s) 1) := by
    simpa [rescale] using congrArg (fun e => height (f 0) + height e)
      ((hadamardFactor f 0 (v • s)).map_smul s (1 : ℝ))
  simpa only [hread, h0, add_lt_add_iff_left] using
    And.intro (fun hp : 0 < s => mul_lt_mul_of_pos_left (hs v hv) hp)
      (fun hn : s < 0 => mul_lt_mul_of_neg_left (hs v hv) hn)

/-- Read the two lateral differences of the three strands other than `i`.
Each graph value consists of its lateral coordinate followed by depth. -/
def tripleDifference (i : Fin 4) : (Fin 4 → ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  let lateral (j : Fin 3) : (Fin 4 → ℝ × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.proj (R := ℝ) (i.succAbove j))
  (lateral 1 - lateral 0).prod (lateral 2 - lateral 0)

/-- The zero condition is actual planar coincidence at the shared braid
coordinate, with the depth coordinates free. -/
theorem tripleDifference_eq_zero (i : Fin 4) (p : Fin 4 → ℝ × ℝ) :
    tripleDifference i p = 0 ↔ ∀ j : Fin 3, (p (i.succAbove j)).1 = (p (i.succAbove 0)).1 := by
  simp [tripleDifference, Prod.ext_iff, Fin.forall_fin_succ, sub_eq_zero]

/-- For four actual lifted graphs in one braid chart, a single supported
deformation has exactly one concurrence of each labelled triple in a common
open (height, braid-coordinate) window, on every sufficiently small outer
slice. The four fixed-time isomorphisms are precisely the rank-wall repair.
The endpoint agrees with the affine tangent graphs on a neighborhood. -/
theorem exists_supported_four_graphs
    {f : ℝ × (ℝ × ℝ) → Fin 4 → ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ i : Fin 4, (f 0 i).1 = (f 0 0).1)
    (B : Fin 4 → (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (hB : ∀ i, fderiv ℝ (tripleDifference i ∘ f) 0 ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) =
      (B i).toContinuousLinearMap) {U : Set (ℝ × (ℝ × ℝ))} (hU : IsOpen U) (hU0 : 0 ∈ U) :
    ∃ χ : ℝ × (ℝ × ℝ) → ℝ, ContDiff ℝ ∞ χ ∧ IsCompact (tsupport χ) ∧ tsupport χ ⊆ U ∧
      (∀ z ∉ tsupport χ, ∀ u, supported χ f u z = f z) ∧
      (∀ᶠ z in 𝓝 0, supported χ f 1 z = f 0 + fderiv ℝ f 0 z) ∧
      ∃ W : Set (ℝ × ℝ), IsOpen W ∧ (0 : ℝ × ℝ) ∈ W ∧
        ∀ᶠ s : ℝ in 𝓝 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
          ∃! e, e ∈ W ∧ ∀ j : Fin 3, (supported χ f u (s, e) (i.succAbove j)).1 =
            (supported χ f u (s, e) (i.succAbove 0)).1 := by
  have hzero (i : Fin 4) : tripleDifference i (f 0) = 0 :=
    (tripleDifference_eq_zero ..).mpr fun j => (h0 _).trans (h0 _).symm
  obtain ⟨χ, g, hc, hK, hKU, hg, hout, he, hend⟩ :=
    exists_supported_event_tracks hf tripleDifference hzero B hB hU hU0
  obtain ⟨S, W, hS, hS0, hW, hW0, hSW⟩ := mem_nhds_prod_iff'.mp he
  refine ⟨χ, hc, hK, hKU, hout, hend, W, hW, hW0, ?_⟩
  filter_upwards [hS.mem_nhds hS0, eventually_tracks_mem (fun i => (hg i).1)
    (fun i => (hg i).2) ((hS.prod hW).mem_nhds (show (0 : ℝ × (ℝ × ℝ)) ∈ S ×ˢ W from
      ⟨hS0, hW0⟩))] with s hs hmem u hu i
  have hw := (hmem (1 - u) ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩ i).2
  have hiff (e : ℝ × ℝ) (hew : e ∈ W) :=
    (tripleDifference_eq_zero i (supported χ f u (s, e))).symm.trans
      (hSW (a := (s, e)) ⟨hs, hew⟩ u hu i)
  exact ⟨_, ⟨hw, (hiff _ hw).mpr rfl⟩, fun e he => (hiff e he.1).mp he.2⟩

end ExoticS4.Movie.ExceptionalGraphDeformation
