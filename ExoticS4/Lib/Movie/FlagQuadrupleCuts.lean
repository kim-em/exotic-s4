module

public import ExoticS4.Lib.Movie.FlagQuadrupleCharts
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

/-!
# Side cuts of an actual MM10 quadruple

F l.596–601 and Bar-Natan Fig. 12. At fixed outer time and movie height,
a participating pair has a unique nearby crossing in its specified source
charts. Two of the four triple tracks at the same height would therefore
share a crossing. Their union would give another quadruple, which the
spacetime rank excludes.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Filter Function Set
open scoped ContDiff Manifold Topology

private theorem exists_injOn_of_invertible {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {p : E} (hf : ContDiffAt ℝ ∞ f p)
    (hi : (fderiv ℝ f p).IsInvertible) :
    ∃ U ∈ 𝓝 p, InjOn f U := by
  obtain ⟨L, hL⟩ := hi
  have hd : HasStrictFDerivAt f (L : E →L[ℝ] F) p :=
    hL.symm ▸ hf.hasStrictFDerivAt_fderiv (by simp)
  let e := hd.toOpenPartialHomeomorph f
  exact ⟨e.source, e.open_source.mem_nhds hd.mem_toOpenPartialHomeomorph_source,
    e.injOn⟩

namespace FlagFamily

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

private theorem exists_pairSource (A : FlagFamily M) (s : ℝ) (x : Fin 2 → M)
    (h : A.IsTransverseStillPair s x) :
    ∃ U ∈ 𝓝 (s, sourceChartCenter x), InjOn (fun w => (w.1, A.pairValues x w)) U := by
  let p := (s, sourceChartCenter x)
  let F := A.pairValues x
  let D := fderiv ℝ F p
  have hF := A.contDiffAt_pairValues s x
  have hinj : Injective (D ∘L ContinuousLinearMap.inr ℝ ℝ (Fin 2 → FlagSourcePlane)) :=
    h.isInvertible_pairValues.injective
  have htotal : Injective ((ContinuousLinearMap.fst ℝ ℝ (Fin 2 → FlagSourcePlane)).prod D) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hw' : w.1 = 0 ∧ D w = 0 := Prod.mk_eq_zero.mp hw
    have he : (0, w.2) = w := Prod.ext hw'.1.symm rfl
    have hz : w.2 = 0 := hinj ((show D (0, w.2) = 0 from he.symm ▸ hw'.2).trans
      ((D ∘L ContinuousLinearMap.inr ℝ ℝ (Fin 2 → FlagSourcePlane)).map_zero).symm)
    exact Prod.mk_eq_zero.mpr ⟨hw'.1, hz⟩
  have hderiv : fderiv ℝ (fun w => (w.1, F w)) p =
      (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → FlagSourcePlane)).prod D :=
    (hasFDerivAt_fst.prodMk (hF.differentiableAt (by simp)).hasFDerivAt).fderiv
  exact exists_injOn_of_invertible (contDiffAt_fst.prodMk hF)
    (hderiv.symm ▸ (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq
      (by simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_pi_fintype,
        Module.finrank_prod])).mpr
        htotal)

/-- F l.599–601. In physical source coordinates a transverse still pair is
unique for its outer time, projection difference and first height. The
neighbourhood is in the continuation, so nearby core cuts may vary. -/
theorem exists_stillPair_neighborhood (A : FlagFamily M) (s : ℝ) (x : Fin 2 → M)
    (h : A.IsTransverseStillPair s x) :
    ∃ U ∈ 𝓝 (s, x), ∀ {t : ℝ} {u v : Fin 2 → M}, (t, u) ∈ U → (t, v) ∈ U →
      A.projection t (u 1) - A.projection t (u 0) =
        A.projection t (v 1) - A.projection t (v 0) →
      A.height t (u 0) = A.height t (v 0) → u = v := by
  obtain ⟨V, hv, inj⟩ := A.exists_pairSource s x h
  let c (i : Fin 2) := chartAt FlagSourcePlane (x i)
  let coords (z : ℝ × (Fin 2 → M)) := (z.1, fun i => c i (z.2 i))
  have hc : ContinuousAt coords (s, x) := continuousAt_fst.prodMk (continuousAt_pi.mpr fun i =>
    ((c i).continuousAt (mem_chart_source _ _)).comp (f := fun z : ℝ × (Fin 2 → M) => z.2 i)
      ((continuous_apply i).continuousAt.comp continuousAt_snd))
  let U := {z | coords z ∈ V ∧ ∀ i, z.2 i ∈ (c i).source}
  have near : U ∈ 𝓝 (s, x) := (hc.eventually hv).and (eventually_all.mpr fun i =>
    ((continuous_apply i).comp continuous_snd).continuousAt.eventually
      ((c i).open_source.mem_nhds (mem_chart_source _ _)))
  have values {z : ℝ × (Fin 2 → M)} (hz : z ∈ U) :
      A.pairValues x (coords z) =
        (fun _ : Fin 1 => A.projection z.1 (z.2 1) - A.projection z.1 (z.2 0),
          A.height z.1 (z.2 0)) :=
    Prod.ext (funext fun i => by
      fin_cases i; simp [pairValues, multipleDifference, coords, c, (c _).left_inv (hz.2 _)])
      (congrArg (fun p => A.height z.1 p) ((c 0).left_inv (hz.2 0)))
  exact ⟨U, near, fun {t u v} hu hv diff height =>
    let he := inj hu.1 hv.1 (Prod.ext rfl ((values hu).trans
      ((Prod.ext (funext fun _ => diff) height).trans (values hv).symm)))
    funext fun i => (c i).injOn (hu.2 i) (hv.2 i)
      (congrArg (fun w : ℝ × (Fin 2 → FlagSourcePlane) => w.2 i) he)⟩

/-- Two tied sites cannot approach a common transverse pair with disjoint
sources. This checks a repeated-tuple boundary face for arbitrary numbers of
participating sources, without prescribing continuations of any event track
(F l.599–601). -/
theorem eventually_eq_shared_still_pair (A : FlagFamily M) {k : ℕ} (s : ℝ) (x : Fin k → M)
    (l r : Fin 2 → Fin k) (share : x ∘ l = x ∘ r) (h : A.IsTransverseStillPair s (x ∘ l)) :
    ∀ᶠ z : ℝ × (Fin k → M) in 𝓝 (s, x),
      A.projection z.1 (z.2 (l 1)) = A.projection z.1 (z.2 (l 0)) →
      A.projection z.1 (z.2 (r 1)) = A.projection z.1 (z.2 (r 0)) →
      A.height z.1 (z.2 (l 0)) = A.height z.1 (z.2 (r 0)) →
      z.2 ∘ l = z.2 ∘ r :=
  let ⟨U, hu, uniq⟩ := A.exists_stillPair_neighborhood s (x ∘ l) h
  let pair (f : Fin 2 → Fin k) (z : ℝ × (Fin k → M)) := (z.1, z.2 ∘ f)
  have cont (f) : Continuous (pair f) := continuous_fst.prodMk
    (continuous_pi fun i => (continuous_apply (f i)).comp continuous_snd)
  have near (f) (hf : x ∘ l = x ∘ f) : ∀ᶠ z in 𝓝 (s, x), pair f z ∈ U :=
    (cont f).continuousAt.eventually (show U ∈ 𝓝 (s, x ∘ f) from hf ▸ hu)
  ((near l rfl).and (near r share)).mono fun _ ⟨hl, hr⟩ left right height =>
    uniq hl hr ((sub_eq_zero.mpr left).trans (sub_eq_zero.mpr right).symm) height

private theorem exists_quadrupleSource (A : FlagFamily M) (q : A.multiple 4)
    (hq : A.IsRegularMultiple q) :
    ∃ U ∈ 𝓝 (q.val.1, sourceChartCenter q.val.2), InjOn (A.multipleDifference q.val.2) U :=
  exists_injOn_of_invertible (A.contDiffAt_multipleDifference q.val.1 q.val.2)
    ((ContinuousLinearMap.isInvertible_iff_surjective_of_finrank_eq
      (by simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_pi_fintype,
        Module.finrank_prod])).mpr hq)

/-- The four triples at an actual quadruple, indexed by the omitted sheet.
The coordinates of the omitted sheet are unused. Each other coordinate is
in the original source chart of its physical sheet (F l.596–601). -/
structure QuadrupleTripleTracks (A : FlagFamily M) (q : A.multiple 4) where
  /-- Standard source coordinates along the track, indexed by physical sheet. -/
  coords : Fin 4 → ℝ → Fin 4 → FlagSourcePlane
  at_center : ∀ i, coords i q.val.1 = sourceChartCenter q.val.2
  smooth : ∀ i, ContDiffAt ℝ ∞ (coords i) q.val.1
  /-- Each track consists of actual distinct-source incidences. -/
  incidence : ∀ᶠ t in 𝓝 q.val.1, ∀ i : Fin 4,
    (t, fun j => (chartAt FlagSourcePlane (q.val.2 (i.succAbove j))).symm
      (coords i t (i.succAbove j))) ∈ A.multiple 3
  /-- The track exhausts the nearby triple incidences on those labelled charts. -/
  unique_graph : ∀ i : Fin 4,
    ∀ᶠ z in 𝓝 (q.val.1, sourceChartCenter (q.val.2 ∘ i.succAboveEmb)),
      A.multipleDifference (q.val.2 ∘ i.succAboveEmb) z = 0 ↔
        (fun j => coords i z.1 (i.succAbove j)) = z.2

namespace QuadrupleTripleTracks

variable {A : FlagFamily M} {q : A.multiple 4} (T : A.QuadrupleTripleTracks q)

/-- The actual common movie height of the triple omitting sheet `i`.
We read it on the first remaining sheet (F l.596–601). -/
def height (i : Fin 4) (t : ℝ) : ℝ :=
  (A.projectionInSourceCharts q.val.2 (t, T.coords i t) (i.succAbove 0)).2.2

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
private theorem continuousAt_coords (i : Fin 4) :
    ContinuousAt (fun t => (t, T.coords i t)) q.val.1 :=
  continuousAt_id.prodMk (T.smooth i).continuousAt

/-- The heights are continuous at the central movie (F l.596–601). -/
theorem continuousAt_height (i : Fin 4) : ContinuousAt (T.height i) q.val.1 := by
  have h :=
    (A.contDiffAt_projectionInSourceCharts q.val.1 q.val.2 (i.succAbove 0)).snd.snd.continuousAt
  have ht := T.continuousAt_coords i
  rw [ContinuousAt, T.at_center i] at ht
  rw [ContinuousAt, height, T.at_center i]
  exact h.tendsto.comp ht

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
private theorem eventually_projection_eq :
    ∀ᶠ t in 𝓝 q.val.1, ∀ i k l, k ≠ i → l ≠ i →
      A.projectionInSourceCharts q.val.2 (t, T.coords i t) k =
        A.projectionInSourceCharts q.val.2 (t, T.coords i t) l := by
  filter_upwards [T.incidence] with t ht i k l hk hl
  obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hk
  obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hl
  exact (ht i).2 a b

private theorem exists_sharedSheets :
    ∀ i j : Fin 4, i ≠ j →
      ∃ a b : Fin 4, a ≠ b ∧ a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j := by
  decide

private theorem eventually_ne_height
    (hr : A.IsRegularMultiple q)
    (hp : ∀ e : Fin 2 ↪ Fin 4, A.IsTransverseStillPair q.val.1 (q.val.2 ∘ e))
    {i j : Fin 4} (hij : i ≠ j) :
    ∀ᶠ t in 𝓝 q.val.1, t ≠ q.val.1 → T.height i t ≠ T.height j t := by
  obtain ⟨a, b, hab, hai, haj, hbi, hbj⟩ := exists_sharedSheets i j hij
  let e : Fin 2 ↪ Fin 4 :=
    ⟨![a, b], fun u v huv => by
      fin_cases u <;> fin_cases v <;> simp_all⟩
  have h0 : e 0 = a := rfl
  have h1 : e 1 = b := rfl
  obtain ⟨U, hU, hpair⟩ := A.exists_pairSource q.val.1 (q.val.2 ∘ e) (hp e)
  obtain ⟨W, hW, hquad⟩ := A.exists_quadrupleSource q hr
  let pair (k : Fin 4) (t : ℝ) := (t, fun l => T.coords k t (e l))
  let merged (t : ℝ) := (t, fun k => if k = i then T.coords j t k else T.coords i t k)
  have smooth_coord (k l : Fin 4) :
      ContDiffAt ℝ ∞ (fun t => T.coords k t l) q.val.1 :=
    (contDiffAt_apply ℝ _ l _).comp _ (T.smooth k)
  have pair_near (k : Fin 4) : ∀ᶠ t in 𝓝 q.val.1, pair k t ∈ U :=
    (show ContinuousAt (pair k) q.val.1 from continuousAt_id.prodMk
      (continuousAt_pi.mpr fun l => (smooth_coord k (e l)).continuousAt)).eventually
      (by
        change U ∈ 𝓝 (pair k q.val.1)
        rw [show pair k q.val.1 = (q.val.1, sourceChartCenter (q.val.2 ∘ e)) from
          Prod.ext rfl (congrArg (fun v : Fin 4 → FlagSourcePlane => v ∘ e) (T.at_center k))]
        exact hU)
  have merged_near : ∀ᶠ t in 𝓝 q.val.1, merged t ∈ W :=
    (show ContinuousAt merged q.val.1 from continuousAt_id.prodMk
      (continuousAt_pi.mpr fun k => if hk : k = i then
        by simpa only [merged, ite_eq_left hk] using
          (smooth_coord j k).continuousAt
      else by simpa only [merged, ite_eq_right hk] using
          (smooth_coord i k).continuousAt)).eventually
      (by simpa [merged, T.at_center] using hW)
  have center_zero : A.multipleDifference q.val.2 (q.val.1, sourceChartCenter q.val.2) = 0 :=
    funext fun l => sub_eq_zero.mpr (by
      simpa only [multipleDifference, sourceChartCenter,
        (chartAt FlagSourcePlane (q.val.2 l.succ)).left_inv (mem_chart_source _ _),
        (chartAt FlagSourcePlane (q.val.2 0)).left_inv (mem_chart_source _ _)]
        using q.property.2 l.succ 0)
  filter_upwards [pair_near i, pair_near j, merged_near, T.eventually_projection_eq]
    with t hi hj hm htr ht heq
  have pair_values (k : Fin 4) (ha : a ≠ k) (hb : b ≠ k) :
      A.pairValues (q.val.2 ∘ e) (pair k t) = (0, T.height k t) := by
    refine Prod.ext (funext fun l => ?_) ?_
    · rw [Fin.eq_zero l]
      change A.projectionInSourceCharts q.val.2 (t, T.coords k t) (e 1) -
        A.projectionInSourceCharts q.val.2 (t, T.coords k t) (e 0) = 0
      rw [h1, h0, htr k b a hb ha, sub_self]
    · change (A.projectionInSourceCharts q.val.2 (t, T.coords k t) (e 0)).2.2 = _
      rw [h0, htr k a (k.succAbove 0) ha (k.succAbove_ne 0)]
      rfl
  have ha : T.coords i t a = T.coords j t a :=
    h0 ▸ congrFun (congrArg Prod.snd
      (hpair hi hj (Prod.ext rfl ((pair_values i hai hbi).trans
        ((congrArg (fun h => (0, h)) heq).trans (pair_values j haj hbj).symm))))) 0
  have hcommon (k : Fin 4) : A.projectionInSourceCharts q.val.2 (merged t) k =
      A.projectionInSourceCharts q.val.2 (t, T.coords i t) a := by
    by_cases hk : k = i
    · exact (show A.projectionInSourceCharts q.val.2 (merged t) k =
          A.projectionInSourceCharts q.val.2 (t, T.coords j t) k by
          simp only [merged, projectionInSourceCharts, ite_eq_left hk]).trans
        ((htr j k a (hk.symm ▸ hij) haj).trans
          (congrArg (fun z => A.projection t ((chartAt FlagSourcePlane (q.val.2 a)).symm z))
            ha.symm))
    · exact (show A.projectionInSourceCharts q.val.2 (merged t) k =
          A.projectionInSourceCharts q.val.2 (t, T.coords i t) k by
          simp only [merged, projectionInSourceCharts, ite_eq_right hk]).trans (htr i k a hk hai)
  have hz : A.multipleDifference q.val.2 (merged t) = 0 :=
    funext fun l => sub_eq_zero.mpr ((hcommon l.succ).trans (hcommon 0).symm)
  exact ht (congrArg Prod.fst (hquad hm (mem_of_mem_nhds hW) (hz.trans center_zero.symm)))

/-- One neighbourhood works for all four triple tracks. On either punctured
side their actual movie heights are pairwise distinct (F l.596–601). -/
theorem eventually_injective_height (hr : A.IsRegularMultiple q)
    (hp : ∀ e : Fin 2 ↪ Fin 4, A.IsTransverseStillPair q.val.1 (q.val.2 ∘ e)) :
    ∀ᶠ t in 𝓝 q.val.1, t ≠ q.val.1 → Injective (fun i => T.height i t) :=
  (eventually_all.mpr fun i => eventually_all.mpr fun j =>
      if h : i = j then Eventually.of_forall (fun _ _ _ => h)
      else (T.eventually_ne_height hr hp h).mono fun _ ht hn he => (ht hn he).elim).mono
    fun _ h ht _ _ he => h _ _ ht he

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
/-- All four tracks meet at the physical height of the central quadruple
(F l.596–601). -/
theorem height_at_center (i : Fin 4) : T.height i q.val.1 = A.height q.val.1 (q.val.2 0) :=
  let j := i.succAbove 0
  (show T.height i q.val.1 = A.height q.val.1 (q.val.2 j) by
    simp only [height, T.at_center, projectionInSourceCharts, sourceChartCenter,
      (chartAt FlagSourcePlane (q.val.2 (i.succAbove 0))).left_inv (mem_chart_source _ _),
      FlagFamily.height]
    rfl).trans
      (congrArg (fun p : FlagProjectionSpace => p.2.2) (q.property.2 j 0))

/-- The five still levels on either side can be taken within any prescribed
open movie-height padding containing the quadruple. The permutation records
the omitted sheet of each successive R3 (F l.596–601, Bar-Natan Fig. 12). -/
theorem eventually_interleaved_cuts (hr : A.IsRegularMultiple q)
    (hp : ∀ e : Fin 2 ↪ Fin 4, A.IsTransverseStillPair q.val.1 (q.val.2 ∘ e))
    {lo hi : ℝ} (hpad : A.height q.val.1 (q.val.2 0) ∈ Ioo lo hi) :
    ∀ᶠ t in 𝓝 q.val.1, t ≠ q.val.1 →
      ∃ (σ : Equiv.Perm (Fin 4)) (cut : Fin 5 → ℝ),
        StrictMono cut ∧ (∀ k, cut k ∈ Ioo lo hi) ∧
        ∀ i, T.height (σ i) t ∈ Ioo (cut i.castSucc) (cut i.succ) := by
  have hnear : ∀ᶠ t in 𝓝 q.val.1, ∀ i, T.height i t ∈ Ioo lo hi :=
    eventually_all.mpr fun i => (T.continuousAt_height i).eventually
      (isOpen_Ioo.mem_nhds (T.height_at_center i ▸ hpad))
  filter_upwards [T.eventually_injective_height hr hp, hnear] with t hsep hmem ht
  let f := fun i => T.height i t
  let σ := Tuple.sort f
  let y := f ∘ σ
  have hy : StrictMono y :=
    (Tuple.monotone_sort f).strictMono_of_injective ((hsep ht).comp σ.injective)
  let cut : Fin 5 → ℝ := ![(lo + y 0) / 2, (y 0 + y 1) / 2,
    (y 1 + y 2) / 2, (y 2 + y 3) / 2, (y 3 + hi) / 2]
  have hb (i : Fin 4) : y i ∈ Ioo lo hi := hmem (σ i)
  have h01 := hy (show (0 : Fin 4) < 1 by decide)
  have h12 := hy (show (1 : Fin 4) < 2 by decide)
  have h23 := hy (show (2 : Fin 4) < 3 by decide)
  have hbetween : ∀ i : Fin 4, y i ∈ Ioo (cut i.castSucc) (cut i.succ) := by
    intro i
    fin_cases i <;> simp [cut, Set.mem_Ioo] <;>
      constructor <;> linarith [(hb 0).1, (hb 3).2]
  refine ⟨σ, cut, Fin.strictMono_iff_lt_succ.mpr fun i =>
    (hbetween i).1.trans (hbetween i).2, ?_, hbetween⟩
  intro k
  fin_cases k <;> simp [cut, Set.mem_Ioo] <;>
    constructor <;> linarith [(hb 0).1, (hb 3).2]

end QuadrupleTripleTracks

end FlagFamily

namespace FlagGeneric

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] {A : FlagFamily M}

/-- Extract all four smooth side tracks of the actual quadruple. The only
ranks used are those in the existing genericity certificate (F l.596–601). -/
theorem exists_quadrupleTripleTracks (hA : FlagGeneric A) (q : A.multiple 4)
    (hq : q.val.1 ∈ Icc (0 : ℝ) 1) (hc : ∀ i, q.val.2 i ∈ A.core) :
    Nonempty (A.QuadrupleTripleTracks q) := by
  choose ψ hψ hsm hgraph hinc using fun i : Fin 4 =>
    hA.exists_quadrupleTriple_graph q hq hc i.succAboveEmb
  let coords (i : Fin 4) (t : ℝ) : Fin 4 → FlagSourcePlane :=
    @Fin.insertNth 3 (fun _ => FlagSourcePlane) i (FlagFamily.sourceChartCenter q.val.2 i) (ψ i t)
  have hcoord (i : Fin 4) (t : ℝ) (j : Fin 3) :
      coords i t (i.succAbove j) = ψ i t j := Fin.insertNth_apply_succAbove _ _ _ _
  refine ⟨⟨coords, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    rw [show coords i q.val.1 = @Fin.insertNth 3 (fun _ => FlagSourcePlane) i
      (FlagFamily.sourceChartCenter q.val.2 i) (ψ i q.val.1) from rfl, hψ i]
    exact Fin.insertNth_self_removeNth _ _
  · intro i
    refine contDiffAt_pi.mpr fun k => ?_
    by_cases hk : k = i
    · simpa only [hk, coords, Fin.insertNth_apply_same] using
        (contDiffAt_const : ContDiffAt ℝ ∞
          (fun _ : ℝ => FlagFamily.sourceChartCenter q.val.2 i) q.val.1)
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      simp only [hcoord]
      exact (contDiffAt_apply ℝ _ j _).comp _ (hsm i)
  · filter_upwards [eventually_all.mpr hinc] with t ht i
    simp only [hcoord]
    exact ht i
  · intro i
    simp only [hcoord]
    exact hgraph i

end FlagGeneric

end ExoticS4.Movie
