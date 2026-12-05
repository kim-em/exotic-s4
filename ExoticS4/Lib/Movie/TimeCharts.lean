/-
Uniform chartwise C¹ control of time increments (F l.587-601).
-/
module

public import ExoticS4.Lib.Movie.TimeSubdivision
public import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv

/-!
# Chartwise control for fragmentation

A smooth ambient isotopy has uniformly small relative increments in value and
first spatial derivative on compact subsets of coordinate charts. Both time
variables are retained until compactness selects the finite subdivision.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set Filter Metric unitInterval
open scoped Manifold ContDiff Topology

variable {X : ClosedSmooth4}

/-- A relative time increment in a fixed coordinate chart. Values outside the
chart domain are immaterial; every estimate below includes domain membership. -/
def chartQuotient (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X)
    (ψ : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 X ∞) (p : I × I) (y : E4) : E4 :=
  ψ.symm (Φ (p.2, Φ.symm (p.1, ψ y)))

/-- At equal times the coordinate expression is the identity on the chart source. -/
theorem chartQuotient_diag (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X)
    (ψ : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 X ∞) (t : I)
    {y : E4} (hy : y ∈ ψ.source) : chartQuotient Φ ψ (t, t) y = y := by
  simpa only [chartQuotient, Φ.apply_symm_apply_mk, PartialDiffeomorph.symm] using ψ.left_inv hy

/-- Joint smoothness holds whenever the original and moved points are in the chart. -/
theorem contMDiffAt_chartQuotient (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X)
    (ψ : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 X ∞) {q : (I × I) × E4}
    (hy : q.2 ∈ ψ.source)
    (himage : Φ (q.1.2, Φ.symm (q.1.1, ψ q.2)) ∈ ψ.target) :
    ContMDiffAt (((𝓡∂ 1).prod (𝓡∂ 1)).prod (𝓡 4)) (𝓡 4) ∞
      (Function.uncurry (chartQuotient Φ ψ)) q := by
  exact (ψ.symm.contMDiffOn.contMDiffAt (ψ.open_target.mem_nhds himage)).comp q
    ((Φ.contMDiff _).comp q
      ((contMDiffAt_snd.comp q contMDiffAt_fst).prodMk
        ((Φ.symm.contMDiff _).comp q
          ((contMDiffAt_fst.comp q contMDiffAt_fst).prodMk
            ((ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hy)).comp q
              contMDiffAt_snd)))))

/-- The spatial derivative at equal times is exactly the identity. -/
theorem fderiv_chartQuotient_diag (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X)
    (ψ : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 X ∞) (t : I)
    {y : E4} (hy : y ∈ ψ.source) :
    fderiv ℝ (chartQuotient Φ ψ (t, t)) y = ContinuousLinearMap.id ℝ E4 := by
  exact (show chartQuotient Φ ψ (t, t) =ᶠ[𝓝 y] id from
    Filter.eventually_of_mem (ψ.open_source.mem_nhds hy)
      (fun z hz => chartQuotient_diag Φ ψ t hz)).fderiv_eq.trans fderiv_id

/-- Strict value and derivative estimates, together with validity of the chart. -/
def ChartSmall (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X)
    (ψ : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 X ∞) (ε : ℝ)
    (q : (I × I) × E4) : Prop :=
  q.2 ∈ ψ.source ∧ Φ (q.1.2, Φ.symm (q.1.1, ψ q.2)) ∈ ψ.target ∧
    ‖chartQuotient Φ ψ q.1 q.2 - q.2‖ < ε ∧
    ‖fderiv ℝ (chartQuotient Φ ψ q.1) q.2 - ContinuousLinearMap.id ℝ E4‖ < ε

/-- Both estimates hold on a neighbourhood of every diagonal time and chart point.
Joint smoothness supplies continuity of the spatial derivative, including at time ends. -/
theorem eventually_chartSmall_diag (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X)
    (ψ : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 X ∞) {ε : ℝ} (hε : 0 < ε)
    (t : I) {y : E4} (hy : y ∈ ψ.source) :
    ∀ᶠ q in 𝓝 ((t, t), y), ChartSmall Φ ψ ε q := by
  have himage : Φ (t, Φ.symm (t, ψ y)) ∈ ψ.target := by
    simpa only [Φ.apply_symm_apply_mk] using ψ.map_source hy
  have hmove : ContinuousAt
      (fun q : (I × I) × E4 => Φ (q.1.2, Φ.symm (q.1.1, ψ q.2))) ((t, t), y) :=
    (continuous_time_quotient Φ).continuousAt.comp
      (continuousAt_fst.prodMk
        ((ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hy)).continuousAt.comp
          continuousAt_snd))
  have hf := contMDiffAt_chartQuotient Φ ψ (q := ((t, t), y)) hy himage
  have hval : ∀ᶠ q in 𝓝 ((t, t), y), ‖chartQuotient Φ ψ q.1 q.2 - q.2‖ < ε :=
    (hf.continuousAt.sub continuousAt_snd).norm.eventually_lt continuousAt_const
      (by simpa only [Pi.sub_apply, Function.uncurry_apply_pair, chartQuotient_diag Φ ψ t hy,
        sub_self, norm_zero] using hε)
  have hderiv : ∀ᶠ q in 𝓝 ((t, t), y),
      ‖fderiv ℝ (chartQuotient Φ ψ q.1) q.2 - ContinuousLinearMap.id ℝ E4‖ < ε :=
    (((hf.fderiv_right (n := 0) (by simp)).continuousAt).sub continuousAt_const).norm.eventually_lt
      continuousAt_const (by simpa only [Pi.sub_apply,
        fderiv_chartQuotient_diag Φ ψ t hy, sub_self, norm_zero] using hε)
  filter_upwards [continuousAt_snd.preimage_mem_nhds (ψ.open_source.mem_nhds hy),
    hmove.preimage_mem_nhds (ψ.open_target.mem_nhds himage), hval, hderiv]
    with q hq hqmove hqval hqd using ⟨hq, hqmove, hqval, hqd⟩

/-- F l.587-601, GM.6a time subdivision: one finite subdivision makes every
relative increment uniformly `C¹`-small on each member of a finite collection of
compact coordinate sets. The entire subinterval, and not only its endpoint, is
controlled. The chart domains and all coordinate sets are explicit inputs. -/
theorem exists_time_subdivision_charts (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X)
    {ι : Type*} [Finite ι]
    (ψ : ι → PartialDiffeomorph (𝓡 4) (𝓡 4) E4 X ∞)
    (K : ι → Set E4) (hK : ∀ i, IsCompact (K i))
    (hsource : ∀ i, K i ⊆ (ψ i).source) (ε : ι → ℝ) (hε : ∀ i, 0 < ε i) :
    ∃ (N : ℕ) (τ : ℕ → I), 0 < N ∧ τ 0 = 0 ∧ Monotone τ ∧ τ N = 1 ∧
      (timeComposite Φ τ N).final = Φ.final ∧
      ∀ n, ∀ s ∈ Icc (τ n) (τ (n + 1)), ∀ i, ∀ y ∈ K i,
        ChartSmall Φ (ψ i) (ε i) ((τ n, s), y) := by
  have hnear (i : ι) (t : I) :
      {p : I × I | ∀ y ∈ K i, ChartSmall Φ (ψ i) (ε i) (p, y)} ∈ 𝓝 (t, t) :=
    (hK i).eventually_forall_of_forall_eventually fun y hy =>
      eventually_chartSmall_diag Φ (ψ i) (hε i) t (hsource i hy)
  obtain ⟨N, τ, hN, hzero, hmono, hone, hsmall⟩ := exists_time_subdivision
    (isOpen_iInter_of_finite (fun i : ι =>
      isOpen_interior (s := {p : I × I | ∀ y ∈ K i,
        ChartSmall Φ (ψ i) (ε i) (p, y)})))
    (fun t => mem_iInter.mpr (fun i => mem_interior_iff_mem_nhds.mpr (hnear i t)))
  exact ⟨N, τ, hN, hzero, hmono, hone,
    (timeComposite_final Φ τ hzero N).trans
      ((congrArg Φ.timeSlice hone).trans Φ.final_def.symm),
    fun n s hs i => interior_subset (mem_iInter.mp (hsmall n s hs) i)⟩

end ExoticS4.Movie
