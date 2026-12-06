module

public import ExoticS4.Lib.Movie.FlagQuadrupleAxis
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# The physical separate-sheet coordinate at a mixed branch

F l.587–601 and S3-01d. Use the actual movie height and a planar shear
to give a regular separate sheet a scalar defining equation. This planar
coordinate is shared with the singular source and preserves outer time and
physical height.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagFamily

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

/-- Select the height-axis chart from intrinsic regularity of the separate
sheet alone. At an MM8 these are the two separate-source tests. -/
theorem exists_separate_braidChart (A : FlagFamily M) {s : ℝ} {p : M}
    (hp : ¬ A.IsBranch s p) (ht : ¬ A.IsHeightCritical s p) :
    ∃ c, Nonempty (BraidChart A s p c) := by
  let w := chartAt FlagSourcePlane p p
  let L := A.projectedSheetDerivative s p
  have he : L = mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, FlagProjectionSpace)
      (A.projection s) p := fderiv_comp_chartAt_symm (g := A.projection s)
  have hi : Injective L := he.symm ▸ not_not.mp hp
  have hL : HasFDerivAt (fun z => (A.sourceLift p (s, z)).1) L w :=
    (((A.contDiffAt_sourceLift s p).fst.comp w
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasFDerivAt
  let T := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp L)
  have hT : fderiv ℝ ((A.height s) ∘ (chartAt FlagSourcePlane p).symm) w = T :=
    hL.snd.snd.fderiv
  have hM : T = mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, ℝ) (A.height s) p :=
    hT.symm.trans (fderiv_comp_chartAt_symm (g := A.height s))
  have hheight : ∃ u, (L u).2.2 ≠ 0 := not_forall_not.mp fun h =>
    ht (hM.symm.trans (ContinuousLinearMap.ext fun u => not_not.mp (h u)))
  obtain ⟨c, hc⟩ := exists_common_heightAxis (fun _ : Unit => L) (fun _ => hi) (fun _ => hheight)
  exact ⟨c, nonempty_braidChart (hc ())⟩

/-- A defining equation on physical projected space-time. Its zero set is
exactly the local sheet recovered by its inverse source chart. Translation
by the planar vector (−c,1) increases the equation by the translation
parameter, even off the sheet, so its lateral minor is exactly one. -/
theorem exists_separateSheetEquation (A : FlagFamily M) {s : ℝ} {p : M}
    (hp : ¬ A.IsBranch s p) (ht : ¬ A.IsHeightCritical s p) :
    ∃ (c : ℝ) (B : BraidChart A s p c) (Q : ℝ × FlagProjectionSpace → ℝ),
      ContDiff ℝ ∞ Q ∧
      (∀ (z : ℝ × FlagProjectionSpace) u,
        Q (z.1, (z.2.1 - c * u, z.2.2.1 + u, z.2.2.2)) = Q z + u) ∧
      (∀ᶠ z in 𝓝 (s, A.projection s p), Q z = 0 ↔
        (A.sourceLift p (z.1, B.source (z.1, heightAxis c z.2))).1 = z.2) ∧
      ∀ᶠ w in 𝓝 (s, chartAt FlagSourcePlane p p), Q (w.1, (A.sourceLift p w).1) = 0 := by
  obtain ⟨c, ⟨B⟩⟩ := A.exists_separate_braidChart hp ht
  obtain ⟨f, hf, hgraph⟩ := B.exists_lifted_graph
  let read (z : ℝ × FlagProjectionSpace) := (z.1, heightAxis c z.2)
  have hr : ContDiff ℝ ∞ read := contDiff_fst.prodMk ((heightAxis c).contDiff.comp contDiff_snd)
  let Q (z : ℝ × FlagProjectionSpace) := z.2.2.1 + (f (read z)).1
  have shift (z : ℝ × FlagProjectionSpace) (u : ℝ) :
      read (z.1, (z.2.1 - c * u, z.2.2.1 + u, z.2.2.2)) = read z :=
    Prod.ext rfl (Prod.ext rfl (by simp [read]; ring))
  have eqn : ∀ᶠ z in 𝓝 (s, A.projection s p), Q z = 0 ↔
      (A.sourceLift p (z.1, B.source (read z))).1 = z.2 := by
    filter_upwards [hr.continuous.continuousAt.tendsto.eventually hgraph] with z hz
    rw [show (A.sourceLift p (z.1, B.source (z.1, heightAxis c z.2))).1 =
      (unpackBraid c (heightAxis c z.2) (f (read z))).1 from congrArg Prod.fst hz]
    exact ⟨fun h => Prod.ext (by dsimp [Q] at h; dsimp [unpackBraid, heightAxis_apply]; grind)
      (Prod.ext (by dsimp [Q] at h; dsimp [unpackBraid]; linarith) rfl),
      fun h => by have he := congrArg (fun w : FlagProjectionSpace => w.2.1) h
                  change -(f (read z)).1 = z.2.2.1 at he
                  dsimp only [Q]; linarith⟩
  refine ⟨c, B, Q, contDiff_snd.snd.fst.add (hf.comp hr).fst,
    fun z u => by simp only [Q, shift]; ring, eqn, ?_⟩
  let track (w : ℝ × FlagSourcePlane) := (w.1, (A.sourceLift p w).1)
  have htend : Tendsto track (𝓝 (s, chartAt FlagSourcePlane p p)) (𝓝 (s, A.projection s p)) := by
    simpa [track, sourceLift, projection,
      (chartAt FlagSourcePlane p).left_inv (mem_chart_source _ _)]
      using (continuousAt_fst.prodMk (A.contDiffAt_sourceLift s p).fst.continuousAt).tendsto
  filter_upwards [htend.eventually eqn, B.recovers] with w he hw
  exact he.mpr (by simpa only [track, read, readAxis] using
      (congrArg (fun v => (A.sourceLift p (w.1, v)).1) hw))

/-- F l.587–601. On a branch/separate double the fixed-time incidence
rank forces every nonzero projected branch velocity to have nonzero normal
component. In particular the physical height velocity gives the mixed time
minor in height-depth coordinates. -/
theorem mixed_normal_ne_zero (A : FlagFamily M) {s : ℝ} {x : Fin 2 → M}
    (hr : A.IsRegularMultipleAtTime s x) (hb : A.IsBranch s (x 0))
    (N : FlagProjectionSpace →L[ℝ] ℝ) (hN : Surjective N)
    (hsep : ∀ v, N (A.projectedSheetDerivative s (x 1) v) = 0)
    {u : FlagSourcePlane} (hu : A.projectedSheetDerivative s (x 0) u ≠ 0) :
    N (A.projectedSheetDerivative s (x 0) u) ≠ 0 := by
  let z := sourceChartCenter x
  let L (i : Fin 2) := A.projectedSheetDerivative s (x i)
  let D (i : Fin 2) := (L i).comp (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 2 => FlagSourcePlane) i)
  have hd (i : Fin 2) : HasFDerivAt (fun w : Fin 2 → FlagSourcePlane =>
      (A.sourceLift (x i) (s, w i)).1) (D i) z :=
    (show HasFDerivAt (fun v => (A.sourceLift (x i) (s, v)).1) (L i) (z i) from
      (((A.contDiffAt_sourceLift s (x i)).fst.comp (z i)
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasFDerivAt).comp
        (f := fun w : Fin 2 → FlagSourcePlane => w i) z (hasFDerivAt_apply i z)
  have hdiff : HasFDerivAt (fun w => A.multipleDifference x (s, w))
      (ContinuousLinearMap.pi fun i : Fin 1 => D i.succ - D 0) z :=
    hasFDerivAt_pi.mpr fun i => (hd i.succ).sub (hd 0)
  obtain ⟨y, hy⟩ := hN 1
  obtain ⟨w, hw⟩ := hr (fun _ => y)
  have hw' : L 1 (w 1) - L 0 (w 0) = y :=
    congrFun (hdiff.fderiv ▸ hw) 0
  have hn : N (L 0 (w 0)) ≠ 0 := fun h =>
    zero_ne_one (calc
      0 = N (L 1 (w 1) - L 0 (w 0)) := by rw [map_sub, hsep, h, sub_zero]
      _ = 1 := (congrArg N hw').trans hy)
  have hbranch : ¬ Injective (L 0) := (show L 0 =
    mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, FlagProjectionSpace) (A.projection s) (x 0) from
      fderiv_comp_chartAt_symm (g := A.projection s)).symm ▸ hb
  have hk : 1 ≤ Module.finrank ℝ (L 0).toLinearMap.ker :=
    Submodule.one_le_finrank_iff.mpr (fun h => hbranch (LinearMap.ker_eq_bot.mp h))
  let T := N.comp (L 0)
  have hT : 1 ≤ Module.finrank ℝ (LinearMap.range T.toLinearMap) :=
    Submodule.one_le_finrank_iff.mpr fun h =>
      hn (DFunLike.congr_fun (LinearMap.range_eq_bot.mp h) _)
  have hdim : Module.finrank ℝ FlagSourcePlane = 2 := by simp [FlagSourcePlane, Module.finrank_prod]
  have hker : T.toLinearMap.ker = (L 0).toLinearMap.ker :=
    (Submodule.eq_of_le_of_finrank_le (fun v hv => show N (L 0 v) = 0 from
      (congrArg N (LinearMap.mem_ker.mp hv)).trans N.map_zero) (by
        have h := T.toLinearMap.finrank_range_add_finrank_ker
        omega)).symm
  exact fun h => hu (LinearMap.mem_ker.mp (hker ▸ (show u ∈ T.toLinearMap.ker from h)))

/-- The physical graph normal annihilates the full sheet derivative. Its
value on the fixed-height lateral direction is one (F l.587–601). -/
theorem separateSheet_normal (A : FlagFamily M) {s : ℝ} {p : M}
    {c : ℝ} {Q : ℝ × FlagProjectionSpace → ℝ} (hQ : ContDiff ℝ ∞ Q)
    (hshift : ∀ (z : ℝ × FlagProjectionSpace) u,
      Q (z.1, (z.2.1 - c * u, z.2.2.1 + u, z.2.2.2)) = Q z + u)
    (hsheet : ∀ᶠ w in 𝓝 (s, chartAt FlagSourcePlane p p),
      Q (w.1, (A.sourceLift p w).1) = 0) :
    let N := fderiv ℝ (fun z => Q (s, z)) (A.projection s p)
    N (-c, 1, 0) = 1 ∧ N.comp (A.projectedSheetDerivative s p) = 0 := by
  let z := A.projection s p
  let w := chartAt FlagSourcePlane p p
  let q (y : FlagProjectionSpace) := Q (s, y)
  let v : FlagProjectionSpace := (-c, 1, 0)
  let N := fderiv ℝ q z
  have hd : HasFDerivAt q N z :=
    ((hQ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) z).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have he : (fun t : ℝ => q (z + t • v)) = fun t => q z + t := by
    funext t
    have h : z + t • v = (z.1 - c * t, z.2.1 + t, z.2.2) := by
      ext <;> simp [v, sub_eq_add_neg, mul_comm]
    exact h ▸ hshift (s, z) t
  have hone : N v = 1 := by
    have hc := hd.comp_hasDerivAt_of_eq 0 hline (by simp)
    change HasDerivAt (fun t : ℝ => q (z + t • v)) (N v) 0 at hc
    rw [he] at hc
    exact hc.deriv.symm.trans (by simp)
  have hs : (fun y => q ((A.sourceLift p (s, y)).1)) =ᶠ[𝓝 w] fun _ => 0 :=
    (show (fun a : ℝ × FlagSourcePlane => Q (a.1, (A.sourceLift p a).1)) =ᶠ[𝓝 (s, w)]
      fun _ => 0 from hsheet).comp_tendsto (continuousAt_const.prodMk continuousAt_id).tendsto
  have hval : (A.sourceLift p (s, w)).1 = z := by
    simp [sourceLift, projection, w, z,
      (chartAt FlagSourcePlane p).left_inv (mem_chart_source _ _)]
  have hP : HasFDerivAt (fun y => (A.sourceLift p (s, y)).1) (A.projectedSheetDerivative s p) w :=
    (((A.contDiffAt_sourceLift s p).fst.comp w
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasFDerivAt
  have hker : N.comp (A.projectedSheetDerivative s p) = 0 :=
    ((hval.symm ▸ hd : HasFDerivAt q N ((A.sourceLift p (s, w)).1)).comp w hP).fderiv.symm.trans
      (hs.fderiv_eq.trans (by simp))
  exact ⟨hone, hker⟩

/-- The defining equation from the actual separate chart gives the mixed
first-order minor on the actual branch, with no conormal rank assumption.
The directional derivative in the planar shear direction equals one. -/
theorem mixed_minor_of_separateSheetEquation (A : FlagFamily M) {s : ℝ} {x : Fin 2 → M}
    (hr : A.IsRegularMultipleAtTime s x) (hb : A.IsBranch s (x 0))
    (hco : A.projection s (x 0) = A.projection s (x 1))
    {c : ℝ} {Q : ℝ × FlagProjectionSpace → ℝ} (hQ : ContDiff ℝ ∞ Q)
    (hshift : ∀ (z : ℝ × FlagProjectionSpace) u,
      Q (z.1, (z.2.1 - c * u, z.2.2.1 + u, z.2.2.2)) = Q z + u)
    (hsheet : ∀ᶠ w in 𝓝 (s, chartAt FlagSourcePlane (x 1) (x 1)),
      Q (w.1, (A.sourceLift (x 1) w).1) = 0) :
    let N := fderiv ℝ (fun z => Q (s, z)) (A.projection s (x 0))
    N (-c, 1, 0) = 1 ∧ ∀ u, A.projectedSheetDerivative s (x 0) u ≠ 0 →
      N (A.projectedSheetDerivative s (x 0) u) ≠ 0 := by
  obtain ⟨hone, hker⟩ := A.separateSheet_normal hQ hshift hsheet
  rw [hco]
  let N := fderiv ℝ (fun z => Q (s, z)) (A.projection s (x 1))
  exact ⟨hone, fun _ hu => A.mixed_normal_ne_zero hr hb N
    (fun t => ⟨t • (-c, 1, 0), by
      rw [map_smul, show N (-c, 1, 0) = 1 from hone, smul_eq_mul, mul_one]⟩)
    (fun y => DFunLike.congr_fun hker y) hu⟩

/-- Transport the Morse test on the actual double curve to the mixed vertical
Hessian. Here γ parametrizes that fixed-outer-time curve in physical
(height, depth) coordinates. The depth velocity is also forced to be nonzero. -/
theorem mixed_vertical_hessian {F : FlagSourcePlane → ℝ} {γ : ℝ → FlagSourcePlane}
    (hF : ContDiffAt ℝ 2 F (γ 0)) (hγ : ContDiffAt ℝ 2 γ 0)
    (hzero : F ∘ γ =ᶠ[𝓝 0] fun _ => 0)
    (hcrit : deriv (fun r => (γ r).1) 0 = 0)
    (hm : iteratedDeriv 2 (fun r => (γ r).1) 0 ≠ 0)
    (ht : fderiv ℝ F (γ 0) (1, 0) ≠ 0) (hy : fderiv ℝ F (γ 0) (0, 1) = 0) :
    fderiv ℝ (fderiv ℝ F) (γ 0) (0, 1) (0, 1) ≠ 0 ∧ (deriv γ 0).2 ≠ 0 := by
  let L := fderiv ℝ F (γ 0)
  let H := fderiv ℝ (fderiv ℝ F) (γ 0)
  let v := deriv γ 0
  let a := iteratedDeriv 2 γ 0
  have hv : v.1 = 0 := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt
    0 (hγ.differentiableAt (by decide)).hasDerivAt).deriv).symm.trans hcrit
  have ha : a.1 ≠ 0 := fun h => hm (((ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedDeriv_comp_left
    hγ (i := 2) (by norm_num)).trans h)
  have hvelocity : v = v.2 • ((0, 1) : FlagSourcePlane) := Prod.ext (by simpa using hv) (by simp)
  have hacc : a = a.1 • ((1, 0) : FlagSourcePlane) + a.2 • ((0, 1) : FlagSourcePlane) := by simp
  have hL : L a = a.1 * L (1, 0) := by
    conv_lhs => rw [hacc, map_add, map_smul, map_smul]
    simp [show L (0, 1) = 0 from hy]
  have hH : H v v = v.2 * (v.2 * H (0, 1) (0, 1)) := by
    conv_lhs => rw [hvelocity]; simp only [map_smul, smul_apply, smul_eq_mul]
  have hchain := iteratedDeriv_two_comp hF hγ
  have he : (0 : ℝ) = H v v + L a :=
    (show iteratedDeriv 2 (F ∘ γ) 0 = 0 by rw [hzero.iteratedDeriv_eq]; simp).symm.trans hchain
  change H (0, 1) (0, 1) ≠ 0 ∧ v.2 ≠ 0
  have hprod : a.1 * L (1, 0) ≠ 0 := mul_ne_zero ha ht
  exact ⟨fun h => hprod (by simpa only [hH, hL, h, mul_zero, zero_add] using he.symm),
    fun h => hprod (by simpa only [hH, hL, h, zero_mul, zero_add] using he.symm)⟩

end ExoticS4.Movie.FlagFamily
