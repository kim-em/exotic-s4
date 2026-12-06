module

public import ExoticS4.Lib.Movie.FlagBranchReduction
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.LinearCombination
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# The crossing created or removed at an ordinary branch event

F l.587–601 and S8 §3. An ordinary R1 branch has an invertible reduced
time–height flag. Invert it in the squared separation coordinate. The
positive part gives two orderings of the same actual crossing, and the
boundary gives the branch point.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Filter Set Function
open scoped ContDiff Manifold Topology

namespace ReducedBranchFlag

/-- The two retained times of the reduced branch flag (F l.587–601). -/
def times (f : ReducedBranchFlag) (z : FlagSourcePlane) : FlagSourcePlane :=
  (f.time z, f.height z)

private theorem invertible_times (f : ReducedBranchFlag) (h : f.jacobian 0 ≠ 0) :
    (fderiv ℝ f.times 0).IsInvertible := by
  let P := fderiv ℝ f.time 0
  let H := fderiv ℝ f.height 0
  have hdiff : fderiv ℝ f.times 0 = P.prod H :=
    ((f.smooth_time.differentiableAt (by simp)).hasFDerivAt.prodMk
      (f.smooth_height.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [hdiff]
  apply (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq rfl).mpr
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hv' : v = v.1 • ((1, 0) : FlagSourcePlane) + v.2 • ((0, 1) : FlagSourcePlane) := by
    ext <;> simp
  have hp : v.1 * P (1, 0) + v.2 * P (0, 1) = 0 :=
    ((congrArg P hv').trans
      (by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul])).symm.trans
      (congrArg Prod.fst hv)
  have hh : v.1 * H (1, 0) + v.2 * H (0, 1) = 0 :=
    ((congrArg H hv').trans
      (by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul])).symm.trans
      (congrArg Prod.snd hv)
  have hv₁ : f.jacobian 0 * v.1 = 0 := by
    change (P (1, 0) * H (0, 1) - P (0, 1) * H (1, 0)) * v.1 = 0
    linear_combination H (0, 1) * hp - P (0, 1) * hh
  have hv₂ : f.jacobian 0 * v.2 = 0 := by
    change (P (1, 0) * H (0, 1) - P (0, 1) * H (1, 0)) * v.2 = 0
    linear_combination P (1, 0) * hh - H (1, 0) * hp
  exact Prod.ext ((mul_eq_zero.mp hv₁).resolve_left h) ((mul_eq_zero.mp hv₂).resolve_left h)

end ReducedBranchFlag

namespace FlagBranchChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A : FlagFamily M} {s : ℝ} {p : M}

/-- The local inverse of the actual reduced time–height flag, with the
physical crossing side specified by positive squared separation
(F l.587–601, S8 §3). -/
structure CrossingChart (b : FlagBranchChart A s p) where
  /-- Turn reduced coordinates into actual outer time and movie height. -/
  chart : OpenPartialHomeomorph FlagSourcePlane FlagSourcePlane
  zero_mem : 0 ∈ chart.source
  reads : (chart : FlagSourcePlane → FlagSourcePlane) = b.reduced.times
  /-- Regularity of the coordinate change at the event. -/
  inverse_smooth : ContDiffAt ℝ ∞ chart.symm (s, A.height s p)

variable (b : FlagBranchChart A s p)

private theorem reduced_center : b.reduced.times 0 = (s, A.height s p) := by
  have h := b.realizes.self_of_nhds
  change b.signed.time 0 = b.reduced.time (0, 0 ^ 2) ∧
    b.signed.height A 0 0 = b.reduced.height (0, 0 ^ 2) at h
  simpa [ReducedBranchFlag.times, FlagStratumChart.time, FlagStratumChart.height,
    b.signed.centered, Prod.mk_zero_zero] using (Prod.ext h.1.symm h.2.symm :
      (b.reduced.time (0, 0 ^ 2), b.reduced.height (0, 0 ^ 2)) =
        (b.signed.time 0, b.signed.height A 0 0))

/-- Construct the time–height coordinates of a regular branch event from
its nonzero reduced Jacobian (F l.587–601). -/
theorem exists_crossingChart (h : b.reduced.jacobian 0 ≠ 0) :
    Nonempty b.CrossingChart := by
  obtain ⟨L, hL⟩ := b.reduced.invertible_times h
  have hs : ContDiffAt ℝ ∞ b.reduced.times 0 :=
    b.reduced.smooth_time.prodMk b.reduced.smooth_height
  have hd : HasFDerivAt b.reduced.times (L : FlagSourcePlane →L[ℝ] FlagSourcePlane) 0 :=
    hL.symm ▸ (hs.differentiableAt (by simp)).hasFDerivAt
  exact ⟨⟨hs.toOpenPartialHomeomorph _ hd (by simp),
    hs.mem_toOpenPartialHomeomorph_source hd (by simp), rfl, b.reduced_center ▸ hs.to_localInverse hd (by simp)⟩⟩

namespace CrossingChart

variable {b} (C : b.CrossingChart)

@[simp] theorem at_center : C.chart 0 = (s, A.height s p) :=
  C.reads ▸ b.reduced_center

@[simp] theorem inverse_center : C.chart.symm (s, A.height s p) = 0 :=
  C.at_center ▸ C.chart.left_inv C.zero_mem

/-- The chosen signed lift of the inverse reduced coordinates, with
nonnegative separation (F l.587–601, S8 §3). -/
def signedCoordinate (t : FlagSourcePlane) : FlagSourcePlane :=
  ((C.chart.symm t).1, Real.sqrt (C.chart.symm t).2)

/-- The corresponding labelled sources in the actual continued sheet
(F l.587–601). -/
def configuration (t : FlagSourcePlane) : ℝ × (Fin 2 → M) :=
  (b.signed.chart (C.signedCoordinate t)).val

/-- Every sufficiently close time and height on the positive side gives an
actual distinct-source crossing, at that exact time and height
(F l.587–601, S8 §3). -/
theorem eventually_reads : ∀ᶠ t in 𝓝 (s, A.height s p),
    0 < (C.chart.symm t).2 → C.configuration t ∈ A.multiple 2 ∧
      (C.configuration t).1 = t.1 ∧
      (∀ i, A.height t.1 ((C.configuration t).2 i) = t.2) := by
  have ht : (s, A.height s p) ∈ C.chart.target := C.at_center ▸ C.chart.map_source C.zero_mem
  have hc := C.chart.continuousAt_symm ht
  have hs : ContinuousAt C.signedCoordinate (s, A.height s p) :=
    hc.fst.prodMk (Real.continuous_sqrt.continuousAt.comp hc.snd)
  have h0 : C.signedCoordinate (s, A.height s p) = 0 := by simp [signedCoordinate]
  have hs' : Tendsto C.signedCoordinate (𝓝 (s, A.height s p)) (𝓝 0) := h0 ▸ hs.tendsto
  filter_upwards [C.chart.open_target.eventually_mem ht, hs'.eventually b.realizes,
    hs'.eventually b.boundary] with t htarget hread hboundary hpositive
  have hr : ((C.signedCoordinate t).1, (C.signedCoordinate t).2 ^ 2) = C.chart.symm t :=
    Prod.ext rfl (Real.sq_sqrt hpositive.le)
  have heq : b.reduced.times (C.chart.symm t) = t :=
    C.reads ▸ C.chart.right_inv htarget
  have hproj := A.projection_eq_of_mem_closure_multiple
    (b.signed.chart (C.signedCoordinate t)).property
  have htime : (C.configuration t).1 = t.1 :=
    hread.1.trans ((congrArg b.reduced.time hr).trans (congrArg Prod.fst heq))
  have hh : A.height (C.configuration t).1 ((C.configuration t).2 0) = t.2 :=
    hread.2.trans ((congrArg b.reduced.height hr).trans (congrArg Prod.snd heq))
  have hn : (C.configuration t).2 0 ≠ (C.configuration t).2 1 :=
    fun h => (Real.sqrt_pos.2 hpositive).ne' (hboundary.mp h)
  refine ⟨⟨?_, ?_⟩, htime, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [configuration]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp_all [configuration]
  · rw [← htime]
    intro i
    fin_cases i
    · exact hh
    · exact (congrArg (fun x : FlagProjectionSpace => x.2.2) hproj).symm.trans hh

include C in
/-- In a small signed chart the reduced readings identify exactly a point
and its reflection across the branch, including the branch point itself
(F l.587–601, S8 §3). -/
theorem eventually_reads_unique :
    ∃ U ∈ 𝓝 (0 : FlagSourcePlane), ∀ z ∈ U, ∀ w ∈ U,
      (b.signed.time z, b.signed.height A 0 z) = (b.signed.time w, b.signed.height A 0 w) ↔
        w = z ∨ w = (z.1, -z.2) := by
  let f (z : FlagSourcePlane) := (z.1, z.2 ^ 2)
  have hf : Tendsto f (𝓝 0) (𝓝 0) := by
    have hcont : Continuous f := by fun_prop
    simpa [f, Prod.mk_zero_zero] using (hcont.continuousAt (x := (0 : FlagSourcePlane))).tendsto
  let U : Set FlagSourcePlane := {z | f z ∈ C.chart.source ∧
    b.signed.time z = b.reduced.time (f z) ∧
    b.signed.height A 0 z = b.reduced.height (f z)}
  refine ⟨U, (hf.eventually (C.chart.open_source.eventually_mem C.zero_mem)).and b.realizes,
    fun z hz w hw => ?_⟩
  have hr {v : FlagSourcePlane} (hv : v ∈ U) :
      (b.signed.time v, b.signed.height A 0 v) = C.chart (f v) :=
    C.reads.symm ▸ Prod.ext hv.2.1 hv.2.2
  rw [hr hz, hr hw, C.chart.injOn.eq_iff hz.1 hw.1]
  grind [Prod.ext_iff, sq_eq_sq_iff_eq_or_eq_neg]

end CrossingChart

end FlagBranchChart

end ExoticS4.Movie
