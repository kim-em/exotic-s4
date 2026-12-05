/-
Finite time subdivision for supported fragmentation (F l.587-601).
-/
module

public import ExoticS4.Lib.Movie.Fragmentation
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Reparam
public import Mathlib.Topology.UniformSpace.Compact

/-!
# Time increments of an actual ambient isotopy

Subinterval motions are smooth diffeotopies, not just endpoint maps. Their
endpoints telescope exactly and preserve every point fixed by the original motion.
This is the time subdivision part of GM.6a; spatial fragmentation is separate.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set Filter Metric unitInterval
open scoped Manifold ContDiff Topology Uniformity

variable {X : ClosedSmooth4}

/-- The affine time map from the unit interval to the interval from `a` to `b`. -/
def intervalTime (a b : I) : C^∞⟮𝓡∂ 1, I; 𝓡∂ 1, I⟯ :=
  ⟨Set.Icc.convexComb a b,
    contMDiff_const.convexComb contMDiff_const contMDiff_id⟩

@[simp] theorem intervalTime_zero (a b : I) : intervalTime a b 0 = a := by
  simp [intervalTime]

@[simp] theorem intervalTime_one (a b : I) : intervalTime a b 1 = b := by
  simp [intervalTime]

/-- The increment `φ_{(1-t)a+tb} ∘ φ_a⁻¹`, starting at the identity. -/
def timeIncrement (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) (a b : I) :
    TauCeti.Diffeotopy (𝓡 4) ∞ X :=
  Φ.reparam (intervalTime a b)

/-- The endpoint is the required successive-time quotient. -/
theorem timeIncrement_final (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) (a b : I) :
    (timeIncrement Φ a b).final = (Φ.timeSlice a).symm.trans (Φ.timeSlice b) := by
  simpa [timeIncrement] using Φ.final_reparam (intervalTime a b)

/-- Time subdivision preserves the protected exterior pointwise for all times. -/
theorem timeIncrement_fix (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) (a b : I)
    {x : X} (hx : ∀ t, Φ (t, x) = x) (t : I) : timeIncrement Φ a b (t, x) = x := by
  simpa only [timeIncrement, TauCeti.Diffeotopy.reparam_apply, intervalTime_zero,
    Φ.symm_apply_eq_self_iff.mpr (hx a)] using hx (intervalTime a b t)

/-- Ordered product of the first `n` successive-time increments. -/
def timeComposite (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) (τ : ℕ → I) :
    ℕ → TauCeti.Diffeotopy (𝓡 4) ∞ X
  | 0 => TauCeti.Diffeotopy.refl (𝓡 4) ∞ X
  | n + 1 => (timeComposite Φ τ n).trans (timeIncrement Φ (τ n) (τ (n + 1)))

/-- The product telescopes without commuting any of the time slices. -/
theorem timeComposite_final (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X)
    (τ : ℕ → I) (hτ : τ 0 = 0) (n : ℕ) :
    (timeComposite Φ τ n).final = Φ.timeSlice (τ n) := by
  induction n with
  | zero => simp [timeComposite, hτ]
  | succ n ih =>
    simp [timeComposite, TauCeti.Diffeotopy.final_trans, timeIncrement_final, ih,
      ← Diffeomorph.trans_assoc]

/-- Any open condition on pairs of times which holds on the diagonal holds
uniformly throughout every step of a finite monotone time subdivision.
The last time is exactly one, including for the constant motion. -/
theorem exists_time_subdivision {R : Set (I × I)} (hR : IsOpen R)
    (hdiag : ∀ t, (t, t) ∈ R) :
    ∃ (N : ℕ) (τ : ℕ → I), 0 < N ∧ τ 0 = 0 ∧ Monotone τ ∧ τ N = 1 ∧
      ∀ n, ∀ s ∈ Icc (τ n) (τ (n + 1)), (τ n, s) ∈ R := by
  have hU : R ∈ 𝓤 I := nhdsSet_diagonal_eq_uniformity (α := I) ▸
    hR.mem_nhdsSet.mpr (fun ⟨a, b⟩ hp => by simpa only [← (show a = b from hp)] using hdiag a)
  obtain ⟨δ, hδ, hδR⟩ := Metric.mem_uniformity_dist.mp hU
  obtain ⟨N, hN⟩ := Set.Icc.addNSMul_eq_right zero_le_one (half_pos hδ)
  refine ⟨N + 1, Set.Icc.addNSMul zero_le_one (δ / 2), Nat.succ_pos _,
    Subtype.ext (Set.Icc.addNSMul_zero _), Set.Icc.monotone_addNSMul _ (half_pos hδ).le,
    Subtype.ext (hN _ (Nat.le_succ _)), fun n s hs => hδR ?_⟩
  simpa only [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using
    (Set.Icc.abs_sub_addNSMul_le zero_le_one (half_pos hδ).le n hs).trans_lt
      (half_lt_self hδ)

/-- Compact spatial control is uniform in the selected time subdivision. The
condition can combine several strict bounds, provided their joint locus is open. -/
theorem exists_time_subdivision_uniform {Y : Type*} [TopologicalSpace Y]
    {K : Set Y} (hK : IsCompact K) {P : (I × I) × Y → Prop}
    (hP : IsOpen {q | P q}) (hdiag : ∀ t, ∀ y ∈ K, P ((t, t), y)) :
    ∃ (N : ℕ) (τ : ℕ → I), 0 < N ∧ τ 0 = 0 ∧ Monotone τ ∧ τ N = 1 ∧
      ∀ n, ∀ s ∈ Icc (τ n) (τ (n + 1)), ∀ y ∈ K, P ((τ n, s), y) := by
  have hopen : IsOpen {p : I × I | ∀ y ∈ K, P (p, y)} := by
    exact isOpen_iff_mem_nhds.mpr fun p hp =>
      hK.eventually_forall_of_forall_eventually fun y hy => hP.mem_nhds (hp y hy)
  exact exists_time_subdivision hopen hdiag

/-- The jointly continuous successive-time quotient of the actual ambient motion. -/
theorem continuous_time_quotient (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) :
    Continuous (fun q : (I × I) × X => Φ (q.1.2, Φ.symm (q.1.1, q.2))) := by
  fun_prop

/-- Every whole increment is uniformly small on a compact set, for any prescribed
open neighbourhood of the diagonal in `X × X`. This is `C⁰` control; derivative
control in coordinate charts is a separate obligation. -/
theorem exists_time_subdivision_small (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X)
    {K : Set X} (hK : IsCompact K) {U : Set (X × X)} (hU : IsOpen U)
    (hdiag : ∀ x ∈ K, (x, x) ∈ U) :
    ∃ (N : ℕ) (τ : ℕ → I), 0 < N ∧ τ 0 = 0 ∧ Monotone τ ∧ τ N = 1 ∧
      (timeComposite Φ τ N).final = Φ.final ∧
      ∀ n, ∀ t, ∀ x ∈ K, (timeIncrement Φ (τ n) (τ (n + 1)) (t, x), x) ∈ U := by
  obtain ⟨N, τ, hN, hzero, hmono, hone, hsmall⟩ := exists_time_subdivision_uniform hK
    (hU.preimage ((continuous_time_quotient Φ).prodMk continuous_snd))
    (fun t x hx => by simpa only [mem_preimage, Φ.apply_symm_apply_mk] using hdiag x hx)
  refine ⟨N, τ, hN, hzero, hmono, hone,
    (timeComposite_final Φ τ hzero N).trans
      ((congrArg Φ.timeSlice hone).trans Φ.final_def.symm), ?_⟩
  intro n t x hx
  simpa only [timeIncrement, TauCeti.Diffeotopy.reparam_apply, intervalTime_zero] using
    hsmall n (intervalTime (τ n) (τ (n + 1)) t)
    ⟨Set.Icc.le_convexComb (hmono (Nat.le_succ n)) t,
      Set.Icc.convexComb_le (hmono (Nat.le_succ n)) t⟩ x hx

end ExoticS4.Movie
