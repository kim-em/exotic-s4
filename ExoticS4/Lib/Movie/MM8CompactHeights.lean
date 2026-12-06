module

public import ExoticS4.Lib.Movie.MM8HeightExclusion
import TauCeti.Analysis.Calculus.Hadamard.Basic

/-!
# Uniform MM8 height gaps on compact families of centered charts

F l.578–601, S3-01b. The two secants of the reduced incidence have smooth
extensions at every center. Compactness gives one time and separation window
and one positive gap constant, even when the central movie varies.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.MM8HeightChart

open Set Filter TauCeti
open scoped Topology ContDiff

private theorem compact_lower {P : Type*} [TopologicalSpace P] {K : Set P}
    (hK : IsCompact K) (f : P × (ℝ × ℝ) → ℝ)
    (hc : ∀ p ∈ K, ContinuousAt f (p, 0)) (hp : ∀ p ∈ K, 0 < f (p, 0)) :
    ∃ k > 0, ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ∀ p ∈ K, k ≤ f (p, z) :=
  open Classical in
  if hn : K.Nonempty then
    have hf : ContinuousOn (fun p => f (p, 0)) K := fun p h =>
      ((hc p h).comp (f := fun x : P => (x, (0 : ℝ × ℝ)))
        (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
    let ⟨p, hpk, hmin⟩ := hK.exists_isMinOn hn hf
    let k := f (p, 0) / 2
    have hk : 0 < k := half_pos (hp p hpk)
    have hsmall (x : P) (hx : x ∈ K) : k < f (x, 0) :=
      (half_lt_self (hp p hpk)).trans_le (hmin hx)
    have ht := hK.mem_nhdsSet_prod_of_forall (l := 𝓝 (0 : ℝ × ℝ)) (s := {w | k < f w}) fun x hx =>
      by rw [← nhds_prod_eq]; exact (hc x hx).eventually_const_lt (hsmall x hx)
    let ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp ht
    ⟨k, hk, Filter.mem_of_superset hV fun z hz x hx => (hUV ⟨subset_of_mem_nhdsSet hU hx, hz⟩).le⟩
  else ⟨1, zero_lt_one, .of_forall fun _ p h => (hn ⟨p, h⟩).elim⟩

/-- On a compact parameter set of centers, one positive linear lower bound
and one neighborhood of (elapsed time, squared separation) work for every
center. The jointly smooth reduced incidence is a representative on a buffered
chart, with fixed quadratic sign. The R1/R2 bound applies on both time sides.
F l.578–601, S3-01b. -/
theorem compact_linear_gap {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} (hK : IsCompact K) {I : P × (ℝ × ℝ) → ℝ} (hI : ContDiff ℝ ∞ I)
    {e : ℝ} (he : e ≠ 0) (center : ∀ p ∈ K, I (p, 0, 0) = 0)
    (boundary : ∀ p ∈ K, fderiv ℝ I (p, 0, 0) (0, 1, 0) ≠ 0)
    (inward : ∀ p ∈ K, fderiv ℝ I (p, 0, 0) (0, 0, 1) ≠ 0)
    (branch : ∀ p ∈ K, fderiv ℝ I (p, 0, 0) (0, 0, 1) ≠ e) :
    ∃ k > 0, ∀ᶠ z : ℝ × ℝ in 𝓝 0, ∀ p ∈ K,
      k * |z.1| ≤ |I (p, z.1, 0)| ∧ (I (p, z) = 0 →
        k * |z.1| ≤ |-e * z.2| ∧ k * |z.1| ≤ |-e * z.2 - I (p, z.1, 0)|) :=
  let B (w : P × (ℝ × ℝ)) := hadamardFactor I (w.1, 0, 0) (w.1, w.2.1, 0) (0, 1, 0)
  let J (w : P × (ℝ × ℝ)) := hadamardFactor I (w.1, w.2.1, 0) w (0, 0, 1)
  let R (w : P × (ℝ × ℝ)) := e * B w / J w
  let f (w : P × (ℝ × ℝ)) := min |B w| (min |J w| (min |R w| |R w - B w|))
  have havg := (hI.contDiff_hadamardFactor_uncurry I).continuous
  have hB : Continuous B :=
    (havg.comp (show Continuous (fun w : P × (ℝ × ℝ) => ((w.1, 0, 0), (w.1, w.2.1, 0))) by
      fun_prop)).clm_apply continuous_const
  have hJ : Continuous J :=
    (havg.comp (show Continuous (fun w : P × (ℝ × ℝ) => ((w.1, w.2.1, 0), w)) by
      fun_prop)).clm_apply continuous_const
  have hb (p) (hp : p ∈ K) : B (p, 0) ≠ 0 := by simpa [B] using boundary p hp
  have hj (p) (hp : p ∈ K) : J (p, 0) ≠ 0 := by simpa [J, Prod.mk_zero_zero] using inward p hp
  have hm (p) (hp : p ∈ K) : J (p, 0) ≠ e := by simpa [J, Prod.mk_zero_zero] using branch p hp
  have hc (p) (hp : p ∈ K) : ContinuousAt f (p, 0) :=
    have hR : ContinuousAt R (p, 0) := (hB.continuousAt.const_mul e).div hJ.continuousAt (hj p hp)
    hB.continuousAt.abs.min (hJ.continuousAt.abs.min (hR.abs.min (hR.sub hB.continuousAt).abs))
  have positive (p) (hp : p ∈ K) : 0 < f (p, 0) :=
    have hr : R (p, 0) ≠ 0 := div_ne_zero (mul_ne_zero he (hb p hp)) (hj p hp)
    have hd : R (p, 0) ≠ B (p, 0) := fun h =>
      hm p hp (mul_left_cancel₀ (hb p hp) (by
        linarith only [(div_eq_iff (hj p hp)).mp h, mul_comm e (B (p, 0))])).symm
    lt_min (abs_pos.mpr (hb p hp)) (lt_min (abs_pos.mpr (hj p hp))
      (lt_min (abs_pos.mpr hr) (abs_pos.mpr (sub_ne_zero.mpr hd))))
  let ⟨k, hk, hsmall⟩ := compact_lower hK f hc positive
  ⟨k, hk, hsmall.mono fun z hz p hp =>
    let w := (p, z)
    have bounds := le_min_iff.mp (hz p hp)
    have rest := le_min_iff.mp bounds.2
    have hJn : J w ≠ 0 := abs_pos.mp (hk.trans_le rest.1)
    have hBdir : (p, z.1, (0 : ℝ)) - (p, 0, 0) = z.1 • ((0, 1, 0) : P × ℝ × ℝ) := by
      simp
    have hJdir : w - (p, z.1, (0 : ℝ)) = z.2 • ((0, 0, 1) : P × ℝ × ℝ) := by
      simp [w, Prod.ext_iff]
    have h1 : I (p, z.1, 0) = z.1 * B w := by
      simpa only [center p hp, sub_zero, hBdir, map_smul, smul_eq_mul] using
        ContDiff.sub_eq_hadamardFactor_apply I (hI.of_le (by simp)) (p, 0, 0) (p, z.1, 0)
    have hdiff : I w - I (p, z.1, 0) = z.2 * J w := by
      simpa only [hJdir, map_smul, smul_eq_mul] using
        ContDiff.sub_eq_hadamardFactor_apply I (hI.of_le (by simp)) (p, z.1, 0) w
    have bound {a : ℝ} (ha : k ≤ |a|) : k * |z.1| ≤ |z.1 * a| := by
      simpa [abs_mul, mul_comm] using mul_le_mul_of_nonneg_right ha (abs_nonneg z.1)
    ⟨h1 ▸ bound bounds.1, fun hroot =>
      have hr3 : -e * z.2 = z.1 * R w := by
        have hzero : -(z.2 * J w) = z.1 * B w := by
          linarith only [hdiff, h1, (show I w = 0 from hroot)]
        calc
          _ = e * (-(z.2 * J w)) / J w := by field_simp
          _ = _ := by rw [hzero]; dsimp only [R]; ring
      have h31 : -e * z.2 - I (p, z.1, 0) = z.1 * (R w - B w) := by rw [hr3, h1, mul_sub]
      ⟨hr3 ▸ bound (le_min_iff.mp rest.2).1, h31 ▸ bound (le_min_iff.mp rest.2).2⟩⟩⟩

end ExoticS4.Movie.MM8HeightChart
