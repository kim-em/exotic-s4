module

public import ExoticS4.Lib.Movie.MM8MixedMorseCoordinates
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The independent Whitney minor of a mixed branch

At a candidate MM8, the zero set of the divided equation and the actual
divided equation can have different first-order data. F l.587–601,
S3-01d. All coordinates below are physical, with projected coordinates
(t + v², Y, t), depth v and separate plane of first coordinate zero.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.MM8WhitneyMinor

open Filter Set
open scoped ContDiff Topology

/-- Differentiate the actual zero equation along a physical half-ray.
No agreement of extensions on negative squared separation is needed. -/
private theorem ray_identity {B : (ℝ × ℝ) × ℝ → ℝ} {H : ℝ × ℝ → ℝ}
    (hB : DifferentiableAt ℝ B 0) (hH : DifferentiableAt ℝ H 0) (h0 : H 0 = 0)
    (v : ℝ × ℝ)
    (hroot : (fun r : ℝ => B (r • v, H (r • v))) =ᶠ[𝓝[≥] 0] fun _ => 0) :
    fderiv ℝ B 0 (v, 0) + fderiv ℝ H 0 v * fderiv ℝ B 0 (0, 1) = 0 := by
  have hline : HasDerivAt (fun r : ℝ => r • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hheight := hH.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (zero_smul ℝ v).symm
  have hchain := hB.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline.prodMk hheight)
    (by simp [h0, Prod.mk_zero_zero])
  have hconst := (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr_of_eventuallyEq_of_mem
    hroot self_mem_Ici
  have h := (uniqueDiffWithinAt_Ici 0).eq_deriv _ hchain.hasDerivWithinAt hconst
  have he : fderiv ℝ B 0 ((v, 0) + fderiv ℝ H 0 v • (0, 1)) = 0 := by
    simpa [Prod.mk_zero_zero] using h
  simpa only [map_add, map_smul, smul_eq_mul] using he

/-- On a solved internal double the extra Whitney minor converts its three
geometric slopes into the three raw minor tests of the MM8 height-chart IFT.
The inward root equation is used only at nonnegative separation (F l.599–601). -/
theorem raw_minors_of_solved_double {B : (ℝ × ℝ) × ℝ → ℝ} {H : ℝ × ℝ → ℝ} {e : ℝ}
    (hB : DifferentiableAt ℝ B 0) (hH : DifferentiableAt ℝ H 0) (h0 : H 0 = 0)
    (boundary : (fun s : ℝ => B ((s, 0), H (s, 0))) =ᶠ[𝓝 0] fun _ => 0)
    (inward : (fun ξ : ℝ => B ((0, ξ), H (0, ξ))) =ᶠ[𝓝[≥] 0] fun _ => 0)
    (hWhitney : fderiv ℝ B 0 (0, 1) ≠ 0) (hs : fderiv ℝ H 0 (1, 0) ≠ 0)
    (hx : fderiv ℝ H 0 (0, 1) ≠ 0) (hi : fderiv ℝ H 0 (0, 1) + e ≠ 0) :
    fderiv ℝ B 0 ((1, 0), 0) ≠ 0 ∧ fderiv ℝ B 0 ((0, 1), 0) ≠ 0 ∧
    fderiv ℝ B 0 ((0, 1), 0) ≠ e * fderiv ℝ B 0 (0, 1) :=
  have s := ray_identity hB hH h0 (1, 0) (by simpa using boundary.filter_mono nhdsWithin_le_nhds)
  have x := ray_identity hB hH h0 (0, 1) (by simpa using inward)
  ⟨fun h => mul_ne_zero hs hWhitney (by simpa only [h, zero_add] using s),
    fun h => mul_ne_zero hx hWhitney (by simpa only [h, zero_add] using x),
    fun h => mul_ne_zero hi hWhitney (by rw [add_mul]; linarith only [h, x])⟩

/-- Divided lateral equation with arguments ((outer time, squared separation), height).
The coefficient δ controls the independent Whitney height minor. -/
def oddEquation (δ : ℝ) (z : (ℝ × ℝ) × ℝ) : ℝ :=
  let d := z.2 - z.1.1 - z.1.2
  d * (d ^ 2 + z.1.1 ^ 2 + z.1.2 ^ 2 + δ)

/-- Lateral coordinate on the actual branch at signed depth v. -/
def lateral (δ s t v : ℝ) : ℝ := v * oddEquation δ ((s, v ^ 2), t)

/-- Exact physical secant including the signed separation factor. -/
theorem lateral_secant (δ s t v : ℝ) :
    lateral δ s t v - lateral δ s t (-v) = 2 * v * oddEquation δ ((s, v ^ 2), t) := by
  simp [lateral, two_mul, add_mul]

/-- The solved internal double and the R1 boundary are independent of δ,
including at δ = 0. The mixed triple then solves s + 2ξ = 0. -/
theorem oddEquation_zero_iff {δ : ℝ} (hδ : 0 ≤ δ) (s ξ t : ℝ) :
    oddEquation δ ((s, ξ), t) = 0 ↔ t = s + ξ := by
  exact ⟨fun h => by
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · by_contra hn
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (show t - s ≠ ξ by grind)),
        sq_nonneg s, sq_nonneg ξ],
    fun h => by simp [oddEquation, h]⟩

/-- All three raw odd-equation derivatives are read before taking its zero
set. For positive δ the boundary, inward and Whitney tests all pass (e = 1).
At δ = 0 the solved double and all three event heights are identical to those
for positive δ, while the entire raw differential vanishes. -/
theorem oddEquation_derivative (δ : ℝ) (w : (ℝ × ℝ) × ℝ) :
    fderiv ℝ (oddEquation δ) 0 w = δ * (w.2 - w.1.1 - w.1.2) := by
  let base := ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ
  let d := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ -
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp base - (ContinuousLinearMap.snd ℝ ℝ ℝ).comp base
  let g (z : (ℝ × ℝ) × ℝ) := d z ^ 2 + z.1.1 ^ 2 + z.1.2 ^ 2 + δ
  have hg : DifferentiableAt ℝ g 0 := by dsimp [g]; fun_prop
  exact (DFunLike.congr_fun (d.hasFDerivAt.mul hg.hasFDerivAt).fderiv w).trans
    (by simp [d, base, g])

end ExoticS4.Movie.MM8WhitneyMinor
