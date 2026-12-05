/-
Twist diffeomorphisms of the plane.
-/
module

public import Mathlib

/-!
# Twist diffeomorphisms of the plane

The monodromies of the bundle of paper X, Section 2.1 (X l.467-475) are the positive half-twist
`σ₁` of the holes `p, q` and the positive full twist `σ₂²` of the holes `q, y`. Both are of the
form

`twist c θ ρ z = c + (z - c) * exp (i θ ρ(|z - c|²))`,

a rotation about `c` by the angle `θ ρ`, where the profile `ρ` is `1` near `c` and `0` far from
it: the rigid rotation by `θ` on an inner disc, the identity outside an outer disc, and a shear
of the annulus between them. Since the map preserves `|z - c|`, its inverse is the twist by
`-θ` (`twist_neg_twist`), with no analysis.

## Main declarations

* `ExoticS4.KnotBar.twist`: the twist map.
* `ExoticS4.KnotBar.twist_neg_twist`: the twist by `-θ` is inverse to the twist by `θ`.
* `ExoticS4.KnotBar.contDiff_twist`: twists with smooth profile are smooth.
* `ExoticS4.KnotBar.profile r₀ r₁`: the profile equal to `1` on `[0, r₀]` and `0` on `[r₁, ∞)`
  (as a function of the squared radius), with `twist_of_le` (rigid rotation inside) and
  `twist_of_ge` (identity outside).
-/

@[expose] public section

open scoped ContDiff

namespace ExoticS4.KnotBar

/-- The rotation about `c` by the angle `θ ρ(|z - c|²)`. -/
noncomputable def twist (c : ℂ) (θ : ℝ) (ρ : ℝ → ℝ) (z : ℂ) : ℂ :=
  c + (z - c) * Complex.exp ((θ * ρ (Complex.normSq (z - c)) : ℝ) * Complex.I)

theorem twist_sub (c : ℂ) (θ : ℝ) (ρ : ℝ → ℝ) (z : ℂ) :
    twist c θ ρ z - c =
      (z - c) * Complex.exp ((θ * ρ (Complex.normSq (z - c)) : ℝ) * Complex.I) := by
  simp [twist]

/-- A twist preserves the distance to its centre. -/
theorem normSq_twist_sub (c : ℂ) (θ : ℝ) (ρ : ℝ → ℝ) (z : ℂ) :
    Complex.normSq (twist c θ ρ z - c) = Complex.normSq (z - c) := by
  rw [twist_sub, map_mul, Complex.normSq_eq_norm_sq (Complex.exp _),
    Complex.norm_exp_ofReal_mul_I]
  simp

/-- The twist by `-θ` undoes the twist by `θ`. -/
theorem twist_neg_twist (c : ℂ) (θ : ℝ) (ρ : ℝ → ℝ) (z : ℂ) :
    twist c (-θ) ρ (twist c θ ρ z) = z := by
  have h := normSq_twist_sub c θ ρ z
  rw [twist, h, twist_sub, mul_assoc, ← Complex.exp_add]
  have : ((θ * ρ (Complex.normSq (z - c)) : ℝ) : ℂ) * Complex.I +
      ((-θ * ρ (Complex.normSq (z - c)) : ℝ) : ℂ) * Complex.I = 0 := by
    push_cast
    ring
  rw [this, Complex.exp_zero]
  ring

theorem twist_twist_neg (c : ℂ) (θ : ℝ) (ρ : ℝ → ℝ) (z : ℂ) :
    twist c θ ρ (twist c (-θ) ρ z) = z := by
  simpa using twist_neg_twist c (-θ) ρ z

theorem twist_injective (c : ℂ) (θ : ℝ) (ρ : ℝ → ℝ) : Function.Injective (twist c θ ρ) :=
  Function.LeftInverse.injective (twist_neg_twist c θ ρ)

theorem contDiff_twist (c : ℂ) (θ : ℝ) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (twist c θ ρ) := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ ↦ Complex.normSq (z - c) := by
    have : (fun z : ℂ ↦ Complex.normSq (z - c)) =
        fun z ↦ (Complex.reCLM (z - c)) ^ 2 + (Complex.imCLM (z - c)) ^ 2 := by
      ext z
      simp [Complex.normSq_apply, sq]
    rw [this]
    fun_prop
  have h2 : ContDiff ℝ ∞ fun z : ℂ ↦ (Complex.ofRealCLM (θ * ρ (Complex.normSq (z - c)))) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (hρ.comp h1))
  have h3 : ContDiff ℝ ∞ fun z : ℂ ↦
      Complex.exp ((θ * ρ (Complex.normSq (z - c)) : ℝ) * Complex.I) :=
    (Complex.contDiff_exp (𝕜 := ℝ) (n := ∞)).comp (h2.mul contDiff_const)
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul h3)

/-- The profile equal to `1` for squared radius at most `r₀²` and `0` for squared radius at
least `r₁²`. -/
noncomputable def profile (r₀ r₁ : ℝ) (s : ℝ) : ℝ :=
  Real.smoothTransition ((r₁ ^ 2 - s) / (r₁ ^ 2 - r₀ ^ 2))

theorem contDiff_profile (r₀ r₁ : ℝ) : ContDiff ℝ ∞ (profile r₀ r₁) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

theorem profile_of_le {r₀ r₁ s : ℝ} (h : r₀ ^ 2 < r₁ ^ 2) (hs : s ≤ r₀ ^ 2) :
    profile r₀ r₁ s = 1 :=
  Real.smoothTransition.one_of_one_le <| by
    rw [one_le_div (sub_pos.2 h)]
    linarith

theorem profile_of_ge {r₀ r₁ s : ℝ} (h : r₀ ^ 2 < r₁ ^ 2) (hs : r₁ ^ 2 ≤ s) :
    profile r₀ r₁ s = 0 :=
  Real.smoothTransition.zero_of_nonpos <|
    div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 h).le

/-- Inside the inner disc a twist is the rigid rotation by `θ`. -/
theorem twist_of_le (c : ℂ) (θ : ℝ) {r₀ r₁ : ℝ} (h : r₀ ^ 2 < r₁ ^ 2) {z : ℂ}
    (hz : Complex.normSq (z - c) ≤ r₀ ^ 2) :
    twist c θ (profile r₀ r₁) z = c + (z - c) * Complex.exp (θ * Complex.I) := by
  simp [twist, profile_of_le h hz]

/-- Outside the outer disc a twist is the identity. -/
theorem twist_of_ge (c : ℂ) (θ : ℝ) {r₀ r₁ : ℝ} (h : r₀ ^ 2 < r₁ ^ 2) {z : ℂ}
    (hz : r₁ ^ 2 ≤ Complex.normSq (z - c)) : twist c θ (profile r₀ r₁) z = z := by
  simp [twist, profile_of_ge h hz]

end ExoticS4.KnotBar
