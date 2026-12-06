/-
Geometric reconstruction of the zero-margin page row (risk spike S4 / R04),
X Section 11.5, lines 7201–7468, Figures 7–8.
-/
module

public import ExoticS4.Paper.PageEstimate.Framing
public import TauCeti.Topology.Circle.Degree
public import TauCeti.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Geometric normal-bundle winding for the zero-margin page row

In `ExoticS4.PageCalculation.Framing`, the Section 11.5 shift table is computed from
hand-transcribed half-turn lists (`closureTrace`). The third row `(L_I, middle hoop, U_H)`
has zero margin: `+1 (cone) + (-1) (curl) + (-1) (L_I) + 1 (middle hoop) + 0 (U_H) = 0`.

This module reconstructs every entry of that row from explicit 3D curves and framed
normal transport in the oriented node collar `(X_f, Y_f, S_f)` (X l.7201–7204):

1. For any unit tangent `T` and transverse reference vector `R`, `(E₁, E₂)` with
   `E₁ = normalize (R - ⟨R, T⟩ T)` and `E₂ = normalize (T × R)` is a positively
   oriented orthonormal frame of `T⊥` (`det3 T E₁ E₂ > 0`). On horizontal normals
   `V = (V_x, V_y, 0)` relative to `X_f = (1, 0, 0)`, the oriented normal coordinates
   equal `V_x + i V_y` on ascent (`T = +S_f`) and `V_x - i V_y` on descent (`T = -S_f`),
   confirming the normal-plane orientation reversal of X l.7329–7330.
2. Parametrizing the 3D closures for any chord-tilt angle `β ∈ (0, π / 2]`—covering both
   the exact unbent Figure 7 chords `β₀ = arctan (1 / 2)` (`(1, ∓1/2)`) and the paper's
   bent limit `β = π / 2` (`∓Y_f`), as well as both loop orientations `η ∈ {+1, -1}`—we
   compute the topological winding `Circle.degree` in the oriented normal bundle:
   * `degree_middleHoop = -1` (one negative twist relative to `X_f`, `Δδ = +1`),
   * `degree_lowerI = 1` (one positive twist relative to `X_f`, `Δδ = -1`),
   * `degree_lowerH = 0` (`Δδ = 0`),
   * `degree_upperH = 0` relative to the regular fiber `X'_f = (k, 1, 0)` for every `k > 0`
     (covering both `W_C` at `k = 1` and `W_B` at `k = 2`, including the `ε`-perturbed chord).
3. On the `Q` side of `U_H`, we prove both the `W_C` double-point reconnection dichotomy
   (the paper's `1 - Δ` arc gives filling slope `(3, 1)` of bound `0`, whereas the opposite
   `-Δ` arc gives slope `(1, 1) = Z`, whose Lemma 11.5 bound is `-1`) and the `W_B`
   multiplicity-two parity lemma (any loop projecting once around the cone point has odd
   longitudinal class in the exceptional tube, regardless of regular-fiber winding).
-/

@[expose] public noncomputable section

namespace ExoticS4.Spikes.S4

open Real unitInterval ExoticS4.PageCalculation

/-! ### Radial normalization into `Circle` -/

/-- Radial projection of a continuous nowhere-zero complex map into `Circle`. -/
def circleNormalize {Y : Type*} [TopologicalSpace Y] (f : Y → ℂ) (hf : Continuous f)
    (hne : ∀ y, f y ≠ 0) : C(Y, Circle) :=
  TauCeti.normalizeToSphere f hf hne

/-- Coercion to `ℂ` of `circleNormalize` is `NormedSpace.normalize (f y)`. -/
@[simp] theorem coe_circleNormalize {Y : Type*} [TopologicalSpace Y] (f : Y → ℂ)
    (hf : Continuous f) (hne : ∀ y, f y ≠ 0) (y : Y) :
    ((circleNormalize f hf hne y : Circle) : ℂ) = NormedSpace.normalize (f y) := by
  change ((TauCeti.normalizeToSphere f hf hne y : Metric.sphere (0 : ℂ) 1) : ℂ) = _
  exact TauCeti.coe_normalizeToSphere_apply f hf hne y

/-- Real part of `Circle.exp θ` is `Real.cos θ`. -/
theorem re_coe_circleExp (θ : ℝ) : (Circle.exp θ : ℂ).re = Real.cos θ := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- Imaginary part of `Circle.exp θ` is `Real.sin θ`. -/
theorem im_coe_circleExp (θ : ℝ) : (Circle.exp θ : ℂ).im = Real.sin θ := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-! ### Oriented 3D node-collar linear algebra -/

/-- Tangent vectors in the node chart `(x, y, s)` oriented by `(X_f, Y_f, S_f)`, X l.7201–7204. -/
abbrev Vec3 := ℝ × ℝ × ℝ

/-- Regular circle direction `+x` (`X_f`), X l.7202–7204. -/
def Xf : Vec3 := (1, 0, 0)

/-- Node puncture angular direction `+y` (`Y_f`), X l.7202–7204. -/
def Yf : Vec3 := (0, 1, 0)

/-- Collar normal direction `+s` (`S_f`) from `P` toward `Q`, X l.7203–7204. -/
def Sf : Vec3 := (0, 0, 1)

/-- Negation on `Vec3`. -/
def neg3 (u : Vec3) : Vec3 := (-u.1, -u.2.1, -u.2.2)

/-- Euclidean dot product on `Vec3`. -/
def dot3 (u v : Vec3) : ℝ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- Oriented cross product in the positively oriented chart `(X_f, Y_f, S_f)`. -/
def cross3 (u v : Vec3) : Vec3 :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

/-- Volume determinant `det (u, v, w)` in `(X_f, Y_f, S_f)`. -/
def det3 (u v w : Vec3) : ℝ := dot3 u (cross3 v w)

/-- Unnormalized projection `R - ⟨R, T⟩ T` of a reference vector `R` orthogonal to unit `T`. -/
def orthProj3 (R T : Vec3) : Vec3 :=
  (R.1 - dot3 R T * T.1, R.2.1 - dot3 R T * T.2.1, R.2.2 - dot3 R T * T.2.2)

/-- `(X_f, Y_f, S_f)` has unit positive determinant. -/
theorem det3_Xf_Yf_Sf : det3 Xf Yf Sf = 1 := by
  norm_num [det3, dot3, cross3, Xf, Yf, Sf]

/-- For a unit tangent `T`, `(orthProj3 R T, cross3 T R)` is an orthogonal equal-norm positively
oriented basis of `T⊥` whenever `cross3 T R ≠ 0`. -/
theorem oriented_normal_frame (R T : Vec3) (hT : dot3 T T = 1) :
    dot3 T (orthProj3 R T) = 0 ∧
      dot3 T (cross3 T R) = 0 ∧
      dot3 (orthProj3 R T) (cross3 T R) = 0 ∧
      dot3 (orthProj3 R T) (orthProj3 R T) = dot3 (cross3 T R) (cross3 T R) ∧
      det3 T (orthProj3 R T) (cross3 T R) = dot3 (cross3 T R) (cross3 T R) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h : dot3 T (orthProj3 R T) = dot3 R T * (1 - dot3 T T) := by
      simp only [dot3, orthProj3]; ring
    rw [h, hT]; ring
  · simp only [dot3, cross3]; ring
  · simp only [dot3, orthProj3, cross3]; ring
  · have h : dot3 (orthProj3 R T) (orthProj3 R T) - dot3 (cross3 T R) (cross3 T R) =
        ((dot3 R T) ^ 2 - dot3 R R) * (dot3 T T - 1) := by
      simp only [dot3, orthProj3, cross3]; ring
    linarith [show ((dot3 R T) ^ 2 - dot3 R R) * (dot3 T T - 1) = 0 by rw [hT]; ring]
  · simp only [det3, dot3, orthProj3, cross3]; ring

/-- Coordinates of a vector `V` in the positively oriented normal frame `(orthProj3 R T, T × R)`,
scaled by the common positive length `‖T × R‖`. -/
def normalCoords (R T V : Vec3) : ℂ :=
  (dot3 V (orthProj3 R T) : ℂ) + (dot3 V (cross3 T R) : ℂ) * Complex.I

/-- Real part of `normalCoords`. -/
@[simp] theorem re_normalCoords (R T V : Vec3) :
    (normalCoords R T V).re = dot3 V (orthProj3 R T) := by
  simp [normalCoords]

/-- Imaginary part of `normalCoords`. -/
@[simp] theorem im_normalCoords (R T V : Vec3) :
    (normalCoords R T V).im = dot3 V (cross3 T R) := by
  simp [normalCoords]

/-- Parseval identity in `T⊥`: `‖normalCoords R T V‖² = ‖T × V‖² ‖T × R‖²` for unit `T`.
Thus `normalCoords R T V` vanishes iff `V` or `R` becomes collinear with `T`. -/
theorem normSq_normalCoords (R T V : Vec3) (hT : dot3 T T = 1) :
    (normalCoords R T V).re ^ 2 + (normalCoords R T V).im ^ 2 =
      dot3 (cross3 T V) (cross3 T V) * dot3 (cross3 T R) (cross3 T R) := by
  have hpoly :
      (dot3 V R * dot3 T T - dot3 V T * dot3 R T) ^ 2 +
        dot3 T T * (dot3 V (cross3 T R)) ^ 2 =
      dot3 (cross3 T V) (cross3 T V) * dot3 (cross3 T R) (cross3 T R) := by
    simp only [dot3, cross3]; ring
  have hre : dot3 V (orthProj3 R T) = dot3 V R - dot3 V T * dot3 R T := by
    simp only [dot3, orthProj3]; ring
  rw [re_normalCoords, im_normalCoords, hre]
  rw [hT, mul_one, one_mul] at hpoly
  exact hpoly

/-- On an ascending vertical segment (`T = +S_f`), the oriented normal plane relative to `X_f`
agrees with the `(x, y)`-plane (`orientation = +1`), X l.7329–7330. -/
@[simp] theorem normalCoords_Xf_ascent (vx vy : ℝ) :
    normalCoords Xf Sf (vx, vy, 0) = (vx : ℂ) + (vy : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [orthProj3, dot3, cross3, Xf, Sf]

/-- On a descending vertical segment (`T = -S_f`), the oriented normal plane relative to `X_f`
has the reverse orientation of the `(x, y)`-plane (`orientation = -1`), X l.7329–7330. -/
@[simp] theorem normalCoords_Xf_descent (vx vy : ℝ) :
    normalCoords Xf (neg3 Sf) (vx, vy, 0) = (vx : ℂ) - (vy : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [orthProj3, dot3, cross3, neg3, Xf, Sf]

/-- When `V` is already orthogonal to `T`, its first oriented normal coordinate is simply
`⟨V, R⟩`. -/
theorem normalCoords_of_perp (R T V : Vec3) (hVT : dot3 V T = 0) :
    normalCoords R T V = (dot3 V R : ℂ) + (dot3 V (cross3 T R) : ℂ) * Complex.I := by
  have hre : dot3 V (orthProj3 R T) = dot3 V R - dot3 V T * dot3 R T := by
    simp only [dot3, orthProj3]; ring
  apply Complex.ext <;> simp [hre, hVT]

/-- Along a cap in a vertical chord plane (`V = (vx, vy, 0) ⊥ T`), the oriented normal coordinates
relative to `X_f` reduce to `vx + i (vy * T_s)`. -/
theorem normalCoords_Xf_cap (T : Vec3) (vx vy : ℝ) (hVT : dot3 (vx, vy, 0) T = 0) :
    normalCoords Xf T (vx, vy, 0) = (vx : ℂ) + ((vy * T.2.2 : ℝ) : ℂ) * Complex.I := by
  rw [normalCoords_of_perp Xf T (vx, vy, 0) hVT]
  apply Complex.ext <;> simp [dot3, cross3, Xf]

/-! ### Figure 7 chords, positive quarter-turn normals, and cap paths -/

/-- Positive quarter turn in the `(x, y)`-plane, X l.7315–7316. -/
def quarterTurnXY (v : Vec3) : Vec3 := (-v.2.1, v.1, 0)

/-- Unit chord direction of `H` at tilt angle `β ∈ (0, π / 2]`: `(cos β, -sin β, 0)`.
At `β₀ = arctan (1 / 2)` this is the normalized displacement `(1, -1/2)` of Figure 7; at
`β = π / 2` it is the bent direction `-Y_f` of X l.7322–7323. -/
def chordDirH (β : ℝ) : Vec3 := (cos β, -sin β, 0)

/-- Unit chord direction of `I` at tilt angle `β ∈ (0, π / 2]`: `(cos β, sin β, 0)`.
At `β₀ = arctan (1 / 2)` this is the normalized displacement `(1, 1/2)` of Figure 7; at
`β = π / 2` it is the bent direction `+Y_f` of X l.7322–7323. -/
def chordDirI (β : ℝ) : Vec3 := (cos β, sin β, 0)

/-- Diagram normal `N_H = quarterTurnXY (chordDirH β) = (sin β, cos β, 0)`, X l.7315–7318. -/
def normalH (β : ℝ) : Vec3 := quarterTurnXY (chordDirH β)

/-- Diagram normal `N_I = quarterTurnXY (chordDirI β) = (-sin β, cos β, 0)`, X l.7315–7318. -/
def normalI (β : ℝ) : Vec3 := quarterTurnXY (chordDirI β)

/-- Unbent Figure 7 tilt angle `β₀ = arctan (1 / 2) ∈ (0, π / 2)`. -/
def unbentTilt : ℝ := arctan (1 / 2)

/-- `unbentTilt` lies strictly between `0` and `π / 2`. -/
theorem unbentTilt_mem_Ioc : 0 < unbentTilt ∧ unbentTilt ≤ π / 2 :=
  ⟨arctan_pos.mpr (by norm_num), (arctan_lt_pi_div_two _).le⟩

/-- At `unbentTilt`, `chordDirH` and `chordDirI` match the exact normalized displacements
`2 / √5 • (1, ∓1/2, 0)` of `Braid.displacement .H = (2, -1)` and `.I = (2, 1)`. -/
theorem chordDir_unbentTilt :
    chordDirH unbentTilt = (2 / √5, -1 / √5, 0) ∧
      chordDirI unbentTilt = (2 / √5, 1 / √5, 0) := by
  have h1 : (1 : ℝ) + (1 / 2) ^ 2 = 5 / 4 := by norm_num
  have hsqrt : √((1 : ℝ) + (1 / 2) ^ 2) = √5 / 2 := by
    rw [h1, sqrt_div (by norm_num), show √(4 : ℝ) = 2 by norm_num]
  have hcos : cos unbentTilt = 2 / √5 := by
    rw [unbentTilt, cos_arctan, hsqrt]; ring
  have hsin : sin unbentTilt = 1 / √5 := by
    rw [unbentTilt, sin_arctan, hsqrt]; ring
  refine ⟨?_, ?_⟩ <;> simp [chordDirH, chordDirI, hcos, hsin, neg_div]

/-- Unit tangent along a lower semicircular cap (`+S_f → η • v → -S_f`) in the `(v, s)`-plane. -/
def lowerCapTangent (v : Vec3) (η : ℝ) (t : ℝ) : Vec3 :=
  (η * sin (π * t) * v.1, η * sin (π * t) * v.2.1, cos (π * t))

/-- Unit tangent along an upper semicircular cap (`-S_f → η • v → +S_f`) in the `(v, s)`-plane. -/
def upperCapTangent (v : Vec3) (η : ℝ) (t : ℝ) : Vec3 :=
  (η * sin (π * t) * v.1, η * sin (π * t) * v.2.1, -cos (π * t))

/-- Every cap tangent is unit and orthogonal to `quarterTurnXY v` when `v = (vx, vy, 0)` is unit
and `η² = 1`. -/
theorem lowerCapTangent_unit_perp (vx vy η t : ℝ) (hv : vx ^ 2 + vy ^ 2 = 1) (hη : η ^ 2 = 1) :
    dot3 (lowerCapTangent (vx, vy, 0) η t) (lowerCapTangent (vx, vy, 0) η t) = 1 ∧
      dot3 (quarterTurnXY (vx, vy, 0)) (lowerCapTangent (vx, vy, 0) η t) = 0 := by
  refine ⟨?_, by simp only [dot3, quarterTurnXY, lowerCapTangent]; ring⟩
  calc
    dot3 (lowerCapTangent (vx, vy, 0) η t) (lowerCapTangent (vx, vy, 0) η t)
        = η ^ 2 * (vx ^ 2 + vy ^ 2) * sin (π * t) ^ 2 + cos (π * t) ^ 2 := by
          simp only [dot3, lowerCapTangent]; ring
    _ = sin (π * t) ^ 2 + cos (π * t) ^ 2 := by rw [hη, hv, one_mul, one_mul]
    _ = 1 := sin_sq_add_cos_sq (π * t)

/-- Same unit and orthogonality properties for an upper cap tangent. -/
theorem upperCapTangent_unit_perp (vx vy η t : ℝ) (hv : vx ^ 2 + vy ^ 2 = 1) (hη : η ^ 2 = 1) :
    dot3 (upperCapTangent (vx, vy, 0) η t) (upperCapTangent (vx, vy, 0) η t) = 1 ∧
      dot3 (quarterTurnXY (vx, vy, 0)) (upperCapTangent (vx, vy, 0) η t) = 0 := by
  refine ⟨?_, by simp only [dot3, quarterTurnXY, upperCapTangent]; ring⟩
  calc
    dot3 (upperCapTangent (vx, vy, 0) η t) (upperCapTangent (vx, vy, 0) η t)
        = η ^ 2 * (vx ^ 2 + vy ^ 2) * sin (π * t) ^ 2 + cos (π * t) ^ 2 := by
          simp only [dot3, upperCapTangent]; ring
    _ = sin (π * t) ^ 2 + cos (π * t) ^ 2 := by rw [hη, hv, one_mul, one_mul]
    _ = 1 := sin_sq_add_cos_sq (π * t)

/-- Reference vector `+X_f` is strictly transverse (`T × X_f ≠ 0`) to every cap tangent on `H` and
`I` for all `β ∈ (0, π / 2]` and `η² = 1`. -/
theorem cross3_Xf_cap_pos (β η t : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ π / 2) (hη : η ^ 2 = 1) :
    0 < dot3 (cross3 (lowerCapTangent (chordDirH β) η t) Xf)
          (cross3 (lowerCapTangent (chordDirH β) η t) Xf) ∧
      0 < dot3 (cross3 (upperCapTangent (chordDirI β) η t) Xf)
          (cross3 (upperCapTangent (chordDirI β) η t) Xf) := by
  have hsin : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ0 (by linarith [pi_pos])
  have hpos : 0 < sin β ^ 2 * sin (π * t) ^ 2 + cos (π * t) ^ 2 := by
    rcases eq_or_ne (cos (π * t)) 0 with hc | hc
    · have hs2 : sin (π * t) ^ 2 = 1 := by
        linear_combination sin_sq_add_cos_sq (π * t) - hc * cos (π * t)
      rw [hc, hs2]; positivity
    · have : 0 < cos (π * t) ^ 2 := sq_pos_of_ne_zero hc
      nlinarith [sq_nonneg (sin β * sin (π * t))]
  refine ⟨?_, ?_⟩
  · convert hpos using 1
    simp only [dot3, cross3, lowerCapTangent, chordDirH, Xf]
    linear_combination sin β ^ 2 * sin (π * t) ^ 2 * hη
  · convert hpos using 1
    simp only [dot3, cross3, upperCapTangent, chordDirI, Xf]
    linear_combination sin β ^ 2 * sin (π * t) ^ 2 * hη

/-! ### Normal-circle paths for vertical adaptations and semicircular caps -/

/-- Linear angle path `t ↦ Circle.exp ((1 - t) θ₀ + t θ₁)` in the oriented normal circle. -/
def expSeg (θ₀ θ₁ : ℝ) : Path (Circle.exp θ₀) (Circle.exp θ₁) where
  toFun t := Circle.exp ((1 - (t : ℝ)) * θ₀ + (t : ℝ) * θ₁)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- `expSeg θ₀ θ₁` sweeps exact angle `θ₁ - θ₀`. -/
@[simp] theorem angleChange_expSeg (θ₀ θ₁ : ℝ) :
    Circle.angleChange (expSeg θ₀ θ₁) = θ₁ - θ₀ := by
  rw [Circle.angleChange_eq_sub (expSeg θ₀ θ₁)
    (θ := fun t : I ↦ (1 - (t : ℝ)) * θ₀ + (t : ℝ) * θ₁) (by fun_prop) (fun _ ↦ rfl)]
  simp

/-- Unnormalized normal coordinates of `normalH β` along `lowerCapTangent (chordDirH β) η`,
which equal `sin β + i (cos β * cos (π * t))` independently of `η ∈ {+1, -1}`. -/
def capCoordsH (β : ℝ) (t : I) : ℂ :=
  ((Real.sin β : ℝ) : ℂ) + ((Real.cos β * Real.cos (π * (t : ℝ)) : ℝ) : ℂ) * Complex.I

/-- `capCoordsH β` matches the 3D `normalCoords Xf` of the lower `H`-cap for both `η = ±1`. -/
theorem normalCoords_lowerCapH_eq (β η : ℝ) (t : I) :
    normalCoords Xf (lowerCapTangent (chordDirH β) η t) (normalH β) = capCoordsH β t := by
  have hperp : dot3 (sin β, cos β, 0) (lowerCapTangent (chordDirH β) η t) = 0 := by
    simp only [dot3, lowerCapTangent, chordDirH]; ring
  have h := normalCoords_Xf_cap (lowerCapTangent (chordDirH β) η t) (sin β) (cos β) hperp
  simpa [normalH, quarterTurnXY, chordDirH, capCoordsH, lowerCapTangent] using h

/-- `capCoordsH β` stays strictly in the open right half-plane `re > 0` for `β ∈ (0, π / 2]`. -/
theorem re_capCoordsH_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ π / 2) (t : I) :
    0 < (capCoordsH β t).re := by
  have hre : (capCoordsH β t).re = Real.sin β := by
    simp only [capCoordsH, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  rw [hre]
  exact sin_pos_of_pos_of_lt_pi hβ0 (by linarith [pi_pos])

/-- `capCoordsH β` never vanishes for `β ∈ (0, π / 2]`. -/
theorem capCoordsH_ne_zero {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ π / 2) (t : I) :
    capCoordsH β t ≠ 0 := by
  intro h0
  have hpos := re_capCoordsH_pos hβ0 hβ1 t
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Endpoint values of `capCoordsH β`. -/
theorem capCoordsH_endpoints (β : ℝ) :
    capCoordsH β 0 = (Circle.exp (π / 2 - β) : ℂ) ∧
      capCoordsH β 1 = (Circle.exp (-(π / 2 - β)) : ℂ) := by
  refine ⟨?_, ?_⟩
  · apply Complex.ext
    · rw [re_coe_circleExp, cos_pi_div_two_sub]
      simp only [capCoordsH, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    · rw [im_coe_circleExp, sin_pi_div_two_sub]
      simp only [capCoordsH, Set.Icc.coe_zero, mul_zero, Real.cos_zero, mul_one,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.I_re, zero_add, add_zero]
  · apply Complex.ext
    · rw [re_coe_circleExp, Real.cos_neg, cos_pi_div_two_sub]
      simp only [capCoordsH, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    · rw [im_coe_circleExp, Real.sin_neg, sin_pi_div_two_sub]
      simp only [capCoordsH, Set.Icc.coe_one, mul_one, Real.cos_pi,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.I_re, mul_zero, zero_add, add_zero]
      ring

/-- Normalized path in `Circle` induced by the 3D lower `H`-cap normal transport. -/
def capPathH (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ π / 2) :
    Path (Circle.exp (π / 2 - β)) (Circle.exp (-(π / 2 - β))) where
  toFun := circleNormalize (capCoordsH β)
    (by unfold capCoordsH; fun_prop) (capCoordsH_ne_zero hβ0 hβ1)
  continuous_toFun := (circleNormalize _ _ _).continuous
  source' := by
    apply Circle.ext
    rw [coe_circleNormalize, (capCoordsH_endpoints β).1,
      NormedSpace.normalize_eq_self_of_norm_eq_one (Circle.norm_coe _)]
  target' := by
    apply Circle.ext
    rw [coe_circleNormalize, (capCoordsH_endpoints β).2,
      NormedSpace.normalize_eq_self_of_norm_eq_one (Circle.norm_coe _)]

/-- Exact angle swept by the 3D lower `H`-cap in the oriented normal bundle: `-π + 2β`
(`-2 α_H` where `α_H = π / 2 - β`), proved by convex homotopy in `{re > 0}`. -/
theorem angleChange_capPathH {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ π / 2) :
    Circle.angleChange (capPathH β hβ0 hβ1) = -π + 2 * β := by
  let lin := expSeg (π / 2 - β) (-(π / 2 - β))
  let Hraw : I × I → ℂ := fun st ↦
    ((1 - (st.1 : ℝ)) : ℝ) • capCoordsH β st.2 + ((st.1 : ℝ)) • (lin st.2 : ℂ)
  have hHre (st : I × I) : 0 < (Hraw st).re := by
    have h1 : 0 < (capCoordsH β st.2).re := re_capCoordsH_pos hβ0 hβ1 st.2
    let θ := (1 - (st.2 : ℝ)) * (π / 2 - β) + (st.2 : ℝ) * -(π / 2 - β)
    have hθlo : -(π / 2) < θ := by
      dsimp only [θ]; nlinarith [unitInterval.nonneg st.2, unitInterval.le_one st.2]
    have hθhi : θ < π / 2 := by
      dsimp only [θ]; nlinarith [unitInterval.nonneg st.2, unitInterval.le_one st.2]
    have h2 : 0 < (lin st.2 : ℂ).re := by
      have hre_lin : (lin st.2 : ℂ).re = Real.cos θ := re_coe_circleExp θ
      rw [hre_lin]
      exact Real.cos_pos_of_mem_Ioo ⟨hθlo, hθhi⟩
    simp only [Hraw, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases (unitInterval.nonneg st.1).eq_or_lt with hs0 | hs0
    · rw [← hs0]; linarith
    · nlinarith [unitInterval.le_one st.1]
  have hHne : ∀ st, Hraw st ≠ 0 := by
    intro st h0
    have hp := hHre st
    rw [h0, Complex.zero_re] at hp
    exact lt_irrefl 0 hp
  have hHcont : Continuous Hraw := by
    unfold Hraw capCoordsH; fun_prop
  let F : C(I × I, Circle) := circleNormalize Hraw hHcont hHne
  have hF0 (t : I) : F (0, t) = capPathH β hβ0 hβ1 t := by
    apply Circle.ext
    simp [F, capPathH, Hraw]
  have hF1 (t : I) : F (1, t) = lin t := by
    apply Circle.ext
    rw [coe_circleNormalize]
    have hh1 : Hraw (1, t) = (lin t : ℂ) := by simp [Hraw]
    rw [hh1, NormedSpace.normalize_eq_self_of_norm_eq_one (Circle.norm_coe _)]
  have hFend (s : I) :
      F (s, 1) / F (s, 0) = Circle.exp (-(π / 2 - β)) / Circle.exp (π / 2 - β) := by
    have hs0 : F (s, 0) = Circle.exp (π / 2 - β) := by
      apply Circle.ext
      rw [coe_circleNormalize]
      have hl0 : (lin 0 : ℂ) = (Circle.exp (π / 2 - β) : ℂ) := by simp [lin, expSeg]
      have hh0 : Hraw (s, 0) = (Circle.exp (π / 2 - β) : ℂ) := by
        simp only [Hraw, (capCoordsH_endpoints β).1, hl0, Complex.real_smul]
        push_cast; ring
      rw [hh0, NormedSpace.normalize_eq_self_of_norm_eq_one (Circle.norm_coe _)]
    have hs1 : F (s, 1) = Circle.exp (-(π / 2 - β)) := by
      apply Circle.ext
      rw [coe_circleNormalize]
      have hl1 : (lin 1 : ℂ) = (Circle.exp (-(π / 2 - β)) : ℂ) := by simp [lin, expSeg]
      have hh1 : Hraw (s, 1) = (Circle.exp (-(π / 2 - β)) : ℂ) := by
        simp only [Hraw, (capCoordsH_endpoints β).2, hl1, Complex.real_smul]
        push_cast; ring
      rw [hh1, NormedSpace.normalize_eq_self_of_norm_eq_one (Circle.norm_coe _)]
    rw [hs0, hs1]
  rw [Circle.angleChange_eq_of_homotopy (capPathH β hβ0 hβ1) lin F hF0 hF1 hFend,
    angleChange_expSeg]
  ring

/-- Upper `I`-cap 3D normal coordinates equal `-capCoordsH β t` for both orientations `η = ±1`. -/
theorem normalCoords_upperCapI_eq (β η : ℝ) (t : I) :
    normalCoords Xf (upperCapTangent (chordDirI β) η t) (normalI β) = -capCoordsH β t := by
  have hperp : dot3 (-sin β, cos β, 0) (upperCapTangent (chordDirI β) η t) = 0 := by
    simp only [dot3, upperCapTangent, chordDirI]; ring
  have h := normalCoords_Xf_cap (upperCapTangent (chordDirI β) η t) (-sin β) (cos β) hperp
  change normalCoords Xf (upperCapTangent (chordDirI β) η t) (-sin β, cos β, 0) = _
  rw [h, capCoordsH, upperCapTangent]
  push_cast; ring

/-- Lower `I`-cap 3D normal coordinates equal `-star (capCoordsH β t)` for both `η = ±1`. -/
theorem normalCoords_lowerCapI_eq (β η : ℝ) (t : I) :
    normalCoords Xf (lowerCapTangent (chordDirI β) η t) (normalI β) =
      -(starRingEnd ℂ (capCoordsH β t)) := by
  have hperp : dot3 (-sin β, cos β, 0) (lowerCapTangent (chordDirI β) η t) = 0 := by
    simp only [dot3, lowerCapTangent, chordDirI]; ring
  have h := normalCoords_Xf_cap (lowerCapTangent (chordDirI β) η t) (-sin β) (cos β) hperp
  change normalCoords Xf (lowerCapTangent (chordDirI β) η t) (-sin β, cos β, 0) = _
  rw [h, capCoordsH, lowerCapTangent]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.neg_re, Complex.conj_re, mul_zero,
      zero_mul, sub_zero, add_zero]
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, Complex.neg_im, Complex.conj_im, mul_one, mul_zero,
      zero_add, add_zero, neg_neg]

/-- `Circle.exp π` equals `-1`. -/
theorem circle_exp_pi : Circle.exp π = (-1 : Circle) :=
  Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])

/-- `-1 : Circle` equals `Circle.exp (-π)`. -/
theorem circle_neg_one_eq_exp_neg_pi : (-1 : Circle) = Circle.exp (-π) := by
  rw [Circle.exp_neg, circle_exp_pi, inv_neg, inv_one]

/-- Normalized path in `Circle` for the 3D upper `I`-cap (`-capPathH`), joining
`Circle.exp (-(π / 2 + β))` to `Circle.exp (π / 2 + β)`. -/
def upperCapPathI (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ π / 2) :
    Path (Circle.exp (-(π / 2 + β))) (Circle.exp (π / 2 + β)) where
  toFun t := (-1 : Circle) * capPathH β hβ0 hβ1 t
  continuous_toFun := by fun_prop
  source' := by
    rw [(capPathH β hβ0 hβ1).source, circle_neg_one_eq_exp_neg_pi, ← Circle.exp_add]
    congr 1; ring
  target' := by
    rw [(capPathH β hβ0 hβ1).target, ← circle_exp_pi, ← Circle.exp_add]
    congr 1; ring

/-- Normalized path in `Circle` for the 3D lower `I`-cap (`-(capPathH)⁻¹`), joining
`Circle.exp (π / 2 + β)` to `Circle.exp (-(π / 2 + β))`. -/
def lowerCapPathI (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ π / 2) :
    Path (Circle.exp (π / 2 + β)) (Circle.exp (-(π / 2 + β))) where
  toFun t := (-1 : Circle) * (capPathH β hβ0 hβ1 t)⁻¹
  continuous_toFun := by fun_prop
  source' := by
    rw [(capPathH β hβ0 hβ1).source, ← Circle.exp_neg, ← circle_exp_pi, ← Circle.exp_add]
    congr 1; ring
  target' := by
    rw [(capPathH β hβ0 hβ1).target, ← Circle.exp_neg, circle_neg_one_eq_exp_neg_pi,
      ← Circle.exp_add]
    congr 1; ring

/-- Angle swept by `upperCapPathI`: `-π + 2β` (`2 α_I - 2π`). -/
theorem angleChange_upperCapPathI {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ π / 2) :
    Circle.angleChange (upperCapPathI β hβ0 hβ1) = -π + 2 * β := by
  have hc := Circle.angleChange_congr (upperCapPathI β hβ0 hβ1)
    ((Path.refl (-1 : Circle)).mul (capPathH β hβ0 hβ1)) (fun _ ↦ rfl)
  rw [hc, Circle.angleChange_mul, Circle.angleChange_refl, zero_add,
    angleChange_capPathH hβ0 hβ1]

/-- Angle swept by `lowerCapPathI`: `+π - 2β` (`2π - 2 α_I`). -/
theorem angleChange_lowerCapPathI {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ π / 2) :
    Circle.angleChange (lowerCapPathI β hβ0 hβ1) = π - 2 * β := by
  have hc := Circle.angleChange_congr (lowerCapPathI β hβ0 hβ1)
    ((Path.refl (-1 : Circle)).mul (capPathH β hβ0 hβ1).inv) (fun _ ↦ rfl)
  rw [hc, Circle.angleChange_mul, Circle.angleChange_refl, Circle.angleChange_inv,
    zero_add, angleChange_capPathH hβ0 hβ1]
  ring

/-! ### Winding numbers of the middle hoop, `L_I`, `L_H`, and `U_H` -/

/-- Full 3D oriented-normal loop of the middle hoop at chord tilt `β ∈ (0, π / 2]`:
1. Ascent (`+S_f`, chart `+1`): `N_I → X_f → N_H` (`expSeg (π/2+β) 0` then `expSeg 0 (π/2-β)`),
2. Lower cap on `H`: `capPathH β`,
3. Descent (`-S_f`, chart `-1`): `N_H → X_f → N_I` (`expSeg (-(π/2-β)) 0`, `expSeg 0 (-(π/2+β))`),
4. Upper cap on `I`: `upperCapPathI β`.
By `normalCoords_lowerCapH_eq` and `normalCoords_upperCapI_eq`, this loop is identical for both
joint orientations `η = +1` (ascending at `p₀`, descending at `p₁`) and `η = -1` (reversed). -/
def middleHoopNormalLoop (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ π / 2) :
    Path (Circle.exp (π / 2 + β)) (Circle.exp (π / 2 + β)) :=
  (((expSeg (π / 2 + β) 0).trans (expSeg 0 (π / 2 - β))).trans (capPathH β hβ0 hβ1)).trans
    (((expSeg (-(π / 2 - β)) 0).trans (expSeg 0 (-(π / 2 + β)))).trans
      (upperCapPathI β hβ0 hβ1))

/-- **Middle-hoop winding theorem** (X l.7321–7332): for every `β ∈ (0, π / 2]`—including both
the exact unbent Figure 7 chords `unbentTilt = arctan (1 / 2)` and the bent limit `π / 2`—the
middle hoop has relative framing degree `-1` (one negative twist relative to `X_f`), hence
contributes `+1` to `δ`. -/
theorem degree_middleHoop {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ π / 2) :
    Circle.degree (middleHoopNormalLoop β hβ0 hβ1) = -1 := by
  have h := Circle.angleChange_eq_degree_mul (middleHoopNormalLoop β hβ0 hβ1)
  have hsum : Circle.angleChange (middleHoopNormalLoop β hβ0 hβ1) = (-1 : ℤ) * (2 * π) := by
    simp only [middleHoopNormalLoop, Circle.angleChange_trans, angleChange_expSeg,
      angleChange_capPathH hβ0 hβ1, angleChange_upperCapPathI hβ0 hβ1]
    push_cast; ring
  exact_mod_cast mul_right_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) (h.symm.trans hsum)

/-- Full 3D oriented-normal loop of `L_I` at chord tilt `β ∈ (0, π / 2]`:
0. Page returning arc on `P` (`T_x = 0`, `V = X_f`): constant at `1 = Circle.exp 0`,
1. Ascent (`+S_f`, normal chart `+1`): `X_f → N_I` (`expSeg 0 (π/2 + β)`),
2. Lower cap on `I`: `lowerCapPathI β`,
3. Descent (`-S_f`, normal chart `-1`): `N_I → X_f` (`expSeg (-(π/2 + β)) 0`). -/
def lowerINormalLoop (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ π / 2) :
    Path (Circle.exp 0) (Circle.exp 0) :=
  ((Path.refl (Circle.exp 0)).trans (expSeg 0 (π / 2 + β))).trans
    ((lowerCapPathI β hβ0 hβ1).trans (expSeg (-(π / 2 + β)) 0))

/-- **`L_I` winding theorem** (X l.7333–7362): for every `β ∈ (0, π / 2]`—including the exact
unbent Figure 7 chord `unbentTilt` and the bent limit `π / 2`—the closure `L_I` has relative
framing degree `+1` (one positive twist relative to `X_f`), hence contributes `-1` to `δ`. -/
theorem degree_lowerI {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ π / 2) :
    Circle.degree (lowerINormalLoop β hβ0 hβ1) = 1 := by
  have h := Circle.angleChange_eq_degree_mul (lowerINormalLoop β hβ0 hβ1)
  have hsum : Circle.angleChange (lowerINormalLoop β hβ0 hβ1) = (1 : ℤ) * (2 * π) := by
    simp only [lowerINormalLoop, Circle.angleChange_trans, Circle.angleChange_refl,
      angleChange_expSeg, angleChange_lowerCapPathI hβ0 hβ1]
    push_cast; ring
  exact_mod_cast mul_right_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) (h.symm.trans hsum)

/-- Full 3D oriented-normal loop of `L_H` (positive control, X l.7335–7362). -/
def lowerHNormalLoop (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ π / 2) :
    Path (Circle.exp 0) (Circle.exp 0) :=
  ((Path.refl (Circle.exp 0)).trans (expSeg 0 (π / 2 - β))).trans
    ((capPathH β hβ0 hβ1).trans (expSeg (-(π / 2 - β)) 0))

/-- **`L_H` winding theorem** (X l.7335–7362): `L_H` has relative framing degree `0` (`Δδ = 0`). -/
theorem degree_lowerH {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ π / 2) :
    Circle.degree (lowerHNormalLoop β hβ0 hβ1) = 0 := by
  have h := Circle.angleChange_eq_degree_mul (lowerHNormalLoop β hβ0 hβ1)
  have hsum : Circle.angleChange (lowerHNormalLoop β hβ0 hβ1) = (0 : ℤ) * (2 * π) := by
    simp only [lowerHNormalLoop, Circle.angleChange_trans, Circle.angleChange_refl,
      angleChange_expSeg, angleChange_capPathH hβ0 hβ1]
    push_cast; ring
  exact_mod_cast mul_right_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) (h.symm.trans hsum)

/-! ### `U_H` framing comparison against the regular fiber `x' = k x + y` on `Q` -/

/-- Regular-fiber reference vector `X'_f = (k, 1, 0)` on `Q` (`k = 1` in `W_C`, `k = 2` in `W_B`),
X l.7208–7210 and 7363–7370. -/
def fiberRef (k : ℝ) : Vec3 := (k, 1, 0)

/-- Piecewise 4-segment unnormalized normal-comparison loop for `U_H` relative to `fiberRef k`,
traversing:
1. `[0, 1/4]`: convex comparison `(1 - u) X'_f + u X_f` at the descending `Q`-page end (`T = -S_f`),
2. `[1/4, 1/2]`: descending collar adaptation `X_f → N_H` (`T = -S_f`),
3. `[1/2, 3/4]`: 3D upper `H`-cap (`T = upperCapTangent (chordDirH β) η`, `V = N_H`),
4. `[3/4, 1]`: ascending collar adaptation `N_H → X_f` followed by convex comparison `X_f → X'_f`
   at the ascending `Q`-page end (`T = +S_f`). -/
def upperHRawCoords (k β η : ℝ) (t : I) : ℂ :=
  let s : ℝ := t
  if s ≤ 1 / 4 then
    let u := 4 * s
    normalCoords (fiberRef k) (neg3 Sf) ((1 - u) * k + u, 1 - u, 0)
  else if s ≤ 1 / 2 then
    let u := 4 * s - 1
    let ϑ := u * (π / 2 - β)
    normalCoords (fiberRef k) (neg3 Sf) (cos ϑ, sin ϑ, 0)
  else if s ≤ 3 / 4 then
    let u := 4 * s - 2
    normalCoords (fiberRef k) (upperCapTangent (chordDirH β) η u) (normalH β)
  else
    let u := 4 * s - 3
    if u ≤ 1 / 2 then
      let ϑ := (1 - 2 * u) * (π / 2 - β)
      normalCoords (fiberRef k) Sf (cos ϑ, sin ϑ, 0)
    else
      let w := 2 * u - 1
      normalCoords (fiberRef k) Sf ((1 - w) + w * k, w, 0)

/-- Every segment of `upperHRawCoords k β η` has strictly positive real part for all `k > 0`,
`β ∈ (0, π / 2]`, and `η : ℝ` (including `k = 1` in `W_C`, `k = 2` in `W_B`, and `ε`-perturbed
`H_ε` with `β = arctan ((1 - ε) / 2)`). -/
theorem re_upperHRawCoords_pos {k β : ℝ} (hk : 0 < k) (hβ0 : 0 < β) (hβ1 : β ≤ π / 2)
    (η : ℝ) (t : I) : 0 < (upperHRawCoords k β η t).re := by
  have hs0 : 0 ≤ (t : ℝ) := unitInterval.nonneg t
  have hs1 : (t : ℝ) ≤ 1 := unitInterval.le_one t
  dsimp only [upperHRawCoords]
  split_ifs with h1 h2 h3 h4
  · have hre : (normalCoords (fiberRef k) (neg3 Sf)
        ((1 - 4 * (t : ℝ)) * k + 4 * (t : ℝ), 1 - 4 * (t : ℝ), 0)).re =
        (1 - 4 * (t : ℝ)) * (k ^ 2 + 1) + 4 * (t : ℝ) * k := by
      simp only [re_normalCoords, orthProj3, dot3, fiberRef, neg3, Sf]; ring
    rw [hre]
    nlinarith [mul_nonneg (show 0 ≤ 1 - 4 * (t : ℝ) by linarith) (sq_nonneg k)]
  · have h1' : 1 / 4 < (t : ℝ) := lt_of_not_ge h1
    set ϑ := (4 * (t : ℝ) - 1) * (π / 2 - β)
    have hϑ0 : 0 ≤ ϑ := mul_nonneg (by linarith) (by linarith)
    have hϑ1 : ϑ < π / 2 := by
      have : 4 * (t : ℝ) - 1 ≤ 1 := by linarith
      calc ϑ ≤ 1 * (π / 2 - β) := mul_le_mul_of_nonneg_right this (by linarith)
        _ < π / 2 := by linarith
    have hcos : 0 < cos ϑ := Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hϑ1⟩
    have hsin : 0 ≤ sin ϑ := Real.sin_nonneg_of_nonneg_of_le_pi hϑ0 (by linarith [pi_pos])
    have hre : (normalCoords (fiberRef k) (neg3 Sf) (cos ϑ, sin ϑ, 0)).re =
        k * cos ϑ + sin ϑ := by
      simp only [re_normalCoords, orthProj3, dot3, fiberRef, neg3, Sf]; ring
    rw [hre]
    nlinarith
  · set u := 4 * (t : ℝ) - 2
    have hperp : dot3 (normalH β) (upperCapTangent (chordDirH β) η u) = 0 := by
      simp only [dot3, normalH, quarterTurnXY, chordDirH, upperCapTangent]; ring
    rw [normalCoords_of_perp (fiberRef k) _ (normalH β) hperp]
    have hsin : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ0 (by linarith [pi_pos])
    have hcos : 0 ≤ cos β := Real.cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hβ1⟩
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, dot3, normalH,
      quarterTurnXY, chordDirH, fiberRef]
    nlinarith
  · have h3' : 3 / 4 < (t : ℝ) := lt_of_not_ge h3
    set u := 4 * (t : ℝ) - 3
    set ϑ := (1 - 2 * u) * (π / 2 - β)
    have hu0 : 0 ≤ u := by linarith
    have hϑ0 : 0 ≤ ϑ := mul_nonneg (by linarith) (by linarith)
    have hϑ1 : ϑ < π / 2 := by
      calc ϑ ≤ 1 * (π / 2 - β) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ < π / 2 := by linarith
    have hcos : 0 < cos ϑ := Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hϑ1⟩
    have hsin : 0 ≤ sin ϑ := Real.sin_nonneg_of_nonneg_of_le_pi hϑ0 (by linarith [pi_pos])
    have hre : (normalCoords (fiberRef k) Sf (cos ϑ, sin ϑ, 0)).re = k * cos ϑ + sin ϑ := by
      simp only [re_normalCoords, orthProj3, dot3, fiberRef, Sf]; ring
    rw [hre]
    nlinarith
  · have h4' : 1 / 2 < 4 * (t : ℝ) - 3 := lt_of_not_ge h4
    set u := 4 * (t : ℝ) - 3
    have hu1 : u ≤ 1 := by linarith
    have hre : (normalCoords (fiberRef k) Sf ((1 - (2 * u - 1)) + (2 * u - 1) * k,
        2 * u - 1, 0)).re = (2 - 2 * u) * k + (2 * u - 1) * (k ^ 2 + 1) := by
      simp only [re_normalCoords, orthProj3, dot3, fiberRef, Sf]; ring
    rw [hre]
    nlinarith

/-- Continuity of `upperHRawCoords k β η` across its four glued pieces. -/
theorem continuous_upperHRawCoords (k β η : ℝ) : Continuous (upperHRawCoords k β η) := by
  unfold upperHRawCoords
  refine Continuous.if_le ?_ ?_ continuous_subtypeVal continuous_const ?_
  · simp only [normalCoords, orthProj3, dot3, cross3, fiberRef, neg3, Sf]; fun_prop
  · refine Continuous.if_le ?_ ?_ continuous_subtypeVal continuous_const ?_
    · simp only [normalCoords, orthProj3, dot3, cross3, fiberRef, neg3, Sf]; fun_prop
    · refine Continuous.if_le ?_ ?_ continuous_subtypeVal continuous_const ?_
      · simp only [normalCoords, orthProj3, dot3, cross3, fiberRef, upperCapTangent,
          chordDirH, normalH, quarterTurnXY]; fun_prop
      · refine Continuous.if_le ?_ ?_ (by fun_prop) continuous_const ?_
        · simp only [normalCoords, orthProj3, dot3, cross3, fiberRef, Sf]; fun_prop
        · simp only [normalCoords, orthProj3, dot3, cross3, fiberRef, Sf]; fun_prop
        · intro x hx
          have hx' : 4 * (x : ℝ) - 3 = 1 / 2 := hx
          apply Complex.ext <;> simp [hx', orthProj3, dot3, cross3, fiberRef, Sf]
      · intro x hx
        have hx' : 4 * (x : ℝ) - 2 = 1 := by linarith
        have hx'' : 4 * (x : ℝ) - 3 = 0 := by linarith
        have hle : (0 : ℝ) ≤ 1 / 2 := by norm_num
        simp only [hx', hx'', hle, ↓reduceIte]
        apply Complex.ext <;> simp [orthProj3, dot3, cross3, fiberRef, Sf,
          upperCapTangent, chordDirH, normalH, quarterTurnXY, cos_pi_div_two_sub,
          sin_pi_div_two_sub]
    · intro x hx
      have hx' : 4 * (x : ℝ) - 1 = 1 := by linarith
      have hx'' : 4 * (x : ℝ) - 2 = 0 := by linarith
      have hle : (x : ℝ) ≤ 3 / 4 := by linarith
      simp only [hx', hx'', hle, ↓reduceIte]
      apply Complex.ext <;> simp [orthProj3, dot3, cross3, fiberRef, neg3, Sf,
        upperCapTangent, chordDirH, normalH, quarterTurnXY, cos_pi_div_two_sub,
        sin_pi_div_two_sub]
  · intro x hx
    have hx' : 4 * (x : ℝ) = 1 := by linarith
    have hle : (x : ℝ) ≤ 1 / 2 := by linarith
    simp only [hx', hle, ↓reduceIte]
    apply Complex.ext <;> simp [orthProj3, dot3, cross3, fiberRef, neg3, Sf]

/-- Normalized `Circle` loop for `U_H` relative to the regular fiber `X'_f = (k, 1, 0)`. -/
def upperHNormalLoop (k β η : ℝ) (hk : 0 < k) (hβ0 : 0 < β) (hβ1 : β ≤ π / 2) :
    Path (1 : Circle) 1 where
  toFun := circleNormalize (upperHRawCoords k β η)
    (continuous_upperHRawCoords k β η)
    (fun t h0 ↦ by
      have hp := re_upperHRawCoords_pos hk hβ0 hβ1 η t
      rw [h0, Complex.zero_re] at hp
      exact lt_irrefl 0 hp)
  continuous_toFun := (circleNormalize _ _ _).continuous
  source' := by
    apply Circle.ext
    rw [coe_circleNormalize, Circle.coe_one]
    have h0 : upperHRawCoords k β η 0 = (k ^ 2 + 1 : ℝ) • (1 : ℂ) := by
      apply Complex.ext
      · simp only [upperHRawCoords, Set.Icc.coe_zero, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.one_re, Complex.ofReal_im, Complex.one_im]
        norm_num [orthProj3, dot3, fiberRef, neg3, Sf]; ring
      · simp only [upperHRawCoords, Set.Icc.coe_zero, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.one_im, Complex.ofReal_im, Complex.one_re]
        norm_num [cross3, dot3, fiberRef, neg3, Sf]
    rw [h0, NormedSpace.normalize_smul_of_pos (by positivity),
      NormedSpace.normalize_eq_self_of_norm_eq_one norm_one]
  target' := by
    apply Circle.ext
    rw [coe_circleNormalize, Circle.coe_one]
    have h1 : upperHRawCoords k β η 1 = (k ^ 2 + 1 : ℝ) • (1 : ℂ) := by
      apply Complex.ext
      · simp only [upperHRawCoords, Set.Icc.coe_one, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.one_re, Complex.ofReal_im, Complex.one_im]
        norm_num [orthProj3, dot3, fiberRef, Sf]; ring
      · simp only [upperHRawCoords, Set.Icc.coe_one, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.one_im, Complex.ofReal_im, Complex.one_re]
        norm_num [cross3, dot3, fiberRef, Sf]
    rw [h1, NormedSpace.normalize_smul_of_pos (by positivity),
      NormedSpace.normalize_eq_self_of_norm_eq_one norm_one]

/-- **`U_H` winding theorem** (X l.7363–7370): for every `k > 0` (`k = 1` in `W_C`, `k = 2` in
`W_B`), every `β ∈ (0, π / 2]` (both unbent `unbentTilt` and `ε`-perturbed `H_ε`), and both
orientations `η`, the upper closure `U_H` has zero relative framing twist against `x'`. -/
theorem degree_upperH {k β : ℝ} (hk : 0 < k) (hβ0 : 0 < β) (hβ1 : β ≤ π / 2) (η : ℝ) :
    Circle.degree (upperHNormalLoop k β η hk hβ0 hβ1) = 0 := by
  refine Circle.degree_eq_zero_of_forall_ne _ (c := (-1 : Circle)) fun t ht ↦ ?_
  have hre : 0 < ((upperHNormalLoop k β η hk hβ0 hβ1 t : Circle) : ℂ).re := by
    have hcoe : ((upperHNormalLoop k β η hk hβ0 hβ1 t : Circle) : ℂ) =
        NormedSpace.normalize (upperHRawCoords k β η t) := by
      simp [upperHNormalLoop]
    rw [hcoe, NormedSpace.normalize, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hpos := re_upperHRawCoords_pos hk hβ0 hβ1 η t
    have hne : upperHRawCoords k β η t ≠ 0 := fun h0 ↦ by
      rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hne)) hpos
  have hneg : (((-1 : Circle) : ℂ)).re = -1 := by simp
  rw [ht, hneg] at hre
  linarith

/-! ### `Q`-side reduction checks for `U_H` in `W_C` and `W_B` -/

/-- The two arcs of the regular circle `S¹_{x'}` between the later strand (`t₁ + Δ`) and earlier
strand (`t₁`) at the projected double point of `U_H` in `W_C`, X l.7377–7380 and 7411–7418. -/
inductive ReconnectionArc
  /-- Paper's choice (X l.7412–7413): complementary arc of vertical displacement `1 - Δ`. -/
  | complementary
  /-- Opposite choice: direct chord-interval arc of vertical displacement `-Δ`. -/
  | direct
  deriving DecidableEq

/-- Vertical displacement from later (`t₂ = t₁ + Δ`) to earlier (`t₁`) along the chosen arc. -/
def arcDisplacement (arc : ReconnectionArc) (Δ : ℚ) : ℚ :=
  match arc with
  | .complementary => 1 - Δ
  | .direct => -Δ

/-- Net vertical winding in `S¹_{x'}` of the single-loop smoothing (following the extra node turn
`n` positively and the `-d` portion in reverse, so projected class is `n + d = -q`), X l.7410–7416.
For any `t₁` and `Δ`, the dependence on `t₁` and `Δ` cancels to an exact integer `±1`. -/
def singleLoopVerticalWinding (arc : ReconnectionArc) (t₁ Δ : ℚ) : ℚ :=
  Δ - (t₁ - arcDisplacement arc Δ + (1 - (t₁ + Δ))) - (-arcDisplacement arc Δ)

/-- With the paper's complementary `1 - Δ` arc, the single-loop smoothing has vertical winding
`+1` for ALL `t₁, Δ` (in particular `Δ = 2/3`), giving `(x', q)`-class `(1, -1)` and filling slope
`(3, 1)` (bound `0` by Lemma 11.5), X l.7412–7421. -/
theorem wc_complementary_arc_gives_3_1 (t₁ Δ : ℚ) :
    singleLoopVerticalWinding .complementary t₁ Δ = 1 ∧
      fillingSlope 1 (-1) = (3, 1) := by
  refine ⟨by simp only [singleLoopVerticalWinding, arcDisplacement]; ring, by decide⟩

/-- Sharpness / negative control for X l.7377–7379 vs. l.7412–7413: choosing the direct `-Δ` arc
gives vertical winding `-1` with `-q` (oriented class `-x' - q = -(u + μ)`), whose primitive slope
is `Z = (1, 1)` (lower bound `-1` in §11.4, X l.7090, 7102, rather than `0`). -/
theorem wc_direct_arc_gives_1_1 (t₁ Δ : ℚ) :
    singleLoopVerticalWinding .direct t₁ Δ = -1 ∧
      fillingSlope (-1) (-1) = (-1, -1) ∧
      fillingSlope 1 1 = (1, 1) := by
  refine ⟨by simp only [singleLoopVerticalWinding, arcDisplacement]; ring, by decide, by decide⟩

/-- Orbit-base degree around the multiplicity-two cone point in `W_B` on `H₁(∂T_cone; ℤ)` in the
basis `(u_B, μ_B)` where `2 u_B - x' = μ_B` (X l.541–542): `u_B` projects once around the cone
and `μ_B` projects twice. -/
def wbConeDegree (uCoeff muCoeff : ℤ) : ℤ := uCoeff + 2 * muCoeff

/-- The regular fiber `x' = 2 u_B - μ_B` has cone degree `0`, and any curve projecting with odd
degree (in particular `±1` for the single-loop smoothing of `U_H`, X l.7443–7445) has odd
longitudinal class `uCoeff` in the exceptional tube, regardless of regular-fiber winding. -/
theorem wb_odd_cone_degree_implies_odd_longitude (uCoeff muCoeff fiberWinding : ℤ)
    (hodd : wbConeDegree uCoeff muCoeff % 2 ≠ 0) :
    wbConeDegree 2 (-1) = 0 ∧ (uCoeff + 2 * fiberWinding) % 2 ≠ 0 := by
  simp only [wbConeDegree] at hodd ⊢
  omega

/-! ### Reconstructing `Framing.framingDelta` and the zero-margin third row from geometry -/

/-- `δ`-shift of a relative normal-bundle winding integer: one positive twist (`+1`) adds a
positive curl of centered shift `(1/2, -3/2)`, hence `-1` in `δ` (F Lemma 4.1, X l.7331–7332). -/
def geometricFramingDelta {x : Circle} (γ : Path x x) : ℤ := -Circle.degree γ

/-- Every geometric framing shift computed from the unbent 3D Figure 7 closures (`unbentTilt`)
matches the ledger `Framing.framingDelta ∘ closureTrace`, and the third switch row
`(L_I, middle hoop, U_H)` evaluates to exact zero margin (`0`) in both pieces `W_C` and `W_B`. -/
theorem zero_margin_third_row_from_geometry (η : ℝ) :
    let hβ := unbentTilt_mem_Ioc
    geometricFramingDelta (lowerHNormalLoop unbentTilt hβ.1 hβ.2) =
        framingDelta (closureTrace .lowerH) ∧
      geometricFramingDelta (lowerINormalLoop unbentTilt hβ.1 hβ.2) =
        framingDelta (closureTrace .lowerI) ∧
      geometricFramingDelta (middleHoopNormalLoop unbentTilt hβ.1 hβ.2) =
        framingDelta (closureTrace .middleHoop) ∧
      geometricFramingDelta (upperHNormalLoop 1 unbentTilt η zero_lt_one hβ.1 hβ.2) =
        framingDelta (closureTrace .upperH) ∧
      geometricFramingDelta (upperHNormalLoop 2 unbentTilt η zero_lt_two hβ.1 hβ.2) =
        framingDelta (closureTrace .upperH) ∧
      (1 : ℤ) + (-1) +
        geometricFramingDelta (lowerINormalLoop unbentTilt hβ.1 hβ.2) +
        geometricFramingDelta (middleHoopNormalLoop unbentTilt hβ.1 hβ.2) +
        geometricFramingDelta (upperHNormalLoop 1 unbentTilt η zero_lt_one hβ.1 hβ.2) = 0 ∧
      (1 : ℤ) + (-1) +
        geometricFramingDelta (lowerINormalLoop unbentTilt hβ.1 hβ.2) +
        geometricFramingDelta (middleHoopNormalLoop unbentTilt hβ.1 hβ.2) +
        geometricFramingDelta (upperHNormalLoop 2 unbentTilt η zero_lt_two hβ.1 hβ.2) = 0 := by
  dsimp only [geometricFramingDelta]
  rw [degree_lowerH unbentTilt_mem_Ioc.1 unbentTilt_mem_Ioc.2,
    degree_lowerI unbentTilt_mem_Ioc.1 unbentTilt_mem_Ioc.2,
    degree_middleHoop unbentTilt_mem_Ioc.1 unbentTilt_mem_Ioc.2,
    degree_upperH zero_lt_one unbentTilt_mem_Ioc.1 unbentTilt_mem_Ioc.2 η,
    degree_upperH zero_lt_two unbentTilt_mem_Ioc.1 unbentTilt_mem_Ioc.2 η]
  decide

end ExoticS4.Spikes.S4
