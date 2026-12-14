import ExoticS4.Paper.Manifold.SatelliteNontriangularLiftSmoothing

/-!
# Jacobian of a compressed lift with an angular cutoff

An angular cutoff localizes the signed-depth compression for collar comparisons
of the marked bar attachments and outer-cuff gluing in Paper X, §2.2,
lines 652–655 and §2.4, lines 864–874.
The determinant formula accounts for the angular derivative of the compressed depth.
-/

open TauCeti Set Topology

open private depthMap kc kmono klarge from
  ExoticS4.Paper.Manifold.SatelliteNontriangularLiftSmoothing
open scoped ContDiff

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

private abbrev Plane := ℝ × ℝ
private abbrev X : Plane := (1, 0)
private abbrev Y : Plane := (0, 1)

/-- Compose the collar lift with the depth function `k` and add the omitted depth
with slope `c` (for the attachments of Paper X, §2.2, lines 652–655 and §2.4, lines
864–874). -/
def angularCompressLift (c : ℝ) (k : Plane → ℝ) (T : Plane → Plane) (p : Plane) :
    Plane :=
  T (p.1, k p) + (0, c * (p.2 - k p))

/-- Given a depth function `k` differentiable at `p` and a planar map `T` differentiable at
`(p.1, k p)`, the angular partial and Jacobian determinant of `angularCompressLift c k T` at `p`
satisfy the displayed formulas in terms of `fderiv ℝ T (p.1, k p)` and `fderiv ℝ k p`
(for the attachments of Paper X, §2.2, lines 652–656, and §2.4, lines 864–874). -/
theorem angularCompressLift_derivatives {c : ℝ} {k : Plane → ℝ}
    {T : Plane → Plane} {p : Plane} (hk : DifferentiableAt ℝ k p)
    (hT : DifferentiableAt ℝ T (p.1, k p)) :
    let A := fderiv ℝ T (p.1, k p)
    let B := fderiv ℝ k p
    let D := fderiv ℝ (angularCompressLift c k T) p
    (D X).1 = (A X).1 + (B X) * (A Y).1 ∧
      jacobian D = c * ((A X).1 + (B X) * (A Y).1) +
        (B Y) * (jacobian A - c * (A X).1) := by
  let A := fderiv ℝ T (p.1, k p)
  let B := fderiv ℝ k p
  let C := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod B
  let E := (0 : Plane →L[ℝ] ℝ).prod
    (c • (ContinuousLinearMap.snd ℝ ℝ ℝ - B))
  have hC : HasFDerivAt (fun q : Plane ↦ (q.1, k q)) C p :=
    hasFDerivAt_fst.prodMk hk.hasFDerivAt
  have hE : HasFDerivAt (fun q : Plane ↦ (0, c * (q.2 - k q))) E p :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) p).prodMk
      ((hasFDerivAt_snd.sub hk.hasFDerivAt).const_mul c)
  have h := (hT.hasFDerivAt.comp p hC).add hE
  change HasFDerivAt (angularCompressLift c k T) (A.comp C + E) p at h
  dsimp only
  rw [h.fderiv]
  have hCX : C X = X + (B X) • Y := by
    ext <;> simp [C, X, Y]
  have hCY : C Y = (B Y) • Y := by
    ext <;> simp [C, Y]
  have hEX : E X = (0, -c * B X) := by
    ext <;> simp [E, X]
  have hEY : E Y = (0, c * (1 - B Y)) := by
    ext <;> simp [E, Y]
  have hDX : (A.comp C + E) X =
      A X + (B X) • A Y + (0, -c * B X) := by
    rw [add_apply, ContinuousLinearMap.comp_apply, hCX, hEX, map_add,
      map_smul]
  have hDY : (A.comp C + E) Y = (B Y) • A Y + (0, c * (1 - B Y)) := by
    rw [add_apply, ContinuousLinearMap.comp_apply, hCY, hEY, map_smul]
  change ((A.comp C + E) X).1 = _ ∧ _
  refine ⟨?_, ?_⟩
  · rw [hDX]
    simp [A, B]
  · unfold jacobian
    rw [hDX, hDY]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      add_zero]
    ring

/-- Interpolate between the original and compressed depths using the angular cutoff
`η` (for the attachments of Paper X, §2.2, lines 652–655 and §2.4, lines 864–874). -/
def angularCutoffDepth (a : ℝ) (η : ℝ → ℝ) (p : Plane) : ℝ :=
  p.2 + η p.1 * (compressedDepth a p.2 - p.2)

/-- Given `η p.1 = 0`, the angularly cut-off compressed lift equals the original lift at `p`
(for the attachments of Paper X, §2.2, lines 652–656, and §2.4, lines 864–874). -/
theorem angularCompressLift_cutoff_zero (a c : ℝ) (η : ℝ → ℝ) (T : Plane → Plane)
    (p : Plane) (h : η p.1 = 0) :
    angularCompressLift c (angularCutoffDepth a η) T p = T p := by
  obtain ⟨x, t⟩ := p
  simp [angularCompressLift, angularCutoffDepth, h]

/-- Given `η p.1 = 1`, the angularly cut-off compressed lift equals the depth-only compression
at `p` (for the attachments of Paper X, §2.2, lines 652–656, and §2.4, lines 864–874). -/
theorem angularCompressLift_cutoff_one (a c : ℝ) (η : ℝ → ℝ) (T : Plane → Plane)
    (p : Plane) (h : η p.1 = 1) :
    angularCompressLift c (angularCutoffDepth a η) T p =
      compressLift c (compressedDepth a) T p := by
  simp [angularCompressLift, angularCutoffDepth, compressLift, depthMap, h]

/-- Given an angular cutoff `η` differentiable at `p.1`, the partial derivatives of
`angularCutoffDepth a η` at `p` satisfy the displayed formulas
(for the attachments of Paper X, §2.2, lines 652–656, and §2.4, lines 864–874). -/
theorem angularCutoffDepth_partials (a : ℝ) {η : ℝ → ℝ} {p : Plane}
    (hη : DifferentiableAt ℝ η p.1) :
    let B := fderiv ℝ (angularCutoffDepth a η) p
    B X = deriv η p.1 * (compressedDepth a p.2 - p.2) ∧
      B Y = (1 - η p.1) + η p.1 * deriv (compressedDepth a) p.2 := by
  let D := (kc a).differentiable (by simp) p.2
  have hη' := hη.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have hκ' := D.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have h := hs.add (hη'.mul (hκ'.sub hs))
  change HasFDerivAt (angularCutoffDepth a η) _ p at h
  dsimp only
  rw [h.fderiv]
  constructor <;> simp [X, Y, fderiv_eq_smul_deriv] <;> ring

/-- Given `0 < a` and `2 * a ≤ |p.2|`, the angularly cut-off compressed lift equals the original
lift at `p` (for the attachments of Paper X, §2.2, lines 652–656, and §2.4, lines 864–874). -/
theorem angularCompressLift_cutoff_outer (a c : ℝ) (η : ℝ → ℝ) (T : Plane → Plane)
    (p : Plane) (ha : 0 < a) (hp : 2 * a ≤ |p.2|) :
    angularCompressLift c (angularCutoffDepth a η) T p = T p := by
  obtain ⟨x, t⟩ := p
  simp [angularCompressLift, angularCutoffDepth, klarge ha hp]

/-- Given an angular cutoff `η` differentiable at `p.1`, the angular partial of
`angularCutoffDepth a η` at `p` is bounded in absolute value by `|deriv η p.1| * |p.2|`
(for the attachments of Paper X, §2.2, lines 652–656, and §2.4, lines 864–874). -/
theorem abs_fderiv_angularCutoffDepth_X_le (a : ℝ) {η : ℝ → ℝ} {p : Plane}
    (hη : DifferentiableAt ℝ η p.1) :
    |(fderiv ℝ (angularCutoffDepth a η) p) X| ≤ |deriv η p.1| * |p.2| := by
  rw [(angularCutoffDepth_partials a hη).1, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [compressedDepth, ← mul_sub_one, abs_mul]
  have h := Real.smoothTransition.le_one ((p.2 / a) ^ 2 - 1)
  have h₀ := Real.smoothTransition.nonneg ((p.2 / a) ^ 2 - 1)
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)

/-- Given `0 < c`, an angular cutoff `η` differentiable at `p.1` with `0 ≤ η p.1 ≤ 1`, and a
planar map `T` differentiable at `(p.1, angularCutoffDepth a η p)` satisfying the stated
determinant bound `c * (A X).1 ≤ jacobian A` and strict mixed-derivative bound, the angularly
cut-off compressed lift has positive angular partial and positive Jacobian determinant at `p`
(for the attachments of Paper X, §2.2, lines 652–656, and §2.4, lines 864–874). -/
theorem angularCompressLift_cutoff_derivatives_pos {a c : ℝ} {η : ℝ → ℝ}
    {T : Plane → Plane} {p : Plane} (hc : 0 < c) (hη : DifferentiableAt ℝ η p.1)
    (hη₀ : 0 ≤ η p.1) (hη₁ : η p.1 ≤ 1)
    (hT : DifferentiableAt ℝ T (p.1, angularCutoffDepth a η p))
    (hgap : let A := fderiv ℝ T (p.1, angularCutoffDepth a η p)
      c * (A X).1 ≤ jacobian A)
    (hsmall : let A := fderiv ℝ T (p.1, angularCutoffDepth a η p)
      |deriv η p.1| * |compressedDepth a p.2 - p.2| * |(A Y).1| < (A X).1) :
    let D := fderiv ℝ (angularCompressLift c (angularCutoffDepth a η) T) p
    0 < (D X).1 ∧ 0 < jacobian D := by
  let k := angularCutoffDepth a η
  let A := fderiv ℝ T (p.1, k p)
  let B := fderiv ℝ k p
  have hκ : DifferentiableAt ℝ (compressedDepth a) p.2 :=
    (kc a).differentiable (by simp) p.2
  have hk : DifferentiableAt ℝ k p := differentiableAt_snd.add
    ((hη.comp p differentiableAt_fst).mul
      ((hκ.comp p differentiableAt_snd).sub differentiableAt_snd))
  have hB := angularCutoffDepth_partials a hη
  have hD := angularCompressLift_derivatives (c := c) hk hT
  have hBy : 0 ≤ B Y := by
    rw [show B Y = _ from hB.2]
    exact add_nonneg (sub_nonneg.mpr hη₁) (mul_nonneg hη₀ ((kmono a).deriv_nonneg))
  have hBx : |B X * (A Y).1| < (A X).1 := by
    rw [show B X = _ from hB.1, abs_mul, abs_mul]
    exact hsmall
  have hx : 0 < (A X).1 + B X * (A Y).1 := by
    linarith [(abs_lt.mp hBx).1]
  exact ⟨hD.1 ▸ hx, hD.2 ▸ add_pos_of_pos_of_nonneg (mul_pos hc hx)
    (mul_nonneg hBy (sub_nonneg.mpr hgap))⟩

end ExoticS4.KnotBar.SignedDepth
