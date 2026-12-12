/-
Absolute irreducibility of the adjoint representation of `SL₂` over a field of characteristic ≠ 2.
-/
module

public import ExoticS4.Lib.Algebra.AdjointSL2

/-!
# Adjoint representation of `SL₂`: absolute irreducibility

Blueprint `blueprint/notes-A-sec4-5.md`, item C10 (Paper X, l. 2088–2090): the adjoint
representation of `SL₂(K)` on `sl₂(K)` (in the `(E, H, F)` basis) is absolutely irreducible
when `K` is a field of characteristic ≠ 2.

This file proves the invariant-subspace form of that statement directly, from explicit
unipotent conjugations, with no appeal to Lie theory or finite-field case distinctions:

* `adjointS_invariant_eq_bot_or_top`: if `W ≤ K³` (in `(E, H, F)` coordinates) satisfies
  `adMat g *ᵥ · ∈ W` for every `g ∈ SL₂(K)`, then `W = ⊥ ∨ W = ⊤`.
* `adjointOrbit_span_eq_top`: for every nonzero `x : Fin 3 → K`, the span of the adjoint orbit
  `{adMat g *ᵥ x | g ∈ SL₂(K)}` is all of `K³`.

The proof uses the explicit unipotents `u s = !![1, s; 0, 1]` and `l s = !![1, 0; s, 1]`:
`u s` sends `(a, b, c) ↦ (a - 2 s b - s² c, b + s c, c)` and `l s` sends
`(a, b, c) ↦ (a, b - s a, c + 2 s b - s² a)`, and `s ∈ {±1, 2}` suffice.

Scope: characteristic 2 is **not** covered (the argument divides by `2`). The paper's
"Zariski dense image implies the adjoint images span `M₃`" phrasing is **not** formalized
here either; see `blueprint/notes-A-sec4-5.md`, item C10, for the remaining status.
-/

@[expose] public section

open Matrix

namespace ExoticS4.AdjointAbsoluteIrreducibility

open ExoticS4.AdjointSL2

variable {K : Type*} [Field K]

/-- The upper-triangular unipotent `u(s) = !![1, s; 0, 1] ∈ SL₂(K)`. -/
def unipotentUpper (s : K) : Matrix.SpecialLinearGroup (Fin 2) K :=
  ⟨!![1, s; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The lower-triangular unipotent `l(s) = !![1, 0; s, 1] ∈ SL₂(K)`. -/
def unipotentLower (s : K) : Matrix.SpecialLinearGroup (Fin 2) K :=
  ⟨!![1, 0; s, 1], by simp [Matrix.det_fin_two]⟩

/-- The adjoint action of `u(s)` on `(E, H, F)` coordinates:
`(a, b, c) ↦ (a - 2 s b - s² c, b + s c, c)`. -/
theorem adMat_unipotentUpper_mulVec (s : K) (x : Fin 3 → K) :
    adMat (unipotentUpper s) *ᵥ x =
      ![x 0 - 2 * s * x 1 - s ^ 2 * x 2, x 1 + s * x 2, x 2] := by
  ext i
  fin_cases i <;>
    simp [unipotentUpper, adMat, adMatVal, Matrix.mulVec, dotProduct, Fin.sum_univ_three];
    ring

/-- The adjoint action of `l(s)` on `(E, H, F)` coordinates:
`(a, b, c) ↦ (a, b - s a, c + 2 s b - s² a)`. -/
theorem adMat_unipotentLower_mulVec (s : K) (x : Fin 3 → K) :
    adMat (unipotentLower s) *ᵥ x =
      ![x 0, x 1 - s * x 0, x 2 + 2 * s * x 1 - s ^ 2 * x 0] := by
  ext i
  fin_cases i <;>
    simp [unipotentLower, adMat, adMatVal, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- If `W ≤ K³` contains the three standard basis vectors, then `W = ⊤`. -/
private theorem eq_top_of_basis_mem {W : Submodule K (Fin 3 → K)}
    (hE : (![1, 0, 0] : Fin 3 → K) ∈ W) (hH : (![0, 1, 0] : Fin 3 → K) ∈ W)
    (hF : (![0, 0, 1] : Fin 3 → K) ∈ W) : W = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = v 0 • (![1, 0, 0] : Fin 3 → K) + v 1 • (![0, 1, 0] : Fin 3 → K) +
      v 2 • (![0, 0, 1] : Fin 3 → K) := by
    ext i
    fin_cases i <;> simp
  rw [hv]
  exact Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ _ hE) (Submodule.smul_mem _ _ hH))
    (Submodule.smul_mem _ _ hF)

/-- Given `w ∈ W` nonzero and `W` invariant under all `adMat g`, the standard basis vectors
`e_E, e_H, e_F` lie in `W`. Case analysis on the coordinates of `w`; the unipotent families
`u(s)`, `l(s)` at `s ∈ {±1, 2}` supply enough vectors in each case. -/
private theorem basis_mem_of_invariant (h2 : (2 : K) ≠ 0)
    {W : Submodule K (Fin 3 → K)}
    (hinv : ∀ g : Matrix.SpecialLinearGroup (Fin 2) K, ∀ v ∈ W, adMat g *ᵥ v ∈ W)
    {w : Fin 3 → K} (hw : w ∈ W) (hw0 : w ≠ 0) :
    (![1, 0, 0] : Fin 3 → K) ∈ W ∧ (![0, 1, 0] : Fin 3 → K) ∈ W ∧ (![0, 0, 1] : Fin 3 → K) ∈ W := by
  have hU1 := hinv (unipotentUpper 1) w hw
  have hU2 := hinv (unipotentUpper 2) w hw
  have hL1 := hinv (unipotentLower 1) w hw
  have hLm1 := hinv (unipotentLower (-1)) w hw
  suffices h : (![1, 0, 0] : Fin 3 → K) ∈ W ∧ (![0, 1, 0] : Fin 3 → K) ∈ W ∧
      (![0, 0, 1] : Fin 3 → K) ∈ W from h
  rcases eq_or_ne (w 2) 0 with hw2 | hw2
  · rcases eq_or_ne (w 1) 0 with hw1 | hw1
    · -- Case `w = ![w 0, 0, 0]`, `w 0 ≠ 0`.
      have hw0ne : w 0 ≠ 0 := by
        intro h0
        exact hw0 (by ext i; fin_cases i <;> simp [h0, hw1, hw2])
      have hv1 : (![w 0, -w 0, -w 0] : Fin 3 → K) ∈ W := by
        have heq : adMat (unipotentLower 1) *ᵥ w = ![w 0, -w 0, -w 0] := by
          rw [adMat_unipotentLower_mulVec]
          ext i; fin_cases i <;> simp [hw1, hw2]
        rwa [heq] at hL1
      have hvm : (![w 0, w 0, -w 0] : Fin 3 → K) ∈ W := by
        have heq : adMat (unipotentLower (-1)) *ᵥ w = ![w 0, w 0, -w 0] := by
          rw [adMat_unipotentLower_mulVec]
          ext i; fin_cases i <;> simp [hw1, hw2]
        rwa [heq] at hLm1
      have hsub : (![0, 2 * w 0, 0] : Fin 3 → K) ∈ W := by
        have heq : (![0, 2 * w 0, 0] : Fin 3 → K) =
            ![w 0, w 0, -w 0] - ![w 0, -w 0, -w 0] := by
          ext i
          fin_cases i <;> simp; ring
        rw [heq]; exact Submodule.sub_mem _ hvm hv1
      have h2w0 : (2 : K) * w 0 ≠ 0 := mul_ne_zero h2 hw0ne
      have hH : (![0, 1, 0] : Fin 3 → K) ∈ W := by
        have hkey : ((2 : K) * w 0) • (![0, 1, 0] : Fin 3 → K) = ![0, 2 * w 0, 0] := by
          ext i
          fin_cases i <;> simp
        have h1 : (![0, 1, 0] : Fin 3 → K) = (2 * w 0)⁻¹ • ![0, 2 * w 0, 0] := by
          rw [← hkey, smul_smul, inv_mul_cancel₀ h2w0, one_smul]
        rw [h1]; exact Submodule.smul_mem _ _ hsub
      have hE : (![1, 0, 0] : Fin 3 → K) ∈ W := by
        have h1 : (![1, 0, 0] : Fin 3 → K) = (w 0)⁻¹ • w := by
          ext i; fin_cases i <;> simp [hw1, hw2, inv_mul_cancel₀ hw0ne]
        rw [h1]; exact Submodule.smul_mem _ _ hw
      have hF : (![0, 0, 1] : Fin 3 → K) ∈ W := by
        have hvm' : (w 0)⁻¹ • (![w 0, -w 0, -w 0] : Fin 3 → K) ∈ W := Submodule.smul_mem _ _ hv1
        have h1 : (![0, 0, 1] : Fin 3 → K) =
            (![1, 0, 0] : Fin 3 → K) - ![0, 1, 0] - (w 0)⁻¹ • ![w 0, -w 0, -w 0] := by
          ext i
          fin_cases i <;> simp [inv_mul_cancel₀ hw0ne]
        rw [h1]
        exact Submodule.sub_mem _ (Submodule.sub_mem _ hE hH) hvm'
      exact ⟨hE, hH, hF⟩
    · rcases eq_or_ne (w 0) 0 with hw0 | hw0
      · -- Case `w = ![0, w 1, 0]`, `w 1 ≠ 0`.
        have hU1v : (![-2 * w 1, w 1, 0] : Fin 3 → K) ∈ W := by
          have heq : adMat (unipotentUpper 1) *ᵥ w = ![-2 * w 1, w 1, 0] := by
            rw [adMat_unipotentUpper_mulVec]
            ext i; fin_cases i <;> simp [hw0, hw2]
          rwa [heq] at hU1
        have hsub : (![-2 * w 1, 0, 0] : Fin 3 → K) ∈ W := by
          have heq : (![-2 * w 1, 0, 0] : Fin 3 → K) = ![-2 * w 1, w 1, 0] - w := by
            ext i; fin_cases i <;> simp [hw0, hw2]
          rw [heq]; exact Submodule.sub_mem _ hU1v hw
        have hne' : (-2 : K) * w 1 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h2) hw1
        have hE : (![1, 0, 0] : Fin 3 → K) ∈ W := by
          have h1 : (![1, 0, 0] : Fin 3 → K) = (-2 * w 1)⁻¹ • ![-2 * w 1, 0, 0] := by
            ext i; fin_cases i <;> simp [smul_eq_mul]; field_simp
          rw [h1]; exact Submodule.smul_mem _ _ hsub
        have hL1v : (![0, w 1, 2 * w 1] : Fin 3 → K) ∈ W := by
          have heq : adMat (unipotentLower 1) *ᵥ w = ![0, w 1, 2 * w 1] := by
            rw [adMat_unipotentLower_mulVec]
            ext i; fin_cases i <;> simp [hw0, hw2]
          rwa [heq] at hL1
        have hsub2 : (![0, 0, 2 * w 1] : Fin 3 → K) ∈ W := by
          have heq : (![0, 0, 2 * w 1] : Fin 3 → K) = ![0, w 1, 2 * w 1] - w := by
            ext i; fin_cases i <;> simp [hw0, hw2]
          rw [heq]; exact Submodule.sub_mem _ hL1v hw
        have h2w1 : (2 : K) * w 1 ≠ 0 := mul_ne_zero h2 hw1
        have hF : (![0, 0, 1] : Fin 3 → K) ∈ W := by
          have h1 : (![0, 0, 1] : Fin 3 → K) = (2 * w 1)⁻¹ • ![0, 0, 2 * w 1] := by
            ext i; fin_cases i <;> simp [smul_eq_mul]; field_simp
          rw [h1]; exact Submodule.smul_mem _ _ hsub2
        have hH : (![0, 1, 0] : Fin 3 → K) ∈ W := by
          have h1 : (![0, 1, 0] : Fin 3 → K) = (w 1)⁻¹ • w := by
            ext i; fin_cases i <;> simp [hw0, hw2, inv_mul_cancel₀ hw1]
          rw [h1]; exact Submodule.smul_mem _ _ hw
        exact ⟨hE, hH, hF⟩
      · -- Case `w = ![w 0, w 1, 0]`, `w 0 ≠ 0`, `w 1 ≠ 0`.
        have hL1v : (![w 0, w 1 - w 0, 2 * w 1 - w 0] : Fin 3 → K) ∈ W := by
          have heq : adMat (unipotentLower 1) *ᵥ w = ![w 0, w 1 - w 0, 2 * w 1 - w 0] := by
            rw [adMat_unipotentLower_mulVec]
            ext i; fin_cases i <;> simp [hw2]
          rwa [heq] at hL1
        have hLmv : (![w 0, w 1 + w 0, -2 * w 1 - w 0] : Fin 3 → K) ∈ W := by
          have heq : adMat (unipotentLower (-1)) *ᵥ w = ![w 0, w 1 + w 0, -2 * w 1 - w 0] := by
            rw [adMat_unipotentLower_mulVec]
            ext i; fin_cases i <;> simp [hw2]
          rwa [heq] at hLm1
        have hp : (![0, -w 0, 2 * w 1 - w 0] : Fin 3 → K) ∈ W := by
          have heq : (![0, -w 0, 2 * w 1 - w 0] : Fin 3 → K) =
              ![w 0, w 1 - w 0, 2 * w 1 - w 0] - w := by
            ext i; fin_cases i <;> simp [hw2]
          rw [heq]; exact Submodule.sub_mem _ hL1v hw
        have hq : (![0, w 0, -2 * w 1 - w 0] : Fin 3 → K) ∈ W := by
          have heq : (![0, w 0, -2 * w 1 - w 0] : Fin 3 → K) =
              ![w 0, w 1 + w 0, -2 * w 1 - w 0] - w := by
            ext i; fin_cases i <;> simp [hw2]
          rw [heq]; exact Submodule.sub_mem _ hLmv hw
        have hsum : (![0, 0, -2 * w 0] : Fin 3 → K) ∈ W := by
          have heq : (![0, 0, -2 * w 0] : Fin 3 → K) =
              (![0, -w 0, 2 * w 1 - w 0] : Fin 3 → K) + ![0, w 0, -2 * w 1 - w 0] := by
            ext i
            fin_cases i <;> simp; ring
          rw [heq]; exact Submodule.add_mem _ hp hq
        have hne' : (-2 : K) * w 0 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h2) hw0
        have hF : (![0, 0, 1] : Fin 3 → K) ∈ W := by
          have h1 : (![0, 0, 1] : Fin 3 → K) = (-2 * w 0)⁻¹ • ![0, 0, -2 * w 0] := by
            ext i; fin_cases i <;> simp [smul_eq_mul]; field_simp
          rw [h1]; exact Submodule.smul_mem _ _ hsum
        have hHw : (![0, w 0, 0] : Fin 3 → K) ∈ W := by
          have heq : (![0, w 0, 0] : Fin 3 → K) =
              (2 * w 1 - w 0) • (![0, 0, 1] : Fin 3 → K) - ![0, -w 0, 2 * w 1 - w 0] := by
            ext i
            fin_cases i <;> simp
          rw [heq]
          exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hF) hp
        have hH : (![0, 1, 0] : Fin 3 → K) ∈ W := by
          have h1 : (![0, 1, 0] : Fin 3 → K) = (w 0)⁻¹ • ![0, w 0, 0] := by
            ext i; fin_cases i <;> simp [smul_eq_mul, inv_mul_cancel₀ hw0]
          rw [h1]; exact Submodule.smul_mem _ _ hHw
        have hrem : (![w 0, 0, 0] : Fin 3 → K) ∈ W := by
          have heq : (![w 0, 0, 0] : Fin 3 → K) = w - w 1 • (![0, 1, 0] : Fin 3 → K) := by
            ext i; fin_cases i <;> simp [hw2]
          rw [heq]
          exact Submodule.sub_mem _ hw (Submodule.smul_mem _ _ hH)
        have hE : (![1, 0, 0] : Fin 3 → K) ∈ W := by
          have h1 : (![1, 0, 0] : Fin 3 → K) = (w 0)⁻¹ • ![w 0, 0, 0] := by
            ext i; fin_cases i <;> simp [smul_eq_mul, inv_mul_cancel₀ hw0]
          rw [h1]; exact Submodule.smul_mem _ _ hrem
        exact ⟨hE, hH, hF⟩
  · -- Case `w 2 ≠ 0`.
    have hU1v : (![w 0 - 2 * w 1 - w 2, w 1 + w 2, w 2] : Fin 3 → K) ∈ W := by
      have heq : adMat (unipotentUpper 1) *ᵥ w = ![w 0 - 2 * w 1 - w 2, w 1 + w 2, w 2] := by
        rw [adMat_unipotentUpper_mulVec]
        ext i; fin_cases i <;> simp
      rwa [heq] at hU1
    have hU2v : (![w 0 - 4 * w 1 - 4 * w 2, w 1 + 2 * w 2, w 2] : Fin 3 → K) ∈ W := by
      have heq : adMat (unipotentUpper 2) *ᵥ w =
          ![w 0 - 4 * w 1 - 4 * w 2, w 1 + 2 * w 2, w 2] := by
        rw [adMat_unipotentUpper_mulVec]
        ext i; fin_cases i <;> simp; ring
      rwa [heq] at hU2
    have hp : (![-2 * w 1 - w 2, w 2, 0] : Fin 3 → K) ∈ W := by
      have heq : (![-2 * w 1 - w 2, w 2, 0] : Fin 3 → K) =
          ![w 0 - 2 * w 1 - w 2, w 1 + w 2, w 2] - w := by
        ext i; fin_cases i <;> simp; ring
      rw [heq]; exact Submodule.sub_mem _ hU1v hw
    have hq : (![-4 * w 1 - 4 * w 2, 2 * w 2, 0] : Fin 3 → K) ∈ W := by
      have heq : (![-4 * w 1 - 4 * w 2, 2 * w 2, 0] : Fin 3 → K) =
          ![w 0 - 4 * w 1 - 4 * w 2, w 1 + 2 * w 2, w 2] - w := by
        ext i; fin_cases i <;> simp; ring
      rw [heq]; exact Submodule.sub_mem _ hU2v hw
    have hr : (![-2 * w 2, 0, 0] : Fin 3 → K) ∈ W := by
      have heq : (![-2 * w 2, 0, 0] : Fin 3 → K) =
          ![-4 * w 1 - 4 * w 2, 2 * w 2, 0] -
            (2 : K) • ![-2 * w 1 - w 2, w 2, 0] := by
        ext i; fin_cases i <;> simp; ring
      rw [heq]
      exact Submodule.sub_mem _ hq (Submodule.smul_mem _ _ hp)
    have hne' : (-2 : K) * w 2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h2) hw2
    have hE : (![1, 0, 0] : Fin 3 → K) ∈ W := by
      have h1 : (![1, 0, 0] : Fin 3 → K) = (-2 * w 2)⁻¹ • ![-2 * w 2, 0, 0] := by
        ext i
        fin_cases i <;> simp [smul_eq_mul]; field_simp
      rw [h1]; exact Submodule.smul_mem _ _ hr
    have hHw : (![0, w 2, 0] : Fin 3 → K) ∈ W := by
      have heq : (![0, w 2, 0] : Fin 3 → K) =
          ![-2 * w 1 - w 2, w 2, 0] + (2 * w 1 + w 2) • (![1, 0, 0] : Fin 3 → K) := by
        ext i; fin_cases i <;> simp
      rw [heq]
      exact Submodule.add_mem _ hp (Submodule.smul_mem _ _ hE)
    have hH : (![0, 1, 0] : Fin 3 → K) ∈ W := by
      have h1 : (![0, 1, 0] : Fin 3 → K) = (w 2)⁻¹ • ![0, w 2, 0] := by
        ext i; fin_cases i <;> simp [smul_eq_mul, inv_mul_cancel₀ hw2]
      rw [h1]; exact Submodule.smul_mem _ _ hHw
    have hrem : (![0, 0, w 2] : Fin 3 → K) ∈ W := by
      have heq : (![0, 0, w 2] : Fin 3 → K) =
          w - w 0 • (![1, 0, 0] : Fin 3 → K) - w 1 • (![0, 1, 0] : Fin 3 → K) := by
        ext i
        fin_cases i <;> simp [Pi.sub_apply, smul_eq_mul, vecHead, vecTail]
      rw [heq]
      exact Submodule.sub_mem _ (Submodule.sub_mem _ hw (Submodule.smul_mem _ _ hE))
        (Submodule.smul_mem _ _ hH)
    have hF : (![0, 0, 1] : Fin 3 → K) ∈ W := by
      have h1 : (![0, 0, 1] : Fin 3 → K) = (w 2)⁻¹ • ![0, 0, w 2] := by
        ext i; fin_cases i <;> simp [smul_eq_mul, inv_mul_cancel₀ hw2]
      rw [h1]; exact Submodule.smul_mem _ _ hrem
    exact ⟨hE, hH, hF⟩

/-- **Absolute irreducibility of the adjoint representation of `SL₂(K)`** (Paper X,
l. 2088–2090; `blueprint/notes-A-sec4-5.md`, item C10).

Let `K` be a field of characteristic `≠ 2` and let `W ≤ Fin 3 → K` (the `(E, H, F)`
coordinates of `sl₂(K)`) be invariant under conjugation by every `g ∈ SL₂(K)` acting via
`adMat g`. Then `W = ⊥` or `W = ⊤`: the adjoint representation of `SL₂(K)` has no proper
nonzero invariant subspaces.

Not covered: characteristic `2`; the "Zariski dense image implies `adMat` images span `M₃`"
phrasing of the paper. -/
theorem adjointS_invariant_eq_bot_or_top {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {W : Submodule K (Fin 3 → K)}
    (hW : ∀ g : Matrix.SpecialLinearGroup (Fin 2) K, ∀ v ∈ W, adMat g *ᵥ v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨w, hwW, hw0⟩ : ∃ w ∈ W, w ≠ 0 := by
      by_contra hcon
      apply hbot
      rw [Submodule.eq_bot_iff]
      intro x hx
      by_contra hx0
      exact hcon ⟨x, hx, hx0⟩
    obtain ⟨hE, hH, hF⟩ := basis_mem_of_invariant h2 hW hwW hw0
    exact eq_top_of_basis_mem hE hH hF

/-- **Adjoint orbit spans `K³`** (Paper X, l. 2088–2090; `blueprint/notes-A-sec4-5.md`,
item C10). For every nonzero `x : Fin 3 → K`, the linear span of the adjoint orbit
`{adMat g *ᵥ x | g ∈ SL₂(K)}` is all of `K³`, i.e. the coordinate space of `sl₂(K)`.
The span is `SL₂(K)`-invariant, so this follows from `adjointS_invariant_eq_bot_or_top`;
only characteristic `≠ 2` is covered. -/
theorem adjointOrbit_span_eq_top {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (x : Fin 3 → K) (hx : x ≠ 0) :
    Submodule.span K
        (Set.range fun g : Matrix.SpecialLinearGroup (Fin 2) K => adMat g *ᵥ x) =
      ⊤ := by
  have hinv : ∀ g : Matrix.SpecialLinearGroup (Fin 2) K,
      ∀ v ∈ Submodule.span K
        (Set.range fun h : Matrix.SpecialLinearGroup (Fin 2) K => adMat h *ᵥ x),
        adMat g *ᵥ v ∈ Submodule.span K
        (Set.range fun h : Matrix.SpecialLinearGroup (Fin 2) K => adMat h *ᵥ x) := by
    intro g v hv
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨h, rfl⟩ := hy
      refine Submodule.subset_span ⟨g * h, ?_⟩
      change adMat (g * h) *ᵥ x = adMat g *ᵥ (adMat h *ᵥ x)
      rw [map_mul, Matrix.mulVec_mulVec]
    | zero => simp
    | add u v _ _ hu hv => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hu hv
    | smul r v _ hv => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ r hv
  have hxS : x ∈ Submodule.span K
      (Set.range fun g : Matrix.SpecialLinearGroup (Fin 2) K => adMat g *ᵥ x) := by
    refine Submodule.subset_span ⟨1, ?_⟩
    change adMat 1 *ᵥ x = x
    rw [map_one, Matrix.one_mulVec]
  rcases adjointS_invariant_eq_bot_or_top h2 hinv with hbot | htop
  · rw [hbot] at hxS
    exact absurd (by simpa using hxS) hx
  · exact htop

end ExoticS4.AdjointAbsoluteIrreducibility
