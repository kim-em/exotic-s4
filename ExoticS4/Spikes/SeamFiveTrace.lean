import ExoticS4.Lib.Algebra.Trace
import ExoticS4.Spikes.ProductBarPages

/-!
# The trace function of `[u³, p]` on seam 5

Companion to `ExoticS4/Paper/PageEstimate/RegularModule.lean` and ledger row PI-fable-x111.

Seam 5 is `S¹_C × F_stat`, with `F_stat` the stationary pants over `C`. Its orbit group is free
on the leg `p` and the node loop `u = q y`. By Theorem X:8.5(2) (X l.5470–5475) the degree-zero
part of the vacuum algebra of the seam is the classical algebra of the character variety of this
free group, in which the pair of tori `S¹_C × γ` has the class `tr² ρ(γ)`.

For `γ₀ = [u³, p]` and the Fricke coordinates `x = tr ρ(p)`, `y = tr ρ(u)`, `z = tr ρ(p u)`:

* `trace_cubeCommutator`: `tr ρ(γ₀) - 2 = (y² - 1)² (κ - 2)` with
  `κ = x² + y² + z² - x y z - 2` the trace of `[p, u]`;
* `sqTrace_cubeCommutator`: `tr² ρ(γ₀) - 4 = seamFiveDefect x y z`, a nonzero polynomial;
* `seamFiveDefect_pin`: it is nonzero at the product-bar pin of `ProductBar.fuchsianRep`,
  whichever of the three cuffs of seam 5 carries polygon `3` (the cuffs carry the polygons
  `(0, 3, 0)`, X Table 1 with (2.3)) and for every choice of signs of the three traces. So it
  is a unit of the local ring at the pin and nonzero in every nonzero algebra over it;
* `trace_cubeCommutator_O`: on every representation of a group satisfying the relations
  X (2.4)–(2.5) of `π₁ O`, `tr ρ(γ₀) = 2`, so the same function vanishes identically after
  restriction to the characters of `O` (`ProductBarPages.seamFive_commute`).

**The question these statements make precise.** Let `τ` be the image in `R'_o` of
`tr² ρ(γ₀) - 4`. By `seamFiveDefect_pin` it is the image of a unit of the localized classical
algebra of seam 5. `PageEstimate.kills_empty` says: if (∗) holds and `τ • k_O` is a coboundary
in `K_O(e)_o`, then `τ` is a coboundary in `R'_o`. So Theorem X:11.1 is refuted as soon as

1. the class of the pair of tori `S¹_C × γ₀` in the skein lasagna module of `O` is `4` times
   the empty filling (the loop `γ₀` is null-homotopic in `O`), and
2. the classical algebra of seam 5 injects into `H_δ^0 (R'_o)`, and `R'_o` has no cohomology in
   negative `δ`.

Neither is decided here.
-/

namespace ExoticS4.Spikes.SeamFiveTrace

open Matrix

section Fricke

variable {K : Type} [Field K]

/-- The function `tr² ρ([u³, p]) - 4` in the Fricke coordinates `x = tr ρ(p)`, `y = tr ρ(u)`,
`z = tr ρ(p u)` of the free group on `p`, `u`. -/
def seamFiveDefect (x y z : K) : K :=
  (y ^ 2 - 1) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2 - x * y * z - 4) *
    ((y ^ 2 - 1) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2 - x * y * z - 4) + 4)

/-- `tr [B³, A] - 2 = (y² - 1)² (tr [A, B] - 2)` for determinant-one matrices. -/
theorem trace_cubeCommutator (A B : Matrix (Fin 2) (Fin 2) K) (hA : A.det = 1)
    (hB : B.det = 1) :
    (B ^ 3 * A * (B ^ 3)⁻¹ * A⁻¹).trace - 2 =
      (B.trace ^ 2 - 1) ^ 2 *
        (A.trace ^ 2 + B.trace ^ 2 + (A * B).trace ^ 2 - A.trace * B.trace * (A * B).trace
          - 4) := by
  have h3 : B ^ 3 = (B.trace ^ 2 - 1) • B - B.trace • (1 : Matrix (Fin 2) (Fin 2) K) := by
    have := pow_eq_chebS B hB 2
    simpa [chebS, sq] using this
  have hdet : (B ^ 3).det = 1 := by rw [Matrix.det_pow, hB, one_pow]
  have ht : (B ^ 3).trace = (B.trace ^ 2 - 1) * B.trace - 2 * B.trace := by
    rw [h3]; simp [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_fin_two]; ring
  have hz : (B ^ 3 * A).trace = (B.trace ^ 2 - 1) * (A * B).trace - B.trace * A.trace := by
    rw [h3, sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul,
      Matrix.trace_smul, one_mul, Matrix.trace_mul_comm B A]
    simp
  rw [trace_commutator (B ^ 3) A hdet hA, ht, hz]
  ring

/-- `tr² [B³, A] - 4` is `seamFiveDefect` in the Fricke coordinates of `(A, B)`. -/
theorem sqTrace_cubeCommutator (A B : Matrix (Fin 2) (Fin 2) K) (hA : A.det = 1)
    (hB : B.det = 1) :
    (B ^ 3 * A * (B ^ 3)⁻¹ * A⁻¹).trace ^ 2 - 4 =
      seamFiveDefect A.trace B.trace (A * B).trace := by
  have h := trace_cubeCommutator A B hA hB
  rw [seamFiveDefect, ← h]
  ring

end Fricke

/-- The defect is nonzero at the product-bar pin: the cuffs of seam 5 carry the polygons
`(0, 3, 0)`, with traces `± 77/20`, `± 28/5`, `± 77/20` in some order. -/
theorem seamFiveDefect_pin (s : Fin 3 → Bool) :
    let σ : Fin 3 → ℚ := fun i => bif s i then -1 else 1
    seamFiveDefect (σ 0 * (77 / 20)) (σ 1 * (28 / 5)) (σ 2 * (77 / 20)) ≠ 0 ∧
    seamFiveDefect (σ 0 * (28 / 5)) (σ 1 * (77 / 20)) (σ 2 * (77 / 20)) ≠ 0 ∧
    seamFiveDefect (σ 0 * (77 / 20)) (σ 1 * (77 / 20)) (σ 2 * (28 / 5)) ≠ 0 := by
  have h : ∀ b : Bool, b = true ∨ b = false := fun b => by cases b <;> simp
  rcases h (s 0) with e0 | e0 <;> rcases h (s 1) with e1 | e1 <;> rcases h (s 2) with e2 | e2 <;>
    simp only [e0, e1, e2, Bool.cond_true, Bool.cond_false, seamFiveDefect] <;> norm_num

section GroupOfO

variable {G : Type*} [Group G] {p q y b c : G} {K : Type} [Field K]

/-- On a representation of a group satisfying the relations X (2.4)–(2.5) of `π₁ O`, the
commutator `[u³, p]`, `u = q y`, has trace `2`. -/
theorem trace_cubeCommutator_O (hbq : b⁻¹ * q * b = p) (hbp : b⁻¹ * p * b = p * q * p⁻¹)
    (hby : Commute b y) (hcp : Commute c p) (hcy : c⁻¹ * y * c = q * y * y * (q * y)⁻¹)
    (hx7 : c * q * y * q ^ 2 = 1) (ρ : G →* Matrix.SpecialLinearGroup (Fin 2) K) :
    (ρ ((q * y) ^ 3 * p * ((q * y) ^ 3)⁻¹ * p⁻¹)).val.trace = 2 := by
  have h := (ProductBarPages.seamFive_commute hbq hbp hby hcp hcy hx7).eq
  rw [h, mul_assoc p, mul_inv_cancel, mul_one, mul_inv_cancel, map_one]
  simp

/-- The function `tr² ρ([u³, p]) - 4` vanishes at every character of `π₁ O`: in the Fricke
coordinates of `(ρ p, ρ u)` the defect is zero. -/
theorem seamFiveDefect_O (hbq : b⁻¹ * q * b = p) (hbp : b⁻¹ * p * b = p * q * p⁻¹)
    (hby : Commute b y) (hcp : Commute c p) (hcy : c⁻¹ * y * c = q * y * y * (q * y)⁻¹)
    (hx7 : c * q * y * q ^ 2 = 1) (ρ : G →* Matrix.SpecialLinearGroup (Fin 2) K) :
    seamFiveDefect (ρ p).val.trace (ρ (q * y)).val.trace (ρ (p * (q * y))).val.trace = 0 := by
  have hc := (ProductBarPages.seamFive_commute hbq hbp hby hcp hcy hx7).map ρ
  rw [map_pow] at hc
  have h := congrArg Subtype.val hc.eq
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_pow] at h
  have hs := sqTrace_cubeCommutator (ρ p).val (ρ (q * y)).val (ρ p).det_coe (ρ (q * y)).det_coe
  have hdet : IsUnit ((ρ (q * y)).val ^ 3).det := by simp [Matrix.det_pow]
  have hdet' : IsUnit (ρ p).val.det := by simp
  rw [map_mul ρ p, Matrix.SpecialLinearGroup.coe_mul, ← hs, h,
    Matrix.mul_nonsing_inv_cancel_right _ _ hdet, Matrix.mul_nonsing_inv _ hdet']
  simp
  norm_num

end GroupOfO

end ExoticS4.Spikes.SeamFiveTrace
