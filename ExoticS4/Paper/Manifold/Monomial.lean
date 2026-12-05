/-
Monomial automorphisms of the complex torus `(ℂ ∖ {0})²`.
-/
module

public import Mathlib

/-!
# Monomial maps of `(ℂ ∖ {0})²`

Every identification in Section 2.2 of paper X is linear on a torus lattice: a match strip
identifies two leg tori by the matrix `ε T(k)` of (2.2) (X l.618-622, 676-682), and the four
polygon circuits close up because the products of these matrices are the identity (X l.683-700).
Near a slot the manifold `O°` is a product of two punctured discs, with coordinates `(u, v)`
vanishing on the two curves that cross there, and the linear map with integer matrix `A` is
realized by the monomial map

`(u, v) ↦ (u ^ A 0 0 * v ^ A 0 1, u ^ A 1 0 * v ^ A 1 1)`.

Since `monomial (A * B) = monomial A ∘ monomial B` holds on the nose (`monomial_mul`), a product
of matches with trivial matrix is the identity map, not merely isotopic to it. This is what
makes the gluing of a cap `T² × D²` around a polygon well defined without an isotopy.

## Main declarations

* `ExoticS4.KnotBar.torusSet`: the open subset `{u ≠ 0, v ≠ 0}` of `ℂ²`.
* `ExoticS4.KnotBar.monomial A`: the monomial map with exponent matrix `A`.
* `ExoticS4.KnotBar.monomial_mul`, `monomial_one`: functoriality.
* `ExoticS4.KnotBar.monomialHomeomorph`: for `A` of determinant `±1`, the monomial map as an open
  partial homeomorphism of `ℂ²` with source and target `torusSet`.
* `ExoticS4.KnotBar.contDiffOn_monomial`: monomial maps are smooth on `torusSet`.
-/

@[expose] public section

open Set Topology
open scoped ContDiff Matrix

namespace ExoticS4.KnotBar

/-- The complex torus `{u ≠ 0, v ≠ 0}` in `ℂ²`. -/
def torusSet : Set (ℂ × ℂ) := {p | p.1 ≠ 0 ∧ p.2 ≠ 0}

theorem isOpen_torusSet : IsOpen torusSet :=
  (isOpen_ne_fun continuous_fst continuous_const).inter
    (isOpen_ne_fun continuous_snd continuous_const)

/-- The monomial map of `ℂ²` with integer exponent matrix `A`. It is meaningful on `torusSet`. -/
noncomputable def monomial (A : Matrix (Fin 2) (Fin 2) ℤ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1 ^ A 0 0 * p.2 ^ A 0 1, p.1 ^ A 1 0 * p.2 ^ A 1 1)

theorem monomial_mem_torusSet (A : Matrix (Fin 2) (Fin 2) ℤ) {p : ℂ × ℂ} (hp : p ∈ torusSet) :
    monomial A p ∈ torusSet :=
  ⟨mul_ne_zero (zpow_ne_zero _ hp.1) (zpow_ne_zero _ hp.2),
    mul_ne_zero (zpow_ne_zero _ hp.1) (zpow_ne_zero _ hp.2)⟩

@[simp]
theorem monomial_one (p : ℂ × ℂ) : monomial 1 p = p := by
  simp [monomial]

/-- Monomial maps compose by multiplying exponent matrices. -/
theorem monomial_mul (A B : Matrix (Fin 2) (Fin 2) ℤ) {p : ℂ × ℂ} (hp : p ∈ torusSet) :
    monomial (A * B) p = monomial A (monomial B p) := by
  obtain ⟨h1, h2⟩ := hp
  simp only [monomial, Matrix.mul_apply, Fin.sum_univ_two, mul_zpow, ← zpow_mul,
    zpow_add₀ h1, zpow_add₀ h2]
  ext
  · simp only [mul_comm (B 0 0), mul_comm (B 0 1), mul_comm (B 1 0), mul_comm (B 1 1)]
    ring
  · simp only [mul_comm (B 0 0), mul_comm (B 0 1), mul_comm (B 1 0), mul_comm (B 1 1)]
    ring

/-- An integer power of a nowhere vanishing smooth complex function is smooth. -/
theorem contDiffOn_zpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ}
    {s : Set E} (hf : ContDiffOn ℝ ∞ f s) (h0 : ∀ x ∈ s, f x ≠ 0) (m : ℤ) :
    ContDiffOn ℝ ∞ (fun x ↦ f x ^ m) s := by
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · simpa using hf.pow n
  · simp only [zpow_neg, zpow_natCast]
    exact (hf.pow n).inv fun x hx ↦ pow_ne_zero _ (h0 x hx)

theorem contDiffOn_monomial (A : Matrix (Fin 2) (Fin 2) ℤ) :
    ContDiffOn ℝ ∞ (monomial A) torusSet := by
  have h1 : ∀ m : ℤ, ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ p.1 ^ m) torusSet :=
    contDiffOn_zpow contDiff_fst.contDiffOn fun _ hp ↦ hp.1
  have h2 : ∀ m : ℤ, ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ p.2 ^ m) torusSet :=
    contDiffOn_zpow contDiff_snd.contDiffOn fun _ hp ↦ hp.2
  exact ((h1 _).mul (h2 _)).prodMk ((h1 _).mul (h2 _))

/-- For an exponent matrix with an inverse, the monomial map as an open partial homeomorphism of
`ℂ²` from `torusSet` to itself. -/
noncomputable def monomialHomeomorph (A B : Matrix (Fin 2) (Fin 2) ℤ) (hAB : A * B = 1)
    (hBA : B * A = 1) : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) where
  toFun := monomial A
  invFun := monomial B
  source := torusSet
  target := torusSet
  map_source' _ hp := monomial_mem_torusSet A hp
  map_target' _ hp := monomial_mem_torusSet B hp
  left_inv' p hp := by rw [← monomial_mul B A hp, hBA, monomial_one]
  right_inv' p hp := by rw [← monomial_mul A B hp, hAB, monomial_one]
  open_source := isOpen_torusSet
  open_target := isOpen_torusSet
  continuousOn_toFun := (contDiffOn_monomial A).continuousOn
  continuousOn_invFun := (contDiffOn_monomial B).continuousOn

/-- The matrix `T(k)` of a match strip, in the bases of (2.2) (X l.676-682). -/
def matchT (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![k, 1; -1, 0]

/-- The inverse of `T(k)`. -/
def matchTInv (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, k]

theorem matchT_mul_inv (k : ℤ) : matchT k * matchTInv k = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matchT, matchTInv, Matrix.mul_apply, Fin.sum_univ_two]

theorem matchTInv_mul (k : ℤ) : matchTInv k * matchT k = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matchT, matchTInv, Matrix.mul_apply, Fin.sum_univ_two]

/-- The four polygon circuits of (2.3) have trivial monodromy (X l.683-700): each row contains
one negative match, and the unsigned products are `-1`. -/
theorem polygon_monodromy :
    (-(matchT 2 * matchT 1 * (matchT 2 * matchT 1)) = 1) ∧
      (-(matchT 1 * matchT 2 * (matchT 1 * matchT 2)) = 1) ∧
      (-(matchT 1 * matchT 1 * matchT 1) = 1) ∧ (-(matchT 0 * matchT 0) = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matchT]

end ExoticS4.KnotBar
