module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RingTheory.Polynomial.Truncated.Basic
public import TauCeti.RingTheory.PowerSeries.Jet
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Elementary generators in finite jets

For the finite-jet step of X §7 (lines 4796–4808, blueprint III.9), a subgroup
of `SL₂(k[u]/uᴺ)` containing the upper and lower root elements with parameters
`a uʲ`, for `j < N`, is the whole group. The coefficient ring may be any
commutative local ring. We first use a unit in the first column to reduce
an arbitrary matrix to elementary matrices, then split each parameter into
its monomials in the truncated polynomial ring.
-/

@[expose] public section

open Matrix
open scoped MatrixGroups Polynomial PowerSeries

namespace ExoticS4.ArcGroup

variable {R : Type*} [CommRing R]

private theorem mem_of_topLeft_one (H : Subgroup SL(2, R))
    (h : ∀ (i j : Fin 2) (hij : i ≠ j) (x : R),
      SpecialLinearGroup.transvection hij x ∈ H)
    (g : SL(2, R)) (hg : g 0 0 = 1) : g ∈ H := by
  have hd : g 1 1 = g 1 0 * g 0 1 + 1 := by
    have hdet := g.property
    rw [Matrix.det_fin_two] at hdet
    change g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 at hdet
    rw [hg] at hdet
    linear_combination hdet
  have heq : g = SpecialLinearGroup.transvection (i := (1 : Fin 2)) one_ne_zero (g 1 0) *
      SpecialLinearGroup.transvection (i := (0 : Fin 2)) zero_ne_one (g 0 1) := by
    refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
    fin_cases i <;> fin_cases j <;>
      simp [SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.one_apply, Matrix.single_apply, hg, hd]
  rw [heq]
  exact H.mul_mem (h _ _ _ _) (h _ _ _ _)

/-- Over a commutative local ring, upper and lower transvections generate `SL₂`. -/
theorem eq_top_of_transvections [IsLocalRing R] (H : Subgroup SL(2, R))
    (h : ∀ (i j : Fin 2) (hij : i ≠ j) (x : R),
      SpecialLinearGroup.transvection hij x ∈ H) : H = ⊤ := by
  have of_lower_unit (g : SL(2, R)) (hc : IsUnit (g 1 0)) : g ∈ H := by
    obtain ⟨u, hu⟩ := hc
    let t := (1 - g 0 0) * (↑u⁻¹ : R)
    apply (H.mul_mem_cancel_left (h 0 1 zero_ne_one t)).mp
    apply mem_of_topLeft_one H h
    change (Matrix.transvection (0 : Fin 2) 1 t * g.val : Matrix (Fin 2) (Fin 2) R) 0 0 = 1
    rw [Matrix.transvection_mul_apply_same]
    change g 0 0 + ((1 - g 0 0) * (↑u⁻¹ : R)) * g 1 0 = 1
    simp [← hu, mul_assoc]
  apply top_unique
  intro g _
  obtain ⟨a, b, hab⟩ := g.isCoprime_col 0
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hab with ha | hb
  · obtain ⟨u, hu⟩ := isUnit_of_mul_isUnit_right ha
    let t := (1 - g 1 0) * (↑u⁻¹ : R)
    apply (H.mul_mem_cancel_left (h 1 0 one_ne_zero t)).mp
    apply of_lower_unit
    change IsUnit ((Matrix.transvection (1 : Fin 2) 0 t * g.val : Matrix (Fin 2) (Fin 2) R) 1 0)
    rw [Matrix.transvection_mul_apply_same]
    change IsUnit (g 1 0 + ((1 - g 1 0) * (↑u⁻¹ : R)) * g 0 0)
    have hp : g 1 0 + ((1 - g 1 0) * (↑u⁻¹ : R)) * g 0 0 = 1 := by
      simp [← hu, mul_assoc]
    rw [hp]
    exact isUnit_one
  · exact of_lower_unit g (isUnit_of_mul_isUnit_right hb)

/-- In the positive jet of order `N`, root elements with a single coefficient
in degrees `0,…,N-1` generate the determinant-one group (X §7, III.9). -/
theorem eq_top_of_jet_monomial_transvections [IsLocalRing R] (N : ℕ) [NeZero N]
    (H : Subgroup SL(2, AdjoinRoot (Polynomial.X ^ N : R[X])))
    (h : ∀ (i j : Fin 2) (hij : i ≠ j) (a : R) (n : ℕ), n < N →
      SpecialLinearGroup.transvection hij
        (AdjoinRoot.of _ a * AdjoinRoot.root (Polynomial.X ^ N : R[X]) ^ n) ∈ H) :
    H = ⊤ := by
  apply eq_top_of_transvections
  intro i j hij x
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, SpecialLinearGroup.transvection_add]
    exact H.mul_mem hp hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    by_cases hn : n < N
    · exact h i j hij a n hn
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hn)
      have hN : AdjoinRoot.root (Polynomial.X ^ N : R[X]) ^ N = 0 := by
        rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]
      simp [pow_add, hN]

/-- Entrywise reduction of an invertible two-by-two arc matrix to order `N`. -/
noncomputable def matrixJet (R : Type*) [CommRing R] (N : ℕ) :
    GL (Fin 2) R⟦X⟧ →* GL (Fin 2) (AdjoinRoot (Polynomial.X ^ N : R[X])) :=
  GeneralLinearGroup.map (PowerSeries.jet R N).toRingHom

/-- In the entrywise formulation of III.9, every target arc with determinant realized by
`ν` is attained to order `N` once the finite-jet image contains the monomial root groups.
Apply this to the composite of `AnnularTheory.nu` with the constant-determinant inclusion. -/
theorem exists_trunc_eq_of_jet_monomial_images [IsLocalRing R] {G : Type*} [Group G]
    (N : ℕ) [NeZero N] (ν : G →* GL (Fin 2) R⟦X⟧)
    (hroot : ∀ (i j : Fin 2) (hij : i ≠ j) (a : R) (n : ℕ), n < N →
      SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij
        (AdjoinRoot.of _ a * AdjoinRoot.root (Polynomial.X ^ N : R[X]) ^ n)) ∈
        ((matrixJet R N).comp ν).range)
    (g : GL (Fin 2) R⟦X⟧) (hdet : ∃ b, GeneralLinearGroup.det (ν b) = GeneralLinearGroup.det g) :
    ∃ x : G, ∀ i j, PowerSeries.trunc N ((ν x) i j) = PowerSeries.trunc N (g i j) := by
  let φ := (matrixJet R N).comp ν
  have hSL := eq_top_of_jet_monomial_transvections N (φ.range.comap SpecialLinearGroup.toGL) hroot
  have hker : GeneralLinearGroup.det.ker ≤ φ.range := by
    rw [← SpecialLinearGroup.range_toGL_eq_ker_det]
    rintro _ ⟨s, rfl⟩
    exact show s ∈ φ.range.comap SpecialLinearGroup.toGL from hSL ▸ Subgroup.mem_top s
  obtain ⟨b, hb⟩ := hdet
  have hb' : GeneralLinearGroup.det (φ b) = GeneralLinearGroup.det (matrixJet R N g) := by
    simp only [φ, matrixJet, MonoidHom.comp_apply, GeneralLinearGroup.map_det, hb]
  have hg : matrixJet R N g * (φ b)⁻¹ ∈ GeneralLinearGroup.det.ker := by
    simp [MonoidHom.mem_ker, hb']
  have hbmem : φ b ∈ φ.range := ⟨b, rfl⟩
  obtain ⟨x, hx⟩ := (φ.range.mul_mem_cancel_right (φ.range.inv_mem hbmem)).mp (hker hg)
  refine ⟨x, fun i j ↦ ?_⟩
  have hij := congrArg (fun M ↦ M i j) hx
  change PowerSeries.jet R N ((ν x) i j) = PowerSeries.jet R N (g i j) at hij
  ext d
  simp only [PowerSeries.coeff_trunc]
  split_ifs with hd
  · exact PowerSeries.jet_eq_jet_iff.mp hij d hd
  · rfl

end ExoticS4.ArcGroup
