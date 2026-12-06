module

public import ExoticS4.Lib.ArcGroup.ElementaryJets
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.Algebra.Group.Commutator
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Nilpotent.Sqrt

/-!
# Normal generation by the constant torus at finite jet order

For the kernel argument of X §7 (lines 4809–4826), the commutator with
`diag(λ,λ⁻¹)` multiplies an upper root parameter by `λ²-1`. When that
factor is invertible, the diagonal normally generates the image of
`SL₂(R)` in `PGL₂(R)` for a commutative local ring `R`. This image is
the whole projective group precisely when every unit is a square.
For a finite jet over an algebraically closed field with two invertible,
we prove this condition by taking a square root of the constant term and
then of a unipotent element.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped MatrixGroups Polynomial PowerSeries commutatorElement

namespace ExoticS4.ArcGroup

variable {R : Type*} [CommRing R]

/-- The determinant-one diagonal element of the rank-two torus. -/
def torusDiagonal (u : Rˣ) : SL(2, R) :=
  ⟨!![(u : R), 0; 0, (↑u⁻¹ : R)], by simp⟩

private lemma torusDiagonal_inv (u : Rˣ) : (torusDiagonal u)⁻¹ = torusDiagonal u⁻¹ := by
  apply inv_eq_of_mul_eq_one_left
  apply Subtype.ext
  change !![(↑u⁻¹ : R), 0; 0, (↑(u⁻¹)⁻¹ : R)] * !![(u : R), 0; 0, (↑u⁻¹ : R)] = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private abbrev upperRoot (t : R) : SL(2, R) :=
  SpecialLinearGroup.transvection (i := (0 : Fin 2)) zero_ne_one t

private abbrev lowerRoot (t : R) : SL(2, R) :=
  SpecialLinearGroup.transvection (i := (1 : Fin 2)) one_ne_zero t

private lemma upperRoot_val (t : R) : (upperRoot t).val = !![1, t; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperRoot, SpecialLinearGroup.transvection_coe]

private lemma lowerRoot_val (t : R) : (lowerRoot t).val = !![1, 0; t, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerRoot, SpecialLinearGroup.transvection_coe]

/-- Commuting a diagonal with an upper root multiplies its coefficient by `λ²-1`. -/
theorem commutator_torusDiagonal_upper (u : Rˣ) (t : R) :
    ⁅torusDiagonal u, SpecialLinearGroup.transvection (i := (0 : Fin 2)) zero_ne_one t⁆ =
      SpecialLinearGroup.transvection (i := (0 : Fin 2)) zero_ne_one (((u : R) ^ 2 - 1) * t) := by
  rw [commutatorElement_def, torusDiagonal_inv, SpecialLinearGroup.transvection_inv]
  apply Subtype.ext
  change !![(u : R), 0; 0, (↑u⁻¹ : R)] * (upperRoot t).val *
    !![(↑u⁻¹ : R), 0; 0, (↑(u⁻¹)⁻¹ : R)] * (upperRoot (-t)).val = (upperRoot _).val
  simp only [upperRoot_val, inv_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_two]
  ring

private lemma eq_top_of_normal_diagonal [IsLocalRing R] (H : Subgroup SL(2, R)) [hH : H.Normal]
    (u : Rˣ) (hu : IsUnit ((u : R) ^ 2 - 1)) (hD : torusDiagonal u ∈ H) : H = ⊤ := by
  have hU (a : R) : upperRoot a ∈ H := by
    obtain ⟨v, hv⟩ := hu
    let t := (↑v⁻¹ : R) * a
    have hc : ⁅torusDiagonal u, upperRoot t⁆ ∈ H := by
      simpa only [commutatorElement_def, mul_assoc] using
        H.mul_mem hD (hH.conj_mem _ (H.inv_mem hD) (upperRoot t))
    have ht : ((u : R) ^ 2 - 1) * t = a := by simp [← hv, t, ← mul_assoc]
    rwa [commutator_torusDiagonal_upper, ht] at hc
  have hL (a : R) : lowerRoot a ∈ H := by
    let w : SL(2, R) := ⟨!![0, -1; 1, 0], by simp⟩
    have hw : w * upperRoot (-a) = lowerRoot a * w := by
      apply Subtype.ext
      change !![0, -1; 1, 0] * (upperRoot (-a)).val = (lowerRoot a).val * !![0, -1; 1, 0]
      rw [upperRoot_val, lowerRoot_val]
      simp
    have h := hH.conj_mem _ (hU (-a)) w
    rwa [hw, mul_inv_cancel_right] at h
  apply eq_top_of_transvections
  intro i j hij a
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact hU a
  · exact hL a
  · exact False.elim (hij rfl)

/-- In the projective group over a local ring the normal closure of a diagonal
with `λ²-1` invertible is exactly the image of the determinant-one matrices. -/
theorem projective_normalClosure_diagonal [IsLocalRing R] (u : Rˣ) (hu : IsUnit ((u : R) ^ 2 - 1)) :
    Subgroup.normalClosure {SpecialLinearGroup.toPGL (torusDiagonal u)} =
      (SpecialLinearGroup.toPGL : SL(2, R) →* PGL(Fin 2, R)).range := by
  let π := (SpecialLinearGroup.toPGL : SL(2, R) →* PGL(Fin 2, R))
  let H := Subgroup.normalClosure {π (torusDiagonal u)}
  have : π.range.Normal := by
    change (ProjGenLinGroup.mk.comp SpecialLinearGroup.toGL).range.Normal
    rw [MonoidHom.range_comp, SpecialLinearGroup.range_toGL_eq_ker_det]
    exact (inferInstance : GeneralLinearGroup.det.ker.Normal).map _ ProjGenLinGroup.mk_surjective
  change H = π.range
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    exact Set.singleton_subset_iff.mpr ⟨torusDiagonal u, rfl⟩
  · have htop : H.comap π = ⊤ := eq_top_of_normal_diagonal _ u hu
        (Subgroup.subset_normalClosure (Set.mem_singleton _))
    rintro _ ⟨g, rfl⟩
    exact show g ∈ H.comap π from htop ▸ Subgroup.mem_top g

/-- The projective diagonal normally generates the entire projective group
exactly when units admit square roots. -/
theorem projective_normalClosure_diagonal_eq_top_iff [IsLocalRing R] (u : Rˣ)
    (hu : IsUnit ((u : R) ^ 2 - 1)) :
    Subgroup.normalClosure {SpecialLinearGroup.toPGL (torusDiagonal u)} = ⊤ ↔
      ∀ a : Rˣ, ∃ b : Rˣ, b ^ 2 = a := by
  rw [projective_normalClosure_diagonal u hu, MonoidHom.range_eq_top]
  have hsurj : Function.Surjective (SpecialLinearGroup.toPGL : SL(2, R) →* PGL(Fin 2, R)) ↔
      Function.Surjective (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := R)) := by
    constructor
    · intro h g
      obtain ⟨s, hs⟩ := h g
      exact ⟨QuotientGroup.mk s, hs⟩
    · intro h g
      obtain ⟨s, hs⟩ := h g
      induction s using QuotientGroup.induction_on with
      | H s => exact ⟨s, hs⟩
  exact hsurj.trans (by simpa using
    (ProjectiveSpecialLinearGroup.toPGL_surj_iff (n := Fin 2) (R := R)))

variable {k : Type*} [Field k]

private lemma jet_units_have_square_roots [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    (N : ℕ) [NeZero N] (u : (AdjoinRoot (Polynomial.X ^ N : k[X]))ˣ) :
    ∃ b, b ^ 2 = u := by
  let ψ := PowerSeries.jet k N
  obtain ⟨f, hf⟩ := PowerSeries.jet_surjective (u : AdjoinRoot (Polynomial.X ^ N : k[X]))
  have hf' : IsUnit f :=
    (isUnit_map_iff (↑(PowerSeries.jet k N) : k⟦X⟧ →+* AdjoinRoot (Polynomial.X ^ N : k[X])) f).mp
      (hf ▸ u.isUnit)
  let c := PowerSeries.constantCoeff f
  have hc : c ≠ 0 := (hf'.map (PowerSeries.constantCoeff : k⟦X⟧ →+* k)).ne_zero
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq c (n := 2) (by decide)
  let v := PowerSeries.C c⁻¹ * f - 1
  have hv : PowerSeries.constantCoeff v = 0 := by simp [v, c, hc]
  have hn : IsNilpotent (ψ v) := by
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp
      ((PowerSeries.jet_mem_span_root_iff (NeZero.ne N)).mpr hv)
    obtain ⟨m, hm⟩ := TauCeti.isNilpotent_root_X_pow (R := k) N
    exact ⟨m, by change PowerSeries.jet k N v ^ m = 0; rw [hz, mul_pow, hm, zero_mul]⟩
  obtain ⟨q, hq⟩ := hn.exists_aeval_sq_eq_one_add (isUnit_iff_ne_zero.mpr h2)
  let a := ψ (PowerSeries.C r) * Polynomial.aeval (ψ v) q
  have hsq : a ^ 2 = (u : AdjoinRoot (Polynomial.X ^ N : k[X])) := by
    dsimp only [a]
    rw [mul_pow, hq, ← map_pow, ← map_pow, hr, ← hf]
    change _ = ψ f
    rw [← map_one ψ, ← map_add, ← map_mul]
    congr 1
    simp [v, ← mul_assoc, ← map_mul, hc]
  have ha : IsUnit a := isUnit_of_mul_isUnit_left (by rw [← pow_two, hsq]; exact u.isUnit)
  exact ⟨ha.unit, Units.ext (by simpa using hsq)⟩

/-- In every positive jet over an algebraically closed field with two invertible,
a single constant diagonal with `λ² ≠ 1` normally generates `PGL₂`. -/
theorem jet_projective_normalClosure_diagonal [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    (N : ℕ) [NeZero N] (u : kˣ) (hu : (u : k) ^ 2 ≠ 1) :
    Subgroup.normalClosure {SpecialLinearGroup.toPGL (torusDiagonal
      (Units.map (algebraMap k (AdjoinRoot (Polynomial.X ^ N : k[X]))).toMonoidHom u))} = ⊤ := by
  apply (projective_normalClosure_diagonal_eq_top_iff _ ?_).mpr (jet_units_have_square_roots h2 N)
  change IsUnit ((algebraMap k (AdjoinRoot (Polynomial.X ^ N : k[X]))) (u : k) ^ 2 - 1)
  simpa only [map_sub, map_pow, map_one] using
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hu)).map
      (algebraMap k (AdjoinRoot (Polynomial.X ^ N : k[X])))

/-- In the finite projective jet group of X §7, the constant diagonal torus
normally generates the group. -/
theorem jet_projective_normalClosure_constant_torus [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    (N : ℕ) [NeZero N] :
    Subgroup.normalClosure (Set.range fun u : kˣ ↦ SpecialLinearGroup.toPGL (torusDiagonal
      (Units.map (algebraMap k (AdjoinRoot (Polynomial.X ^ N : k[X]))).toMonoidHom u))) = ⊤ := by
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  let u := Units.mk0 a ha.1
  have hu : (u : k) ^ 2 ≠ 1 := by
    change a ^ 2 ≠ 1
    intro h
    have h' : a ^ 2 = (1 : k) ^ 2 := by simpa using h
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp h').elim ha.2.1 ha.2.2
  apply top_unique
  rw [← jet_projective_normalClosure_diagonal h2 N u hu]
  exact Subgroup.normalClosure_mono (Set.singleton_subset_iff.mpr ⟨u, rfl⟩)

end ExoticS4.ArcGroup
