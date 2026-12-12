module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Dual-number points at the first rotation weight

A functional on the weight-one part of a positively graded coordinate algebra defines a
point supported in weights zero and one. This extracts the first moving-wire coefficient
of the reconstructed annular group (X lines 4294–4314, 4355–4374, 4399–4470).
-/

@[expose] public section

noncomputable section

open DirectSum TrivSqZeroExt

namespace ExoticS4.Annular

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
variable (grade : ℕ → Submodule k A) [GradedAlgebra grade]

private theorem weightOne_mul (a b : A) :
    (decompose grade (a * b) 1 : A) =
      (decompose grade a 0 : A) * (decompose grade b 1 : A) +
      (decompose grade a 1 : A) * (decompose grade b 0 : A) := by
  rw [decompose_mul, coe_mul_apply_eq_sum_antidiagonal]
  simp [Finset.Nat.antidiagonal_succ]

private theorem component_eq_zero_of_mem {a : A} {i j : ℕ} (ha : a ∈ grade i) (hij : i ≠ j) :
    decompose grade a j = 0 :=
  Subtype.ext (decompose_of_mem_ne grade ha hij)

variable (e : A →ₐ[k] k)
variable (scalarWeightZero : ∀ a : grade 0, (a : A) = algebraMap k A (e a))

include scalarWeightZero in
private theorem weightOne_mul_smul (a b : A) :
    decompose grade (a * b) 1 =
      e (decompose grade a 0) • decompose grade b 1 +
      e (decompose grade b 0) • decompose grade a 1 := by
  apply Subtype.ext
  simpa only [Submodule.coe_add, Submodule.coe_smul, Algebra.smul_def, ← scalarWeightZero,
    mul_comm (decompose grade b 0 : A)] using weightOne_mul grade a b

/-- A functional on rotation weight one defines a dual-number point of a positively graded
coordinate algebra whose weight zero is scalar (X lines 4308–4314, 4399–4405).
In the annular application the functional is pulled back along the first-wire-coefficient
isomorphism of Lemma 7.4. -/
def firstJetPoint (functional : grade 1 →ₗ[k] k) : A →ₐ[k] DualNumber k where
  toFun a := ⟨e (decompose grade a 0), functional (decompose grade a 1)⟩
  map_zero' := TrivSqZeroExt.ext
    (by simp [decompose_zero]) (by simp [decompose_zero])
  map_one' := TrivSqZeroExt.ext
    ((congrArg e (decompose_of_mem_same grade (SetLike.GradedOne.one_mem (A := grade)))).trans
      (map_one e))
    (by simp only [component_eq_zero_of_mem grade (SetLike.GradedOne.one_mem (A := grade))
      (by decide : (0 : ℕ) ≠ 1), map_zero]; rfl)
  map_add' a b := TrivSqZeroExt.ext
    (by simp only [decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add]; rfl)
    (by simp only [decompose_add, DirectSum.add_apply, map_add]; rfl)
  map_mul' a b := TrivSqZeroExt.ext
    (show e (GradedRing.projZeroRingHom grade (a * b)) =
        e (GradedRing.projZeroRingHom grade a) * e (GradedRing.projZeroRingHom grade b) by
      rw [map_mul, map_mul])
    (show functional (decompose grade (a * b) 1) =
        e (decompose grade a 0) * functional (decompose grade b 1) +
        functional (decompose grade a 1) * e (decompose grade b 0) by
      simp only [weightOne_mul_smul grade e scalarWeightZero, map_add, map_smul, smul_eq_mul,
        mul_comm (e (decompose grade b 0))])
  commutes' r := TrivSqZeroExt.ext
    ((congrArg e (decompose_of_mem_same grade (SetLike.algebraMap_mem_graded grade r))).trans
      (e.commutes r))
    (by simp only [component_eq_zero_of_mem grade (SetLike.algebraMap_mem_graded grade r)
      (by decide : (0 : ℕ) ≠ 1), map_zero, algebraMap_eq_inl, snd_inl]; rfl)

/-- At the first positive rotation weight the evaluated coefficient is purely infinitesimal
(X lines 4399–4405). -/
theorem firstJetPoint_apply_weightOne (functional : grade 1 →ₗ[k] k) (a : grade 1) :
    firstJetPoint grade e scalarWeightZero functional a = inr (functional a) :=
  TrivSqZeroExt.ext
    ((congrArg e (decompose_of_mem_ne grade a.property (by decide : (1 : ℕ) ≠ 0))).trans
      (map_zero e))
    (by change functional (decompose grade (a : A) 1) = functional a
        rw [decompose_coe, of_eq_same])

/-- The point defined by the first moving-wire coefficient kills all higher-weight
coefficients (X lines 4365–4370, 4956–4959). -/
theorem firstJetPoint_apply_higherWeight (functional : grade 1 →ₗ[k] k) {n : ℕ}
    (hn : 1 < n) (a : grade n) :
    firstJetPoint grade e scalarWeightZero functional a = 0 :=
  TrivSqZeroExt.ext
    ((congrArg e (decompose_of_mem_ne grade a.property
      (Nat.ne_of_gt (Nat.zero_lt_of_lt hn)))).trans (map_zero e))
    (by change functional (decompose grade (a : A) 1) = 0
        rw [component_eq_zero_of_mem grade a.property (Nat.ne_of_gt hn), map_zero])

end ExoticS4.Annular
