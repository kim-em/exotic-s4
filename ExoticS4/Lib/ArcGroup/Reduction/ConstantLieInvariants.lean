/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.FiniteConjugationTangent
public import ExoticS4.Lib.ArcGroup.Reduction.CurrentRelativeCochains
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Tactic.Module
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection

/-!
# Constant Lie invariance of the finite arc comparison

For X Lemma 7.9 (lines 4830–4913), apply the all-degree comparison to
Hochschild cochains whose pullback to the arc kernel is rationally fixed.
The two root conjugations act quadratically on each current argument.
The linear coefficient of the cochain value gives the Lie derivative.
Their Lie bracket supplies the third constant direction.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti WithConv LieAlgebra.SpecialLinear Polynomial
open scoped TensorProduct Polynomial BigOperators
open TauCeti.LieModule.Cohomology

namespace ExoticS4.ArcGroup.Reduction

open Unipotent

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

/-- Evaluating a multilinear form on quadratic polynomial inputs gives a polynomial in
the common parameter. -/
private def quadraticInputPolynomial :
    (n : ℕ) → ((Fin n → V) →ₘₗ[k] k) → (Fin n → Fin 3 → V) → k[X]
  | 0, f, _ => C (f Fin.elim0)
  | n + 1, f, z => ∑ j : Fin 3, X ^ (j : ℕ) *
      quadraticInputPolynomial n (f.curryLeft (z 0 j)) (Fin.tail z)

private theorem quadraticInputPolynomial_eval {n : ℕ}
    (f : (Fin n → V) →ₘₗ[k] k) (z : Fin n → Fin 3 → V) (t : k) :
    (quadraticInputPolynomial n f z).eval t = f (fun i => ∑ j : Fin 3, t ^ (j : ℕ) • z i j) := by
  induction n with
  | zero =>
    rw [quadraticInputPolynomial, eval_C]
    congr 1
    exact funext fun i => i.elim0
  | succ n ih =>
    rw [quadraticInputPolynomial, ← coe_evalRingHom, map_sum]
    simp only [coe_evalRingHom, eval_mul, eval_pow, eval_X, ih]
    let v : Fin (n + 1) → V := fun i => ∑ j : Fin 3, t ^ (j : ℕ) • z i j
    change (∑ j : Fin 3, t ^ (j : ℕ) * f.curryLeft (z 0 j) (Fin.tail v)) = f v
    have h := (f.curryLeft_apply (v 0) (Fin.tail v)).trans (congrArg f (Fin.cons_self_tail v))
    rw [← h]
    change _ = f.curryLeft (∑ j : Fin 3, t ^ (j : ℕ) • z 0 j) (Fin.tail v)
    simp [map_sum, map_smul, smul_eq_mul]

private theorem quadraticInputPolynomial_coeff_zero {n : ℕ}
    (f : (Fin n → V) →ₘₗ[k] k) (z : Fin n → Fin 3 → V) :
    (quadraticInputPolynomial n f z).coeff 0 = f (fun i => z i 0) := by
  rw [coeff_zero_eq_eval_zero, quadraticInputPolynomial_eval]
  congr 1
  funext i
  simp [Fin.sum_univ_three]

private theorem quadraticInputPolynomial_coeff_one {n : ℕ}
    (f : (Fin n → V) →ₘₗ[k] k) (z : Fin n → Fin 3 → V) :
    (quadraticInputPolynomial n f z).coeff 1 =
      ∑ i, f (Function.update (fun j => z j 0) i (z i 1)) := by
  induction n with
  | zero => simp [quadraticInputPolynomial]
  | succ n ih =>
    rw [quadraticInputPolynomial, Fin.sum_univ_three, coeff_add, coeff_add]
    change ((X ^ 0 * _ : k[X]).coeff 1 + (X ^ 1 * _ : k[X]).coeff 1 +
      (X ^ 2 * _ : k[X]).coeff 1) = _
    simp only [coeff_X_pow_mul', Nat.zero_le, Nat.le_refl, Nat.sub_zero, Nat.sub_self, ↓reduceIte,
      show ¬ 2 ≤ 1 by decide, add_zero, ih,
      quadraticInputPolynomial_coeff_zero, MultilinearMap.curryLeft_apply, Fin.sum_univ_succ]
    rw [add_comm]
    have hv : Fin.cons (z 0 0) (fun i => Fin.tail z i 0) = fun j => z j 0 := by
      funext i
      cases i using Fin.cases <;> simp [Fin.tail]
    congr 1
    · apply congrArg f
      rw [← hv, Fin.update_cons_zero]
    · apply Finset.sum_congr rfl
      intro i _
      apply congrArg f
      rw [← hv, Fin.cons_update]
      rfl

/-- If the value of a multilinear form along quadratic input paths is constant,
its sum with a linear coefficient substituted in one argument at a time is zero. -/
private theorem multilinear_firstCoefficient_eq_zero [Infinite k] {n : ℕ}
    (f : (Fin n → V) →ₘₗ[k] k) (z : Fin n → Fin 3 → V) (c : k)
    (h : ∀ t : k, f (fun i => ∑ j : Fin 3, t ^ (j : ℕ) • z i j) = c) :
    (∑ i, f (Function.update (fun j => z j 0) i (z i 1))) = 0 := by
  have hp : quadraticInputPolynomial n f z = C c := Polynomial.funext fun t => by
    rw [quadraticInputPolynomial_eval, h, eval_C]
  rw [← quadraticInputPolynomial_coeff_one, hp, coeff_C]
  rfl


section Roots

variable (k : Type) [Field k] (N : ℕ)

local notation "Q" => TruncatedJetRing k N
local notation "I" => PositiveCurrentJet k N
local notation "G" => LieHom.range (currentJetConstantSection k N)
local notation "SL2" => sl (Fin 2) k
local notation "Matrices" => Matrix (Fin 2) (Fin 2) Q

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The constant section expressed as a map from the rank-two Lie algebra. -/
private def constantLieMap : SL2 →ₗ⁅k⁆ G :=
  (currentJetConstantSection k N).rangeRestrict.comp (firstCurrentLieEquiv k).symm.toLieHom

private theorem constantLieMap_val (z : SL2) :
    (constantLieMap k N z).val = currentJetConstantMode k N z := by
  change currentJetConstantMode k N (firstCurrentLieEquiv k ((firstCurrentLieEquiv k).symm z)) = _
  rw [LieEquiv.apply_symm_apply]

/-- The embedding of the positive current ideal into truncated matrices. -/
private def positiveMatrix : I →ₗ[k] Matrices :=
  (sl2Over k Q).toSubmodule.subtype.comp
    ((currentJetMatrixEquiv k N).toLinearMap.comp (PositiveCurrentJet k N).toSubmodule.subtype)

private theorem positiveMatrix_injective : Function.Injective (positiveMatrix k N) :=
  Subtype.val_injective.comp ((currentJetMatrixEquiv k N).injective.comp Subtype.val_injective)

private theorem positiveMatrix_eq (v : I) :
    positiveMatrix k N v = ((positiveCurrentJetMatrixEquiv k N v).val : Matrices) :=
  rfl

private theorem positiveMatrix_lie (x : CurrentJet k (N + 1)) (v : I) :
    positiveMatrix k N ⁅x, v⁆ =
      ⁅(currentJetMatrixEquiv k N x : Matrices), positiveMatrix k N v⁆ := by
  change ((currentJetMatrixEquiv k N ⁅x, v.val⁆ : sl2Over k Q) : Matrices) = _
  rw [(currentJetMatrixEquiv k N).map_lie, LieSubalgebra.coe_bracket]
  rfl

private theorem currentJetRoot_matrix {i j : Fin 2} (hij : i ≠ j) :
    (currentJetMatrixEquiv k N
      (constantLieMap k N (LieAlgebra.SpecialLinear.single i j hij (1 : k))).val : Matrices) =
        Matrix.single i j (1 : Q) := by
  rw [constantLieMap_val, currentJetConstantMode_apply,
    show (1 : k[X]) = Polynomial.monomial 0 1 by simp]
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · erw [← slFinTwoBasis_zero, currentJetMatrixEquiv_mode, pow_zero, one_smul,
      slFinTwoBasis_zero]
    rfl
  · erw [← slFinTwoBasis_one, currentJetMatrixEquiv_mode, pow_zero, one_smul,
      slFinTwoBasis_one]
    rfl
  · exact (hij rfl).elim

variable [CharZero k]

private theorem rootConj_quadratic (e m : Matrices) (he : e * e = 0) (t : k) :
    (1 + t • e) * m * (1 - t • e) =
      m + t • ⁅e, m⁆ + t ^ 2 • ((2 : k)⁻¹ • ⁅e, ⁅e, m⁆⁆) := by
  have h : ⁅e, ⁅e, m⁆⁆ = -(2 : k) • (e * m * e) := by
    change e * (e * m - m * e) - (e * m - m * e) * e = _
    rw [mul_sub, sub_mul, ← mul_assoc e e m, mul_assoc m e e, he, zero_mul, mul_zero,
      ← mul_assoc e m e]
    module
  rw [h, neg_smul, smul_neg, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  change (1 + t • e) * m * (1 - t • e) = m + t • (e * m - m * e) + t ^ 2 • -(e * m * e)
  simp only [mul_sub, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    pow_two, smul_neg, smul_sub, smul_add, smul_smul]
  abel

/-- Invariance under the two root conjugations forces the constant Lie algebra
to annihilate the alternating form. -/
private theorem constantLie_invariant_of_transvection {n : ℕ}
    (β : I [⋀^Fin n]→ₗ[k] Coeff k)
    (h : ∀ (i j : Fin 2) (_ : i ≠ j) (t : k) (v : Fin n → I), ∃ u : Fin n → I,
      β u = β v ∧ ∀ a,
        positiveMatrix k N (u a) =
          (1 + t • Matrix.single i j (1 : Q)) * positiveMatrix k N (v a) *
            (1 - t • Matrix.single i j (1 : Q))) :
    β ∈ LieModule.maxTrivSubmodule k G (I [⋀^Fin n]→ₗ[k] Coeff k) := by
  have hroot (i j : Fin 2) (hij : i ≠ j) :
      ⁅constantLieMap k N (LieAlgebra.SpecialLinear.single i j hij (1 : k)), β⁆ = 0 := by
    let y := constantLieMap k N (LieAlgebra.SpecialLinear.single i j hij (1 : k))
    let e : Matrices := Matrix.single i j 1
    have he : e * e = 0 := Matrix.single_mul_single_of_ne _ _ _ _ hij.symm _
    apply AlternatingMap.ext
    intro v
    change ⁅y, β⁆ v = 0
    rw [LieSubalgebra.coe_bracket_of_module, AlternatingMap.lie_apply,
      LieModule.IsTrivial.trivial, zero_sub, neg_eq_zero]
    let z : Fin n → Fin 3 → I := fun a =>
      ![v a, ⁅y.val, v a⁆, (2 : k)⁻¹ • ⁅y.val, ⁅y.val, v a⁆⁆]
    let f : (Fin n → I) →ₘₗ[k] k :=
      (show Coeff k →ₗ[k] k from LinearMap.id).compMultilinearMap β.toMultilinearMap
    have hf (t : k) : f (fun a => ∑ b : Fin 3, t ^ (b : ℕ) • z a b) = β v := by
      obtain ⟨u, hu, hmat⟩ := h i j hij t v
      suffices (fun a => ∑ b : Fin 3, t ^ (b : ℕ) • z a b) = u by rwa [this]
      funext a
      apply positiveMatrix_injective k N
      rw [hmat a, rootConj_quadratic k N e _ he]
      simp [Fin.sum_univ_three, z, positiveMatrix_lie, y, currentJetRoot_matrix, e]
    exact multilinear_firstCoefficient_eq_zero f z (β v) hf
  let φ := constantLieMap k N
  have h0 : ⁅φ (slFinTwoBasis k 0), β⁆ = 0 := by simpa [φ] using hroot 0 1 zero_ne_one
  have h1 : ⁅φ (slFinTwoBasis k 1), β⁆ = 0 := by simpa [φ] using hroot 1 0 one_ne_zero
  have h2 : ⁅φ (slFinTwoBasis k 2), β⁆ = 0 := by
    rw [← lie_slFinTwoBasis_zero_one, φ.map_lie, lie_lie, h0, h1, lie_zero, lie_zero, sub_zero]
  have hspan (z : SL2) : ⁅φ z, β⁆ = 0 := by
    rw [← (slFinTwoBasis k).sum_repr z, map_sum]
    simp only [sum_lie, map_smul, smul_lie]
    rw [Fin.sum_univ_three, h0, h1, h2]
    simp only [smul_zero, add_zero]
  apply (LieModule.mem_maxTrivSubmodule k G _ _).mpr
  intro y
  obtain ⟨z, rfl⟩ := ((currentJetConstantSection k N).surjective_rangeRestrict.comp
    (firstCurrentLieEquiv k).symm.surjective) y
  exact hspan z


attribute [local instance] Comodule.trivial

local notation "SL" => SpecialLinear.coordinateHopfAlgebra k 2
local notation "PGL" => ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k

variable {H : Type} [CommRing H] [HopfAlgebra k H] [Algebra.FormallySmooth k H]

local notation "JetKernel" => jetKernelHopfAlgebra k H N
local notation "Tangent" => TangentLie k JetKernel
local notation "Values" => TangentScalarModule k JetKernel

/-- Transport the canonical finite comparison through the positive-current equivalence. -/
def jetTangentCEPositiveCochain (e : Tangent ≃ₗ⁅k⁆ I) (n : ℕ)
    (z : Comodule.Cohomology.cochains k JetKernel k n) : I [⋀^Fin n]→ₗ[k] Coeff k :=
  cochainMap (show Values →ₗ[k] Coeff k from LinearMap.id) e.symm.toLieHom n
    ((hochschildToTangentCE k JetKernel).f n z)

/-- Ordinary invariance of the original cochain after arc pullback. -/
abbrev JetCochainArcFixed {n : ℕ} (z : Comodule.Cohomology.cochains k JetKernel k n) : Prop :=
  trivialCochainsMap (kernelJetPullback k H N) n z ∈ Comodule.fixedSubcomodule k H
    (SplitInduced.kernelCochainTerm (arcEvaluationHom k H) (constantArcHom k H)
      (arcSplitting k H) n)

omit [CharZero k] [Algebra.FormallySmooth k H] in
/-- The finite Hochschild cochain of an invariant arc weight has fixed arc pullback. -/
theorem fixedJetWeightCochain_arcFixed (w n : ℕ) (x : (fixedJetWeightComplex k H N w).X n) :
    let i := rotationWeightInclusion (fixedArcKernelCochainRescale k H 2) w ≫
      fixedArcKernelInclusion k H
    let j := trivialCochainComplexMap (kernelJetPullback k H N)
    JetCochainArcFixed k N ((pullback.snd i j).f n x) := by
  dsimp only
  let i := rotationWeightInclusion (fixedArcKernelCochainRescale k H 2) w ≫
    fixedArcKernelInclusion k H
  let j := trivialCochainComplexMap (kernelJetPullback k H N)
  let y := (pullback.fst i j).f n x
  have h : y.val.val = trivialCochainsMap (kernelJetPullback k H N) n ((pullback.snd i j).f n x) :=
    DFunLike.congr_fun
      (congrArg (fun f ↦ (f.f n).hom) (pullback.condition (f := i) (g := j))) x
  change trivialCochainsMap (kernelJetPullback k H N) n ((pullback.snd i j).f n x) ∈
    Comodule.fixedSubcomodule k H (SplitInduced.kernelCochainTerm (arcEvaluationHom k H)
      (constantArcHom k H) (arcSplitting k H) n)
  rw [← h]
  exact y.val.property

private theorem positiveCE_lie_invariant (e : Tangent ≃ₗ⁅k⁆ I)
    (a : WithConv (SL →ₐ[k] k) → WithConv (H →ₐ[k] k))
    (ha : ∀ (g : WithConv (SL →ₐ[k] k)) (d : Tangent),
      let m := Matrix.SpecialLinearGroup.map (algebraMap k Q)
        (SpecialLinear.pointsMulEquiv (R := k) (A := k) 2 g)
      positiveMatrix k N
        (e (derivationCompLieHom (B := k) (jetKernelConjugation k H N (a g)) d)) =
        ((m⁻¹ : Matrix.SpecialLinearGroup (Fin 2) Q) : Matrices) *
          positiveMatrix k N (e d) * m)
    {n : ℕ} (z : Comodule.Cohomology.cochains k JetKernel k n)
    (hz : JetCochainArcFixed k N z) :
    jetTangentCEPositiveCochain k N e n z ∈
      LieModule.maxTrivSubmodule k G (I [⋀^Fin n]→ₗ[k] Coeff k) := by
  apply constantLie_invariant_of_transvection k N
  intro i j hij t v
  let p := SpecialLinear.pointsMulEquiv (R := k) (A := k) 2
  let g := p.symm (Matrix.SpecialLinearGroup.transvection hij (-t))
  let τ := derivationCompLieHom (B := k) (jetKernelConjugation k H N (a g))
  let u : Fin n → I := fun b => e (τ (e.symm (v b)))
  refine ⟨u, ?_, ?_⟩
  · have h := jetTangentCE_conjugation_eq_of_fixed_pullback k H N (a g) n z hz (e.symm ∘ v)
    let β : Tangent [⋀^Fin n]→ₗ[k] Values := (hochschildToTangentCE k JetKernel).f n z
    have hp (r : Fin n → I) :
        jetTangentCEPositiveCochain k N e n z r = (β (e.symm ∘ r) : Coeff k) :=
      cochainMap_apply (show Values →ₗ[k] Coeff k from LinearMap.id) e.symm.toLieHom β r
    have hu : e.symm ∘ u = τ ∘ (e.symm ∘ v) :=
      funext fun b => e.symm_apply_apply (τ (e.symm (v b)))
    rw [hp u, hp v, hu]
    exact h
  · intro b
    let m := Matrix.SpecialLinearGroup.map (algebraMap k Q) (p g)
    have hm : m = Matrix.SpecialLinearGroup.transvection hij (algebraMap k Q (-t)) := by
      rw [show m = Matrix.SpecialLinearGroup.map (algebraMap k Q) (p (p.symm _)) from rfl,
        p.apply_symm_apply, Matrix.SpecialLinearGroup.map_transvection]
    have hpos (s : k) :
        ((Matrix.SpecialLinearGroup.transvection hij (algebraMap k Q s) :
          Matrix.SpecialLinearGroup (Fin 2) Q) : Matrices) =
          1 + s • Matrix.single i j (1 : Q) := by
      rw [Matrix.SpecialLinearGroup.transvection_coe]
      congr 1
      ext r c
      by_cases hi : r = i <;> by_cases hj : c = j <;>
        simp [Matrix.single_apply, hi, hj, Algebra.smul_def]
    change positiveMatrix k N (e (τ (e.symm (v b)))) = _
    rw [ha g (e.symm (v b)), e.apply_symm_apply]
    change (↑m⁻¹ : Matrices) * positiveMatrix k N (v b) * (↑m : Matrices) = _
    rw [hm, Matrix.SpecialLinearGroup.transvection_inv, ← map_neg, neg_neg, hpos, hpos,
      neg_smul, sub_eq_add_neg]

/-- The all-degree SL₂ comparison takes arc-invariant cochains to
positive-current cochains annihilated by the constant Lie algebra. -/
theorem sl2JetTangentCE_lie_invariant {n : ℕ}
    (z : Comodule.Cohomology.cochains k (SL2JetKernel k N) k n)
    (hz : JetCochainArcFixed k N z) :
    jetTangentCEPositiveCochain k N (sl2JetKernelLieEquivPositiveCurrent k N) n z ∈
      LieModule.maxTrivSubmodule k G (I [⋀^Fin n]→ₗ[k] Coeff k) := by
  apply positiveCE_lie_invariant k N (sl2JetKernelLieEquivPositiveCurrent k N) id ?_ z hz
  intro g d
  simpa only [positiveMatrix_eq, sl2JetKernelLieEquivPositiveCurrent, LieEquiv.trans_apply,
    LieEquiv.apply_symm_apply, id_eq] using
    sl2JetKernelLieEquivPositiveMatrices_conjugation k N g d

/-- The all-degree PGL₂ comparison takes arc-invariant cochains to
positive-current cochains annihilated by the constant Lie algebra. -/
theorem pgl2JetTangentCE_lie_invariant {n : ℕ}
    (z : Comodule.Cohomology.cochains k (PGL2JetKernel k N) k n)
    (hz : JetCochainArcFixed k N z) :
    jetTangentCEPositiveCochain k N (pgl2JetKernelLieEquivPositiveCurrent k N) n z ∈
      LieModule.maxTrivSubmodule k G (I [⋀^Fin n]→ₗ[k] Coeff k) := by
  refine positiveCE_lie_invariant k N (pgl2JetKernelLieEquivPositiveCurrent k N)
    (BialgHom.mapDomain (SpecialLinear.conjugationMap 2 k).hom) ?_ z hz
  intro g d
  simpa only [positiveMatrix_eq, pgl2JetKernelLieEquivPositiveCurrent, LieEquiv.trans_apply,
    LieEquiv.apply_symm_apply] using
    pgl2JetKernelLieEquivPositiveMatrices_conjugation k N g d

end Roots

end ExoticS4.ArcGroup.Reduction
