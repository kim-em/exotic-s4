/-
Paper X, Section 8 (Cuff Jet Splitting & Localization Assembly):
Rank-two cuff jet congruence kernels and closure-lifting tower, projective matrix kernels and
first-jet density bridge, adjoint chart / fiber descent / radial weight-one cuff splitting, and
boundary defect localization with three-cuff cohomological vanishing.
-/
module

public import ExoticS4.Paper.Handles.CuffFirstCoefficient
public import ExoticS4.Paper.Handles.CuffJetLeading
public import ExoticS4.Paper.Handles.CuffCongruence
public import ExoticS4.Paper.Handles.CuffClosureLifts
public import ExoticS4.Paper.Handles.CuffAdjointChart
public import ExoticS4.Paper.Handles.CuffConstantJet
public import ExoticS4.Paper.Handles.CuffKernelSplitting
public import ExoticS4.Paper.Handles.CuffFiberDescent
public import ExoticS4.Paper.Handles.ProjectiveCuffDensity
public import ExoticS4.Paper.Handles.ProjectiveCuffKernels
public import ExoticS4.Paper.Handles.RadialCuffSplitting
public import ExoticS4.Paper.Handles.BoundaryDefect
public import ExoticS4.Paper.Handles.BoundaryDensity
public import ExoticS4.Paper.Handles.ThreeCuffComplex
public import ExoticS4.Paper.Handles.ThreeCuffTests
import Mathlib.Tactic.Ring
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.SmoothConnected

/-!
# Cuff Jet Splitting and Localization Assembly

This module unifies the 15 handle-cuff leaf modules into four interlocking mathematical pillars
and a top-level master assembly (Paper X, Section 8, l.4721–4742, 5026–5044, 5492–5644):

1. **Rank-Two Cuff Jet Congruence Kernels & Closure-Lifting Tower**:
   - Constructs the explicit `K`-algebra equivalence
     `dualNumberEquivJetTwo : DualNumber K ≃ₐ[K] AdjoinRoot (X ^ 2 : K[X])`, bridging
     `CuffFirstCoefficient` (`cuffFirstJet_diagonalize`, `cuffFirstJet_nonzero_diagonal`)
     directly into `CuffCongruence` (`cuffSL2OfLeading`, `cuffSL2_congruence_iff`,
     `cuffSL2_jetCongruence_iff`, `cuffSL2_lift_leading`) and `CuffJetLeading`
     (`cuffJet_commutator_leading`, `cuffLeadingCoefficients`).
   - Packages Frobenius positive-jet elimination (`cuffJet_diagonal_frobenius`) with infinite-order
     diagonal-torus density (`cuffConstantTorus_dense`).
   - Proves exactness of the short sequence `0 → sl₂(K) → SL₂(J[n+1]) → SL₂(J[n])` via
     `cuffSL2OfLeading`, establishes the inductive `SL₂` surjectivity theorem
     `sl2Jet_eq_top_of_constant_and_firstDiagonal`, and wraps `CuffClosureLifts`
     (`cuffClosure_lift_of_dense`, `cuffDensity_of_reduction_and_kernel`,
     `cuffJetPairDensity_of_kernels`) into `JetClosureLiftingTower`.
2. **Projective Matrix Kernels & First-Jet Density Bridge**:
   - Upgrades `CuffConstantJet.constantFirstJet_bijective` to an algebra equivalence
     `constantFirstJetEquiv` compatible with `firstJetPointsEquiv`, `projectiveCuffPoint_toPGL`,
     and `cuffMatrixJetPoint_first`.
   - Connects `ProjectiveCuffDensity.projectiveCuffPoint_dense`,
     `CuffConstantJet.cuffMatrixJetPair_one_dense`,
     `ProjectiveCuffKernels.cuffMatrixKernels_of_diagonal` / `cuffProjectiveKernel_in_closure`,
     and `CuffKernelSplitting.cuffPairDense_of_matrixKernels` / `cuff_split_of_matrixKernels`
     into `ProjectiveCuffDensityCriteria`, deriving density at every finite jet order, full arc
     density `CuffPairDense`, and fiberwise cuff splitting from constant polynomial density plus
     a single nonzero first diagonal coefficient.
3. **Adjoint Chart, Fiber Descent & Radial Weight-One Cuff Splitting**:
   - Establishes `AdjointCuffStage R ≃ₗ[R] (Fin 3 → R)` (hence finite projective over any `R`),
     group-action functoriality of `adjointCuffTransport` and `constantCuffTransport`,
     symmetry and conjugation invariance of `PantsDivisorIsUnit`, and explicit chart-level and
     tested-module splittings via `CuffAdjointChart`, `CuffFiberDescent`, and
     `RadialCuffSplitting`.
   - Builds `HasDenseCuffFiber` constructors from projective matrix kernels, from constant
     polynomial density + first diagonal coefficient, and from finite-jet density, and lifts
     `cuff_split_of_geometricFibers` / `cuff_split_tested_of_markedFibers` to arbitrary (possibly
     non-flat) module tests.
4. **Boundary Defect Localization & Three-Cuff Cohomological Vanishing**:
   - Proves invertibility of `cuffHolonomy`, symmetry of `CuffPairDense`, and transfer of
     `cuff_split_on_fiber` / `cuff_split_of_jets` across `exists_cuffCoefficient_model` /
     `cuffCoefficientIso`.
   - Refines `ThreeCuff.retract`, `ThreeCuff.cohGE_iff`, `ThreeCuff.twoTermCohomology`, and
     `ThreeCuff.cohomology`: whenever a simultaneous difference admits a left inverse `s`,
     `(ThreeCuff.complex A B).H ≃ₗ[R] LinearMap.ker s` and `(complex A B).CohGE 1`, persisting
     under every module test `T`; also builds `TestedCuffCone` directly on `ThreeCuff.complex`.
5. **Top-Level Unifying Master Theorems**:
   - Packages all four pillars into `CuffJetSplittingLocalizationPackage` and proves the master
     end-to-end localization and three-cuff vanishing theorems.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace ExoticS4.Handles.CuffJetSplittingLocalizationAssembly

open CategoryTheory Matrix Polynomial TauCeti TrivSqZeroExt WithConv
open ExoticS4.Handles ExoticS4.Annular ExoticS4.Annular.DefectRealization
open ExoticS4.Annular.RadialBoundary ExoticS4.Handles.ThreeCuff
open scoped commutatorElement MatrixGroups LaurentPolynomial PowerSeries TensorProduct

/-! ### Section 1: Rank-Two Cuff Jet Congruence Kernels & Closure-Lifting Tower -/

section CongruenceAndClosureTower

variable {K : Type*} [Field K]

local notation "J[" n "]" => AdjoinRoot (Polynomial.X ^ n : K[X])
local notation "t[" n "]" => AdjoinRoot.root (Polynomial.X ^ n : K[X])

/-- The generator `t[2]` of `AdjoinRoot (X ^ 2)` has square zero. -/
theorem root_jetTwo_sq : t[2] * t[2] = (0 : J[2]) := by
  change AdjoinRoot.mk (X ^ 2 : K[X]) X * AdjoinRoot.mk (X ^ 2 : K[X]) X = 0
  rw [← map_mul, ← pow_two, AdjoinRoot.mk_eq_zero]

/-- The explicit `K`-algebra homomorphism from `DualNumber K` to `AdjoinRoot (X ^ 2)`. -/
def dualNumberToJetTwo : DualNumber K →ₐ[K] J[2] where
  toFun z := algebraMap K J[2] z.fst + t[2] * algebraMap K J[2] z.snd
  map_one' := by simp
  map_mul' x y := by
    have hsq : t[2] * t[2] = (0 : J[2]) := root_jetTwo_sq
    simp only [TrivSqZeroExt.fst_mul, DualNumber.snd_mul, map_mul, map_add]
    calc
      algebraMap K J[2] x.fst * algebraMap K J[2] y.fst +
          t[2] * (algebraMap K J[2] x.fst * algebraMap K J[2] y.snd +
            algebraMap K J[2] x.snd * algebraMap K J[2] y.fst)
        = (algebraMap K J[2] x.fst + t[2] * algebraMap K J[2] x.snd) *
            (algebraMap K J[2] y.fst + t[2] * algebraMap K J[2] y.snd) -
            (t[2] * t[2]) * (algebraMap K J[2] x.snd * algebraMap K J[2] y.snd) := by ring
      _ = (algebraMap K J[2] x.fst + t[2] * algebraMap K J[2] x.snd) *
            (algebraMap K J[2] y.fst + t[2] * algebraMap K J[2] y.snd) := by
          rw [hsq, zero_mul, sub_zero]
  map_zero' := by simp
  map_add' x y := by simp only [fst_add, snd_add, map_add]; ring
  commutes' r := by
    change algebraMap K J[2] (inl r).fst + t[2] * algebraMap K J[2] (inl r).snd =
      algebraMap K J[2] r
    simp

/-- The explicit `K`-algebra homomorphism from `AdjoinRoot (X ^ 2)` back to `DualNumber K`. -/
def jetTwoToDualNumber : J[2] →ₐ[K] DualNumber K :=
  AdjoinRoot.liftAlgHom (X ^ 2 : K[X]) (Algebra.ofId K (DualNumber K)) (DualNumber.eps (R := K))
    (by simp [DualNumber.eps_pow_two])

@[simp]
theorem dualNumberToJetTwo_inl (a : K) :
    dualNumberToJetTwo (inl a) = algebraMap K J[2] a := by
  simp [dualNumberToJetTwo]

/-- `dualNumberToJetTwo` sends `inr a` to `t[2] * algebraMap K J[2] a`. -/
theorem dualNumberToJetTwo_inr (a : K) :
    dualNumberToJetTwo (inr a) = t[2] * algebraMap K J[2] a := by
  simp [dualNumberToJetTwo, -DualNumber.inr_eq_smul_eps]

@[simp]
theorem dualNumberToJetTwo_eps :
    dualNumberToJetTwo (DualNumber.eps (R := K)) = t[2] := by
  rw [show (DualNumber.eps : DualNumber K) = inr 1 from rfl, dualNumberToJetTwo_inr, map_one,
    mul_one]

@[simp]
theorem jetTwoToDualNumber_root :
    jetTwoToDualNumber (K := K) t[2] = DualNumber.eps :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- Explicit `K`-algebra equivalence between `DualNumber K` and `AdjoinRoot (X ^ 2 : K[X])`,
bridging `CuffFirstCoefficient` and `CuffCongruence`. -/
def dualNumberEquivJetTwo : DualNumber K ≃ₐ[K] J[2] :=
  AlgEquiv.ofAlgHom (dualNumberToJetTwo (K := K)) (jetTwoToDualNumber (K := K))
    (by
      apply AdjoinRoot.algHom_ext
      simp)
    (by
      apply AlgHom.ext
      intro z
      change jetTwoToDualNumber (algebraMap K J[2] z.fst + t[2] * algebraMap K J[2] z.snd) = z
      rw [map_add, map_mul, AlgHom.commutes, jetTwoToDualNumber_root, AlgHom.commutes]
      apply TrivSqZeroExt.ext
      · simp only [fst_add, fst_mul, DualNumber.fst_eps, zero_mul, add_zero]
        rfl
      · simp only [snd_add, DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps,
          zero_mul, one_mul, zero_add]
        change (inl z.fst).snd + (inl z.snd).fst = z.snd
        simp)

@[simp]
theorem dualNumberEquivJetTwo_apply (z : DualNumber K) :
    dualNumberEquivJetTwo z = algebraMap K J[2] z.fst + t[2] * algebraMap K J[2] z.snd := rfl

@[simp]
theorem dualNumberEquivJetTwo_symm_root :
    (dualNumberEquivJetTwo (K := K)).symm t[2] = DualNumber.eps :=
  jetTwoToDualNumber_root

/-- Reduction of `dualNumberEquivJetTwo z` via `cuffTruncation K 1` recovers the constant part
`z.fst` embedded in `J[1]`. -/
theorem cuffTruncation_one_dualNumberEquivJetTwo (z : DualNumber K) :
    cuffTruncation K 1 (dualNumberEquivJetTwo z) = algebraMap K J[1] z.fst := by
  have ht : cuffTruncation K 1 (t[2] : J[2]) = 0 := by
    rw [cuffTruncation_eq_zero_iff]
    exact ⟨1, by simp⟩
  simp only [dualNumberEquivJetTwo_apply, map_add, map_mul, AlgHom.commutes, ht, zero_mul,
    add_zero]

/-- Any matrix in `DualNumber K` reducing to `1` modulo `ε` commutes with `1 + ε • M`. -/
theorem dualNumber_conj_firstKernel (P M : Matrix (Fin 2) (Fin 2) (DualNumber K))
    (hP : P.map fst = 1) (hM : M.map fst = 0) :
    P * (1 + M) = (1 + M) * P := by
  have hP0 (i j : Fin 2) : (P i j).fst = (1 : Matrix (Fin 2) (Fin 2) K) i j :=
    congrArg (fun X : Matrix (Fin 2) (Fin 2) K => X i j) hP
  have hM0 (i j : Fin 2) : (M i j).fst = 0 :=
    congrArg (fun X : Matrix (Fin 2) (Fin 2) K => X i j) hM
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> apply TrivSqZeroExt.ext <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hP0, hM0] <;> ring

/-- For a regular determinant-one first jet `A` in its constant eigenbasis `diag(a, b)` with
`a * b = 1`, `a ≠ b`, and nonzero first squared trace, diagonalizing `A` and multiplying by the
constant inverse `diag(b, a)` yields `1 + ε • diag(d, -d)` with `d ≠ 0`, and the same leading
kernel element is obtained directly as `A * (P⁻¹ * diag(b, a) * P)`. -/
theorem cuffFirstJet_diagonal_extraction {a b : K} (hab : a * b = 1) (hne : a ≠ b)
    (A : SpecialLinearGroup (Fin 2) (DualNumber K))
    (h₀ : A.val.map fst = !![a, 0; 0, b]) (htrace : (A.val.trace ^ 2).snd ≠ 0) :
    ∃ (P : SpecialLinearGroup (Fin 2) (DualNumber K)) (d : K),
      d ≠ 0 ∧ P.val.map fst = 1 ∧
        let D : Matrix (Fin 2) (Fin 2) (DualNumber K) := Matrix.diagonal (fun i => A.val i i)
        let Cinv : SpecialLinearGroup (Fin 2) (DualNumber K) :=
          ⟨!![inl b, 0; 0, inl a], by
            simp [det_fin_two, ← TrivSqZeroExt.inl_mul, mul_comm b a, hab]⟩
        P.val * A.val = D * P.val ∧
          SpecialLinearGroup.map (dualNumberEquivJetTwo (K := K)).toRingHom
            (A * (P⁻¹ * Cinv * P)) =
          cuffSL2OfLeading (by decide) (!![d, 0; 0, -d] : Matrix (Fin 2) (Fin 2) K)
            (by simp [Matrix.trace_fin_two]) := by
  obtain ⟨Pmat, hPdet, hP₀, hPA⟩ := cuffFirstJet_diagonalize hne A.val h₀
  obtain ⟨d, hd, h00, h11⟩ := cuffFirstJet_nonzero_diagonal hab A.val h₀ A.prop htrace
  let P : SpecialLinearGroup (Fin 2) (DualNumber K) := ⟨Pmat, hPdet⟩
  let Cinv : SpecialLinearGroup (Fin 2) (DualNumber K) :=
    ⟨!![inl b, 0; 0, inl a], by
      simp [det_fin_two, ← TrivSqZeroExt.inl_mul, mul_comm b a, hab]⟩
  let D : Matrix (Fin 2) (Fin 2) (DualNumber K) := Matrix.diagonal (fun i => A.val i i)
  refine ⟨P, d, hd, hP₀, hPA, ?_⟩
  have hA0 (i j : Fin 2) : (A.val i j).fst = (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) K) i j :=
    congrArg (fun X : Matrix (Fin 2) (Fin 2) K => X i j) h₀
  have hDC : D * Cinv.val = 1 + !![inr d, 0; 0, inr (-d)] := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> apply TrivSqZeroExt.ext <;>
      simp [D, Cinv, Matrix.mul_apply, Fin.sum_univ_two, hA0, hab, mul_comm b a, h00, h11,
        mul_comm _ b, mul_comm _ a]
  have hcomm : P.val * (1 + !![inr d, 0; 0, inr (-d)]) =
      (1 + !![inr d, 0; 0, inr (-d)]) * P.val := by
    apply dualNumber_conj_firstKernel P.val _ hP₀
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.map_apply]
  have hPinv : (P⁻¹).val * P.val = 1 := congrArg Subtype.val (inv_mul_cancel P)
  have hPmul : P.val * (P⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel P)
  have hprod : (A * (P⁻¹ * Cinv * P)).val = 1 + !![inr d, 0; 0, inr (-d)] := by
    change A.val * ((P⁻¹).val * Cinv.val * P.val) = _
    calc
      A.val * ((P⁻¹).val * Cinv.val * P.val)
        = (P⁻¹).val * (P.val * A.val) * ((P⁻¹).val * Cinv.val * P.val) := by
          rw [← mul_assoc (P⁻¹).val P.val A.val, hPinv, one_mul]
      _ = (P⁻¹).val * (D * P.val) * ((P⁻¹).val * Cinv.val * P.val) := by rw [hPA]
      _ = (P⁻¹).val * D * (P.val * (P⁻¹).val) * Cinv.val * P.val := by
          simp only [mul_assoc]
      _ = (P⁻¹).val * (D * Cinv.val) * P.val := by
          rw [hPmul, mul_one]; simp only [mul_assoc]
      _ = (P⁻¹).val * ((1 + !![inr d, 0; 0, inr (-d)]) * P.val) := by
          rw [hDC, mul_assoc]
      _ = (P⁻¹).val * (P.val * (1 + !![inr d, 0; 0, inr (-d)])) := by rw [hcomm]
      _ = 1 + !![inr d, 0; 0, inr (-d)] := by rw [← mul_assoc, hPinv, one_mul]
  apply Subtype.ext
  change (A * (P⁻¹ * Cinv * P)).val.map (dualNumberEquivJetTwo (K := K)).toRingHom =
    1 + t[2] ^ 1 • (!![d, 0; 0, -d] : Matrix (Fin 2) (Fin 2) K).map (algebraMap K J[2])
  rw [hprod]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Matrix.map_apply, pow_one, dualNumberEquivJetTwo_apply]

/-- Data packaging a diagonalized cuff in positive characteristic `p` whose constant eigenvalue has
infinite order, combining `cuffJet_diagonal_frobenius` and `cuffConstantTorus_dense`. -/
structure FrobeniusTorusData (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] where
  /-- The constant eigenvalue unit of infinite order. -/
  eigenvalue : Kˣ
  /-- Infinite multiplicative order of the constant eigenvalue. -/
  infiniteOrder : ¬ IsOfFinOrder eigenvalue
  /-- Frobenius exponent `n` exceeding the nilpotency order `s ≤ p ^ n`. -/
  frobeniusExp : ℕ

/-- In characteristic `p`, raising a nilpotent-perturbed diagonal cuff to `p ^ n ≥ s` kills all
positive jet terms and leaves a constant diagonal whose powers are Zariski-dense in the diagonal
torus (Paper X, l.5625–5631). -/
theorem FrobeniusTorusData.frobenius_kills_positive_and_dense {p s : ℕ} [Fact p.Prime] [CharP K p]
    (F : FrobeniusTorusData K p) {R : Type*} [CommRing R] [CharP R p]
    (t : R) (ht : t ^ s = 0) (hs : s ≤ p ^ F.frobeniusExp) (constant positive : Fin 2 → R) :
    (Matrix.diagonal (fun i => constant i + t * positive i)) ^ (p ^ F.frobeniusExp) =
      Matrix.diagonal (fun i => constant i ^ (p ^ F.frobeniusExp)) ∧
    ∀ f : K[T;T⁻¹],
      (∀ m : ℕ, f.smeval ((F.eigenvalue ^ (p ^ F.frobeniusExp)) ^ m) = 0) → f = 0 := by
  refine ⟨cuffJet_diagonal_frobenius t ht hs constant positive, ?_⟩
  exact cuffConstantTorus_dense F.eigenvalue F.infiniteOrder
    (pow_pos (Fact.out : p.Prime).pos F.frobeniusExp)

/-! #### Functoriality and exactness of `cuffTruncationTo` and `cuffSL2OfLeading` -/

/-- `cuffTruncationTo` at equal indices is the identity algebra homomorphism. -/
theorem cuffTruncationTo_refl (n : ℕ) :
    cuffTruncationTo (K := K) (le_refl n) = AlgHom.id K J[n] := by
  apply AdjoinRoot.algHom_ext
  simp [cuffTruncationTo]

/-- `cuffTruncationTo` at `n ≤ n + 1` agrees with `cuffTruncation K n`. -/
theorem cuffTruncationTo_succ (n : ℕ) :
    cuffTruncationTo (K := K) n.le_succ = cuffTruncation K n := rfl

/-- Composition of `cuffTruncationTo` maps is transitive. -/
theorem cuffTruncationTo_trans {l m N : ℕ} (hl : l ≤ m) (hm : m ≤ N) :
    (cuffTruncationTo (K := K) hl).comp (cuffTruncationTo hm) =
      cuffTruncationTo (hl.trans hm) := by
  apply AdjoinRoot.algHom_ext
  simp [cuffTruncationTo]

/-- `cuffTruncationTo` is surjective for all `m ≤ N`. -/
theorem cuffTruncationTo_surj {m N : ℕ} (h : m ≤ N) :
    Function.Surjective (cuffTruncationTo (K := K) h) := by
  intro x
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  exact ⟨AdjoinRoot.mk _ p, AdjoinRoot.algHomOfDvd_mk (pow_dvd_pow X h) p⟩

/-- Top power `t[n + 1] ^ n` has square zero whenever `0 < n`. -/
theorem cuffTopPower_sq {n : ℕ} (hn : 0 < n) : t[n + 1] ^ n * t[n + 1] ^ n = (0 : J[n + 1]) := by
  rw [← pow_add]
  change AdjoinRoot.mk (X ^ (n + 1) : K[X]) X ^ (n + n) = 0
  rw [← map_pow, AdjoinRoot.mk_eq_zero]
  exact pow_dvd_pow X (by omega)

/-- `cuffSL2OfLeading` sends `0` to `1`. -/
@[simp]
theorem cuffSL2OfLeading_zero {n : ℕ} (hn : 0 < n) :
    cuffSL2OfLeading (K := K) hn 0 (by simp) = 1 := by
  apply Subtype.ext
  change 1 + t[n + 1] ^ n • (0 : Matrix (Fin 2) (Fin 2) K).map (algebraMap K J[n + 1]) = 1
  simp

/-- `cuffSL2OfLeading` turns matrix addition of traceless matrices into multiplication in
`SL(2, J[n + 1])`. -/
theorem cuffSL2OfLeading_add {n : ℕ} (hn : 0 < n) (A B : Matrix (Fin 2) (Fin 2) K)
    (hA : A.trace = 0) (hB : B.trace = 0) :
    cuffSL2OfLeading hn (A + B) (by simp [hA, hB]) =
      cuffSL2OfLeading hn A hA * cuffSL2OfLeading hn B hB := by
  apply Subtype.ext
  have hsq : t[n + 1] ^ n * t[n + 1] ^ n = (0 : J[n + 1]) := cuffTopPower_sq hn
  change 1 + t[n + 1] ^ n • (A + B).map (algebraMap K J[n + 1]) =
    (1 + t[n + 1] ^ n • A.map (algebraMap K J[n + 1])) *
      (1 + t[n + 1] ^ n • B.map (algebraMap K J[n + 1]))
  have hmap : (A + B).map (algebraMap K J[n + 1]) =
      A.map (algebraMap K J[n + 1]) + B.map (algebraMap K J[n + 1]) := by
    ext i j; simp
  simp only [hmap, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
    hsq, zero_smul, add_zero, smul_add, add_assoc]

/-- `cuffSL2OfLeading` sends `-A` to the inverse of `cuffSL2OfLeading hn A hA`. -/
theorem cuffSL2OfLeading_neg {n : ℕ} (hn : 0 < n) (A : Matrix (Fin 2) (Fin 2) K)
    (hA : A.trace = 0) :
    cuffSL2OfLeading hn (-A) (by simp [hA]) = (cuffSL2OfLeading hn A hA)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_left
  rw [← cuffSL2OfLeading_add hn (-A) A (by simp [hA]) hA]
  convert cuffSL2OfLeading_zero (K := K) hn using 2
  simp

/-- `cuffSL2OfLeading` lands in the kernel of `SpecialLinearGroup.map (cuffTruncation K n)`. -/
theorem cuffSL2OfLeading_truncate {n : ℕ} (hn : 0 < n) (A : Matrix (Fin 2) (Fin 2) K)
    (hA : A.trace = 0) :
    SpecialLinearGroup.map (cuffTruncation K n).toRingHom (cuffSL2OfLeading hn A hA) = 1 :=
  (cuffSL2_congruence_iff hn _).mpr ⟨A, ⟨hA, rfl⟩, fun B hB => by
    obtain ⟨C, ⟨_, hC⟩, hU⟩ := (cuffSL2_congruence_iff hn (cuffSL2OfLeading hn A hA)).mp
      ((cuffSL2_congruence_iff hn _).mpr ⟨A, ⟨hA, rfl⟩, fun D hD => by
        have hd : t[n + 1] ^ n • D.map (algebraMap K J[n + 1]) =
            t[n + 1] ^ n • A.map (algebraMap K J[n + 1]) := add_left_cancel hD.2.symm
        refine Matrix.ext fun i j => ?_
        have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) J[n + 1] => M i j) hd
        change t[n + 1] ^ n * algebraMap K J[n + 1] (D i j) =
          t[n + 1] ^ n * algebraMap K J[n + 1] (A i j) at hij
        have hsub : AdjoinRoot.mk (X ^ (n + 1) : K[X]) (X ^ n * C (D i j - A i j)) = 0 := by
          simp only [map_mul, map_pow, map_sub, mul_sub]
          exact sub_eq_zero.mpr hij
        rw [AdjoinRoot.mk_eq_zero] at hsub
        apply sub_eq_zero.mp
        simpa [coeff_X_pow_mul'] using (X_pow_dvd_iff.mp hsub) n n.lt_succ_self⟩)
    exact (hU B hB).trans (hU A ⟨hA, rfl⟩).symm⟩

/-- `cuffSL2OfLeading` is injective on traceless `2 × 2` matrices. -/
theorem cuffSL2OfLeading_injective {n : ℕ} (hn : 0 < n) {A B : Matrix (Fin 2) (Fin 2) K}
    (hA : A.trace = 0) (hB : B.trace = 0)
    (h : cuffSL2OfLeading hn A hA = cuffSL2OfLeading hn B hB) : A = B := by
  obtain ⟨C, -, hU⟩ := (cuffSL2_congruence_iff hn (cuffSL2OfLeading hn A hA)).mp
    (cuffSL2OfLeading_truncate hn A hA)
  exact (hU A ⟨hA, rfl⟩).trans (hU B ⟨hB, congrArg Subtype.val h⟩).symm

/-- Exactness of `0 → sl₂(K) → SL₂(J[n + 1]) → SL₂(J[n])`: the congruence kernel is precisely
the image of `cuffSL2OfLeading hn` (Paper X, l.5635–5637). -/
theorem mem_ker_cuffTruncation_iff {n : ℕ} (hn : 0 < n)
    (g : SpecialLinearGroup (Fin 2) J[n + 1]) :
    SpecialLinearGroup.map (cuffTruncation K n).toRingHom g = 1 ↔
      ∃ (A : Matrix (Fin 2) (Fin 2) K) (hA : A.trace = 0), g = cuffSL2OfLeading hn A hA := by
  constructor
  · intro hg
    obtain ⟨A, ⟨hA, he⟩, -⟩ := (cuffSL2_congruence_iff hn g).mp hg
    exact ⟨A, hA, Subtype.ext he⟩
  · rintro ⟨A, hA, rfl⟩
    exact cuffSL2OfLeading_truncate hn A hA

/-- Leading-coefficient commutator step for lifts of two traceless matrices at depths `j` and `1`:
combines `cuffSL2_lift_leading` and `cuffJet_commutator_leading` directly into `cuffSL2OfLeading`
at depth `j + 1` (Paper X, l.5635–5637). -/
theorem cuffSL2_commutator_of_lifts {j : ℕ} (hj : 1 ≤ j)
    {A B : Matrix (Fin 2) (Fin 2) K} (hA : A.trace = 0) (hB : B.trace = 0)
    (x y : SpecialLinearGroup (Fin 2) J[j + 2])
    (hx : SpecialLinearGroup.map (cuffTruncationTo (K := K) (Nat.le_succ (j + 1))).toRingHom x =
      cuffSL2OfLeading hj A hA)
    (hy : SpecialLinearGroup.map (cuffTruncationTo (K := K) (by omega : 2 ≤ j + 2)).toRingHom y =
      cuffSL2OfLeading (by decide) B hB) :
    ⁅x, y⁆ = cuffSL2OfLeading j.zero_lt_succ (A * B - B * A)
      (by simp [Matrix.trace_mul_comm A B]) := by
  obtain ⟨C, hC⟩ := cuffSL2_lift_leading hj (Nat.le_succ (j + 1)) hA x hx
  obtain ⟨D, hD⟩ := cuffSL2_lift_leading (by decide) (by omega : 2 ≤ j + 2) hB y hy
  have ht : t[j + 2] ^ (j + 2) = (0 : J[j + 2]) := by
    change AdjoinRoot.mk (X ^ (j + 2) : K[X]) X ^ (j + 2) = 0
    rw [← map_pow, AdjoinRoot.mk_eq_zero]
  apply Subtype.ext
  have hc := cuffJet_commutator_leading (algebraMap K J[j + 2]) hj t[j + 2] ht x y A B C D hC
    (by simpa only [pow_one, RingHom.mapMatrix_apply] using hD)
  simpa only [cuffSL2OfLeading, RingHom.mapMatrix_apply] using hc

/-- **Inductive `SL₂` Jet Surjectivity Engine**: Over a field of characteristic `≠ 2`, any
subgroup `H ≤ SL(2, J[N + 1])` that surjects onto `SL(2, J[1])` and (when `N ≥ 1`) whose image
in `SL(2, J[2])` contains a single nonzero diagonal first-order kernel element
`cuffSL2OfLeading !![d, 0; 0, -d]` must equal the entire jet group `⊤` (Paper X, l.5620–5637). -/
theorem sl2Jet_eq_top_of_constant_and_firstDiagonal (h₂ : (2 : K) ≠ 0) (N : ℕ)
    (H : Subgroup (SpecialLinearGroup (Fin 2) J[N + 1]))
    (hconst : ∀ x : SpecialLinearGroup (Fin 2) J[1], ∃ y ∈ H,
      SpecialLinearGroup.map (cuffTruncationTo (K := K) (by omega : 1 ≤ N + 1)).toRingHom y = x)
    (hdiag : ∀ (hN : 1 ≤ N), ∃ d : K, d ≠ 0 ∧ ∃ y ∈ H,
      SpecialLinearGroup.map (cuffTruncationTo (K := K) (by omega : 2 ≤ N + 1)).toRingHom y =
        cuffSL2OfLeading (by decide) (!![d, 0; 0, -d] : Matrix (Fin 2) (Fin 2) K)
          (by simp [Matrix.trace_fin_two])) :
    H = ⊤ := by
  let img (k : ℕ) (hk : k ≤ N) : Subgroup (SpecialLinearGroup (Fin 2) J[k + 1]) :=
    H.map (SpecialLinearGroup.map (cuffTruncationTo (K := K) (Nat.succ_le_succ hk)).toRingHom)
  have himg_step (k : ℕ) (hk : k + 1 ≤ N) :
      (img (k + 1) hk).map (SpecialLinearGroup.map (cuffTruncation K (k + 1)).toRingHom) =
        img k (Nat.le_of_succ_le hk) := by
    dsimp only [img]
    rw [Subgroup.map_map]
    congr 1
    rw [SpecialLinearGroup.map_comp_map]
    congr 1
    exact congrArg AlgHom.toRingHom
      (cuffTruncationTo_trans (K := K) (Nat.le_succ (k + 1)) (Nat.succ_le_succ hk))
  have hall : ∀ k (hk : k ≤ N), img k hk = ⊤ := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [eq_top_iff]
      intro x _
      obtain ⟨y, hy, hyx⟩ := hconst x
      exact ⟨y, hy, hyx⟩
    | succ k ih =>
      intro hk
      have hprev : img k (Nat.le_of_succ_le hk) = ⊤ := ih (Nat.le_of_succ_le hk)
      have hsurj : ∀ x : SpecialLinearGroup (Fin 2) J[k + 1], ∃ y ∈ img (k + 1) hk,
          SpecialLinearGroup.map (cuffTruncation K (k + 1)).toRingHom y = x := by
        intro x
        have hx : x ∈ (img (k + 1) hk).map
            (SpecialLinearGroup.map (cuffTruncation K (k + 1)).toRingHom) := by
          rw [himg_step k hk, hprev]
          trivial
        exact hx
      have hker : ∀ g : SpecialLinearGroup (Fin 2) J[k + 2],
          SpecialLinearGroup.map (cuffTruncation K (k + 1)).toRingHom g = 1 →
            g ∈ img (k + 1) hk := by
        cases k with
        | zero =>
          obtain ⟨d, hd, y, hyH, hy⟩ := hdiag hk
          have hdmem : cuffSL2OfLeading (by decide)
              (!![d, 0; 0, -d] : Matrix (Fin 2) (Fin 2) K)
              (by simp [Matrix.trace_fin_two]) ∈ img 1 hk :=
            ⟨y, hyH, hy⟩
          exact cuffSL2FirstKernel_mem_of_diagonal h₂ (img 1 hk) hsurj d hd hdmem
        | succ k' =>
          exact cuffSL2Kernel_mem_of_surjective h₂ (Nat.succ_pos k') (img (k' + 2) hk) hsurj
      rw [eq_top_iff]
      intro g _
      obtain ⟨y, hy, hyeq⟩ := hsurj
        (SpecialLinearGroup.map (cuffTruncation K (k + 1)).toRingHom g)
      have hgy : SpecialLinearGroup.map (cuffTruncation K (k + 1)).toRingHom (g * y⁻¹) = 1 := by
        rw [map_mul, map_inv, hyeq, mul_inv_cancel]
      simpa using (img (k + 1) hk).mul_mem (hker (g * y⁻¹) hgy) hy
  have htop := hall N (le_refl N)
  have heq : img N (le_refl N) = H := by
    dsimp only [img]
    have hid : SpecialLinearGroup.map (n := Fin 2)
        (cuffTruncationTo (K := K) (le_refl (N + 1))).toRingHom = MonoidHom.id _ := by
      ext g i j
      change (cuffTruncationTo (K := K) (le_refl (N + 1))) (g.val i j) = g.val i j
      rw [cuffTruncationTo_refl]
      rfl
    rw [hid, Subgroup.map_id]
  exact heq.symm.trans htop

/-- Represented version of the successive congruence kernel characterization, transferring
`cuffSL2OfLeading` across `sl2JetAmbientMatrixEquiv` via `cuffSL2_jetCongruence_iff`. -/
theorem cuffSL2_jetCongruence_represented {k : Type} [Field k] {n : ℕ} (hn : 0 < n)
    (g : WithConv (HopfAlgebra.jetHopfAlgebra k (SpecialLinear.coordinateHopfAlgebra k 2)
      (n + 1) →ₐ[k] k)) :
    BialgHom.mapDomain (HopfAlgebra.jetTruncation k (SpecialLinear.coordinateHopfAlgebra k 2) n)
        g = 1 ↔
      ∃ (A : Matrix (Fin 2) (Fin 2) k) (hA : A.trace = 0),
        ArcGroup.Unipotent.sl2JetAmbientMatrixEquiv k k n g = cuffSL2OfLeading hn A hA := by
  rw [cuffSL2_jetCongruence_iff hn]
  constructor
  · rintro ⟨A, ⟨hA, hval⟩, -⟩
    exact ⟨A, hA, Subtype.ext hval⟩
  · rintro ⟨A, hA, heq⟩
    have htr : SpecialLinearGroup.map (cuffTruncation k n).toRingHom
        (ArcGroup.Unipotent.sl2JetAmbientMatrixEquiv k k n g) = 1 := by
      rw [heq]
      exact cuffSL2OfLeading_truncate hn A hA
    exact (cuffSL2_congruence_iff hn _).mp htr

/-- A packaged closure-lifting tower for a smooth affine algebraic group `A` over an algebraically
closed field `k`, unifying `CuffClosureLifts` (`cuffClosure_lift_of_dense`,
`cuffDensity_of_reduction_and_kernel`, `cuffJetDensity_step`, `cuffJetDensity_of_kernels`,
`cuffJetPairDensity_of_kernels`). -/
structure JetClosureLiftingTower {k A : Type} [Field k] [IsAlgClosed k] [CommRing A]
    [_root_.HopfAlgebra k A] [Algebra.Smooth k A] where
  /-- Compatible family of finite-jet subgroups, indexed so `n` is order `n + 1`. -/
  subgroup : ∀ n : ℕ, Subgroup (WithConv (HopfAlgebra.jetHopfAlgebra k A (n + 1) →ₐ[k] k))
  /-- Compatibility under one-step jet truncation. -/
  trunc_compat : ∀ n : ℕ,
    (subgroup (n + 1)).map (BialgHom.mapDomain (HopfAlgebra.jetTruncation k A (n + 1))) =
      subgroup n
  /-- Zariski density at order one (constant group). -/
  constant_dense : ∀ x : HopfAlgebra.jetHopfAlgebra k A 1,
    (∀ g ∈ subgroup 0, g.ofConv x = 0) → x = 0
  /-- Containment of every successive congruence kernel in the vanishing-ideal closure. -/
  kernel_in_closure : ∀ (n : ℕ)
    (g : WithConv (HopfAlgebra.jetHopfAlgebra k A (n + 2) →ₐ[k] k)),
    BialgHom.mapDomain (HopfAlgebra.jetTruncation k A (n + 1)) g = 1 →
      ∀ x ∈ HopfIdeal.vanishingIdeal (subgroup (n + 1)), g.ofConv x = 0

/-- Every stage of a `JetClosureLiftingTower` is Zariski-dense in the finite jet group. -/
theorem JetClosureLiftingTower.dense_at_stage {k A : Type} [Field k] [IsAlgClosed k] [CommRing A]
    [_root_.HopfAlgebra k A] [Algebra.Smooth k A]
    (T : JetClosureLiftingTower (k := k) (A := A)) (n : ℕ) :
    ∀ x : HopfAlgebra.jetHopfAlgebra k A (n + 1),
      (∀ g ∈ T.subgroup n, g.ofConv x = 0) → x = 0 :=
  cuffJetDensity_of_kernels T.subgroup T.trunc_compat T.constant_dense T.kernel_in_closure n

/-- Every point of stage `n` lifts to the vanishing-ideal closure of stage `n + 1` in a
`JetClosureLiftingTower`. -/
theorem JetClosureLiftingTower.lift_to_closure {k A : Type} [Field k] [IsAlgClosed k] [CommRing A]
    [_root_.HopfAlgebra k A] [Algebra.Smooth k A]
    (T : JetClosureLiftingTower (k := k) (A := A)) (n : ℕ)
    (b : WithConv (HopfAlgebra.jetHopfAlgebra k A (n + 1) →ₐ[k] k)) :
    ∃ g : WithConv (HopfAlgebra.jetHopfAlgebra k A (n + 2) →ₐ[k] k),
      (∀ x ∈ HopfIdeal.vanishingIdeal (T.subgroup (n + 1)), g.ofConv x = 0) ∧
      BialgHom.mapDomain (HopfAlgebra.jetTruncation k A (n + 1)) g = b := by
  refine cuffClosure_lift_of_dense
    (_root_.CommHopfAlgCat.ofHom (HopfAlgebra.jetTruncation k A (n + 1))) (T.subgroup (n + 1))
    ?_ b
  intro x hx
  apply T.dense_at_stage n x
  intro g hg
  obtain ⟨q, hq, rfl⟩ := (T.trunc_compat n).symm ▸ hg
  exact (BialgHom.mapDomain_apply_apply _ _ _).trans (hx q hq)

/-- Construct a `JetClosureLiftingTower` from a pair of arc-group points `a, b` satisfying
constant density and successive kernel containment (Paper X, l.5615–5644). -/
def JetClosureLiftingTower.ofPair {k A : Type} [Field k] [IsAlgClosed k] [CommRing A]
    [_root_.HopfAlgebra k A] [Algebra.Smooth k A]
    (a b : WithConv (A →ₐ[k] k⟦X⟧))
    (hconst : ∀ x : HopfAlgebra.jetHopfAlgebra k A 1,
      (∀ g ∈ Subgroup.closure
        {HopfAlgebra.jetProjection k A k 1 a, HopfAlgebra.jetProjection k A k 1 b},
        g.ofConv x = 0) → x = 0)
    (hker : ∀ (n : ℕ) (g : WithConv (HopfAlgebra.jetHopfAlgebra k A (n + 2) →ₐ[k] k)),
      BialgHom.mapDomain (HopfAlgebra.jetTruncation k A (n + 1)) g = 1 →
        ∀ x ∈ HopfIdeal.vanishingIdeal (Subgroup.closure
          {HopfAlgebra.jetProjection k A k (n + 2) a,
           HopfAlgebra.jetProjection k A k (n + 2) b}), g.ofConv x = 0) :
    JetClosureLiftingTower (k := k) (A := A) where
  subgroup n := Subgroup.closure
    {HopfAlgebra.jetProjection k A k (n + 1) a, HopfAlgebra.jetProjection k A k (n + 1) b}
  trunc_compat n := by
    simp only [MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton,
      HopfAlgebra.mapDomain_jetTruncation_jetProjection]
  constant_dense := hconst
  kernel_in_closure := hker

/-- The `ofPair` tower recovers `cuffJetPairDensity_of_kernels` at every finite jet order. -/
theorem JetClosureLiftingTower.ofPair_dense {k A : Type} [Field k] [IsAlgClosed k] [CommRing A]
    [_root_.HopfAlgebra k A] [Algebra.Smooth k A]
    (a b : WithConv (A →ₐ[k] k⟦X⟧))
    (hconst : ∀ x : HopfAlgebra.jetHopfAlgebra k A 1,
      (∀ g ∈ Subgroup.closure
        {HopfAlgebra.jetProjection k A k 1 a, HopfAlgebra.jetProjection k A k 1 b},
        g.ofConv x = 0) → x = 0)
    (hker : ∀ (n : ℕ) (g : WithConv (HopfAlgebra.jetHopfAlgebra k A (n + 2) →ₐ[k] k)),
      BialgHom.mapDomain (HopfAlgebra.jetTruncation k A (n + 1)) g = 1 →
        ∀ x ∈ HopfIdeal.vanishingIdeal (Subgroup.closure
          {HopfAlgebra.jetProjection k A k (n + 2) a,
           HopfAlgebra.jetProjection k A k (n + 2) b}), g.ofConv x = 0) :
    ∀ (n : ℕ) (x : HopfAlgebra.jetHopfAlgebra k A (n + 1)),
      (∀ g ∈ Subgroup.closure
        {HopfAlgebra.jetProjection k A k (n + 1) a, HopfAlgebra.jetProjection k A k (n + 1) b},
        g.ofConv x = 0) → x = 0 :=
  cuffJetPairDensity_of_kernels a b hconst hker

end CongruenceAndClosureTower

/-! ### Section 2: Projective Matrix Kernels & First-Jet Density Bridge -/

section ProjectiveKernelBridge

/-- Upgrading `constantFirstJet_bijective` to an explicit `k`-algebra equivalence between the
order-one jet coordinate algebra and the original Hopf algebra. -/
def constantFirstJetEquiv (k H : Type) [CommRing k] [CommRing H] [_root_.HopfAlgebra k H] :
    HopfAlgebra.jetHopfAlgebra k H 1 ≃ₐ[k] H :=
  AlgEquiv.ofBijective (constantFirstJet k H).toAlgHom (constantFirstJet_bijective k H)

@[simp]
theorem constantFirstJetEquiv_apply (k H : Type) [CommRing k] [CommRing H]
    [_root_.HopfAlgebra k H] (x : HopfAlgebra.jetHopfAlgebra k H 1) :
    constantFirstJetEquiv k H x = constantFirstJet k H x := rfl

/-- Evaluating a point `g` of `H` along `constantFirstJetEquiv` is inverted by
`firstJetPointsEquiv`. -/
theorem firstJetPointsEquiv_constantFirstJetEquiv (k H R : Type) [CommRing k] [CommRing H]
    [_root_.HopfAlgebra k H] [CommRing R] [Algebra k R] (g : WithConv (H →ₐ[k] R)) :
    ArcGroup.Unipotent.firstJetPointsEquiv k H R
      (BialgHom.mapDomain (constantFirstJet k H) g) = g :=
  firstJetPointsEquiv_constantFirstJet k H R g

variable {k : Type} [Field k]

local notation "HPGL" => ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k
local notation "HSL" => SpecialLinear.coordinateHopfAlgebra k 2
local notation "JPGL" => HopfAlgebra.jetHopfAlgebra k HPGL
local notation "JSL" => HopfAlgebra.jetHopfAlgebra k HSL
local notation "R[" n "]" => AdjoinRoot (Polynomial.X ^ n : k[X])
local notation "P[" n "]" => PGL(Fin 2, R[n])
local notation "Arc" => PGL(Fin 2, k⟦X⟧)
local notation "SL₂" => SpecialLinearGroup (Fin 2) k

/-- Polynomial Zariski-density condition for a pair of determinant-one constant cuff matrices
`s, t ∈ SL(2, k)` (Paper X, l.5615–5619). -/
def SL2PairPolyDense (s t : SL₂) : Prop :=
  ∀ P : MvPolynomial (Fin 2 × Fin 2) k,
    (∀ g ∈ Subgroup.closure {s, t}, MvPolynomial.eval (fun ij => g.val ij.1 ij.2) P = 0) →
      ∀ g : SL₂, MvPolynomial.eval (fun ij => g.val ij.1 ij.2) P = 0

/-- Polynomial density of `{s, t}` in `SL(2, k)` is symmetric in `s` and `t`. -/
theorem SL2PairPolyDense.symm {s t : SL₂} (h : SL2PairPolyDense s t) : SL2PairPolyDense t s := by
  intro P hP
  refine h P fun g hg => hP g ?_
  rwa [Set.pair_comm]

/-- Polynomial density of `{s, t}` in `SL(2, k)` implies Zariski density of their projectivized
points in `O(PGL₂)` over an algebraically closed field (`ProjectiveCuffDensity`). -/
theorem SL2PairPolyDense.projective_dense [IsAlgClosed k] {s t : SL₂}
    (h : SL2PairPolyDense s t) :
    ∀ f : HPGL,
      (∀ g ∈ Subgroup.closure {projectiveCuffPoint s, projectiveCuffPoint t},
        g.ofConv f = 0) → f = 0 :=
  projectiveCuffPoint_dense s t h

/-- Complete projective cuff density criteria for a pair of arcs `a, b ∈ PGL(2, k⟦X⟧)` over an
algebraically closed field of characteristic `≠ 2`:
1. Constant reductions lift to polynomially dense `s, t ∈ SL(2, k)`;
2. One nonzero diagonal first-order kernel point `cuffFirstDiagonalPoint d` lies in the reduced
   closure of the order-2 cuff jet subgroup. -/
structure ProjectiveCuffDensityCriteria [IsAlgClosed k] (a b : Arc) where
  /-- Characteristic is not two. -/
  two_ne_zero : (2 : k) ≠ 0
  /-- Constant determinant-one lift of `a`. -/
  liftA : SL₂
  /-- Constant determinant-one lift of `b`. -/
  liftB : SL₂
  /-- Constant reduction of `a` equals `toPGL liftA`. -/
  constA : ProjGenLinGroup.map PowerSeries.constantCoeff a = SpecialLinearGroup.toPGL liftA
  /-- Constant reduction of `b` equals `toPGL liftB`. -/
  constB : ProjGenLinGroup.map PowerSeries.constantCoeff b = SpecialLinearGroup.toPGL liftB
  /-- Polynomial density of `{liftA, liftB}` in `SL(2, k)`. -/
  polyDense : SL2PairPolyDense liftA liftB
  /-- Nonzero diagonal residue parameter at first jet order. -/
  firstDiag : k
  /-- Nonvanishing of `firstDiag`. -/
  firstDiag_ne_zero : firstDiag ≠ 0
  /-- Inclusion of `cuffFirstDiagonalPoint firstDiag` in the vanishing-ideal closure at order 2. -/
  firstDiag_in_closure :
    ∀ x ∈ HopfIdeal.vanishingIdeal (cuffMatrixJetPair 2 a b),
      (cuffFirstDiagonalPoint firstDiag).ofConv x = 0

/-- Order-one density of `cuffMatrixJetPair 1 a b` from `ProjectiveCuffDensityCriteria`, via
`CuffConstantJet.cuffMatrixJetPair_one_dense`. -/
theorem ProjectiveCuffDensityCriteria.order_one_dense [IsAlgClosed k] {a b : Arc}
    (C : ProjectiveCuffDensityCriteria a b) :
    ∀ x : JPGL 1, (∀ g ∈ cuffMatrixJetPair 1 a b, g.ofConv x = 0) → x = 0 :=
  cuffMatrixJetPair_one_dense a b C.liftA C.liftB C.constA C.constB C.polyDense

/-- All successive projective matrix kernels lie in the reduced closure of `cuffMatrixJetPair`,
combining `cuffMatrixJetPair_one_dense` and `cuffMatrixKernels_of_diagonal`. -/
theorem ProjectiveCuffDensityCriteria.all_matrix_kernels [IsAlgClosed k] {a b : Arc}
    (C : ProjectiveCuffDensityCriteria a b) :
    ∀ (n : ℕ) (g : P[n + 2]), cuffMatrixReduction (k := k) (n + 1) g = 1 →
      ∀ x ∈ HopfIdeal.vanishingIdeal (cuffMatrixJetPair (n + 2) a b),
        (cuffMatrixJetPoint (n + 2) g).ofConv x = 0 :=
  cuffMatrixKernels_of_diagonal C.two_ne_zero a b C.order_one_dense C.firstDiag
    C.firstDiag_ne_zero C.firstDiag_in_closure

/-- Every positive finite jet stage `JPGL (n + 1)` is separated by `cuffMatrixJetPair (n + 1) a b`,
bridging `ProjectiveCuffDensityCriteria` into `JetClosureLiftingTower`. -/
theorem ProjectiveCuffDensityCriteria.finite_jet_dense [IsAlgClosed k] {a b : Arc}
    (C : ProjectiveCuffDensityCriteria a b) :
    ∀ (n : ℕ) (x : JPGL (n + 1)),
      (∀ g ∈ cuffMatrixJetPair (n + 1) a b, g.ofConv x = 0) → x = 0 := by
  have hd := cuffJetPairDensity_of_kernels (ArcGroup.projectiveMatrixPoint k _ a)
    (ArcGroup.projectiveMatrixPoint k _ b)
  intro n
  rw [cuffMatrixJetPair_eq (n + 1) a b]
  refine hd ?_ ?_ n
  · rw [← cuffMatrixJetPair_eq 1 a b]
    exact C.order_one_dense
  · intro m q hq
    obtain ⟨g, rfl⟩ := (cuffMatrixJetPoint_bijective (k := k) (m + 2)).surjective q
    rw [cuffMatrixJetPoint_truncate, ← map_one (cuffMatrixJetPoint (k := k) (m + 1))] at hq
    rw [← cuffMatrixJetPair_eq (m + 2) a b]
    exact C.all_matrix_kernels m g ((cuffMatrixJetPoint_bijective (k := k) (m + 1)).injective hq)

/-- Full rational arc density `CuffPairDense` of the placed cuff pair `(a, b)` from
`ProjectiveCuffDensityCriteria` (Paper X, l.5615–5644). -/
theorem ProjectiveCuffDensityCriteria.cuffPairDense [IsAlgClosed k] {a b : Arc}
    (C : ProjectiveCuffDensityCriteria a b) :
    CuffPairDense (cuffMatrixArcPoint a).ofConv (cuffMatrixArcPoint b).ofConv :=
  cuffPairDense_of_matrixKernels a b C.order_one_dense C.all_matrix_kernels

/-- Simultaneous cuff splitting on any comodule stage `W ↪ D.cuffCoefficient` directly from
`ProjectiveCuffDensityCriteria` and `D.InvariantsVanish`. -/
theorem ProjectiveCuffDensityCriteria.cuff_split [IsAlgClosed k] {a b : Arc}
    (C : ProjectiveCuffDensityCriteria a b) {Cat : DGCat k} {one : Cat.Obj}
    (D : Annular.DefectRealization Cat one) (invariants : D.InvariantsVanish)
    (W : ComoduleCat k (ArcGroup.PGL2Arc k)) (ι : W ⟶ D.cuffCoefficient)
    (hι : Function.Injective ι) :
    ∃ r : W × W →ₗ[k] W, ∀ x : W, r
      (cuffHolonomy W (cuffMatrixArcPoint a).ofConv x - x,
       cuffHolonomy W (cuffMatrixArcPoint b).ofConv x - x) = x :=
  cuff_split_of_matrixKernels D invariants W ι hι a b C.order_one_dense C.all_matrix_kernels

/-- Direct connection from `CuffFirstCoefficient` (`cuffFirstJet_diagonalize` and
`cuffFirstJet_nonzero_diagonal`) to `cuffFirstDiagonalPoint d`: if a regular `SL(2, DualNumber k)`
first jet `A` with constant eigenbasis `diag(u, v)` (`u * v = 1`, `u ≠ v`, `(A.trace ^ 2).snd ≠ 0`)
and its conjugated constant inverse `P⁻¹ * diag(v, u) * P` produce a point in the vanishing-ideal
closure of `cuffMatrixJetPair 2 a b`, then `cuffFirstDiagonalPoint d` lies in that closure for a
nonzero `d : k`. -/
theorem firstDiagonalPoint_in_closure_of_regular_firstJet {a b : Arc} {u v : k}
    (huv : u * v = 1) (hne : u ≠ v) (A : SpecialLinearGroup (Fin 2) (DualNumber k))
    (h₀ : A.val.map fst = !![u, 0; 0, v]) (htrace : (A.val.trace ^ 2).snd ≠ 0)
    (hmem : ∀ (P : SpecialLinearGroup (Fin 2) (DualNumber k)), P.val.map fst = 1 →
      let Cinv : SpecialLinearGroup (Fin 2) (DualNumber k) :=
        ⟨!![inl v, 0; 0, inl u], by
          simp [det_fin_two, ← TrivSqZeroExt.inl_mul, mul_comm v u, huv]⟩
      ∀ x ∈ HopfIdeal.vanishingIdeal (cuffMatrixJetPair 2 a b),
        (cuffMatrixJetPoint 2 (SpecialLinearGroup.toPGL
          (SpecialLinearGroup.map (dualNumberEquivJetTwo (K := k)).toRingHom
            (A * (P⁻¹ * Cinv * P))))).ofConv x = 0) :
    ∃ d : k, d ≠ 0 ∧ ∀ x ∈ HopfIdeal.vanishingIdeal (cuffMatrixJetPair 2 a b),
      (cuffFirstDiagonalPoint d).ofConv x = 0 := by
  obtain ⟨P, d, hd, hP₀, -, hmap⟩ := cuffFirstJet_diagonal_extraction huv hne A h₀ htrace
  refine ⟨d, hd, ?_⟩
  intro x hx
  have hm := hmem P hP₀ x hx
  rw [hmap] at hm
  exact hm

/-- Every projective congruence kernel element has a traceless `SL₂` representative `1 + t^(n+1) A`
whose image under `cuffMatrixJetPoint (n + 2)` lifts along `cuffProjectivization (n + 2)`
(`ProjectiveCuffKernels.cuffMatrixKernel_normalForm` + `cuffProjectiveKernel_lift`). -/
theorem projectiveKernel_normalForm_and_lift (h₂ : (2 : k) ≠ 0) (n : ℕ)
    (g : P[n + 2]) (hg : cuffMatrixReduction (k := k) (n + 1) g = 1) :
    ∃ (qSL : SpecialLinearGroup (Fin 2) R[n + 2]) (A : Matrix (Fin 2) (Fin 2) k)
      (qRep : WithConv (JSL (n + 2) →ₐ[k] k)),
      SpecialLinearGroup.toPGL qSL = g ∧
      A.trace = 0 ∧
      qSL.val = 1 + AdjoinRoot.root (X ^ (n + 2) : k[X]) ^ (n + 1) •
        A.map (algebraMap k R[n + 2]) ∧
      BialgHom.mapDomain (HopfAlgebra.jetTruncation k HSL (n + 1)) qRep = 1 ∧
      BialgHom.mapDomain (cuffProjectivization (k := k) (n + 2)) qRep =
        cuffMatrixJetPoint (n + 2) g := by
  obtain ⟨qSL, A, htoPGL, htr, hval⟩ := cuffMatrixKernel_normalForm h₂ n g hg
  have hp : BialgHom.mapDomain (HopfAlgebra.jetTruncation k HPGL (n + 1))
      (cuffMatrixJetPoint (n + 2) g) = 1 := by
    rw [cuffMatrixJetPoint_truncate, hg, map_one]
  obtain ⟨qRep, hqRep1, hqRepP⟩ := cuffProjectiveKernel_lift h₂ n (cuffMatrixJetPoint (n + 2) g) hp
  exact ⟨qSL, A, qRep, htoPGL, htr, hval, hqRep1, hqRepP⟩

/-- Transfer of `SL₂`-level kernel inclusion at every stage to `PGL₂`-level full arc density
`CuffPairDense` via `cuffProjectiveKernel_in_closure` and `cuffPairDense_of_matrixKernels`. -/
theorem cuffPairDense_of_sl2Kernels [IsAlgClosed k] (h₂ : (2 : k) ≠ 0) (a b : Arc)
    (constant : ∀ x : JPGL 1, (∀ g ∈ cuffMatrixJetPair 1 a b, g.ofConv x = 0) → x = 0)
    (lifts : ∀ n : ℕ, ∃ (aS bS : WithConv (JSL (n + 2) →ₐ[k] k)),
      BialgHom.mapDomain (cuffProjectivization (k := k) (n + 2)) aS =
        cuffMatrixJetPoint (n + 2) (ArcGroup.projectiveJet k (n + 2) a) ∧
      BialgHom.mapDomain (cuffProjectivization (k := k) (n + 2)) bS =
        cuffMatrixJetPoint (n + 2) (ArcGroup.projectiveJet k (n + 2) b) ∧
      ∀ q : WithConv (JSL (n + 2) →ₐ[k] k),
        BialgHom.mapDomain (HopfAlgebra.jetTruncation k HSL (n + 1)) q = 1 →
        ∀ x ∈ HopfIdeal.vanishingIdeal (Subgroup.closure {aS, bS}), q.ofConv x = 0) :
    CuffPairDense (cuffMatrixArcPoint a).ofConv (cuffMatrixArcPoint b).ofConv := by
  refine cuffPairDense_of_matrixKernels a b constant ?_
  intro n g hg
  obtain ⟨aS, bS, haS, hbS, hS⟩ := lifts n
  have hp : BialgHom.mapDomain (HopfAlgebra.jetTruncation k HPGL (n + 1))
      (cuffMatrixJetPoint (n + 2) g) = 1 := by
    rw [cuffMatrixJetPoint_truncate, hg, map_one]
  have hcl := cuffProjectiveKernel_in_closure h₂ n aS bS hS (cuffMatrixJetPoint (n + 2) g) hp
  rw [haS, hbS] at hcl
  exact hcl

/-- Projective jet-pair compatibility under `cuffMatrixReduction`: mapping `cuffMatrixJetPair
(n + 2) a b` along `BialgHom.mapDomain (jetTruncation k HPGL (n + 1))` recovers
`cuffMatrixJetPair (n + 1) a b`. -/
theorem cuffMatrixJetPair_map_truncate (n : ℕ) (a b : Arc) :
    (cuffMatrixJetPair (n + 2) a b).map
      (BialgHom.mapDomain (HopfAlgebra.jetTruncation k HPGL (n + 1))) =
      cuffMatrixJetPair (n + 1) a b := by
  simp only [cuffMatrixJetPair_eq, MonoidHom.map_closure, Set.image_insert_eq,
    Set.image_singleton, HopfAlgebra.mapDomain_jetTruncation_jetProjection]

end ProjectiveKernelBridge

/-! ### Section 3: Adjoint Chart, Fiber Descent & Radial Weight-One Cuff Splitting -/

section AdjointFiberAndRadial

section AdjointChart

variable {R : Type} [CommRing R]

local notation "Mat" => Matrix (Fin 2) (Fin 2) R
local notation "SL" => SpecialLinearGroup (Fin 2) R

/-- The localized pants divisor condition making the additive commutator `a * b - b * a`
invertible on the pants chart (`CuffAdjointChart.isUnit_det_cuffBracket`). -/
def PantsDivisorIsUnit (a b : SL) : Prop :=
  IsUnit ((Characters.SL2.tr a ^ 2 + Characters.SL2.tr b ^ 2 +
    Characters.SL2.tr (a * b) ^ 2 - 4) ^ 2 -
    Characters.SL2.tr a ^ 2 * Characters.SL2.tr b ^ 2 * Characters.SL2.tr (a * b) ^ 2)

/-- `PantsDivisorIsUnit` is symmetric in `a` and `b`. -/
theorem PantsDivisorIsUnit.symm {a b : SL} (h : PantsDivisorIsUnit a b) :
    PantsDivisorIsUnit b a := by
  unfold PantsDivisorIsUnit at h ⊢
  have htr : Characters.SL2.tr (b * a) = Characters.SL2.tr (a * b) := by
    change (b.val * a.val).trace = (a.val * b.val).trace
    exact Matrix.trace_mul_comm b.val a.val
  rw [htr]
  convert h using 1
  ring

/-- `PantsDivisorIsUnit` is invariant under simultaneous conjugation in `SL(2, R)`. -/
theorem PantsDivisorIsUnit.conj {a b : SL} (g : SL) (h : PantsDivisorIsUnit a b) :
    PantsDivisorIsUnit (g * a * g⁻¹) (g * b * g⁻¹) := by
  have htr_conj (u : SL) : Characters.SL2.tr (g * u * g⁻¹) = Characters.SL2.tr u := by
    simp only [Characters.SL2.tr]
    change (g.val * u.val * (g⁻¹).val).trace = u.val.trace
    have hinv : (g⁻¹).val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
    rw [Matrix.trace_mul_comm, ← mul_assoc, hinv, one_mul]
  have hprod : g * a * g⁻¹ * (g * b * g⁻¹) = g * (a * b) * g⁻¹ := by
    simp only [mul_assoc, inv_mul_cancel_left]
  unfold PantsDivisorIsUnit at h ⊢
  rw [hprod, htr_conj a, htr_conj b, htr_conj (a * b)]
  exact h

/-- `AdjointCuffStage R` is canonically isomorphic to `Fin 3 → R` via `(x 0 0, x 0 1, x 1 0)`. -/
def adjointCuffStageEquiv : AdjointCuffStage R ≃ₗ[R] (Fin 3 → R) where
  toFun x := ![x.val 0 0, x.val 0 1, x.val 1 0]
  invFun v := ⟨!![v 0, v 1; v 2, -v 0], by simp [Matrix.trace_fin_two]⟩
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl
  left_inv x := by
    apply Subtype.ext
    have htr : x.val 0 0 + x.val 1 1 = 0 := by
      rw [← Matrix.trace_fin_two]
      exact x.property
    have h11 : x.val 1 1 = -x.val 0 0 := eq_neg_of_add_eq_zero_right htr
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h11]
  right_inv v := by ext i; fin_cases i <;> rfl

/-- `AdjointCuffStage R` is a finite `R`-module over every commutative ring `R`. -/
theorem adjointCuffStage_finite : Module.Finite R (AdjointCuffStage R) :=
  Module.Finite.equiv (adjointCuffStageEquiv (R := R)).symm

/-- `AdjointCuffStage R` is a projective `R`-module over every commutative ring `R`. -/
theorem adjointCuffStage_projective : Module.Projective R (AdjointCuffStage R) :=
  Module.Projective.of_equiv (adjointCuffStageEquiv (R := R)).symm

/-- `adjointCuffTransport 1` is the identity on `AdjointCuffStage R`. -/
@[simp]
theorem adjointCuffTransport_one : adjointCuffTransport (1 : SL) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change ((1 : SL).val * x.val) * ((1 : SL)⁻¹).val = x.val
  rw [inv_one]
  simp

/-- `adjointCuffTransport` is multiplicative in `SL(2, R)`. -/
theorem adjointCuffTransport_mul (a b : SL) :
    adjointCuffTransport (a * b) =
      (adjointCuffTransport a).comp (adjointCuffTransport b) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change ((a * b).val * x.val) * ((a * b)⁻¹).val =
    (a.val * ((b.val * x.val) * (b⁻¹).val)) * (a⁻¹).val
  rw [_root_.mul_inv_rev]
  change ((a.val * b.val) * x.val) * ((b⁻¹).val * (a⁻¹).val) =
    (a.val * ((b.val * x.val) * (b⁻¹).val)) * (a⁻¹).val
  simp only [mul_assoc]

/-- Each oriented cuff lift acts as a linear automorphism on `AdjointCuffStage R`. -/
def adjointCuffTransportEquiv (a : SL) : AdjointCuffStage R ≃ₗ[R] AdjointCuffStage R :=
  LinearEquiv.ofLinearMap (adjointCuffTransport a) (adjointCuffTransport a⁻¹)
    (by rw [← adjointCuffTransport_mul, mul_inv_cancel, adjointCuffTransport_one])
    (by rw [← adjointCuffTransport_mul, inv_mul_cancel, adjointCuffTransport_one])

@[simp]
theorem adjointCuffTransportEquiv_apply (a : SL) (x : AdjointCuffStage R) :
    adjointCuffTransportEquiv a x = adjointCuffTransport a x := rfl

@[simp]
theorem adjointCuffTransportEquiv_symm (a : SL) :
    (adjointCuffTransportEquiv a).symm = adjointCuffTransportEquiv a⁻¹ := by
  ext x
  rfl

/-- `adjointTraceProjection` acts as the identity on traceless matrices `AdjointCuffStage R`. -/
@[simp]
theorem adjointTraceProjection_of_mem [Invertible (2 : R)] (x : AdjointCuffStage R) :
    adjointTraceProjection x.val = x := by
  apply Subtype.ext
  change x.val - ⅟ (2 : R) • x.val.trace • (1 : Mat) = x.val
  rw [show x.val.trace = 0 from x.property, zero_smul, smul_zero, sub_zero]

/-- On the localized pants chart, `adjointCuffTransport a` and `adjointCuffTransport b` have zero
common fixed vectors in `AdjointCuffStage R`. -/
theorem adjointCuff_fixed_eq_zero [Invertible (2 : R)] (a b : SL)
    (h : PantsDivisorIsUnit a b) (x : AdjointCuffStage R)
    (ha : adjointCuffTransport a x = x) (hb : adjointCuffTransport b x = x) : x = 0 := by
  have hr := adjointCuffRetraction_leftInverse a b h x
  rw [ha, hb, sub_self] at hr
  exact hr.symm.trans (map_zero _)

/-- After any module test `T` (including non-flat tests), the tensored adjoint transports have
zero common fixed vectors on `T ⊗[R] AdjointCuffStage R`. -/
theorem adjointCuff_tested_fixed_eq_zero [Invertible (2 : R)] (a b : SL)
    (h : PantsDivisorIsUnit a b) (T : Type) [AddCommGroup T] [Module R T]
    (x : T ⊗[R] AdjointCuffStage R)
    (ha : (adjointCuffTransport a).lTensor T x = x)
    (hb : (adjointCuffTransport b).lTensor T x = x) : x = 0 := by
  obtain ⟨s, hs⟩ := adjointCuff_split_tested a b h T
  have hx := hs x
  rw [ha, hb, sub_self] at hx
  exact hx.symm.trans (map_zero s)

/-- Packaged localized pants-chart splitting on `AdjointCuffStage R`. -/
structure AdjointChartSplittingPackage [Invertible (2 : R)] (a b : SL) where
  /-- The localized pants divisor is a unit in `R`. -/
  pants_unit : PantsDivisorIsUnit a b

/-- The commutator `a * b - b * a` has unit determinant in an `AdjointChartSplittingPackage`. -/
theorem AdjointChartSplittingPackage.det_bracket_isUnit [Invertible (2 : R)] {a b : SL}
    (P : AdjointChartSplittingPackage a b) : IsUnit (a.val * b.val - b.val * a.val).det :=
  isUnit_det_cuffBracket a b P.pants_unit

/-- Chart-level left inverse of the simultaneous adjoint difference. -/
theorem AdjointChartSplittingPackage.retraction_leftInverse [Invertible (2 : R)] {a b : SL}
    (P : AdjointChartSplittingPackage a b) (x : AdjointCuffStage R) :
    adjointCuffRetraction a b (adjointCuffTransport a x - x, adjointCuffTransport b x - x) = x :=
  adjointCuffRetraction_leftInverse a b P.pants_unit x

/-- Tested-module simultaneous splitting for every `R`-module `T`. -/
theorem AdjointChartSplittingPackage.split_tested [Invertible (2 : R)] {a b : SL}
    (P : AdjointChartSplittingPackage a b) (T : Type) [AddCommGroup T] [Module R T] :
    ∃ s : (T ⊗[R] AdjointCuffStage R) × (T ⊗[R] AdjointCuffStage R) →ₗ[R]
      (T ⊗[R] AdjointCuffStage R), ∀ x, s ((adjointCuffTransport a).lTensor T x - x,
        (adjointCuffTransport b).lTensor T x - x) = x :=
  adjointCuff_split_tested a b P.pants_unit T

end AdjointChart

section FiberDescent

variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]

/-- `HasDenseCuffFiber` is invariant under linear equivalence of coefficient modules. -/
theorem hasDenseCuffFiber_of_equiv {W' : Type} [AddCommGroup W'] [Module R W']
    (e : W ≃ₗ[R] W') {A B : W →ₗ[R] W} {A' B' : W' →ₗ[R] W'}
    (hA : ∀ x, e (A x) = A' (e x)) (hB : ∀ x, e (B x) = B' (e x))
    {K : Type} [Field K] [Algebra R K] (F : HasDenseCuffFiber A' B' K) :
    HasDenseCuffFiber A B K := by
  obtain ⟨C, one, D, hD, a, b, j, hj, hdense, readA, readB⟩ := F
  let eK : K ⊗[R] W ≃ₗ[K] K ⊗[R] W' := LinearEquiv.baseChange R K W W' e
  refine ⟨C, one, D, hD, a, b, j.comp eK.toLinearMap, hj.comp eK.injective, hdense, ?_, ?_⟩
  · intro x
    have hcomm : eK (A.lTensor K x) = A'.lTensor K (eK x) := by
      induction x using TensorProduct.inductionOn with
      | tmul c w => simp [eK, LinearEquiv.baseChange_tmul, hA]
      | add x y hx hy => simp [map_add, hx, hy]
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hcomm] using readA (eK x)
  · intro x
    have hcomm : eK (B.lTensor K x) = B'.lTensor K (eK x) := by
      induction x using TensorProduct.inductionOn with
      | tmul c w => simp [eK, LinearEquiv.baseChange_tmul, hB]
      | add x y hx hy => simp [map_add, hx, hy]
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hcomm] using readB (eK x)

/-- Build `HasDenseCuffFiber` directly from `ProjectiveCuffDensityCriteria` on a marked
algebraically closed fiber `K`, chaining Section 2 directly into `CuffFiberDescent`. -/
theorem hasDenseCuffFiber_of_criteria {K : Type} [Field K] [IsAlgClosed K] [Algebra R K]
    {C : DGCat K} {one : C.Obj} (D : Annular.DefectRealization C one) (hD : D.InvariantsVanish)
    (A B : W →ₗ[R] W) (j : K ⊗[R] W →ₗ[K] D.cuffCoefficient) (hj : Function.Injective j)
    (a b : PGL(Fin 2, K⟦X⟧)) (crit : ProjectiveCuffDensityCriteria a b)
    (readA : ∀ x, j (A.lTensor K x) = cuffHolonomy D.cuffCoefficient
      (cuffMatrixArcPoint (k := K) a).ofConv (j x))
    (readB : ∀ x, j (B.lTensor K x) = cuffHolonomy D.cuffCoefficient
      (cuffMatrixArcPoint (k := K) b).ofConv (j x)) :
    HasDenseCuffFiber A B K :=
  hasDenseCuffFiber_of_matrixKernels D hD A B j hj a b readA readB
    crit.order_one_dense crit.all_matrix_kernels

/-- Build `HasDenseCuffFiber` from finite-jet density (`∀ N, CuffJetPairDense a b N`) on a
marked fiber `K`, bridging `BoundaryDensity` into `CuffFiberDescent`. -/
theorem hasDenseCuffFiber_of_jets {K : Type} [Field K] [Algebra R K]
    {C : DGCat K} {one : C.Obj} (D : Annular.DefectRealization C one) (hD : D.InvariantsVanish)
    (A B : W →ₗ[R] W) (j : K ⊗[R] W →ₗ[K] D.cuffCoefficient) (hj : Function.Injective j)
    (a b : ArcGroup.PGL2Arc K →ₐ[K] K) (hjets : ∀ N, CuffJetPairDense a b N)
    (readA : ∀ x, j (A.lTensor K x) = cuffHolonomy D.cuffCoefficient a (j x))
    (readB : ∀ x, j (B.lTensor K x) = cuffHolonomy D.cuffCoefficient b (j x)) :
    HasDenseCuffFiber A B K :=
  ⟨C, one, D, hD, a, b, j, hj, cuffPairDense_of_jets hjets, readA, readB⟩

/-- Packaged fiber-descent data for a finite projective coefficient stage `W` over a chart `R`. -/
structure MarkedFiberDescentPackage (R W : Type) [CommRing R] [AddCommGroup W] [Module R W] where
  /-- Finiteness of the chart stage. -/
  [finite : Module.Finite R W]
  /-- Projectivity of the chart stage. -/
  [projective : Module.Projective R W]
  /-- First cuff transport endomorphism. -/
  A : W →ₗ[R] W
  /-- Second cuff transport endomorphism. -/
  B : W →ₗ[R] W
  /-- Dense marked defect comparison on every maximal geometric fiber. -/
  fibers : ∀ (I : Ideal R) [I.IsMaximal],
    HasDenseCuffFiber A B (AlgebraicClosure I.ResidueField)

/-- Chart-level splitting of the simultaneous cuff difference from `MarkedFiberDescentPackage`. -/
theorem MarkedFiberDescentPackage.chart_split (P : MarkedFiberDescentPackage R W) :
    ∃ r : W × W →ₗ[R] W, ∀ x : W, r (P.A x - x, P.B x - x) = x := by
  let _ := P.finite
  let _ := P.projective
  exact cuff_split_of_geometricFibers P.A P.B fun I _ => (P.fibers I).fixed_eq_zero

/-- Simultaneous splitting survives every module test `T` (including non-flat tests). -/
theorem MarkedFiberDescentPackage.tested_split (P : MarkedFiberDescentPackage R W)
    (T : Type) [AddCommGroup T] [Module R T] :
    ∃ s : (T ⊗[R] W) × (T ⊗[R] W) →ₗ[R] (T ⊗[R] W), ∀ x,
      s (P.A.lTensor T x - x, P.B.lTensor T x - x) = x := by
  let _ := P.finite
  let _ := P.projective
  exact cuff_split_tested_of_markedFibers P.A P.B P.fibers T

/-- On every module test `T`, the tensored transports have zero common fixed vectors. -/
theorem MarkedFiberDescentPackage.tested_fixed_eq_zero (P : MarkedFiberDescentPackage R W)
    (T : Type) [AddCommGroup T] [Module R T] (x : T ⊗[R] W)
    (ha : P.A.lTensor T x = x) (hb : P.B.lTensor T x = x) : x = 0 := by
  obtain ⟨s, hs⟩ := P.tested_split T
  have hx := hs x
  rw [ha, hb, sub_self] at hx
  exact hx.symm.trans (map_zero s)

/-- On every module test `T`, the simultaneous difference `(A_T - id, B_T - id)` is injective. -/
theorem MarkedFiberDescentPackage.tested_difference_injective (P : MarkedFiberDescentPackage R W)
    (T : Type) [AddCommGroup T] [Module R T] :
    Function.Injective (ThreeCuff.difference (P.A.lTensor T) (P.B.lTensor T)) := by
  refine (LinearMap.ker_eq_bot).mp (LinearMap.ker_eq_bot'.mpr fun x hx => ?_)
  change (P.A.lTensor T x - x, P.B.lTensor T x - x) = 0 at hx
  exact P.tested_fixed_eq_zero T x
    (sub_eq_zero.mp (congrArg Prod.fst hx)) (sub_eq_zero.mp (congrArg Prod.snd hx))

/-- Construct `MarkedFiberDescentPackage` directly from projective density criteria
(`ProjectiveCuffDensityCriteria`) on every maximal geometric fiber. -/
def MarkedFiberDescentPackage.ofProjectiveCriteria [Module.Finite R W] [Module.Projective R W]
    (A B : W →ₗ[R] W)
    (hfib : ∀ (I : Ideal R) [I.IsMaximal],
      let K := AlgebraicClosure I.ResidueField
      ∃ (C : DGCat K) (one : C.Obj) (D : Annular.DefectRealization C one)
        (_ : D.InvariantsVanish) (j : K ⊗[R] W →ₗ[K] D.cuffCoefficient)
        (_ : Function.Injective j) (a b : PGL(Fin 2, K⟦X⟧))
        (_ : ProjectiveCuffDensityCriteria a b),
        (∀ x, j (A.lTensor K x) = cuffHolonomy D.cuffCoefficient
          (cuffMatrixArcPoint (k := K) a).ofConv (j x)) ∧
        (∀ x, j (B.lTensor K x) = cuffHolonomy D.cuffCoefficient
          (cuffMatrixArcPoint (k := K) b).ofConv (j x))) :
    MarkedFiberDescentPackage R W where
  A := A
  B := B
  fibers I _ := by
    obtain ⟨C, one, D, hD, j, hj, a, b, crit, readA, readB⟩ := hfib I
    exact hasDenseCuffFiber_of_criteria D hD A B j hj a b crit readA readB

end FiberDescent

section RadialWeightOne

variable {k : Type} [Field k] {C : DGCat k} {one : C.Obj}
  {D : DefectRealization C one} (B : RadialBoundary D)

local notation "SL" => SpecialLinearGroup (Fin 2) k

/-- `B.constantCuffTransport 1` is the identity on `weightOneCuffStage B`. -/
@[simp]
theorem constantCuffTransport_one : B.constantCuffTransport (1 : SL) = LinearMap.id := by
  ext x
  simp [RadialBoundary.constantCuffTransport]

/-- `B.constantCuffTransport` is a group action of `SL(2, k)` on `weightOneCuffStage B`. -/
theorem constantCuffTransport_mul (a b : SL) :
    B.constantCuffTransport (a * b) =
      (B.constantCuffTransport a).comp (B.constantCuffTransport b) := by
  apply LinearMap.ext
  intro x
  change B.adjoint.symm (adjointCuffTransport (a * b) (B.adjoint x)) =
    B.adjoint.symm (adjointCuffTransport a (B.adjoint (B.adjoint.symm
      (adjointCuffTransport b (B.adjoint x)))))
  rw [B.adjoint.apply_symm_apply, adjointCuffTransport_mul]
  rfl

/-- Each constant cuff lift acts as a linear automorphism of `weightOneCuffStage B`. -/
def constantCuffTransportEquiv (a : SL) :
    B.weightOneCuffStage ≃ₗ[k] B.weightOneCuffStage :=
  LinearEquiv.ofLinearMap (B.constantCuffTransport a) (B.constantCuffTransport a⁻¹)
    (by rw [← constantCuffTransport_mul, mul_inv_cancel, constantCuffTransport_one])
    (by rw [← constantCuffTransport_mul, inv_mul_cancel, constantCuffTransport_one])

@[simp]
theorem constantCuffTransportEquiv_apply (a : SL) (x : B.weightOneCuffStage) :
    constantCuffTransportEquiv B a x = B.constantCuffTransport a x := rfl

/-- Explicit pre-tensor linear retraction for the two constant cuff transports on
`weightOneCuffStage B`, transported along `B.adjoint`. -/
def radialCuffRetraction [Invertible (2 : k)] (a b : SL) :
    B.weightOneCuffStage × B.weightOneCuffStage →ₗ[k] B.weightOneCuffStage :=
  B.adjoint.symm.toLinearMap.comp ((adjointCuffRetraction a b).comp
    (B.adjoint.toLinearMap.prodMap B.adjoint.toLinearMap))

/-- `radialCuffRetraction` is a left inverse to the simultaneous constant cuff difference
on `weightOneCuffStage B` whenever `PantsDivisorIsUnit a b`. -/
theorem radialCuffRetraction_leftInverse [Invertible (2 : k)] (a b : SL)
    (h : PantsDivisorIsUnit a b) (x : B.weightOneCuffStage) :
    radialCuffRetraction B a b
      (B.constantCuffTransport a x - x, B.constantCuffTransport b x - x) = x := by
  apply B.adjoint.injective
  change B.adjoint (B.adjoint.symm (adjointCuffRetraction a b
    (B.adjoint (B.constantCuffTransport a x - x),
     B.adjoint (B.constantCuffTransport b x - x)))) = B.adjoint x
  rw [B.adjoint.apply_symm_apply, map_sub, map_sub]
  simp only [RadialBoundary.constantCuffTransport, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, B.adjoint.apply_symm_apply]
  exact adjointCuffRetraction_leftInverse a b h (B.adjoint x)

/-- In ambient cohomology, a vector in `weightOneCuffStage B` fixed by the coaction evaluations
at `projectiveCuffPoint a` and `projectiveCuffPoint b` must vanish on the localized pants chart. -/
theorem radial_coact_fixed_eq_zero [Invertible (2 : k)] (a b : SL)
    (h : PantsDivisorIsUnit a b) (x : B.weightOneCuffStage)
    (ha : Comodule.coactComponent
      (D.coordinates.constantArcCoordinate (projectiveCuffPoint a)).toLinearMap x.val = x.val)
    (hb : Comodule.coactComponent
      (D.coordinates.constantArcCoordinate (projectiveCuffPoint b)).toLinearMap x.val = x.val) :
    x = 0 := by
  have hta : B.constantCuffTransport a x = x :=
    Subtype.ext ((B.constantCuffTransport_coact a x).trans ha)
  have htb : B.constantCuffTransport b x = x :=
    Subtype.ext ((B.constantCuffTransport_coact b x).trans hb)
  have hr := radialCuffRetraction_leftInverse B a b h x
  rw [hta, htb, sub_self] at hr
  exact hr.symm.trans (map_zero _)

/-- Packaged radial weight-one cuff splitting uniting `RadialBoundary`, `CuffAdjointChart`,
`ProjectiveCuffDensity`, and `RadialCuffSplitting`. -/
structure RadialWeightOneSplittingPackage [Invertible (2 : k)]
    (D : DefectRealization C one) (a b : SL) where
  /-- The radial boundary comparison on `D`. -/
  boundary : RadialBoundary D
  /-- The localized pants divisor is a unit in `k`. -/
  pants_unit : PantsDivisorIsUnit a b

/-- Ambient coaction formula for the first cuff in `RadialWeightOneSplittingPackage`. -/
theorem RadialWeightOneSplittingPackage.coact_first [Invertible (2 : k)] {a b : SL}
    (P : RadialWeightOneSplittingPackage D a b) (x : P.boundary.weightOneCuffStage) :
    (P.boundary.constantCuffTransport a x).val =
      Comodule.coactComponent
        (D.coordinates.constantArcCoordinate (projectiveCuffPoint a)).toLinearMap x.val :=
  P.boundary.constantCuffTransport_coact a x

/-- Ambient coaction formula for the second cuff in `RadialWeightOneSplittingPackage`. -/
theorem RadialWeightOneSplittingPackage.coact_second [Invertible (2 : k)] {a b : SL}
    (P : RadialWeightOneSplittingPackage D a b) (x : P.boundary.weightOneCuffStage) :
    (P.boundary.constantCuffTransport b x).val =
      Comodule.coactComponent
        (D.coordinates.constantArcCoordinate (projectiveCuffPoint b)).toLinearMap x.val :=
  P.boundary.constantCuffTransport_coact b x

/-- Simultaneous splitting of the radial weight-one stage after every module test `T`. -/
theorem RadialWeightOneSplittingPackage.split_tested [Invertible (2 : k)] {a b : SL}
    (P : RadialWeightOneSplittingPackage D a b) (T : Type) [AddCommGroup T] [Module k T] :
    ∃ s : (T ⊗[k] P.boundary.weightOneCuffStage) × (T ⊗[k] P.boundary.weightOneCuffStage) →ₗ[k]
      (T ⊗[k] P.boundary.weightOneCuffStage), ∀ x,
      s ((P.boundary.constantCuffTransport a).lTensor T x - x,
        (P.boundary.constantCuffTransport b).lTensor T x - x) = x :=
  P.boundary.constantCuff_split_tested a b P.pants_unit T

end RadialWeightOne

end AdjointFiberAndRadial

/-! ### Section 4: Boundary Defect Localization & Three-Cuff Cohomological Vanishing -/

section DefectAndThreeCuff

section DefectModels

variable {k : Type} [Field k]

/-- `cuffHolonomy W` is compatible with the convolution group structure on `CuffPoint k`:
multiplying two cuff points composes their holonomy endomorphisms. -/
theorem cuffHolonomy_mul (W : ComoduleCat k (ArcGroup.PGL2Arc k)) (g h : CuffPoint k) :
    cuffHolonomy W (g * h).ofConv =
      (cuffHolonomy W g.ofConv).comp (cuffHolonomy W h.ofConv) := by
  let ρ := Comodule.pointsRepresentation (R := k) (A := k) (H := ArcGroup.PGL2Arc k) W
  ext x
  have hmul : ρ (g * h) (1 ⊗ₜ[k] x) = ρ g (ρ h (1 ⊗ₜ[k] x)) := by
    rw [map_mul]; rfl
  have hval := congrArg (TensorProduct.lid k W) hmul
  have hsymm :
      (1 : k) ⊗ₜ[k] (TensorProduct.lid k W) (Comodule.endOfPoint W h.ofConv (1 ⊗ₜ[k] x)) =
        Comodule.endOfPoint W h.ofConv (1 ⊗ₜ[k] x) :=
    (TensorProduct.lid k W).symm_apply_apply (Comodule.endOfPoint W h.ofConv (1 ⊗ₜ[k] x))
  simpa only [cuffHolonomy, ρ, Comodule.pointsRepresentation_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.lid_symm_apply, hsymm] using hval

/-- `cuffHolonomy W` of the identity cuff point is `LinearMap.id`. -/
@[simp]
theorem cuffHolonomy_one (W : ComoduleCat k (ArcGroup.PGL2Arc k)) :
    cuffHolonomy W (1 : CuffPoint k).ofConv = LinearMap.id := by
  let ρ := Comodule.pointsRepresentation (R := k) (A := k) (H := ArcGroup.PGL2Arc k) W
  ext x
  have hone : ρ 1 (1 ⊗ₜ[k] x) = 1 ⊗ₜ[k] x := by rw [map_one]; rfl
  have hval := congrArg (TensorProduct.lid k W) hone
  simpa only [cuffHolonomy, ρ, Comodule.pointsRepresentation_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.lid_symm_apply, TensorProduct.lid_tmul,
    one_smul, LinearMap.id_apply] using hval

/-- Every rational cuff holonomy `cuffHolonomy W g.ofConv` is a linear automorphism of `W`. -/
def cuffHolonomyEquiv (W : ComoduleCat k (ArcGroup.PGL2Arc k)) (g : CuffPoint k) : W ≃ₗ[k] W :=
  LinearEquiv.ofLinearMap (cuffHolonomy W g.ofConv) (cuffHolonomy W g⁻¹.ofConv)
    (by rw [← cuffHolonomy_mul, mul_inv_cancel, cuffHolonomy_one])
    (by rw [← cuffHolonomy_mul, inv_mul_cancel, cuffHolonomy_one])

@[simp]
theorem cuffHolonomyEquiv_apply (W : ComoduleCat k (ArcGroup.PGL2Arc k)) (g : CuffPoint k)
    (x : W) : cuffHolonomyEquiv W g x = cuffHolonomy W g.ofConv x := rfl

/-- `CuffPairDense` is symmetric in the two cuff holonomies. -/
theorem CuffPairDense.symm {a b : ArcGroup.PGL2Arc k →ₐ[k] k} (h : CuffPairDense a b) :
    CuffPairDense b a := by
  intro f hf
  refine h f fun g hg => hf g ?_
  rwa [Set.pair_comm]

/-- `CuffJetPairDense` is symmetric in the two cuff holonomies. -/
theorem CuffJetPairDense.symm {a b : ArcGroup.PGL2Arc k →ₐ[k] k} {N : ℕ}
    (h : CuffJetPairDense a b N) : CuffJetPairDense b a N := by
  intro f hf
  refine h f fun g hg => hf g ?_
  rwa [Set.pair_comm]

/-- Compatibility of `cuffJet` with one-step jet truncation `jetTruncation`. -/
theorem cuffJet_truncate_compat (n : ℕ) (p : CuffPoint k) :
    BialgHom.mapDomain
      (HopfAlgebra.jetTruncation k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) n)
      (cuffJet (n + 1) p) = cuffJet n p := by
  apply ofConv_injective
  refine AlgHom.ext fun x => ?_
  simp only [cuffJet, BialgHom.mapDomain_apply_apply]
  have hcomp := DFunLike.congr_fun (DirectLimit.Bialgebra.of_comp
    (BialgHom.natLERec
      (HopfAlgebra.jetTruncation k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)))
    n.le_succ) x
  simpa only [BialgHom.comp_apply, BialgHom.natLERec_self_succ] using congrArg p.ofConv hcomp

/-- A comodule stage embedded into the degree-two cohomology of any cofiber model `Dplus`
supplied by a distinguished triangle `D.defectUnit → j → boundary` inherits the simultaneous
cuff splitting from `CuffPairDense` and `D.InvariantsVanish` (`BoundaryDefect`). -/
theorem cuff_split_on_cofiber_model {C : DGCat k} {one : C.Obj}
    (D : DefectRealization C one) (invariants : D.InvariantsVanish)
    {Dplus : DerivedCategory D.coordinates.Rep} (j : D.defect ⟶ Dplus)
    (boundary : Dplus ⟶ D.coordinates.unit⟦(1 : ℤ)⟧)
    (hT : Pretriangulated.Triangle.mk D.defectUnit j boundary ∈ distTriang _)
    (W : ComoduleCat k (ArcGroup.PGL2Arc k))
    (ι : W ⟶ D.coordinates.forgetGrading.obj
      ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj Dplus))
    (hι : Function.Injective ι)
    (a b : ArcGroup.PGL2Arc k →ₐ[k] k) (hdense : CuffPairDense a b) :
    ∃ r : W × W →ₗ[k] W, ∀ x : W,
      r (cuffHolonomy W a x - x, cuffHolonomy W b x - x) = x := by
  let e := D.cuffCoefficientIso j boundary hT
  have hinv_inj : Function.Injective (ι ≫ e.inv) := by
    intro x y hxy
    apply hι
    have hcomp : (ι ≫ e.inv) ≫ e.hom = ι := by
      rw [Category.assoc, e.inv_hom_id, Category.comp_id]
    have h1 : ((ι ≫ e.inv) ≫ e.hom) x = ((ι ≫ e.inv) ≫ e.hom) y := by
      rw [ConcreteCategory.comp_apply (ι ≫ e.inv) e.hom,
        ConcreteCategory.comp_apply (ι ≫ e.inv) e.hom, hxy]
    simpa only [hcomp] using h1
  exact D.cuff_split_on_fiber invariants W (ι ≫ e.inv) hinv_inj a b
    (fun _ => cuff_mem_fixed_of_dense W hdense)

/-- From `D.CofiberBound`, `D.InvariantsVanish`, and finite-jet density `∀ N, CuffJetPairDense`,
there exists a degree-`≥ 2` cofiber model `Dplus` such that every comodule stage embedding into
its degree-two rational cohomology admits a simultaneous cuff splitting
(Paper X, l.5026–5044, 5615–5644). -/
theorem exists_cofiber_model_and_split_of_jets {C : DGCat k} {one : C.Obj}
    (D : DefectRealization C one) (hbound : D.CofiberBound) (invariants : D.InvariantsVanish)
    (a b : ArcGroup.PGL2Arc k →ₐ[k] k) (hjets : ∀ N, CuffJetPairDense a b N) :
    ∃ Dplus : DerivedCategory D.coordinates.Rep, Dplus.IsGE 2 ∧
      Nonempty (D.cuffCoefficient ≅ D.coordinates.forgetGrading.obj
        ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj Dplus)) ∧
      ∀ (W : ComoduleCat k (ArcGroup.PGL2Arc k)) (ι : W ⟶ D.cuffCoefficient),
        Function.Injective ι →
        ∃ r : W × W →ₗ[k] W, ∀ x : W,
          r (cuffHolonomy W a x - x, cuffHolonomy W b x - x) = x := by
  obtain ⟨Dplus, hGE, hIso⟩ := D.exists_cuffCoefficient_model hbound
  exact ⟨Dplus, hGE, hIso, fun W ι hι => D.cuff_split_of_jets invariants W ι hι a b hjets⟩

end DefectModels

section ThreeCuffHomology

variable {R : Type} [CommRing R]
variable {U V : Type} [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]

/-- When a linear map `f : U →ₗ[R] V` admits a linear left inverse `s : V →ₗ[R] U`, its cokernel
`V ⧸ f.range` is canonically isomorphic to `LinearMap.ker s`. -/
def cokernelEquivKer (f : U →ₗ[R] V) (s : V →ₗ[R] U) (hs : ∀ x, s (f x) = x) :
    (V ⧸ f.range) ≃ₗ[R] LinearMap.ker s := by
  let proj : V →ₗ[R] LinearMap.ker s :=
    (LinearMap.id - f.comp s).codRestrict (LinearMap.ker s) fun y => by
      change s (y - f (s y)) = 0
      rw [map_sub, hs, sub_self]
  have hvan : f.range ≤ LinearMap.ker proj := by
    rintro y ⟨x, rfl⟩
    change proj (f x) = 0
    apply Subtype.ext
    change f x - f (s (f x)) = 0
    rw [hs, sub_self]
  let fwd : (V ⧸ f.range) →ₗ[R] LinearMap.ker s := f.range.liftQ proj hvan
  let bwd : LinearMap.ker s →ₗ[R] (V ⧸ f.range) := f.range.mkQ.comp (LinearMap.ker s).subtype
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · ext ⟨y, hy⟩
    change y - f (s y) = y
    rw [show s y = 0 from hy, map_zero, sub_zero]
  · apply Submodule.linearMap_qext f.range
    ext y
    change Submodule.Quotient.mk (p := f.range) (y - f (s y)) =
      Submodule.Quotient.mk (p := f.range) y
    rw [Submodule.Quotient.eq]
    have hsub : y - f (s y) - y = -(f (s y)) := by abel
    rw [hsub]
    exact f.range.neg_mem ⟨s y, rfl⟩

/-- When `f : U →ₗ[R] V` has a left inverse `s`, the two-term complex cohomology `(twoTerm f).H`
is canonically isomorphic to `LinearMap.ker s`. -/
def twoTermCohomologyOfRetraction (f : U →ₗ[R] V) (s : V →ₗ[R] U) (hs : ∀ x, s (f x) = x) :
    (twoTerm f).H ≃ₗ[R] LinearMap.ker s := by
  have hker : LinearMap.ker f = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun x hx => by
      have := hs x
      rw [hx, map_zero] at this
      exact this.symm
  let eDrop : (LinearMap.ker f × (V ⧸ f.range)) ≃ₗ[R] (V ⧸ f.range) :=
    { toFun := Prod.snd
      invFun := fun q => (0, q)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨⟨x, hx⟩, q⟩ => by
        have hx0 : x = 0 := by
          rw [hker] at hx
          exact hx
        exact Prod.ext (Subtype.ext hx0.symm) rfl
      right_inv := fun _ => rfl }
  exact ((twoTermCohomology f).trans eDrop).trans (cokernelEquivKer f s hs)

/-- Refinement of `ThreeCuff.cohGE_iff`: the cellular three-cuff cone starts in degree one if and
only if the simultaneous difference map has trivial kernel. -/
theorem threeCuff_cohGE_iff_ker_eq_bot (A B : V →ₗ[R] V) :
    (ThreeCuff.complex A B).CohGE 1 ↔ LinearMap.ker (ThreeCuff.difference A B) = ⊥ := by
  rw [ThreeCuff.cohGE_iff, LinearMap.ker_eq_bot']
  constructor
  · intro h z hz
    change (A z - z, B z - z) = 0 at hz
    exact h z (sub_eq_zero.mp (congrArg Prod.fst hz)) (sub_eq_zero.mp (congrArg Prod.snd hz))
  · intro h z ha hb
    apply h z
    change (A z - z, B z - z) = 0
    rw [ha, hb, sub_self]
    rfl

/-- Whenever the simultaneous cuff difference admits a left inverse `s : V × V →ₗ[R] V`,
the cohomology of the full three-cuff mapping cone is canonically isomorphic to
`LinearMap.ker s`. -/
def threeCuffCohomologyOfRetraction (A B : V →ₗ[R] V) (s : V × V →ₗ[R] V)
    (hs : ∀ x, s (A x - x, B x - x) = x) :
    (ThreeCuff.complex A B).H ≃ₗ[R] LinearMap.ker s :=
  (LinearEquiv.ofBijective (ThreeCuff.retract A B).project.mapH
    (ThreeCuff.retract A B).project_quasiIso).trans
      (twoTermCohomologyOfRetraction (ThreeCuff.difference A B) s hs)

/-- Explicit tested-module retraction built from a chart retraction `s` via tensor product,
giving both `CohGE 1` and the explicit cohomology identification `H ≃ₗ[R] ker s_T`. -/
def testedRetraction (s : V × V →ₗ[R] V) (T : Type) [AddCommGroup T] [Module R T] :
    (T ⊗[R] V) × (T ⊗[R] V) →ₗ[R] (T ⊗[R] V) :=
  (s.lTensor T).comp (TensorProduct.prodRight R R T V V).symm.toLinearMap

/-- `testedRetraction s T` is a left inverse to the tensored simultaneous difference. -/
theorem testedRetraction_leftInverse (A B : V →ₗ[R] V) (s : V × V →ₗ[R] V)
    (hs : ∀ x, s (A x - x, B x - x) = x) (T : Type) [AddCommGroup T] [Module R T]
    (x : T ⊗[R] V) :
    testedRetraction s T (A.lTensor T x - x, B.lTensor T x - x) = x := by
  let d := ((A.lTensor T) - LinearMap.id).prod ((B.lTensor T) - LinearMap.id)
  suffices h : (testedRetraction s T).comp d = LinearMap.id from LinearMap.congr_fun h x
  refine TensorProduct.ext' fun t v => ?_
  simp [testedRetraction, d, LinearMap.lTensor_tmul, ← TensorProduct.tmul_sub, hs]

/-- For every module test `T` (including non-flat tests), a chart retraction `s` yields both
`CohGE 1` and a canonical cohomology isomorphism
`(ThreeCuff.complex (A.lTensor T) (B.lTensor T)).H ≃ₗ[R] LinearMap.ker (testedRetraction s T)`. -/
theorem tested_threeCuff_cohGE_and_cohomology (A B : V →ₗ[R] V) (s : V × V →ₗ[R] V)
    (hs : ∀ x, s (A x - x, B x - x) = x) (T : Type) [AddCommGroup T] [Module R T] :
    (ThreeCuff.complex (A.lTensor T) (B.lTensor T)).CohGE 1 ∧
      Nonempty ((ThreeCuff.complex (A.lTensor T) (B.lTensor T)).H ≃ₗ[R]
        LinearMap.ker (testedRetraction s T)) :=
  ⟨ThreeCuff.tested_cohGE A B T s hs,
    ⟨threeCuffCohomologyOfRetraction (A.lTensor T) (B.lTensor T)
      (testedRetraction s T) (testedRetraction_leftInverse A B s hs T)⟩⟩

/-- Construct a `TestedCuffCone` (`BoundaryLayer`) directly on `ThreeCuff.complex` whenever
the two cuff transports are linear equivalences over a field `k` admitting a simultaneous
retraction `s` (Paper X, l.5591–5644). -/
def testedCuffConeOfThreeCuff {k W : Type} [Field k] [AddCommGroup W] [Module k W]
    (A B : W ≃ₗ[k] W) (s : W × W →ₗ[k] W) (hs : ∀ x, s (A x - x, B x - x) = x) :
    TestedCuffCone (ThreeCuff.complex A.toLinearMap B.toLinearMap) where
  coefficient := W
  A := A
  B := B
  shiftedEdges :=
    (LinearMap.fst k (W × W × W) (W × W × W)).comp
      (LinearMap.fst k ((W × W × W) × (W × W × W)) ((W × W) × W))
  edgesAndShiftedVertices :=
    ((LinearMap.fst k (W × W) W).comp
      (LinearMap.snd k ((W × W × W) × (W × W × W)) ((W × W) × W))).prod
    ((LinearMap.snd k (W × W × W) (W × W × W)).comp
      (LinearMap.fst k ((W × W × W) × (W × W × W)) ((W × W) × W)))
  vertex :=
    (LinearMap.snd k (W × W) W).comp
      (LinearMap.snd k ((W × W × W) × (W × W × W)) ((W × W) × W))
  below h q hlt := by
    rw [eq_bot_iff]
    rintro ⟨⟨x, p⟩, e, t⟩ hdeg
    obtain ⟨hx, hp, he, ht⟩ :=
      (ThreeCuff.complex_deg A.toLinearMap B.toLinearMap h q x p e t).mp hdeg
    have h0 : ¬(h = 0 ∧ q = 0) := by omega
    have h1 : ¬(h = 1 ∧ q = 0) := by omega
    have h2 : ¬(h = 2 ∧ q = 0) := by omega
    simp only [Submodule.mem_bot, hx h0, hp h1, he h1, ht h2]
    rfl
  zero_detect h q h0 := by
    rintro ⟨⟨x, p⟩, e, t⟩ hdeg hx0
    obtain ⟨_, hp, he, ht⟩ :=
      (ThreeCuff.complex_deg A.toLinearMap B.toLinearMap h q x p e t).mp hdeg
    have h1 : ¬(h = 1 ∧ q = 0) := by omega
    have h2 : ¬(h = 2 ∧ q = 0) := by omega
    change x = 0 at hx0
    rw [hx0, hp h1, he h1, ht h2]
    rfl
  zero_face h q h0 := by
    rintro ⟨⟨⟨u, v, w⟩, p⟩, e, t⟩ hdeg
    obtain ⟨_, hp, he, ht⟩ :=
      (ThreeCuff.complex_deg A.toLinearMap B.toLinearMap h q (u, v, w) p e t).mp hdeg
    have h1 : ¬(h = 1 ∧ q = 0) := by omega
    have h2 : ¬(h = 2 ∧ q = 0) := by omega
    rw [hp h1, he h1, ht h2, ThreeCuff.complex_d]
    rfl
  one_face h q h1 := by
    rintro ⟨⟨x, ⟨p, q', r⟩⟩, ⟨g, h'⟩, t⟩ hdeg
    obtain ⟨hx, _, _, ht⟩ :=
      (ThreeCuff.complex_deg A.toLinearMap B.toLinearMap h q x (p, q', r) (g, h') t).mp hdeg
    have h0 : ¬(h = 0 ∧ q = 0) := by omega
    have h2 : ¬(h = 2 ∧ q = 0) := by omega
    rw [hx h0, ht h2, ThreeCuff.complex_d]
    change (p + q' + r) + ((A g - g) + (B h' - h')) = (A g - g) + (B h' - h') + (p + q' + r)
    abel
  leftInverse := s
  split := hs

/-- **Three-cuff vanishing on the localized pants chart**: for any commutative ring `R` with
`Invertible (2 : R)` and `PantsDivisorIsUnit a b`, the cellular three-cuff cone on every
tested adjoint stage `T ⊗[R] AdjointCuffStage R` satisfies `CohGE 1` and its cohomology is
canonically isomorphic to `ker(testedRetraction (adjointCuffRetraction a b) T)`. -/
theorem adjointChart_threeCuff_cohGE [Invertible (2 : R)]
    (a b : SpecialLinearGroup (Fin 2) R) (h : PantsDivisorIsUnit a b)
    (T : Type) [AddCommGroup T] [Module R T] :
    (ThreeCuff.complex ((adjointCuffTransport a).lTensor T)
      ((adjointCuffTransport b).lTensor T)).CohGE 1 ∧
    Nonempty ((ThreeCuff.complex ((adjointCuffTransport a).lTensor T)
      ((adjointCuffTransport b).lTensor T)).H ≃ₗ[R]
      LinearMap.ker (testedRetraction (adjointCuffRetraction a b) T)) :=
  tested_threeCuff_cohGE_and_cohomology (adjointCuffTransport a) (adjointCuffTransport b)
    (adjointCuffRetraction a b) (adjointCuffRetraction_leftInverse a b h) T

/-- **Three-cuff vanishing on the radial weight-one boundary**: on the localized pants chart,
the radial weight-one cellular three-cuff cone satisfies `CohGE 1` and admits a `TestedCuffCone`
structure after every `k`-module test `T` (Paper X, l.4721–4742, 5591–5644). -/
theorem radialWeightOne_threeCuff_cohGE {k : Type} [Field k] [Invertible (2 : k)]
    {C : DGCat k} {one : C.Obj} {D : DefectRealization C one} (B : RadialBoundary D)
    (a b : SpecialLinearGroup (Fin 2) k) (h : PantsDivisorIsUnit a b)
    (T : Type) [AddCommGroup T] [Module k T] :
    (ThreeCuff.complex ((B.constantCuffTransport a).lTensor T)
      ((B.constantCuffTransport b).lTensor T)).CohGE 1 ∧
    Nonempty (TestedCuffCone (ThreeCuff.complex ((B.constantCuffTransport a).lTensor T)
      ((B.constantCuffTransport b).lTensor T))) ∧
    Nonempty ((ThreeCuff.complex ((B.constantCuffTransport a).lTensor T)
      ((B.constantCuffTransport b).lTensor T)).H ≃ₗ[k]
      LinearMap.ker (testedRetraction (radialCuffRetraction B a b) T)) := by
  have hret := radialCuffRetraction_leftInverse B a b h
  have hmain := tested_threeCuff_cohGE_and_cohomology (B.constantCuffTransport a)
    (B.constantCuffTransport b) (radialCuffRetraction B a b) hret T
  let Ae : T ⊗[k] B.weightOneCuffStage ≃ₗ[k] T ⊗[k] B.weightOneCuffStage :=
    LinearEquiv.lTensor T (constantCuffTransportEquiv B a)
  let Be : T ⊗[k] B.weightOneCuffStage ≃ₗ[k] T ⊗[k] B.weightOneCuffStage :=
    LinearEquiv.lTensor T (constantCuffTransportEquiv B b)
  refine ⟨hmain.1, ⟨?_⟩, hmain.2⟩
  exact testedCuffConeOfThreeCuff Ae Be (testedRetraction (radialCuffRetraction B a b) T)
    (testedRetraction_leftInverse _ _ _ hret T)

/-- **Three-cuff vanishing from finite-jet density on a defect stage**: combining
`BoundaryDensity.cuff_split_of_jets`, `cuffHolonomyEquiv`, `testedCuffConeOfThreeCuff`, and
`ThreeCuff.tested_cohGE`. -/
theorem defectStage_threeCuff_cohGE_of_jets {k : Type} [Field k]
    {C : DGCat k} {one : C.Obj} (D : DefectRealization C one)
    (invariants : D.InvariantsVanish) (W : ComoduleCat k (ArcGroup.PGL2Arc k))
    (ι : W ⟶ D.cuffCoefficient) (hι : Function.Injective ι)
    (a b : ArcGroup.PGL2Arc k →ₐ[k] k) (hjets : ∀ N, CuffJetPairDense a b N)
    (T : Type) [AddCommGroup T] [Module k T] :
    (ThreeCuff.complex ((cuffHolonomy W a).lTensor T)
      ((cuffHolonomy W b).lTensor T)).CohGE 1 ∧
    Nonempty (TestedCuffCone (ThreeCuff.complex ((cuffHolonomy W a).lTensor T)
      ((cuffHolonomy W b).lTensor T))) := by
  obtain ⟨r, hr⟩ := D.cuff_split_of_jets invariants W ι hι a b hjets
  refine ⟨ThreeCuff.tested_cohGE _ _ T r hr, ⟨?_⟩⟩
  let Ae : T ⊗[k] W ≃ₗ[k] T ⊗[k] W := LinearEquiv.lTensor T (cuffHolonomyEquiv W (toConv a))
  let Be : T ⊗[k] W ≃ₗ[k] T ⊗[k] W := LinearEquiv.lTensor T (cuffHolonomyEquiv W (toConv b))
  exact testedCuffConeOfThreeCuff Ae Be (testedRetraction r T)
    (testedRetraction_leftInverse _ _ r hr T)

/-- **Three-cuff vanishing from `ProjectiveCuffDensityCriteria` on a defect stage**: combining
Section 2 (`ProjectiveCuffDensityCriteria.cuff_split`) with `ThreeCuff.tested_cohGE` and
`TestedCuffCone`. -/
theorem defectStage_threeCuff_cohGE_of_criteria {k : Type} [Field k] [IsAlgClosed k]
    {C : DGCat k} {one : C.Obj} (D : DefectRealization C one)
    (invariants : D.InvariantsVanish) (W : ComoduleCat k (ArcGroup.PGL2Arc k))
    (ι : W ⟶ D.cuffCoefficient) (hι : Function.Injective ι)
    (a b : PGL(Fin 2, k⟦X⟧)) (crit : ProjectiveCuffDensityCriteria a b)
    (T : Type) [AddCommGroup T] [Module k T] :
    (ThreeCuff.complex ((cuffHolonomy W (cuffMatrixArcPoint a).ofConv).lTensor T)
      ((cuffHolonomy W (cuffMatrixArcPoint b).ofConv).lTensor T)).CohGE 1 ∧
    Nonempty (TestedCuffCone (ThreeCuff.complex
      ((cuffHolonomy W (cuffMatrixArcPoint a).ofConv).lTensor T)
      ((cuffHolonomy W (cuffMatrixArcPoint b).ofConv).lTensor T))) := by
  obtain ⟨r, hr⟩ := crit.cuff_split D invariants W ι hι
  refine ⟨ThreeCuff.tested_cohGE _ _ T r hr, ⟨?_⟩⟩
  let Ae : T ⊗[k] W ≃ₗ[k] T ⊗[k] W :=
    LinearEquiv.lTensor T (cuffHolonomyEquiv W (cuffMatrixArcPoint a))
  let Be : T ⊗[k] W ≃ₗ[k] T ⊗[k] W :=
    LinearEquiv.lTensor T (cuffHolonomyEquiv W (cuffMatrixArcPoint b))
  exact testedCuffConeOfThreeCuff Ae Be (testedRetraction r T)
    (testedRetraction_leftInverse _ _ r hr T)

/-- **Three-cuff vanishing from `MarkedFiberDescentPackage`**: delivers both `CohGE 1` and
a canonical cohomology identification `(ThreeCuff.complex (A_T) (B_T)).H ≃ₗ[R] ker s_T` for
every `R`-module test `T` (including non-flat tests). -/
theorem markedFibers_threeCuff_cohGE_and_cohomology {W : Type} [AddCommGroup W] [Module R W]
    (P : MarkedFiberDescentPackage R W) (T : Type) [AddCommGroup T] [Module R T] :
    (ThreeCuff.complex (P.A.lTensor T) (P.B.lTensor T)).CohGE 1 ∧
    ∃ s : (T ⊗[R] W) × (T ⊗[R] W) →ₗ[R] (T ⊗[R] W),
      (∀ x, s (P.A.lTensor T x - x, P.B.lTensor T x - x) = x) ∧
      Nonempty ((ThreeCuff.complex (P.A.lTensor T) (P.B.lTensor T)).H ≃ₗ[R]
        LinearMap.ker s) := by
  let _ := P.finite
  let _ := P.projective
  obtain ⟨r, hr⟩ := P.chart_split
  refine ⟨ThreeCuff.tested_cohGE_of_markedFibers P.A P.B T P.fibers,
    testedRetraction r T, testedRetraction_leftInverse P.A P.B r hr T,
    ⟨threeCuffCohomologyOfRetraction (P.A.lTensor T) (P.B.lTensor T)
      (testedRetraction r T) (testedRetraction_leftInverse P.A P.B r hr T)⟩⟩

end ThreeCuffHomology

end DefectAndThreeCuff

/-! ### Section 5: Grand Unifying Master Theorems & Assembly Package -/

section MasterAssembly

/-- **Master Theorem 1 (`SL₂` First-Jet Extraction to Projective Arc Density & Defect Splitting)**:
Over an algebraically closed field `k` with `2 ≠ 0`, suppose:
- `a, b ∈ PGL(2, k⟦X⟧)` have constant reductions lifting to polynomially dense `s, t ∈ SL(2, k)`;
- a regular diagonalizable `SL(2, DualNumber k)` first jet `A` with constant eigenbasis
  `diag(u, v)` (`u * v = 1`, `u ≠ v`, `(A.trace ^ 2).snd ≠ 0`) supplies its normalized diagonal
  kernel element in the vanishing-ideal closure of `cuffMatrixJetPair 2 a b`.
Then:
1. Every finite jet stage `JPGL (n + 1)` is separated by `cuffMatrixJetPair (n + 1) a b`;
2. Every successive projective congruence kernel lies in the vanishing-ideal closure;
3. The full rational arc pair `(a, b)` satisfies `CuffPairDense`;
4. For any `DefectRealization` with `CofiberBound` and `InvariantsVanish`, there exists a
   degree-`≥ 2` cofiber model `Dplus` with `D.cuffCoefficient ≅ forgetGrading (H² Dplus)`, and
   on every comodule stage `W ↪ D.cuffCoefficient` and every `k`-module test `T`, the cellular
   three-cuff cone satisfies `CohGE 1` and carries a `TestedCuffCone` structure. -/
theorem master_sl2_to_projective_jet_density {k : Type} [Field k] [IsAlgClosed k]
    (h₂ : (2 : k) ≠ 0) (a b : PGL(Fin 2, k⟦X⟧)) (s t : SpecialLinearGroup (Fin 2) k)
    (ha : ProjGenLinGroup.map PowerSeries.constantCoeff a = SpecialLinearGroup.toPGL s)
    (hb : ProjGenLinGroup.map PowerSeries.constantCoeff b = SpecialLinearGroup.toPGL t)
    (hdense : SL2PairPolyDense s t)
    {u v : k} (huv : u * v = 1) (hne : u ≠ v)
    (A : SpecialLinearGroup (Fin 2) (DualNumber k))
    (h₀ : A.val.map fst = !![u, 0; 0, v]) (htrace : (A.val.trace ^ 2).snd ≠ 0)
    (hmem : ∀ (P : SpecialLinearGroup (Fin 2) (DualNumber k)), P.val.map fst = 1 →
      let Cinv : SpecialLinearGroup (Fin 2) (DualNumber k) :=
        ⟨!![inl v, 0; 0, inl u], by
          simp [det_fin_two, ← TrivSqZeroExt.inl_mul, mul_comm v u, huv]⟩
      ∀ x ∈ HopfIdeal.vanishingIdeal (cuffMatrixJetPair 2 a b),
        (cuffMatrixJetPoint 2 (SpecialLinearGroup.toPGL
          (SpecialLinearGroup.map (dualNumberEquivJetTwo (K := k)).toRingHom
            (A * (P⁻¹ * Cinv * P))))).ofConv x = 0) :
    (∀ (n : ℕ) (x : HopfAlgebra.jetHopfAlgebra k
        (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) (n + 1)),
      (∀ g ∈ cuffMatrixJetPair (n + 1) a b, g.ofConv x = 0) → x = 0) ∧
    (∀ (n : ℕ) (g : PGL(Fin 2, AdjoinRoot (Polynomial.X ^ (n + 2) : k[X]))),
      cuffMatrixReduction (k := k) (n + 1) g = 1 →
      ∀ x ∈ HopfIdeal.vanishingIdeal (cuffMatrixJetPair (n + 2) a b),
        (cuffMatrixJetPoint (n + 2) g).ofConv x = 0) ∧
    CuffPairDense (cuffMatrixArcPoint a).ofConv (cuffMatrixArcPoint b).ofConv ∧
    ∀ {Cat : DGCat k} {one : Cat.Obj} (D : DefectRealization Cat one),
      D.CofiberBound → D.InvariantsVanish →
      (∃ Dplus : DerivedCategory D.coordinates.Rep, Dplus.IsGE 2 ∧
        Nonempty (D.cuffCoefficient ≅ D.coordinates.forgetGrading.obj
          ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj Dplus))) ∧
      ∀ (W : ComoduleCat k (ArcGroup.PGL2Arc k)) (ι : W ⟶ D.cuffCoefficient),
        Function.Injective ι →
        ∀ (T : Type) [AddCommGroup T] [Module k T],
          (ThreeCuff.complex ((cuffHolonomy W (cuffMatrixArcPoint a).ofConv).lTensor T)
            ((cuffHolonomy W (cuffMatrixArcPoint b).ofConv).lTensor T)).CohGE 1 ∧
          Nonempty (TestedCuffCone (ThreeCuff.complex
            ((cuffHolonomy W (cuffMatrixArcPoint a).ofConv).lTensor T)
            ((cuffHolonomy W (cuffMatrixArcPoint b).ofConv).lTensor T))) := by
  obtain ⟨d, hd, hdiag⟩ :=
    firstDiagonalPoint_in_closure_of_regular_firstJet huv hne A h₀ htrace hmem
  let crit : ProjectiveCuffDensityCriteria a b :=
    { two_ne_zero := h₂
      liftA := s
      liftB := t
      constA := ha
      constB := hb
      polyDense := hdense
      firstDiag := d
      firstDiag_ne_zero := hd
      firstDiag_in_closure := hdiag }
  refine ⟨crit.finite_jet_dense, crit.all_matrix_kernels, crit.cuffPairDense, ?_⟩
  intro Cat one D hbound hinv
  refine ⟨D.exists_cuffCoefficient_model hbound, ?_⟩
  intro W ι hι T _ _
  exact defectStage_threeCuff_cohGE_of_criteria D hinv W ι hι a b crit T

/-- **Master Theorem 2 (Maximal-Fiber Projective Criteria to Chart Descent & Tested Three-Cuff
Vanishing)**: On a finite projective coefficient stage `W` over a commutative chart ring `R`,
if every maximal geometric fiber `K = AlgebraicClosure I.ResidueField` admits a marked annular
defect comparison satisfying `ProjectiveCuffDensityCriteria`, then:
1. A single linear left inverse `r : W × W →ₗ[R] W` splits `(A - id, B - id)` over `R`;
2. After every `R`-module test `T` (including non-flat tests), `(A_T - id, B_T - id)` admits a
   linear left inverse `s_T`, is injective, and has zero common fixed vectors;
3. The tested three-cuff mapping cone satisfies `CohGE 1` and its cohomology is canonically
   isomorphic to `LinearMap.ker s_T`. -/
theorem master_markedFibers_localization_cohGE {R W : Type} [CommRing R] [AddCommGroup W]
    [Module R W] [Module.Finite R W] [Module.Projective R W] (A B : W →ₗ[R] W)
    (hfib : ∀ (I : Ideal R) [I.IsMaximal],
      let K := AlgebraicClosure I.ResidueField
      ∃ (C : DGCat K) (one : C.Obj) (D : Annular.DefectRealization C one)
        (_ : D.InvariantsVanish) (j : K ⊗[R] W →ₗ[K] D.cuffCoefficient)
        (_ : Function.Injective j) (a b : PGL(Fin 2, K⟦X⟧))
        (_ : ProjectiveCuffDensityCriteria a b),
        (∀ x, j (A.lTensor K x) = cuffHolonomy D.cuffCoefficient
          (cuffMatrixArcPoint (k := K) a).ofConv (j x)) ∧
        (∀ x, j (B.lTensor K x) = cuffHolonomy D.cuffCoefficient
          (cuffMatrixArcPoint (k := K) b).ofConv (j x))) :
    (∃ r : W × W →ₗ[R] W, ∀ x : W, r (A x - x, B x - x) = x) ∧
    ∀ (T : Type) [AddCommGroup T] [Module R T],
      Function.Injective (ThreeCuff.difference (A.lTensor T) (B.lTensor T)) ∧
      (ThreeCuff.complex (A.lTensor T) (B.lTensor T)).CohGE 1 ∧
      ∃ s : (T ⊗[R] W) × (T ⊗[R] W) →ₗ[R] (T ⊗[R] W),
        (∀ x, s (A.lTensor T x - x, B.lTensor T x - x) = x) ∧
        Nonempty ((ThreeCuff.complex (A.lTensor T) (B.lTensor T)).H ≃ₗ[R]
          LinearMap.ker s) := by
  let P := MarkedFiberDescentPackage.ofProjectiveCriteria A B hfib
  refine ⟨P.chart_split, ?_⟩
  intro T _ _
  obtain ⟨hcoh, s, hs, hH⟩ := markedFibers_threeCuff_cohGE_and_cohomology P T
  exact ⟨P.tested_difference_injective T, hcoh, s, hs, hH⟩

/-- **Master Theorem 3 (Localized Pants Chart Adjoint & Radial Weight-One Localization)**:
Over a field `k` with `Invertible (2 : k)`, for a radial boundary `B : RadialBoundary D` and
constant cuff lifts `a, b ∈ SL(2, k)` with `PantsDivisorIsUnit a b`:
1. `det(a * b - b * a)` is a unit and `AdjointCuffStage k` is finite projective of rank 3;
2. The simultaneous adjoint and radial weight-one cuff differences both admit explicit left
   inverses before and after every `k`-module test `T`;
3. The radial weight-one transports match the ambient rational coaction evaluations at
   `projectiveCuffPoint a` and `projectiveCuffPoint b`;
4. Both tested three-cuff cellular cones satisfy `CohGE 1`, carry `TestedCuffCone` structures,
   and have cohomologies canonically isomorphic to the kernels of their tested retractions. -/
theorem master_adjoint_and_radial_cuff_localization {k : Type} [Field k] [Invertible (2 : k)]
    {C : DGCat k} {one : C.Obj} {D : DefectRealization C one} (B : RadialBoundary D)
    (a b : SpecialLinearGroup (Fin 2) k) (h : PantsDivisorIsUnit a b) :
    IsUnit (a.val * b.val - b.val * a.val).det ∧
    Nonempty (AdjointCuffStage k ≃ₗ[k] (Fin 3 → k)) ∧
    (∀ x : B.weightOneCuffStage,
      (B.constantCuffTransport a x).val =
        Comodule.coactComponent
          (D.coordinates.constantArcCoordinate (projectiveCuffPoint a)).toLinearMap x.val ∧
      (B.constantCuffTransport b x).val =
        Comodule.coactComponent
          (D.coordinates.constantArcCoordinate (projectiveCuffPoint b)).toLinearMap x.val) ∧
    ∀ (T : Type) [AddCommGroup T] [Module k T],
      (ThreeCuff.complex ((adjointCuffTransport a).lTensor T)
        ((adjointCuffTransport b).lTensor T)).CohGE 1 ∧
      Nonempty ((ThreeCuff.complex ((adjointCuffTransport a).lTensor T)
        ((adjointCuffTransport b).lTensor T)).H ≃ₗ[k]
        LinearMap.ker (testedRetraction (adjointCuffRetraction a b) T)) ∧
      (ThreeCuff.complex ((B.constantCuffTransport a).lTensor T)
        ((B.constantCuffTransport b).lTensor T)).CohGE 1 ∧
      Nonempty (TestedCuffCone (ThreeCuff.complex ((B.constantCuffTransport a).lTensor T)
        ((B.constantCuffTransport b).lTensor T))) ∧
      Nonempty ((ThreeCuff.complex ((B.constantCuffTransport a).lTensor T)
        ((B.constantCuffTransport b).lTensor T)).H ≃ₗ[k]
        LinearMap.ker (testedRetraction (radialCuffRetraction B a b) T)) := by
  refine ⟨isUnit_det_cuffBracket a b h, ⟨adjointCuffStageEquiv⟩,
    fun x => ⟨B.constantCuffTransport_coact a x, B.constantCuffTransport_coact b x⟩, ?_⟩
  intro T _ _
  obtain ⟨hAdjCoh, hAdjH⟩ := adjointChart_threeCuff_cohGE a b h T
  obtain ⟨hRadCoh, hRadCone, hRadH⟩ := radialWeightOne_threeCuff_cohGE B a b h T
  exact ⟨hAdjCoh, hAdjH, hRadCoh, hRadCone, hRadH⟩

/-- **Grand Unified Package (`CuffJetSplittingLocalizationPackage`)**:
Collects all four pillars of the cuff jet splitting and localization machinery:
1. A finite projective chart stage `(R, W, A, B)` with marked dense geometric fibers;
2. A field-level `DefectRealization` with `CofiberBound`, `InvariantsVanish`, and a
   `RadialBoundary` over `k` with `Invertible (2 : k)`;
3. Constant pants-chart cuff lifts `a₀, b₀ ∈ SL(2, k)` with `PantsDivisorIsUnit a₀ b₀`;
4. An algebraically closed fiber jet pair `a, b ∈ PGL(2, k⟦X⟧)` satisfying
   `ProjectiveCuffDensityCriteria a b`. -/
structure CuffJetSplittingLocalizationPackage
    (R W k : Type) [CommRing R] [AddCommGroup W] [Module R W]
    [Field k] [IsAlgClosed k] [Invertible (2 : k)]
    {C : DGCat k} {one : C.Obj} (D : DefectRealization C one) where
  /-- Pillar 3 (chart descent): finite projective stage with marked dense maximal fibers. -/
  chartDescent : MarkedFiberDescentPackage R W
  /-- Pillar 4 (defect model): cofiber bound yielding the degree-`≥ 2` model `Dplus`. -/
  cofiberBound : D.CofiberBound
  /-- Pillar 4 (invariants): vanishing of rational arc invariants on `D.cuffCoefficient`. -/
  invariantsVanish : D.InvariantsVanish
  /-- Pillar 3 (radial boundary): radial weight-one comparison on `D`. -/
  radialBoundary : RadialBoundary D
  /-- First constant cuff lift on the localized pants chart. -/
  constCuffA : SpecialLinearGroup (Fin 2) k
  /-- Second constant cuff lift on the localized pants chart. -/
  constCuffB : SpecialLinearGroup (Fin 2) k
  /-- Pillar 3 (adjoint/radial chart): localized pants divisor is a unit. -/
  pantsUnit : PantsDivisorIsUnit constCuffA constCuffB
  /-- First placed projective cuff arc over `k⟦X⟧`. -/
  arcA : PGL(Fin 2, k⟦X⟧)
  /-- Second placed projective cuff arc over `k⟦X⟧`. -/
  arcB : PGL(Fin 2, k⟦X⟧)
  /-- Pillars 1 & 2 (jet congruence + projective density): constant density & first diagonal. -/
  densityCriteria : ProjectiveCuffDensityCriteria arcA arcB

/-- **Grand Master Theorem (`master_cuffJetSplittingLocalization`)**:
From a `CuffJetSplittingLocalizationPackage`, simultaneously derives:
1. **Finite-jet & full arc density** of `(arcA, arcB)` (every finite jet order, every projective
   matrix kernel in closure, and `CuffPairDense`);
2. **Chart-level & arbitrary-test splitting and three-cuff vanishing** on `(R, W, A, B)` for every
   `R`-module test `T` (including non-flat tests), with cohomology `H ≃ₗ[R] ker s_T`;
3. **Adjoint chart & radial weight-one splitting, coaction matching, and three-cuff vanishing**
   for every `k`-module test `T`, including `TestedCuffCone`;
4. **Degree-two defect cofiber model `Dplus`** (`Dplus.IsGE 2`) and tested three-cuff `CohGE 1`
   on every comodule stage `U ↪ D.cuffCoefficient`. -/
theorem master_cuffJetSplittingLocalization
    {R W k : Type} [CommRing R] [AddCommGroup W] [Module R W]
    [Field k] [IsAlgClosed k] [Invertible (2 : k)]
    {C : DGCat k} {one : C.Obj} {D : DefectRealization C one}
    (P : CuffJetSplittingLocalizationPackage R W k D) :
    (∀ (n : ℕ) (x : HopfAlgebra.jetHopfAlgebra k
        (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) (n + 1)),
      (∀ g ∈ cuffMatrixJetPair (n + 1) P.arcA P.arcB, g.ofConv x = 0) → x = 0) ∧
    CuffPairDense (cuffMatrixArcPoint P.arcA).ofConv (cuffMatrixArcPoint P.arcB).ofConv ∧
    (∀ (T : Type) [AddCommGroup T] [Module R T],
      (ThreeCuff.complex (P.chartDescent.A.lTensor T)
        (P.chartDescent.B.lTensor T)).CohGE 1 ∧
      ∃ s : (T ⊗[R] W) × (T ⊗[R] W) →ₗ[R] (T ⊗[R] W),
        (∀ x, s (P.chartDescent.A.lTensor T x - x, P.chartDescent.B.lTensor T x - x) = x) ∧
        Nonempty ((ThreeCuff.complex (P.chartDescent.A.lTensor T)
          (P.chartDescent.B.lTensor T)).H ≃ₗ[R] LinearMap.ker s)) ∧
    (∀ (T : Type) [AddCommGroup T] [Module k T],
      (ThreeCuff.complex ((adjointCuffTransport P.constCuffA).lTensor T)
        ((adjointCuffTransport P.constCuffB).lTensor T)).CohGE 1 ∧
      (ThreeCuff.complex ((P.radialBoundary.constantCuffTransport P.constCuffA).lTensor T)
        ((P.radialBoundary.constantCuffTransport P.constCuffB).lTensor T)).CohGE 1 ∧
      Nonempty (TestedCuffCone (ThreeCuff.complex
        ((P.radialBoundary.constantCuffTransport P.constCuffA).lTensor T)
        ((P.radialBoundary.constantCuffTransport P.constCuffB).lTensor T)))) ∧
    (∃ Dplus : DerivedCategory D.coordinates.Rep, Dplus.IsGE 2 ∧
      Nonempty (D.cuffCoefficient ≅ D.coordinates.forgetGrading.obj
        ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj Dplus))) ∧
    (∀ (U : ComoduleCat k (ArcGroup.PGL2Arc k)) (ι : U ⟶ D.cuffCoefficient),
      Function.Injective ι →
      ∀ (T : Type) [AddCommGroup T] [Module k T],
        (ThreeCuff.complex ((cuffHolonomy U (cuffMatrixArcPoint P.arcA).ofConv).lTensor T)
          ((cuffHolonomy U (cuffMatrixArcPoint P.arcB).ofConv).lTensor T)).CohGE 1) := by
  refine ⟨P.densityCriteria.finite_jet_dense, P.densityCriteria.cuffPairDense, ?_, ?_,
    D.exists_cuffCoefficient_model P.cofiberBound, ?_⟩
  · intro T _ _
    exact markedFibers_threeCuff_cohGE_and_cohomology P.chartDescent T
  · intro T _ _
    have hAdj := (adjointChart_threeCuff_cohGE P.constCuffA P.constCuffB P.pantsUnit T).1
    obtain ⟨hRadCoh, hRadCone, -⟩ :=
      radialWeightOne_threeCuff_cohGE P.radialBoundary P.constCuffA P.constCuffB P.pantsUnit T
    exact ⟨hAdj, hRadCoh, hRadCone⟩
  · intro U ι hι T _ _
    exact (defectStage_threeCuff_cohGE_of_criteria D P.invariantsVanish U ι hι
      P.arcA P.arcB P.densityCriteria T).1

end MasterAssembly

end ExoticS4.Handles.CuffJetSplittingLocalizationAssembly
