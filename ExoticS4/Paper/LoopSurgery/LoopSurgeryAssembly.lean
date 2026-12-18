/-
Paper F, Section 6 (Theorem F:6.1, Lemma F:6.4, Lemma F:6.5, Theorem F:6.9):
non-diagonal Smith-form Hopf pullback, charge-split Tor rank, tubing vanishing,
and homotopy-sphere algebra assembly.
-/
module

public import ExoticS4.Lib.Algebra.ChargeSplitting
public import ExoticS4.Lib.Homological.SkeletalConvergence
public import ExoticS4.Paper.LoopSurgery.HomotopySphereAlgebra
public import ExoticS4.Paper.LoopSurgery.HopfConilpotent
public import ExoticS4.Paper.LoopSurgery.HopfPower
public import ExoticS4.Paper.LoopSurgery.LaurentFactor
public import ExoticS4.Paper.LoopSurgery.MatrixPullback
public import ExoticS4.Paper.LoopSurgery.MeridianTor
public import ExoticS4.Paper.LoopSurgery.Passages
public import ExoticS4.Paper.LoopSurgery.PowerTensor
public import ExoticS4.Paper.LoopSurgery.SmithChanges
public import ExoticS4.Paper.LoopSurgery.SphereTubing
public import ExoticS4.Paper.LoopSurgery.SurfaceClasses

/-!
# Loop surgery assembly (Paper F, Section 6)

This module assembles the algebraic results of Paper F, Section 6:

1. **Laurent pullback comparison**: `laurentTensorEquiv` identifies
   `(⨂[k] _ : Fin r, LaurentPolynomial k) ≃ₐ[k] AddMonoidAlgebra k (Fin r → ℤ)`
   intertwining `matrixPullback k (LaurentPolynomial k) M` with `pullback k M` and
   preserving counits.
2. **Charge-split tensor regrouping**: `chargeZeroHopfAlgebra` equips the charge-zero subalgebra
   `H = E₀` of a commutative cocommutative Hopf algebra `E` with a Hopf algebra structure
   (and proves antipode preservation `antipode_mem_chargeZero` automatically from `ComulMemZero`);
   `chargeSplitTensorEquiv` identifies
   `(⨂[k] _ : Fin r, E) ≃ₐ[k] AddMonoidAlgebra k (Fin r → ℤ) ⊗[k] (⨂[k] _ : Fin r, H)`
   intertwining `matrixPullback k E M` with `pullback k M ⊗ matrixPullback k H M` and counits.
3. **Non-diagonal Smith-form invertibility on the charge-zero Hopf factor**: for any integer
   matrix `A` with `A.det ≠ 0`, `exists_eq_mul_smithDiagonal_mul`, `matrixPullbackEquiv`, and
   `powerMap_bijective_of_degree_bounds` yield the counit-preserving algebra automorphism
   `matrixPullbackHopfEquiv : (⨂[k] _ : Fin r, H) ≃ₐ[k] (⨂[k] _ : Fin r, H)`, a bialgebra
   automorphism of the Hopf algebra `H^{⊗r}` (`matrixPullbackHopfBialgEquiv`).
4. **Theorem F:6.1 unified algebraic assembly**: for arbitrary `A` with `A.det ≠ 0`,
   `RestrictedAlgebra (matrixPullback k E A)` is free over `E^{⊗r}` of rank `|det A|` with
   explicit basis indexed by `CokerTranspose A ≃+ H₂(W)` (via `surfaceClassEquiv`), its
   length-zero quotient is isomorphic to `AddMonoidAlgebra k (CokerTranspose A)` and to
   `AddMonoidAlgebra k H₂(W)` of `finrank = |det A| = Nat.card H₂(W)`, paired with skeletal
   convergence (`GComplex.Filtration.HdegEquiv`).
5. **Lemma F:6.4 and Theorem F:6.9 homotopy-sphere specialization**: combines
   `SignedPassages.undotted_eq_zero` with `HomotopySphereAlgebra` (`H₁ = H₂ = 0` implies
   `r₁ = r₂`, `|det A| = 1`, free rank `1`, length-zero quotient `≃ₐ[k] k`, vanishing of
   undotted sweeps, Künneth vacuum spanning, and integral vanishing outside finitely many primes).
-/

@[expose] public section

noncomputable section

namespace ExoticS4.LoopSurgery.Assembly

open scoped TensorProduct Matrix
open AddMonoidAlgebra Coalgebra LaurentPolynomial PiTensorProduct WithConv
open ExoticS4.ChargeSplitting ExoticS4.LoopSurgery

/-! ### Section 1: Laurent pullback comparison -/

section LaurentComparison

variable {k : Type*} [CommRing k]

/-- The inclusion `ℤ →+ (Fin r → ℤ)` into the `i`th coordinate. -/
def singleIntHom (r : ℕ) (i : Fin r) : ℤ →+ (Fin r → ℤ) where
  toFun n := Pi.single i n
  map_zero' := Pi.single_zero i
  map_add' m n := by
    ext j
    by_cases h : j = i <;> simp [h]

/-- `singleIntHom r i` sends `n` to `Pi.single i n`. -/
theorem singleIntHom_apply (r : ℕ) (i : Fin r) (n : ℤ) :
    singleIntHom r i n = Pi.single i n :=
  rfl

variable (k) in
/-- Forward algebra map `(⨂[k] _ : Fin r, LaurentPolynomial k) →ₐ[k] k[ℤ^r]`. -/
def laurentTensorToFun (r : ℕ) :
    (⨂[k] _ : Fin r, LaurentPolynomial k) →ₐ[k] AddMonoidAlgebra k (Fin r → ℤ) :=
  tensorLift fun i => AddMonoidAlgebra.mapDomainAlgHom k k (singleIntHom r i)

/-- The image of a pure tensor of Laurent monomials under `laurentTensorToFun`. -/
theorem laurentTensorToFun_tprod_T {r : ℕ} (v : Fin r → ℤ) :
    laurentTensorToFun k r (tprod k fun i => (T (v i) : LaurentPolynomial k)) =
      single v (1 : k) := by
  rw [laurentTensorToFun, tensorLift_tprod]
  have hterm : ∀ i : Fin r,
      AddMonoidAlgebra.mapDomainAlgHom k k (singleIntHom r i) (T (v i) : LaurentPolynomial k) =
        single (Pi.single i (v i)) (1 : k) := fun i => by
    unfold T
    rw [mapDomainAlgHom_apply, mapDomain_single, singleIntHom_apply]
  simp_rw [hterm, prod_single, Finset.prod_const_one]
  congr 1
  ext j
  simp

/-- The image of a slot Laurent monomial under `laurentTensorToFun`. -/
theorem laurentTensorToFun_slotInclusion_T {r : ℕ} (i : Fin r) (n : ℤ) :
    laurentTensorToFun k r (slotInclusion k (LaurentPolynomial k) i (T n)) =
      single (Pi.single i n) (1 : k) := by
  rw [laurentTensorToFun, slotInclusion, ← AlgHom.comp_apply, tensorLift_comp_singleAlgHom]
  unfold T
  rw [mapDomainAlgHom_apply, mapDomain_single, singleIntHom_apply]

variable (k) in
/-- Monoid homomorphism sending `v ∈ ℤ^r` to `⊗ᵢ T (v i)` in `(⨂[k] _ : Fin r, k[T, T⁻¹])`. -/
def laurentTensorInvMonoidHom (r : ℕ) :
    Multiplicative (Fin r → ℤ) →* (⨂[k] _ : Fin r, LaurentPolynomial k) where
  toFun v := tprod k fun i => (T (v.toAdd i) : LaurentPolynomial k)
  map_one' := by
    change tprod k (fun _ : Fin r => (T 0 : LaurentPolynomial k)) = 1
    simp only [T_zero, PiTensorProduct.one_def]
    rfl
  map_mul' v w := by
    change tprod k (fun i : Fin r => (T (v.toAdd i + w.toAdd i) : LaurentPolynomial k)) =
      tprod k (fun i => (T (v.toAdd i) : LaurentPolynomial k)) *
        tprod k (fun i => (T (w.toAdd i) : LaurentPolynomial k))
    rw [PiTensorProduct.tprod_mul_tprod]
    congr 1
    funext i
    rw [Pi.mul_apply]
    exact LaurentPolynomial.T_add (R := k) (v.toAdd i) (w.toAdd i)

variable (k) in
/-- Inverse algebra map `k[ℤ^r] →ₐ[k] (⨂[k] _ : Fin r, LaurentPolynomial k)`. -/
def laurentTensorInvFun (r : ℕ) :
    AddMonoidAlgebra k (Fin r → ℤ) →ₐ[k] (⨂[k] _ : Fin r, LaurentPolynomial k) :=
  AddMonoidAlgebra.lift k _ (Fin r → ℤ) (laurentTensorInvMonoidHom k r)

/-- `laurentTensorInvFun` sends `single v 1` to `⊗ᵢ T (v i)`. -/
theorem laurentTensorInvFun_single {r : ℕ} (v : Fin r → ℤ) :
    laurentTensorInvFun k r (single v (1 : k)) =
      tprod k fun i => (T (v i) : LaurentPolynomial k) := by
  rw [laurentTensorInvFun, lift_single, one_smul]
  rfl

variable (k) in
/-- **Laurent tensor-power comparison**: the `r`-fold tensor power of `k[T, T⁻¹]` is
canonically isomorphic as a `k`-algebra to `k[ℤ^r]`. -/
def laurentTensorEquiv (r : ℕ) :
    (⨂[k] _ : Fin r, LaurentPolynomial k) ≃ₐ[k] AddMonoidAlgebra k (Fin r → ℤ) :=
  AlgEquiv.ofAlgHom (laurentTensorToFun k r) (laurentTensorInvFun k r)
    (AddMonoidAlgebra.algHom_ext (fun v => by
      rw [AlgHom.comp_apply, laurentTensorInvFun_single, laurentTensorToFun_tprod_T,
        AlgHom.id_apply]) (Subsingleton.elim _ _))
    (PiTensorProduct.algHom_ext fun i =>
      AddMonoidAlgebra.algHom_ext (fun n => by
        change laurentTensorInvFun k r
            (laurentTensorToFun k r (slotInclusion k (LaurentPolynomial k) i (T n))) =
          slotInclusion k (LaurentPolynomial k) i (T n)
        rw [laurentTensorToFun_slotInclusion_T, laurentTensorInvFun_single, slotInclusion,
          singleAlgHom_apply]
        congr 1
        funext j
        by_cases hji : j = i
        · subst hji; simp [MonoidHom.mulSingle_apply]
        · simp [Pi.single_eq_of_ne hji, MonoidHom.mulSingle_apply,
            Pi.mulSingle_eq_of_ne hji, T_zero]) (Subsingleton.elim _ _))

/-- `laurentTensorEquiv` sends `⊗ᵢ T (v i)` to `single v 1`. -/
theorem laurentTensorEquiv_tprod_T {r : ℕ} (v : Fin r → ℤ) :
    laurentTensorEquiv k r (tprod k fun i => (T (v i) : LaurentPolynomial k)) =
      single v (1 : k) :=
  laurentTensorToFun_tprod_T v

/-- `laurentTensorEquiv` sends `ιᵢ(T n)` to `single (Pi.single i n) 1`. -/
theorem laurentTensorEquiv_slotInclusion_T {r : ℕ} (i : Fin r) (n : ℤ) :
    laurentTensorEquiv k r (slotInclusion k (LaurentPolynomial k) i (T n)) =
      single (Pi.single i n) (1 : k) :=
  laurentTensorToFun_slotInclusion_T i n

/-- The inverse of `laurentTensorEquiv` sends `single v 1` to `⊗ᵢ T (v i)`. -/
theorem laurentTensorEquiv_symm_single {r : ℕ} (v : Fin r → ℤ) :
    (laurentTensorEquiv k r).symm (single v (1 : k)) =
      tprod k fun i => (T (v i) : LaurentPolynomial k) :=
  laurentTensorInvFun_single v

/-- Convolution product of algebra maps out of `k[T, T⁻¹]` evaluated at `T n`. -/
private lemma convMul_apply_T {C : Type*} [CommRing C] [Algebra k C]
    (f g : WithConv (LaurentPolynomial k →ₐ[k] C)) (n : ℤ) :
    (f * g).ofConv (T n) = f.ofConv (T n) * g.ofConv (T n) := by
  change (LinearMap.mul' k C ∘ₗ
    TensorProduct.map f.ofConv.toLinearMap g.ofConv.toLinearMap) (comul (R := k) (T n)) = _
  rw [comul_T]
  simp

/-- Convolution integer power of an algebra map out of `k[T, T⁻¹]` evaluated at `T m`. -/
private lemma convZpow_apply_T {C : Type*} [CommRing C] [Algebra k C]
    (f : WithConv (LaurentPolynomial k →ₐ[k] C)) (d m : ℤ) :
    (f ^ d).ofConv (T m) = f.ofConv (T (d * m)) := by
  induction d using Int.induction_on with
  | zero =>
    change (Algebra.ofId k C).comp (Bialgebra.counitAlgHom k (LaurentPolynomial k)) (T m) =
      f.ofConv (T (0 * m))
    simp [T_zero]
  | succ d ih =>
    rw [zpow_add_one, convMul_apply_T, ih, ← map_mul, ← T_add]
    congr 2
    ring
  | pred d ih =>
    have hinv : f⁻¹.ofConv (T m) = f.ofConv (T (-m)) := by
      rw [convInv_def, ofConv_toConv, AlgHom.comp_apply]
      change f.ofConv (HopfAlgebra.antipode k (T m)) = f.ofConv (T (-m))
      rw [LaurentPolynomial.antipode_T]
    rw [zpow_sub_one, convMul_apply_T, ih, hinv, ← map_mul, ← T_add]
    congr 2
    ring

/-- Finite convolution product of algebra maps out of `k[T, T⁻¹]` evaluated at `T m`. -/
private lemma convProd_apply_T {ι C : Type*} [CommRing C] [Algebra k C] (s : Finset ι)
    (f : ι → WithConv (LaurentPolynomial k →ₐ[k] C)) (m : ℤ) :
    (∏ i ∈ s, f i).ofConv (T m) = ∏ i ∈ s, (f i).ofConv (T m) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change (Algebra.ofId k C).comp (Bialgebra.counitAlgHom k (LaurentPolynomial k)) (T m) = 1
    simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, convMul_apply_T, ih, Finset.prod_insert hi]

variable (k) in
/-- **Laurent pullback comparison**: `laurentTensorEquiv` intertwines the Hopf matrix pullback
`matrixPullback k (LaurentPolynomial k) M` with `pullback k M` on `k[ℤ^r]`. -/
theorem laurentTensorEquiv_comp_matrixPullback {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) :
    (laurentTensorEquiv k r).toAlgHom.comp (matrixPullback k (LaurentPolynomial k) M) =
      (pullback k M).comp (laurentTensorEquiv k r).toAlgHom := by
  refine PiTensorProduct.algHom_ext fun j => AddMonoidAlgebra.algHom_ext (fun m => ?_)
    (Subsingleton.elim _ _)
  change laurentTensorEquiv k r
      ((matrixPullback k (LaurentPolynomial k) M).comp
        (slotInclusion k (LaurentPolynomial k) j) (T m)) =
    pullback k M (laurentTensorEquiv k r (slotInclusion k (LaurentPolynomial k) j (T m)))
  rw [← ofConv_toConv ((matrixPullback k (LaurentPolynomial k) M).comp
      (slotInclusion k (LaurentPolynomial k) j)),
    toConv_matrixPullback_comp_slotInclusion, convProd_apply_T, map_prod,
    laurentTensorEquiv_slotInclusion_T, pullback_single]
  have hterm : ∀ i : Fin r,
      laurentTensorEquiv k r ((toConv (slotInclusion k (LaurentPolynomial k) i) ^ M j i).ofConv
        (T m)) = single (Pi.single i (M j i * m)) (1 : k) := fun i => by
    rw [convZpow_apply_T, ofConv_toConv, laurentTensorEquiv_slotInclusion_T]
  simp_rw [hterm, prod_single, Finset.prod_const_one]
  congr 1
  ext i
  have hL : (∑ x : Fin r, Pi.single x (M j x * m)) i = M j i * m := by
    simp
  have hR : exponentMap M (Pi.single j m) i = M j i * m := by
    simp only [exponentMap_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      simp [Pi.single_eq_of_ne hl]
    · simp
  exact hL.trans hR.symm

/-- Pointwise form of `laurentTensorEquiv_comp_matrixPullback`. -/
theorem laurentTensorEquiv_matrixPullback {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ)
    (x : ⨂[k] _ : Fin r, LaurentPolynomial k) :
    laurentTensorEquiv k r (matrixPullback k (LaurentPolynomial k) M x) =
      pullback k M (laurentTensorEquiv k r x) :=
  DFunLike.congr_fun (laurentTensorEquiv_comp_matrixPullback k M) x

variable (k) in
/-- `laurentTensorEquiv` preserves counits. -/
theorem counit_comp_laurentTensorEquiv (r : ℕ) :
    (counit k (Fin r → ℤ)).comp (laurentTensorEquiv k r).toAlgHom =
      tensorCounit k (LaurentPolynomial k) := by
  refine PiTensorProduct.algHom_ext fun i => AddMonoidAlgebra.algHom_ext (fun n => ?_)
    (Subsingleton.elim _ _)
  change counit k (Fin r → ℤ)
      (laurentTensorEquiv k r (slotInclusion k (LaurentPolynomial k) i (T n))) =
    (tensorCounit k (LaurentPolynomial k)).comp (slotInclusion k (LaurentPolynomial k) i) (T n)
  rw [laurentTensorEquiv_slotInclusion_T, counit_single, tensorCounit, slotInclusion,
    tensorLift_comp_singleAlgHom]
  change (1 : k) = Coalgebra.counit (R := k) (T n : LaurentPolynomial k)
  rw [counit_T]

/-- Pointwise form of `counit_comp_laurentTensorEquiv`. -/
theorem counit_laurentTensorEquiv {r : ℕ} (x : ⨂[k] _ : Fin r, LaurentPolynomial k) :
    counit k (Fin r → ℤ) (laurentTensorEquiv k r x) =
      tensorCounit k (LaurentPolynomial k) x :=
  DFunLike.congr_fun (counit_comp_laurentTensorEquiv k r) x

end LaurentComparison

/-! ### Section 2: Charge-zero Hopf algebra and charge-split tensor regrouping -/

section ChargeZeroHopf

variable {k E : Type*} [CommRing k] [Ring E] [HopfAlgebra k E]
  (𝓔 : ℤ → Submodule k E) [SetLike.GradedMonoid 𝓔] [DirectSum.Decomposition 𝓔]

/-- The antipode of `E` preserves the charge-zero subalgebra `E₀`. -/
def AntipodeMemZero : Prop :=
  ∀ x ∈ 𝓔 0, HopfAlgebra.antipode k x ∈ 𝓔 0

/-- The projection to charge zero vanishes on nonzero homogeneous components. -/
private theorem coe_projZero_of_mem_ne {b : ℤ} (hb : b ≠ 0) {y : E} (hy : y ∈ 𝓔 b) :
    (projZero 𝓔 y : E) = 0 := by
  change (DirectSum.decompose 𝓔 y 0 : E) = 0
  rw [DirectSum.decompose_of_mem_ne 𝓔 hy hb]

/-- Right multiplication by a charge-zero element commutes with projection to charge zero. -/
theorem projZero_mul_right (y : E) (z : chargeZero 𝓔) :
    projZero 𝓔 (y * (z : E)) = projZero 𝓔 y * z := by
  induction y using DirectSum.Decomposition.inductionOn 𝓔 with
  | zero => simp
  | add y₁ y₂ hy₁ hy₂ => rw [add_mul, map_add, map_add, add_mul, hy₁, hy₂]
  | @homogeneous b y =>
    have hmul : (y : E) * (z : E) ∈ 𝓔 b := by
      simpa using SetLike.GradedMul.mul_mem y.property (mem_chargeZero.1 z.property)
    ext
    by_cases hb : b = 0
    · subst hb
      rw [coe_projZero_of_mem hmul, Subalgebra.coe_mul, coe_projZero_of_mem y.property]
    · rw [coe_projZero_of_mem_ne 𝓔 hb hmul, Subalgebra.coe_mul,
        coe_projZero_of_mem_ne 𝓔 hb y.property, zero_mul]

/-- Left multiplication by a charge-zero element commutes with projection to charge zero. -/
theorem projZero_mul_left (z : chargeZero 𝓔) (y : E) :
    projZero 𝓔 ((z : E) * y) = z * projZero 𝓔 y := by
  induction y using DirectSum.Decomposition.inductionOn 𝓔 with
  | zero => simp
  | add y₁ y₂ hy₁ hy₂ => rw [mul_add, map_add, map_add, mul_add, hy₁, hy₂]
  | @homogeneous b y =>
    have hmul : (z : E) * (y : E) ∈ 𝓔 b := by
      simpa using SetLike.GradedMul.mul_mem (mem_chargeZero.1 z.property) y.property
    ext
    by_cases hb : b = 0
    · subst hb
      rw [coe_projZero_of_mem hmul, Subalgebra.coe_mul, coe_projZero_of_mem y.property]
    · rw [coe_projZero_of_mem_ne 𝓔 hb hmul, Subalgebra.coe_mul,
        coe_projZero_of_mem_ne 𝓔 hb y.property, mul_zero]

/-- The antipode on `H = E₀`: the antipode of `E` restricted to `E₀` and projected to `E₀`. -/
def chargeZeroAntipode : chargeZero 𝓔 →ₗ[k] chargeZero 𝓔 :=
  projZero 𝓔 ∘ₗ HopfAlgebra.antipode k ∘ₗ (chargeZero 𝓔).val.toLinearMap

/-- The Hopf algebra structure on the charge-zero subalgebra `H = E₀` restricted from `E`,
requiring only `ComulMemZero 𝓔`. -/
abbrev chargeZeroHopfAlgebra (hΔ : ComulMemZero 𝓔) : HopfAlgebra k (chargeZero 𝓔) :=
  { toBialgebra := chargeZeroBialgebra 𝓔 hΔ
    antipode := chargeZeroAntipode 𝓔
    mul_antipode_rTensor_comul := by
      have hstep :
          LinearMap.mul' k (chargeZero 𝓔) ∘ₗ
            (chargeZeroAntipode 𝓔).rTensor (chargeZero 𝓔) =
          projZero 𝓔 ∘ₗ LinearMap.mul' k E ∘ₗ (HopfAlgebra.antipode k).rTensor E ∘ₗ
            TensorProduct.map (chargeZero 𝓔).val.toLinearMap (chargeZero 𝓔).val.toLinearMap :=
        TensorProduct.ext' fun a b =>
          (projZero_mul_right 𝓔 (HopfAlgebra.antipode k (a : E)) b).symm
      refine LinearMap.ext fun x => ?_
      change (LinearMap.mul' k (chargeZero 𝓔) ∘ₗ
        (chargeZeroAntipode 𝓔).rTensor (chargeZero 𝓔)) (chargeZeroComul 𝓔 x) =
        algebraMap k (chargeZero 𝓔) (chargeZeroCounit 𝓔 x)
      rw [hstep, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        map_val_chargeZeroComul hΔ x, HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) (x : E)]
      ext
      exact coe_projZero_of_mem (mem_chargeZero.1 (algebraMap k (chargeZero 𝓔) _).property)
    mul_antipode_lTensor_comul := by
      have hstep :
          LinearMap.mul' k (chargeZero 𝓔) ∘ₗ
            (chargeZeroAntipode 𝓔).lTensor (chargeZero 𝓔) =
          projZero 𝓔 ∘ₗ LinearMap.mul' k E ∘ₗ (HopfAlgebra.antipode k).lTensor E ∘ₗ
            TensorProduct.map (chargeZero 𝓔).val.toLinearMap (chargeZero 𝓔).val.toLinearMap :=
        TensorProduct.ext' fun a b =>
          (projZero_mul_left 𝓔 a (HopfAlgebra.antipode k (b : E))).symm
      refine LinearMap.ext fun x => ?_
      change (LinearMap.mul' k (chargeZero 𝓔) ∘ₗ
        (chargeZeroAntipode 𝓔).lTensor (chargeZero 𝓔)) (chargeZeroComul 𝓔 x) =
        algebraMap k (chargeZero 𝓔) (chargeZeroCounit 𝓔 x)
      rw [hstep, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        map_val_chargeZeroComul hΔ x, HopfAlgebra.mul_antipode_lTensor_comul_apply (R := k) (x : E)]
      ext
      exact coe_projZero_of_mem (mem_chargeZero.1 (algebraMap k (chargeZero 𝓔) _).property) }

/-- The inclusion `H = E₀ → E` as a bialgebra homomorphism. -/
def chargeZeroValBialgHom (hΔ : ComulMemZero 𝓔) :
    letI := chargeZeroBialgebra 𝓔 hΔ
    chargeZero 𝓔 →ₐc[k] E :=
  letI := chargeZeroBialgebra 𝓔 hΔ
  { (chargeZero 𝓔).val with
    counit_comp := rfl
    map_comp_comul := map_val_comp_chargeZeroComul hΔ }

/-- Any bialgebra homomorphism between Hopf algebras intertwines the antipodes. -/
theorem bialgHom_comp_antipode {A B : Type*} [Ring A] [Ring B]
    [HopfAlgebra k A] [HopfAlgebra k B] (f : A →ₐc[k] B) :
    f.toLinearMap ∘ₗ HopfAlgebra.antipode k = HopfAlgebra.antipode k ∘ₗ f.toLinearMap := by
  have hL : toConv (HopfAlgebra.antipode k ∘ₗ f.toLinearMap) * toConv f.toLinearMap = 1 := by
    apply WithConv.ext
    ext x
    change (LinearMap.mul' k B ∘ₗ
      TensorProduct.map (HopfAlgebra.antipode k ∘ₗ f.toLinearMap) f.toLinearMap)
      (comul (R := k) x) = algebraMap k B (Coalgebra.counit (R := k) x)
    have hmap : TensorProduct.map (HopfAlgebra.antipode k ∘ₗ f.toLinearMap) f.toLinearMap =
        TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id ∘ₗ
          TensorProduct.map f.toLinearMap f.toLinearMap :=
      TensorProduct.ext' fun _ _ => rfl
    rw [hmap, ← LinearMap.comp_assoc, LinearMap.comp_apply, LinearMap.comp_apply]
    have hcomul : TensorProduct.map f.toLinearMap f.toLinearMap (comul (R := k) x) =
        comul (R := k) (f x) :=
      LinearMap.congr_fun f.toCoalgHom.map_comp_comul x
    rw [hcomul]
    change (LinearMap.mul' k B) ((HopfAlgebra.antipode k).rTensor B (comul (R := k) (f x))) = _
    rw [HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) (f x)]
    exact congrArg (algebraMap k B) (LinearMap.congr_fun f.toCoalgHom.counit_comp x)
  have hR : toConv f.toLinearMap * toConv (f.toLinearMap ∘ₗ HopfAlgebra.antipode k) = 1 := by
    apply WithConv.ext
    ext x
    change (LinearMap.mul' k B ∘ₗ
      TensorProduct.map f.toLinearMap (f.toLinearMap ∘ₗ HopfAlgebra.antipode k))
      (comul (R := k) x) = algebraMap k B (Coalgebra.counit (R := k) x)
    have hmap : LinearMap.mul' k B ∘ₗ
          TensorProduct.map f.toLinearMap (f.toLinearMap ∘ₗ HopfAlgebra.antipode k) =
        f.toLinearMap ∘ₗ LinearMap.mul' k A ∘ₗ
          TensorProduct.map LinearMap.id (HopfAlgebra.antipode k) :=
      TensorProduct.ext' fun a b => by
        simp [map_mul]
    rw [hmap, LinearMap.comp_apply, LinearMap.comp_apply]
    change f ((LinearMap.mul' k A) ((HopfAlgebra.antipode k).lTensor A (comul (R := k) x))) = _
    rw [HopfAlgebra.mul_antipode_lTensor_comul_apply (R := k) x, AlgHomClass.commutes]
  have heq : toConv (f.toLinearMap ∘ₗ HopfAlgebra.antipode k) =
      toConv (HopfAlgebra.antipode k ∘ₗ f.toLinearMap) := by
    calc toConv (f.toLinearMap ∘ₗ HopfAlgebra.antipode k)
        = 1 * toConv (f.toLinearMap ∘ₗ HopfAlgebra.antipode k) := (one_mul _).symm
      _ = (toConv (HopfAlgebra.antipode k ∘ₗ f.toLinearMap) * toConv f.toLinearMap) *
            toConv (f.toLinearMap ∘ₗ HopfAlgebra.antipode k) := by rw [hL]
      _ = toConv (HopfAlgebra.antipode k ∘ₗ f.toLinearMap) *
            (toConv f.toLinearMap * toConv (f.toLinearMap ∘ₗ HopfAlgebra.antipode k)) :=
          mul_assoc _ _ _
      _ = toConv (HopfAlgebra.antipode k ∘ₗ f.toLinearMap) := by rw [hR, mul_one]
  exact congrArg ofConv heq

/-- Under `ComulMemZero 𝓔`, the antipode of `H = E₀` is the restriction of the antipode of `E`. -/
theorem coe_chargeZeroAntipode (hΔ : ComulMemZero 𝓔) (x : chargeZero 𝓔) :
    (chargeZeroAntipode 𝓔 x : E) = HopfAlgebra.antipode k (x : E) := by
  let _ := chargeZeroHopfAlgebra 𝓔 hΔ
  exact LinearMap.congr_fun (bialgHom_comp_antipode (chargeZeroValBialgHom 𝓔 hΔ)) x

/-- Under `ComulMemZero 𝓔`, the antipode of `E` automatically preserves `E₀`. -/
theorem antipode_mem_chargeZero (hΔ : ComulMemZero 𝓔) : AntipodeMemZero (k := k) 𝓔 :=
  fun x hx => by
    rw [← coe_chargeZeroAntipode 𝓔 hΔ ⟨x, mem_chargeZero.2 hx⟩]
    exact mem_chargeZero.1 (chargeZeroAntipode 𝓔 ⟨x, mem_chargeZero.2 hx⟩).property

/-- If `E` is cocommutative over any commutative ring `k`, so is `chargeZero 𝓔`. -/
theorem isCocomm_chargeZero_of_commRing [Coalgebra.IsCocomm k E] (hΔ : ComulMemZero 𝓔) :
    letI := chargeZeroCoalgebra 𝓔 hΔ
    Coalgebra.IsCocomm k (chargeZero 𝓔) := by
  let _ := chargeZeroCoalgebra 𝓔 hΔ
  refine ⟨LinearMap.ext fun x => map_val_injective 𝓔 ?_⟩
  change TensorProduct.map (chargeZero 𝓔).val.toLinearMap (chargeZero 𝓔).val.toLinearMap
      (TensorProduct.comm k _ _ (chargeZeroComul 𝓔 x)) =
    TensorProduct.map (chargeZero 𝓔).val.toLinearMap (chargeZero 𝓔).val.toLinearMap
      (chargeZeroComul 𝓔 x)
  rw [TensorProduct.map_comm, map_val_chargeZeroComul hΔ, Coalgebra.comm_comul]

end ChargeZeroHopf

section Regrouping

variable {k : Type*} [CommRing k]

/-- Precomposition with a bialgebra homomorphism is a monoid homomorphism of convolution
monoids `WithConv (B →ₐ[k] C) →* WithConv (A →ₐ[k] C)`. -/
def convPrecompHom {A B C : Type*} [CommRing A] [CommRing B] [Bialgebra k A] [Bialgebra k B]
    [CommRing C] [Algebra k C] (f : A →ₐc[k] B) :
    WithConv (B →ₐ[k] C) →* WithConv (A →ₐ[k] C) where
  toFun g := toConv (g.ofConv.comp f.toAlgHom)
  map_one' := by
    apply WithConv.ext
    ext x
    change Algebra.ofId k C (Coalgebra.counit (R := k) (f x)) =
      Algebra.ofId k C (Coalgebra.counit (R := k) x)
    exact congrArg (Algebra.ofId k C) (LinearMap.congr_fun f.toCoalgHom.counit_comp x)
  map_mul' g h := by
    apply WithConv.ext
    ext x
    change (LinearMap.mul' k C ∘ₗ TensorProduct.map g.ofConv.toLinearMap h.ofConv.toLinearMap)
        (comul (R := k) (f x)) =
      (LinearMap.mul' k C ∘ₗ TensorProduct.map (g.ofConv.comp f.toAlgHom).toLinearMap
        (h.ofConv.comp f.toAlgHom).toLinearMap) (comul (R := k) x)
    have hcomul : comul (R := k) (f x) =
        TensorProduct.map f.toLinearMap f.toLinearMap (comul (R := k) x) :=
      (LinearMap.congr_fun f.toCoalgHom.map_comp_comul x).symm
    rw [hcomul]
    change (LinearMap.mul' k C ∘ₗ
      (TensorProduct.map g.ofConv.toLinearMap h.ofConv.toLinearMap ∘ₗ
        TensorProduct.map f.toLinearMap f.toLinearMap)) (comul (R := k) x) = _
    rw [← TensorProduct.map_comp]
    rfl

/-- Evaluation of `convPrecompHom`. -/
theorem convPrecompHom_apply {A B C : Type*} [CommRing A] [CommRing B] [Bialgebra k A]
    [Bialgebra k B] [CommRing C] [Algebra k C] (f : A →ₐc[k] B) (g : WithConv (B →ₐ[k] C)) :
    convPrecompHom f g = toConv (g.ofConv.comp f.toAlgHom) :=
  rfl

variable (k) in
/-- Left inclusion `A →ₐc[k] A ⊗[k] B`, `a ↦ a ⊗ₜ 1`, as a bialgebra homomorphism. -/
def includeLeftBialgHom (A B : Type*) [CommRing A] [CommRing B] [Bialgebra k A] [Bialgebra k B] :
    A →ₐc[k] A ⊗[k] B :=
  { (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B) with
    counit_comp := by
      ext a
      simp
    map_comp_comul := by
      ext a
      change TensorProduct.map Algebra.TensorProduct.includeLeft.toLinearMap
          Algebra.TensorProduct.includeLeft.toLinearMap (comul (R := k) a) =
        comul (R := k) (a ⊗ₜ[k] (1 : B))
      rw [TensorProduct.comul_tmul, Bialgebra.comul_one]
      have haux : ∀ w : A ⊗[k] A,
          TensorProduct.map Algebra.TensorProduct.includeLeft.toLinearMap
            Algebra.TensorProduct.includeLeft.toLinearMap w =
          TensorProduct.AlgebraTensorModule.tensorTensorTensorComm k k k k A A B B
            (w ⊗ₜ[k] ((1 : B) ⊗ₜ[k] (1 : B))) := fun w => by
        induction w using TensorProduct.inductionOn with
        | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
        | tmul a₁ a₂ => rfl
      exact haux (comul (R := k) a) }

variable (k) in
/-- Right inclusion `B →ₐc[k] A ⊗[k] B`, `b ↦ 1 ⊗ₜ b`, as a bialgebra homomorphism. -/
def includeRightBialgHom (A B : Type*) [CommRing A] [CommRing B] [Bialgebra k A] [Bialgebra k B] :
    B →ₐc[k] A ⊗[k] B :=
  { (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B) with
    counit_comp := by
      ext b
      simp
    map_comp_comul := by
      ext b
      change TensorProduct.map Algebra.TensorProduct.includeRight.toLinearMap
          Algebra.TensorProduct.includeRight.toLinearMap (comul (R := k) b) =
        comul (R := k) ((1 : A) ⊗ₜ[k] b)
      rw [TensorProduct.comul_tmul, Bialgebra.comul_one]
      have haux : ∀ w : B ⊗[k] B,
          TensorProduct.map Algebra.TensorProduct.includeRight.toLinearMap
            Algebra.TensorProduct.includeRight.toLinearMap w =
          TensorProduct.AlgebraTensorModule.tensorTensorTensorComm k k k k A A B B
            (((1 : A) ⊗ₜ[k] (1 : A)) ⊗ₜ[k] w) := fun w => by
        induction w using TensorProduct.inductionOn with
        | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
        | tmul b₁ b₂ => rfl
      exact haux (comul (R := k) b) }

/-- Functoriality of `⨂[k] _ : ι, -` on algebra homomorphisms. -/
def piTensorMap {E F ι : Type*} [Fintype ι] [DecidableEq ι] [CommRing E] [CommRing F]
    [Algebra k E] [Algebra k F] (f : E →ₐ[k] F) :
    (⨂[k] _ : ι, E) →ₐ[k] (⨂[k] _ : ι, F) :=
  tensorLift fun i => (singleAlgHom (R := k) (A := fun _ : ι => F) i).comp f

/-- `piTensorMap` on a pure tensor. -/
theorem piTensorMap_tprod {E F ι : Type*} [Fintype ι] [DecidableEq ι] [CommRing E] [CommRing F]
    [Algebra k E] [Algebra k F] (f : E →ₐ[k] F) (x : ι → E) :
    piTensorMap f (tprod k x) = tprod k fun i => f (x i) := by
  rw [piTensorMap, tensorLift_tprod, tprod_eq_prod_singleAlgHom]
  rfl

/-- `piTensorMap` composed with a slot inclusion. -/
theorem piTensorMap_comp_singleAlgHom {E F ι : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing E] [CommRing F] [Algebra k E] [Algebra k F] (f : E →ₐ[k] F) (i : ι) :
    (piTensorMap (ι := ι) f).comp (singleAlgHom i) = (singleAlgHom i).comp f :=
  tensorLift_comp_singleAlgHom (fun j => (singleAlgHom (R := k) (A := fun _ : ι => F) j).comp f) i

/-- Functoriality of `⨂[k] _ : ι, -` on algebra equivalences. -/
def piTensorCongr {E F ι : Type*} [Fintype ι] [DecidableEq ι] [CommRing E] [CommRing F]
    [Algebra k E] [Algebra k F] (e : E ≃ₐ[k] F) :
    (⨂[k] _ : ι, E) ≃ₐ[k] (⨂[k] _ : ι, F) :=
  AlgEquiv.ofAlgHom (piTensorMap e.toAlgHom) (piTensorMap e.symm.toAlgHom)
    (PiTensorProduct.algHom_ext fun i => by
      rw [AlgHom.comp_assoc, piTensorMap_comp_singleAlgHom, ← AlgHom.comp_assoc,
        piTensorMap_comp_singleAlgHom, AlgHom.comp_assoc]
      ext x
      simp)
    (PiTensorProduct.algHom_ext fun i => by
      rw [AlgHom.comp_assoc, piTensorMap_comp_singleAlgHom, ← AlgHom.comp_assoc,
        piTensorMap_comp_singleAlgHom, AlgHom.comp_assoc]
      ext x
      simp)

/-- `piTensorCongr` on a pure tensor. -/
theorem piTensorCongr_tprod {E F ι : Type*} [Fintype ι] [DecidableEq ι] [CommRing E] [CommRing F]
    [Algebra k E] [Algebra k F] (e : E ≃ₐ[k] F) (x : ι → E) :
    piTensorCongr e (tprod k x) = tprod k fun i => e (x i) :=
  piTensorMap_tprod e.toAlgHom x

/-- A bialgebra homomorphism induces a map on tensor powers intertwining `matrixPullback`. -/
theorem piTensorMap_comp_matrixPullback {E F κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] [CommRing E] [CommRing F] [HopfAlgebra k E] [HopfAlgebra k F]
    [Coalgebra.IsCocomm k E] [Coalgebra.IsCocomm k F] (f : E →ₐc[k] F) (M : Matrix κ ι ℤ) :
    (piTensorMap f.toAlgHom).comp (matrixPullback k E M) =
      (matrixPullback k F M).comp (piTensorMap f.toAlgHom) := by
  refine PiTensorProduct.algHom_ext fun j => toConv_injective ?_
  have hL : toConv (((piTensorMap f.toAlgHom).comp (matrixPullback k E M)).comp
        (slotInclusion k E j)) =
      convPostcompHom (piTensorMap f.toAlgHom)
        (toConv ((matrixPullback k E M).comp (slotInclusion k E j))) := by
    rw [convPostcompHom_apply, ofConv_toConv, AlgHom.comp_assoc]
  have hR : toConv (((matrixPullback k F M).comp (piTensorMap f.toAlgHom)).comp
        (slotInclusion k E j)) =
      convPrecompHom f (toConv ((matrixPullback k F M).comp (slotInclusion k F j))) := by
    rw [convPrecompHom_apply, ofConv_toConv, AlgHom.comp_assoc,
      show (piTensorMap f.toAlgHom).comp (slotInclusion k E j) =
        (slotInclusion k F j).comp f.toAlgHom from piTensorMap_comp_singleAlgHom f.toAlgHom j,
      ← AlgHom.comp_assoc]
  rw [hL, hR, toConv_matrixPullback_comp_slotInclusion, toConv_matrixPullback_comp_slotInclusion,
    map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow, map_zpow, convPostcompHom_apply, convPrecompHom_apply, ofConv_toConv, ofConv_toConv,
    piTensorMap_comp_singleAlgHom]

/-- A bialgebra homomorphism preserves `tensorCounit`. -/
theorem tensorCounit_comp_piTensorMap {E F ι : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing E] [CommRing F] [HopfAlgebra k E] [HopfAlgebra k F]
    (f : E →ₐc[k] F) :
    (tensorCounit k F).comp (piTensorMap (ι := ι) f.toAlgHom) = tensorCounit k E := by
  refine PiTensorProduct.algHom_ext fun i => ?_
  rw [AlgHom.comp_assoc, piTensorMap_comp_singleAlgHom, ← AlgHom.comp_assoc, tensorCounit,
    tensorCounit, tensorLift_comp_singleAlgHom, tensorLift_comp_singleAlgHom]
  ext x
  exact LinearMap.congr_fun f.toCoalgHom.counit_comp x

variable (k) in
/-- Forward map `(⨂ᵢ (A ⊗ B)) →ₐ[k] (⨂ᵢ A) ⊗ (⨂ᵢ B)` for regrouping tensor powers. -/
def piTensorProductTensorToFun (A B ι : Type*) [Fintype ι] [DecidableEq ι]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] :
    (⨂[k] _ : ι, A ⊗[k] B) →ₐ[k] (⨂[k] _ : ι, A) ⊗[k] (⨂[k] _ : ι, B) :=
  tensorLift fun i => Algebra.TensorProduct.map
    (singleAlgHom (R := k) (A := fun _ : ι => A) i)
    (singleAlgHom (R := k) (A := fun _ : ι => B) i)

variable (k) in
/-- Inverse map `(⨂ᵢ A) ⊗ (⨂ᵢ B) →ₐ[k] (⨂ᵢ (A ⊗ B))` for regrouping tensor powers. -/
def piTensorProductTensorInvFun (A B ι : Type*) [Fintype ι] [DecidableEq ι]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] :
    (⨂[k] _ : ι, A) ⊗[k] (⨂[k] _ : ι, B) →ₐ[k] (⨂[k] _ : ι, A ⊗[k] B) :=
  Algebra.TensorProduct.lift
    (tensorLift fun i =>
      (singleAlgHom (R := k) (A := fun _ : ι => A ⊗[k] B) i).comp
        Algebra.TensorProduct.includeLeft)
    (tensorLift fun i =>
      (singleAlgHom (R := k) (A := fun _ : ι => A ⊗[k] B) i).comp
        Algebra.TensorProduct.includeRight)
    (fun _ _ => Commute.all _ _)

/-- Slot behavior of `piTensorProductTensorToFun`. -/
theorem piTensorProductTensorToFun_comp_singleAlgHom {A B ι : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (i : ι) :
    (piTensorProductTensorToFun k A B ι).comp (singleAlgHom i) =
      Algebra.TensorProduct.map
        (singleAlgHom (R := k) (A := fun _ : ι => A) i)
        (singleAlgHom (R := k) (A := fun _ : ι => B) i) :=
  tensorLift_comp_singleAlgHom _ i

variable (k) in
/-- **Regrouping of tensor powers**: `(⨂ᵢ (A ⊗ B)) ≃ₐ[k] (⨂ᵢ A) ⊗ (⨂ᵢ B)`. -/
def piTensorProductTensorEquiv (A B ι : Type*) [Fintype ι] [DecidableEq ι]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] :
    (⨂[k] _ : ι, A ⊗[k] B) ≃ₐ[k] (⨂[k] _ : ι, A) ⊗[k] (⨂[k] _ : ι, B) :=
  AlgEquiv.ofAlgHom (piTensorProductTensorToFun k A B ι) (piTensorProductTensorInvFun k A B ι)
    (Algebra.TensorProduct.ext
      (PiTensorProduct.algHom_ext fun i => by
        ext a
        have h1 : piTensorProductTensorInvFun k A B ι
            (singleAlgHom (R := k) (A := fun _ : ι => A) i a ⊗ₜ[k] 1) =
            singleAlgHom (R := k) (A := fun _ : ι => A ⊗[k] B) i (a ⊗ₜ[k] 1) := by
          rw [piTensorProductTensorInvFun, Algebra.TensorProduct.lift_tmul, map_one, mul_one,
            ← AlgHom.comp_apply, tensorLift_comp_singleAlgHom]
          rfl
        change piTensorProductTensorToFun k A B ι
            (piTensorProductTensorInvFun k A B ι
              (singleAlgHom (R := k) (A := fun _ : ι => A) i a ⊗ₜ[k] 1)) =
          singleAlgHom (R := k) (A := fun _ : ι => A) i a ⊗ₜ[k] 1
        rw [h1, ← AlgHom.comp_apply, piTensorProductTensorToFun_comp_singleAlgHom,
          Algebra.TensorProduct.map_tmul, map_one])
      (PiTensorProduct.algHom_ext fun i => by
        ext b
        have h1 : piTensorProductTensorInvFun k A B ι
            (1 ⊗ₜ[k] singleAlgHom (R := k) (A := fun _ : ι => B) i b) =
            singleAlgHom (R := k) (A := fun _ : ι => A ⊗[k] B) i (1 ⊗ₜ[k] b) := by
          rw [piTensorProductTensorInvFun, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
            ← AlgHom.comp_apply, tensorLift_comp_singleAlgHom]
          rfl
        change piTensorProductTensorToFun k A B ι
            (piTensorProductTensorInvFun k A B ι
              (1 ⊗ₜ[k] singleAlgHom (R := k) (A := fun _ : ι => B) i b)) =
          1 ⊗ₜ[k] singleAlgHom (R := k) (A := fun _ : ι => B) i b
        rw [h1, ← AlgHom.comp_apply, piTensorProductTensorToFun_comp_singleAlgHom,
          Algebra.TensorProduct.map_tmul, map_one]))
    (PiTensorProduct.algHom_ext fun i =>
      Algebra.TensorProduct.ext' fun a b => by
        change piTensorProductTensorInvFun k A B ι
            ((piTensorProductTensorToFun k A B ι).comp (singleAlgHom i) (a ⊗ₜ[k] b)) =
          singleAlgHom (R := k) (A := fun _ : ι => A ⊗[k] B) i (a ⊗ₜ[k] b)
        rw [piTensorProductTensorToFun_comp_singleAlgHom, Algebra.TensorProduct.map_tmul,
          piTensorProductTensorInvFun, Algebra.TensorProduct.lift_tmul,
          ← AlgHom.comp_apply, tensorLift_comp_singleAlgHom,
          ← AlgHom.comp_apply, tensorLift_comp_singleAlgHom,
          AlgHom.comp_apply, AlgHom.comp_apply, ← map_mul,
          Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])

/-- `piTensorProductTensorEquiv` on a pure tensor of pure tensors. -/
theorem piTensorProductTensorEquiv_tprod {A B ι : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (a : ι → A) (b : ι → B) :
    piTensorProductTensorEquiv k A B ι (tprod k fun i => a i ⊗ₜ[k] b i) =
      tprod k a ⊗ₜ[k] tprod k b := by
  change piTensorProductTensorToFun k A B ι (tprod k fun i => a i ⊗ₜ[k] b i) = _
  rw [piTensorProductTensorToFun, tensorLift_tprod, tprod_eq_prod_singleAlgHom,
    tprod_eq_prod_singleAlgHom]
  have hprod : ∀ s : Finset ι,
      ∏ i ∈ s, (singleAlgHom (R := k) (A := fun _ : ι => A) i (a i) ⊗ₜ[k]
        singleAlgHom (R := k) (A := fun _ : ι => B) i (b i)) =
      (∏ i ∈ s, singleAlgHom (R := k) (A := fun _ : ι => A) i (a i)) ⊗ₜ[k]
        (∏ i ∈ s, singleAlgHom (R := k) (A := fun _ : ι => B) i (b i)) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [Algebra.TensorProduct.one_def]
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi, ih,
        Algebra.TensorProduct.tmul_mul_tmul]
  exact hprod Finset.univ

/-- The comultiplication of the bialgebra `⨂ᵢ H` (`PiTensorCoalgebra.instBialgebra`) is the
tensor power of `Δ : H → H ⊗ H` followed by the regrouping `⨂ᵢ (H ⊗ H) → (⨂ᵢ H) ⊗ (⨂ᵢ H)`. -/
theorem piTensorProductTensorToFun_comp_piTensorMap_comulAlgHom {H ι : Type*} [Fintype ι]
    [DecidableEq ι] [CommRing H] [Bialgebra k H] :
    (piTensorProductTensorToFun k H H ι).comp (piTensorMap (Bialgebra.comulAlgHom k H)) =
      Bialgebra.comulAlgHom k (⨂[k] _ : ι, H) := by
  refine PiTensorProduct.algHom_ext fun i => ?_
  rw [AlgHom.comp_assoc, piTensorMap_comp_singleAlgHom, ← AlgHom.comp_assoc,
    piTensorProductTensorToFun_comp_singleAlgHom, PiTensorCoalgebra.comulAlgHom_eq,
    PiTensorCoalgebra.comulAlgHom_comp_singleAlgHom]

/-- `piTensorProductTensorEquiv` intertwines `matrixPullback` on `A ⊗ B` with the tensor
product of `matrixPullback` on `A` and `matrixPullback` on `B`. -/
theorem piTensorProductTensorEquiv_comp_matrixPullback {A B κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] [CommRing A] [CommRing B] [HopfAlgebra k A] [HopfAlgebra k B]
    [Coalgebra.IsCocomm k A] [Coalgebra.IsCocomm k B] (M : Matrix κ ι ℤ) :
    (piTensorProductTensorEquiv k A B ι).toAlgHom.comp (matrixPullback k (A ⊗[k] B) M) =
      (Algebra.TensorProduct.map (matrixPullback k A M) (matrixPullback k B M)).comp
        (piTensorProductTensorEquiv k A B κ).toAlgHom := by
  let φι := (piTensorProductTensorEquiv k A B ι).toAlgHom
  let φκ := (piTensorProductTensorEquiv k A B κ).toAlgHom
  have hLslot : ∀ i : ι,
      (φι.comp (slotInclusion k (A ⊗[k] B) i)).comp (includeLeftBialgHom k A B).toAlgHom =
        Algebra.TensorProduct.includeLeft.comp (slotInclusion k A i) := fun i => by
    ext a
    change (piTensorProductTensorToFun k A B ι).comp (singleAlgHom i) (a ⊗ₜ[k] 1) =
      slotInclusion k A i a ⊗ₜ[k] 1
    rw [piTensorProductTensorToFun_comp_singleAlgHom, Algebra.TensorProduct.map_tmul, map_one]
  have hRslot : ∀ i : ι,
      (φι.comp (slotInclusion k (A ⊗[k] B) i)).comp (includeRightBialgHom k A B).toAlgHom =
        Algebra.TensorProduct.includeRight.comp (slotInclusion k B i) := fun i => by
    ext b
    change (piTensorProductTensorToFun k A B ι).comp (singleAlgHom i) (1 ⊗ₜ[k] b) =
      1 ⊗ₜ[k] slotInclusion k B i b
    rw [piTensorProductTensorToFun_comp_singleAlgHom, Algebra.TensorProduct.map_tmul, map_one]
  have hLslotκ : ∀ j : κ,
      (φκ.comp (slotInclusion k (A ⊗[k] B) j)).comp (includeLeftBialgHom k A B).toAlgHom =
        Algebra.TensorProduct.includeLeft.comp (slotInclusion k A j) := fun j => by
    ext a
    change (piTensorProductTensorToFun k A B κ).comp (singleAlgHom j) (a ⊗ₜ[k] 1) =
      slotInclusion k A j a ⊗ₜ[k] 1
    rw [piTensorProductTensorToFun_comp_singleAlgHom, Algebra.TensorProduct.map_tmul, map_one]
  have hRslotκ : ∀ j : κ,
      (φκ.comp (slotInclusion k (A ⊗[k] B) j)).comp (includeRightBialgHom k A B).toAlgHom =
        Algebra.TensorProduct.includeRight.comp (slotInclusion k B j) := fun j => by
    ext b
    change (piTensorProductTensorToFun k A B κ).comp (singleAlgHom j) (1 ⊗ₜ[k] b) =
      1 ⊗ₜ[k] slotInclusion k B j b
    rw [piTensorProductTensorToFun_comp_singleAlgHom, Algebra.TensorProduct.map_tmul, map_one]
  refine PiTensorProduct.algHom_ext fun j => Algebra.TensorProduct.ext (toConv_injective ?_)
    (toConv_injective ?_)
  · change toConv (((φι.comp (matrixPullback k (A ⊗[k] B) M)).comp
        (slotInclusion k (A ⊗[k] B) j)).comp (includeLeftBialgHom k A B).toAlgHom) =
      toConv ((((Algebra.TensorProduct.map (matrixPullback k A M) (matrixPullback k B M)).comp
        φκ).comp (slotInclusion k (A ⊗[k] B) j)).comp (includeLeftBialgHom k A B).toAlgHom)
    have hLHS :
        toConv (((φι.comp (matrixPullback k (A ⊗[k] B) M)).comp
            (slotInclusion k (A ⊗[k] B) j)).comp (includeLeftBialgHom k A B).toAlgHom) =
        convPrecompHom (includeLeftBialgHom k A B)
          (convPostcompHom φι (toConv ((matrixPullback k (A ⊗[k] B) M).comp
            (slotInclusion k (A ⊗[k] B) j)))) := by
      rw [convPostcompHom_apply, ofConv_toConv, convPrecompHom_apply, ofConv_toConv]
      simp [AlgHom.comp_assoc]
    have hRHS :
        toConv ((((Algebra.TensorProduct.map (matrixPullback k A M) (matrixPullback k B M)).comp
            φκ).comp (slotInclusion k (A ⊗[k] B) j)).comp (includeLeftBialgHom k A B).toAlgHom) =
        convPostcompHom (Algebra.TensorProduct.includeLeft :
            (⨂[k] _ : ι, A) →ₐ[k] (⨂[k] _ : ι, A) ⊗[k] (⨂[k] _ : ι, B))
          (toConv ((matrixPullback k A M).comp (slotInclusion k A j))) := by
      rw [convPostcompHom_apply, ofConv_toConv]
      congr 1
      ext a
      have h1 := AlgHom.congr_fun (hLslotκ j) a
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply] at h1 ⊢
      rw [h1, Algebra.TensorProduct.map_tmul, map_one]
    rw [hLHS, hRHS, toConv_matrixPullback_comp_slotInclusion,
      toConv_matrixPullback_comp_slotInclusion, map_prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow, map_zpow, map_zpow, convPostcompHom_apply, convPrecompHom_apply,
      convPostcompHom_apply, ofConv_toConv, ofConv_toConv, ofConv_toConv]
    congr 2
    exact hLslot i
  · change toConv (((φι.comp (matrixPullback k (A ⊗[k] B) M)).comp
        (slotInclusion k (A ⊗[k] B) j)).comp (includeRightBialgHom k A B).toAlgHom) =
      toConv ((((Algebra.TensorProduct.map (matrixPullback k A M) (matrixPullback k B M)).comp
        φκ).comp (slotInclusion k (A ⊗[k] B) j)).comp (includeRightBialgHom k A B).toAlgHom)
    have hLHS :
        toConv (((φι.comp (matrixPullback k (A ⊗[k] B) M)).comp
            (slotInclusion k (A ⊗[k] B) j)).comp (includeRightBialgHom k A B).toAlgHom) =
        convPrecompHom (includeRightBialgHom k A B)
          (convPostcompHom φι (toConv ((matrixPullback k (A ⊗[k] B) M).comp
            (slotInclusion k (A ⊗[k] B) j)))) := by
      rw [convPostcompHom_apply, ofConv_toConv, convPrecompHom_apply, ofConv_toConv]
      simp [AlgHom.comp_assoc]
    have hRHS :
        toConv ((((Algebra.TensorProduct.map (matrixPullback k A M) (matrixPullback k B M)).comp
            φκ).comp (slotInclusion k (A ⊗[k] B) j)).comp (includeRightBialgHom k A B).toAlgHom) =
        convPostcompHom (Algebra.TensorProduct.includeRight :
            (⨂[k] _ : ι, B) →ₐ[k] (⨂[k] _ : ι, A) ⊗[k] (⨂[k] _ : ι, B))
          (toConv ((matrixPullback k B M).comp (slotInclusion k B j))) := by
      rw [convPostcompHom_apply, ofConv_toConv]
      congr 1
      ext b
      have h1 := AlgHom.congr_fun (hRslotκ j) b
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply] at h1 ⊢
      rw [h1, Algebra.TensorProduct.map_tmul, map_one]
    rw [hLHS, hRHS, toConv_matrixPullback_comp_slotInclusion,
      toConv_matrixPullback_comp_slotInclusion, map_prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow, map_zpow, map_zpow, convPostcompHom_apply, convPrecompHom_apply,
      convPostcompHom_apply, ofConv_toConv, ofConv_toConv, ofConv_toConv]
    congr 2
    exact hRslot i

/-- `piTensorProductTensorEquiv` preserves counits. -/
theorem counit_comp_piTensorProductTensorEquiv {A B ι : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing A] [CommRing B] [HopfAlgebra k A] [HopfAlgebra k B] :
    (Algebra.TensorProduct.productMap (tensorCounit k A) (tensorCounit k B)).comp
        (piTensorProductTensorEquiv k A B ι).toAlgHom =
      tensorCounit k (A ⊗[k] B) := by
  refine PiTensorProduct.algHom_ext fun i => Algebra.TensorProduct.ext' fun a b => ?_
  change Algebra.TensorProduct.productMap (tensorCounit k A) (tensorCounit k B)
      ((piTensorProductTensorToFun k A B ι).comp (singleAlgHom i) (a ⊗ₜ[k] b)) =
    tensorCounit k (A ⊗[k] B) (singleAlgHom i (a ⊗ₜ[k] b))
  rw [piTensorProductTensorToFun_comp_singleAlgHom, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.productMap_apply_tmul]
  have hA : tensorCounit k A (singleAlgHom i a) = Coalgebra.counit (R := k) a := by
    rw [tensorCounit, ← AlgHom.comp_apply, tensorLift_comp_singleAlgHom]; rfl
  have hB : tensorCounit k B (singleAlgHom i b) = Coalgebra.counit (R := k) b := by
    rw [tensorCounit, ← AlgHom.comp_apply, tensorLift_comp_singleAlgHom]; rfl
  have hAB : tensorCounit k (A ⊗[k] B) (singleAlgHom i (a ⊗ₜ[k] b)) =
      Coalgebra.counit (R := k) (a ⊗ₜ[k] b) := by
    rw [tensorCounit, ← AlgHom.comp_apply, tensorLift_comp_singleAlgHom]; rfl
  rw [hA, hB, hAB, TensorProduct.counit_tmul, smul_eq_mul, mul_comm]

end Regrouping

section ChargeSplitTensor

variable {k E : Type*} [CommRing k] [CommRing E] [HopfAlgebra k E] [Coalgebra.IsCocomm k E]
  {𝓔 : ℤ → Submodule k E} [SetLike.GradedMonoid 𝓔] [DirectSum.Decomposition 𝓔]
  {t : Eˣ}

/-- **Charge-split tensor regrouping**: given a charge splitting `E ≃ₐc[k] k[T, T⁻¹] ⊗ H`,
the `r`-fold tensor power `E^{⊗r}` regroups as `k[ℤ^r] ⊗ H^{⊗r}`. -/
def chargeSplitTensorEquiv (h : IsLaurentUnit 𝓔 t) (hΔ : ComulMemZero 𝓔)
    (ht : IsGroupLikeElem k (t : E)) (r : ℕ) :
    (⨂[k] _ : Fin r, E) ≃ₐ[k]
      AddMonoidAlgebra k (Fin r → ℤ) ⊗[k] (⨂[k] _ : Fin r, chargeZero 𝓔) :=
  letI := chargeZeroBialgebra 𝓔 hΔ
  ((piTensorCongr (h.splittingBialgEquiv t hΔ ht).symm.toAlgEquiv).trans
    (piTensorProductTensorEquiv k (LaurentPolynomial k) (chargeZero 𝓔) (Fin r))).trans
    (Algebra.TensorProduct.congr (laurentTensorEquiv k r) AlgEquiv.refl)

omit [Coalgebra.IsCocomm k E] in
/-- `chargeSplitTensorEquiv` sends the tensor product of dotted-sphere powers
`⊗ᵢ t^{v i}` to `t^v ⊗ 1`. -/
theorem chargeSplitTensorEquiv_tprod_zpow (h : IsLaurentUnit 𝓔 t) (hΔ : ComulMemZero 𝓔)
    (ht : IsGroupLikeElem k (t : E)) {r : ℕ} (v : Fin r → ℤ) :
    chargeSplitTensorEquiv h hΔ ht r (tprod k fun i => ((t ^ v i : Eˣ) : E)) =
      single v (1 : k) ⊗ₜ[k] (1 : ⨂[k] _ : Fin r, chargeZero 𝓔) := by
  let _ := chargeZeroBialgebra 𝓔 hΔ
  have hsymm : ∀ i : Fin r,
      (h.splittingBialgEquiv t hΔ ht).symm.toAlgEquiv ((t ^ v i : Eˣ) : E) =
        (T (v i) : LaurentPolynomial k) ⊗ₜ[k] (1 : chargeZero 𝓔) := fun i => by
    apply (h.splittingBialgEquiv t hΔ ht).injective
    have hinv : h.splittingBialgEquiv t hΔ ht
        ((h.splittingBialgEquiv t hΔ ht).symm ((t ^ v i : Eˣ) : E)) = ((t ^ v i : Eˣ) : E) :=
      (h.splittingBialgEquiv t hΔ ht).apply_symm_apply _
    change h.splittingBialgEquiv t hΔ ht
        ((h.splittingBialgEquiv t hΔ ht).symm ((t ^ v i : Eˣ) : E)) =
      h.splittingBialgEquiv t hΔ ht ((T (v i) : LaurentPolynomial k) ⊗ₜ[k] 1)
    rw [hinv, h.coe_splittingBialgEquiv, h.splittingEquiv_tmul, OneMemClass.coe_one, mul_one]
  change Algebra.TensorProduct.map (laurentTensorEquiv k r).toAlgHom (AlgHom.id k _)
    (piTensorProductTensorEquiv k (LaurentPolynomial k) (chargeZero 𝓔) (Fin r)
      (piTensorCongr (h.splittingBialgEquiv t hΔ ht).symm.toAlgEquiv
        (tprod k fun i => ((t ^ v i : Eˣ) : E)))) = _
  rw [piTensorCongr_tprod]
  simp_rw [hsymm]
  rw [piTensorProductTensorEquiv_tprod, Algebra.TensorProduct.map_tmul]
  change (laurentTensorEquiv k r) (tprod k fun i => (T (v i) : LaurentPolynomial k)) ⊗ₜ[k]
      (tprod k fun _ : Fin r => (1 : chargeZero 𝓔)) =
    single v (1 : k) ⊗ₜ[k] (1 : ⨂[k] _ : Fin r, chargeZero 𝓔)
  rw [laurentTensorEquiv_tprod_T, PiTensorProduct.one_def]
  rfl

/-- **Charge-split pullback intertwining**: `chargeSplitTensorEquiv` intertwines
`matrixPullback k E M` with `pullback k M ⊗ matrixPullback k H M`. -/
theorem chargeSplitTensorEquiv_comp_matrixPullback (h : IsLaurentUnit 𝓔 t) (hΔ : ComulMemZero 𝓔)
    (ht : IsGroupLikeElem k (t : E)) {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) :
    letI := chargeZeroHopfAlgebra 𝓔 hΔ
    haveI := isCocomm_chargeZero_of_commRing 𝓔 hΔ
    (chargeSplitTensorEquiv h hΔ ht r).toAlgHom.comp (matrixPullback k E M) =
      (Algebra.TensorProduct.map (pullback k M) (matrixPullback k (chargeZero 𝓔) M)).comp
        (chargeSplitTensorEquiv h hΔ ht r).toAlgHom := by
  let _ := chargeZeroHopfAlgebra 𝓔 hΔ
  have _ := isCocomm_chargeZero_of_commRing 𝓔 hΔ
  have h1 :
      (piTensorMap (h.splittingBialgEquiv t hΔ ht).symm.toBialgHom.toAlgHom).comp
          (matrixPullback k E M) =
        (matrixPullback k (LaurentPolynomial k ⊗[k] chargeZero 𝓔) M).comp
          (piTensorMap (h.splittingBialgEquiv t hΔ ht).symm.toBialgHom.toAlgHom) :=
    piTensorMap_comp_matrixPullback (h.splittingBialgEquiv t hΔ ht).symm.toBialgHom M
  have h2 := piTensorProductTensorEquiv_comp_matrixPullback
    (k := k) (A := LaurentPolynomial k) (B := chargeZero 𝓔) M
  have h3 :
      (Algebra.TensorProduct.congr (laurentTensorEquiv k r)
          (AlgEquiv.refl : (⨂[k] _ : Fin r, chargeZero 𝓔) ≃ₐ[k] _)).toAlgHom.comp
        (Algebra.TensorProduct.map (matrixPullback k (LaurentPolynomial k) M)
          (matrixPullback k (chargeZero 𝓔) M)) =
      (Algebra.TensorProduct.map (pullback k M) (matrixPullback k (chargeZero 𝓔) M)).comp
        (Algebra.TensorProduct.congr (laurentTensorEquiv k r)
          (AlgEquiv.refl : (⨂[k] _ : Fin r, chargeZero 𝓔) ≃ₐ[k] _)).toAlgHom := by
    refine Algebra.TensorProduct.ext' fun x y => ?_
    simp [laurentTensorEquiv_matrixPullback]
  refine AlgHom.ext fun x => ?_
  have h1x : piTensorMap (h.splittingBialgEquiv t hΔ ht).symm.toBialgHom.toAlgHom
      (matrixPullback k E M x) =
      matrixPullback k (LaurentPolynomial k ⊗[k] chargeZero 𝓔) M
        (piTensorMap (h.splittingBialgEquiv t hΔ ht).symm.toBialgHom.toAlgHom x) :=
    AlgHom.congr_fun h1 x
  have h2x := fun y => AlgHom.congr_fun h2 y
  have h3x := fun z => AlgHom.congr_fun h3 z
  change (Algebra.TensorProduct.congr (laurentTensorEquiv k r) AlgEquiv.refl).toAlgHom
      ((piTensorProductTensorEquiv k (LaurentPolynomial k) (chargeZero 𝓔) (Fin r)).toAlgHom
        (piTensorMap (h.splittingBialgEquiv t hΔ ht).symm.toBialgHom.toAlgHom
          (matrixPullback k E M x))) = _
  rw [h1x]
  exact (congrArg _ (h2x _)).trans (h3x _)

/-- Pointwise form of `chargeSplitTensorEquiv_comp_matrixPullback`. -/
theorem chargeSplitTensorEquiv_matrixPullback (h : IsLaurentUnit 𝓔 t) (hΔ : ComulMemZero 𝓔)
    (ht : IsGroupLikeElem k (t : E)) {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ)
    (x : ⨂[k] _ : Fin r, E) :
    letI := chargeZeroHopfAlgebra 𝓔 hΔ
    haveI := isCocomm_chargeZero_of_commRing 𝓔 hΔ
    chargeSplitTensorEquiv h hΔ ht r (matrixPullback k E M x) =
      Algebra.TensorProduct.map (pullback k M) (matrixPullback k (chargeZero 𝓔) M)
        (chargeSplitTensorEquiv h hΔ ht r x) := by
  let _ := chargeZeroHopfAlgebra 𝓔 hΔ
  have _ := isCocomm_chargeZero_of_commRing 𝓔 hΔ
  exact DFunLike.congr_fun (chargeSplitTensorEquiv_comp_matrixPullback h hΔ ht M) x

omit [Coalgebra.IsCocomm k E] in
/-- **Charge-split counit compatibility**: `chargeSplitTensorEquiv` intertwines
`tensorCounit k E` with `counit k (Fin r → ℤ) ⊗ tensorCounit k H`. -/
theorem counit_comp_chargeSplitTensorEquiv (h : IsLaurentUnit 𝓔 t) (hΔ : ComulMemZero 𝓔)
    (ht : IsGroupLikeElem k (t : E)) (r : ℕ) :
    letI := chargeZeroHopfAlgebra 𝓔 hΔ
    (Algebra.TensorProduct.productMap (counit k (Fin r → ℤ))
        (tensorCounit k (chargeZero 𝓔))).comp
      (chargeSplitTensorEquiv h hΔ ht r).toAlgHom =
      tensorCounit k E := by
  let _ := chargeZeroHopfAlgebra 𝓔 hΔ
  have h1 := tensorCounit_comp_piTensorMap (k := k) (ι := Fin r)
    (h.splittingBialgEquiv t hΔ ht).symm.toBialgHom
  have h2 := counit_comp_piTensorProductTensorEquiv (k := k)
    (A := LaurentPolynomial k) (B := chargeZero 𝓔) (ι := Fin r)
  have h3 :
      (Algebra.TensorProduct.productMap (counit k (Fin r → ℤ))
          (tensorCounit k (chargeZero 𝓔))).comp
        (Algebra.TensorProduct.congr (laurentTensorEquiv k r)
          (AlgEquiv.refl : (⨂[k] _ : Fin r, chargeZero 𝓔) ≃ₐ[k] _)).toAlgHom =
      Algebra.TensorProduct.productMap (tensorCounit k (LaurentPolynomial k))
        (tensorCounit k (chargeZero 𝓔)) := by
    refine Algebra.TensorProduct.ext' fun x y => ?_
    simp [counit_laurentTensorEquiv]
  change (Algebra.TensorProduct.productMap _ _).comp
      ((Algebra.TensorProduct.congr (laurentTensorEquiv k r) AlgEquiv.refl).toAlgHom.comp
        ((piTensorProductTensorEquiv k (LaurentPolynomial k) (chargeZero 𝓔) (Fin r)).toAlgHom.comp
          (piTensorMap (h.splittingBialgEquiv t hΔ ht).symm.toAlgEquiv.toAlgHom))) = _
  rw [← AlgHom.comp_assoc, h3, ← AlgHom.comp_assoc, h2]
  exact h1

omit [Coalgebra.IsCocomm k E] in
/-- Pointwise form of `counit_comp_chargeSplitTensorEquiv`. -/
theorem counit_chargeSplitTensorEquiv (h : IsLaurentUnit 𝓔 t) (hΔ : ComulMemZero 𝓔)
    (ht : IsGroupLikeElem k (t : E)) {r : ℕ} (x : ⨂[k] _ : Fin r, E) :
    letI := chargeZeroHopfAlgebra 𝓔 hΔ
    Algebra.TensorProduct.productMap (counit k (Fin r → ℤ)) (tensorCounit k (chargeZero 𝓔))
        (chargeSplitTensorEquiv h hΔ ht r x) =
      tensorCounit k E x := by
  let _ := chargeZeroHopfAlgebra 𝓔 hΔ
  exact DFunLike.congr_fun (counit_comp_chargeSplitTensorEquiv h hΔ ht r) x

end ChargeSplitTensor

/-! ### Section 3: Non-diagonal Smith-form invertibility on the charge-zero Hopf factor -/

section NonDiagonalHopf

/-- **Positive-diagonal Smith normal form**: every integer matrix `A` with `A.det ≠ 0`
factors as `A = P * smithDiagonal d * Q` with `P, Q ∈ GL_r(ℤ)` and all `d i > 0`. -/
theorem exists_eq_mul_smithDiagonal_mul {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) :
    ∃ (P Q : GL (Fin r) ℤ) (d : Fin r → ℕ),
      (∀ i, d i ≠ 0) ∧ A = P.val * smithDiagonal d * Q.val := by
  obtain ⟨P, Q, a, hPAQ⟩ := exists_eq_mul_diagonal_mul hA
  have hdet_ne : (Matrix.diagonal a).det ≠ 0 := by
    intro h0
    apply hA
    rw [hPAQ, Matrix.det_mul, Matrix.det_mul, h0, mul_zero, zero_mul]
  have ha_ne : ∀ i, a i ≠ 0 := by
    intro i hi
    apply hdet_ne
    rw [Matrix.det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  let s : Fin r → ℤ := fun i => if 0 ≤ a i then 1 else -1
  have hs_sq : ∀ i, s i * s i = 1 := fun i => by
    dsimp [s]
    split_ifs <;> norm_num
  let S : GL (Fin r) ℤ :=
    { val := Matrix.diagonal s
      inv := Matrix.diagonal s
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases h : i = j <;> simp [Matrix.one_apply, h, hs_sq]
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases h : i = j <;> simp [Matrix.one_apply, h, hs_sq] }
  let d : Fin r → ℕ := fun i => (a i).natAbs
  have hd : ∀ i, d i ≠ 0 := fun i => Int.natAbs_ne_zero.2 (ha_ne i)
  have hdiag : Matrix.diagonal a = smithDiagonal d * S.val := by
    rw [smithDiagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    dsimp [d, s]
    split_ifs with hi
    · rw [Int.natAbs_of_nonneg hi, mul_one]
    · have hneg : a i < 0 := not_le.1 hi
      rw [mul_neg_one, Int.ofNat_natAbs_of_nonpos hneg.le, neg_neg]
  refine ⟨P, S * Q, d, hd, ?_⟩
  rw [hPAQ, hdiag, Units.val_mul]
  simp [Matrix.mul_assoc]

/-- Tensor product of a family of algebra automorphisms on `⨂[k] _ : ι, H`. -/
def piTensorDiagEquiv {k H ι : Type*} [CommRing k] [CommRing H] [Algebra k H]
    [Fintype ι] [DecidableEq ι] (e : ι → H ≃ₐ[k] H) :
    (⨂[k] _ : ι, H) ≃ₐ[k] (⨂[k] _ : ι, H) :=
  AlgEquiv.ofAlgHom
    (tensorLift fun i => (singleAlgHom (R := k) (A := fun _ : ι => H) i).comp (e i).toAlgHom)
    (tensorLift fun i => (singleAlgHom (R := k) (A := fun _ : ι => H) i).comp (e i).symm.toAlgHom)
    (PiTensorProduct.algHom_ext fun i => by
      rw [AlgHom.comp_assoc, tensorLift_comp_singleAlgHom, ← AlgHom.comp_assoc,
        tensorLift_comp_singleAlgHom, AlgHom.comp_assoc]
      ext x
      simp)
    (PiTensorProduct.algHom_ext fun i => by
      rw [AlgHom.comp_assoc, tensorLift_comp_singleAlgHom, ← AlgHom.comp_assoc,
        tensorLift_comp_singleAlgHom, AlgHom.comp_assoc]
      ext x
      simp)

/-- Degree bounds and finite bigraded subcoalgebras for conilpotency of a commutative
cocommutative Hopf algebra `H` (Paper F, Lemma 6.5, F l.≈3924-3929, 3980-3995). -/
structure ConilpotentBigrading (k H : Type*) [Field k] [CommRing H] [Bialgebra k H] where
  /-- The bigraded pieces `H^{h,q}` indexed by `(h, q) ∈ ℤ × ℤ`. -/
  piece : ℤ × ℤ → Submodule k H
  /-- Vanishing in positive homological degree or in `(0, q)` with `q > 0`. -/
  degBound : ∀ s : ℤ × ℤ, 0 < s.1 ∨ s.1 = 0 ∧ 0 < s.2 → piece s = ⊥
  /-- The `(0, 0)` piece lies in the line `k · 1`. -/
  degZeroLe : piece 0 ≤ Submodule.span k {(1 : H)}
  /-- Every element lies in a finite-dimensional bigraded subcoalgebra with homogeneous
  coproduct. -/
  existsSubcoalgebra : ∀ x : H, ∃ (C : ℤ × ℤ → Submodule k H) (S : Finset (ℤ × ℤ)),
    (∀ s, C s ≤ piece s) ∧ (∀ s ∉ S, C s = ⊥) ∧
    (∀ s, (C s).map (Coalgebra.comul (R := k)) ≤
      ⨆ a, LinearMap.range (TensorProduct.map (C a).subtype (C (s - a)).subtype)) ∧
    x ∈ ⨆ s ∈ S, C s

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [Coalgebra.IsCocomm k H]

/-- If every positive power map on `H` is bijective, then `matrixPullback k H A` is bijective
for every integer matrix `A` with `A.det ≠ 0`. -/
theorem matrixPullback_bijective_of_powerMap_bijective {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : A.det ≠ 0) (hpow : ∀ d : ℕ, d ≠ 0 → Function.Bijective (powerMap k H d)) :
    Function.Bijective (matrixPullback k H A) := by
  obtain ⟨P, Q, d, hd, hPAQ⟩ := exists_eq_mul_smithDiagonal_mul hA
  have hdiag : Function.Bijective (matrixPullback k H (smithDiagonal d)) := by
    let e : Fin r → H ≃ₐ[k] H :=
      fun i => AlgEquiv.ofBijective (powerMap k H (d i)).toAlgHom (hpow (d i) (hd i))
    have heq : matrixPullback k H (smithDiagonal d) = (piTensorDiagEquiv e).toAlgHom := by
      refine PiTensorProduct.algHom_ext fun i => ?_
      change (matrixPullback k H (smithDiagonal d)).comp (slotInclusion k H i) = _
      rw [matrixPullback_diagonal_comp_slotInclusion, zpowMap_natCast]
      change (singleAlgHom (R := k) (A := fun _ : Fin r => H) i).comp
          (powerMap k H (d i)).toAlgHom =
        (tensorLift (fun j : Fin r =>
          (singleAlgHom (R := k) (A := fun _ : Fin r => H) j).comp (e j).toAlgHom)).comp
            (singleAlgHom i)
      rw [tensorLift_comp_singleAlgHom]
      rfl
    rw [heq]
    exact (piTensorDiagEquiv e).bijective
  rw [hPAQ, matrixPullback_mul, matrixPullback_mul]
  exact ((matrixPullbackEquiv k H Q).bijective.comp hdiag).comp
    (matrixPullbackEquiv k H P).bijective

/-- Non-diagonal Hopf pullback automorphism given bijectivity of positive power maps. -/
def matrixPullbackHopfEquivOfBijective {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : A.det ≠ 0) (hpow : ∀ d : ℕ, d ≠ 0 → Function.Bijective (powerMap k H d)) :
    (⨂[k] _ : Fin r, H) ≃ₐ[k] (⨂[k] _ : Fin r, H) :=
  AlgEquiv.ofBijective (matrixPullback k H A)
    (matrixPullback_bijective_of_powerMap_bijective hA hpow)

/-- **Non-diagonal Smith-form invertibility on the charge-zero Hopf factor**: for any integer
matrix `A` with `A.det ≠ 0` and any conilpotent bigrading on `H` over a characteristic-zero
field `k`, the matrix pullback `matrixPullback k H A` is a counit-preserving algebra
automorphism of `H^{⊗r}`. -/
def matrixPullbackHopfEquiv [CharZero k] {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : A.det ≠ 0) (hb : ConilpotentBigrading k H) :
    (⨂[k] _ : Fin r, H) ≃ₐ[k] (⨂[k] _ : Fin r, H) :=
  matrixPullbackHopfEquivOfBijective hA fun _ hd =>
    powerMap_bijective_of_degree_bounds hd hb.piece hb.degBound hb.degZeroLe hb.existsSubcoalgebra

/-- The underlying map of `matrixPullbackHopfEquiv` is `matrixPullback k H A`. -/
theorem matrixPullbackHopfEquiv_apply [CharZero k] {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : A.det ≠ 0) (hb : ConilpotentBigrading k H) (x : ⨂[k] _ : Fin r, H) :
    matrixPullbackHopfEquiv hA hb x = matrixPullback k H A x :=
  rfl

/-- `matrixPullbackHopfEquiv` preserves the tensor counit `ε^{⊗r}`. -/
theorem tensorCounit_matrixPullbackHopfEquiv [CharZero k] {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : A.det ≠ 0) (hb : ConilpotentBigrading k H) (x : ⨂[k] _ : Fin r, H) :
    tensorCounit k H (matrixPullbackHopfEquiv hA hb x) = tensorCounit k H x :=
  tensorCounit_matrixPullback k H A x

/-- **Hopf automorphism preserving the counit** (F l.≈4055): `matrixPullbackHopfEquiv` is a
bialgebra automorphism of the Hopf algebra `H^{⊗r}`. -/
def matrixPullbackHopfBialgEquiv [CharZero k] {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : A.det ≠ 0) (hb : ConilpotentBigrading k H) :
    (⨂[k] _ : Fin r, H) ≃ₐc[k] (⨂[k] _ : Fin r, H) :=
  BialgEquiv.ofAlgEquiv (matrixPullbackHopfEquiv hA hb)
    (BialgHom.counitAlgHom_comp (matrixPullbackBialgHom k H A))
    (BialgHom.map_comp_comulAlgHom (matrixPullbackBialgHom k H A))

/-- The underlying map of `matrixPullbackHopfBialgEquiv` is `matrixPullback k H A`. -/
theorem matrixPullbackHopfBialgEquiv_apply [CharZero k] {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) (hb : ConilpotentBigrading k H)
    (x : ⨂[k] _ : Fin r, H) :
    matrixPullbackHopfBialgEquiv hA hb x = matrixPullback k H A x :=
  rfl

end NonDiagonalHopf

/-! ### Section 4: Theorem F:6.1 unified algebraic assembly -/

section Transport

variable {k R S R' S' : Type*} [CommRing k] [CommRing R] [CommRing S] [CommRing R']
  [CommRing S'] [Algebra k R] [Algebra k S] [Algebra k R'] [Algebra k S']

/-- Any `k`-algebra admitting a `k`-algebra homomorphism to a nontrivial ring `k` is nontrivial. -/
theorem nontrivial_of_algHom [Nontrivial k] (ε : R →ₐ[k] k) : Nontrivial R :=
  ⟨⟨0, 1, fun h => zero_ne_one (α := k) (by simpa using congrArg ε h)⟩⟩

/-- Transport a coordinate representation of `RestrictedAlgebra g` back to `RestrictedAlgebra f`
along intertwining algebra equivalences `eR : R ≃ₐ[k] R'` and `eS : S ≃ₐ[k] S'`. -/
def restrictedReprOfAlgEquiv {ι : Type*} {f : R →ₐ[k] S} {g : R' →ₐ[k] S'}
    (eR : R ≃ₐ[k] R') (eS : S ≃ₐ[k] S') (hfg : ∀ x, eS (f x) = g (eR x))
    (b' : Module.Basis ι R' (RestrictedAlgebra g)) :
    RestrictedAlgebra f ≃ₗ[R] (ι →₀ R) where
  toFun m := (b'.repr (RestrictedAlgebra.of g (eS ((RestrictedAlgebra.of f).symm m)))).mapRange
    eR.symm (map_zero _)
  invFun v := RestrictedAlgebra.of f (eS.symm ((RestrictedAlgebra.of g).symm
    (b'.repr.symm (v.mapRange eR (map_zero _)))))
  left_inv m := by
    dsimp only
    have hmap :
        Finsupp.mapRange eR (map_zero _)
          (Finsupp.mapRange eR.symm (map_zero _)
            (b'.repr (RestrictedAlgebra.of g (eS ((RestrictedAlgebra.of f).symm m))))) =
        b'.repr (RestrictedAlgebra.of g (eS ((RestrictedAlgebra.of f).symm m))) := by
      ext i
      simp
    rw [hmap, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      AlgEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  right_inv v := by
    dsimp only
    rw [LinearEquiv.symm_apply_apply, AlgEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    ext i
    simp
  map_add' m₁ m₂ := by
    ext i
    simp [map_add]
  map_smul' r m := by
    ext i
    simp only [Finsupp.mapRange_apply, RingHom.id_apply, Finsupp.smul_apply, smul_eq_mul]
    have hsmul : RestrictedAlgebra.of g (eS ((RestrictedAlgebra.of f).symm (r • m))) =
        eR r • RestrictedAlgebra.of g (eS ((RestrictedAlgebra.of f).symm m)) := by
      change RestrictedAlgebra.of g (eS (f r * (RestrictedAlgebra.of f).symm m)) =
        RestrictedAlgebra.of g (g (eR r) * eS ((RestrictedAlgebra.of f).symm m))
      rw [map_mul, hfg]
    rw [hsmul, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, AlgEquiv.symm_apply_apply]

/-- Transport a basis of `RestrictedAlgebra g` to a basis of `RestrictedAlgebra f` along
intertwining algebra equivalences `eR, eS`. -/
def restrictedBasisOfAlgEquiv {ι : Type*} {f : R →ₐ[k] S} {g : R' →ₐ[k] S'}
    (eR : R ≃ₐ[k] R') (eS : S ≃ₐ[k] S') (hfg : ∀ x, eS (f x) = g (eR x))
    (b' : Module.Basis ι R' (RestrictedAlgebra g)) :
    Module.Basis ι R (RestrictedAlgebra f) :=
  Module.Basis.ofRepr (restrictedReprOfAlgEquiv eR eS hfg b')

/-- The basis vectors of `restrictedBasisOfAlgEquiv` are `eS⁻¹ (b' i)`. -/
theorem restrictedBasisOfAlgEquiv_apply {ι : Type*} {f : R →ₐ[k] S} {g : R' →ₐ[k] S'}
    (eR : R ≃ₐ[k] R') (eS : S ≃ₐ[k] S') (hfg : ∀ x, eS (f x) = g (eR x))
    (b' : Module.Basis ι R' (RestrictedAlgebra g)) (i : ι) :
    restrictedBasisOfAlgEquiv eR eS hfg b' i =
      RestrictedAlgebra.of f (eS.symm ((RestrictedAlgebra.of g).symm (b' i))) := by
  classical
  rw [restrictedBasisOfAlgEquiv, Module.Basis.coe_ofRepr]
  refine (restrictedReprOfAlgEquiv eR eS hfg b').injective ?_
  rw [LinearEquiv.apply_symm_apply]
  ext j
  simp only [restrictedReprOfAlgEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Finsupp.mapRange_apply, LinearEquiv.symm_apply_apply, AlgEquiv.apply_symm_apply]
  by_cases hij : i = j <;> simp [hij]

/-- Transport of the length-zero relation ideal `⟨f(ker εR)⟩` along intertwining algebra
equivalences preserving the augmentations. -/
theorem map_restrictedRelationIdeal_eq {f : R →ₐ[k] S} {g : R' →ₐ[k] S'}
    (eR : R ≃ₐ[k] R') (eS : S ≃ₐ[k] S') (hfg : ∀ x, eS (f x) = g (eR x))
    (εR : R →ₐ[k] k) (εR' : R' →ₐ[k] k) (hε : ∀ x, εR' (eR x) = εR x) :
    (restrictedRelationIdeal f εR).map (eS : S →+* S') = restrictedRelationIdeal g εR' := by
  have hker :
      (RingHom.ker (εR : R →+* k)).map (eR : R →+* R') = RingHom.ker (εR' : R' →+* k) := by
    have hcomap :
        RingHom.ker (εR : R →+* k) = (RingHom.ker (εR' : R' →+* k)).comap (eR : R →+* R') := by
      ext x
      simp [RingHom.mem_ker, hε]
    rw [hcomap]
    exact Ideal.map_comap_of_surjective _ eR.surjective _
  have hcomp : (eS : S →+* S').comp (f : R →+* S) = (g : R' →+* S').comp (eR : R →+* R') :=
    RingHom.ext hfg
  change Ideal.map (eS : S →+* S') (Ideal.map (f : R →+* S) (RingHom.ker (εR : R →+* k))) =
    Ideal.map (g : R' →+* S') (RingHom.ker (εR' : R' →+* k))
  rw [Ideal.map_map, hcomp, ← Ideal.map_map, hker]

/-- Transport of the length-zero quotient `S ⧸ ⟨f(ker εR)⟩ ≃ₐ[k] S' ⧸ ⟨g(ker εR')⟩`. -/
def restrictedRelationIdealQuotEquiv {f : R →ₐ[k] S} {g : R' →ₐ[k] S'}
    (eR : R ≃ₐ[k] R') (eS : S ≃ₐ[k] S') (hfg : ∀ x, eS (f x) = g (eR x))
    (εR : R →ₐ[k] k) (εR' : R' →ₐ[k] k) (hε : ∀ x, εR' (eR x) = εR x) :
    (S ⧸ restrictedRelationIdeal f εR) ≃ₐ[k] (S' ⧸ restrictedRelationIdeal g εR') :=
  Ideal.quotientEquivAlg _ _ eS (map_restrictedRelationIdeal_eq eR eS hfg εR εR' hε).symm

end Transport

section TheoremF61

/-- Bundled charge-splitting and conilpotency data for the meridian sphere Hopf algebra `E`
(Paper F, Lemma 6.5 and Theorem 6.1). -/
structure ChargeSplitHopfData (k E : Type*) [Field k] [CommRing E] [HopfAlgebra k E]
    [Coalgebra.IsCocomm k E] where
  /-- The charge grading `E = ⊕_b E_b`. -/
  charge : ℤ → Submodule k E
  /-- Multiplication adds charges. -/
  gradedMonoid : SetLike.GradedMonoid charge
  /-- Direct-sum decomposition by charge. -/
  decomp : DirectSum.Decomposition charge
  /-- Comultiplication preserves charge zero. -/
  comulZero : ComulMemZero charge
  /-- The normalized once-dotted meridian sphere unit `t ∈ Eˣ`. -/
  laurentUnit : Eˣ
  /-- `t` is central and has charge `1`. -/
  isLaurentUnit : IsLaurentUnit charge laurentUnit
  /-- `t` is group-like: `Δ t = t ⊗ t` and `ε t = 1`. -/
  isGroupLike : IsGroupLikeElem k (laurentUnit : E)
  /-- Conilpotent bigrading on the charge-zero Hopf factor `H = E₀`. -/
  bigrading :
    letI := gradedMonoid
    letI := decomp
    letI := chargeZeroBialgebra charge comulZero
    ConilpotentBigrading k (chargeZero charge)

attribute [instance] ChargeSplitHopfData.gradedMonoid ChargeSplitHopfData.decomp

variable {k E : Type*} [Field k] [CharZero k] [CommRing E] [HopfAlgebra k E]
  [Coalgebra.IsCocomm k E]

/-- The non-diagonal Hopf pullback automorphism on `H^{⊗r}` attached to `D`. -/
def ChargeSplitHopfData.hopfPullbackEquiv (D : ChargeSplitHopfData k E) {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) :
    letI := chargeZeroHopfAlgebra D.charge D.comulZero
    haveI := isCocomm_chargeZero D.comulZero
    (⨂[k] _ : Fin r, chargeZero D.charge) ≃ₐ[k] (⨂[k] _ : Fin r, chargeZero D.charge) :=
  letI := chargeZeroHopfAlgebra D.charge D.comulZero
  haveI := isCocomm_chargeZero D.comulZero
  matrixPullbackHopfEquiv hA D.bigrading

/-- The charge-split equivalence intertwines `matrixPullback k E A` with
`pullback k A ⊗ D.hopfPullbackEquiv hA`. -/
theorem ChargeSplitHopfData.chargeSplit_matrixPullback (D : ChargeSplitHopfData k E) {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) (x : ⨂[k] _ : Fin r, E) :
    letI := chargeZeroHopfAlgebra D.charge D.comulZero
    haveI := isCocomm_chargeZero D.comulZero
    chargeSplitTensorEquiv D.isLaurentUnit D.comulZero D.isGroupLike r
        (matrixPullback k E A x) =
      Algebra.TensorProduct.map (pullback k A) (D.hopfPullbackEquiv hA).toAlgHom
        (chargeSplitTensorEquiv D.isLaurentUnit D.comulZero D.isGroupLike r x) :=
  chargeSplitTensorEquiv_matrixPullback D.isLaurentUnit D.comulZero D.isGroupLike A x

/-- **Explicit basis of `(E^{⊗r})_{[A]^*}` indexed by `CokerTranspose A`** (Paper F,
Theorem 6.1): for any `A` with `det A ≠ 0` and any section `s` of `ℤ^r → ℤ^r ⧸ Aᵀ ℤ^r`,
the restricted algebra `RestrictedAlgebra (matrixPullback k E A)` has basis
`c ↦ ⊗ᵢ t^{s(c)_i}` over `E^{⊗r}`. -/
def meridianBasis (D : ChargeSplitHopfData k E) {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : A.det ≠ 0) (s : CokerTranspose A → (Fin r → ℤ))
    (hs : ∀ c, (s c : CokerTranspose A) = c) :
    Module.Basis (CokerTranspose A) (⨂[k] _ : Fin r, E)
      (RestrictedAlgebra (matrixPullback k E A)) :=
  letI := chargeZeroHopfAlgebra D.charge D.comulZero
  haveI := isCocomm_chargeZero D.comulZero
  restrictedBasisOfAlgEquiv
    (chargeSplitTensorEquiv D.isLaurentUnit D.comulZero D.isGroupLike r)
    (chargeSplitTensorEquiv D.isLaurentUnit D.comulZero D.isGroupLike r)
    (D.chargeSplit_matrixPullback hA)
    (laurentTensorBasis hA s hs (D.hopfPullbackEquiv hA))

/-- The basis vector of `meridianBasis` at coset `c` is the tensor product of dotted-sphere
powers `⊗ᵢ t^{s(c)_i}`. -/
theorem meridianBasis_apply (D : ChargeSplitHopfData k E) {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : A.det ≠ 0) (s : CokerTranspose A → (Fin r → ℤ))
    (hs : ∀ c, (s c : CokerTranspose A) = c) (c : CokerTranspose A) :
    meridianBasis D hA s hs c =
      RestrictedAlgebra.of (matrixPullback k E A)
        (tprod k fun i => ((D.laurentUnit ^ s c i : Eˣ) : E)) := by
  let _ := chargeZeroHopfAlgebra D.charge D.comulZero
  have _ := isCocomm_chargeZero D.comulZero
  rw [meridianBasis, restrictedBasisOfAlgEquiv_apply, laurentTensorBasis_apply]
  congr 1
  apply (chargeSplitTensorEquiv D.isLaurentUnit D.comulZero D.isGroupLike r).injective
  rw [AlgEquiv.apply_symm_apply, chargeSplitTensorEquiv_tprod_zpow]
  rfl

/-- **Explicit basis of `(E^{⊗r})_{[A]^*}` indexed by `H₂(W)`**: reindexing `meridianBasis`
along an additive equivalence `eW : CokerTranspose A ≃+ W₂` (such as `surfaceClassEquiv`). -/
def meridianSurfaceBasis (D : ChargeSplitHopfData k E) {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : A.det ≠ 0) {W₂ : Type*} [AddCommGroup W₂] (eW : CokerTranspose A ≃+ W₂)
    (s : CokerTranspose A → (Fin r → ℤ)) (hs : ∀ c, (s c : CokerTranspose A) = c) :
    Module.Basis W₂ (⨂[k] _ : Fin r, E) (RestrictedAlgebra (matrixPullback k E A)) :=
  (meridianBasis D hA s hs).reindex eW.toEquiv

/-- For arbitrary `A` with `det A ≠ 0`, `RestrictedAlgebra (matrixPullback k E A)` is free over
`E^{⊗r}`. -/
theorem free_restrictedMeridianAlgebra (D : ChargeSplitHopfData k E) {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) :
    Module.Free (⨂[k] _ : Fin r, E) (RestrictedAlgebra (matrixPullback k E A)) :=
  .of_basis (meridianBasis D hA Quotient.out QuotientAddGroup.out_eq')

/-- For arbitrary `A` with `det A ≠ 0`, `RestrictedAlgebra (matrixPullback k E A)` is flat over
`E^{⊗r}`, so positive-length Tor vanishes. -/
theorem flat_restrictedMeridianAlgebra (D : ChargeSplitHopfData k E) {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) :
    Module.Flat (⨂[k] _ : Fin r, E) (RestrictedAlgebra (matrixPullback k E A)) :=
  have := free_restrictedMeridianAlgebra D hA
  inferInstance

/-- For arbitrary `A` with `det A ≠ 0`, `RestrictedAlgebra (matrixPullback k E A)` has free rank
`|det A|` over `E^{⊗r}`. -/
theorem finrank_restrictedMeridianAlgebra (D : ChargeSplitHopfData k E) {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) :
    Module.finrank (⨂[k] _ : Fin r, E) (RestrictedAlgebra (matrixPullback k E A)) =
      A.det.natAbs := by
  have : Nontrivial (⨂[k] _ : Fin r, E) := nontrivial_of_algHom (tensorCounit k E)
  rw [Module.finrank_eq_nat_card_basis (meridianBasis D hA Quotient.out QuotientAddGroup.out_eq'),
    natCard_cokerTranspose hA]

/-- **Length-zero quotient of `(E^{⊗r})_{[A]^*}`**: for arbitrary `A` with `det A ≠ 0`, the
length-zero quotient `(E^{⊗r}) ⧸ ⟨[A]^*(ker ε^{⊗r})⟩` is isomorphic as a `k`-algebra to
`k[CokerTranspose A]`. -/
def meridianLengthZeroEquiv (D : ChargeSplitHopfData k E) {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) :
    ((⨂[k] _ : Fin r, E) ⧸
        restrictedRelationIdeal (matrixPullback k E A) (tensorCounit k E)) ≃ₐ[k]
      AddMonoidAlgebra k (CokerTranspose A) :=
  letI := chargeZeroHopfAlgebra D.charge D.comulZero
  haveI := isCocomm_chargeZero D.comulZero
  ((restrictedRelationIdealQuotEquiv
    (chargeSplitTensorEquiv D.isLaurentUnit D.comulZero D.isGroupLike r)
    (chargeSplitTensorEquiv D.isLaurentUnit D.comulZero D.isGroupLike r)
    (fun x => chargeSplitTensorEquiv_matrixPullback D.isLaurentUnit D.comulZero D.isGroupLike A x)
    (tensorCounit k E)
    (Algebra.TensorProduct.productMap (counit k (Fin r → ℤ)) (tensorCounit k (chargeZero D.charge)))
    (fun x => counit_chargeSplitTensorEquiv D.isLaurentUnit D.comulZero D.isGroupLike x)).trans
    (laurentLengthZeroEquiv A (σ := D.hopfPullbackEquiv hA)
      (fun y => tensorCounit_matrixPullbackHopfEquiv hA D.bigrading y))).trans
    (laurentFactorEquiv k A)

/-- **Length-zero quotient identified with `k[H₂(W)]`**: composing `meridianLengthZeroEquiv`
with an additive equivalence `eW : CokerTranspose A ≃+ W₂` (e.g. `surfaceClassEquiv`). -/
def meridianLengthZeroSurfaceEquiv (D : ChargeSplitHopfData k E) {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0)
    {W₂ : Type*} [AddCommGroup W₂] (eW : CokerTranspose A ≃+ W₂) :
    ((⨂[k] _ : Fin r, E) ⧸
        restrictedRelationIdeal (matrixPullback k E A) (tensorCounit k E)) ≃ₐ[k]
      AddMonoidAlgebra k W₂ :=
  (meridianLengthZeroEquiv D hA).trans (AddMonoidAlgebra.domCongr k k eW)

/-- The length-zero quotient has `finrank` equal to `|det A|`. -/
theorem finrank_meridianLengthZero (D : ChargeSplitHopfData k E) {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) :
    Module.finrank k ((⨂[k] _ : Fin r, E) ⧸
        restrictedRelationIdeal (matrixPullback k E A) (tensorCounit k E)) =
      A.det.natAbs := by
  rw [(meridianLengthZeroEquiv D hA).toLinearEquiv.finrank_eq,
    Module.finrank_eq_nat_card_basis (AddMonoidAlgebra.basis (CokerTranspose A) k),
    natCard_cokerTranspose hA]

/-- The length-zero quotient has `finrank` equal to `Nat.card W₂` for any
`W₂ ≃+ CokerTranspose A`. -/
theorem finrank_meridianLengthZero_eq_natCard (D : ChargeSplitHopfData k E) {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) {W₂ : Type*} [AddCommGroup W₂]
    (eW : CokerTranspose A ≃+ W₂) :
    Module.finrank k ((⨂[k] _ : Fin r, E) ⧸
        restrictedRelationIdeal (matrixPullback k E A) (tensorCounit k E)) =
      Nat.card W₂ := by
  rw [finrank_meridianLengthZero D hA, ← natCard_cokerTranspose hA, Nat.card_congr eW.toEquiv]

end TheoremF61

section UnifiedTheoremF61

/-- **Skeletal convergence in every bidegree** (Paper F, proof of Theorem 6.1, F l.≈4063-4068):
for an exhaustive separated filtration whose length-`(n + 1)` quotients are concentrated in
`h ≤ -(n + 1)`, every bidegree `(h, q)` stabilizes at the finite skeleton
`n = (1 - h).toNat + 1`. -/
def skeletalConvergenceEquiv {k : Type} [Field k] {X : GComplex k} (F : GComplex.Filtration X)
    (hl : ∀ n : ℕ, (GComplex.cone (F.next n)).CohHLE (-((n : ℤ) + 1))) (h q : ℤ) :
    (F.stage ((1 - h).toNat + 1)).Hdeg h q ≃ₗ[k] X.Hdeg h q :=
  F.HdegEquiv hl (by push_cast; omega) q

/-- **Theorem F:6.1 unified algebraic assembly** (Paper F, Theorem 6.1, F l.≈3562, 4008-4092):
for any surgery matrix `A` with `det A ≠ 0`, a charge-split conilpotent meridian Hopf algebra `E`,
the exact-sequence and Mayer–Vietoris homology data identifying `CokerTranspose A ≃+ H₂(W)`,
and a bar-length skeletal filtration `F` on `X` with layer bounds `h ≤ -(n + 1)`:

1. `RestrictedAlgebra (matrixPullback k E A)` is free (and flat) over `E^{⊗r}` of rank
   `|det A| = Nat.card W₂`, with explicit basis indexed by `W₂` via `surfaceClassEquiv`;
2. its length-zero quotient is isomorphic as a `k`-algebra to `k[CokerTranspose A]` and to
   `k[W₂]`, of `finrank = |det A| = Nat.card W₂`;
3. in every bidegree `(h, q)`, a finite skeleton of `F` computes `H^{h,q}(X)` via `HdegEquiv`. -/
theorem theoremF61_assembly {k : Type} [Field k] [CharZero k] {E : Type*} [CommRing E]
    [HopfAlgebra k E] [Coalgebra.IsCocomm k E] (D : ChargeSplitHopfData k E)
    {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0)
    {P H₂J T₂ N₂ C₂ W₂ T₁ N₁ C₁ : Type*}
    [AddCommGroup P] [AddCommGroup H₂J] [Subsingleton H₂J]
    [AddCommGroup T₂] [AddCommGroup N₂] [AddCommGroup C₂] [AddCommGroup W₂]
    [AddCommGroup T₁] [AddCommGroup N₁] [AddCommGroup C₁]
    (eP : (Fin r → ℤ) ≃+ P) (ι : P →+ (Fin r → ℤ)) (d : (Fin r → ℤ) →+ N₂) (ρ : N₂ →+ H₂J)
    (hι : ∀ v, ι (eP v) = Aᵀ *ᵥ v) (h₁ : Function.Exact ι d) (h₂ : Function.Exact d ρ)
    (α : T₂ →+ N₂ × C₂) (β : N₂ × C₂ →+ W₂) (δ : W₂ →+ T₁) (γ : T₁ →+ N₁ × C₁)
    (hαβ : Function.Exact α β) (hβδ : Function.Exact β δ) (hδγ : Function.Exact δ γ)
    (hcap : Function.Bijective fun x ↦ (α x).2) (eT₁ : (Fin r → ℤ) ≃+ T₁)
    (μ : (Fin r → ℤ) →+ N₁) (hμ : Function.Injective μ) (hγ : ∀ v, (γ (eT₁ v)).1 = μ (A *ᵥ v))
    {X : GComplex k} (F : GComplex.Filtration X)
    (hl : ∀ n : ℕ, (GComplex.cone (F.next n)).CohHLE (-((n : ℤ) + 1))) :
    Module.Free (⨂[k] _ : Fin r, E) (RestrictedAlgebra (matrixPullback k E A)) ∧
    Module.Flat (⨂[k] _ : Fin r, E) (RestrictedAlgebra (matrixPullback k E A)) ∧
    Nonempty (Module.Basis W₂ (⨂[k] _ : Fin r, E)
      (RestrictedAlgebra (matrixPullback k E A))) ∧
    Module.finrank (⨂[k] _ : Fin r, E) (RestrictedAlgebra (matrixPullback k E A)) =
      A.det.natAbs ∧
    Nonempty (((⨂[k] _ : Fin r, E) ⧸
        restrictedRelationIdeal (matrixPullback k E A) (tensorCounit k E)) ≃ₐ[k]
      AddMonoidAlgebra k (CokerTranspose A)) ∧
    Nonempty (((⨂[k] _ : Fin r, E) ⧸
        restrictedRelationIdeal (matrixPullback k E A) (tensorCounit k E)) ≃ₐ[k]
      AddMonoidAlgebra k W₂) ∧
    Module.finrank k ((⨂[k] _ : Fin r, E) ⧸
        restrictedRelationIdeal (matrixPullback k E A) (tensorCounit k E)) = A.det.natAbs ∧
    A.det.natAbs = Nat.card W₂ ∧
    (∀ h q : ℤ, ∀ n : ℕ, 1 - h < (n : ℤ) + 1 →
      Nonempty ((F.stage n).Hdeg h q ≃ₗ[k] X.Hdeg h q)) := by
  let eW : CokerTranspose A ≃+ W₂ :=
    surfaceClassEquiv A hA eP ι d ρ hι h₁ h₂ α β δ γ hαβ hβδ hδγ hcap eT₁ μ hμ hγ
  refine ⟨free_restrictedMeridianAlgebra D hA, flat_restrictedMeridianAlgebra D hA,
    ⟨meridianSurfaceBasis D hA eW Quotient.out QuotientAddGroup.out_eq'⟩,
    finrank_restrictedMeridianAlgebra D hA,
    ⟨meridianLengthZeroEquiv D hA⟩,
    ⟨meridianLengthZeroSurfaceEquiv D hA eW⟩,
    finrank_meridianLengthZero D hA,
    (natCard_surfaceClasses A hA eP ι d ρ hι h₁ h₂ α β δ γ hαβ hβδ hδγ hcap eT₁ μ hμ hγ).symm,
    fun h q n hn => ⟨F.HdegEquiv hl hn q⟩⟩

end UnifiedTheoremF61

/-! ### Section 5: Lemma F:6.4 and Theorem F:6.9 homotopy-sphere specialization -/

section HomotopySphere

/-- View passage data `Passages r n` as `SignedPassages n r`. -/
def passagesToSigned {r n : ℕ} (P : Passages r n) : SignedPassages n r where
  loop := P.loop
  gen := P.gen
  sign := P.sign

/-- `passagesToSigned` preserves the surgery matrix. -/
theorem passagesToSigned_matrix {r n : ℕ} (P : Passages r n) :
    (passagesToSigned P).matrix = P.matrix :=
  rfl

/-- An integer matrix with unit determinant stays invertible after mapping into any field `k`. -/
theorem isUnit_map_intCast_det_of_isUnit_det (k : Type*) [Field k] {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : IsUnit A.det) :
    IsUnit (A.map (Int.cast : ℤ → k)).det := by
  have hdet : (A.map (Int.cast : ℤ → k)).det = (A.det : k) := by
    simpa using ((Int.castRingHom k).map_det A).symm
  rw [hdet]
  exact hA.map (Int.castRingHom k)

/-- Over a characteristic-zero field `k`, any integer matrix with `det A ≠ 0` is invertible
over `k`. -/
theorem isUnit_map_intCast_det_of_det_ne_zero (k : Type*) [Field k] [CharZero k] {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) :
    IsUnit (A.map (Int.cast : ℤ → k)).det := by
  have hdet : (A.map (Int.cast : ℤ → k)).det = (A.det : k) := by
    simpa using ((Int.castRingHom k).map_det A).symm
  rw [hdet, isUnit_iff_ne_zero]
  exact_mod_cast hA

/-- **Lemma F:6.4 (vanishing of undotted sweeps, arbitrary characteristic for unimodular `A`)**:
if `P.matrix` is unimodular and the tube of hole spheres at every generator is trivial, then every
undotted insertion `U i` vanishes over any field `k`. -/
theorem lemmaF64_undotted_eq_zero_of_isUnit_det {n r : ℕ} (P : SignedPassages n r)
    (k : Type*) [Field k] {R : Type*} [CommRing R] [Algebra k R]
    (hA : IsUnit P.matrix.det) (U : Fin r → R) (D : Fin r → Rˣ)
    (h : ∀ j, ∏ a with P.gen a = j, P.passageSphere U D a = 1) (i : Fin r) :
    U i = 0 :=
  P.undotted_eq_zero k (isUnit_map_intCast_det_of_isUnit_det k hA) U D h i

/-- **Lemma F:6.4 (vanishing of undotted sweeps, characteristic zero for `det A ≠ 0`)**:
if `det P.matrix ≠ 0` and the tube of hole spheres at every generator is trivial, then every
undotted insertion `U i` vanishes over any characteristic-zero field `k`. -/
theorem lemmaF64_undotted_eq_zero_of_det_ne_zero {n r : ℕ} (P : SignedPassages n r)
    (k : Type*) [Field k] [CharZero k] {R : Type*} [CommRing R] [Algebra k R]
    (hA : P.matrix.det ≠ 0) (U : Fin r → R) (D : Fin r → Rˣ)
    (h : ∀ j, ∏ a with P.gen a = j, P.passageSphere U D a = 1) (i : Fin r) :
    U i = 0 :=
  P.undotted_eq_zero k (isUnit_map_intCast_det_of_det_ne_zero k hA) U D h i

/-- Lift a unimodular integer matrix (`IsUnit A.det`) to an element of `GL_r(ℤ)`. -/
def unimodularGL {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (hA : IsUnit A.det) :
    GL (Fin r) ℤ :=
  (Matrix.isUnit_iff_isUnit_det A).2 hA |>.unit

/-- The underlying matrix of `unimodularGL hA` is `A`. -/
theorem coe_unimodularGL {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (hA : IsUnit A.det) :
    ((unimodularGL hA : GL (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℤ) = A :=
  rfl

/-- If `IsUnit A.det`, then `|det A| = 1`. -/
theorem natAbs_det_eq_one_of_isUnit_det {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsUnit A.det) : A.det.natAbs = 1 :=
  Int.isUnit_iff_natAbs_eq.1 hA

/-- If `IsUnit A.det`, then `CokerTranspose A` is a subsingleton. -/
theorem subsingleton_cokerTranspose_of_isUnit_det {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsUnit A.det) : Subsingleton (CokerTranspose A) := by
  have hcard : Nat.card (CokerTranspose A) = 1 := by
    rw [natCard_cokerTranspose hA.ne_zero, natAbs_det_eq_one_of_isUnit_det hA]
  have : Finite (CokerTranspose A) := finite_cokerTranspose hA.ne_zero
  exact Finite.card_le_one_iff_subsingleton.1 hcard.le

/-- When `IsUnit A.det`, the group algebra `k[CokerTranspose A]` is isomorphic to `k`. -/
def cokerTransposeGroupAlgebraEquivBase (k : Type*) [CommRing k] {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : IsUnit A.det) :
    AddMonoidAlgebra k (CokerTranspose A) ≃ₐ[k] k :=
  haveI : Subsingleton (CokerTranspose A) := subsingleton_cokerTranspose_of_isUnit_det hA
  AlgEquiv.ofAlgHom (counit k (CokerTranspose A)) (Algebra.ofId k _)
    (AlgHom.ext fun c => by simp)
    (AddMonoidAlgebra.algHom_ext (fun g => by
      have hg : g = 0 := Subsingleton.elim g 0
      subst hg
      change Algebra.ofId k (AddMonoidAlgebra k (CokerTranspose A))
        (counit k (CokerTranspose A) (single 0 1)) = single 0 1
      rw [counit_single, map_one, AddMonoidAlgebra.one_def]) (Subsingleton.elim _ _))

section UnimodularMeridian

variable {k E : Type*} [CommRing k] [CommRing E] [HopfAlgebra k E] [Coalgebra.IsCocomm k E]

/-- For a unimodular matrix `A`, `RestrictedAlgebra (matrixPullback k E A)` is free over `E^{⊗r}`
(in arbitrary characteristic, without conilpotency). -/
theorem free_restrictedMeridianAlgebra_of_isUnit_det {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsUnit A.det) :
    Module.Free (⨂[k] _ : Fin r, E) (RestrictedAlgebra (matrixPullback k E A)) := by
  have heq : matrixPullback k E A = (matrixPullbackEquiv k E (unimodularGL hA)).toAlgHom := rfl
  rw [heq]
  exact .of_basis (RestrictedAlgebra.basisOfAlgEquiv (matrixPullbackEquiv k E (unimodularGL hA)))

/-- For a unimodular matrix `A`, `RestrictedAlgebra (matrixPullback k E A)` has free rank `1`
over `E^{⊗r}`. -/
theorem finrank_restrictedMeridianAlgebra_of_isUnit_det [Nontrivial k] {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : IsUnit A.det) :
    Module.finrank (⨂[k] _ : Fin r, E) (RestrictedAlgebra (matrixPullback k E A)) = 1 := by
  have : Nontrivial (⨂[k] _ : Fin r, E) := nontrivial_of_algHom (tensorCounit k E)
  have heq : matrixPullback k E A = (matrixPullbackEquiv k E (unimodularGL hA)).toAlgHom := rfl
  rw [heq]
  exact RestrictedAlgebra.finrank_restrictedAlgebra_algEquiv
    (matrixPullbackEquiv k E (unimodularGL hA))

/-- For a unimodular matrix `A`, the length-zero quotient `(E^{⊗r}) ⧸ ⟨[A]^*(ker ε^{⊗r})⟩` is
isomorphic as a `k`-algebra to `k` (in arbitrary characteristic). -/
def meridianLengthZeroEquivBaseOfIsUnitDet {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsUnit A.det) :
    ((⨂[k] _ : Fin r, E) ⧸
        restrictedRelationIdeal (matrixPullback k E A) (tensorCounit k E)) ≃ₐ[k] k :=
  let P := unimodularGL hA
  have hmap : restrictedRelationIdeal (matrixPullback k E A) (tensorCounit k E) =
      RingHom.ker (tensorCounit (ι := Fin r) k E : _ →+* k) := by
    have hcomap : RingHom.ker (tensorCounit (ι := Fin r) k E : _ →+* k) =
        (RingHom.ker (tensorCounit (ι := Fin r) k E : _ →+* k)).comap
          (matrixPullback k E A).toRingHom := by
      ext x
      simp [RingHom.mem_ker, tensorCounit_matrixPullback]
    have hsurjM : Function.Surjective (matrixPullback k E A).toRingHom :=
      (matrixPullbackEquiv k E P).surjective
    rw [restrictedRelationIdeal]
    conv_lhs => rw [hcomap]
    exact Ideal.map_comap_of_surjective (matrixPullback k E A).toRingHom hsurjM _
  have hsurj : Function.Surjective (tensorCounit k E) := fun c =>
    ⟨algebraMap k _ c, AlgHom.commutes (tensorCounit k E) c⟩
  (Ideal.quotientEquivAlgOfEq k hmap).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := tensorCounit k E) hsurj)

/-- For a unimodular matrix `A`, the length-zero quotient has `finrank` equal to `1`. -/
theorem finrank_meridianLengthZero_of_isUnit_det [Nontrivial k] {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : IsUnit A.det) :
    Module.finrank k ((⨂[k] _ : Fin r, E) ⧸
        restrictedRelationIdeal (matrixPullback k E A) (tensorCounit k E)) = 1 := by
  rw [(meridianLengthZeroEquivBaseOfIsUnitDet (k := k) (E := E) hA).toLinearEquiv.finrank_eq,
    Module.finrank_self]

end UnimodularMeridian

/-- **Theorem F:6.9 homotopy-sphere assembly** (Paper F, Lemma 6.4 and Theorem 6.9,
F l.≈3783-3838, 4226-4270): given an acyclic handle boundary `A₀ : Matrix (Fin r₁) (Fin r₂) ℤ`
with `H₂ = ker A₀ = 0` and `H₁ = ℤ^{r₁} ⧸ im A₀ = 0`:

1. `r₁ = r₂`, and after identifying columns with rows via an equivalence `e : Fin r₁ ≃ Fin r₂`,
   the square surgery matrix `A := A₀.submatrix id e` is unimodular (`IsUnit A.det`,
   `|det A| = 1`);
2. for any commutative cocommutative Hopf algebra `E` over any field `k`,
   `RestrictedAlgebra (matrixPullback k E A)` is free of rank `1` over `E^{⊗r₁}`, and its
   length-zero quotient is isomorphic as a `k`-algebra to `k` (of `finrank = 1`);
3. for any `SignedPassages n r₁` realizing `A` with trivial generator tubes, every undotted sweep
   vanishes (`U i = 0`, Lemma F:6.4);
4. Künneth vacuum spanning: if `finrank k (V ⊗[k] W) = 1` and `v ⊗ₜ w ≠ 0`, then `V = k · v` and
   `W = k · w`;
5. integral vanishing transfer: any class `x : M` vanishing in `ℚ ⊗[ℤ] M` vanishes in `K ⊗[ℤ] M`
   for every field `K` whose characteristic lies outside a finite set of primes. -/
theorem theoremF69_homotopySphere_assembly {r₁ r₂ : ℕ} {A₀ : Matrix (Fin r₁) (Fin r₂) ℤ}
    (hker : LinearMap.ker (Matrix.mulVecLin A₀) = ⊥)
    (hrange : LinearMap.range (Matrix.mulVecLin A₀) = ⊤)
    (k : Type*) [Field k] (E : Type*) [CommRing E] [HopfAlgebra k E] [Coalgebra.IsCocomm k E] :
    r₁ = r₂ ∧
    ∃ e : Fin r₁ ≃ Fin r₂,
      let A : Matrix (Fin r₁) (Fin r₁) ℤ := A₀.submatrix id e
      IsUnit A.det ∧
      A.det.natAbs = 1 ∧
      Module.Free (⨂[k] _ : Fin r₁, E) (RestrictedAlgebra (matrixPullback k E A)) ∧
      Module.finrank (⨂[k] _ : Fin r₁, E) (RestrictedAlgebra (matrixPullback k E A)) = 1 ∧
      Nonempty (((⨂[k] _ : Fin r₁, E) ⧸
          restrictedRelationIdeal (matrixPullback k E A) (tensorCounit k E)) ≃ₐ[k] k) ∧
      Module.finrank k ((⨂[k] _ : Fin r₁, E) ⧸
          restrictedRelationIdeal (matrixPullback k E A) (tensorCounit k E)) = 1 ∧
      (∀ {n : ℕ} (P : SignedPassages n r₁) {R : Type*} [CommRing R] [Algebra k R],
          P.matrix = A → ∀ (U : Fin r₁ → R) (D : Fin r₁ → Rˣ),
          (∀ j, ∏ a with P.gen a = j, P.passageSphere U D a = 1) → ∀ i, U i = 0) ∧
      (∀ {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
          {v : V} {w : W},
          Module.finrank k (V ⊗[k] W) = 1 → v ⊗ₜ[k] w ≠ 0 →
          Submodule.span k {v} = ⊤ ∧ Submodule.span k {w} = ⊤) ∧
      (∀ {M : Type*} [AddCommGroup M] {x : M},
          (1 : ℚ) ⊗ₜ[ℤ] x = 0 →
          ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧
            ∀ (K : Type*) [Field K], ringChar K ∉ P → (1 : K) ⊗ₜ[ℤ] x = 0) := by
  obtain ⟨hcard, e, hdet⟩ :=
    exists_equiv_isUnit_det_of_ker_eq_bot_of_range_eq_top hker hrange
  refine ⟨by simpa using hcard, e, ?_⟩
  dsimp only
  refine ⟨hdet, natAbs_det_eq_one_of_isUnit_det hdet,
    free_restrictedMeridianAlgebra_of_isUnit_det hdet,
    finrank_restrictedMeridianAlgebra_of_isUnit_det hdet,
    ⟨meridianLengthZeroEquivBaseOfIsUnitDet hdet⟩,
    finrank_meridianLengthZero_of_isUnit_det hdet,
    fun {_} P {_} _ _ hP U D htube i =>
      lemmaF64_undotted_eq_zero_of_isUnit_det P k (hP ▸ hdet) U D htube i,
    fun hdim hvw => span_eq_top_of_finrank_tensorProduct_eq_one hdim hvw,
    fun hx => exists_primes_tmul_eq_zero hx⟩

end HomotopySphere

end ExoticS4.LoopSurgery.Assembly
