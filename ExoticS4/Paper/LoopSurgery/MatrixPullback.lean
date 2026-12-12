/-
Paper F, Theorem 6.1: matrix pullbacks on tensor powers of a Hopf algebra.
-/
module

public import ExoticS4.Paper.LoopSurgery.HopfPower
public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Matrix pullbacks on tensor powers of a Hopf algebra (F l.≈4051-4058)

In the proof of Theorem F:6.1 the Tor page of the gluing of the meridian caps is
`Tor^{E^{⊗r}}((E^{⊗r})_{[A]^*}, k)`, where `E` is the meridian sphere algebra, a commutative
cocommutative Hopf algebra, `E^{⊗r}` is the algebra of functions on `G^r` for the group functor
`G` represented by `E`, and `[A] = f u : G^r → G^r` is the homomorphism
`(A y)_j = ∑ᵢ A_{ji} yᵢ` (F l.≈4051-4054: "Indeed `f(u(y))_j = ∑ᵢ A_{ji} yᵢ`. The subscript
`[A]^*` means restriction of scalars along this pullback, and `k` carries the counit action").
The paper continues: "Unimodular row and column changes act by Hopf automorphisms preserving the
counits" (F l.≈4055), and then applies the power maps of Lemma F:6.5 to the diagonal Smith form
(F l.≈4056-4058).

This file constructs the pullback `[M]^*` for an arbitrary integer matrix and records these
properties, for a commutative cocommutative Hopf algebra `H` over a commutative ring `k`.

Algebra maps `H → C` into a commutative `k`-algebra `C` are the `C`-points of `G`, and their
convolution product is the group law of `G(C)`. Mathlib's convolution group
`WithConv (H →ₐ[k] C)` requires a bialgebra structure on `C`; `convCommGroup` provides it for
every commutative `k`-algebra `C`, with inverse `f ↦ f ∘ S`. The slot inclusion
`ιᵢ : H → H^{⊗ι}` is the `i`th coordinate of `G^ι`, so a homomorphism `G^ι → G^κ` given by `M`
is determined on functions by `[M]^* ∘ ι_j = ∏ᵢ ιᵢ^{* M_{ji}}`.

* `tensorLift`: an algebra map out of `⨂ᵢ Aᵢ` from a family of algebra maps into a commutative
  algebra; `tensorLift_comp_singleAlgHom`, `eq_tensorLift_iff`.
* `matrixPullback k H M : H^{⊗κ} →ₐ[k] H^{⊗ι}` for `M : Matrix κ ι ℤ`, characterized by
  `toConv_matrixPullback_comp_slotInclusion`. For `H = k[t, t⁻¹]` it sends the `j`th Laurent
  variable to `∏ᵢ tᵢ^{M_{ji}}`, the orientation of `SmithChanges.pullback` (this comparison is
  not formalized here).
* `matrixPullback_mul`, `matrixPullback_one`: `[M N]^* = [N]^* ∘ [M]^*` and `[1]^* = id`.
* `tensorCounit_comp_matrixPullback`: every pullback preserves the counit
  `ε^{⊗κ} : H^{⊗κ} → k`; `matrixPullback_neg_one`, `matrixPullback_comp_tensorAntipode`: the
  pullback along `-1` is the antipode `S^{⊗κ}`, and every pullback commutes with it.
* `matrixPullbackEquiv`, `tensorCounit_matrixPullbackEquiv`: an invertible integer matrix acts
  by an algebra automorphism preserving the counit and commuting with the antipode.
* `matrixPullback_diagonal_tprod`, `matrixPullback_diagonal_natCast_tprod`: the pullback along
  `diag(d₁, …, d_r)` is the tensor product of the `dᵢ`th convolution powers of the identity,
  `zpowMap k H dᵢ`, which for `dᵢ ≥ 0` is the power map `powerMap k H dᵢ` of Lemma F:6.5.

**Scope.** The tensor products are ungraded: the Koszul signs of the bigraded algebra `E` are
dropped, as in `ChargeSplitting.lean`. Mathlib has no coalgebra structure on `⨂ᵢ H`, so the
statement that `[P]^*` is a Hopf automorphism is recorded through its compatibility with the
counit and the antipode only. The Tor functor, the meridian sphere algebra and the Smith normal
form are not formalized here.
-/

@[expose] public section

namespace ExoticS4.LoopSurgery

open WithConv PiTensorProduct

open scoped TensorProduct

/-- In a commutative group, `∏ᵢ a^{fᵢ} = a^{∑ᵢ fᵢ}`. -/
lemma prod_zpow_eq_zpow_sum {α G : Type*} [CommGroup G] (s : Finset α) (f : α → ℤ) (a : G) :
    ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

/-! ### Algebra maps out of finite tensor products into commutative algebras -/

section Lift

variable {R ι S : Type*} {A : ι → Type*} [CommSemiring R] [Fintype ι]
  [∀ i, CommSemiring (A i)] [∀ i, Algebra R (A i)] [CommSemiring S] [Algebra R S]

/-- The algebra map `⨂ᵢ Aᵢ → S`, `⊗ᵢ aᵢ ↦ ∏ᵢ fᵢ(aᵢ)`, induced by a family of algebra maps
`fᵢ : Aᵢ → S` into a commutative algebra. -/
noncomputable def tensorLift (f : ∀ i, A i →ₐ[R] S) : (⨂[R] i, A i) →ₐ[R] S :=
  liftAlgHom ((MultilinearMap.mkPiAlgebra R ι S).compLinearMap fun i => (f i).toLinearMap)
    (by simp) (fun x y => by simp [Finset.prod_mul_distrib])

@[simp]
lemma tensorLift_tprod (f : ∀ i, A i →ₐ[R] S) (x : ∀ i, A i) :
    tensorLift f (tprod R x) = ∏ i, f i (x i) := by
  simp [tensorLift]

@[simp]
lemma tensorLift_comp_singleAlgHom [DecidableEq ι] (f : ∀ i, A i →ₐ[R] S) (i : ι) :
    (tensorLift f).comp (singleAlgHom i) = f i := by
  ext a
  rw [AlgHom.comp_apply, singleAlgHom_apply, tensorLift_tprod]
  refine (Finset.prod_eq_single i (fun j _ hj => ?_) (by simp)).trans ?_
  · rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj, map_one]
  · rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]

/-- An algebra map out of `⨂ᵢ Aᵢ` into a commutative algebra is the lift of its restrictions to
the slots. -/
lemma eq_tensorLift_iff [DecidableEq ι] (f : ∀ i, A i →ₐ[R] S) (g : (⨂[R] i, A i) →ₐ[R] S) :
    g = tensorLift f ↔ ∀ i, g.comp (singleAlgHom i) = f i :=
  ⟨fun h i => h ▸ tensorLift_comp_singleAlgHom f i,
    fun h => algHom_ext fun i => by rw [h, tensorLift_comp_singleAlgHom]⟩

/-- A pure tensor is the product of its slots: `⊗ᵢ xᵢ = ∏ᵢ ιᵢ(xᵢ)`. -/
lemma tprod_eq_prod_singleAlgHom [DecidableEq ι] (x : ∀ i, A i) :
    tprod R x = ∏ i, singleAlgHom (R := R) (A := A) i (x i) := by
  have h : tensorLift (fun i => singleAlgHom (R := R) (A := A) i) = AlgHom.id R _ :=
    ((eq_tensorLift_iff _ _).2 fun i => AlgHom.id_comp _).symm
  rw [← tensorLift_tprod, h, AlgHom.id_apply]

end Lift

/-! ### Postcomposition on convolution groups -/

section Postcomp

variable {k H C D : Type*} [CommRing k] [CommRing H] [Bialgebra k H] [CommRing C] [Algebra k C]
  [CommRing D] [Algebra k D]

/-- Postcomposition with an algebra map `h : C → D` is a monoid homomorphism of convolution
monoids `G(C) → G(D)`. -/
noncomputable def convPostcompHom (h : C →ₐ[k] D) :
    WithConv (H →ₐ[k] C) →* WithConv (H →ₐ[k] D) where
  toFun f := toConv (h.comp f.ofConv)
  map_one' := by
    rw [AlgHom.convOne_def, AlgHom.convOne_def, ofConv_toConv, ← AlgHom.comp_assoc,
      Subsingleton.elim (h.comp (Algebra.ofId k C)) (Algebra.ofId k D)]
  map_mul' f g := by
    rw [AlgHom.comp_convMul_distrib, toConv_ofConv]

@[simp]
lemma convPostcompHom_apply (h : C →ₐ[k] D) (f : WithConv (H →ₐ[k] C)) :
    convPostcompHom h f = toConv (h.comp f.ofConv) := rfl

end Postcomp

section ConvGroup

variable {k H C : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [Coalgebra.IsCocomm k H]
  [CommRing C] [Algebra k C]

/-- For a commutative cocommutative Hopf algebra `H`, the algebra maps `H → C` into any
commutative algebra `C` form a commutative group under convolution, the group `G(C)` of
`C`-points of the group functor represented by `H`; the inverse of `f` is `f ∘ S`. This is
Mathlib's convolution group `AlgHom.convGroup` without a bialgebra structure on `C`. -/
noncomputable instance (priority := low) convCommGroup : CommGroup (WithConv (H →ₐ[k] C)) where
  inv f := toConv (f.ofConv.comp (HopfAlgebra.antipodeAlgHom k H))
  inv_mul_cancel f :=
    calc toConv (f.ofConv.comp (HopfAlgebra.antipodeAlgHom k H)) * f
        = convPostcompHom f.ofConv
            (toConv (HopfAlgebra.antipodeAlgHom k H) * toConv (AlgHom.id k H)) := by
          rw [map_mul, convPostcompHom_apply, convPostcompHom_apply, ofConv_toConv, ofConv_toConv,
            AlgHom.comp_id, toConv_ofConv]
      _ = 1 := by rw [AlgHom.antipode_id_cancel, map_one]
  mul_comm := mul_comm

lemma convInv_def (f : WithConv (H →ₐ[k] C)) :
    f⁻¹ = toConv (f.ofConv.comp (HopfAlgebra.antipodeAlgHom k H)) := rfl

end ConvGroup

/-! ### Matrix pullbacks -/

section MatrixPullback

variable (k H : Type*) [CommRing k] [CommRing H] [HopfAlgebra k H] [Coalgebra.IsCocomm k H]
  {κ ι ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Fintype ν]
  [DecidableEq ν]

/-- The inclusion `ιᵢ : H → H^{⊗ι}`, `h ↦ 1 ⊗ ⋯ ⊗ h ⊗ ⋯ ⊗ 1`, of the `i`th slot: the `i`th
coordinate of `G^ι`. -/
noncomputable abbrev slotInclusion (i : ι) : H →ₐ[k] ⨂[k] _ : ι, H :=
  singleAlgHom (R := k) (A := fun _ : ι => H) i

/-- The pullback `[M]^* : H^{⊗κ} → H^{⊗ι}` along the homomorphism `G^ι → G^κ`,
`(M y)_j = ∑ᵢ M_{ji} yᵢ`, of the group functor `G` represented by `H` (F l.≈4051-4054). It
sends the `j`th slot to the convolution product `∏ᵢ ιᵢ^{* M_{ji}}`. -/
noncomputable def matrixPullback (M : Matrix κ ι ℤ) :
    (⨂[k] _ : κ, H) →ₐ[k] ⨂[k] _ : ι, H :=
  tensorLift fun j => (∏ i, toConv (slotInclusion k H i) ^ M j i).ofConv

/-- **Characterization of the matrix pullback** (F l.≈4051-4053):
`[M]^* ∘ ι_j = ∏ᵢ ιᵢ^{* M_{ji}}` in the convolution group of algebra maps `H → H^{⊗ι}`. -/
theorem toConv_matrixPullback_comp_slotInclusion (M : Matrix κ ι ℤ) (j : κ) :
    toConv ((matrixPullback k H M).comp (slotInclusion k H j)) =
      ∏ i, toConv (slotInclusion k H i) ^ M j i := by
  rw [matrixPullback, slotInclusion, tensorLift_comp_singleAlgHom, toConv_ofConv]

/-- `[M]^*` is the unique algebra map with `[M]^* ∘ ι_j = ∏ᵢ ιᵢ^{* M_{ji}}` for all `j`. -/
theorem eq_matrixPullback_iff (M : Matrix κ ι ℤ) (φ : (⨂[k] _ : κ, H) →ₐ[k] ⨂[k] _ : ι, H) :
    φ = matrixPullback k H M ↔
      ∀ j, toConv (φ.comp (slotInclusion k H j)) = ∏ i, toConv (slotInclusion k H i) ^ M j i := by
  refine ⟨fun h j => h ▸ toConv_matrixPullback_comp_slotInclusion k H M j, fun h => ?_⟩
  refine algHom_ext fun j => toConv_injective ?_
  rw [h j]
  exact (toConv_matrixPullback_comp_slotInclusion k H M j).symm

variable {k H}

/-- Postcomposing a convolution product of slot inclusions with `[N]^*`. -/
lemma convPostcompHom_matrixPullback_prod (N : Matrix ι ν ℤ) (e : ι → ℤ) :
    convPostcompHom (matrixPullback k H N) (∏ i, toConv (slotInclusion k H i) ^ e i) =
      ∏ l, toConv (slotInclusion k H l) ^ ∑ i, e i * N i l := by
  have h : ∀ i, convPostcompHom (matrixPullback k H N) (toConv (slotInclusion k H i) ^ e i) =
      ∏ l, toConv (slotInclusion k H l) ^ (N i l * e i) := fun i => by
    rw [map_zpow, convPostcompHom_apply, ofConv_toConv, toConv_matrixPullback_comp_slotInclusion,
      ← Finset.prod_zpow]
    exact Finset.prod_congr rfl fun l _ => (zpow_mul _ _ _).symm
  rw [map_prod, Finset.prod_congr rfl fun i _ => h i, Finset.prod_comm]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [prod_zpow_eq_zpow_sum]
  simp_rw [mul_comm]

variable (k H)

omit [DecidableEq κ] in
/-- **Functoriality** (F l.≈4051-4055): the pullback is contravariant, `[M N]^* = [N]^* ∘ [M]^*`.
In particular `[P A Q]^* = [Q]^* ∘ [A]^* ∘ [P]^*` for the Smith changes `P`, `Q`. -/
theorem matrixPullback_mul (M : Matrix κ ι ℤ) (N : Matrix ι ν ℤ) :
    matrixPullback k H (M * N) = (matrixPullback k H N).comp (matrixPullback k H M) := by
  classical
  refine ((eq_matrixPullback_iff k H _ _).2 fun j => ?_).symm
  rw [AlgHom.comp_assoc, ← ofConv_toConv ((matrixPullback k H M).comp (slotInclusion k H j)),
    toConv_matrixPullback_comp_slotInclusion, ← convPostcompHom_apply,
    convPostcompHom_matrixPullback_prod]
  simp_rw [Matrix.mul_apply]

/-- The pullback along the identity matrix is the identity. -/
theorem matrixPullback_one : matrixPullback k H (1 : Matrix ι ι ℤ) = AlgHom.id k _ := by
  refine ((eq_matrixPullback_iff k H _ _).2 fun j => ?_).symm
  rw [AlgHom.id_comp, Finset.prod_eq_single j (fun i _ hi => ?_) (by simp)]
  · rw [Matrix.one_apply_eq, zpow_one]
  · rw [Matrix.one_apply_ne (Ne.symm hi), zpow_zero]

/-- The counit `ε^{⊗ι} : H^{⊗ι} → k`, `⊗ᵢ hᵢ ↦ ∏ᵢ ε(hᵢ)`. -/
noncomputable def tensorCounit : (⨂[k] _ : ι, H) →ₐ[k] k :=
  tensorLift fun _ => Bialgebra.counitAlgHom k H

omit [Coalgebra.IsCocomm k H] in
/-- The counit restricted to a slot is the counit of `H`, the unit of the convolution group. -/
lemma toConv_tensorCounit_comp_slotInclusion (i : ι) :
    toConv ((tensorCounit k H).comp (slotInclusion k H i)) = 1 := by
  rw [tensorCounit, slotInclusion, tensorLift_comp_singleAlgHom, AlgHom.convOne_def,
    Subsingleton.elim (Algebra.ofId k k) (AlgHom.id k k), AlgHom.id_comp]

omit [DecidableEq κ] in
/-- **Pullbacks preserve the counit** (F l.≈4054-4055): `ε^{⊗ι} ∘ [M]^* = ε^{⊗κ}`. -/
theorem tensorCounit_comp_matrixPullback (M : Matrix κ ι ℤ) :
    (tensorCounit k H).comp (matrixPullback k H M) = tensorCounit k H := by
  classical
  refine algHom_ext fun j => toConv_injective ?_
  rw [AlgHom.comp_assoc, ← ofConv_toConv ((matrixPullback k H M).comp (slotInclusion k H j)),
    toConv_matrixPullback_comp_slotInclusion, ← convPostcompHom_apply,
    toConv_tensorCounit_comp_slotInclusion]
  rw [map_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [map_zpow, convPostcompHom_apply, ofConv_toConv, toConv_tensorCounit_comp_slotInclusion,
    one_zpow]

omit [DecidableEq κ] in
/-- Pointwise form of `tensorCounit_comp_matrixPullback`. -/
@[simp]
theorem tensorCounit_matrixPullback (M : Matrix κ ι ℤ) (x : ⨂[k] _ : κ, H) :
    tensorCounit k H (matrixPullback k H M x) = tensorCounit k H x :=
  DFunLike.congr_fun (tensorCounit_comp_matrixPullback k H M) x

/-- The antipode `S^{⊗ι} : H^{⊗ι} → H^{⊗ι}`, `⊗ᵢ hᵢ ↦ ⊗ᵢ S(hᵢ)`. -/
noncomputable def tensorAntipode : (⨂[k] _ : ι, H) →ₐ[k] ⨂[k] _ : ι, H :=
  tensorLift fun i => (slotInclusion k H i).comp (HopfAlgebra.antipodeAlgHom k H)

/-- The antipode `S^{⊗ι}` is the pullback along `-1`, the inversion of `G^ι`. -/
theorem matrixPullback_neg_one :
    matrixPullback k H (-1 : Matrix ι ι ℤ) = tensorAntipode k H := by
  refine ((eq_matrixPullback_iff k H _ _).2 fun j => ?_).symm
  rw [tensorAntipode, slotInclusion, tensorLift_comp_singleAlgHom,
    Finset.prod_eq_single j (fun i _ hi => ?_) (by simp)]
  · rw [Matrix.neg_apply, Matrix.one_apply_eq, zpow_neg, zpow_one]
    rfl
  · rw [Matrix.neg_apply, Matrix.one_apply_ne (Ne.symm hi), neg_zero, zpow_zero]

/-- **Pullbacks commute with the antipode** (F l.≈4055): `[M]^* ∘ S^{⊗κ} = S^{⊗ι} ∘ [M]^*`. -/
theorem matrixPullback_comp_tensorAntipode (M : Matrix κ ι ℤ) :
    (matrixPullback k H M).comp (tensorAntipode k H) =
      (tensorAntipode k H).comp (matrixPullback k H M) := by
  rw [← matrixPullback_neg_one, ← matrixPullback_neg_one, ← matrixPullback_mul,
    ← matrixPullback_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul]

/-- **Unimodular changes act by automorphisms** (F l.≈4055): an invertible integer matrix `P`
acts on `H^{⊗κ}` by the algebra automorphism `[P]^*`, with inverse `[P⁻¹]^*`. -/
noncomputable def matrixPullbackEquiv (P : GL κ ℤ) :
    (⨂[k] _ : κ, H) ≃ₐ[k] ⨂[k] _ : κ, H :=
  AlgEquiv.ofAlgHom (matrixPullback k H (P : Matrix κ κ ℤ))
    (matrixPullback k H ((P⁻¹ : GL κ ℤ) : Matrix κ κ ℤ))
    (by rw [← matrixPullback_mul, Units.inv_mul, matrixPullback_one])
    (by rw [← matrixPullback_mul, Units.mul_inv, matrixPullback_one])

@[simp]
lemma matrixPullbackEquiv_apply (P : GL κ ℤ) (x : ⨂[k] _ : κ, H) :
    matrixPullbackEquiv k H P x = matrixPullback k H (P : Matrix κ κ ℤ) x := rfl

@[simp]
lemma matrixPullbackEquiv_symm_apply (P : GL κ ℤ) (x : ⨂[k] _ : κ, H) :
    (matrixPullbackEquiv k H P).symm x = matrixPullback k H ((P⁻¹ : GL κ ℤ) : Matrix κ κ ℤ) x :=
  rfl

/-- The automorphisms `[P]^*` preserve the counit (F l.≈4055). -/
theorem tensorCounit_matrixPullbackEquiv (P : GL κ ℤ) (x : ⨂[k] _ : κ, H) :
    tensorCounit k H (matrixPullbackEquiv k H P x) = tensorCounit k H x :=
  tensorCounit_matrixPullback k H (P : Matrix κ κ ℤ) x

/-- The automorphisms `[P]^*` commute with the antipode (F l.≈4055). -/
theorem matrixPullbackEquiv_tensorAntipode (P : GL κ ℤ) (x : ⨂[k] _ : κ, H) :
    matrixPullbackEquiv k H P (tensorAntipode k H x) =
      tensorAntipode k H (matrixPullbackEquiv k H P x) :=
  DFunLike.congr_fun (matrixPullback_comp_tensorAntipode k H (P : Matrix κ κ ℤ)) x

/-! ### Diagonal matrices and power maps -/

/-- The `d`th power on the group functor represented by `H`, for `d ∈ ℤ`: the `d`th power of the
identity in the convolution group of algebra maps `H → H`. -/
noncomputable def zpowMap (d : ℤ) : H →ₐ[k] H := (toConv (AlgHom.id k H) ^ d).ofConv

omit [Fintype ι] in
/-- The slot inclusion intertwines the power maps: `ιᵢ ∘ id^{*d} = ιᵢ^{*d}`. -/
lemma toConv_slotInclusion_comp_zpowMap (i : ι) (d : ℤ) :
    toConv ((slotInclusion k H i).comp (zpowMap k H d)) = toConv (slotInclusion k H i) ^ d := by
  rw [← convPostcompHom_apply, zpowMap, toConv_ofConv, map_zpow, convPostcompHom_apply,
    ofConv_toConv, AlgHom.comp_id]

/-- **Diagonal pullbacks** (F l.≈4056-4058): `[diag(d)]^* ∘ ιᵢ = ιᵢ ∘ id^{*dᵢ}`. -/
theorem matrixPullback_diagonal_comp_slotInclusion (d : ι → ℤ) (i : ι) :
    (matrixPullback k H (Matrix.diagonal d)).comp (slotInclusion k H i) =
      (slotInclusion k H i).comp (zpowMap k H (d i)) := by
  refine toConv_injective ?_
  rw [toConv_matrixPullback_comp_slotInclusion, toConv_slotInclusion_comp_zpowMap,
    Finset.prod_eq_single i (fun l _ hl => ?_) (by simp), Matrix.diagonal_apply_eq]
  rw [Matrix.diagonal_apply_ne _ (Ne.symm hl), zpow_zero]

/-- **Diagonal pullbacks** (F l.≈4056-4058): the pullback along `diag(d₁, …, d_r)` is the tensor
product of the power maps `id^{*dᵢ}`, `⊗ᵢ xᵢ ↦ ⊗ᵢ id^{*dᵢ}(xᵢ)`. -/
theorem matrixPullback_diagonal_tprod (d : ι → ℤ) (x : ι → H) :
    matrixPullback k H (Matrix.diagonal d) (tprod k x) =
      tprod k fun i => zpowMap k H (d i) (x i) := by
  rw [tprod_eq_prod_singleAlgHom, tprod_eq_prod_singleAlgHom, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact DFunLike.congr_fun (matrixPullback_diagonal_comp_slotInclusion k H d i) (x i)

end MatrixPullback

section PowerMap

variable (k H : Type*) [Field k] [CommRing H] [HopfAlgebra k H] [Coalgebra.IsCocomm k H]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For `d ≥ 0` the integral power map is the power map `id^{*d}` of Lemma F:6.5. -/
theorem zpowMap_natCast (d : ℕ) : zpowMap k H d = (powerMap k H d : H →ₐ[k] H) := by
  rw [zpowMap, zpow_natCast]
  exact congrArg ofConv (BialgHom.toAlgHom_convPow (toConv (BialgHom.id k H)) d).symm

/-- **Diagonal pullbacks with nonnegative entries** (F l.≈4056-4058): for the Smith form
`diag(d₁, …, d_r)`, `dᵢ ≥ 0`, the pullback is the tensor product of the power maps of
Lemma F:6.5, `⊗ᵢ xᵢ ↦ ⊗ᵢ id^{*dᵢ}(xᵢ)`. -/
theorem matrixPullback_diagonal_natCast_tprod (d : ι → ℕ) (x : ι → H) :
    matrixPullback k H (Matrix.diagonal fun i => (d i : ℤ)) (tprod k x) =
      tprod k fun i => powerMap k H (d i) (x i) := by
  rw [matrixPullback_diagonal_tprod]
  simp_rw [zpowMap_natCast]
  rfl

end PowerMap

end ExoticS4.LoopSurgery
