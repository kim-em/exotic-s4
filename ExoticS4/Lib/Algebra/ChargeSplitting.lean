/-
Paper F, Lemma 6.5: the charge splitting `E = k[t, t⁻¹] ⊗ H` of the meridian sphere algebra.
-/
module

public import Mathlib

/-!
# Charge splitting of the meridian sphere algebra (F l.≈3888-3895, ≈3914-3923)

Lemma 6.5 of paper F (F l.≈3888-3895) asserts an isomorphism of bigraded Hopf algebras
`E = k[t, t⁻¹] ⊗ H`, where `E` is the meridian sphere algebra, `t` the normalized once-dotted
sphere of bidegree `(0, 0)`, and `H = E₀` the subalgebra of charge zero. The proof
(F l.≈3914-3923) uses only the following facts, which are the hypotheses here:

* `E` decomposes by charge (the deck degree in `H₂(S² × I; ℤ) = ℤ`), `E = ⊕_b E_b`, and
  multiplication adds charges (F l.≈3914-3915): `𝓔 : ℤ → Submodule k E` with
  `DirectSum.Decomposition 𝓔` and `SetLike.GradedMonoid 𝓔`;
* `Δ` sends `E_b` into `E_b ⊗ E_b`, because the enclosing sphere represents the sum of the two
  hole spheres (F l.≈3917-3919). Only the case `b = 0` is used (`ComulMemZero`);
* `t` has charge one and is invertible, `t⁻¹` being the oppositely oriented dotted sphere
  (F l.≈3919-3921): `t : Eˣ` with `↑t ∈ 𝓔 1` (`IsLaurentUnit`). That `t⁻¹` has charge `-1`
  then follows (`IsLaurentUnit.inv_mem`);
* `t` is central, since it has bidegree `(0, 0)` and `E` is graded commutative (F l.≈3892, 3901);
* `t` is group-like, `ε t = 1` and `Δ t = t ⊗ t` (F l.≈3919-3920), in the form used:
  `Δ(t x) = (t ⊗ t) Δ(x)` and `ε(t x) = ε(x)` (`IsGroupLikeMul`).

**Signs.** `E` is bigraded and graded commutative, so its tensor square carries the Koszul sign
rule, and `Δ` is multiplicative for the signed product on `E ⊗ E`. Mathlib's tensor products of
algebras and coalgebras carry no signs. They are nevertheless the right ones for the statements
below: every element of `k[T, T⁻¹]` and every power of `t` has bidegree `(0, 0)`, so every Koszul
sign that occurs in the product of `k[T, T⁻¹] ⊗ H`, in its comultiplication
`Δ(T ^ b ⊗ h) = Σ (T ^ b ⊗ h₁) ⊗ (T ^ b ⊗ h₂)`, and in `(t ⊗ t) · Δ(x)` is `+1`. For this
reason the coalgebra part is stated for an algebra `E` with a coalgebra structure, without
Mathlib's `Bialgebra` (whose `Δ` is multiplicative for the unsigned product); only the
consequence `IsGroupLikeMul` of multiplicativity is assumed. The bialgebra version
`IsLaurentUnit.splittingBialgEquiv` is the special case of an honest `Bialgebra`, for instance
when all homological degrees are even.

**Results.**
* `IsLaurentUnit.splittingEquiv`: `k[T, T⁻¹] ⊗ H ≃ₐ[k] E`, `T ^ b ⊗ h ↦ t ^ b h`
  (`IsLaurentUnit.splittingEquiv_tmul`). Surjectivity: `E_b = t ^ b E₀`; injectivity: the
  direct sum decomposition.
* `chargeZeroCoalgebra`: the coalgebra structure on `H` restricted from `E`.
* `IsLaurentUnit.splittingCoalgEquiv`: the same map is an isomorphism of coalgebras, for the
  tensor product coalgebra structure on `k[T, T⁻¹] ⊗ H` (with `T ^ b` group-like).
* `IsLaurentUnit.splittingBialgEquiv`: if `E` is a `Bialgebra` and `t` is group-like, `H` is a
  bialgebra (`chargeZeroBialgebra`) and the map is an isomorphism of bialgebras.

**Scope.** Not formalized: the geometric construction of `E` and its Hopf algebra structure
(F l.≈3895-3913), the charge decomposition by deck degrees, the computation `Δ t = t ⊗ t` by
spherical tubing, graded commutativity (see `ExoticS4.GradedEckmannHilton`), and antipodes (a
bialgebra isomorphism of Hopf algebras automatically preserves the antipodes). The second part
of Lemma 6.5 (the power maps on `H`, F l.≈3924ff.) is not treated here.
-/

@[expose] public section

namespace ExoticS4.ChargeSplitting

open scoped TensorProduct
open Coalgebra DirectSum LaurentPolynomial

/-- A tensor product of two linear maps that have left inverses is injective. -/
theorem map_injective_of_comp_eq_id {k M N P Q : Type*} [CommRing k] [AddCommGroup M]
    [Module k M] [AddCommGroup N] [Module k N] [AddCommGroup P] [Module k P] [AddCommGroup Q]
    [Module k Q] {f : M →ₗ[k] N} {g : N →ₗ[k] M} (hfg : g ∘ₗ f = LinearMap.id)
    {f' : P →ₗ[k] Q} {g' : Q →ₗ[k] P} (hfg' : g' ∘ₗ f' = LinearMap.id) :
    Function.Injective (TensorProduct.map f f') :=
  Function.LeftInverse.injective (g := TensorProduct.map g g') fun z => by
    rw [TensorProduct.map_map, hfg, hfg', TensorProduct.map_id, LinearMap.id_apply]

/-- A monomial `a T ^ n` of `k[T, T⁻¹]` is the scalar multiple `a • T ^ n`. -/
theorem C_mul_T_eq_smul {k : Type*} [CommRing k] (a : k) (n : ℤ) :
    (C a * T n : LaurentPolynomial k) = a • T n := by
  simp [Algebra.smul_def]

variable {k E : Type*} [CommRing k] [Ring E] [Algebra k E]

/-! ### The charge-zero subalgebra `H` -/

section ChargeZero

variable (𝓔 : ℤ → Submodule k E) [SetLike.GradedMonoid 𝓔]

/-- The charge-zero part `H = E₀` of a `ℤ`-graded algebra, as a subalgebra (F l.≈3893). -/
abbrev chargeZero : Subalgebra k E := SetLike.GradeZero.subalgebra 𝓔

variable {𝓔} in
/-- Membership in `H` is membership in `E₀`. -/
theorem mem_chargeZero {x : E} : x ∈ chargeZero 𝓔 ↔ x ∈ 𝓔 0 := Iff.rfl

variable [DirectSum.Decomposition 𝓔]

/-- The projection `E → H = E₀` onto the charge-zero component. -/
noncomputable def projZero : E →ₗ[k] chargeZero 𝓔 :=
  LinearMap.codRestrict (Subalgebra.toSubmodule (chargeZero 𝓔))
    ((𝓔 0).subtype ∘ₗ DirectSum.component k ℤ (fun i => 𝓔 i) 0 ∘ₗ
      (DirectSum.decomposeLinearEquiv 𝓔).toLinearMap)
    fun _ => mem_chargeZero.2 (Submodule.coe_mem _)

variable {𝓔} in
/-- The projection to charge zero is the identity on `E₀`. -/
theorem coe_projZero_of_mem {x : E} (hx : x ∈ 𝓔 0) : (projZero 𝓔 x : E) = x :=
  DirectSum.decompose_of_mem_same 𝓔 hx

/-- The projection to charge zero is a left inverse of the inclusion `H → E`. -/
theorem projZero_comp_val : projZero 𝓔 ∘ₗ (chargeZero 𝓔).val.toLinearMap = LinearMap.id :=
  LinearMap.ext fun x => Subtype.ext (coe_projZero_of_mem (mem_chargeZero.1 x.property))

/-- The inclusion `H ⊗ H → E ⊗ E` is injective (`H` is a direct summand of `E`). -/
theorem map_val_injective : Function.Injective
    (TensorProduct.map (chargeZero 𝓔).val.toLinearMap (chargeZero 𝓔).val.toLinearMap) :=
  map_injective_of_comp_eq_id (projZero_comp_val 𝓔) (projZero_comp_val 𝓔)

variable [Coalgebra k E]

/-- The comultiplication of `E` maps the charge-zero part into `E₀ ⊗ E₀`. This is the case
`b = 0` of "`Δ` sends the charge-`b` part of `E` into the tensor product of two charge-`b`
parts" (F l.≈3917-3919, used as `ΔH ⊂ H ⊗ H` at F l.≈3922). -/
def ComulMemZero : Prop :=
  ∀ x ∈ 𝓔 0, comul (R := k) x ∈ LinearMap.range (TensorProduct.map (𝓔 0).subtype (𝓔 0).subtype)

/-- The comultiplication of `H`: the comultiplication of `E` restricted to `E₀`, followed by the
projection to `E₀ ⊗ E₀`. Under `ComulMemZero` the projection does nothing
(`map_val_chargeZeroComul`). -/
noncomputable def chargeZeroComul : chargeZero 𝓔 →ₗ[k] chargeZero 𝓔 ⊗[k] chargeZero 𝓔 :=
  TensorProduct.map (projZero 𝓔) (projZero 𝓔) ∘ₗ comul ∘ₗ (chargeZero 𝓔).val.toLinearMap

/-- The counit of `H`: the counit of `E` restricted to `E₀`. -/
noncomputable def chargeZeroCounit : chargeZero 𝓔 →ₗ[k] k :=
  counit ∘ₗ (chargeZero 𝓔).val.toLinearMap

variable {𝓔}

/-- The comultiplication of `H` is the restriction of that of `E`. -/
theorem map_val_chargeZeroComul (hΔ : ComulMemZero 𝓔) (x : chargeZero 𝓔) :
    TensorProduct.map (chargeZero 𝓔).val.toLinearMap (chargeZero 𝓔).val.toLinearMap
      (chargeZeroComul 𝓔 x) = comul (R := k) (x : E) := by
  obtain ⟨y, hy⟩ := hΔ x (mem_chargeZero.1 x.property)
  have hcomp : ((chargeZero 𝓔).val.toLinearMap ∘ₗ projZero 𝓔) ∘ₗ (𝓔 0).subtype =
      (𝓔 0).subtype :=
    LinearMap.ext fun z => coe_projZero_of_mem z.property
  change TensorProduct.map (chargeZero 𝓔).val.toLinearMap (chargeZero 𝓔).val.toLinearMap
    (TensorProduct.map (projZero 𝓔) (projZero 𝓔) (comul (x : E))) = _
  rw [← hy, TensorProduct.map_map, TensorProduct.map_map, hcomp]

/-- The comultiplication of `H` is the restriction of that of `E`, as linear maps. -/
theorem map_val_comp_chargeZeroComul (hΔ : ComulMemZero 𝓔) :
    TensorProduct.map (chargeZero 𝓔).val.toLinearMap (chargeZero 𝓔).val.toLinearMap ∘ₗ
      chargeZeroComul 𝓔 = comul ∘ₗ (chargeZero 𝓔).val.toLinearMap :=
  LinearMap.ext (map_val_chargeZeroComul hΔ)

/-- Naturality of `Δ ⊗ id` with respect to the inclusion `H → E`. -/
theorem map_chargeZeroComul_id (hΔ : ComulMemZero 𝓔) (w : chargeZero 𝓔 ⊗[k] chargeZero 𝓔) :
    TensorProduct.map
        (TensorProduct.map (chargeZero 𝓔).val.toLinearMap (chargeZero 𝓔).val.toLinearMap)
        (chargeZero 𝓔).val.toLinearMap (TensorProduct.map (chargeZeroComul 𝓔) LinearMap.id w) =
      TensorProduct.map comul LinearMap.id
        (TensorProduct.map (chargeZero 𝓔).val.toLinearMap (chargeZero 𝓔).val.toLinearMap w) := by
  rw [TensorProduct.map_map, TensorProduct.map_map, map_val_comp_chargeZeroComul hΔ,
    LinearMap.comp_id, LinearMap.id_comp]

/-- Naturality of `id ⊗ Δ` with respect to the inclusion `H → E`. -/
theorem map_id_chargeZeroComul (hΔ : ComulMemZero 𝓔) (w : chargeZero 𝓔 ⊗[k] chargeZero 𝓔) :
    TensorProduct.map (chargeZero 𝓔).val.toLinearMap
        (TensorProduct.map (chargeZero 𝓔).val.toLinearMap (chargeZero 𝓔).val.toLinearMap)
        (TensorProduct.map LinearMap.id (chargeZeroComul 𝓔) w) =
      TensorProduct.map LinearMap.id comul
        (TensorProduct.map (chargeZero 𝓔).val.toLinearMap (chargeZero 𝓔).val.toLinearMap w) := by
  rw [TensorProduct.map_map, TensorProduct.map_map, map_val_comp_chargeZeroComul hΔ,
    LinearMap.comp_id, LinearMap.id_comp]

variable (𝓔) in
/-- The coalgebra structure on `H = E₀` restricted from `E`, under the hypothesis
`Δ(E₀) ⊆ E₀ ⊗ E₀` (F l.≈3917-3919, 3922). The axioms follow from those of `E`, because
`H ⊗ H → E ⊗ E` and its threefold analogue are injective. -/
noncomputable abbrev chargeZeroCoalgebra (hΔ : ComulMemZero 𝓔) : Coalgebra k (chargeZero 𝓔) where
  comul := chargeZeroComul 𝓔
  counit := chargeZeroCounit 𝓔
  coassoc := by
    ext x
    refine map_injective_of_comp_eq_id (projZero_comp_val 𝓔)
      (f' := TensorProduct.map (chargeZero 𝓔).val.toLinearMap (chargeZero 𝓔).val.toLinearMap)
      (g' := TensorProduct.map (projZero 𝓔) (projZero 𝓔))
      (by rw [← TensorProduct.map_comp, projZero_comp_val, TensorProduct.map_id]) ?_
    simp only [LinearMap.comp_apply, LinearMap.rTensor, LinearMap.lTensor,
      LinearEquiv.coe_toLinearMap]
    rw [TensorProduct.map_map_assoc, map_chargeZeroComul_id hΔ, map_id_chargeZeroComul hΔ,
      map_val_chargeZeroComul hΔ]
    exact coassoc_apply (R := k) (x : E)
  rTensor_counit_comp_comul := by
    ext x
    refine map_injective_of_comp_eq_id (f := LinearMap.id) (g := LinearMap.id)
      (LinearMap.id_comp _) (projZero_comp_val 𝓔) ?_
    have hw : ∀ w : chargeZero 𝓔 ⊗[k] chargeZero 𝓔,
        TensorProduct.map LinearMap.id (chargeZero 𝓔).val.toLinearMap
          (TensorProduct.map (chargeZeroCounit 𝓔) LinearMap.id w) =
        TensorProduct.map counit LinearMap.id (TensorProduct.map
          (chargeZero 𝓔).val.toLinearMap (chargeZero 𝓔).val.toLinearMap w) := fun w => by
      simp only [TensorProduct.map_map, chargeZeroCounit, LinearMap.comp_id, LinearMap.id_comp]
    simp only [LinearMap.comp_apply, LinearMap.rTensor]
    rw [hw, map_val_chargeZeroComul hΔ]
    exact rTensor_counit_comul (R := k) (x : E)
  lTensor_counit_comp_comul := by
    ext x
    refine map_injective_of_comp_eq_id (f' := LinearMap.id) (g' := LinearMap.id)
      (projZero_comp_val 𝓔) (LinearMap.id_comp _) ?_
    have hw : ∀ w : chargeZero 𝓔 ⊗[k] chargeZero 𝓔,
        TensorProduct.map (chargeZero 𝓔).val.toLinearMap LinearMap.id
          (TensorProduct.map LinearMap.id (chargeZeroCounit 𝓔) w) =
        TensorProduct.map LinearMap.id counit (TensorProduct.map
          (chargeZero 𝓔).val.toLinearMap (chargeZero 𝓔).val.toLinearMap w) := fun w => by
      simp only [TensorProduct.map_map, chargeZeroCounit, LinearMap.comp_id, LinearMap.id_comp]
    simp only [LinearMap.comp_apply, LinearMap.lTensor]
    rw [hw, map_val_chargeZeroComul hΔ]
    exact lTensor_counit_comul (R := k) (x : E)

end ChargeZero

/-! ### The Laurent unit `t` and the splitting map -/

/-- The unit `t` (the normalized once-dotted sphere) has charge one and is central
(F l.≈3892, 3901, 3919-3921). Centrality is the form in which the proof uses that `t` has
bidegree `(0, 0)` in the graded commutative algebra `E`. -/
structure IsLaurentUnit (𝓔 : ℤ → Submodule k E) (t : Eˣ) : Prop where
  /-- The dotted sphere `t` has charge one. -/
  mem_one : (t : E) ∈ 𝓔 1
  /-- `t` is central. -/
  commute : ∀ x : E, Commute (t : E) x

/-- Left multiplication by `t` is compatible with the coalgebra structure:
`Δ(t x) = (t ⊗ t) Δ(x)` and `ε(t x) = ε(x)`. This is how the proof uses that `t` is group-like,
`Δ t = t ⊗ t` and `ε t = 1` (F l.≈3919-3920): since `t` has bidegree `(0, 0)`, the product
`(t ⊗ t) · Δ(x)` carries no Koszul sign. In a Mathlib `Bialgebra` it follows from
`IsGroupLikeElem` (`IsGroupLikeElem.isGroupLikeMul`). -/
structure IsGroupLikeMul [Coalgebra k E] (t : Eˣ) : Prop where
  /-- `Δ(t x) = (t ⊗ t) Δ(x)`. -/
  comul_mul : ∀ x : E, comul (R := k) ((t : E) * x) = ((t : E) ⊗ₜ[k] (t : E)) * comul x
  /-- `ε(t x) = ε(x)`. -/
  counit_mul : ∀ x : E, counit (R := k) ((t : E) * x) = counit x

/-- In a bialgebra, a group-like unit satisfies `IsGroupLikeMul`. -/
theorem _root_.IsGroupLikeElem.isGroupLikeMul {k E : Type*} [CommRing k] [Ring E]
    [Bialgebra k E] {t : Eˣ} (ht : IsGroupLikeElem k (t : E)) : IsGroupLikeMul (k := k) t where
  comul_mul x := by rw [Bialgebra.comul_mul, ht.comul_eq_tmul_self]
  counit_mul x := by rw [Bialgebra.counit_mul, ht.counit_eq_one, one_mul]

namespace IsGroupLikeMul

variable [Coalgebra k E] {t : Eˣ}

/-- `Δ(t ^ n x) = (t ^ n ⊗ t ^ n) Δ(x)` for every integer `n`. -/
theorem comul_zpow_mul (ht : IsGroupLikeMul (k := k) t) (n : ℤ) (x : E) :
    comul (R := k) (((t ^ n : Eˣ) : E) * x) =
      (((t ^ n : Eˣ) : E) ⊗ₜ[k] ((t ^ n : Eˣ) : E)) * comul x := by
  induction n using Int.induction_on generalizing x with
  | zero => simp [← Algebra.TensorProduct.one_def]
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, mul_assoc, ih, ht.comul_mul, ← mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul]
  | pred n ih =>
    have hinv : comul (R := k) (((t⁻¹ : Eˣ) : E) * x) =
        (((t⁻¹ : Eˣ) : E) ⊗ₜ[k] ((t⁻¹ : Eˣ) : E)) * comul x := by
      calc comul (R := k) (((t⁻¹ : Eˣ) : E) * x)
          = ((((t⁻¹ : Eˣ) : E) ⊗ₜ[k] ((t⁻¹ : Eˣ) : E)) * ((t : E) ⊗ₜ[k] (t : E))) *
              comul (R := k) (((t⁻¹ : Eˣ) : E) * x) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, Units.inv_mul,
              ← Algebra.TensorProduct.one_def, one_mul]
        _ = (((t⁻¹ : Eˣ) : E) ⊗ₜ[k] ((t⁻¹ : Eˣ) : E)) * comul x := by
            rw [mul_assoc, ← ht.comul_mul, Units.mul_inv_cancel_left]
    rw [zpow_sub_one, Units.val_mul, mul_assoc, ih, hinv, ← mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul]

/-- `ε(t ^ n x) = ε(x)` for every integer `n`. -/
theorem counit_zpow_mul (ht : IsGroupLikeMul (k := k) t) (n : ℤ) (x : E) :
    counit (R := k) (((t ^ n : Eˣ) : E) * x) = counit x := by
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih => rw [zpow_add_one, Units.val_mul, mul_assoc, ih, ht.counit_mul]
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, mul_assoc, ih, ← ht.counit_mul, Units.mul_inv_cancel_left]

end IsGroupLikeMul

namespace IsLaurentUnit

variable {𝓔 : ℤ → Submodule k E} {t : Eˣ}

variable (t) in
/-- The algebra map `k[T, T⁻¹] → E` sending `T` to `t`. -/
noncomputable def laurent : LaurentPolynomial k →ₐ[k] E :=
  AddMonoidAlgebra.lift k E ℤ ((Units.coeHom E).comp (zpowersHom Eˣ t))

/-- `T ^ n ↦ t ^ n`. -/
theorem laurent_T (n : ℤ) : laurent t (T n : LaurentPolynomial k) = ((t ^ n : Eˣ) : E) := by
  simp [laurent, T, -single_eq_C_mul_T]

/-- `a T ^ n ↦ a t ^ n`. -/
theorem laurent_C_mul_T (n : ℤ) (a : k) :
    laurent t (C a * T n : LaurentPolynomial k) = a • ((t ^ n : Eˣ) : E) := by
  rw [C_mul_T_eq_smul, map_smul, laurent_T]

/-- The image of `k[T, T⁻¹]` is central. -/
theorem commute_laurent (h : IsLaurentUnit 𝓔 t) (f : LaurentPolynomial k) (x : E) :
    Commute (laurent t f) x := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_left hq
  | C_mul_T n a =>
    rw [laurent_C_mul_T]
    exact ((h.commute x).units_zpow_left n).smul_left a

variable [SetLike.GradedMonoid 𝓔]

variable (t) in
/-- The algebra map `k[T, T⁻¹] ⊗ H → E`, `T ^ b ⊗ h ↦ t ^ b h`, of Lemma 6.5 of paper F
(F l.≈3921-3923). It is multiplicative for the unsigned tensor product because the image of
`k[T, T⁻¹]` is central. -/
noncomputable def splitting (h : IsLaurentUnit 𝓔 t) :
    LaurentPolynomial k ⊗[k] chargeZero 𝓔 →ₐ[k] E :=
  Algebra.TensorProduct.lift (laurent t) (chargeZero 𝓔).val fun f x => h.commute_laurent f x

/-- `f ⊗ h ↦ f(t) h`. -/
theorem splitting_tmul (h : IsLaurentUnit 𝓔 t) (f : LaurentPolynomial k) (x : chargeZero 𝓔) :
    h.splitting t (f ⊗ₜ x) = laurent t f * x := rfl

/-- `a T ^ n ⊗ h ↦ a t ^ n h`. -/
theorem splitting_C_mul_T_tmul (h : IsLaurentUnit 𝓔 t) (n : ℤ) (a : k) (x : chargeZero 𝓔) :
    h.splitting t ((C a * T n : LaurentPolynomial k) ⊗ₜ x) = a • (((t ^ n : Eˣ) : E) * x) := by
  rw [splitting_tmul, laurent_C_mul_T, smul_mul_assoc]

/-! ### Bijectivity -/

section Decomposition

variable [DirectSum.Decomposition 𝓔]

/-- The inverse `t⁻¹` (the oppositely oriented dotted sphere, F l.≈3920-3921) has charge `-1`:
the charge-`(-1)` component `u` of `t⁻¹` satisfies `t u = 1`, since `t (t⁻¹)_j` is the
charge-`(1 + j)` component of `t t⁻¹ = 1`. -/
theorem inv_mem (h : IsLaurentUnit 𝓔 t) : ((t⁻¹ : Eˣ) : E) ∈ 𝓔 (-1) := by
  let : GradedRing 𝓔 := {}
  have h0 : (t : E) * (decompose 𝓔 ((t⁻¹ : Eˣ) : E) (-1) : E) = 1 := by
    rw [← DirectSum.coe_decompose_mul_add_of_left_mem 𝓔 h.mem_one, add_neg_cancel,
      Units.mul_inv, DirectSum.decompose_of_mem_same 𝓔 SetLike.GradedOne.one_mem]
  have hu : (decompose 𝓔 ((t⁻¹ : Eˣ) : E) (-1) : E) = ((t⁻¹ : Eˣ) : E) :=
    (Units.inv_mul_cancel_left t _).symm.trans (by rw [h0, mul_one])
  exact hu ▸ Submodule.coe_mem _

/-- The integral powers of `t` are homogeneous: `t ^ n` has charge `n`. -/
theorem zpow_mem (h : IsLaurentUnit 𝓔 t) (n : ℤ) : ((t ^ n : Eˣ) : E) ∈ 𝓔 n := by
  induction n using Int.induction_on with
  | zero => simpa using SetLike.GradedOne.one_mem (A := 𝓔)
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul]
    exact SetLike.GradedMul.mul_mem ih h.mem_one
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, sub_eq_add_neg]
    exact SetLike.GradedMul.mul_mem ih h.inv_mem

/-- Multiplication by `t ^ (-b)` maps the charge-`b` part `E_b` to `H = E₀` (it identifies
`E_b` with `H`, F l.≈3921). -/
noncomputable def shift (h : IsLaurentUnit 𝓔 t) (b : ℤ) : 𝓔 b →ₗ[k] chargeZero 𝓔 :=
  LinearMap.codRestrict (Subalgebra.toSubmodule (chargeZero 𝓔))
    (LinearMap.mulLeft k ((t ^ (-b) : Eˣ) : E) ∘ₗ (𝓔 b).subtype) fun x =>
      mem_chargeZero.2 (by simpa using SetLike.GradedMul.mul_mem (h.zpow_mem (-b)) x.property)

/-- `shift b x = t ^ (-b) x`. -/
theorem coe_shift (h : IsLaurentUnit 𝓔 t) (b : ℤ) (x : 𝓔 b) :
    (h.shift b x : E) = ((t ^ (-b) : Eˣ) : E) * x := rfl

variable (t) in
/-- The inverse of `splitting`: `x ↦ Σ_b T ^ b ⊗ t ^ (-b) x_b`, where `x_b` is the charge-`b`
component of `x`. -/
noncomputable def splittingInv (h : IsLaurentUnit 𝓔 t) :
    E →ₗ[k] LaurentPolynomial k ⊗[k] chargeZero 𝓔 :=
  DirectSum.toModule k ℤ _ (fun b => TensorProduct.mk k _ _ (T b) ∘ₗ h.shift b) ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝓔).toLinearMap

/-- On `E_b` the inverse map is `x ↦ T ^ b ⊗ t ^ (-b) x`. -/
theorem splittingInv_of_mem (h : IsLaurentUnit 𝓔 t) {b : ℤ} {x : E} (hx : x ∈ 𝓔 b) :
    h.splittingInv t x = T b ⊗ₜ h.shift b ⟨x, hx⟩ := by
  simp [splittingInv, DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem 𝓔 hx,
    ← DirectSum.lof_eq_of k]

/-- `splittingInv` is a left inverse of `splitting` (injectivity). -/
theorem splittingInv_splitting (h : IsLaurentUnit 𝓔 t)
    (y : LaurentPolynomial k ⊗[k] chargeZero 𝓔) : h.splittingInv t (h.splitting t y) = y := by
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => simp [hy, hz]
  | tmul f x =>
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp [TensorProduct.add_tmul, hp, hq]
    | C_mul_T n a =>
      have hmem : a • (((t ^ n : Eˣ) : E) * x) ∈ 𝓔 n := by
        simpa using Submodule.smul_mem _ a (SetLike.GradedMul.mul_mem (h.zpow_mem n) x.property)
      have hshift : h.shift n ⟨_, hmem⟩ = a • x := by
        ext
        rw [coe_shift, Subalgebra.coe_smul, mul_smul_comm, ← mul_assoc, ← Units.val_mul,
          ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_mul]
      rw [splitting_C_mul_T_tmul, h.splittingInv_of_mem hmem, hshift, TensorProduct.tmul_smul,
        C_mul_T_eq_smul, TensorProduct.smul_tmul']

/-- `splittingInv` is a right inverse of `splitting` (surjectivity: `E_b = t ^ b E₀`). -/
theorem splitting_splittingInv (h : IsLaurentUnit 𝓔 t) (x : E) :
    h.splitting t (h.splittingInv t x) = x := by
  induction x using DirectSum.Decomposition.inductionOn 𝓔 with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | homogeneous x =>
    rw [h.splittingInv_of_mem x.property, splitting_tmul, laurent_T, coe_shift, ← mul_assoc,
      ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_mul]

variable (t) in
/-- **Charge splitting, algebra part** (paper F, Lemma 6.5, F l.≈3888-3895 and ≈3921-3923):
`k[t, t⁻¹] ⊗ H ≃ E` as algebras, `T ^ b ⊗ h ↦ t ^ b h`. -/
noncomputable def splittingEquiv (h : IsLaurentUnit 𝓔 t) :
    LaurentPolynomial k ⊗[k] chargeZero 𝓔 ≃ₐ[k] E :=
  AlgEquiv.ofBijective (h.splitting t)
    ⟨Function.LeftInverse.injective h.splittingInv_splitting,
      Function.RightInverse.surjective h.splitting_splittingInv⟩

/-- `splittingEquiv` sends `T ^ b ⊗ h` to `t ^ b h`. -/
theorem splittingEquiv_tmul (h : IsLaurentUnit 𝓔 t) (b : ℤ) (x : chargeZero 𝓔) :
    h.splittingEquiv t (T b ⊗ₜ x) = ((t ^ b : Eˣ) : E) * x :=
  (h.splitting_tmul _ x).trans (by rw [laurent_T])

/-! ### Compatibility with the counit and the comultiplication -/

variable [Coalgebra k E]

omit [DirectSum.Decomposition 𝓔] [Coalgebra k E] in
/-- The splitting map on `(T ^ n ⊗ T ^ n) ⊗ w`, rearranged to `(T ^ n ⊗ w₁) ⊗ (T ^ n ⊗ w₂)`. -/
theorem map_splitting_tensorTensorTensorComm (h : IsLaurentUnit 𝓔 t) (n : ℤ)
    (w : chargeZero 𝓔 ⊗[k] chargeZero 𝓔) :
    TensorProduct.map (h.splitting t).toLinearMap (h.splitting t).toLinearMap
        (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm k k k k _ _ _ _
          ((T n ⊗ₜ[k] T n : LaurentPolynomial k ⊗[k] LaurentPolynomial k) ⊗ₜ[k] w)) =
      (((t ^ n : Eˣ) : E) ⊗ₜ[k] ((t ^ n : Eˣ) : E)) *
        TensorProduct.map (chargeZero 𝓔).val.toLinearMap (chargeZero 𝓔).val.toLinearMap w := by
  induction w using TensorProduct.inductionOn with
  | add y z hy hz =>
    simp only [TensorProduct.tmul_add, LinearEquiv.map_add, LinearMap.map_add, hy, hz, mul_add]
  | tmul x₁ x₂ =>
    simp [splitting_tmul, laurent_T, Algebra.TensorProduct.tmul_mul_tmul]

/-- The splitting map preserves counits, for the tensor product coalgebra structure on
`k[T, T⁻¹] ⊗ H`. -/
theorem counit_splitting (h : IsLaurentUnit 𝓔 t) (hΔ : ComulMemZero 𝓔)
    (ht : IsGroupLikeMul (k := k) t) :
    letI := chargeZeroCoalgebra 𝓔 hΔ
    ∀ y : LaurentPolynomial k ⊗[k] chargeZero 𝓔,
      counit (R := k) (h.splitting t y) = counit (R := k) y := by
  let := chargeZeroCoalgebra 𝓔 hΔ
  intro y
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
  | tmul f x =>
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [TensorProduct.add_tmul, map_add, map_add, map_add, hp, hq]
    | C_mul_T n a =>
      rw [C_mul_T_eq_smul, ← TensorProduct.smul_tmul', map_smul, map_smul, map_smul,
        splitting_tmul, laurent_T, ht.counit_zpow_mul, TensorProduct.counit_tmul, counit_T]
      simp only [smul_eq_mul, mul_one]
      rfl

/-- The splitting map preserves comultiplications, for the tensor product coalgebra structure on
`k[T, T⁻¹] ⊗ H`: `Δ(t ^ b h) = Σ t ^ b h₁ ⊗ t ^ b h₂`. -/
theorem comul_splitting (h : IsLaurentUnit 𝓔 t) (hΔ : ComulMemZero 𝓔)
    (ht : IsGroupLikeMul (k := k) t) :
    letI := chargeZeroCoalgebra 𝓔 hΔ
    ∀ y : LaurentPolynomial k ⊗[k] chargeZero 𝓔, comul (R := k) (h.splitting t y) =
      TensorProduct.map (h.splitting t).toLinearMap (h.splitting t).toLinearMap
        (comul (R := k) y) := by
  let := chargeZeroCoalgebra 𝓔 hΔ
  intro y
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz, map_add]
  | tmul f x =>
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [TensorProduct.add_tmul, map_add, map_add, map_add, hp, hq, map_add]
    | C_mul_T n a =>
      rw [C_mul_T_eq_smul, ← TensorProduct.smul_tmul', map_smul, map_smul, map_smul, map_smul,
        splitting_tmul, laurent_T, ht.comul_zpow_mul, TensorProduct.comul_tmul, comul_T,
        ← map_val_chargeZeroComul hΔ x, map_splitting_tensorTensorTensorComm]
      rfl

variable (t) in
/-- **Charge splitting, coalgebra part** (paper F, Lemma 6.5, F l.≈3888-3895 and ≈3917-3923):
the algebra isomorphism `splittingEquiv` is an isomorphism of coalgebras
`k[t, t⁻¹] ⊗ H ≃ E`, where `k[T, T⁻¹]` carries the group-algebra coalgebra structure
(`Δ T ^ b = T ^ b ⊗ T ^ b`), `H` the restricted one, and `k[T, T⁻¹] ⊗ H` the tensor product
coalgebra structure. -/
noncomputable def splittingCoalgEquiv (h : IsLaurentUnit 𝓔 t) (hΔ : ComulMemZero 𝓔)
    (ht : IsGroupLikeMul (k := k) t) :
    letI := chargeZeroCoalgebra 𝓔 hΔ
    LaurentPolynomial k ⊗[k] chargeZero 𝓔 ≃ₗc[k] E :=
  letI := chargeZeroCoalgebra 𝓔 hΔ
  { (h.splittingEquiv t).toLinearEquiv with
    counit_comp := LinearMap.ext (h.counit_splitting hΔ ht)
    map_comp_comul := LinearMap.ext fun y => (h.comul_splitting hΔ ht y).symm }

/-- `splittingCoalgEquiv` is the map `splittingEquiv`. -/
theorem coe_splittingCoalgEquiv (h : IsLaurentUnit 𝓔 t) (hΔ : ComulMemZero 𝓔)
    (ht : IsGroupLikeMul (k := k) t) :
    letI := chargeZeroCoalgebra 𝓔 hΔ
    ⇑(h.splittingCoalgEquiv t hΔ ht) = h.splittingEquiv t := rfl

end Decomposition

end IsLaurentUnit

/-! ### The bialgebra version -/

section Bialgebra

variable {k E : Type*} [CommRing k] [Ring E] [Bialgebra k E] (𝓔 : ℤ → Submodule k E)
  [SetLike.GradedMonoid 𝓔] [DirectSum.Decomposition 𝓔]

omit [DirectSum.Decomposition 𝓔] in
/-- The inclusion `H ⊗ H → E ⊗ E` is multiplicative. -/
theorem map_val_mul (a b : chargeZero 𝓔 ⊗[k] chargeZero 𝓔) :
    TensorProduct.map (chargeZero 𝓔).val.toLinearMap (chargeZero 𝓔).val.toLinearMap (a * b) =
      TensorProduct.map (chargeZero 𝓔).val.toLinearMap (chargeZero 𝓔).val.toLinearMap a *
        TensorProduct.map (chargeZero 𝓔).val.toLinearMap (chargeZero 𝓔).val.toLinearMap b :=
  map_mul (Algebra.TensorProduct.map (chargeZero 𝓔).val (chargeZero 𝓔).val) a b

omit [DirectSum.Decomposition 𝓔] in
/-- The inclusion `H ⊗ H → E ⊗ E` preserves `1`. -/
theorem map_val_one :
    TensorProduct.map (chargeZero 𝓔).val.toLinearMap (chargeZero 𝓔).val.toLinearMap 1 = 1 :=
  map_one (Algebra.TensorProduct.map (chargeZero 𝓔).val (chargeZero 𝓔).val)

/-- The bialgebra structure on `H = E₀`: the subalgebra `E₀` with the restricted coalgebra
structure `chargeZeroCoalgebra` (F l.≈3922). -/
noncomputable abbrev chargeZeroBialgebra (hΔ : ComulMemZero 𝓔) : Bialgebra k (chargeZero 𝓔) :=
  letI := chargeZeroCoalgebra 𝓔 hΔ
  Bialgebra.mk' k (chargeZero 𝓔) (Bialgebra.counit_one (R := k) (A := E))
    (fun {a b} => Bialgebra.counit_mul (R := k) (a : E) (b : E))
    (map_val_injective 𝓔 <| (map_val_chargeZeroComul hΔ 1).trans <|
      (Bialgebra.comul_one (R := k) (A := E)).trans (map_val_one 𝓔).symm)
    (fun {a b} => map_val_injective 𝓔 <| (map_val_chargeZeroComul hΔ (a * b)).trans <|
      (Bialgebra.comul_mul (R := k) (a : E) b).trans <| by
        rw [map_val_mul]
        exact congr_arg₂ (· * ·) (map_val_chargeZeroComul hΔ a).symm
          (map_val_chargeZeroComul hΔ b).symm)

namespace IsLaurentUnit

variable {𝓔} {t : Eˣ}

variable (t) in
/-- **Charge splitting as bialgebras** (paper F, Lemma 6.5, F l.≈3888-3895 and ≈3914-3923),
for a Mathlib `Bialgebra` `E` (comultiplication multiplicative for the unsigned product on
`E ⊗ E`) and a group-like unit `t`: `k[t, t⁻¹] ⊗ H ≃ E` as bialgebras,
`T ^ b ⊗ h ↦ t ^ b h`. -/
noncomputable def splittingBialgEquiv (h : IsLaurentUnit 𝓔 t) (hΔ : ComulMemZero 𝓔)
    (ht : IsGroupLikeElem k (t : E)) :
    letI := chargeZeroBialgebra 𝓔 hΔ
    LaurentPolynomial k ⊗[k] chargeZero 𝓔 ≃ₐc[k] E :=
  letI := chargeZeroBialgebra 𝓔 hΔ
  BialgEquiv.ofAlgEquiv (h.splittingEquiv t)
    (AlgHom.ext fun y => h.counit_splitting hΔ ht.isGroupLikeMul y)
    (AlgHom.ext fun y => (h.comul_splitting hΔ ht.isGroupLikeMul y).symm)

/-- `splittingBialgEquiv` is the map `splittingEquiv`. -/
theorem coe_splittingBialgEquiv (h : IsLaurentUnit 𝓔 t) (hΔ : ComulMemZero 𝓔)
    (ht : IsGroupLikeElem k (t : E)) :
    letI := chargeZeroBialgebra 𝓔 hΔ
    ⇑(h.splittingBialgEquiv t hΔ ht) = h.splittingEquiv t := rfl

end IsLaurentUnit

end Bialgebra

end ExoticS4.ChargeSplitting
