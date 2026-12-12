/-
Paper X, Corollary 15.1 and Theorem 15.2(2): integral sign indicators and flat base change of
constants for the kernel of the horizontal derivative.
-/
module

public import ExoticS4.Lib.Algebra.SignIdempotents

/-!
# Integral sign indicators and base change of a kernel (X l.≈8487-8488, ≈8518-8522, ≈8552)

The proof of Corollary 15.1 of paper X ends with "Thus `(1 ± v)/2` have integral
representatives, and their external products represent all sign indicators in the finite
tensor" (X l.≈8487-8488). Theorem 15.2(2) identifies the kernel of `∂` on the bidegree-`(0, 0)`
part with `k^Ω` and states that "the maps and coordinates are defined over `k` and are
Galois-equivariant after algebraic extension of the constants" (X l.≈8518-8522); the proof cites
"flat base change of constants" (X l.≈8552). This file proves the commutative algebra behind
these sentences.

**Results.**
* `ProfileAlgebra.baseChange`: for an algebra map `V → K`, the `V`-algebra map
  `ProfileAlgebra V σ →ₐ[V] ProfileAlgebra K σ`, `v_s ↦ v_s`. It sends every sign idempotent
  `e_ω = ∏_s (1 + ω_s v_s)/2` over `V` to the sign idempotent `e_ω` over `K`
  (`ProfileAlgebra.baseChange_signIdempotent`): if `2` is invertible in `V`, every sign indicator
  has an integral representative. Applied to `V → k` it also gives the reduction of the
  representatives.
* `kerBaseChangeEquiv`: for a field `k`, a `k`-algebra `L` and `∂ : M →ₗ[k] N`, the isomorphism
  `L ⊗[k] ker ∂ ≃ₗ[L] ker (∂.baseChange L)`, a specialization of Mathlib's
  `LinearMap.tensorKerEquiv` (flatness of `L` over the field `k`); `LinearMap.ker_baseChange`
  states `ker (∂.baseChange L) = (ker ∂).baseChange L`.
* `kerBaseChangeBasis`: a `k`-basis `b` of `ker ∂` base-changes to the `L`-basis `1 ⊗ b_i` of
  `ker (∂.baseChange L)` (`coe_kerBaseChangeBasis`).
* `galoisAction`: for `g : L ≃ₐ[k] L`, the map `g ⊗ id` on `L ⊗[k] M` preserves
  `ker (∂.baseChange L)` (`rTensor_mem_ker_baseChange`) and restricts to a `g`-semilinear map of
  the kernel. In the coordinates of `kerBaseChangeBasis` it acts by `g`
  (`kerBaseChangeBasis_repr_galoisAction`).

**Scope.** Only the algebra is formalized; the identification of the kernel of `∂` on the
bidegree-`(0, 0)` part of `W^fin` with the profile algebra is not treated here.
-/

@[expose] public noncomputable section

namespace ExoticS4.ProfileBaseChange

open ExoticS4.SignIdempotents ExoticS4.SignIdempotents.ProfileAlgebra TensorProduct

/-! ### Integral sign indicators -/

namespace ProfileAlgebra

variable (V K : Type*) [CommRing V] [CommRing K] [Algebra V K] {σ : Type*}

/-- The change of coefficients `ProfileAlgebra V σ →ₐ[V] ProfileAlgebra K σ`, `v_s ↦ v_s`, along
an algebra map `V → K`. -/
def baseChange : ProfileAlgebra V σ →ₐ[V] ProfileAlgebra K σ :=
  lift (fun s => v s) fun s => v_sq s

@[simp]
theorem baseChange_v (s : σ) : baseChange V K (v (k := V) s) = v s :=
  lift_v _ _ s

/-- The change of coefficients sends the sign idempotent `e_ω` over `V` to the sign idempotent
`e_ω` over `K`: the sign indicators `∏_s (1 ± v_s)/2` have integral representatives
(X l.≈8487-8488). -/
theorem baseChange_signIdempotent [Fintype σ] [Invertible (2 : V)] [Invertible (2 : K)]
    (ω : σ → ℤˣ) :
    baseChange V K (signIdempotent (k := V) ω) = signIdempotent (k := K) ω := by
  have h2 : algebraMap V K ⅟(2 : V) = ⅟(2 : K) :=
    (invOf_eq_right_inv (by rw [← map_ofNat (algebraMap V K) 2, ← map_mul, mul_invOf_self,
      map_one])).symm
  simp only [signIdempotent, map_prod, map_smul, map_add, map_one, map_zsmul, baseChange_v]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [← algebraMap_smul K, h2]

end ProfileAlgebra

/-! ### Base change of a kernel -/

section Kernel

variable {k : Type*} [Field k] (L : Type*) [CommRing L] [Algebra k L]
  {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  (d : M →ₗ[k] N)

/-- Flat base change of constants for a kernel (X l.≈8552): the canonical isomorphism
`L ⊗[k] ker d ≃ₗ[L] ker (d.baseChange L)`, `a ⊗ m ↦ a ⊗ m`. This is Mathlib's
`LinearMap.tensorKerEquiv`, using that `L` is flat over the field `k`. -/
def kerBaseChangeEquiv : L ⊗[k] LinearMap.ker d ≃ₗ[L] LinearMap.ker (d.baseChange L) :=
  LinearMap.tensorKerEquiv L L d

@[simp]
theorem coe_kerBaseChangeEquiv_tmul (a : L) (m : LinearMap.ker d) :
    (kerBaseChangeEquiv L d (a ⊗ₜ m) : L ⊗[k] M) = a ⊗ₜ (m : M) :=
  rfl

/-- A `k`-basis `b` of `ker d` base-changes to the `L`-basis `1 ⊗ b_i` of `ker (d.baseChange L)`
(X l.≈8552). -/
def kerBaseChangeBasis {ι : Type*} (b : Module.Basis ι k (LinearMap.ker d)) :
    Module.Basis ι L (LinearMap.ker (d.baseChange L)) :=
  (b.baseChange L).map (kerBaseChangeEquiv L d)

@[simp]
theorem coe_kerBaseChangeBasis {ι : Type*} (b : Module.Basis ι k (LinearMap.ker d)) (i : ι) :
    (kerBaseChangeBasis L d b i : L ⊗[k] M) = 1 ⊗ₜ (b i : M) := by
  rw [kerBaseChangeBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    coe_kerBaseChangeEquiv_tmul]

/-! ### Galois equivariance -/

variable {L}

theorem baseChange_rTensor (g : L ≃ₐ[k] L) (x : L ⊗[k] M) :
    d.baseChange L (g.toLinearMap.rTensor M x) = g.toLinearMap.rTensor N (d.baseChange L x) := by
  induction x with
  | tmul a m => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The map `g ⊗ id` preserves the kernel of `d.baseChange L` (X l.≈8521-8522). -/
theorem rTensor_mem_ker_baseChange (g : L ≃ₐ[k] L) {x : L ⊗[k] M}
    (hx : x ∈ LinearMap.ker (d.baseChange L)) :
    g.toLinearMap.rTensor M x ∈ LinearMap.ker (d.baseChange L) := by
  rw [LinearMap.mem_ker] at hx ⊢
  rw [baseChange_rTensor, hx, map_zero]

theorem rTensor_smul (g : L ≃ₐ[k] L) (c : L) (x : L ⊗[k] M) :
    g.toLinearMap.rTensor M (c • x) = g c • g.toLinearMap.rTensor M x := by
  induction x with
  | tmul a m => simp [smul_tmul']
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- The action of `g : L ≃ₐ[k] L` on `ker (d.baseChange L)` by `g ⊗ id`, a `g`-semilinear map
(X l.≈8521-8522). -/
def galoisAction (g : L ≃ₐ[k] L) :
    LinearMap.ker (d.baseChange L) →ₛₗ[(g : L →+* L)] LinearMap.ker (d.baseChange L) where
  toFun x := ⟨g.toLinearMap.rTensor M x, rTensor_mem_ker_baseChange d g x.property⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' c x := Subtype.ext (rTensor_smul g c (x : L ⊗[k] M))

@[simp]
theorem coe_galoisAction (g : L ≃ₐ[k] L) (x : LinearMap.ker (d.baseChange L)) :
    (galoisAction d g x : L ⊗[k] M) = g.toLinearMap.rTensor M x :=
  rfl

/-- The map `g ⊗ id` fixes the base-changed basis vectors `1 ⊗ b_i`. -/
theorem galoisAction_kerBaseChangeBasis (g : L ≃ₐ[k] L) {ι : Type*}
    (b : Module.Basis ι k (LinearMap.ker d)) (i : ι) :
    galoisAction d g (kerBaseChangeBasis L d b i) = kerBaseChangeBasis L d b i :=
  Subtype.ext (by simp)

/-- In the coordinates of a base-changed basis, `g ⊗ id` acts on `ker (d.baseChange L)` by `g`:
the coordinates are Galois-equivariant (X l.≈8521-8522). -/
theorem kerBaseChangeBasis_repr_galoisAction (g : L ≃ₐ[k] L) {ι : Type*}
    (b : Module.Basis ι k (LinearMap.ker d)) (x : LinearMap.ker (d.baseChange L)) (i : ι) :
    (kerBaseChangeBasis L d b).repr (galoisAction d g x) i =
      g ((kerBaseChangeBasis L d b).repr x i) := by
  classical
  let gs : L →ₛₗ[(g : L →+* L)] L :=
    { toFun := g, map_add' := map_add g, map_smul' := map_mul g }
  have h : (kerBaseChangeBasis L d b).coord i ∘ₛₗ galoisAction d g =
      gs ∘ₛₗ (kerBaseChangeBasis L d b).coord i := by
    refine (kerBaseChangeBasis L d b).ext fun j => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, galoisAction_kerBaseChangeBasis,
      Module.Basis.coord_apply, Module.Basis.repr_self]
    change _ = g _
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  exact LinearMap.congr_fun h x

end Kernel

end ExoticS4.ProfileBaseChange
