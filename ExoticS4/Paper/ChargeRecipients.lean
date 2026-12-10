/-
Paper X, Section 5: the charge grading and its torsion for several recipients.
-/
module

public import ExoticS4.Paper.GammaTorsion
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import Mathlib.LinearAlgebra.PiTensorProduct.DirectSum
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Several recipients: the charge grading of a tensor product (X l.3085-3097)

After Proposition 5.4, paper X treats a disjoint collection of `m` recipient pieces (X
l.3085-3097). The constructions for the single recipients are tensored over the common base. If
the `j`-th recipient carries the charge grading by `Γ_j`, the tensor product is graded by
`⨁_j Γ_j`, because each single-copy grading is a direct sum and the tensor product commutes with
direct sums in each variable; the zero-degree idempotent is the tensor of the individual zero
projections (X l.3089-3093). By Proposition 5.2 the torsion subgroup then has order `32^m` (X
l.3096-3097).

This file formalizes the algebra behind these statements.

* `TensorProduct.directSum` identifies `(⨁ i, M₁ i) ⊗ (⨁ j, M₂ j)` with
  `⨁ (i, j), M₁ i ⊗ M₂ j`, graded by `ι₁ × ι₂`. `component_comp_directSum` reads its
  component of degree `(i, j)` as the tensor of the two components, and
  `directSum_comp_map_proj` shows that the tensor of the projections onto degrees `i` and `j`
  is the projection onto degree `(i, j)`. At `(i, j) = 0` this is the statement on the
  zero-degree idempotent.
* For a finite family, `PiTensorProduct.ofDirectSumEquiv` identifies `⨂_j ⨁_γ M j γ` with
  `⨁_(p : Π j, Γ_j) ⨂_j M j (p j)`; the index group `Π j, Γ_j` is `⨁_j Γ_j` for finitely many
  `j`. `component_comp_ofDirectSumEquiv` and `ofDirectSumEquiv_comp_map_proj` are the
  corresponding statements on components and projections.
* `torsionPiEquiv`: the torsion subgroup of a finite product of abelian groups is the product of
  the torsion subgroups, so `card_torsion_pi` gives its order as the product of the orders.
  `card_torsion_pow` specializes to `m` copies of a group whose torsion has order `32`, as
  Proposition 5.2 states for one recipient, and `torsionPowEquiv` to torsion `(ℤ/2)^5`.

**Scope.** The gradings here are external direct sums of modules over a commutative semiring;
the paper uses derived tensor products of graded complexes, where the same argument applies
degreewise. The identification of the actual single-recipient constructions with such direct
sums, the derived base change at a collision and the specialization at `r = 0` (X l.3093-3096)
are not formalized. Proposition 5.2 itself is in `ExoticS4.Paper.ChargeTorsion` (match part)
and `ExoticS4.Paper.PageChargeTorsion` (page part); the cardinality statement below takes the
order `32` of the single-recipient torsion as a hypothesis.
-/

@[expose] public section

namespace ExoticS4.ChargeRecipients

open DirectSum TensorProduct

section Proj

variable (R : Type*) [Semiring R] {ι : Type*} [DecidableEq ι] (M : ι → Type*)
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- The projection of a direct sum onto its summand of degree `i`, as an endomorphism of the
direct sum. At `i = 0` this is the zero-degree idempotent of X l.3092. -/
def proj (i : ι) : (⨁ i, M i) →ₗ[R] ⨁ i, M i :=
  lof R ι M i ∘ₗ component R ι M i

@[simp]
theorem proj_apply (i : ι) (x : ⨁ i, M i) : proj R M i x = lof R ι M i (x i) := rfl

theorem proj_proj (i : ι) (x : ⨁ i, M i) : proj R M i (proj R M i x) = proj R M i x := by
  simp [DirectSum.lof_apply]

end Proj

section TwoFactors

variable (R : Type*) [CommSemiring R] {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
  (M₁ : ι₁ → Type*) (M₂ : ι₂ → Type*) [∀ i, AddCommMonoid (M₁ i)] [∀ i, Module R (M₁ i)]
  [∀ i, AddCommMonoid (M₂ i)] [∀ i, Module R (M₂ i)]

/-- The component of degree `(i₁, i₂)` of a tensor product of two graded modules is the tensor
product of the components of degrees `i₁` and `i₂` (X l.3089-3091). -/
theorem component_comp_directSum (i : ι₁ × ι₂) :
    component R (ι₁ × ι₂) (fun i => M₁ i.1 ⊗[R] M₂ i.2) i ∘ₗ
        (TensorProduct.directSum R R M₁ M₂).toLinearMap =
      TensorProduct.map (component R ι₁ M₁ i.1) (component R ι₂ M₂ i.2) := by
  obtain ⟨i₁, i₂⟩ := i
  ext j₁ x₁ j₂ x₂
  by_cases h₁ : j₁ = i₁
  · subst h₁
    by_cases h₂ : j₂ = i₂
    · subst h₂
      simp
    · have h : ((j₁, j₂) : ι₁ × ι₂) ≠ (j₁, i₂) := by simpa using h₂
      simp [component.of, h, h₂]
  · have h : ((j₁, j₂) : ι₁ × ι₂) ≠ (i₁, i₂) := fun h => h₁ (congrArg Prod.fst h)
    simp [component.of, h, h₁]

/-- `TensorProduct.directSum` sends tensors of homogeneous elements of degrees `i₁` and `i₂` to
the summand of degree `(i₁, i₂)`. -/
theorem directSum_comp_map_lof (i₁ : ι₁) (i₂ : ι₂) :
    (TensorProduct.directSum R R M₁ M₂).toLinearMap ∘ₗ
        TensorProduct.map (lof R ι₁ M₁ i₁) (lof R ι₂ M₂ i₂) =
      lof R (ι₁ × ι₂) (fun i => M₁ i.1 ⊗[R] M₂ i.2) (i₁, i₂) := by
  ext x₁ x₂
  simp

/-- The tensor product of the projections onto degrees `i.1` and `i.2` is the projection onto
degree `i` of the tensor product. At `i = 0` this says that the zero-degree idempotent of the
tensor product is the tensor of the individual zero projections (X l.3092). -/
theorem directSum_comp_map_proj (i : ι₁ × ι₂) :
    (TensorProduct.directSum R R M₁ M₂).toLinearMap ∘ₗ
        TensorProduct.map (proj R M₁ i.1) (proj R M₂ i.2) =
      proj R (fun i : ι₁ × ι₂ => M₁ i.1 ⊗[R] M₂ i.2) i ∘ₗ
        (TensorProduct.directSum R R M₁ M₂).toLinearMap := by
  rw [proj, proj, proj, TensorProduct.map_comp, ← LinearMap.comp_assoc,
    directSum_comp_map_lof, LinearMap.comp_assoc, component_comp_directSum]

end TwoFactors

section Family

variable (R : Type*) [CommSemiring R] {ι : Type*} {Γ : ι → Type*} (M : ∀ j, Γ j → Type*)
  [∀ j γ, AddCommMonoid (M j γ)] [∀ j γ, Module R (M j γ)]

/-- For finitely many graded modules `⨁_γ M j γ`, the component of degree `p ∈ Π j, Γ j` of
their tensor product is the tensor product of the components of degrees `p j`
(X l.3089-3091). -/
theorem component_comp_ofDirectSumEquiv [Finite ι] (p : ∀ j, Γ j) :
    component R (∀ j, Γ j) (fun p => ⨂[R] j, M j (p j)) p ∘ₗ
        (PiTensorProduct.ofDirectSumEquiv (R := R) (M := M)).toLinearMap =
      PiTensorProduct.map (fun j => component R (Γ j) (M j) (p j)) := by
  ext x
  simp [← apply_eq_component, PiTensorProduct.ofDirectSumEquiv_tprod_apply]

/-- For finitely many graded modules, the tensor product of the projections onto the degrees
`p j` is the projection onto degree `p` of their tensor product. At `p = 0` the zero-degree
idempotent is the tensor of the individual zero projections (X l.3092). -/
theorem ofDirectSumEquiv_comp_map_proj [Fintype ι] [∀ j, DecidableEq (Γ j)] (p : ∀ j, Γ j) :
    (PiTensorProduct.ofDirectSumEquiv (R := R) (M := M)).toLinearMap ∘ₗ
        PiTensorProduct.map (fun j => proj R (M j) (p j)) =
      proj R (fun p : ∀ j, Γ j => ⨂[R] j, M j (p j)) p ∘ₗ
        (PiTensorProduct.ofDirectSumEquiv (R := R) (M := M)).toLinearMap := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp [PiTensorProduct.ofDirectSumEquiv_tprod_apply]

end Family

section Torsion

variable {ι : Type*} {G : ι → Type*} [∀ j, AddCommGroup (G j)]

/-- An element of a finite product of abelian groups is torsion exactly when each coordinate
is. -/
theorem mem_torsion_pi_iff [Finite ι] {x : ∀ j, G j} :
    x ∈ AddCommGroup.torsion (∀ j, G j) ↔ ∀ j, x j ∈ AddCommGroup.torsion (G j) :=
  ⟨fun h j => h.apply j, IsOfFinAddOrder.pi⟩

/-- The torsion subgroup of a finite product of abelian groups is the product of the torsion
subgroups. -/
def torsionPiEquiv [Finite ι] :
    AddCommGroup.torsion (∀ j, G j) ≃+ ∀ j, AddCommGroup.torsion (G j) where
  toFun x j := ⟨x.val j, mem_torsion_pi_iff.1 x.property j⟩
  invFun y := ⟨fun j => (y j).val, mem_torsion_pi_iff.2 fun j => (y j).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem torsionPiEquiv_apply_coe [Finite ι] (x : AddCommGroup.torsion (∀ j, G j)) (j : ι) :
    (torsionPiEquiv x j : G j) = (x : ∀ j, G j) j := rfl

/-- The order of the torsion subgroup of a finite product is the product of the orders of the
torsion subgroups. -/
theorem card_torsion_pi [Fintype ι] :
    Nat.card (AddCommGroup.torsion (∀ j, G j)) = ∏ j, Nat.card (AddCommGroup.torsion (G j)) := by
  rw [Nat.card_congr torsionPiEquiv.toEquiv, Nat.card_pi]

/-- If the torsion subgroup of a single charge group has order `32` (Proposition 5.2), then
for `m` recipients the torsion subgroup of `Γ^m` has order `32 ^ m` (X l.3096-3097). -/
theorem card_torsion_pow {Γ : Type*} [AddCommGroup Γ] (m : ℕ)
    (h : Nat.card (AddCommGroup.torsion Γ) = 32) :
    Nat.card (AddCommGroup.torsion (Fin m → Γ)) = 32 ^ m := by
  simp [card_torsion_pi, h]

/-- If the torsion subgroup of a single charge group is `(ℤ/2)^5` (Proposition 5.2), then for
`m` recipients the torsion subgroup of `Γ^m` is `((ℤ/2)^5)^m` (X l.3096-3097). -/
def torsionPowEquiv {Γ : Type*} [AddCommGroup Γ] (m : ℕ)
    (e : AddCommGroup.torsion Γ ≃+ (Fin 5 → ZMod 2)) :
    AddCommGroup.torsion (Fin m → Γ) ≃+ (Fin m → Fin 5 → ZMod 2) :=
  torsionPiEquiv.trans (AddEquiv.piCongrRight fun _ => e)

end Torsion

section GammaPow

open ExoticS4.GammaTorsion ExoticS4.PageCharge

variable {ι₁ P₁ E₁ ι₂ P₂ E₂ ι₃ P₃ E₃ : Type*}
variable [Finite E₁] [Nonempty E₁] [Finite E₂] [Nonempty E₂] [Finite E₃] [Nonempty E₃]
variable [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]

/-- The `m` copies of the one-color charge group `Γ` used for several recipients (X l.3085-3097),
for a fixed triple of connected pages. -/
abbrev GammaPow (m : ℕ) (G₁ : Page ι₁ P₁ E₁) (G₂ : Page ι₂ P₂ E₂)
    (G₃ : Page ι₃ P₃ E₃) : Type _ := Fin m → Gamma G₁ G₂ G₃

/-- Proposition 5.2 for `m` recipients (X l.3085-3097): the torsion of the `m`-fold grading
group is `(ℤ/2)^(5m)`. -/
noncomputable def gammaPowTorsionEquiv {ι₁ P₁ E₁ ι₂ P₂ E₂ ι₃ P₃ E₃ : Type*}
    [Finite E₁] [Nonempty E₁] [Finite E₂] [Nonempty E₂] [Finite E₃] [Nonempty E₃]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    (m : ℕ) (G₁ : Page ι₁ P₁ E₁) (G₂ : Page ι₂ P₂ E₂)
    (G₃ : Page ι₃ P₃ E₃) :
    AddCommGroup.torsion (GammaPow m G₁ G₂ G₃) ≃+ (Fin m → Fin 5 → ZMod 2) :=
  torsionPowEquiv m (gammaTorsionEquivPi G₁ G₂ G₃)

/-- Proposition 5.2 for `m` recipients, as a cardinality (X l.3096-3097):
the torsion subgroup of the `m`-fold grading group has order `2 ^ (5 * m)`. -/
theorem card_torsion_gamma_pow {ι₁ P₁ E₁ ι₂ P₂ E₂ ι₃ P₃ E₃ : Type*}
    [Finite E₁] [Nonempty E₁] [Finite E₂] [Nonempty E₂] [Finite E₃] [Nonempty E₃]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    (m : ℕ) (G₁ : Page ι₁ P₁ E₁) (G₂ : Page ι₂ P₂ E₂)
    (G₃ : Page ι₃ P₃ E₃) :
    Nat.card (AddCommGroup.torsion (GammaPow m G₁ G₂ G₃)) = 2 ^ (5 * m) := by
  have h := card_torsion_pow (Γ := Gamma G₁ G₂ G₃) m (card_torsion_gamma G₁ G₂ G₃)
  rw [h, show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul]

/-- Every element of the torsion subgroup of the `m`-fold grading group is killed by `2`
(X l.3096-3097). -/
theorem two_nsmul_torsion_gamma_pow {ι₁ P₁ E₁ ι₂ P₂ E₂ ι₃ P₃ E₃ : Type*}
    [Finite E₁] [Nonempty E₁] [Finite E₂] [Nonempty E₂] [Finite E₃] [Nonempty E₃]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    (m : ℕ) (G₁ : Page ι₁ P₁ E₁) (G₂ : Page ι₂ P₂ E₂)
    (G₃ : Page ι₃ P₃ E₃)
    (x : AddCommGroup.torsion (GammaPow m G₁ G₂ G₃)) : 2 • x = 0 := by
  ext : 1
  funext j
  have h := two_nsmul_torsion_gamma G₁ G₂ G₃ ⟨x.val j, (mem_torsion_pi_iff.1 x.property j)⟩
  exact congrArg Subtype.val h

variable (m : ℕ) (G₁ : Page ι₁ P₁ E₁) (G₂ : Page ι₂ P₂ E₂) (G₃ : Page ι₃ P₃ E₃)

/-- The direct sum of the charge groups of `m` recipients is additively equivalent to the
group of functions from `Fin m` to the single-recipient charge group (X l.3085-3097). -/
noncomputable def gammaPowDirectSumEquiv :
    (⨁ _ : Fin m, Gamma G₁ G₂ G₃) ≃+ GammaPow m G₁ G₂ G₃ :=
  DirectSum.addEquivProd _

/-- The torsion subgroup of the direct sum of the `m` recipient charge groups has order
`2 ^ (5 * m)` (X l.3085-3097). -/
theorem card_torsion_directSum_gammaPow :
    Nat.card (AddCommGroup.torsion (⨁ _ : Fin m, Gamma G₁ G₂ G₃)) = 2 ^ (5 * m) := by
  let e := gammaPowDirectSumEquiv m G₁ G₂ G₃
  exact (Nat.card_congr (e.toEquiv.subtypeEquiv fun x =>
    (e.injective.isOfFinAddOrder_iff (f := e.toAddMonoidHom) (x := x)).symm)).trans
    (card_torsion_gamma_pow m G₁ G₂ G₃)

end GammaPow

end ExoticS4.ChargeRecipients
