/-
Paper F, Corollary 7.2: independence of the subset tensors in the packing bound.
-/
module

public import Mathlib

/-!
# Independence of the subset tensors (F l.≈4374-4426)

Corollary F:7.2 (F l.≈4375) bounds the skein width counting function of a four-manifold `W`
with nonzero vacuum from below by packing disjoint copies of a manifold `B`. In the proof
(F l.≈4411-4423) the copies are joined to `∂W` by tubes, which exhibits `W` as a boundary
connected sum of the copies of `B` and a remaining piece. Excision across the resulting
three-balls with empty ends identifies the relevant skein module of `W` with a tensor product
over the field of the modules of the pieces. The vacuum `u` of the remaining piece is nonzero.
In copy `i` the vacuum `vᵢ` and the class `wᵢ` of the fixed surface are linearly independent.
For each subset `I` of the copies the tensor of `u`, the surface classes in the copies indexed
by `I` and the vacua in the others is represented by a union of surfaces of total area
`∑_{i ∈ I} Aᵢ`. The paper asserts that "all these tensors are independent". This file proves
that linear algebra and the resulting dimension count.

* `subsetTensor u v w I`: the tensor `u ⊗ ⨂ᵢ (if i ∈ I then wᵢ else vᵢ)` in
  `U ⊗[k] ⨂[k] i, V i`.
* `linearIndependent_subsetTensor`: over a field, if `u ≠ 0` and each pair `vᵢ, wᵢ` is linearly
  independent, then the `2 ^ r` subset tensors are linearly independent.
* `card_le_finrank_of_subsetTensor_mem`: if an injective linear map sends the subset tensors of
  a family `𝓘` of subsets into a finite-dimensional subspace `S`, then `#𝓘 ≤ dim S`.
* `card_filter_sum_le_finrank`: the packing bound
  `#{I : ∑_{i ∈ I} Aᵢ ≤ A} ≤ dim S` of Corollary F:7.2, with `S` the span of classes of width at
  most `⌊C' A⌋`, so that `dim S = D_W(⌊C' A⌋)`.
* `two_pow_card_le_finrank`: if all subset tensors land in `S`, then `2 ^ r ≤ dim S`, the count
  used for the growth bound (F l.≈4419-4422).

**Scope.** Not formalized here: the placement of the copies and the tubes, the excision
identification of the skein module of `W` with the tensor product (the injective map `f`
below), Theorem F:7.1, which puts each union of surfaces of area `a` into the span of classes of
width at most `⌊C' a⌋` (the membership hypothesis below), and the iteration of the embeddings
behind the limsup bound and the distinctness of connected-sum powers.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.SkeinWidth

open Module
open scoped TensorProduct

variable {k ι U : Type*} {V : ι → Type*} [Field k] [AddCommGroup U] [Module k U]
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

variable (k) in
/-- The subset tensor `u ⊗ ⨂ᵢ (if i ∈ I then wᵢ else vᵢ)`: the class `u` of the remaining piece
tensored with the surface class `wᵢ` in the copies indexed by `I` and the vacuum `vᵢ` in the
others (F l.≈4419). -/
def subsetTensor [DecidableEq ι] (u : U) (v w : ∀ i, V i) (I : Finset ι) :
    U ⊗[k] PiTensorProduct k V :=
  u ⊗ₜ[k] (⨂ₜ[k] i, if i ∈ I then w i else v i)

/-- **Independence of the subset tensors** (F l.≈4419-4420). Over a field, if `u ≠ 0` and for
each `i` the vectors `vᵢ, wᵢ` are linearly independent, then the `2 ^ r` tensors
`u ⊗ ⨂ᵢ (if i ∈ I then wᵢ else vᵢ)`, `I ⊆ ι`, are linearly independent. Extending each pair to a
basis, the products are distinct vectors of the product basis of `⨂ᵢ Vᵢ`, and tensoring with a
nonzero vector over a field preserves independence. -/
theorem linearIndependent_subsetTensor [Finite ι] [DecidableEq ι] {u : U} (hu : u ≠ 0)
    {v w : ∀ i, V i} (hvw : ∀ i, LinearIndependent k ![v i, w i]) :
    LinearIndependent k (subsetTensor k u v w) := by
  let b : ∀ i, Basis ((hvw i).linearIndepOn_id.extend (Set.subset_univ _)) k (V i) :=
    fun i ↦ Basis.extend (hvw i).linearIndepOn_id
  let p : Finset ι → ∀ i, (hvw i).linearIndepOn_id.extend (Set.subset_univ _) := fun I i ↦
    ⟨![v i, w i] (if i ∈ I then 1 else 0),
      (hvw i).linearIndepOn_id.subset_extend _ (Set.mem_range_self _)⟩
  have hp : Function.Injective p := by
    intro I J h
    ext i
    have : (if i ∈ I then (1 : Fin 2) else 0) = if i ∈ J then 1 else 0 :=
      (hvw i).injective (congrArg Subtype.val (congrFun h i))
    by_cases hI : i ∈ I <;> by_cases hJ : i ∈ J <;> simp [hI, hJ] at this ⊢
  have hT : LinearIndependent k fun I : Finset ι ↦ ⨂ₜ[k] i, if i ∈ I then w i else v i := by
    convert (Basis.piTensorProduct b).linearIndependent.comp p hp with I
    rw [Function.comp_apply, Basis.piTensorProduct_apply]
    congr 1
    ext i
    by_cases hI : i ∈ I <;> simp [b, p, hI, Basis.extend_apply_self]
  have hu' : LinearIndependent k fun _ : Unit ↦ u := linearIndependent_unique_iff.mpr hu
  exact (hu'.tmul_of_flat_left hT).comp (fun I ↦ ((), I)) fun I J h ↦ congrArg Prod.snd h

/-- **Dimension count from the subset tensors.** If an injective linear map `f` (in the paper:
the excision identification of the tensor product of the pieces with the skein module of `W`,
F l.≈4416-4418) sends the subset tensors of every `I ∈ 𝓘` into a finite-dimensional subspace
`S`, then `#𝓘 ≤ dim S`. -/
theorem card_le_finrank_of_subsetTensor_mem [Finite ι] [DecidableEq ι] {W : Type*}
    [AddCommGroup W] [Module k W] {u : U} (hu : u ≠ 0) {v w : ∀ i, V i}
    (hvw : ∀ i, LinearIndependent k ![v i, w i]) (f : U ⊗[k] PiTensorProduct k V →ₗ[k] W)
    (hf : Function.Injective f) (S : Submodule k W) [FiniteDimensional k S]
    (𝓘 : Finset (Finset ι)) (hS : ∀ I ∈ 𝓘, f (subsetTensor k u v w I) ∈ S) :
    𝓘.card ≤ Module.finrank k S := by
  have hli : LinearIndependent k fun I : 𝓘 ↦ (⟨f (subsetTensor k u v w I), hS I I.property⟩ : S) :=
    LinearIndependent.of_comp S.subtype
      (((linearIndependent_subsetTensor hu hvw).map' f (LinearMap.ker_eq_bot.mpr hf)).comp
        ((↑) : 𝓘 → Finset ι) Subtype.val_injective)
  simpa using hli.fintype_card_le_finrank

/-- **The packing bound of Corollary F:7.2** (F l.≈4374-4383, 4411-4420). Let `Aᵢ` be the area
of the surface in copy `i` and `a` an area bound. Suppose an injective linear map `f` (the
excision identification) sends the subset tensor of every `I` with `∑_{i ∈ I} Aᵢ ≤ a` into a
finite-dimensional subspace `S`; in the paper `S` is the span of the classes of width at most
`⌊C' a⌋`, which contains these tensors by Theorem F:7.1 because they are represented by unions
of surfaces of area `∑_{i ∈ I} Aᵢ`. Then `#{I : ∑_{i ∈ I} Aᵢ ≤ a} ≤ dim S`, i.e.
`D_W(⌊C' a⌋) ≥ #{I : ∑_{i ∈ I} Aᵢ ≤ a}`. -/
theorem card_filter_sum_le_finrank [Fintype ι] [DecidableEq ι] {W : Type*} [AddCommGroup W]
    [Module k W] {u : U} (hu : u ≠ 0) {v w : ∀ i, V i}
    (hvw : ∀ i, LinearIndependent k ![v i, w i]) (f : U ⊗[k] PiTensorProduct k V →ₗ[k] W)
    (hf : Function.Injective f) (S : Submodule k W) [FiniteDimensional k S] (A : ι → ℝ) (a : ℝ)
    (hS : ∀ I : Finset ι, ∑ i ∈ I, A i ≤ a → f (subsetTensor k u v w I) ∈ S) :
    (Finset.univ.filter fun I : Finset ι ↦ ∑ i ∈ I, A i ≤ a).card ≤ Module.finrank k S :=
  card_le_finrank_of_subsetTensor_mem hu hvw f hf S _ fun I hI ↦
    hS I (Finset.mem_filter.mp hI).2

/-- If all `2 ^ r` subset tensors land in the finite-dimensional subspace `S`, then
`2 ^ r ≤ dim S`: the count of all subsets once the area bound exceeds the total area
(F l.≈4419-4422). -/
theorem two_pow_card_le_finrank [Fintype ι] [DecidableEq ι] {W : Type*} [AddCommGroup W]
    [Module k W] {u : U} (hu : u ≠ 0) {v w : ∀ i, V i}
    (hvw : ∀ i, LinearIndependent k ![v i, w i]) (f : U ⊗[k] PiTensorProduct k V →ₗ[k] W)
    (hf : Function.Injective f) (S : Submodule k W) [FiniteDimensional k S]
    (hS : ∀ I : Finset ι, f (subsetTensor k u v w I) ∈ S) :
    2 ^ Fintype.card ι ≤ Module.finrank k S := by
  simpa using card_le_finrank_of_subsetTensor_mem hu hvw f hf S Finset.univ fun I _ ↦ hS I

end ExoticS4.SkeinWidth
