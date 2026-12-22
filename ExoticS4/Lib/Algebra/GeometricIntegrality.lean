module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.Algebra.Subalgebra.Directed
public import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.Flat.Basic
import TauCeti.FieldTheory.Separable.Regular
import TauCeti.RingTheory.TensorProduct.IsDomain

/-!
# Geometrically integral algebras

In the proof of Proposition 14.2 the scalar match ring is assembled from the ordinary charts of
the recipients: "the product of their smooth geometrically integral ordinary charts is
geometrically integral. In particular A is a domain. [...] Passing to the union and taking the
indicated ordinary localizations preserve the assertion" (X l.8320–8324). This file proves the
underlying commutative algebra.

A commutative algebra `A` over a field `k` is *geometrically integral* if `A ⊗[k] L` is a domain
for every field extension `L / k`. Mathlib has the notion for morphisms of schemes
(`AlgebraicGeometry.GeometricallyIntegral`) and the reduced analogue for algebras
(`Algebra.IsGeometricallyReduced`), but not this one.

* `Algebra.IsGeometricallyIntegral`: `A ⊗[k] L` is a domain for every field `L` over `k` (in the
  universe of `k`).
* `Algebra.IsGeometricallyIntegral.isDomain_tensorProduct`: if `A` is geometrically integral and
  `B` is a `k`-algebra that is a domain, then `A ⊗[k] B` is a domain. (`B` embeds in its
  fraction field `K`, `A ⊗[k] B → A ⊗[k] K` is injective since `A` is flat over `k`, and
  `A ⊗[k] K` is a domain; the field statement is reduced to one algebraic closure.)
* `Algebra.isGeometricallyIntegral_iff_isDomain_algebraicClosure`: it suffices to test one
  algebraic closure of `k`.
* `Algebra.IsGeometricallyIntegral.isDomain`: a geometrically integral algebra is a domain.
* `Algebra.IsGeometricallyIntegral.tensorProduct`: the tensor product of two geometrically
  integral algebras is geometrically integral, via `(A ⊗ B) ⊗ L ≅ A ⊗ (B ⊗ L)`.
* `Algebra.IsGeometricallyIntegral.of_injective`: a subalgebra of a geometrically integral
  algebra is geometrically integral.
* `Algebra.IsGeometricallyIntegral.of_isLocalization`: a localization `S⁻¹A` at a submonoid of
  nonzero divisors of a geometrically integral algebra is geometrically integral, via
  `S⁻¹A ⊗ L ≅ S⁻¹(A ⊗ L)`.
* `Algebra.IsGeometricallyIntegral.of_iSup_eq_top`: an algebra that is the union of a nonempty
  directed family of geometrically integral subalgebras is geometrically integral.
-/

@[expose] public section

open scoped TensorProduct

universe u v

namespace Algebra

/-- A commutative algebra `A` over a field `k` is geometrically integral if `A ⊗[k] L` is a
domain for every field extension `L / k` (X l.8320–8321). The fields `L` range over the
universe of `k`; by `IsGeometricallyIntegral.isDomain_tensorProduct` the conclusion then holds
for every domain over `k` in any universe. -/
class IsGeometricallyIntegral (k : Type u) (A : Type v) [Field k] [CommRing A] [Algebra k A] :
    Prop where
  isDomain_tensorProduct_field (L : Type u) [Field L] [Algebra k L] : IsDomain (A ⊗[k] L)

variable {k : Type u} [Field k]

namespace IsGeometricallyIntegral

variable {A : Type*} [CommRing A] [Algebra k A]

/-- If `A` is geometrically integral over `k` and `B` is a `k`-algebra that is a domain, then
`A ⊗[k] B` is a domain (X l.8320–8322). -/
theorem isDomain_tensorProduct [IsGeometricallyIntegral k A] (B : Type*) [CommRing B]
    [IsDomain B] [Algebra k B] : IsDomain (A ⊗[k] B) := by
  have := isDomain_tensorProduct_field (k := k) (A := A) (AlgebraicClosure k)
  exact TauCeti.isDomain_tensorProduct_of_isDomain_tensorProduct_isAlgClosed
    (AlgebraicClosure k) B

/-- A geometrically integral algebra is a domain: "In particular A is a domain"
(X l.8322). -/
theorem isDomain [IsGeometricallyIntegral k A] : IsDomain A := by
  have := isDomain_tensorProduct_field (k := k) (A := A) k
  exact (Algebra.TensorProduct.rid k k A).toMulEquiv.symm.isDomain

end IsGeometricallyIntegral

/-- Geometric integrality can be tested on one algebraic closure of `k`. -/
theorem isGeometricallyIntegral_iff_isDomain_algebraicClosure (A : Type*) [CommRing A]
    [Algebra k A] : IsGeometricallyIntegral k A ↔ IsDomain (A ⊗[k] AlgebraicClosure k) :=
  ⟨fun _ ↦ IsGeometricallyIntegral.isDomain_tensorProduct_field _, fun _ ↦
    ⟨fun L _ _ ↦ TauCeti.isDomain_tensorProduct_of_isDomain_tensorProduct_isAlgClosed
      (AlgebraicClosure k) L⟩⟩

namespace IsGeometricallyIntegral

variable {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- For an injective `k`-algebra map `f : A → B`, the map `A ⊗[k] L → B ⊗[k] L` is injective,
since `L` is flat over the field `k`. -/
theorem map_injective {f : A →ₐ[k] B} (hf : Function.Injective f) (L : Type*) [CommRing L]
    [Algebra k L] :
    Function.Injective (Algebra.TensorProduct.map f (AlgHom.id k L)) := by
  rw [← AlgHom.coe_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
    TensorProduct.AlgebraTensorModule.map_eq]
  exact Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap hf

/-- The tensor product of two geometrically integral `k`-algebras is geometrically integral
(X l.8320–8321): `(A ⊗ B) ⊗ L ≅ A ⊗ (B ⊗ L)`, and `B ⊗ L` is a domain. -/
instance tensorProduct [IsGeometricallyIntegral k A] [IsGeometricallyIntegral k B] :
    IsGeometricallyIntegral k (A ⊗[k] B) where
  isDomain_tensorProduct_field L _ _ := by
    have := isDomain_tensorProduct_field (k := k) (A := B) L
    have := isDomain_tensorProduct (k := k) (A := A) (B ⊗[k] L)
    exact (Algebra.TensorProduct.assoc k k k A B L).toMulEquiv.isDomain

/-- A `k`-subalgebra of a geometrically integral algebra, or more generally the source of an
injective `k`-algebra map into one, is geometrically integral. -/
theorem of_injective (f : A →ₐ[k] B) (hf : Function.Injective f) [IsGeometricallyIntegral k B] :
    IsGeometricallyIntegral k A where
  isDomain_tensorProduct_field L _ _ := by
    have := isDomain_tensorProduct_field (k := k) (A := B) L
    exact (map_injective hf L).isDomain _

/-- A localization `S⁻¹A` of a geometrically integral algebra `A` at a submonoid `S` of nonzero
divisors is geometrically integral (X l.8324): `S⁻¹A ⊗ L` is the localization of the domain
`A ⊗ L` at the image of `S`. -/
theorem of_isLocalization [IsGeometricallyIntegral k A] (S : Submonoid A)
    (hS : S ≤ nonZeroDivisors A) [Algebra A B] [IsScalarTower k A B] [IsLocalization S B] :
    IsGeometricallyIntegral k B where
  isDomain_tensorProduct_field L _ _ := by
    have := isDomain_tensorProduct_field (k := k) (A := A) L
    exact TauCeti.isDomain_tensorProduct_of_isLocalization S hS B L

/-- If `A` is the union of a nonempty directed family of geometrically integral subalgebras, then
`A` is geometrically integral (X l.8324): every element of `A ⊗[k] L` comes from some
`Kᵢ ⊗[k] L`, and `Kᵢ ⊗[k] L → A ⊗[k] L` is injective. -/
theorem of_iSup_eq_top {ι : Type*} [Nonempty ι] (K : ι → Subalgebra k A)
    (hK : Directed (· ≤ ·) K) (htop : iSup K = ⊤)
    [h : ∀ i, IsGeometricallyIntegral k (K i)] : IsGeometricallyIntegral k A where
  isDomain_tensorProduct_field L _ _ := by
    let φ (i : ι) : K i ⊗[k] L →ₐ[k] A ⊗[k] L :=
      Algebra.TensorProduct.map (K i).val (AlgHom.id k L)
    -- the images of the `Kᵢ ⊗ L` increase with `i`
    have hmono {i j : ι} (hij : K i ≤ K j) (x : K i ⊗[k] L) :
        φ j (Algebra.TensorProduct.map (Subalgebra.inclusion hij) (AlgHom.id k L) x) = φ i x := by
      rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, Subalgebra.val_comp_inclusion,
        AlgHom.comp_id]
    -- every element of `A ⊗ L` lies in the image of some `Kᵢ ⊗ L`
    have hrange (x : A ⊗[k] L) : ∃ i, ∃ y, φ i y = x := by
      induction x using TensorProduct.inductionOn with
      | tmul a l =>
        have ha : a ∈ ((iSup K : Subalgebra k A) : Set A) := by simp [htop]
        rw [Subalgebra.coe_iSup_of_directed hK, Set.mem_iUnion] at ha
        obtain ⟨i, hi⟩ := ha
        exact ⟨i, ⟨a, hi⟩ ⊗ₜ l, rfl⟩
      | add x y hx hy =>
        obtain ⟨i, x', rfl⟩ := hx
        obtain ⟨j, y', rfl⟩ := hy
        obtain ⟨m, him, hjm⟩ := hK i j
        exact ⟨m, Algebra.TensorProduct.map (Subalgebra.inclusion him) (AlgHom.id k L) x' +
          Algebra.TensorProduct.map (Subalgebra.inclusion hjm) (AlgHom.id k L) y',
          by rw [map_add, hmono, hmono]⟩
    have hinj (i : ι) : Function.Injective (φ i) := map_injective Subtype.val_injective L
    have : Nontrivial (A ⊗[k] L) := by
      let i₀ := Classical.arbitrary ι
      have := isDomain_tensorProduct_field (k := k) (A := K i₀) L
      exact (hinj i₀).nontrivial
    have : NoZeroDivisors (A ⊗[k] L) := by
      refine ⟨fun {x y} hxy ↦ ?_⟩
      obtain ⟨i, x', rfl⟩ := hrange x
      obtain ⟨j, y', rfl⟩ := hrange y
      obtain ⟨m, him, hjm⟩ := hK i j
      have := isDomain_tensorProduct_field (k := k) (A := K m) L
      rw [← hmono him, ← hmono hjm, ← map_mul] at hxy
      rw [← hmono him, ← hmono hjm]
      have hxy' := (hinj m) (hxy.trans (map_zero _).symm)
      rcases mul_eq_zero.mp hxy' with h | h
      · exact Or.inl (by rw [h, map_zero])
      · exact Or.inr (by rw [h, map_zero])
    exact NoZeroDivisors.to_isDomain _

end IsGeometricallyIntegral

end Algebra
