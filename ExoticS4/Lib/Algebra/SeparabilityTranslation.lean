module

public import ExoticS4.Lib.Algebra.QuadraticSeparability

/-!
# Uniqueness of the separability idempotent and translation (Lemma 14.1)

In the proof of Lemma 14.1 (X l.8228–8233) the diagonal of the finite étale algebra `S`
over the jet rings `T` is split off `S ⊗_T S` by an idempotent, and "the splittings respect
translation, because the diagonal idempotent is determined by its reduction over the dual
numbers". The algebraic content is that a separability idempotent is unique and is carried
to the separability idempotent by every ring map whose image spans the target.

* A separability idempotent of `S/A` is unique (`IsSeparabilityIdempotent.unique`): for two
  of them `e' e = e` and `e e' = e'`.
* A ring map `τ : S → S'` over `ψ : A → A'` induces `τ ⊗ τ : S ⊗[A] S → S' ⊗[A'] S'`
  (`tensorRingHom`). If the image of `τ` spans `S'` over `A'`, then `τ ⊗ τ` carries a
  separability idempotent of `S/A` to one of `S'/A'`
  (`IsSeparabilityIdempotent.tensorRingHom`). This applies to the base change
  `S → A' ⊗[A] S` (`IsSeparabilityIdempotent.baseChange`).
* Consequently two such maps `τ₁`, `τ₂` (for instance a translation `s ↦ s + ε ∂s` into
  dual numbers and the constant inclusion) send the idempotent to the same element
  (`IsSeparabilityIdempotent.tensorRingHom_eq_tensorRingHom`), and `τ ⊗ τ` intertwines the
  diagonal sections (`IsSeparabilityIdempotent.tensorRingHom_diagonalSection`).
-/

@[expose] public section

namespace ExoticS4

open TensorProduct

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]

/-! ### Uniqueness -/

namespace IsSeparabilityIdempotent

/-- Multiplying a separability idempotent `e` by another one `e'` gives `e`. -/
theorem mul_eq_right {e e' : S ⊗[A] S} (he : IsSeparabilityIdempotent A e)
    (he' : IsSeparabilityIdempotent A e') : e' * e = e := by
  rw [he.mul_eq_lmul'_tmul_one_mul, he'.lmul'_eq_one, ← Algebra.TensorProduct.one_def, one_mul]

/-- **Lemma 14.1, uniqueness of the diagonal idempotent** (X l.8228–8233). An `A`-algebra
has at most one separability idempotent. -/
theorem unique {e e' : S ⊗[A] S} (he : IsSeparabilityIdempotent A e)
    (he' : IsSeparabilityIdempotent A e') : e = e' := by
  rw [← he.mul_eq_right he', mul_comm, he'.mul_eq_right he]

end IsSeparabilityIdempotent

instance : Subsingleton {e : S ⊗[A] S // IsSeparabilityIdempotent A e} :=
  ⟨fun e e' => Subtype.ext (e.property.unique e'.property)⟩

/-! ### Change of rings -/

variable {A' S' : Type*} [CommRing A'] [CommRing S'] [Algebra A' S']

/-- The map `τ ⊗ τ : S ⊗[A] S → S' ⊗[A'] S'` induced by a ring map `τ : S → S'` lying over
a ring map `ψ : A → A'`. -/
noncomputable def tensorRingHom (ψ : A →+* A') (τ : S →+* S')
    (h : τ.comp (algebraMap A S) = (algebraMap A' S').comp ψ) : S ⊗[A] S →+* S' ⊗[A'] S' :=
  letI : Algebra A (S' ⊗[A'] S') := ((algebraMap A' (S' ⊗[A'] S')).comp ψ).toAlgebra
  (Algebra.TensorProduct.productMap
    { toRingHom := Algebra.TensorProduct.includeLeftRingHom.comp τ
      commutes' := fun a => by
        change τ (algebraMap A S a) ⊗ₜ[A'] (1 : S') = algebraMap A' S' (ψ a) ⊗ₜ[A'] 1
        rw [← RingHom.comp_apply τ, h, RingHom.comp_apply] }
    { toRingHom := Algebra.TensorProduct.includeRight.toRingHom.comp τ
      commutes' := fun a => by
        change (1 : S') ⊗ₜ[A'] τ (algebraMap A S a) =
          algebraMap A' (S' ⊗[A'] S') (ψ a)
        rw [← RingHom.comp_apply τ, h, RingHom.comp_apply,
          Algebra.TensorProduct.algebraMap_apply'] }).toRingHom

section tensorRingHom

variable (ψ : A →+* A') (τ : S →+* S') (h : τ.comp (algebraMap A S) = (algebraMap A' S').comp ψ)

@[simp] theorem tensorRingHom_tmul (x y : S) :
    tensorRingHom ψ τ h (x ⊗ₜ[A] y) = τ x ⊗ₜ[A'] τ y := by
  change (τ x ⊗ₜ[A'] (1 : S')) * ((1 : S') ⊗ₜ[A'] τ y) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- `τ ⊗ τ` is compatible with the multiplication maps. -/
theorem lmul'_tensorRingHom (z : S ⊗[A] S) :
    Algebra.TensorProduct.lmul' A' (tensorRingHom ψ τ h z) =
      τ (Algebra.TensorProduct.lmul' A z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- `τ ⊗ τ` intertwines the diagonal sections of `e` and of its image. -/
theorem tensorRingHom_diagonalSection_eq (e : S ⊗[A] S) (s : S) :
    tensorRingHom ψ τ h (diagonalSection e s) = diagonalSection (tensorRingHom ψ τ h e) (τ s) := by
  rw [diagonalSection_apply, diagonalSection_apply, map_mul, tensorRingHom_tmul, map_one]

end tensorRingHom

/-- The image of `S` spans its base change `A' ⊗[A] S` over `A'`. -/
theorem span_range_includeRight [Algebra A A'] :
    Submodule.span A' (Set.range (Algebra.TensorProduct.includeRight : S →ₐ[A] A' ⊗[A] S)) =
      ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  clear ‹x ∈ ⊤›
  induction x using TensorProduct.inductionOn with
  | tmul a s =>
    have : a ⊗ₜ[A] s = a • (Algebra.TensorProduct.includeRight : S →ₐ[A] A' ⊗[A] S) s := by
      rw [Algebra.TensorProduct.includeRight_apply, smul_tmul', smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  | add x y hx hy => exact add_mem hx hy

/-- The inclusion `S → A' ⊗[A] S` lies over `A → A'`. -/
theorem includeRight_comp_algebraMap [Algebra A A'] :
    (Algebra.TensorProduct.includeRight : S →ₐ[A] A' ⊗[A] S).toRingHom.comp (algebraMap A S) =
      (algebraMap A' (A' ⊗[A] S)).comp (algebraMap A A') :=
  RingHom.ext fun a => by
    rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.commutes, ← IsScalarTower.algebraMap_apply]

namespace IsSeparabilityIdempotent

variable {e : S ⊗[A] S} (he : IsSeparabilityIdempotent A e)
include he

/-- **Lemma 14.1, change of rings** (X l.8228–8233). If the image of `τ : S → S'`, lying over
`ψ : A → A'`, spans `S'` over `A'`, then `τ ⊗ τ` carries a separability idempotent of `S/A`
to a separability idempotent of `S'/A'`. -/
theorem tensorRingHom (ψ : A →+* A') (τ : S →+* S')
    (h : τ.comp (algebraMap A S) = (algebraMap A' S').comp ψ)
    (hτ : Submodule.span A' (Set.range τ) = ⊤) :
    IsSeparabilityIdempotent A' (ExoticS4.tensorRingHom ψ τ h e) where
  tmul_one_mul := by
    let f : S' →ₗ[A'] S' ⊗[A'] S' :=
      LinearMap.mulRight A' (ExoticS4.tensorRingHom ψ τ h e) ∘ₗ
        ((TensorProduct.mk A' S' S').flip 1 - TensorProduct.mk A' S' S' 1)
    have hf : f = 0 := LinearMap.ext_on_range hτ fun s => by
      have key := congrArg (ExoticS4.tensorRingHom ψ τ h) (he.tmul_one_mul s)
      rw [map_mul, map_mul, tensorRingHom_tmul, tensorRingHom_tmul, map_one] at key
      simpa [f, sub_mul, sub_eq_zero] using key
    intro s
    simpa [f, sub_mul, sub_eq_zero] using LinearMap.congr_fun hf s
  lmul'_eq_one := by rw [lmul'_tensorRingHom, he.lmul'_eq_one, map_one]

/-- **Lemma 14.1, base change** (X l.8228–8233). The base change of a separability idempotent
of `S/A` is a separability idempotent of `A' ⊗[A] S` over `A'`. -/
theorem baseChange [Algebra A A'] :
    IsSeparabilityIdempotent A'
      (ExoticS4.tensorRingHom (algebraMap A A')
        (Algebra.TensorProduct.includeRight : S →ₐ[A] A' ⊗[A] S).toRingHom
        includeRight_comp_algebraMap e) :=
  he.tensorRingHom _ _ _ span_range_includeRight

/-- **Lemma 14.1, the splittings respect translation** (X l.8228–8233). Two ring maps
`τ₁`, `τ₂ : S → S'`, lying over possibly different maps `A → A'`, whose images span `S'`
over `A'` send a separability idempotent to the same element. For instance `τ₁` a
translation `s ↦ s + ε ∂s` into dual numbers and `τ₂` the constant inclusion. -/
theorem tensorRingHom_eq_tensorRingHom (ψ₁ ψ₂ : A →+* A') (τ₁ τ₂ : S →+* S')
    (h₁ : τ₁.comp (algebraMap A S) = (algebraMap A' S').comp ψ₁)
    (h₂ : τ₂.comp (algebraMap A S) = (algebraMap A' S').comp ψ₂)
    (hτ₁ : Submodule.span A' (Set.range τ₁) = ⊤) (hτ₂ : Submodule.span A' (Set.range τ₂) = ⊤) :
    ExoticS4.tensorRingHom ψ₁ τ₁ h₁ e = ExoticS4.tensorRingHom ψ₂ τ₂ h₂ e :=
  (he.tensorRingHom ψ₁ τ₁ h₁ hτ₁).unique (he.tensorRingHom ψ₂ τ₂ h₂ hτ₂)

/-- If the image of `τ` spans `S'` over `A'`, then `τ ⊗ τ` carries the diagonal section of a
separability idempotent of `S/A` to the diagonal section of any separability idempotent of
`S'/A'`: the diagonal splittings are compatible with `τ`. -/
theorem tensorRingHom_diagonalSection {e' : S' ⊗[A'] S'} (he' : IsSeparabilityIdempotent A' e')
    (ψ : A →+* A') (τ : S →+* S') (h : τ.comp (algebraMap A S) = (algebraMap A' S').comp ψ)
    (hτ : Submodule.span A' (Set.range τ) = ⊤) (s : S) :
    ExoticS4.tensorRingHom ψ τ h (diagonalSection e s) = diagonalSection e' (τ s) := by
  rw [tensorRingHom_diagonalSection_eq, (he.tensorRingHom ψ τ h hτ).unique he']

end IsSeparabilityIdempotent

end ExoticS4
