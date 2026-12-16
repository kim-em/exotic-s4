/-
Paper F, Theorem 6.1: free rank and length-zero quotient of the restricted meridian algebra.
-/
module

public import ExoticS4.Paper.LoopSurgery.SmithChanges

/-!
# Free rank and length-zero quotient of the restricted meridian algebra (F l.≈4045-4062)

In the proof of Theorem F:6.1 the Tor page of the gluing of the meridian caps is
`Tor^{E^{⊗r}}((E^{⊗r})_{[A]^*}, k)`, the subscript meaning restriction of scalars along the
pullback `[A]^*` and `k` carrying the counit action (F l.≈4045-4049). After the Smith changes
(F l.≈4050-4055): "On the `i`th factor, Lemma 6.5 makes the `dᵢ`th power an automorphism of
`H`, while on the Laurent factor it sends `t` to `t^{dᵢ}`. The resulting module is free of rank
`dᵢ`, with basis `1, t, …, t^{dᵢ-1}` in bidegree `(0, 0)`. Thus Tor vanishes in positive length
and in length zero has dimension `∏ᵢ dᵢ = |det A|`."

So, with `E = k[t^{±1}] ⊗ H` (Lemma F:6.5) and the factors regrouped, the pullback in Smith form
is a tensor product `φ ⊗ σ` of a map `φ` of the Laurent factor and an automorphism `σ` of the
Hopf factor. This file proves the two algebraic facts behind the quoted sentences, for
commutative algebras over a commutative ring `k`.

* `RestrictedAlgebra f`: a `k`-algebra `S` regarded as an `R`-algebra by restriction of scalars
  along `f : R →ₐ[k] S`, written `S_f`. Along an isomorphism it is free of rank one
  (`basisOfAlgEquiv`, `finrank_restrictedAlgebra_algEquiv`).
* `tensorBasis`, `tensorBasis_apply`: for `φ : A →ₐ[k] A'` and `σ : B ≃ₐ[k] B'`, a basis `b` of
  `A'_φ` over `A` gives the basis `b i ⊗ 1` of `(A' ⊗ B')_{φ ⊗ σ}` over `A ⊗ B`; so
  `(A' ⊗ B')_{φ ⊗ σ}` is free (`free_restrictedAlgebra_map`) of the same rank as `A'_φ`
  (`finrank_restrictedAlgebra_map`).
* `lengthZeroEquiv`: if the augmentations satisfy `ε_{B'} ∘ σ = ε_B`, the length-zero quotient
  `(A' ⊗ B') ⧸ ⟨(φ ⊗ σ)(ker (ε_A ⊗ ε_B))⟩` is `A' ⧸ ⟨φ(ker ε_A)⟩`: the Hopf factor contributes
  `B' ⧸ ⟨σ(ker ε_B)⟩ = k`. Hence `finrank_lengthZero`.
* On the Laurent factor `k[ℤ^r]` with `φ = [M]^*`, `det M ≠ 0`, and an arbitrary
  `σ : B ≃ₐ[k] B'`: `laurentTensorBasis`, `finrank_restrictedLaurentTensor` (rank `|det M|`),
  `laurentLengthZeroEquiv`, `finrank_laurentLengthZero` (rank `|det M|`); for the Smith form
  `diag(d₁, …, d_r)` the basis is `t₁^{e₁} ⋯ t_r^{e_r} ⊗ 1`, `0 ≤ eᵢ < dᵢ`
  (`diagonalTensorBasis`), and the ranks are `∏ᵢ dᵢ` (`finrank_diagonalTensor`,
  `finrank_laurentLengthZero_of_smith`).

**Scope.** The Tor functor itself is not formalized: freeness of the restricted module (so
Tor vanishes in positive length) and the length-zero quotient `M ⊗_{E^{⊗r}} k` stand in for the
Tor statement. Only the diagonal case is covered, i.e. a pullback of the form `φ ⊗ σ`; the
action of the Smith changes on the Hopf factor of `E^{⊗r}`, the identification
`E = k[t^{±1}] ⊗ H` (see `ChargeSplitting.lean`), the choice `σ = ⊗ᵢ [dᵢ]` of power maps (see
`HopfPower.lean`), the regrouping of the factors and the bigrading are not formalized.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.LoopSurgery

open scoped TensorProduct
open AddMonoidAlgebra

section Restricted

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

/-- The algebra `S` regarded as an `R`-algebra by restriction of scalars along a homomorphism
`f : R →ₐ[k] S`, written `S_f` in F l.≈4045-4049. -/
def RestrictedAlgebra (_ : R →ₐ[k] S) : Type _ :=
  S

namespace RestrictedAlgebra

variable (f : R →ₐ[k] S)

/-- The ring structure of `S`. -/
instance : CommRing (RestrictedAlgebra f) :=
  inferInstanceAs (CommRing S)

/-- The `k`-algebra structure of `S`. -/
instance : Algebra k (RestrictedAlgebra f) :=
  inferInstanceAs (Algebra k S)

/-- Restriction of scalars along `f`. -/
instance : Algebra R (RestrictedAlgebra f) :=
  f.toRingHom.toAlgebra

instance : IsScalarTower k R (RestrictedAlgebra f) :=
  IsScalarTower.of_algebraMap_eq fun c ↦ (f.commutes c).symm

/-- The identity `S ≃ₗ[k] S_f`. -/
def of : S ≃ₗ[k] RestrictedAlgebra f :=
  LinearEquiv.refl k S

/-- The ring structure of `S_f` is that of `S`. -/
theorem of_mul (x y : S) : of f (x * y) = of f x * of f y :=
  rfl

/-- The scalar action on `S_f` is multiplication by the image under `f`. -/
theorem smul_of (x : R) (y : S) : x • of f y = of f (f x * y) :=
  rfl

/-- **Restriction along an isomorphism.** For `σ : R ≃ₐ[k] S`, the map `σ : R → S_σ` is
`R`-linear. -/
def algEquivLinearEquiv (σ : R ≃ₐ[k] S) : R ≃ₗ[R] RestrictedAlgebra (σ : R →ₐ[k] S) where
  toFun x := of _ (σ x)
  invFun m := σ.symm ((of _).symm m)
  left_inv := σ.symm_apply_apply
  right_inv := σ.apply_symm_apply
  map_add' := map_add σ
  map_smul' := map_mul σ

/-- Restriction along an isomorphism `σ : R ≃ₐ[k] S` is free of rank one, with basis `1`. -/
def basisOfAlgEquiv (σ : R ≃ₐ[k] S) : Module.Basis Unit R (RestrictedAlgebra (σ : R →ₐ[k] S)) :=
  (Module.Basis.singleton Unit R).map (algEquivLinearEquiv σ)

/-- The vector of `basisOfAlgEquiv` is `1`. -/
theorem basisOfAlgEquiv_apply (σ : R ≃ₐ[k] S) (u : Unit) :
    basisOfAlgEquiv σ u = of (σ : R →ₐ[k] S) 1 := by
  rw [basisOfAlgEquiv, Module.Basis.map_apply, Module.Basis.singleton_apply]
  exact congrArg (of (σ : R →ₐ[k] S)) (map_one σ)

/-- Restriction along an isomorphism has rank one. -/
theorem finrank_restrictedAlgebra_algEquiv [Nontrivial R] (σ : R ≃ₐ[k] S) :
    Module.finrank R (RestrictedAlgebra (σ : R →ₐ[k] S)) = 1 := by
  rw [Module.finrank_eq_card_basis (basisOfAlgEquiv σ), Fintype.card_unit]

end RestrictedAlgebra

end Restricted

section Tensor

open RestrictedAlgebra

variable {k A A' B B' : Type*} [CommRing k] [CommRing A] [CommRing A'] [CommRing B] [CommRing B']
  [Algebra k A] [Algebra k A'] [Algebra k B] [Algebra k B']

section Free

variable {ι : Type*} {φ : A →ₐ[k] A'} (b : Module.Basis ι A (RestrictedAlgebra φ))
  (σ : B ≃ₐ[k] B')

open Classical in
/-- The `k`-linear isomorphism `A' ⊗ B' ≃ (ι →₀ A ⊗ B)`, `a' ⊗ b' ↦ (b.repr a' i ⊗ σ⁻¹ b')ᵢ`,
built from a basis `b` of `A'_φ` over `A`. -/
def tensorReprAux : A' ⊗[k] B' ≃ₗ[k] (ι →₀ A ⊗[k] B) :=
  (TensorProduct.congr ((of φ).trans (b.repr.restrictScalars k)) σ.symm.toLinearEquiv).trans
    (TensorProduct.finsuppLeft k k A B ι)

/-- `tensorReprAux` on a pure tensor. -/
theorem tensorReprAux_tmul (a : A') (y : B') (i : ι) :
    tensorReprAux b σ (a ⊗ₜ y) i = b.repr (of φ a) i ⊗ₜ σ.symm y := by
  simp [tensorReprAux]

/-- `tensorReprAux` is linear for the action of `A ⊗ B` through `φ ⊗ σ`. -/
theorem tensorReprAux_map_mul (x : A ⊗[k] B) (m : A' ⊗[k] B') :
    tensorReprAux b σ (Algebra.TensorProduct.map φ (σ : B →ₐ[k] B') x * m) =
      x • tensorReprAux b σ m := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, add_mul, map_add, hx, hy, add_smul]
  | tmul a y =>
    induction m using TensorProduct.inductionOn with
    | add m n hm hn => rw [mul_add, map_add, hm, hn, map_add, smul_add]
    | tmul a' y' =>
      ext i
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        tensorReprAux_tmul, Finsupp.smul_apply, tensorReprAux_tmul, smul_eq_mul,
        Algebra.TensorProduct.tmul_mul_tmul, ← smul_of, map_smul, Finsupp.smul_apply,
        smul_eq_mul, AlgEquiv.coe_toAlgHom, map_mul, AlgEquiv.symm_apply_apply]

/-- The isomorphism of `A ⊗ B`-modules `(A' ⊗ B')_{φ ⊗ σ} ≃ (ι →₀ A ⊗ B)` given by a basis `b`
of `A'_φ` over `A`. -/
def tensorRepr :
    RestrictedAlgebra (Algebra.TensorProduct.map φ (σ : B →ₐ[k] B')) ≃ₗ[A ⊗[k] B]
      (ι →₀ A ⊗[k] B) where
  toFun m := tensorReprAux b σ m
  invFun := (tensorReprAux b σ).symm
  left_inv := (tensorReprAux b σ).left_inv
  right_inv := (tensorReprAux b σ).right_inv
  map_add' := map_add _
  map_smul' := tensorReprAux_map_mul b σ

/-- **Freeness of the restricted tensor product** (F l.≈4051-4054). For `φ : A →ₐ[k] A'` and an
isomorphism `σ : B ≃ₐ[k] B'`, a basis `b` of `A'_φ` over `A` gives a basis of
`(A' ⊗ B')_{φ ⊗ σ}` over `A ⊗ B` with the same index set: `A' ⊗ B'` restricted along `φ ⊗ σ` is
`A'_φ ⊗ B'_σ`, and `B'_σ` is free of rank one over `B`. -/
def tensorBasis :
    Module.Basis ι (A ⊗[k] B) (RestrictedAlgebra (Algebra.TensorProduct.map φ (σ : B →ₐ[k] B'))) :=
  .ofRepr (tensorRepr b σ)

/-- The vectors of `tensorBasis` are `b i ⊗ 1`. -/
theorem tensorBasis_apply (i : ι) :
    tensorBasis b σ i = of _ ((of φ).symm (b i) ⊗ₜ[k] (1 : B')) := by
  classical
  rw [tensorBasis, Module.Basis.coe_ofRepr]
  refine (tensorRepr b σ).injective ?_
  rw [LinearEquiv.apply_symm_apply]
  ext j
  change _ = tensorReprAux b σ ((of φ).symm (b i) ⊗ₜ[k] (1 : B')) j
  rw [tensorReprAux_tmul, LinearEquiv.apply_symm_apply, Module.Basis.repr_self, map_one,
    Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp [Algebra.TensorProduct.one_def]

variable {σ} in
/-- If `A'_φ` is free over `A`, then `(A' ⊗ B')_{φ ⊗ σ}` is free over `A ⊗ B`. -/
theorem free_restrictedAlgebra_map [Module.Free A (RestrictedAlgebra φ)] :
    Module.Free (A ⊗[k] B) (RestrictedAlgebra (Algebra.TensorProduct.map φ (σ : B →ₐ[k] B'))) :=
  .of_basis (tensorBasis (Module.Free.chooseBasis A (RestrictedAlgebra φ)) σ)

variable (φ) {σ} in
/-- If `A'_φ` is free over `A`, then `(A' ⊗ B')_{φ ⊗ σ}` has the same rank over `A ⊗ B`. -/
theorem finrank_restrictedAlgebra_map [Nontrivial A] [Nontrivial (A ⊗[k] B)]
    [Module.Free A (RestrictedAlgebra φ)] :
    Module.finrank (A ⊗[k] B)
        (RestrictedAlgebra (Algebra.TensorProduct.map φ (σ : B →ₐ[k] B'))) =
      Module.finrank A (RestrictedAlgebra φ) := by
  rw [Module.finrank_eq_nat_card_basis
      (tensorBasis (Module.Free.chooseBasis A (RestrictedAlgebra φ)) σ),
    Module.finrank_eq_nat_card_basis (Module.Free.chooseBasis A (RestrictedAlgebra φ))]

end Free

section LengthZero

variable (φ : A →ₐ[k] A') (σ : B ≃ₐ[k] B') (εA : A →ₐ[k] k) (εB : B →ₐ[k] k) (εB' : B' →ₐ[k] k)

/-- The ideal `⟨(φ ⊗ σ)(ker (ε_A ⊗ ε_B))⟩` of `A' ⊗ B'`, whose quotient is the length-zero
term `(A' ⊗ B')_{φ ⊗ σ} ⊗_{A ⊗ B} k`. -/
abbrev tensorRelationIdeal : Ideal (A' ⊗[k] B') :=
  (RingHom.ker (Algebra.TensorProduct.productMap εA εB : A ⊗[k] B →+* k)).map
    (Algebra.TensorProduct.map φ (σ : B →ₐ[k] B') : A ⊗[k] B →+* A' ⊗[k] B')

/-- The ideal `⟨φ(ker ε_A)⟩` of `A'`. -/
abbrev restrictedRelationIdeal : Ideal A' :=
  (RingHom.ker (εA : A →+* k)).map (φ : A →+* A')

/-- Modulo `⟨φ(ker ε_A)⟩`, the map `φ` factors through the augmentation. -/
theorem mk_apply_eq_algebraMap (a : A) :
    Ideal.Quotient.mk (restrictedRelationIdeal φ εA) (φ a) =
      algebraMap k (A' ⧸ restrictedRelationIdeal φ εA) (εA a) := by
  rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq, ← AlgHom.commutes φ, ← map_sub]
  refine Ideal.mem_map_of_mem _ ?_
  rw [RingHom.mem_ker, RingHom.coe_coe, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply, sub_self]

/-- The map `A' ⊗ B' → A' ⧸ ⟨φ(ker ε_A)⟩`, `a ⊗ b ↦ [a] ε_{B'}(b)`. -/
def lengthZeroToFun : A' ⊗[k] B' →ₐ[k] A' ⧸ restrictedRelationIdeal φ εA :=
  Algebra.TensorProduct.productMap (Ideal.Quotient.mkₐ k _)
    ((Algebra.ofId k _).comp εB')

/-- `lengthZeroToFun` on a pure tensor. -/
theorem lengthZeroToFun_tmul (a : A') (y : B') :
    lengthZeroToFun φ εA εB' (a ⊗ₜ y) =
      Ideal.Quotient.mk _ a * algebraMap k (A' ⧸ restrictedRelationIdeal φ εA) (εB' y) :=
  rfl

variable {σ εB εB'} (hσ : ∀ y, εB' (σ y) = εB y)
include hσ

/-- `lengthZeroToFun` vanishes on `⟨(φ ⊗ σ)(ker (ε_A ⊗ ε_B))⟩`. -/
theorem tensorRelationIdeal_le_ker :
    tensorRelationIdeal φ σ εA εB ≤
      RingHom.ker (lengthZeroToFun φ εA εB' : A' ⊗[k] B' →+* A' ⧸ restrictedRelationIdeal φ εA) := by
  have hcomp : (lengthZeroToFun φ εA εB').comp (Algebra.TensorProduct.map φ (σ : B →ₐ[k] B')) =
      (Algebra.ofId k _).comp (Algebra.TensorProduct.productMap εA εB) := by
    refine Algebra.TensorProduct.ext' fun a y ↦ ?_
    rw [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, lengthZeroToFun_tmul,
      mk_apply_eq_algebraMap, AlgEquiv.coe_toAlgHom, hσ, AlgHom.comp_apply,
      Algebra.TensorProduct.productMap_apply_tmul, Algebra.ofId_apply, map_mul]
  refine Ideal.map_le_iff_le_comap.2 fun x hx ↦ ?_
  have hx' : Algebra.TensorProduct.productMap εA εB x = 0 := RingHom.mem_ker.1 hx
  rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.coe_coe, RingHom.coe_coe, ← AlgHom.comp_apply,
    hcomp, AlgHom.comp_apply, hx', map_zero]

omit hσ in
/-- The inclusion `a ↦ a ⊗ 1` vanishes on `⟨φ(ker ε_A)⟩` modulo
`⟨(φ ⊗ σ)(ker (ε_A ⊗ ε_B))⟩`. -/
theorem restrictedRelationIdeal_le_ker :
    restrictedRelationIdeal φ εA ≤
      RingHom.ker (((Ideal.Quotient.mkₐ k (tensorRelationIdeal φ σ εA εB)).comp
        (Algebra.TensorProduct.includeLeft : A' →ₐ[k] A' ⊗[k] B')) :
          A' →+* A' ⊗[k] B' ⧸ tensorRelationIdeal φ σ εA εB) := by
  refine Ideal.map_le_iff_le_comap.2 fun a ha ↦ ?_
  rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.coe_coe, RingHom.coe_coe, AlgHom.comp_apply,
    Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem, Algebra.TensorProduct.includeLeft_apply, ← map_one σ]
  refine Ideal.mem_map_of_mem _ (x := a ⊗ₜ 1) ?_
  have ha' : εA a = 0 := RingHom.mem_ker.1 ha
  rw [RingHom.mem_ker, RingHom.coe_coe, Algebra.TensorProduct.productMap_apply_tmul, ha',
    zero_mul]

/-- Modulo `⟨(φ ⊗ σ)(ker (ε_A ⊗ ε_B))⟩`, every `1 ⊗ b` is the scalar `ε_{B'}(b)`. -/
theorem mk_one_tmul (y : B') :
    Ideal.Quotient.mk (tensorRelationIdeal φ σ εA εB) (1 ⊗ₜ y) =
      algebraMap k _ (εB' y) := by
  rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq, Algebra.TensorProduct.algebraMap_apply',
    ← TensorProduct.tmul_sub]
  have hy : y - algebraMap k B' (εB' y) =
      σ (σ.symm y - algebraMap k B (εB (σ.symm y))) := by
    rw [map_sub, AlgEquiv.commutes, AlgEquiv.apply_symm_apply, ← hσ, AlgEquiv.apply_symm_apply]
  rw [hy, ← map_one φ]
  refine Ideal.mem_map_of_mem _ (x := 1 ⊗ₜ (σ.symm y - algebraMap k B (εB (σ.symm y)))) ?_
  rw [RingHom.mem_ker, RingHom.coe_coe, Algebra.TensorProduct.productMap_apply_tmul, map_one,
    one_mul, map_sub,
    AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]

/-- The map `(A' ⊗ B') ⧸ ⟨(φ ⊗ σ)(ker (ε_A ⊗ ε_B))⟩ → A' ⧸ ⟨φ(ker ε_A)⟩` induced by
`lengthZeroToFun`. -/
def lengthZeroFun :
    (A' ⊗[k] B' ⧸ tensorRelationIdeal φ σ εA εB) →ₐ[k] A' ⧸ restrictedRelationIdeal φ εA :=
  Ideal.Quotient.liftₐ _ (lengthZeroToFun φ εA εB') fun _ hx ↦
    RingHom.mem_ker.1 (tensorRelationIdeal_le_ker φ εA hσ hx)

/-- `lengthZeroFun` on a class. -/
theorem lengthZeroFun_mk (x : A' ⊗[k] B') :
    lengthZeroFun φ εA hσ (Ideal.Quotient.mk _ x) = lengthZeroToFun φ εA εB' x :=
  rfl

omit hσ in
variable (σ εB) in
/-- The map `A' ⧸ ⟨φ(ker ε_A)⟩ → (A' ⊗ B') ⧸ ⟨(φ ⊗ σ)(ker (ε_A ⊗ ε_B))⟩`, `[a] ↦ [a ⊗ 1]`. -/
def lengthZeroInvFun :
    A' ⧸ restrictedRelationIdeal φ εA →ₐ[k] (A' ⊗[k] B' ⧸ tensorRelationIdeal φ σ εA εB) :=
  Ideal.Quotient.liftₐ _
    ((Ideal.Quotient.mkₐ k _).comp (Algebra.TensorProduct.includeLeft : A' →ₐ[k] A' ⊗[k] B'))
    fun _ ha ↦ RingHom.mem_ker.1 (restrictedRelationIdeal_le_ker φ (σ := σ) εA (εB := εB) ha)

omit hσ in
variable (σ εB) in
/-- `lengthZeroInvFun` on a class. -/
theorem lengthZeroInvFun_mk (a : A') :
    lengthZeroInvFun φ σ εA εB (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (a ⊗ₜ 1) :=
  rfl

/-- **The length-zero quotient** (F l.≈4053-4055). If the augmentations satisfy
`ε_{B'} ∘ σ = ε_B`, then `(A' ⊗ B') ⧸ ⟨(φ ⊗ σ)(ker (ε_A ⊗ ε_B))⟩ ≃ A' ⧸ ⟨φ(ker ε_A)⟩`: the
factor `B' ⧸ ⟨σ(ker ε_B)⟩ = k` drops out. -/
def lengthZeroEquiv :
    (A' ⊗[k] B' ⧸ tensorRelationIdeal φ σ εA εB) ≃ₐ[k] A' ⧸ restrictedRelationIdeal φ εA :=
  AlgEquiv.ofAlgHom (lengthZeroFun φ εA hσ) (lengthZeroInvFun φ σ εA εB)
    (Ideal.Quotient.algHom_ext k <| AlgHom.ext fun a ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.id_apply,
        Ideal.Quotient.mkₐ_eq_mk, lengthZeroInvFun_mk, lengthZeroFun_mk, lengthZeroToFun_tmul,
        map_one, map_one, mul_one])
    (Ideal.Quotient.algHom_ext k <| Algebra.TensorProduct.ext' fun a y ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.id_apply,
        Ideal.Quotient.mkₐ_eq_mk, lengthZeroFun_mk, lengthZeroToFun_tmul, map_mul,
        AlgHom.commutes, lengthZeroInvFun_mk, ← mk_one_tmul φ εA hσ, ← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])

/-- The length-zero quotient has the rank of `A' ⧸ ⟨φ(ker ε_A)⟩`. -/
theorem finrank_lengthZero :
    Module.finrank k (A' ⊗[k] B' ⧸ tensorRelationIdeal φ σ εA εB) =
      Module.finrank k (A' ⧸ restrictedRelationIdeal φ εA) :=
  (lengthZeroEquiv φ εA hσ).toLinearEquiv.finrank_eq

end LengthZero

end Tensor

section Laurent

open RestrictedAlgebra

variable (k : Type*) [CommRing k] {r : ℕ} {B B' : Type*} [CommRing B] [CommRing B'] [Algebra k B]
  [Algebra k B']

/-- `k[ℤ^r]_{[M]^*}` of `LaurentFactor.lean` is `RestrictedAlgebra (pullback k M)`. -/
def restrictedLaurentLinearEquiv (M : Matrix (Fin r) (Fin r) ℤ) :
    RestrictedLaurentAlgebra k M ≃ₗ[AddMonoidAlgebra k (Fin r → ℤ)]
      RestrictedAlgebra (pullback k M) where
  toFun m := m
  invFun m := m
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {k} {M : Matrix (Fin r) (Fin r) ℤ} (hM : M.det ≠ 0) (s : CokerTranspose M → (Fin r → ℤ))
  (hs : ∀ c, (s c : CokerTranspose M) = c) (σ : B ≃ₐ[k] B')

/-- **The restricted Laurent tensor product is free** (F l.≈4051-4054). If `det M ≠ 0`, then
`(k[ℤ^r] ⊗ B')_{[M]^* ⊗ σ}` is free over `k[ℤ^r] ⊗ B`, with basis `t^{s(c)} ⊗ 1` for a set `s` of
representatives of `ℤ^r ⧸ Mᵀ ℤ^r`. -/
def laurentTensorBasis :
    Module.Basis (CokerTranspose M) (AddMonoidAlgebra k (Fin r → ℤ) ⊗[k] B)
      (RestrictedAlgebra (Algebra.TensorProduct.map (pullback k M) (σ : B →ₐ[k] B'))) :=
  tensorBasis ((restrictedBasis k hM s hs).map (restrictedLaurentLinearEquiv k M)) σ

/-- The vectors of `laurentTensorBasis` are `t^{s(c)} ⊗ 1`. -/
theorem laurentTensorBasis_apply (c : CokerTranspose M) :
    laurentTensorBasis hM s hs σ c = of _ (single (s c) (1 : k) ⊗ₜ[k] (1 : B')) := by
  rw [laurentTensorBasis, tensorBasis_apply, Module.Basis.map_apply, restrictedBasis_apply]
  rfl

/-- If `det M ≠ 0`, then `(k[ℤ^r] ⊗ B')_{[M]^* ⊗ σ}` has rank `|det M|` over `k[ℤ^r] ⊗ B`. -/
theorem finrank_restrictedLaurentTensor [Nontrivial (AddMonoidAlgebra k (Fin r → ℤ) ⊗[k] B)]
    (hM : M.det ≠ 0) :
    Module.finrank (AddMonoidAlgebra k (Fin r → ℤ) ⊗[k] B)
        (RestrictedAlgebra (Algebra.TensorProduct.map (pullback k M) (σ : B →ₐ[k] B'))) =
      M.det.natAbs := by
  rw [Module.finrank_eq_nat_card_basis
    (laurentTensorBasis hM Quotient.out QuotientAddGroup.out_eq' σ), natCard_cokerTranspose hM]

variable (d : Fin r → ℕ) (hd : ∀ i, d i ≠ 0)

/-- **The free module of the Smith form** (F l.≈4051-4054). If all `dᵢ > 0`, then
`(k[ℤ^r] ⊗ B')_{[d]^* ⊗ σ}`, where `[d]^*` sends `tᵢ ↦ tᵢ^{dᵢ}`, is free over `k[ℤ^r] ⊗ B` with
basis `t₁^{e₁} ⋯ t_r^{e_r} ⊗ 1`, `0 ≤ eᵢ < dᵢ`. -/
def diagonalTensorBasis :
    Module.Basis ((i : Fin r) → Fin (d i)) (AddMonoidAlgebra k (Fin r → ℤ) ⊗[k] B)
      (RestrictedAlgebra
        (Algebra.TensorProduct.map (pullback k (smithDiagonal d)) (σ : B →ₐ[k] B'))) :=
  tensorBasis ((restrictedDiagonalBasis k d hd).map
    (restrictedLaurentLinearEquiv k (smithDiagonal d))) σ

/-- The vectors of `diagonalTensorBasis` are `t₁^{e₁} ⋯ t_r^{e_r} ⊗ 1`. -/
theorem diagonalTensorBasis_apply (e : (i : Fin r) → Fin (d i)) :
    diagonalTensorBasis σ d hd e =
      of _ (single (diagonalExponent d e) (1 : k) ⊗ₜ[k] (1 : B')) := by
  rw [diagonalTensorBasis, tensorBasis_apply, Module.Basis.map_apply,
    restrictedDiagonalBasis_apply]
  rfl

/-- If all `dᵢ > 0`, then `(k[ℤ^r] ⊗ B')_{[d]^* ⊗ σ}` has rank `∏ᵢ dᵢ` over `k[ℤ^r] ⊗ B`
(F l.≈4053-4055). -/
theorem finrank_diagonalTensor [Nontrivial (AddMonoidAlgebra k (Fin r → ℤ) ⊗[k] B)]
    (hd : ∀ i, d i ≠ 0) :
    Module.finrank (AddMonoidAlgebra k (Fin r → ℤ) ⊗[k] B)
        (RestrictedAlgebra
          (Algebra.TensorProduct.map (pullback k (smithDiagonal d)) (σ : B →ₐ[k] B'))) =
      ∏ i, d i := by
  rw [Module.finrank_eq_card_basis (diagonalTensorBasis σ d hd), Fintype.card_pi]
  simp

variable {σ} {εB : B →ₐ[k] k} {εB' : B' →ₐ[k] k} (hσ : ∀ y, εB' (σ y) = εB y)
include hσ

variable (M) in
/-- **The length-zero quotient on the Laurent factor** (F l.≈4053-4055, 4080-4083). If
`ε_{B'} ∘ σ = ε_B`, the length-zero quotient of `(k[ℤ^r] ⊗ B')_{[M]^* ⊗ σ}` is
`k[ℤ^r] ⧸ (t^{M j} - 1)_j`. -/
def laurentLengthZeroEquiv :
    (AddMonoidAlgebra k (Fin r → ℤ) ⊗[k] B' ⧸
        tensorRelationIdeal (pullback k M) σ (counit k (Fin r → ℤ)) εB) ≃ₐ[k]
      AddMonoidAlgebra k (Fin r → ℤ) ⧸ laurentRelationIdeal k M :=
  (lengthZeroEquiv (pullback k M) (counit k (Fin r → ℤ)) hσ).trans
    (Ideal.quotientEquivAlgOfEq k (laurentRelationIdeal_eq_map k M).symm)

/-- If `det M ≠ 0` and `ε_{B'} ∘ σ = ε_B`, the length-zero quotient of
`(k[ℤ^r] ⊗ B')_{[M]^* ⊗ σ}` has rank `|det M|` (F l.≈4054-4055). -/
theorem finrank_laurentLengthZero [Nontrivial k] (hM : M.det ≠ 0) :
    Module.finrank k (AddMonoidAlgebra k (Fin r → ℤ) ⊗[k] B' ⧸
        tensorRelationIdeal (pullback k M) σ (counit k (Fin r → ℤ)) εB) = M.det.natAbs := by
  rw [(laurentLengthZeroEquiv M hσ).toLinearEquiv.finrank_eq, finrank_laurentFactor k hM]

/-- **Length zero after the Smith changes** (F l.≈4054-4055). If `M = P · diag(d₁, …, d_r) · Q`
with `P, Q ∈ GL_r(ℤ)`, all `dᵢ > 0`, and `ε_{B'} ∘ σ = ε_B`, the length-zero quotient of
`(k[ℤ^r] ⊗ B')_{[M]^* ⊗ σ}` has rank `∏ᵢ dᵢ`. -/
theorem finrank_laurentLengthZero_of_smith [Nontrivial k] (hd : ∀ i, d i ≠ 0)
    (P Q : Matrix.GeneralLinearGroup (Fin r) ℤ) :
    Module.finrank k (AddMonoidAlgebra k (Fin r → ℤ) ⊗[k] B' ⧸
        tensorRelationIdeal (pullback k (P.val * smithDiagonal d * Q.val)) σ
          (counit k (Fin r → ℤ)) εB) = ∏ i, d i := by
  rw [(laurentLengthZeroEquiv _ hσ).toLinearEquiv.finrank_eq,
    finrank_laurentFactor_of_smith k d hd]

end Laurent

end ExoticS4.LoopSurgery
