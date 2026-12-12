/-
Paper F, Theorem 6.1: Smith changes and the free Laurent factor.
-/
module

public import ExoticS4.Paper.LoopSurgery.LaurentFactor

/-!
# Smith changes and the free Laurent factor (F l.≈4050-4062)

In the proof of Theorem F:6.1 the Tor page of the gluing of the meridian caps is
`Tor^{E^{⊗r}}((E^{⊗r})_{[A]^*}, k)`, the subscript meaning restriction of scalars along the
pullback `[A]^*` and `k` carrying the counit action (F l.≈4045-4049). The paper computes it by
passing to the Smith normal form (F l.≈4050-4055): "Unimodular row and column changes act by
Hopf automorphisms preserving the counits. Write `d₁, …, d_r > 0` for the Smith divisors of `A`.
On the `i`th factor, […] on the Laurent factor it sends `t` to `t^{dᵢ}`. The resulting module is
free of rank `dᵢ`, with basis `1, t, …, t^{dᵢ-1}`. Thus Tor vanishes in positive length and in
length zero has dimension `∏ᵢ dᵢ = |det A|`."

This file formalizes this argument on the Laurent factor `k[ℤ^r] = k[t₁^{±1}, …, t_r^{±1}]`,
for an arbitrary commutative ring `k`, building on `LaurentFactor.lean`.

* `laurentAut`: an invertible integral matrix `P ∈ GL_r(ℤ)` acts on `k[ℤ^r]` by the bialgebra
  automorphism `t^v ↦ t^{Pᵀ v}`, i.e. the pullback `[P]^*`. It preserves the counit
  (`counit_laurentAut`) and commutes with the antipode (`laurentAut_antipode`), so it is a Hopf
  automorphism; it is contravariantly functorial in `P` (`laurentAut_mul_apply`).
* `pullback_mul`, `pullback_smith`: `[PAQ]^* = [Q]^* ∘ [A]^* ∘ [P]^*`.
* `restrictedSmithEquiv`, `restrictedSmithEquiv_smul`: restriction of scalars along `[PAQ]^*`
  is restriction along `[A]^*` twisted by the Hopf automorphisms `[P]^*` (on the ring) and
  `[Q]^*` (on the module). Since `[P]^*` preserves the counit, the length-zero quotients agree:
  `laurentRelationIdeal_smith`, `smithQuotientEquiv`.
* `restrictedBasis`, `restrictedBasis_apply`: if `det A ≠ 0`, the module `k[ℤ^r]_{[A]^*}` is
  free over `k[ℤ^r]`, with basis the monomials of a set of representatives of
  `ℤ^r ⧸ Aᵀ ℤ^r`; so it is flat, and Tor vanishes in positive length. Its rank is `|det A|`
  (`finrank_restrictedLaurentAlgebra`).
* `restrictedDiagonalBasis`, `diagonalBasis`: for the diagonal Smith form `diag(d₁, …, d_r)`
  with all `dᵢ > 0`, the module `k[ℤ^r]_{[d]^*}` is free with basis the monomials
  `t₁^{e₁} ⋯ t_r^{e_r}`, `0 ≤ eᵢ < dᵢ`, and these monomials also form a basis of the length-zero
  quotient, of rank `∏ᵢ dᵢ` (`finrank_laurentFactor_diagonal`).

**Scope.** Not formalized here: the existence of the Smith normal form of an integral matrix,
the Hopf factor `H` of the meridian sphere algebra `E = k[t^{±1}] ⊗ H` and the power maps on it
(see `HopfPower.lean`), the Tor functor itself (only the freeness of the restricted module and
the length-zero quotient are stated), and the bigrading. The freeness is proved directly for
every `A` with `det A ≠ 0`; the Smith changes show how the paper's reduction to the diagonal
case acts on the restricted module and on its length-zero quotient.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.LoopSurgery

open AddMonoidAlgebra

open scoped Matrix

section Pullback

variable (k : Type*) [CommRing k] {r : ℕ}

/-- The pullback on exponents is contravariant: `(A * B)ᵀ = Bᵀ Aᵀ`. -/
theorem exponentMap_mul (A B : Matrix (Fin r) (Fin r) ℤ) :
    exponentMap (A * B) = exponentMap B ∘ₗ exponentMap A := by
  refine LinearMap.ext fun v ↦ ?_
  rw [LinearMap.comp_apply, exponentMap_apply, exponentMap_apply, exponentMap_apply,
    Matrix.transpose_mul, Matrix.mulVec_mulVec]

/-- The pullback on exponents of the identity matrix is the identity. -/
theorem exponentMap_one : exponentMap (1 : Matrix (Fin r) (Fin r) ℤ) = LinearMap.id := by
  refine LinearMap.ext fun v ↦ ?_
  rw [exponentMap_apply, Matrix.transpose_one, Matrix.one_mulVec, LinearMap.id_apply]

/-- The pullback on a monomial: `[A]^* t^v = t^{Aᵀ v}`. -/
theorem pullback_single (A : Matrix (Fin r) (Fin r) ℤ) (v : Fin r → ℤ) (a : k) :
    pullback k A (single v a) = single (exponentMap A v) a := by
  rw [pullback, mapDomainAlgHom_apply, mapDomain_single]
  rfl

/-- The pullback is contravariant: `[A * B]^* = [B]^* ∘ [A]^*`. -/
theorem pullback_mul (A B : Matrix (Fin r) (Fin r) ℤ) :
    pullback k (A * B) = (pullback k B).comp (pullback k A) := by
  refine AddMonoidAlgebra.algHom_ext (fun v ↦ ?_) (Subsingleton.elim _ _)
  rw [AlgHom.comp_apply, pullback_single, pullback_single, pullback_single, exponentMap_mul,
    LinearMap.comp_apply]

/-- The pullback along the identity matrix is the identity. -/
theorem pullback_one : pullback k (1 : Matrix (Fin r) (Fin r) ℤ) = AlgHom.id k _ := by
  refine AddMonoidAlgebra.algHom_ext (fun v ↦ ?_) (Subsingleton.elim _ _)
  rw [pullback_single, exponentMap_one, LinearMap.id_apply, AlgHom.id_apply]

/-- Every pullback preserves the counit. -/
theorem counit_pullback (A : Matrix (Fin r) (Fin r) ℤ) (x : AddMonoidAlgebra k (Fin r → ℤ)) :
    counit k (Fin r → ℤ) (pullback k A x) = counit k (Fin r → ℤ) x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single v a => rw [pullback_single, counit_single, counit_single]

/-- The counit of the bialgebra structure of `k[G]` is `counit k G`. -/
theorem coalgebra_counit_apply {G : Type*} [AddCommGroup G] (x : AddMonoidAlgebra k G) :
    Coalgebra.counit (R := k) x = counit k G x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single v a => rw [AddMonoidAlgebra.counit_single, counit_single]; rfl

end Pullback

section Automorphism

open Matrix

variable (k : Type*) [CommRing k] {r : ℕ}

/-- An invertible integral matrix `P` acts on exponents by the automorphism `v ↦ Pᵀ v` of `ℤ^r`. -/
def exponentEquiv (P : GL (Fin r) ℤ) : (Fin r → ℤ) ≃+ (Fin r → ℤ) where
  toFun := exponentMap (P : Matrix (Fin r) (Fin r) ℤ)
  invFun := exponentMap (↑P⁻¹ : Matrix (Fin r) (Fin r) ℤ)
  left_inv v := by
    rw [← LinearMap.comp_apply, ← exponentMap_mul, Units.mul_inv, exponentMap_one,
      LinearMap.id_apply]
  right_inv v := by
    rw [← LinearMap.comp_apply, ← exponentMap_mul, Units.inv_mul, exponentMap_one,
      LinearMap.id_apply]
  map_add' := map_add _

/-- `exponentEquiv P` is `exponentMap P`. -/
theorem exponentEquiv_apply (P : GL (Fin r) ℤ) (v : Fin r → ℤ) :
    exponentEquiv P v = exponentMap (P : Matrix (Fin r) (Fin r) ℤ) v :=
  rfl

/-- **Unimodular changes act by Hopf automorphisms** (F l.≈4050). An invertible integral matrix
`P ∈ GL_r(ℤ)` acts on the Laurent factor `k[ℤ^r]` by the bialgebra automorphism
`t^v ↦ t^{Pᵀ v}`, the pullback `[P]^*`. -/
def laurentAut (P : GL (Fin r) ℤ) :
    AddMonoidAlgebra k (Fin r → ℤ) ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ) :=
  AddMonoidAlgebra.domCongrBialgEquiv k k (exponentEquiv P)

/-- `laurentAut` on a monomial. -/
theorem laurentAut_single (P : GL (Fin r) ℤ) (v : Fin r → ℤ) (a : k) :
    laurentAut k P (single v a) =
      single (exponentMap (P : Matrix (Fin r) (Fin r) ℤ) v) a := by
  change AddMonoidAlgebra.domCongr k k (exponentEquiv P) (single v a) = _
  rw [AddMonoidAlgebra.domCongr_single, exponentEquiv_apply]

/-- The automorphism `laurentAut k P` is the pullback `[P]^*`. -/
theorem laurentAut_apply (P : GL (Fin r) ℤ) (x : AddMonoidAlgebra k (Fin r → ℤ)) :
    laurentAut k P x = pullback k (P : Matrix (Fin r) (Fin r) ℤ) x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single v a => rw [laurentAut_single, pullback_single]

/-- The action of `GL_r(ℤ)` is contravariant: `[P * Q]^* = [Q]^* ∘ [P]^*`. -/
theorem laurentAut_mul_apply (P Q : GL (Fin r) ℤ) (x : AddMonoidAlgebra k (Fin r → ℤ)) :
    laurentAut k (P * Q) x = laurentAut k Q (laurentAut k P x) := by
  rw [laurentAut_apply, laurentAut_apply, laurentAut_apply, Units.val_mul, pullback_mul,
    AlgHom.comp_apply]

/-- The identity matrix acts trivially. -/
theorem laurentAut_one_apply (x : AddMonoidAlgebra k (Fin r → ℤ)) :
    laurentAut k 1 x = x := by
  rw [laurentAut_apply, Units.val_one, pullback_one, AlgHom.id_apply]

/-- `laurentAut k P⁻¹` inverts `laurentAut k P`. -/
theorem laurentAut_inv_apply_laurentAut (P : GL (Fin r) ℤ)
    (x : AddMonoidAlgebra k (Fin r → ℤ)) :
    laurentAut k P⁻¹ (laurentAut k P x) = x := by
  rw [← laurentAut_mul_apply, mul_inv_cancel, laurentAut_one_apply]

/-- `laurentAut k P` inverts `laurentAut k P⁻¹`. -/
theorem laurentAut_apply_laurentAut_inv (P : GL (Fin r) ℤ)
    (x : AddMonoidAlgebra k (Fin r → ℤ)) :
    laurentAut k P (laurentAut k P⁻¹ x) = x := by
  rw [← laurentAut_mul_apply, inv_mul_cancel, laurentAut_one_apply]

/-- The Hopf automorphisms `laurentAut k P` preserve the counit (F l.≈4050). -/
theorem counit_laurentAut (P : GL (Fin r) ℤ) (x : AddMonoidAlgebra k (Fin r → ℤ)) :
    counit k (Fin r → ℤ) (laurentAut k P x) = counit k (Fin r → ℤ) x := by
  rw [laurentAut_apply, counit_pullback]

/-- The automorphisms `laurentAut k P` commute with the antipode `t^v ↦ t^{-v}`, so they are Hopf
algebra automorphisms. -/
theorem laurentAut_antipode (P : GL (Fin r) ℤ) (x : AddMonoidAlgebra k (Fin r → ℤ)) :
    laurentAut k P (HopfAlgebra.antipode k x) = HopfAlgebra.antipode k (laurentAut k P x) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single v a =>
    rw [AddMonoidAlgebra.antipode_single, laurentAut_single, laurentAut_single,
      AddMonoidAlgebra.antipode_single, map_neg]

end Automorphism

section Compatibility

open Matrix

variable (k : Type*) [CommRing k] {r : ℕ}

/-- **Compatibility with Smith changes.** `[PAQ]^* = [Q]^* ∘ [A]^* ∘ [P]^*`. -/
theorem pullback_smith (P Q : GL (Fin r) ℤ) (A : Matrix (Fin r) (Fin r) ℤ)
    (x : AddMonoidAlgebra k (Fin r → ℤ)) :
    pullback k (P.val * A * Q.val) x = laurentAut k Q (pullback k A (laurentAut k P x)) := by
  rw [pullback_mul, pullback_mul, laurentAut_apply, laurentAut_apply, AlgHom.comp_apply,
    AlgHom.comp_apply]

/-- **Restriction of scalars along a Smith change** (F l.≈4050). The ring isomorphism
`[Q⁻¹]^* : k[ℤ^r]_{[PAQ]^*} ≃ k[ℤ^r]_{[A]^*}` intertwines the two restrictions of scalars up to
the Hopf automorphism `[P]^*` of the ring, see `restrictedSmithEquiv_smul`. -/
def restrictedSmithEquiv (P Q : GL (Fin r) ℤ) (A : Matrix (Fin r) (Fin r) ℤ) :
    RestrictedLaurentAlgebra k (P.val * A * Q.val) ≃+* RestrictedLaurentAlgebra k A :=
  (laurentAut k Q⁻¹ :
    AddMonoidAlgebra k (Fin r → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin r → ℤ)).toRingEquiv

/-- `restrictedSmithEquiv` is `[Q⁻¹]^*`. -/
theorem restrictedSmithEquiv_apply (P Q : GL (Fin r) ℤ) (A : Matrix (Fin r) (Fin r) ℤ)
    (m : RestrictedLaurentAlgebra k (P.val * A * Q.val)) :
    restrictedSmithEquiv k P Q A m =
      laurentAut k Q⁻¹ (show AddMonoidAlgebra k (Fin r → ℤ) from m) :=
  rfl

/-- The scalar action on `k[ℤ^r]_{[A]^*}` is multiplication by the pullback. -/
theorem restrictedLaurentAlgebra_smul_def (A : Matrix (Fin r) (Fin r) ℤ)
    (x : AddMonoidAlgebra k (Fin r → ℤ)) (m : RestrictedLaurentAlgebra k A) :
    x • m = (show RestrictedLaurentAlgebra k A from pullback k A x) * m :=
  rfl

/-- The twisted linearity of `restrictedSmithEquiv`: restriction of scalars along `[PAQ]^*` is
restriction along `[A]^*` precomposed with the counit-preserving Hopf automorphism `[P]^*`. -/
theorem restrictedSmithEquiv_smul (P Q : GL (Fin r) ℤ) (A : Matrix (Fin r) (Fin r) ℤ)
    (x : AddMonoidAlgebra k (Fin r → ℤ)) (m : RestrictedLaurentAlgebra k (P.val * A * Q.val)) :
    restrictedSmithEquiv k P Q A (x • m) = laurentAut k P x • restrictedSmithEquiv k P Q A m := by
  rw [restrictedLaurentAlgebra_smul_def, map_mul, restrictedLaurentAlgebra_smul_def]
  congr 1
  rw [restrictedSmithEquiv_apply, pullback_smith, laurentAut_inv_apply_laurentAut]

/-- Extension of ideals along `laurentAut k P` is extension along the pullback `[P]^*`. -/
theorem map_laurentAut (P : GL (Fin r) ℤ) (I : Ideal (AddMonoidAlgebra k (Fin r → ℤ))) :
    I.map ((laurentAut k P :
        AddMonoidAlgebra k (Fin r → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin r → ℤ)) :
        AddMonoidAlgebra k (Fin r → ℤ) →+* AddMonoidAlgebra k (Fin r → ℤ)) =
      I.map (pullback k (P : Matrix (Fin r) (Fin r) ℤ)) := by
  unfold Ideal.map
  congr 2

/-- A counit-preserving automorphism maps the kernel of the counit onto itself. -/
theorem map_pullback_ker_counit (P : GL (Fin r) ℤ) :
    (RingHom.ker (counit k (Fin r → ℤ))).map (pullback k (P : Matrix (Fin r) (Fin r) ℤ)) =
      RingHom.ker (counit k (Fin r → ℤ)) := by
  have hsurj : Function.Surjective (pullback k (P : Matrix (Fin r) (Fin r) ℤ)) := fun y ↦
    ⟨laurentAut k P⁻¹ y, by rw [← laurentAut_apply, laurentAut_apply_laurentAut_inv]⟩
  have hker : RingHom.ker (counit k (Fin r → ℤ)) =
      (RingHom.ker (counit k (Fin r → ℤ))).comap (pullback k (P : Matrix (Fin r) (Fin r) ℤ)) := by
    ext x
    simp [RingHom.mem_ker, counit_pullback]
  conv_lhs => rw [hker]
  exact Ideal.map_comap_of_surjective _ hsurj _

/-- **The length-zero relations under a Smith change.** The ideal of relations of `PAQ` is the
image of that of `A` under the Hopf automorphism `[Q]^*`. -/
theorem laurentRelationIdeal_smith (P Q : GL (Fin r) ℤ) (A : Matrix (Fin r) (Fin r) ℤ) :
    laurentRelationIdeal k (P.val * A * Q.val) =
      (laurentRelationIdeal k A).map (pullback k (Q : Matrix (Fin r) (Fin r) ℤ)) := by
  rw [laurentRelationIdeal_eq_map, laurentRelationIdeal_eq_map, pullback_mul, pullback_mul]
  change Ideal.map ((pullback k (Q : Matrix _ _ ℤ)).toRingHom.comp
      ((pullback k A).toRingHom.comp (pullback k (P : Matrix _ _ ℤ)).toRingHom)) _ = _
  rw [← Ideal.map_map, ← Ideal.map_map]
  change Ideal.map (pullback k (Q : Matrix _ _ ℤ)) (Ideal.map (pullback k A)
    (Ideal.map (pullback k (P : Matrix _ _ ℤ)) _)) = _
  rw [map_pullback_ker_counit]

/-- The length-zero quotients of `PAQ` and `A` are isomorphic, by the Hopf automorphism
`[Q⁻¹]^*`. -/
def smithQuotientEquiv (P Q : GL (Fin r) ℤ) (A : Matrix (Fin r) (Fin r) ℤ) :
    (AddMonoidAlgebra k (Fin r → ℤ) ⧸ laurentRelationIdeal k (P.val * A * Q.val)) ≃ₐ[k]
      (AddMonoidAlgebra k (Fin r → ℤ) ⧸ laurentRelationIdeal k A) :=
  Ideal.quotientEquivAlg _ _
    (laurentAut k Q⁻¹ : AddMonoidAlgebra k (Fin r → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin r → ℤ)) <| by
    rw [map_laurentAut, laurentRelationIdeal_smith]
    change _ = Ideal.map (pullback k (↑Q⁻¹ : Matrix (Fin r) (Fin r) ℤ)).toRingHom
      (Ideal.map (pullback k (Q : Matrix (Fin r) (Fin r) ℤ)).toRingHom _)
    have hid : (pullback k (↑Q⁻¹ : Matrix (Fin r) (Fin r) ℤ)).toRingHom.comp
        (pullback k (Q : Matrix (Fin r) (Fin r) ℤ)).toRingHom = RingHom.id _ := by
      refine RingHom.ext fun x ↦ ?_
      change pullback k _ (pullback k _ x) = x
      rw [← laurentAut_apply, ← laurentAut_apply, laurentAut_inv_apply_laurentAut]
    rw [Ideal.map_map, hid, Ideal.map_id]

/-- The length-zero quotients of `PAQ` and `A` have the same rank. -/
theorem finrank_laurentFactor_smith (P Q : GL (Fin r) ℤ) (A : Matrix (Fin r) (Fin r) ℤ) :
    Module.finrank k (AddMonoidAlgebra k (Fin r → ℤ) ⧸ laurentRelationIdeal k (P.val * A * Q.val)) =
      Module.finrank k (AddMonoidAlgebra k (Fin r → ℤ) ⧸ laurentRelationIdeal k A) :=
  (smithQuotientEquiv k P Q A).toLinearEquiv.finrank_eq

end Compatibility

section Free

variable {H G : Type*} [AddCommGroup H] [AddCommGroup G] {N : AddSubgroup G} {φ : H →+ G}

/-- Every element of `G` lies in the coset of `N` represented by its image under a section of
the projection `G → G ⧸ N`. -/
theorem neg_section_add_mem {s : G ⧸ N → G} (hs : ∀ c, (s c : G ⧸ N) = c) (g : G) :
    -s g + g ∈ N :=
  QuotientAddGroup.eq.1 (hs g)

variable (hφ : Function.Injective φ) (hN : ∀ x, x ∈ N ↔ ∃ h, φ h = x) (s : G ⧸ N → G)
  (hs : ∀ c, (s c : G ⧸ N) = c)

/-- The decomposition of `G` into the cosets of `N = φ(H)`, for an injective homomorphism
`φ : H → G` and a section `s` of the projection `G → G ⧸ N`:
`g ↦ (g + N, φ⁻¹(g - s(g + N)))`, with inverse `(c, h) ↦ s c + φ h`. -/
def cosetEquiv : G ≃ (G ⧸ N) × H where
  toFun g := ((g : G ⧸ N), Classical.choose ((hN _).1 (neg_section_add_mem hs g)))
  invFun p := s p.1 + φ p.2
  left_inv g := by
    dsimp only
    rw [Classical.choose_spec ((hN _).1 (neg_section_add_mem hs g)), add_neg_cancel_left]
  right_inv p := by
    obtain ⟨c, h⟩ := p
    have hc : ((s c + φ h : G) : G ⧸ N) = c := by
      rw [QuotientAddGroup.mk_add, hs, (QuotientAddGroup.eq_zero_iff _).2 ((hN _).2 ⟨h, rfl⟩),
        add_zero]
    refine Prod.ext hc (hφ ?_)
    dsimp only
    rw [Classical.choose_spec ((hN _).1 (neg_section_add_mem hs (s c + φ h))), hc,
      neg_add_cancel_left]

/-- The inverse of `cosetEquiv`. -/
theorem cosetEquiv_symm_apply (p : (G ⧸ N) × H) :
    (cosetEquiv hφ hN s hs).symm p = s p.1 + φ p.2 :=
  rfl

/-- The first component of `cosetEquiv` is the projection. -/
theorem cosetEquiv_apply_fst (g : G) : (cosetEquiv hφ hN s hs g).1 = g :=
  rfl

/-- `cosetEquiv` is equivariant for the translation action of `H`: translating by `φ h` keeps
the coset and adds `h` to the second component. -/
theorem cosetEquiv_add (h : H) (g : G) :
    cosetEquiv hφ hN s hs (φ h + g) =
      ((cosetEquiv hφ hN s hs g).1, h + (cosetEquiv hφ hN s hs g).2) := by
  rw [← Equiv.eq_symm_apply, cosetEquiv_symm_apply, map_add]
  conv_lhs => rw [← (cosetEquiv hφ hN s hs).symm_apply_apply g, cosetEquiv_symm_apply]
  abel

/-- `cosetEquiv` sends a representative to its coset and `0`. -/
theorem cosetEquiv_section (c : G ⧸ N) : cosetEquiv hφ hN s hs (s c) = (c, 0) := by
  rw [← Equiv.eq_symm_apply, cosetEquiv_symm_apply, map_zero, add_zero]

end Free

section RestrictedFree

variable (k : Type*) [CommRing k] {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0)
  (s : CokerTranspose A → (Fin r → ℤ)) (hs : ∀ c, (s c : CokerTranspose A) = c)

/-- The decomposition of `ℤ^r` into the cosets of `Aᵀ ℤ^r`, for a choice `s` of representatives:
`v = s(c) + Aᵀ w`. -/
abbrev laurentCosetEquiv : (Fin r → ℤ) ≃ CokerTranspose A × (Fin r → ℤ) :=
  cosetEquiv (φ := (exponentMap A).toAddMonoidHom) (fun _ _ h ↦ exponentMap_injective hA h)
    (fun _ ↦ Iff.rfl) s hs

/-- A representative `s(c)` decomposes as `s(c) + Aᵀ 0`. -/
theorem laurentCosetEquiv_section (c : CokerTranspose A) :
    laurentCosetEquiv hA s hs (s c) = (c, 0) :=
  cosetEquiv_section _ _ _ _ c

/-- Translating by `Aᵀ w` keeps the coset and adds `w` to the second component. -/
theorem laurentCosetEquiv_add (w v : Fin r → ℤ) :
    laurentCosetEquiv hA s hs (exponentMap A w + v) =
      ((laurentCosetEquiv hA s hs v).1, w + (laurentCosetEquiv hA s hs v).2) :=
  cosetEquiv_add _ _ _ _ w v

/-- The `k`-linear isomorphism `k[ℤ^r] ≃ ⊕_{c ∈ ℤ^r ⧸ Aᵀ ℤ^r} k[ℤ^r]` sending `t^{s(c) + Aᵀ w}`
to `t^w` in the summand of `c`. -/
def restrictedReprAux :
    AddMonoidAlgebra k (Fin r → ℤ) ≃ₗ[k] (CokerTranspose A →₀ AddMonoidAlgebra k (Fin r → ℤ)) :=
  (AddMonoidAlgebra.coeffLinearEquiv k).trans <|
    (Finsupp.domLCongr (laurentCosetEquiv hA s hs)).trans <|
      (Finsupp.curryLinearEquiv k).trans
        (Finsupp.mapRange.linearEquiv (AddMonoidAlgebra.coeffLinearEquiv k).symm)

/-- `restrictedReprAux` on a monomial. -/
theorem restrictedReprAux_single (v : Fin r → ℤ) (b : k) :
    restrictedReprAux k hA s hs (single v b) =
      Finsupp.single (laurentCosetEquiv hA s hs v).1
        (single (laurentCosetEquiv hA s hs v).2 b) := by
  simp [restrictedReprAux, Finsupp.curry_single, AddMonoidAlgebra.coeff_single]

/-- `restrictedReprAux` is linear for the action of `k[ℤ^r]` through the pullback `[A]^*`. -/
theorem restrictedReprAux_pullback_mul (x m : AddMonoidAlgebra k (Fin r → ℤ)) :
    restrictedReprAux k hA s hs (pullback k A x * m) = x • restrictedReprAux k hA s hs m := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, add_mul, map_add, hx, hy, add_smul]
  | single w a =>
    induction m using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add m n hm hn => rw [mul_add, map_add, hm, hn, map_add, smul_add]
    | single v b =>
      rw [pullback_single, single_mul_single, restrictedReprAux_single,
        restrictedReprAux_single, Finsupp.smul_single, smul_eq_mul, single_mul_single,
        laurentCosetEquiv_add]

/-- The isomorphism of `k[ℤ^r]`-modules `k[ℤ^r]_{[A]^*} ≃ ⊕_{c ∈ ℤ^r ⧸ Aᵀ ℤ^r} k[ℤ^r]`. -/
def restrictedRepr :
    RestrictedLaurentAlgebra k A ≃ₗ[AddMonoidAlgebra k (Fin r → ℤ)]
      (CokerTranspose A →₀ AddMonoidAlgebra k (Fin r → ℤ)) where
  toFun m := restrictedReprAux k hA s hs m
  invFun := (restrictedReprAux k hA s hs).symm
  left_inv := (restrictedReprAux k hA s hs).left_inv
  right_inv := (restrictedReprAux k hA s hs).right_inv
  map_add' := map_add _
  map_smul' := restrictedReprAux_pullback_mul k hA s hs

/-- **The restricted Laurent factor is free** (F l.≈4052-4054). If `det A ≠ 0`, the module
`k[ℤ^r]_{[A]^*}` is free over `k[ℤ^r]`, with basis the monomials `t^{s(c)}` of a set of
representatives of `ℤ^r ⧸ Aᵀ ℤ^r`. -/
def restrictedBasis :
    Module.Basis (CokerTranspose A) (AddMonoidAlgebra k (Fin r → ℤ))
      (RestrictedLaurentAlgebra k A) :=
  Module.Basis.ofRepr (restrictedRepr k hA s hs)

/-- The basis vector of `restrictedBasis` at `c` is the monomial `t^{s(c)}`. -/
theorem restrictedBasis_apply (c : CokerTranspose A) :
    restrictedBasis k hA s hs c = (single (s c) 1 : AddMonoidAlgebra k (Fin r → ℤ)) := by
  rw [restrictedBasis, Module.Basis.coe_ofRepr]
  dsimp only
  refine (restrictedRepr k hA s hs).injective ?_
  rw [LinearEquiv.apply_symm_apply]
  change _ = restrictedReprAux k hA s hs (single (s c) 1)
  rw [restrictedReprAux_single, laurentCosetEquiv_section, AddMonoidAlgebra.one_def]

variable {k} in
/-- If `det A ≠ 0`, the module `k[ℤ^r]_{[A]^*}` is free over `k[ℤ^r]`. -/
theorem free_restrictedLaurentAlgebra (hA : A.det ≠ 0) :
    Module.Free (AddMonoidAlgebra k (Fin r → ℤ)) (RestrictedLaurentAlgebra k A) :=
  .of_basis (restrictedBasis k hA Quotient.out QuotientAddGroup.out_eq')

variable {k} in
/-- If `det A ≠ 0`, the module `k[ℤ^r]_{[A]^*}` is flat over `k[ℤ^r]`, so
`Tor^{k[ℤ^r]}(k[ℤ^r]_{[A]^*}, -)` vanishes in positive length (F l.≈4054). -/
theorem flat_restrictedLaurentAlgebra (hA : A.det ≠ 0) :
    Module.Flat (AddMonoidAlgebra k (Fin r → ℤ)) (RestrictedLaurentAlgebra k A) :=
  have := free_restrictedLaurentAlgebra (k := k) hA
  inferInstance

variable {k} in
/-- If `det A ≠ 0`, the module `k[ℤ^r]_{[A]^*}` has rank `|det A|` over `k[ℤ^r]`. -/
theorem finrank_restrictedLaurentAlgebra [Nontrivial k] (hA : A.det ≠ 0) :
    Module.finrank (AddMonoidAlgebra k (Fin r → ℤ)) (RestrictedLaurentAlgebra k A) =
      A.det.natAbs := by
  rw [Module.finrank_eq_nat_card_basis (restrictedBasis k hA Quotient.out
    QuotientAddGroup.out_eq'), natCard_cokerTranspose hA]

end RestrictedFree

section Diagonal

variable (k : Type*) [CommRing k] {r : ℕ} (d : Fin r → ℕ)

/-- The diagonal Smith form `diag(d₁, …, d_r)`. -/
abbrev smithDiagonal : Matrix (Fin r) (Fin r) ℤ := Matrix.diagonal fun i ↦ (d i : ℤ)

/-- `|det diag(d₁, …, d_r)| = ∏ᵢ dᵢ`. -/
theorem natAbs_det_smithDiagonal : (smithDiagonal d).det.natAbs = ∏ i, d i := by
  rw [Matrix.det_diagonal, ← Nat.cast_prod, Int.natAbs_natCast]

variable {d}

/-- If all `dᵢ > 0`, then `det diag(d₁, …, d_r) ≠ 0`. -/
theorem det_smithDiagonal_ne_zero (hd : ∀ i, d i ≠ 0) : (smithDiagonal d).det ≠ 0 := by
  rw [← Int.natAbs_ne_zero, natAbs_det_smithDiagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ ↦ hd i

/-- The pullback on exponents for the diagonal Smith form multiplies the `i`th exponent by
`dᵢ`: on the `i`th factor, `t ↦ t^{dᵢ}` (F l.≈4051-4052). -/
theorem exponentMap_smithDiagonal_apply (v : Fin r → ℤ) (i : Fin r) :
    exponentMap (smithDiagonal d) v i = d i * v i := by
  simp [exponentMap_apply, Matrix.mulVec_diagonal]

variable (d)

/-- The exponent vector `(e₁, …, e_r)` of the monomial `t₁^{e₁} ⋯ t_r^{e_r}`, `0 ≤ eᵢ < dᵢ`. -/
def diagonalExponent (e : (i : Fin r) → Fin (d i)) : Fin r → ℤ := fun i ↦ (e i : ℤ)

/-- The class of `diagonalExponent d e` in `ℤ^r ⧸ diag(d) ℤ^r`. -/
def diagonalClass (e : (i : Fin r) → Fin (d i)) : CokerTranspose (smithDiagonal d) :=
  (diagonalExponent d e : Fin r → ℤ)

/-- The exponent vectors with `0 ≤ eᵢ < dᵢ` have distinct classes. -/
theorem diagonalClass_injective : Function.Injective (diagonalClass d) := by
  intro e e' h
  rw [diagonalClass, diagonalClass, QuotientAddGroup.eq] at h
  obtain ⟨v, hv⟩ := h
  funext i
  have h0 : (d i : ℤ) * v i = -(e i : ℤ) + e' i := by
    have := congr_fun hv i
    rw [exponentMap_smithDiagonal_apply] at this
    simpa [diagonalExponent] using this
  have hi := (e i).isLt
  have hj := (e' i).isLt
  ext
  rcases lt_trichotomy (v i) 0 with h1 | h1 | h1
  · nlinarith
  · rw [h1] at h0; omega
  · nlinarith

/-- If all `dᵢ > 0`, the exponent vectors with `0 ≤ eᵢ < dᵢ` represent `ℤ^r ⧸ diag(d) ℤ^r`. -/
theorem diagonalClass_bijective (hd : ∀ i, d i ≠ 0) : Function.Bijective (diagonalClass d) := by
  have : Finite (CokerTranspose (smithDiagonal d)) :=
    finite_cokerTranspose (det_smithDiagonal_ne_zero hd)
  refine (diagonalClass_injective d).bijective_of_nat_card_le ?_
  rw [natCard_cokerTranspose (det_smithDiagonal_ne_zero hd), natAbs_det_smithDiagonal,
    Nat.card_pi]
  simp

/-- The bijection `∏ᵢ {0, …, dᵢ - 1} ≃ ℤ^r ⧸ diag(d) ℤ^r`. -/
def diagonalEquiv (hd : ∀ i, d i ≠ 0) :
    ((i : Fin r) → Fin (d i)) ≃ CokerTranspose (smithDiagonal d) :=
  Equiv.ofBijective _ (diagonalClass_bijective d hd)

/-- `diagonalEquiv` sends `e` to the class of `diagonalExponent d e`. -/
theorem diagonalEquiv_apply (hd : ∀ i, d i ≠ 0) (e : (i : Fin r) → Fin (d i)) :
    diagonalEquiv d hd e = (diagonalExponent d e : CokerTranspose (smithDiagonal d)) := by
  rw [diagonalEquiv, Equiv.ofBijective_apply, diagonalClass]

/-- `diagonalExponent` composed with the inverse of `diagonalEquiv` is a section of the
projection `ℤ^r → ℤ^r ⧸ diag(d) ℤ^r`. -/
theorem diagonalExponent_diagonalEquiv_symm (hd : ∀ i, d i ≠ 0)
    (c : CokerTranspose (smithDiagonal d)) :
    (diagonalExponent d ((diagonalEquiv d hd).symm c) : CokerTranspose (smithDiagonal d)) = c := by
  rw [← diagonalEquiv_apply d hd, Equiv.apply_symm_apply]

/-- **The free Laurent factor of the Smith form** (F l.≈4051-4054). If all `dᵢ > 0`, the module
`k[ℤ^r]_{[d]^*}`, i.e. `k[ℤ^r]` over itself via `tᵢ ↦ tᵢ^{dᵢ}`, is free with basis the
monomials `t₁^{e₁} ⋯ t_r^{e_r}`, `0 ≤ eᵢ < dᵢ`: on the `i`th factor the basis is
`1, t, …, t^{dᵢ-1}`. -/
def restrictedDiagonalBasis (hd : ∀ i, d i ≠ 0) :
    Module.Basis ((i : Fin r) → Fin (d i)) (AddMonoidAlgebra k (Fin r → ℤ))
      (RestrictedLaurentAlgebra k (smithDiagonal d)) :=
  (restrictedBasis k (det_smithDiagonal_ne_zero hd)
      (fun c ↦ diagonalExponent d ((diagonalEquiv d hd).symm c))
      (diagonalExponent_diagonalEquiv_symm d hd)).reindex
    (diagonalEquiv d hd).symm

/-- The vector of `restrictedDiagonalBasis` at `e` is the monomial `t₁^{e₁} ⋯ t_r^{e_r}`. -/
theorem restrictedDiagonalBasis_apply (hd : ∀ i, d i ≠ 0) (e : (i : Fin r) → Fin (d i)) :
    restrictedDiagonalBasis k d hd e =
      (single (diagonalExponent d e) 1 : AddMonoidAlgebra k (Fin r → ℤ)) := by
  rw [restrictedDiagonalBasis, Module.Basis.reindex_apply, Equiv.symm_symm,
    restrictedBasis_apply]
  simp only [Equiv.symm_apply_apply]
  rfl

/-- **Length zero for the Smith form** (F l.≈4052-4055). If all `dᵢ > 0`, the monomials
`t₁^{e₁} ⋯ t_r^{e_r}`, `0 ≤ eᵢ < dᵢ`, form a basis of `k[ℤ^r] ⧸ (tᵢ^{dᵢ} - 1)ᵢ`. -/
def diagonalBasis (hd : ∀ i, d i ≠ 0) :
    Module.Basis ((i : Fin r) → Fin (d i)) k
      (AddMonoidAlgebra k (Fin r → ℤ) ⧸ laurentRelationIdeal k (smithDiagonal d)) :=
  (laurentBasis k _).reindex (diagonalEquiv d hd).symm

/-- The vector of `diagonalBasis` at `e` is the class of `t₁^{e₁} ⋯ t_r^{e_r}`. -/
theorem diagonalBasis_apply (hd : ∀ i, d i ≠ 0) (e : (i : Fin r) → Fin (d i)) :
    diagonalBasis k d hd e = Ideal.Quotient.mk _ (single (diagonalExponent d e) (1 : k)) := by
  rw [diagonalBasis, Module.Basis.reindex_apply, Equiv.symm_symm, diagonalEquiv_apply,
    laurentBasis_mk]

/-- If all `dᵢ > 0`, the length-zero quotient for the Smith form has rank `∏ᵢ dᵢ`
(F l.≈4054-4055). -/
theorem finrank_laurentFactor_diagonal [Nontrivial k] (hd : ∀ i, d i ≠ 0) :
    Module.finrank k
      (AddMonoidAlgebra k (Fin r → ℤ) ⧸ laurentRelationIdeal k (smithDiagonal d)) = ∏ i, d i := by
  rw [Module.finrank_eq_card_basis (diagonalBasis k d hd), Fintype.card_pi]
  simp

/-- **The rank in length zero** (F l.≈4054-4055). If `A = P · diag(d₁, …, d_r) · Q` with
`P, Q ∈ GL_r(ℤ)` and all `dᵢ > 0`, the length-zero quotient for `A` has rank `∏ᵢ dᵢ`. -/
theorem finrank_laurentFactor_of_smith [Nontrivial k] (hd : ∀ i, d i ≠ 0)
    (P Q : Matrix.GeneralLinearGroup (Fin r) ℤ) :
    Module.finrank k
      (AddMonoidAlgebra k (Fin r → ℤ) ⧸ laurentRelationIdeal k (P.val * smithDiagonal d * Q.val)) =
        ∏ i, d i := by
  rw [finrank_laurentFactor_smith, finrank_laurentFactor_diagonal k d hd]

end Diagonal

end ExoticS4.LoopSurgery
