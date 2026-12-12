/-
Paper F, Theorem 6.1: the integral surface classes of the marked surgery cut.
-/
module

public import Mathlib
public import ExoticS4.Paper.LoopSurgery.LaurentFactor

/-!
# Surface classes of the marked surgery cut (F l.≈4065-4082)

At the end of the proof of Theorem F:6.1 (F l.≈4065-4082) the length-zero classes, indexed by
`ℤ^r ⧸ Aᵀ ℤ^r` (`CokerTranspose A`), are identified with the integral surface classes `H₂(W)` of
the surgered manifold `W`. Let `N` be the complement in `J_r` of open tubular neighborhoods of the
surgery circles. The paper argues:

* excision identifies `H₃(J_r) → H₃(J_r, N)` with `Aᵀ : ℤ^r → ℤ^r`, and since `H₂(J_r) = 0` the
  meridian spheres give `H₂(N) = coker Aᵀ`;
* in the Mayer–Vietoris sequence of `W = N ∪ caps`, each boundary meridian maps isomorphically to
  the `H₂` of its cap, and the longitude map into `H₁(N) = H₁(J_r)` is `A`, which is injective;
  hence `H₂(N) ≅ H₂(W)`.

This file proves the algebraic content of this argument, with all homology groups replaced by
abstract abelian groups and the relevant segments of the long exact sequences by exactness
hypotheses (`Function.Exact`).

* `cokerEquivOfMulMul`: unimodular row and column changes do not change the cokernel of a square
  matrix.
* `exists_eq_mul_diagonal_mul`: Smith normal form, `A = P * diagonal a * Q` with `P`, `Q`
  invertible, for an integer matrix with `det A ≠ 0`.
* `cokerEquivCokerTranspose`: hence `ℤ^r ⧸ A ℤ^r ≃+ ℤ^r ⧸ Aᵀ ℤ^r`.
* `meridianSphereEquiv`: the exact sequence `H₃(J_r) → H₃(J_r, N) → H₂(N) → H₂(J_r) = 0` gives
  `coker Aᵀ ≃+ H₂(N)`, sending the `j`th generator to the `j`th meridian sphere.
* `bijective_of_mayerVietoris`: the Mayer–Vietoris chase.
* `surfaceClassEquiv`, `natCard_surfaceClasses`: `coker Aᵀ ≃+ H₂(W)`, so `H₂(W)` has `|det A|`
  elements.

**Scope.** Not formalized here: the manifolds `J_r`, `N`, `W`, their homology, excision, the
Mayer–Vietoris sequence, and the computation of the maps in these sequences (the excision map as
`Aᵀ`, the longitude map as `A`, the meridians mapping onto the `H₂` of the caps). These enter only
as hypotheses. The identification of the products of dotted meridian spheres with these classes
(F l.≈4080) is not formalized either.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.LoopSurgery

open scoped Matrix

section Unimodular

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The column space of `P * M * Q` is the image of the column space of `M` under `P`, for
invertible `Q`. -/
theorem range_mulVecLin_mul_mul (M : Matrix n n R) (P Q : (Matrix n n R)ˣ) :
    LinearMap.range ((P : Matrix n n R) * M * Q).mulVecLin =
      (LinearMap.range M.mulVecLin).map (P : Matrix n n R).mulVecLin := by
  have hQ : LinearMap.range (Q : Matrix n n R).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.2 fun v ↦ ⟨(↑Q⁻¹ : Matrix n n R) *ᵥ v, by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]⟩
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ hQ, Matrix.mulVecLin_mul,
    LinearMap.range_comp]

/-- Unimodular row and column changes do not change the cokernel of a square matrix:
`R^n ⧸ (P M Q) R^n ≃ R^n ⧸ M R^n` for invertible `P` and `Q`. -/
def cokerEquivOfMulMul (M : Matrix n n R) (P Q : (Matrix n n R)ˣ) :
    ((n → R) ⧸ LinearMap.range ((P : Matrix n n R) * M * Q).mulVecLin) ≃ₗ[R]
      (n → R) ⧸ LinearMap.range M.mulVecLin :=
  (Submodule.Quotient.equiv _ _ (Matrix.toLinearEquiv' (P : Matrix n n R) P.invertible)
    (range_mulVecLin_mul_mul M P Q).symm).symm

/-- The transpose of an invertible matrix, as a unit. -/
def transposeUnit (P : (Matrix n n R)ˣ) : (Matrix n n R)ˣ where
  val := (P : Matrix n n R)ᵀ
  inv := (↑P⁻¹ : Matrix n n R)ᵀ
  val_inv := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

@[simp]
theorem coe_transposeUnit (P : (Matrix n n R)ˣ) :
    (transposeUnit P : Matrix n n R) = (P : Matrix n n R)ᵀ :=
  rfl

end Unimodular

section Smith

variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}

/-- **Smith normal form** of an integer matrix with nonzero determinant: `A = P * diagonal a * Q`
with `P` and `Q` invertible over `ℤ`. The diagonal entries are the Smith coefficients of the
column lattice `A ℤ^r ⊆ ℤ^r`. -/
theorem exists_eq_mul_diagonal_mul (hA : A.det ≠ 0) :
    ∃ (P Q : (Matrix (Fin r) (Fin r) ℤ)ˣ) (a : Fin r → ℤ),
      A = (P : Matrix (Fin r) (Fin r) ℤ) * Matrix.diagonal a * Q := by
  have hf : Function.Injective A.mulVecLin := (injective_iff_map_eq_zero _).2 fun _ hv ↦
    Matrix.eq_zero_of_mulVec_eq_zero hA hv
  have h := LinearMap.finrank_range_of_inj hf
  let b := Pi.basisFun ℤ (Fin r)
  let b' := Submodule.smithNormalFormTopBasis b h
  let a := Submodule.smithNormalFormCoeffs b h
  let e := LinearEquiv.ofInjective _ hf
  let c := (Submodule.smithNormalFormBotBasis b h).map e.symm
  have hc : ∀ i, A *ᵥ c i = a i • b' i := fun i ↦ by
    have := Submodule.smithNormalFormBotBasis_def b h i
    rw [← e.apply_symm_apply (Submodule.smithNormalFormBotBasis b h i)] at this
    exact this
  let := b.invertibleToMatrix b'
  let := b.invertibleToMatrix c
  let P := unitOfInvertible (b.toMatrix b')
  let C := unitOfInvertible (b.toMatrix c)
  have hAC : A * (C : Matrix (Fin r) (Fin r) ℤ) = (P : Matrix (Fin r) (Fin r) ℤ) *
      Matrix.diagonal a := by
    ext k i
    have := congrFun (hc i) k
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [Matrix.mul_diagonal]
    simpa [P, C, Matrix.mul_apply, Module.Basis.toMatrix_apply, b, mul_comm] using this
  refine ⟨P, C⁻¹, a, ?_⟩
  rw [← hAC, mul_assoc, Units.mul_inv, mul_one]

/-- If `det A ≠ 0`, the cokernel of `A` is isomorphic to the cokernel of its transpose:
`ℤ^r ⧸ A ℤ^r ≃+ ℤ^r ⧸ Aᵀ ℤ^r`. Both are isomorphic to the cokernel of the Smith normal form of
`A`, which is diagonal. -/
def cokerEquivCokerTranspose (hA : A.det ≠ 0) :
    (Fin r → ℤ) ⧸ (LinearMap.range A.mulVecLin).toAddSubgroup ≃+ CokerTranspose A :=
  let P := (exists_eq_mul_diagonal_mul hA).choose
  let Q := (exists_eq_mul_diagonal_mul hA).choose_spec.choose
  let a := (exists_eq_mul_diagonal_mul hA).choose_spec.choose_spec.choose
  have hPQ : A = (P : Matrix (Fin r) (Fin r) ℤ) * Matrix.diagonal a * Q :=
    (exists_eq_mul_diagonal_mul hA).choose_spec.choose_spec.choose_spec
  have hT : Aᵀ = (transposeUnit Q : Matrix (Fin r) (Fin r) ℤ) * Matrix.diagonal a *
      transposeUnit P := by
    rw [hPQ, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
      coe_transposeUnit, coe_transposeUnit, mul_assoc]
  let e₁ := (Submodule.quotEquivOfEq _ _ (by rw [hPQ])).trans
    (cokerEquivOfMulMul (Matrix.diagonal a) P Q)
  let e₂ := (Submodule.quotEquivOfEq _ _ (by rw [relationLattice, exponentMap, hT])).trans
    (cokerEquivOfMulMul (Matrix.diagonal a) (transposeUnit Q) (transposeUnit P))
  (e₁.trans e₂.symm).toAddEquiv

/-- If `det A ≠ 0`, the cokernel `ℤ^r ⧸ A ℤ^r` has `|det A|` elements. -/
theorem natCard_coker (hA : A.det ≠ 0) :
    Nat.card ((Fin r → ℤ) ⧸ (LinearMap.range A.mulVecLin).toAddSubgroup) = A.det.natAbs := by
  rw [Nat.card_congr (cokerEquivCokerTranspose hA).toEquiv, natCard_cokerTranspose hA]

end Smith

section Exact

variable {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
variable {P H₂N H₂J : Type*} [AddCommGroup P] [AddCommGroup H₂N] [AddCommGroup H₂J]

/-- The second homology of the complement `N` of the surgery circles (F l.≈4075-4077).

Let `P = H₃(J_r)`, `ℤ^r = H₃(J_r, N)` (by excision, one generator for each surgery circle),
`H₂N = H₂(N)` and `H₂J = H₂(J_r) = 0`, with the exact sequence of the pair
`P →ι ℤ^r →d H₂N →ρ H₂J`. If, in coordinates `eP : ℤ^r ≃+ P`, the map `ι` is `Aᵀ`
(intersection with the loops), then `d` induces `ℤ^r ⧸ Aᵀ ℤ^r ≃+ H₂(N)`, sending the `j`th
generator to the `j`th meridian sphere `d eⱼ` (`meridianSphereEquiv_mk`). -/
def meridianSphereEquiv (eP : (Fin r → ℤ) ≃+ P) (ι : P →+ (Fin r → ℤ))
    (d : (Fin r → ℤ) →+ H₂N) (ρ : H₂N →+ H₂J) (hι : ∀ v, ι (eP v) = Aᵀ *ᵥ v)
    (h₁ : Function.Exact ι d) (h₂ : Function.Exact d ρ) [Subsingleton H₂J] :
    CokerTranspose A ≃+ H₂N :=
  have hker : d.ker = (relationLattice A).toAddSubgroup := by
    rw [h₁.addMonoidHom_ker_eq]
    ext x
    simp only [AddMonoidHom.mem_range, Submodule.mem_toAddSubgroup, relationLattice,
      LinearMap.mem_range, exponentMap, Matrix.mulVecLin_apply]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨eP.symm y, by rw [← hι, eP.apply_symm_apply, hy]⟩,
      fun ⟨v, hv⟩ ↦ ⟨eP v, by rw [hι, hv]⟩⟩
  have hd : Function.Surjective d := fun y ↦ (h₂ y).1 (Subsingleton.elim _ _)
  (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective d hd)

@[simp]
theorem meridianSphereEquiv_mk (eP : (Fin r → ℤ) ≃+ P) (ι : P →+ (Fin r → ℤ))
    (d : (Fin r → ℤ) →+ H₂N) (ρ : H₂N →+ H₂J) (hι : ∀ v, ι (eP v) = Aᵀ *ᵥ v)
    (h₁ : Function.Exact ι d) (h₂ : Function.Exact d ρ) [Subsingleton H₂J] (v : Fin r → ℤ) :
    meridianSphereEquiv A eP ι d ρ hι h₁ h₂ (v : CokerTranspose A) = d v :=
  rfl

variable {T₂ N₂ C₂ W₂ T₁ N₁ C₁ : Type*} [AddCommGroup T₂] [AddCommGroup N₂] [AddCommGroup C₂]
  [AddCommGroup W₂] [AddCommGroup T₁] [AddCommGroup N₁] [AddCommGroup C₁]

/-- **The Mayer–Vietoris chase** for `W = N ∪ caps` (F l.≈4078-4082).

The groups are `T₂ = H₂(∂N)`, `N₂ = H₂(N)`, `C₂ = H₂(caps)`, `W₂ = H₂(W)`, `T₁ = H₁(∂N)`,
`N₁ = H₁(N)`, `C₁ = H₁(caps)`, with the Mayer–Vietoris segment
`T₂ →α N₂ × C₂ →β W₂ →δ T₁ →γ N₁ × C₁` (any sign convention). If the boundary meridians map
isomorphically to the `H₂` of the caps (`Prod.snd ∘ α` bijective) and the longitude map into
`H₁(N)` is injective (`Prod.fst ∘ γ` injective), then `x ↦ β (x, 0)`, the map `H₂(N) → H₂(W)`
induced by the inclusion, is bijective. -/
theorem bijective_of_mayerVietoris (α : T₂ →+ N₂ × C₂) (β : N₂ × C₂ →+ W₂) (δ : W₂ →+ T₁)
    (γ : T₁ →+ N₁ × C₁) (hαβ : Function.Exact α β) (hβδ : Function.Exact β δ)
    (hδγ : Function.Exact δ γ) (hcap : Function.Bijective fun t ↦ (α t).2)
    (hlong : Function.Injective fun t ↦ (γ t).1) :
    Function.Bijective (β.comp (AddMonoidHom.inl N₂ C₂)) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨t, ht⟩ := (hαβ (x, 0)).1 hx
    have ht0 : t = 0 := hcap.1 (by simp [ht])
    simpa [ht0] using (congrArg Prod.fst ht).symm
  · intro w
    have hδ : δ w = 0 := hlong (by
      simp [hδγ.apply_apply_eq_zero])
    obtain ⟨⟨x, y⟩, hxy⟩ := (hβδ w).1 hδ
    obtain ⟨t, ht⟩ := hcap.2 y
    refine ⟨x - (α t).1, ?_⟩
    have hβα : β (α t) = 0 := hαβ.apply_apply_eq_zero t
    have hαt : α t = ((α t).1, y) := Prod.ext rfl ht
    rw [hαt] at hβα
    rw [AddMonoidHom.comp_apply, AddMonoidHom.inl_apply, ← hxy,
      show ((x - (α t).1, 0) : N₂ × C₂) = (x, y) - ((α t).1, y) by ext <;> simp,
      map_sub, hβα, sub_zero]

/-- **The surface classes of the marked surgery cut** (F l.≈4065-4082): `H₂(W) ≃+ ℤ^r ⧸ Aᵀ ℤ^r`.

The hypotheses are those of `meridianSphereEquiv` (computing `H₂(N)`) and of
`bijective_of_mayerVietoris` (comparing `H₂(N)` with `H₂(W)`), where the longitude map is given in
coordinates `eT₁ : ℤ^r ≃+ H₁(∂N)` as `A` followed by an injective map `μ : ℤ^r →+ H₁(N)` (the
paper's `H₁(N) = H₁(J_r) = ℤ^r`). Since `det A ≠ 0`, the longitude map is injective. The `j`th
generator is sent to the image in `H₂(W)` of the `j`th meridian sphere. -/
def surfaceClassEquiv (hA : A.det ≠ 0) (eP : (Fin r → ℤ) ≃+ P) (ι : P →+ (Fin r → ℤ))
    (d : (Fin r → ℤ) →+ N₂) (ρ : N₂ →+ H₂J) (hι : ∀ v, ι (eP v) = Aᵀ *ᵥ v)
    (h₁ : Function.Exact ι d) (h₂ : Function.Exact d ρ) [Subsingleton H₂J]
    (α : T₂ →+ N₂ × C₂) (β : N₂ × C₂ →+ W₂) (δ : W₂ →+ T₁) (γ : T₁ →+ N₁ × C₁)
    (hαβ : Function.Exact α β) (hβδ : Function.Exact β δ) (hδγ : Function.Exact δ γ)
    (hcap : Function.Bijective fun t ↦ (α t).2) (eT₁ : (Fin r → ℤ) ≃+ T₁) (μ : (Fin r → ℤ) →+ N₁)
    (hμ : Function.Injective μ) (hγ : ∀ v, (γ (eT₁ v)).1 = μ (A *ᵥ v)) :
    CokerTranspose A ≃+ W₂ :=
  have hlong : Function.Injective fun t ↦ (γ t).1 := by
    have hA' : Function.Injective (A *ᵥ ·) := (injective_iff_map_eq_zero
      A.mulVecLin.toAddMonoidHom).2 fun _ hv ↦ Matrix.eq_zero_of_mulVec_eq_zero hA hv
    intro s t hst
    apply eT₁.symm.injective
    apply hA'
    apply hμ
    simpa only [← hγ, AddEquiv.apply_symm_apply] using hst
  (meridianSphereEquiv A eP ι d ρ hι h₁ h₂).trans <| AddEquiv.ofBijective _ <|
    bijective_of_mayerVietoris α β δ γ hαβ hβδ hδγ hcap hlong

@[simp]
theorem surfaceClassEquiv_mk (hA : A.det ≠ 0) (eP : (Fin r → ℤ) ≃+ P) (ι : P →+ (Fin r → ℤ))
    (d : (Fin r → ℤ) →+ N₂) (ρ : N₂ →+ H₂J) (hι : ∀ v, ι (eP v) = Aᵀ *ᵥ v)
    (h₁ : Function.Exact ι d) (h₂ : Function.Exact d ρ) [Subsingleton H₂J]
    (α : T₂ →+ N₂ × C₂) (β : N₂ × C₂ →+ W₂) (δ : W₂ →+ T₁) (γ : T₁ →+ N₁ × C₁)
    (hαβ : Function.Exact α β) (hβδ : Function.Exact β δ) (hδγ : Function.Exact δ γ)
    (hcap : Function.Bijective fun t ↦ (α t).2) (eT₁ : (Fin r → ℤ) ≃+ T₁) (μ : (Fin r → ℤ) →+ N₁)
    (hμ : Function.Injective μ) (hγ : ∀ v, (γ (eT₁ v)).1 = μ (A *ᵥ v)) (v : Fin r → ℤ) :
    surfaceClassEquiv A hA eP ι d ρ hι h₁ h₂ α β δ γ hαβ hβδ hδγ hcap eT₁ μ hμ hγ
      (v : CokerTranspose A) = β (d v, 0) :=
  rfl

/-- Under the hypotheses of `surfaceClassEquiv`, `H₂(W)` has `|det A|` elements: one line for each
integral surface class (F l.≈4082). -/
theorem natCard_surfaceClasses (hA : A.det ≠ 0) (eP : (Fin r → ℤ) ≃+ P) (ι : P →+ (Fin r → ℤ))
    (d : (Fin r → ℤ) →+ N₂) (ρ : N₂ →+ H₂J) (hι : ∀ v, ι (eP v) = Aᵀ *ᵥ v)
    (h₁ : Function.Exact ι d) (h₂ : Function.Exact d ρ) [Subsingleton H₂J]
    (α : T₂ →+ N₂ × C₂) (β : N₂ × C₂ →+ W₂) (δ : W₂ →+ T₁) (γ : T₁ →+ N₁ × C₁)
    (hαβ : Function.Exact α β) (hβδ : Function.Exact β δ) (hδγ : Function.Exact δ γ)
    (hcap : Function.Bijective fun t ↦ (α t).2) (eT₁ : (Fin r → ℤ) ≃+ T₁) (μ : (Fin r → ℤ) →+ N₁)
    (hμ : Function.Injective μ) (hγ : ∀ v, (γ (eT₁ v)).1 = μ (A *ᵥ v)) :
    Nat.card W₂ = A.det.natAbs := by
  rw [← Nat.card_congr (surfaceClassEquiv A hA eP ι d ρ hι h₁ h₂ α β δ γ hαβ hβδ hδγ hcap eT₁ μ
    hμ hγ).toEquiv, natCard_cokerTranspose hA]

end Exact

end ExoticS4.LoopSurgery
