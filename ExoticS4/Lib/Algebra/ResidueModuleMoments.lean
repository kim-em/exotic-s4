/-
Lemma F:4.3 with coefficients in an arbitrary module: the moments determine the principal part.
-/
module

public import Mathlib
public import ExoticS4.Lib.Algebra.ResiduePairing

/-!
# Moments with coefficients in a module (Lemma F:4.3, F l.2424-2426, 2436-2442)

Let `R` be a commutative ring, `D : R[X]` monic, `a : ℕ`, `n = a·deg D` and `z : R`. For an
`R`-module `M`, the class of a numerator `F ∈ M[u]` modulo `D^a` lives in
`M[u]/D^a M[u] = R[u]/(D^a) ⊗_R M`. Lemma F:4.3 (F l.2424-2426) asserts that the `n` moments
`Res_D((u - z)^j f du)`, `0 ≤ j < n`, of `f = F/D^a` determine this class, and its proof
(F l.2436-2442) says: the residue pairing on `R[u]/(D^a)` is perfect, the polynomials
`(u - z)^j`, `0 ≤ j < n`, form a second basis by a unitriangular change, and "tensoring the
inverse of the pairing with `M` recovers `A` from the indicated moments. This proves the
assertion for arbitrary modules, including at a multiple root."

This file proves exactly that: the moment map
`R[u]/(D^a) ⊗_R M → M^n`, `A ↦ (Res_D((u - z)^j A))_{j < n}`, is bijective, with no hypothesis
on `R`, `M`, `z` or the multiplicities of the roots of `D`.

* `shiftedPowBasis`: the classes of `(u - z)^j`, `0 ≤ j < n`, form a basis of `R[u]/(D^a)`
  (F l.2439-2440).
* `residueMoments_bijective_scalar`: for `M = R`, the moment map
  `R[u]/(D^a) → R^n` is bijective (F l.2436-2441).
* `totalResidueCoeff`: the total residue with coefficients in `M`, the map
  `R[u]/(D^a) ⊗_R M → M` obtained by tensoring the last-coefficient functional with `M`.
* `residueMoments`: the moment map `R[u]/(D^a) ⊗_R M → (Fin n → M)`.
* `residueMoments_mk_tmul`: on `[F] ⊗ m` its `j`-th entry is `Res_D((u - z)^j F du) • m`.
* `residueMoments_bijective`: the moment map is bijective for every `R`-module `M`
  (F l.2424-2426, 2440-2442).
-/

@[expose] public section

namespace ExoticS4

open Polynomial TensorProduct

variable {R : Type*} [CommRing R]

/-- **Lemma F:4.3**, the shifted basis (F l.2439-2440: "The polynomials `(u - z_{i0})^j`,
`0 ≤ j < n`, give a second basis by unitriangular change"): for a monic `D`, `a : ℕ` and
`z : R`, the classes of `(u - z)^j`, `0 ≤ j < a·deg D`, form a basis of `R[u]/(D^a)`. -/
noncomputable def shiftedPowBasis (D : R[X]) (hD : D.Monic) (a : ℕ) (z : R) :
    Module.Basis (Fin (a * D.natDegree)) R (AdjoinRoot (D ^ a)) := by
  classical
  haveI := (hD.pow a).finite_adjoinRoot
  let b : Fin (a * D.natDegree) → AdjoinRoot (D ^ a) :=
    fun j => AdjoinRoot.mk (D ^ a) ((X - C z) ^ (j : ℕ))
  let L := Fintype.linearCombination R b
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, eq_top_iff]
    let pb := AdjoinRoot.powerBasis' (hD.pow a)
    rw [← pb.basis.span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hk : (k : ℕ) < a * D.natDegree := by
      have := k.isLt
      simp only [pb, AdjoinRoot.powerBasis'_dim, hD.natDegree_pow a] at this
      exact this
    rw [pb.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
    -- binomial expansion of `u^k = ((u - z) + z)^k`
    have hpoly : (X : R[X]) ^ (k : ℕ) = ∑ i ∈ Finset.range ((k : ℕ) + 1),
        C ((Nat.choose k i : R) * z ^ ((k : ℕ) - i)) * (X - C z) ^ i := by
      have h := add_pow (X - C z) (C z) (k : ℕ)
      rw [sub_add_cancel] at h
      rw [h]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [map_mul, map_pow, map_natCast]
      ring
    have hexp : (AdjoinRoot.root (D ^ a)) ^ (k : ℕ) =
        ∑ i ∈ Finset.range ((k : ℕ) + 1),
          ((Nat.choose k i : R) * z ^ ((k : ℕ) - i)) •
            AdjoinRoot.mk (D ^ a) ((X - C z) ^ i) := by
      rw [← AdjoinRoot.mk_X, ← map_pow, hpoly, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, AdjoinRoot.mk_C, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
    rw [hexp]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [Finset.mem_range] at hi
    exact ⟨⟨i, by omega⟩, rfl⟩
  have hbij : Function.Bijective L := by
    let e := ((AdjoinRoot.powerBasis' (hD.pow a)).basis.reindex
      (finCongr (hD.natDegree_pow a))).equivFun.symm
    exact OrzechProperty.bijective_of_surjective_of_injective e.toLinearMap L e.injective hsurj
  exact Module.Basis.ofEquivFun (LinearEquiv.ofBijective L hbij).symm

/-- The basis vectors of `shiftedPowBasis` are the classes of `(u - z)^j`. -/
@[simp] theorem shiftedPowBasis_apply (D : R[X]) (hD : D.Monic) (a : ℕ) (z : R)
    (j : Fin (a * D.natDegree)) :
    shiftedPowBasis D hD a z j = AdjoinRoot.mk (D ^ a) ((X - C z) ^ (j : ℕ)) := by
  classical
  simp [shiftedPowBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm,
    LinearEquiv.ofBijective_apply, Fintype.linearCombination_apply_single]

/-- **Lemma F:4.3**, scalar coefficients (F l.2436-2441): for a monic `D`, `a : ℕ` and `z : R`,
the map `R[u]/(D^a) → R^{a·deg D}` sending `A` to its shifted moments
`[u^{n-1}] rem((u - z)^j A, D^a)`, `0 ≤ j < n`, is bijective. It is the inverse of the perfect
residue pairing, read in the basis `(u - z)^j`. -/
theorem residueMoments_bijective_scalar (D : R[X]) (hD : D.Monic) (a : ℕ) (z : R) :
    Function.Bijective (fun A : AdjoinRoot (D ^ a) => fun j : Fin (a * D.natDegree) =>
      AdjoinRoot.lastCoeff (hD.pow a) (AdjoinRoot.mk (D ^ a) ((X - C z) ^ (j : ℕ)) * A)) := by
  have hP := (residuePairing_isPerfPair D hD a).bijective_right
  have he := ((shiftedPowBasis D hD a z).dualBasis.equivFun).bijective
  convert he.comp hP using 1
  funext A j
  simp [Module.Basis.dualBasis_equivFun, residuePairing]

/-- **Lemma F:4.3**, the total residue with coefficients in an `R`-module `M`
(F l.2418-2421, 2440-2441): on `M[u]/D^a M[u] = R[u]/(D^a) ⊗_R M` it is the last-coefficient
functional `[u^{a·deg D - 1}]` tensored with `M`. -/
noncomputable def totalResidueCoeff (D : R[X]) (hD : D.Monic) (a : ℕ) (M : Type*)
    [AddCommGroup M] [Module R M] : AdjoinRoot (D ^ a) ⊗[R] M →ₗ[R] M :=
  TensorProduct.lid R M ∘ₗ (AdjoinRoot.lastCoeff (hD.pow a)).rTensor M

/-- **Lemma F:4.3**, the moments with coefficients in `M` (F l.2424-2426): for `z : R`, the map
`R[u]/(D^a) ⊗_R M → M^n`, `n = a·deg D`, sending `A` to `(Res_D((u - z)^j A))_{0 ≤ j < n}`. -/
noncomputable def residueMoments (D : R[X]) (hD : D.Monic) (a : ℕ) (z : R) (M : Type*)
    [AddCommGroup M] [Module R M] :
    AdjoinRoot (D ^ a) ⊗[R] M →ₗ[R] (Fin (a * D.natDegree) → M) :=
  LinearMap.pi fun j => totalResidueCoeff D hD a M ∘ₗ
    (LinearMap.mulLeft R (AdjoinRoot.mk (D ^ a) ((X - C z) ^ (j : ℕ)))).rTensor M

/-- On the class of `F ⊗ m`, the `j`-th moment is `Res_D((u - z)^j F du) • m`, with the total
residue `totalResidue` of `Lib/Algebra/Toolkit.lean` (F l.2418-2421). -/
theorem residueMoments_mk_tmul (D : R[X]) (hD : D.Monic) (a : ℕ) (z : R) {M : Type*}
    [AddCommGroup M] [Module R M] (F : R[X]) (m : M) (j : Fin (a * D.natDegree)) :
    residueMoments D hD a z M (AdjoinRoot.mk (D ^ a) F ⊗ₜ m) j =
      totalResidue D a ((X - C z) ^ (j : ℕ) * F) • m := by
  simp only [residueMoments, totalResidueCoeff, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearMap.rTensor_tmul, LinearMap.mulLeft_apply]
  rw [← map_mul, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul,
    totalResidue_eq_lastCoeff D hD]

/-- **Lemma F:4.3**, moments with coefficients (F l.2424-2426: the `n` moments
`Res_D((u - z_{i0})^j f du)`, `0 ≤ j < n`, determine the class of `f` among elements of pole
bound `D^a`; proof F l.2436-2442: "Tensoring the inverse of the pairing with `M` recovers `A`
from the indicated moments. This proves the assertion for arbitrary modules, including at a
multiple root."). For a monic `D`, `a : ℕ`, `z : R` and any `R`-module `M`, the moment map
`R[u]/(D^a) ⊗_R M → M^{a·deg D}` is bijective. -/
theorem residueMoments_bijective (D : R[X]) (hD : D.Monic) (a : ℕ) (z : R) (M : Type*)
    [AddCommGroup M] [Module R M] : Function.Bijective (residueMoments D hD a z M) := by
  let e₀ := LinearEquiv.ofBijective
    (LinearMap.pi fun j : Fin (a * D.natDegree) => AdjoinRoot.lastCoeff (hD.pow a) ∘ₗ
      LinearMap.mulLeft R (AdjoinRoot.mk (D ^ a) ((X - C z) ^ (j : ℕ))))
    (residueMoments_bijective_scalar D hD a z)
  let e := e₀.rTensor M ≪≫ₗ TensorProduct.comm R _ M ≪≫ₗ
    TensorProduct.piScalarRight R R M (Fin (a * D.natDegree))
  convert e.bijective using 1
  suffices residueMoments D hD a z M = e.toLinearMap from congrArg DFunLike.coe this
  refine TensorProduct.ext' fun x m => ?_
  funext j
  simp [e, e₀, residueMoments, totalResidueCoeff]

end ExoticS4
