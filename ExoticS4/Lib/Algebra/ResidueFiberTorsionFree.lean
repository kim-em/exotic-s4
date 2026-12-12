/-
Paper X, Corollary 15.1: torsion-freeness over a discrete valuation ring from the vanishing of
`H⁻¹` of the derived residue fiber.
-/
module

public import Mathlib

/-!
# Torsion-freeness from the residue fiber (X l.8489-8496)

The last paragraph of the proof of Corollary 15.1 of paper X (X l.8489-8496) is pure commutative
algebra. Let `V` be a discrete valuation ring with uniformizer `π`, fraction field `K₀` and residue
field `k`. For the integral target `W_V^fin`, the triangle
`W_V^fin --π--> W_V^fin --> W_V^fin ⊗_V k` gives a long exact sequence in cohomology, a piece of
which is
`H⁻¹(W_V^fin ⊗_V k) → H⁰ W_V^fin --π--> H⁰ W_V^fin → H⁰(W_V^fin ⊗_V k)`.
By Theorem 13.1 the first term vanishes. The paper concludes:

* multiplication by `π` on `H⁰ W_V^fin` is injective;
* `H⁰ W_V^fin ⧸ π` injects into `H⁰ W_k^fin`;
* `H⁰ W_V^fin` is torsion-free, since every nonzero element of `V` is a unit times a power of `π`;
* two degree-zero integral representatives agreeing over `K₀` agree over `V`.

Here `H = H⁰ W_V^fin`, `Hk = H⁰(W_V^fin ⊗_V k)` and `Hm = H⁻¹(W_V^fin ⊗_V k)` are arbitrary
`V`-modules, and the hypotheses are the two exactness statements
`Function.Exact f (π • ·)` and `Function.Exact (π • ·) g` together with `Subsingleton Hm`.

**Results.**
* `injective_smul_of_exact`: `π • ·` is injective on `H`.
* `isTorsionFree_of_exact`: `H` is a torsion-free `V`-module.
* `quotientToResidue` and `quotientToResidue_injective`: the map `H ⧸ π H → Hk` induced by `g`
  is injective.
* `injective_of_isLocalizedModule_of_exact`: for any localization `H → M` of `H` at the nonzero
  elements of `V` (for instance `LocalizedModule`), the localization map is injective;
  `tmul_injective_of_exact` is the case `H → K₀ ⊗[V] H`, `x ↦ 1 ⊗ x`.

**Scope.** The derived base change, the triangle and the vanishing of `H⁻¹` (Theorem 13.1) are
not formalized; they enter only through the hypotheses. The statement for a finite product of
recipients (X l.8493-8495) is the same lemma applied to the tensor treated in Theorem 13.1.
-/

@[expose] public section

namespace ExoticS4.ResidueFiberTorsionFree

open scoped TensorProduct

variable {V H Hk Hm : Type*} [CommRing V]
  [AddCommGroup H] [Module V H] [AddCommGroup Hk] [Module V Hk] [AddCommGroup Hm] [Module V Hm]
  {π : V} {f : Hm →ₗ[V] H} {g : H →ₗ[V] Hk}

/-- If `Hm → H --π--> H` is exact and `Hm` is trivial, then multiplication by `π` on `H` is
injective (X l.8491-8492). -/
theorem injective_smul_of_exact [Subsingleton Hm]
    (hf : Function.Exact f (LinearMap.lsmul V H π)) :
    Function.Injective (π • · : H → H) := by
  intro x y hxy
  have hxy' : LinearMap.lsmul V H π (x - y) = 0 := by
    rw [LinearMap.lsmul_apply, smul_sub, sub_eq_zero]
    exact hxy
  obtain ⟨z, hz⟩ := (hf (x - y)).1 hxy'
  rw [← sub_eq_zero, ← hz, Subsingleton.elim z 0, map_zero]

/-- If `Hm → H --π--> H` is exact, `Hm` is trivial and `π` is a uniformizer, then `H` is a
torsion-free `V`-module: every nonzero element of `V` is a unit times a power of `π`
(X l.8492-8493). -/
theorem isTorsionFree_of_exact [IsDomain V] [IsDiscreteValuationRing V] [Subsingleton Hm]
    (hπ : Irreducible π)
    (hf : Function.Exact f (LinearMap.lsmul V H π)) : Module.IsTorsionFree V H := by
  refine Module.IsTorsionFree.of_smul_eq_zero fun a x hax => or_iff_not_imp_left.2 fun ha => ?_
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
  have hinj : ∀ m : ℕ, Function.Injective (π ^ m • · : H → H) := by
    intro m
    induction m with
    | zero => simp only [pow_zero, one_smul]; exact fun _ _ h => h
    | succ m ih =>
      intro y z hyz
      simp only [pow_succ', mul_smul] at hyz
      exact ih (injective_smul_of_exact hf hyz)
  rw [mul_smul, ← Units.smul_def] at hax
  exact hinj n (by simpa only [smul_zero] using (smul_eq_zero_iff_eq u).1 hax)

/-- The map `H ⧸ π H → Hk` induced by `g`, when `g` vanishes on `π H`. -/
noncomputable def quotientToResidue (hg : Function.Exact (LinearMap.lsmul V H π) g) :
    (H ⧸ LinearMap.range (LinearMap.lsmul V H π)) →ₗ[V] Hk :=
  (LinearMap.range (LinearMap.lsmul V H π)).liftQ g (LinearMap.exact_iff.1 hg).ge

@[simp]
theorem quotientToResidue_mk (hg : Function.Exact (LinearMap.lsmul V H π) g) (x : H) :
    quotientToResidue hg (Submodule.Quotient.mk x) = g x :=
  rfl

/-- If `H --π--> H --g--> Hk` is exact, then `g` induces an injection `H ⧸ π H ↪ Hk`
(X l.8491-8492). -/
theorem quotientToResidue_injective (hg : Function.Exact (LinearMap.lsmul V H π) g) :
    Function.Injective (quotientToResidue hg) := by
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.ker_liftQ_eq_bot' _ _ (LinearMap.exact_iff.1 hg).symm

/-- Under the hypotheses of `isTorsionFree_of_exact`, every localization of `H` at the nonzero
elements of `V` is injective: two integral representatives agreeing over `K₀` agree over `V`
(X l.8495-8496). -/
theorem injective_of_isLocalizedModule_of_exact [IsDomain V] [IsDiscreteValuationRing V]
    [Subsingleton Hm] (hπ : Irreducible π)
    (hf : Function.Exact f (LinearMap.lsmul V H π)) {M : Type*} [AddCommGroup M] [Module V M]
    (ι : H →ₗ[V] M) [IsLocalizedModule (nonZeroDivisors V) ι] : Function.Injective ι := by
  have := isTorsionFree_of_exact hπ hf
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨s, hs⟩, hsx⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors V) ι).1 hx
  exact (smul_eq_zero.1 hsx).resolve_left (nonZeroDivisors.ne_zero hs)

/-- Under the hypotheses of `isTorsionFree_of_exact`, the map `H → K₀ ⊗[V] H`, `x ↦ 1 ⊗ x`, to
the fiber over the fraction field is injective (X l.8495-8496). -/
theorem tmul_injective_of_exact [IsDomain V] [IsDiscreteValuationRing V] [Subsingleton Hm]
    (hπ : Irreducible π)
    (hf : Function.Exact f (LinearMap.lsmul V H π)) (K₀ : Type*) [Field K₀] [Algebra V K₀]
    [IsFractionRing V K₀] : Function.Injective fun x : H => (1 : K₀) ⊗ₜ[V] x :=
  injective_of_isLocalizedModule_of_exact hπ hf (TensorProduct.mk V K₀ H 1)

end ExoticS4.ResidueFiberTorsionFree
