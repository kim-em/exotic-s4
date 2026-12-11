/-
The adjoint representation of `PSL₂`, packaged from the `SL₂` development.

`SL₂(K)` acts on `sl₂(K)` through conjugation; `-1` acts trivially, so the action
factors through `PSL(2, K) = SL₂(K) / center`. This file records the packaged
consequences of the `SL₂` results in `AdjointAbsoluteIrreducibility.lean`,
`AdjointBurnside.lean` and `AdjointSL2.lean` for the quotient group, in the shape the
paper uses (Paper X, l. 2088–2090; blueprint notes-A item C10).
-/
module

public import ExoticS4.Lib.Algebra.AdjointBurnside
public import ExoticS4.Lib.Algebra.AdjointAbsoluteIrreducibility
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

/-!
# `PSL₂` adjoint representation

`PSL(2, K)` is the quotient of `SL₂(K)` by its centre. Over a field `K` of characteristic ≠ 2
the centre is `{1, -1}` (`center_sl2_eq_zpowers_neg_one`), and conjugation by `-1` on `sl₂(K)`
is the identity (`adMat_neg`), so the adjoint representation factors through `PSL(2, K)`.

What is proved here:

* `center_sl2_eq_zpowers_neg_one`: in characteristic ≠ 2 the centre of `SL₂(K)` is
  `⟨-1⟩ = {1, -1}`.
* `adjointPSL`: the induced homomorphism `PSL(2, K) →* M₃(K)`.
* `adjointPSL_invariant_eq_bot_or_top`: absolute irreducibility transported to `PSL(2, K)`.
* `adjointPSL_span_eq_top`: the Burnside spanning statement transported to `PSL(2, K)`.
* `adjointPSL_adjointAdjoin_eq_top`, `adjointPSL_exists_nine_span_top`: the two remaining
  consequences packaged for `PSL(2, K)`.

What is **not** proved here (as in the `SL₂` sources): characteristic 2 (the centre is then
trivial and `-1 = 1`, so the argument has a different shape); derivation of irreducibility from
Zariski density or `H¹`; non-algebraically-closed `PGL₂` (the inclusion `PSL₂ ↪ PGL₂` need not
be surjective there); and any statement about the paper's explicit nine words or their Gram
determinant.
-/

@[expose] public section

open Matrix

namespace ExoticS4.AdjointPSL2

open ExoticS4.AdjointSL2 ExoticS4.AdjointAbsoluteIrreducibility ExoticS4.AdjointBurnside

variable {K : Type*} [Field K]

/-- In characteristic `≠ 2`, the centre of `SL₂(K)` is `⟨-1⟩ = {1, -1}`. -/
theorem center_sl2_eq_zpowers_neg_one (_h2 : (2 : K) ≠ 0) :
    Subgroup.center (SpecialLinearGroup (Fin 2) K) =
      Subgroup.zpowers (-1 : SpecialLinearGroup (Fin 2) K) := by
  apply le_antisymm
  · intro A hA
    obtain ⟨r, hr, hAr⟩ :=
      (Matrix.SpecialLinearGroup.mem_center_iff).mp hA
    have hr2 : r ^ 2 = 1 := by
      have h : r ^ Fintype.card (Fin 2) = 1 := hr
      simpa using h
    have hcases : r = 1 ∨ r = -1 := by
      have h : (r - 1) * (r + 1) = 0 := by linear_combination hr2
      rcases mul_eq_zero.mp h with h1 | h1
      · left
        linear_combination h1
      · right
        linear_combination h1
    rcases hcases with rfl | rfl
    · -- `scalar 2 1 = 1`, and `A = scalar 2 1` from `mem_center_iff`
      have hA1 : A = 1 := by
        apply Subtype.ext
        simpa using hAr.symm
      rw [hA1]
      exact Subgroup.mem_zpowers_iff.mpr ⟨0, by simp⟩
    · have hA1 : A = -1 := by
        apply Subtype.ext
        rw [← hAr]
        ext i j
        by_cases hij : i = j <;> simp [Matrix.scalar, Matrix.diagonal, hij]
      rw [hA1]
      exact Subgroup.mem_zpowers_iff.mpr ⟨1, by simp⟩
  · refine Subgroup.zpowers_le_of_mem ?_
    refine Subgroup.mem_center_iff.mpr fun B => ?_
    ext i j
    simp

/-- The adjoint representation of `SL₂(K)` factors through `PSL(2, K)`, because
the kernel `{1, -1}` lies in the centre and `adMat (-1) = 1`. -/
noncomputable def adjointPSL (h2 : (2 : K) ≠ 0) :
    Matrix.ProjectiveSpecialLinearGroup (Fin 2) K →* Matrix (Fin 3) (Fin 3) K :=
  QuotientGroup.lift (Subgroup.center (SpecialLinearGroup (Fin 2) K))
    adMat (by
      rw [center_sl2_eq_zpowers_neg_one h2]
      refine Subgroup.zpowers_le_of_mem ?_
      exact ExoticS4.AdjointSL2.adMat_eq_one_iff (R := K) (g := -1) |>.mpr (Or.inr rfl))

/-- The quotient projection `SL₂(K) → PSL₂(K)`, as a homomorphism. -/
abbrev projectiveQuot (K : Type*) [Field K] :
    SpecialLinearGroup (Fin 2) K →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) K :=
  QuotientGroup.mk' _

@[simp]
theorem adjointPSL_mk (h2 : (2 : K) ≠ 0) (g : SpecialLinearGroup (Fin 2) K) :
    adjointPSL h2 (QuotientGroup.mk g) = adMat g := rfl

/-- The quotient projection is surjective. -/
theorem projectiveQuot_surjective (K : Type*) [Field K] :
    Function.Surjective (projectiveQuot K) :=
  QuotientGroup.mk'_surjective _

/-- Invariance is unchanged on the quotient: a submodule of `K³` is invariant under the
adjoint action of `PSL₂(K)` iff it is invariant under `SL₂(K)`. -/
theorem invariant_submodule_iff_quotient (h2 : (2 : K) ≠ 0)
    {W : Submodule K (Fin 3 → K)} :
    (∀ g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) K, ∀ x ∈ W, adjointPSL h2 g *ᵥ x ∈ W) ↔
      ∀ g : SpecialLinearGroup (Fin 2) K, ∀ x ∈ W, adMat g *ᵥ x ∈ W := by
  constructor
  · rintro h g x hx
    simpa [adjointPSL, adjointPSL_mk] using h (QuotientGroup.mk g) x hx
  · intro h q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective
      (Subgroup.center (SpecialLinearGroup (Fin 2) K)) q
    simpa [adjointPSL, adjointPSL_mk] using fun x hx => h g x hx

/-- **Absolute irreducibility of the adjoint representation of `PSL₂(K)`**. Valid in
characteristic ≠ 2; the characteristic-2 case is not covered. -/
theorem adjointPSL_invariant_eq_bot_or_top (h2 : (2 : K) ≠ 0)
    {W : Submodule K (Fin 3 → K)}
    (hW : ∀ g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) K, ∀ x ∈ W,
      adjointPSL h2 g *ᵥ x ∈ W) :
    W = ⊥ ∨ W = ⊤ :=
  adjointS_invariant_eq_bot_or_top h2 ((invariant_submodule_iff_quotient h2).mp hW)

/-- **Burnside spanning for the adjoint image of `PSL₂(K)`**. If the adjoint representation
of `PSL₂(K)` on `K³` is irreducible, the images span `M₃(K)`. `K` algebraically closed. -/
theorem span_adjointPSL_range_eq_top [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    (hirr : ∀ W : Submodule K (Fin 3 → K),
      (∀ g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) K, ∀ x ∈ W,
        adjointPSL h2 g *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤) :
    Submodule.span K (Set.range (adjointPSL h2)) = ⊤ :=
  span_adMat_range_eq_top _ fun W hW => hirr W hW

/-- The adjoint images of `PSL₂(K)` generate `M₃(K)` as an algebra, given irreducibility. -/
theorem adjointPSL_adjointAdjoin_eq_top [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    (hirr : ∀ W : Submodule K (Fin 3 → K),
      (∀ g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) K, ∀ x ∈ W,
        adjointPSL h2 g *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤) :
    AdjointBurnside.adjointAdjoin (K := K) (adjointPSL h2) = ⊤ :=
  AdjointBurnside.adjointAdjoin_eq_top _ hirr

/-- **Nine words for `PSL₂(K)`**: the adjoint images of nine elements suffice to span `M₃(K)`,
under irreducibility. -/
theorem adjointPSL_exists_nine_span_top [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    (hirr : ∀ W : Submodule K (Fin 3 → K),
      (∀ g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) K, ∀ x ∈ W,
        adjointPSL h2 g *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ v : Fin 9 → Matrix.ProjectiveSpecialLinearGroup (Fin 2) K,
      Submodule.span K (Set.range fun i => adjointPSL h2 (v i)) = ⊤ :=
  AdjointBurnside.exists_nine_span_top _ hirr

/-- Transport of a `PSL₂(K)`-irreducibility hypothesis to `SL₂(K)`: if the `PSL₂` action has no
proper invariant subspace, neither does the `SL₂` action (they are the same action up to the
surjective quotient map). -/
theorem irreducible_of_adjointPSL_irreducible (h2 : (2 : K) ≠ 0)
    (hirr : ∀ W : Submodule K (Fin 3 → K),
      (∀ g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) K, ∀ x ∈ W,
        adjointPSL h2 g *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∀ W : Submodule K (Fin 3 → K),
      (∀ g : SpecialLinearGroup (Fin 2) K, ∀ x ∈ W, adMat g *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤ := by
  intro W hW
  exact hirr W ((invariant_submodule_iff_quotient h2).mpr hW)

end ExoticS4.AdjointPSL2
